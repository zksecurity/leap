//! Registry accompanying the mapped stores of a dependency replay image.

use super::super::{Digest, Input, Installed, InstalledRows, Provenance, Reader, Writer, index32};
use crate::check::Result;
use crate::flat::{BOOTSTRAP, DECL_INDEX, DECLS, Image, LEVELS, NAMES, NODES};
use crate::storage::packed::MappedArtifactRows;
use crate::term::Name;
use std::ops::Range;
use std::sync::Arc;

const MAGIC: &[u8] = b"leap-stock-bootstrap";
const IDENTITY_WIDTH: usize = 4 + 32 + 1;

pub(crate) fn encode_bootstrap_registry(
    input: &Input,
    sections: &[(u32, Digest)],
    toolchain: Digest,
) -> Result<Vec<u8>> {
    if !input.bootstrap_layout_writable(sections) {
        return Err(
            "kernel bootstrap image must contain exactly the requested modules in replay order"
                .into(),
        );
    }
    let mut writer = Writer::default();
    writer.bytes.extend_from_slice(MAGIC);
    writer.bytes.extend_from_slice(&toolchain);
    writer.count(sections.len())?;
    for &(module, hash) in sections {
        let installed = &input.views.artifacts[&module];
        if installed.hash != hash || installed.toolchain != toolchain {
            return Err("kernel bootstrap image section identity mismatch".into());
        }
        writer.u32(module);
        writer.bytes.extend_from_slice(&hash);
        let deferred_bit = if matches!(installed.rows, InstalledRows::Deferred) { 0x80 } else { 0 };
        writer.byte(deferred_bit | match installed.provenance {
            Provenance::Source => 0,
            Provenance::StandIn => 1,
            Provenance::StockBootstrap => 2,
        });
    }
    for &(module, _) in sections {
        let installed = &input.views.artifacts[&module];
        writer.blob(installed.name.as_bytes())?;
        write_ids(&mut writer, &installed.direct)?;
        match &installed.rows {
            InstalledRows::Owned { rows, addresses } => {
                write_ids(&mut writer, &rows.names)?;
                writer.count(rows.levels.len())?;
                for (&level, &has_param) in rows.levels.iter().zip(&rows.level_parameters) {
                    writer.u32(level);
                    writer.flag(has_param);
                }
                write_ids(&mut writer, &rows.terms)?;
                writer.count(rows.declarations.len())?;
                for (&name, (address, member)) in rows.declarations.iter().zip(addresses) {
                    writer.u32(name);
                    writer.u32(input.committed_display_name(name));
                    writer.bytes.extend_from_slice(address);
                    writer.u32(*member);
                }
            }
            InstalledRows::Mapped(rows) => writer.bytes.extend_from_slice(rows.encoded_tables()),
            InstalledRows::Deferred => {}
        }
    }
    Ok(writer.bytes)
}

fn write_ids(writer: &mut Writer, ids: &[u32]) -> Result<()> {
    writer.count(ids.len())?;
    for &id in ids {
        writer.u32(id);
    }
    Ok(())
}

fn table_range(reader: &mut Reader<'_>, length: usize, width: usize) -> Result<Range<usize>> {
    let count = reader.count(width)?;
    let start = length - reader.remaining_len();
    let bytes = reader.bytes(count * width)?;
    Ok(start..start + bytes.len())
}

fn read_id(reader: &mut Reader<'_>, bound: usize) -> Result<u32> {
    let id = reader.u32()?;
    if id as usize >= bound {
        return Err("kernel bootstrap image row out of bounds".into());
    }
    Ok(id)
}

pub(crate) fn decode_bootstrap_registry(
    input: &mut Input,
    image: &Image,
    sections: &[(u32, Digest)],
    toolchain: Digest,
) -> Result<()> {
    let mut reader = Reader::new(image.bootstrap());
    if reader.bytes(MAGIC.len())? != MAGIC || reader.bytes(32)? != toolchain {
        return Err("kernel bootstrap image format or toolchain mismatch".into());
    }
    let count = reader.count(IDENTITY_WIDTH)?;
    if count != sections.len() {
        return Err("kernel bootstrap image section count mismatch".into());
    }
    let mut decl_index = vec![0u32; image.records(NAMES)];
    let mut decl_owners = Vec::with_capacity(image.records(DECLS));
    let mut decl_rows = Vec::with_capacity(image.records(DECLS));
    let mut identities = Reader::new(reader.bytes(count * IDENTITY_WIDTH)?);
    for &(module, hash) in sections {
        if identities.u32()? != module || identities.bytes(32)? != hash {
            return Err("kernel bootstrap image section identity mismatch".into());
        }
        let raw_prov = identities.byte()?;
        let deferred = (raw_prov & 0x80) != 0;
        let provenance = match raw_prov & 0x7f {
            0 => Provenance::Source,
            1 => Provenance::StandIn,
            2 => Provenance::StockBootstrap,
            _ => return Err("invalid kernel bootstrap image section provenance".into()),
        };
        let installed = read_module(
            input,
            image,
            &mut reader,
            &mut decl_index,
            &mut decl_owners,
            &mut decl_rows,
            module,
            hash,
            toolchain,
            provenance,
            deferred,
        )?;
        input.views.artifacts.insert(module, Arc::new(installed));
    }
    input.finish_bootstrap_declarations(decl_index, decl_owners, decl_rows);
    if !input.bootstrap_layout_matches(sections) {
        return Err("kernel bootstrap image has incomplete declaration ownership".into());
    }
    reader.end()
}

#[allow(clippy::too_many_arguments)]
fn read_module(
    input: &mut Input,
    image: &Image,
    reader: &mut Reader<'_>,
    decl_index: &mut [u32],
    decl_owners: &mut Vec<(Name, u32)>,
    decl_rows: &mut Vec<(Name, (u32, u32))>,
    module: u32,
    hash: Digest,
    toolchain: Digest,
    provenance: Provenance,
    deferred: bool,
) -> Result<Installed> {
    let name: Arc<str> = Arc::from(reader.text()?);
    let count = reader.count(4)?;
    let mut direct = Vec::with_capacity(count);
    for _ in 0..count {
        direct.push(reader.u32()?);
    }
    let ordinal = input.restore_bootstrap_module(module, &name, &direct)?;
    if deferred {
        return Ok(Installed {
            name,
            hash,
            toolchain,
            provenance,
            direct,
            rows: InstalledRows::Deferred,
        });
    }
    let length = image.bootstrap().len();
    let names = table_range(reader, length, 4)?;
    let levels = table_range(reader, length, 5)?;
    let terms = table_range(reader, length, 4)?;
    let name_bound = image.records(NAMES);
    let count = reader.count(44)?;
    let start = length - reader.remaining_len();
    let declaration_index = image.u32s(DECL_INDEX);
    let declaration_records = image.u32s(DECLS).chunks_exact(8);
    for row in 0..count {
        let name = read_id(reader, name_bound)?;
        let display = read_id(reader, name_bound)?;
        let record = declaration_index[name as usize].wrapping_sub(1) as usize;
        if declaration_records
            .clone()
            .nth(record)
            .is_none_or(|words| words[0] != name)
        {
            return Err("kernel bootstrap image row has no declaration".into());
        }
        input.restore_bootstrap_declaration(
            decl_index,
            decl_owners,
            decl_rows,
            ordinal,
            index32(row)?,
            name,
            display,
        )?;
        reader.bytes(36)?;
    }
    Ok(Installed {
        name,
        hash,
        toolchain,
        provenance,
        direct,
        rows: InstalledRows::Mapped(MappedArtifactRows {
            data: image.section(BOOTSTRAP),
            names,
            levels,
            terms,
            declarations: start..length - reader.remaining_len(),
            name_bound,
            level_bound: image.records(LEVELS),
            term_bound: image.records(NODES),
        }),
    })
}
