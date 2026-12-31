//! Which constant of a module's listing each row of its kernel section is, and what the kernel section has of the proofs: the
//! artifact's Rows section.
//!
//! A kernel section names a constant of an import by its row in the import's section. The listing has it at the row's own
//! position, but for the rows this section lists. Of a theorem that another module lists without a row, the proof is compared
//! with the fingerprint this section repeats. It lies before the Constants section, so a partial artifact has it.
//! Only the comparison that stores a module writes it, from the kernel section itself; a reader takes it as it takes the
//! listing.
use super::proofs::same_name;
use super::{Names, Part};
use crate::artifact::{Artifact, Hash, Section};
use crate::build::const_section::{ConstSection, ConstSectionLayout};
use rustc_hash::FxHashMap;
use std::path::Path;

/// The kernel section's number of rows; by row, those the listing has at another position, with that position, and the
/// theorems, with the fingerprints of their proofs.
#[derive(Debug, PartialEq)]
pub(super) struct Rows {
    pub(super) count: u32,
    pub(super) moved: Vec<(u32, u32)>,
    pub(super) theorems: Vec<(u32, u128)>,
}

impl Rows {
    /// Of the constants whose rows are `rows`, by their positions in a listing, with the rows that are `theorems`.
    pub(super) fn of(rows: impl Iterator<Item = Option<u32>>, mut theorems: Vec<(u32, u128)>) -> Self {
        let mut count = 0;
        let mut moved = Vec::new();
        for (position, row) in rows.enumerate() {
            let Some(row) = row else { continue };
            count += 1;
            if row as usize != position { moved.push((row, u32::try_from(position).expect("a listing's length"))); }
        }
        moved.sort_unstable();
        theorems.sort_unstable();
        Self { count, moved, theorems }
    }

    /// The numbers of rows, moved rows and theorems, the moved rows each with its position, the theorems' rows, and their
    /// fingerprints.
    pub(super) fn encode(&self) -> Vec<u8> {
        let words = [self.count, self.moved.len() as u32, self.theorems.len() as u32].into_iter()
            .chain(self.moved.iter().flat_map(|&(row, position)| [row, position])).chain(self.theorems.iter().map(|&(row, _)| row));
        words.flat_map(u32::to_le_bytes).chain(self.theorems.iter().flat_map(|&(_, proof)| proof.to_le_bytes())).collect()
    }

    /// The section `bytes` beside a listing of `listed` constants: each row at one position in it, no two at the same.
    pub(super) fn decode(bytes: &[u8], listed: usize) -> Result<Self, String> {
        const LAYOUT: &str = "a rows section of another layout";
        let word = |bytes: &[u8]| u32::from_le_bytes(bytes.try_into().expect("four bytes"));
        let (counts, rest) = bytes.split_at_checked(12).ok_or(LAYOUT)?;
        let [count, moved, theorems] = [0, 4, 8].map(|at| word(&counts[at..at + 4]));
        let (moved, theorems) = (moved as usize, theorems as usize);
        if moved.checked_mul(8).zip(theorems.checked_mul(20)).and_then(|(a, b)| a.checked_add(b)) != Some(rest.len()) { return Err(LAYOUT.into()); }
        let (moved, rest) = rest.split_at(moved * 8);
        let (rows, proofs) = rest.split_at(theorems * 4);
        let moved: Vec<_> = moved.chunks_exact(8).map(|pair| (word(&pair[..4]), word(&pair[4..]))).collect();
        let theorems: Vec<_> = rows.chunks_exact(4).map(word).zip(proofs.chunks_exact(16).map(|proof| u128::from_le_bytes(proof.try_into().expect("sixteen bytes")))).collect();
        if theorems.windows(2).any(|pair| pair[0].0 >= pair[1].0) || theorems.last().is_some_and(|&(row, _)| row >= count) { return Err("the rows of its theorems".into()); }
        if count as usize > listed { return Err(format!("{count} rows of {listed} constants")); }
        if let Some(&(row, position)) = moved.iter().find(|&&(row, position)| row >= count || position as usize >= listed || row == position) {
            return Err(format!("row {row} at {position}, of {count} rows and {listed} constants"));
        }
        if let Some(pair) = moved.windows(2).find(|pair| pair[0].0 >= pair[1].0) { return Err(format!("row {} after row {}", pair[1].0, pair[0].0)); }
        let rows = Self { count, moved, theorems };
        let mut positions: Vec<u32> = rows.moved.iter().map(|&(_, position)| position).collect();
        positions.sort_unstable();
        if let Some(pair) = positions.windows(2).find(|pair| pair[0] == pair[1]) { return Err(format!("two rows at {}", pair[0])); }
        // A position below the count is the own one of the row of its number, unless that row is moved.
        if let Some(&position) = positions.iter().find(|&&position| rows.position(position) == Some(position)) { return Err(format!("two rows at {position}")); }
        Ok(rows)
    }

    /// Where the listing has the constant of `row`; none for a row the section doesn't have.
    pub(super) fn position(&self, row: u32) -> Option<u32> {
        (row < self.count).then(|| self.moved.binary_search_by_key(&row, |&(row, _)| row).map_or(row, |i| self.moved[i].1))
    }

    /// The row of the constant at `position` of the listing; none for one without.
    pub(super) fn row(&self, position: u32) -> Option<u32> {
        self.moved.iter().find(|&&(_, at)| at == position).map(|&(row, _)| row).or_else(|| (self.position(position) == Some(position)).then_some(position))
    }
}

/// The names of the rows of an import's kernel section, by its listing. Its artifact's file is closed.
pub(crate) struct ImportRows {
    map: memmap2::Mmap,
    /// The bytes of the Constants section in it, which a partial artifact has up to its first proof.
    constants: std::ops::Range<usize>,
    layout: ConstSectionLayout,
    rows: Rows,
    pub(super) module: String,
    /// The hash of the kernel section.
    pub(super) kernel: Hash,
}

impl ImportRows {
    /// Of the artifact `hash` in the store `store`, which is `module`'s.
    pub(crate) fn open(store: &Path, hash: &Hash, module: &str) -> Result<Self, String> {
        let artifact = Artifact::open(store, hash)?;
        if artifact.header.module != module { return Err(format!("{}: an artifact of {}", artifact.path.display(), artifact.header.module)); }
        let layout = ConstSection::of_artifact(&artifact)?.layout();
        let rows = Rows::decode(artifact.section_lazy(Section::Rows)?, layout.const_count()).map_err(|e| format!("{}: {e}", artifact.path.display()))?;
        let kernel = artifact.place(Section::Kernel)?.2;
        let (map, constants) = artifact.into_section_prefix(Section::Constants)?;
        Ok(Self { map, constants, layout, rows, module: module.to_owned(), kernel })
    }

    /// Whether the constant of `row` has the name `number` of `names`; none when there is no such row.
    pub(super) fn is(&self, row: u32, names: &Names<'_>, number: u32) -> Option<bool> {
        let (listing, mut id) = self.constant(row)?;
        let mut number = number;
        while id != 0 && number != 0 {
            let (prefix, part) = listing.name_part(id);
            let (own_prefix, own) = names.parts[number as usize];
            if part != own { return Some(false); }
            (id, number) = (prefix, own_prefix);
        }
        Some(id == number)
    }

    /// The fingerprint of the proof of the theorem `row`; none when it is none.
    pub(super) fn proof(&self, row: u32) -> Option<u128> {
        self.rows.theorems.binary_search_by_key(&row, |&(row, _)| row).ok().map(|i| self.rows.theorems[i].1)
    }

    /// The row of the constant that has the name `id` of `listing`, which its own listing has at `position`; an error when another is there.
    pub(super) fn at(&self, position: u32, listing: &ConstSection<'_>, id: u32) -> Result<Option<u32>, ()> {
        let own = self.listing();
        if position as usize >= own.const_count() || !same_name(&own, own.const_name_and_lparams(position as usize).0, listing, id) { return Err(()); }
        Ok(self.rows.row(position))
    }

    /// The rows of the constants that have the names `ids` of `listing`, none for a name whose constant has no row.
    pub(super) fn of_names(&self, listing: &ConstSection<'_>, ids: &[u32]) -> Vec<Option<u32>> {
        let mut by_last: FxHashMap<Part<'_>, smallvec::SmallVec<[usize; 2]>> = FxHashMap::default();
        for (i, &id) in ids.iter().enumerate() { by_last.entry(listing.name_part(id).1).or_default().push(i); }
        let own = self.listing();
        let mut rows = vec![None; ids.len()];
        for position in 0..own.const_count() {
            let id = own.const_name_and_lparams(position).0;
            for &i in by_last.get(&own.name_part(id).1).into_iter().flatten() {
                if same_name(&own, id, listing, ids[i]) { rows[i] = self.rows.row(position as u32); }
            }
        }
        rows
    }

    fn listing(&self) -> ConstSection<'_> {
        ConstSection::from_layout(&self.map[self.constants.clone()], self.layout)
    }

    fn constant(&self, row: u32) -> Option<(ConstSection<'_>, u32)> {
        let position = self.rows.position(row)?;
        let listing = self.listing();
        let id = listing.const_name_and_lparams(position as usize).0;
        Some((listing, id))
    }
}

/// The section of the format's fixture: rows at other positions, one above the count, and theorems.
#[cfg(test)]
pub(crate) fn fixture() -> Vec<u8> {
    Rows::of([None, Some(0), Some(2), Some(1), None, Some(3)].into_iter(), vec![(2, 5), (1, u128::MAX - 1)]).encode()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_row_is_at_its_own_position_or_at_the_one_listed() {
        // Constants 0 and 4 have no row.
        let rows = Rows::of([None, Some(0), Some(2), Some(1), None, Some(3)].into_iter(), vec![(2, 5), (1, u128::MAX - 1)]);
        assert_eq!(rows, Rows { count: 4, moved: vec![(0, 1), (1, 3), (3, 5)], theorems: vec![(1, u128::MAX - 1), (2, 5)] });
        assert_eq!([0, 1, 2, 3, 4].map(|row| rows.position(row)), [Some(1), Some(3), Some(2), Some(5), None]);
        assert_eq!([0, 1, 2, 3, 4, 5].map(|position| rows.row(position)), [None, Some(0), Some(2), Some(1), None, Some(3)]);
        let bytes = rows.encode();
        assert_eq!(bytes[..44], [4u32, 3, 2, 0, 1, 1, 3, 3, 5, 1, 2].map(u32::to_le_bytes).concat());
        assert_eq!(bytes[44..], [(u128::MAX - 1).to_le_bytes(), 5u128.to_le_bytes()].concat());
        assert_eq!(Rows::decode(&bytes, 6), Ok(rows));
        let plain = Rows::of([Some(0), Some(1), None].into_iter(), vec![]);
        assert_eq!(plain.encode().len(), 12);
        assert_eq!(Rows::decode(&plain.encode(), 3), Ok(plain));
    }

    #[test]
    fn a_rows_section_with_a_row_nowhere_or_two_at_a_position_is_refused() {
        let refused = |count, moved: &[(u32, u32)], listed, why: &str| {
            assert_eq!(Rows::decode(&Rows { count, moved: moved.to_vec(), theorems: vec![] }.encode(), listed), Err(why.into()));
        };
        refused(4, &[], 3, "4 rows of 3 constants");
        refused(2, &[(2, 0)], 3, "row 2 at 0, of 2 rows and 3 constants");
        refused(2, &[(1, 3)], 3, "row 1 at 3, of 2 rows and 3 constants");
        refused(2, &[(1, 1)], 3, "row 1 at 1, of 2 rows and 3 constants");
        refused(3, &[(1, 0), (0, 1)], 3, "row 0 after row 1");
        refused(3, &[(0, 1), (0, 2)], 3, "row 0 after row 0");
        refused(3, &[(0, 3), (1, 3)], 5, "two rows at 3");
        // Row 1 is at its own position.
        refused(2, &[(0, 1)], 3, "two rows at 1");
        for theorems in [vec![(2, 0)], vec![(1, 0), (0, 0)], vec![(0, 0), (0, 1)]] {
            assert_eq!(Rows::decode(&Rows { count: 2, moved: vec![], theorems }.encode(), 3), Err("the rows of its theorems".into()));
        }
        let bytes = Rows { count: 2, moved: vec![(0, 1), (1, 0)], theorems: vec![(1, 7)] }.encode();
        assert!(Rows::decode(&bytes, 2).is_ok());
        for len in 0..bytes.len() { assert!(Rows::decode(&bytes[..len], 2).is_err(), "{len} bytes"); }
        assert!(Rows::decode(&[&bytes[..], &[0; 8]].concat(), 2).is_err());
    }
}
