//! The base writer: sections streamed in order, then the header over the space left for it.
use super::*;

/// A base written section by section, in order, as its records are produced: the image's encoder holds no section
/// it has written. The header, which gives each section's length, is written last, over the space left for it.
pub(crate) struct Writer<W: Write + Seek> {
    w: W,
    /// The section being written (1-based), and the byte length of each so far.
    current: usize,
    lens: [u64; SECTIONS],
}

impl<W: Write + Seek> Writer<W> {
    /// A writer of a base into `w`, which must be empty and at its start: the header is written at offset 0 and the
    /// sections after it.
    pub(crate) fn new(mut w: W) -> io::Result<Self> {
        if !cfg!(target_endian = "little") {
            return Err(bad("flat bases require a little-endian host"));
        }
        if w.stream_position()? != 0 || w.seek(SeekFrom::End(0))? != 0 {
            return Err(bad("a base is written into an empty sink"));
        }
        w.write_all(&[0; HEADER as usize])?;
        Ok(Self { w, current: 1, lens: [0; SECTIONS] })
    }

    /// Append `bytes` to section `id`, which is the section being written or a later one: the sections between,
    /// and the one being written, end there.
    pub(crate) fn put(&mut self, id: usize, bytes: &[u8]) -> io::Result<()> {
        assert!(id >= self.current && id <= SECTIONS, "base section {id} written out of order");
        while self.current < id {
            self.end_section()?;
        }
        self.w.write_all(bytes)?;
        self.lens[id - 1] += bytes.len() as u64;
        Ok(())
    }

    pub(crate) fn u32s(&mut self, id: usize, words: &[u32]) -> io::Result<()> {
        self.put(id, bytemuck::cast_slice(words))
    }

    pub(crate) fn u64s(&mut self, id: usize, words: &[u64]) -> io::Result<()> {
        self.put(id, bytemuck::cast_slice(words))
    }

    fn end_section(&mut self) -> io::Result<()> {
        let len = self.lens[self.current - 1];
        assert_eq!(len % WIDTHS[self.current - 1], 0, "base section {} ends inside a record", self.current);
        self.w.write_all(&[0; 7][..((8 - len % 8) % 8) as usize])?;
        self.current += 1;
        Ok(())
    }

    /// End the last section and write the header, for a base of `count` declarations from `source`.
    pub(crate) fn finish(mut self, count: usize, source: (u64, u64)) -> io::Result<W> {
        while self.current <= SECTIONS {
            self.end_section()?;
        }
        let end = self.w.stream_position()?;
        if end > isize::MAX as u64 {
            return Err(bad("kernel base too large"));
        }
        let mut header = Vec::with_capacity(HEADER as usize);
        header.extend_from_slice(MAGIC);
        header.extend_from_slice(&VERSION.to_le_bytes());
        header.extend_from_slice(HASH);
        for n in [fingerprint(), source.0, source.1, count as u64, SECTIONS as u64, end] {
            header.extend_from_slice(&n.to_le_bytes());
        }
        let mut offset = HEADER;
        for (i, len) in self.lens.into_iter().enumerate() {
            for n in [(i + 1) as u64, WIDTHS[i], len / WIDTHS[i], offset] {
                header.extend_from_slice(&n.to_le_bytes());
            }
            offset = (offset + len + 7) & !7;
        }
        debug_assert_eq!(header.len() as u64, HEADER);
        self.w.seek(SeekFrom::Start(0))?;
        self.w.write_all(&header)?;
        self.w.seek(SeekFrom::Start(end))?;
        self.w.flush()?;
        Ok(self.w)
    }
}
