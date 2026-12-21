use crate::check::Result;

pub(super) const MAGIC: &[u8] = b"leap-kernel-section";
pub(super) const VERSION: u32 = 4;
pub(super) const SELF_SLOT: u32 = u32::MAX;

#[derive(Clone, Copy)]
pub(super) struct Row {
    pub(super) slot: u32,
    pub(super) index: u32,
}

impl Row {
    pub(super) fn local(index: usize) -> Result<Self> {
        Ok(Self {
            slot: SELF_SLOT,
            index: index32(index)?,
        })
    }
}

pub(super) fn index32(index: usize) -> Result<u32> {
    u32::try_from(index).map_err(|_| "kernel artifact table exceeds 32-bit indexing".into())
}

pub(super) struct Reader<'a> {
    remaining: &'a [u8],
}

impl<'a> Reader<'a> {
    pub(super) fn new(bytes: &'a [u8]) -> Self {
        Self { remaining: bytes }
    }

    pub(super) fn remaining_len(&self) -> usize {
        self.remaining.len()
    }

    pub(super) fn bytes(&mut self, len: usize) -> Result<&'a [u8]> {
        if len > self.remaining.len() {
            return Err("truncated kernel artifact".into());
        }
        let field = &self.remaining[..len];
        let remaining = &self.remaining[len..];
        self.remaining = remaining;
        Ok(field)
    }

    pub(super) fn byte(&mut self) -> Result<u8> {
        let bytes = self.bytes(1)?;
        Ok(bytes[0])
    }

    pub(super) fn flag(&mut self) -> Result<bool> {
        match self.byte()? {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err("invalid kernel artifact flag".into()),
        }
    }

    pub(super) fn u32(&mut self) -> Result<u32> {
        let bytes = self.bytes(4)?;
        Ok(u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]))
    }

    pub(super) fn count(&mut self, min_width: usize) -> Result<usize> {
        let count = self.u32()? as usize;
        if count > self.remaining.len() / min_width {
            return Err("kernel artifact count exceeds available bytes".into());
        }
        Ok(count)
    }

    pub(super) fn blob(&mut self) -> Result<&'a [u8]> {
        let len = self.count(1)?;
        self.bytes(len)
    }

    pub(super) fn text(&mut self) -> Result<&'a str> {
        std::str::from_utf8(self.blob()?).map_err(|_| "invalid UTF-8 in kernel artifact".into())
    }

    pub(super) fn row(&mut self) -> Result<Row> {
        Ok(Row {
            slot: self.u32()?,
            index: self.u32()?,
        })
    }

    pub(super) fn end(self) -> Result<()> {
        if self.remaining.is_empty() {
            Ok(())
        } else {
            Err("trailing bytes in kernel artifact".into())
        }
    }
}

#[derive(Default)]
pub(super) struct Writer {
    pub(super) bytes: Vec<u8>,
}

impl Writer {
    pub(super) fn byte(&mut self, value: u8) {
        self.bytes.push(value);
    }

    pub(super) fn flag(&mut self, value: bool) {
        self.byte(u8::from(value));
    }

    pub(super) fn u32(&mut self, value: u32) {
        self.bytes.extend_from_slice(&value.to_le_bytes());
    }

    pub(super) fn count(&mut self, count: usize) -> Result<()> {
        self.u32(index32(count)?);
        Ok(())
    }

    pub(super) fn blob(&mut self, bytes: &[u8]) -> Result<()> {
        self.count(bytes.len())?;
        self.bytes.extend_from_slice(bytes);
        Ok(())
    }

    pub(super) fn row(&mut self, row: Row) {
        self.u32(row.slot);
        self.u32(row.index);
    }
}
