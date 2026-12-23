//! Bounded, line-aligned prefetch for the export reader.
use crate::ingest::{Block, Source};
use std::io::Read;
use std::sync::mpsc;

pub(crate) const BLOCK_BYTES: usize = 4 << 20;

pub(crate) struct Prefetch {
    blocks: mpsc::Receiver<Block>,
    recycle: mpsc::Sender<Vec<u8>>,
}

impl Source for Prefetch {
    fn next(&mut self, spent: Vec<u8>) -> Block {
        if !spent.is_empty() {
            let _ = self.recycle.send(spent);
        }
        match self.blocks.recv() {
            Ok(block) => block,
            Err(_) => Err("input reader panicked".into()),
        }
    }
}

pub(crate) struct Producer {
    send: mpsc::SyncSender<Block>,
    spent: mpsc::Receiver<Vec<u8>>,
}

pub(crate) fn channel() -> (Prefetch, Producer) {
    let (send, blocks) = mpsc::sync_channel(2);
    let (recycle, spent) = mpsc::channel();
    (Prefetch { blocks, recycle }, Producer { send, spent })
}

impl Producer {
    /// A terminal message follows all delivered blocks, including on read failure.
    pub(crate) fn run(self, input: impl Read) {
        let result = read_blocks(input, &self.send, self.spent);
        let _ = self.send.send(result.map(|()| None));
    }
}

/// Send `input` in blocks of whole lines; the input's last line need not
/// end with a newline. Blocks come back through `spent` for reuse.
fn read_blocks(
    mut input: impl Read,
    blocks: &mpsc::SyncSender<Block>,
    spent: mpsc::Receiver<Vec<u8>>,
) -> std::result::Result<(), String> {
    let mut block = Vec::new();
    let mut filled = 0;
    loop {
        if block.len() == filled {
            block.resize(filled + BLOCK_BYTES, 0);
        }
        let n = input
            .read(&mut block[filled..])
            .map_err(|e| e.to_string())?;
        if n == 0 {
            block.truncate(filled);
            if !block.is_empty() {
                let _ = blocks.send(Ok(Some(block)));
            }
            return Ok(());
        }
        let start = filled;
        filled += n;
        // A line longer than a block keeps the block growing until it ends.
        if filled >= BLOCK_BYTES
            && let Some(last) = memchr::memrchr(b'\n', &block[start..filled])
        {
            let cut = start + last + 1;
            // A returned block keeps its length, so only its growth is zeroed.
            let mut next = spent.try_recv().unwrap_or_default();
            let carry = filled - cut;
            if next.len() < carry {
                next.resize(carry, 0);
            }
            next[..carry].copy_from_slice(&block[cut..filled]);
            filled = carry;
            block.truncate(cut);
            if blocks.send(Ok(Some(std::mem::replace(&mut block, next)))).is_err() {
                return Ok(());
            }
        }
    }
}
