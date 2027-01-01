//! In-kernel vlean statement hashing, root certificate admission, and external verifier boundary.

pub(crate) mod cert;
pub(crate) mod encoding;
pub(crate) mod hasher;
pub(crate) mod pins;
pub(crate) mod poseidon2;
pub(crate) mod verifier;

pub use encoding::{to_hex, HashError};
pub use hasher::StatementHash;
pub use pins::PinId;
pub use poseidon2::Digest;
pub use verifier::{RefusalDiagnostic, RefusalReason, MAX_CLAIM_BYTES, PINNED_VK_VERSION};

#[cfg(test)]
mod tests;
