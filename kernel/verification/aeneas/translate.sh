#!/usr/bin/env bash
# Translate leap-kernel to Lean with Charon and Aeneas (zksecurity/aeneas-pp, branch leap-kernel,
# rev 03c159c3; zksecurity/charon-pp, branch leap-kernel, rev 90d3f8dc).
#
# Modes:
#   --mode=whole  Zero-sorry whole-crate translation of leap-kernel (no --start-from),
#                 keeping parse shell, budget, admission routines, and checkpoint IDs transparent.
#   --mode=run3   (default) Full-crate translation with the RUN3 opacity settings.
#   --mode=slice  Zero-sorry thin slice (Q3_SLICE_CLEAN) rooted at Input::{declare,flush,owns_checkpoint}
#                 with submit/finish/owns_checkpoint transparent (requires patches/01 + patches/02
#                 applied to a disposable kernel/src checkout).
#
# Usage:
#   CHARON=<charon> AENEAS=<aeneas> [DEST=<out-dir>] [LLBC=<file>] [KERNEL_DIR=<kernel-dir>] \
#     translate.sh [--mode=whole|--mode=run3|--mode=slice] [--fix-codegen] [--keep-templates] [-- aeneas options...]
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
kernel=${KERNEL_DIR:-$(cd "$here/../.." && pwd)}
dest=${DEST:-"$here/lean"}
mode=run3
fix_codegen=0
keep_templates=0
extra_aeneas=()

while [[ $# -gt 0 ]]; do
  case "$1" in
    --mode=whole) mode=whole; shift ;;
    --mode=run3) mode=run3; shift ;;
    --mode=slice) mode=slice; shift ;;
    --fix-codegen) fix_codegen=1; shift ;;
    --keep-templates) keep_templates=1; shift ;;
    --) shift; extra_aeneas+=("$@"); break ;;
    *) extra_aeneas+=("$1"); shift ;;
  esac
done

llbc=${LLBC:-"$kernel/target/aeneas/kernel-${mode}.llbc"}
mkdir -p "$(dirname "$llbc")" "$dest"

aeneas_rev=$("${AENEAS:?}" -version | awk '{print $2}')
pinned_rev=$(sed -n 's/^require aeneas from git .* @ "\([0-9a-f]*\)".*/\1/p' "$here/lean/lakefile.lean" 2>/dev/null || true)
if [[ -n "$pinned_rev" && "$pinned_rev" != "$aeneas_rev"* ]]; then
  echo "translate.sh: Aeneas is at $aeneas_rev, lean/lakefile.lean requires $pinned_rev" >&2
  exit 1
fi

start_from=()
include=()
artifact_exclusion=leap_kernel::parse::artifact::io
if [[ "$mode" == "whole" ]]; then
  # Extract the mutable owner overlay and checkpoint journal. Mapped reads use
  # the packed-storage interfaces, including the immutable owner base's get.
  artifact_exclusion=leap_kernel::parse::artifact::io::bootstrap
  packed=leap_kernel::storage::packed
  include=(
    core::result::_::map_err
    leap_kernel::snapshot::decode
    leap_kernel::snapshot::encode
    leap_kernel::snapshot::thaw
    "$packed::HashSlots" "$packed::DenseIndex" "$packed::_::new" "$packed::_::as_slice"
    "$packed::{impl core::clone::Clone for $packed::HashSlots}"
    "$packed::{impl core::clone::Clone for $packed::DenseIndex}"
    "$packed::OwnerMap" "$packed::OwnerUndo" "$packed::NO_DECLARATION_ROW"
    "$packed::_::lookup_entry" "$packed::_::owner" "$packed::_::declaration_row"
    "$packed::_::contains_key" "$packed::_::len" "$packed::_::insert"
    "$packed::_::begin" "$packed::_::commit" "$packed::_::rollback"
    "$packed::{impl core::default::Default for $packed::OwnerMap}"
    "$packed::{impl core::clone::Clone for $packed::OwnerMap}"
    "$packed::{impl core::clone::Clone for $packed::OwnerUndo}"
  )
  opaque=(
    leap_kernel::main
    leap_kernel::ingest::lines
    leap_kernel::parse::checkers
    leap_kernel::parse::catch_worker
    leap_kernel::parse::claim_range
    leap_kernel::parse::_::ensure_quiescent
    leap_kernel::parse::transaction::CHECKPOINTS
    leap_kernel::parse::transaction::next_checkpoint
    leap_kernel::limits::CancelToken
    leap_kernel::limits::NEVER
    leap_kernel::limits::DECLARING
    leap_kernel::limits::with_limits
    leap_kernel::limits::_::declaring
    leap_kernel::limits::_::never
    leap_kernel::limits::_::poll
    "leap_kernel::limits::{core::clone::Clone<leap_kernel::limits::CancelToken>}::_"
    leap_kernel::parse::artifact::io::section_hash
    leap_kernel::snapshot::pages
    leap_kernel::snapshot::KEPT_BASES
    leap_kernel::snapshot::path
    leap_kernel::snapshot::prune_bases
    leap_kernel::snapshot::load_mapped
    leap_kernel::snapshot::from_export_image
    leap_kernel::snapshot::BOOTSTRAP_SOURCE
    leap_kernel::snapshot::write_bootstrap
    leap_kernel::snapshot::load_bootstrap_mapped
    leap_kernel::snapshot::load_bootstrap_mapped_root
    leap_kernel::snapshot::thaw::refused
    leap_kernel::snapshot::create
    leap_kernel::snapshot::load
    leap_kernel::flat::Mapped
    "leap_kernel::flat::{core::clone::Clone<leap_kernel::flat::Mapped>}::_"
    leap_kernel::flat::observe
    leap_kernel::flat::mapped_bytes
    leap_kernel::flat::bad
    leap_kernel::flat::identity
    leap_kernel::flat::fingerprint
    leap_kernel::flat::_::into_io
    leap_kernel::flat::_::load
    leap_kernel::storage::producer
    leap_kernel::storage::packed
    leap_kernel::storage::page_cache
  )
elif [[ "$mode" == "run3" ]]; then
  opaque=(
    leap_kernel::main
    leap_kernel::ingest::lines
    leap_kernel::parse::_::submit
    leap_kernel::parse::_::finish
    leap_kernel::parse::checkers
    leap_kernel::parse::PendingBatch
    leap_kernel::limits
    leap_kernel::snapshot
    leap_kernel::snapshot::create
    leap_kernel::snapshot::write
    leap_kernel::snapshot::load
    leap_kernel::flat
    leap_kernel::storage::producer
    leap_kernel::storage::packed
    leap_kernel::storage::page_cache
    leap_kernel::parse::_::ensure_quiescent
    leap_kernel::parse::transaction::_::owns_checkpoint
  )
elif [[ "$mode" == "slice" ]]; then
  start_from=(
    --start-from=leap_kernel::parse::Input::new
    --start-from=leap_kernel::parse::Input::str_name
    --start-from=leap_kernel::parse::Input::num_name
    --start-from=leap_kernel::parse::Input::level
    --start-from=leap_kernel::parse::Input::node
    --start-from=leap_kernel::parse::Input::declare
    --start-from=leap_kernel::parse::Input::flush
    --start-from=leap_kernel::parse::Input::checkpoint
    --start-from=leap_kernel::parse::Input::commit_checkpoint
    --start-from=leap_kernel::parse::Input::rollback
    --start-from=leap_kernel::parse::Input::owns_checkpoint
    --start-from=leap_kernel::parse::Input::whnf_under
    --start-from=leap_kernel::parse::Input::infer_under
    --start-from=leap_kernel::parse::Input::is_def_eq_under
  )
  opaque=(
    leap_kernel::parse::checkers
    leap_kernel::parse::claim_range
    leap_kernel::limits
    leap_kernel::snapshot
    leap_kernel::flat
    leap_kernel::storage::producer
    leap_kernel::storage::packed
    leap_kernel::inductive::add_typed
    leap_kernel::quotient::declare
    leap_kernel::declaration::_::mutual_definition_block
  )
else
  echo "translate.sh: unknown mode '$mode'" >&2
  exit 1
fi

cd "$kernel"
"${CHARON:?}" cargo --preset=aeneas --no-code-duplication --monomorphize-mut=except-types \
  --rustc-arg=-Cdebug-assertions=no --rustc-arg=-Coverflow-checks=no \
  "--exclude=$artifact_exclusion" \
  --exclude=leap_kernel::parse::views::bootstrap \
  --exclude=leap_kernel::parse::trusted \
  "${start_from[@]}" \
  "${include[@]/#/--include=}" \
  "${opaque[@]/#/--opaque=}" \
  --include=core::result::_::and_then --dest-file "$llbc"

# Aeneas translates function bodies sequentially: in parallel the translation takes several times longer
# and uses significantly more memory (~6 GB RSS single-process).
"${AENEAS:?}" -backend lean -split-files -strict-joins -loops-to-rec -filter-trait-methods -sequential \
  -subdir Kernel -namespace Kernel \
  "${extra_aeneas[@]}" -dest "$dest" "$llbc"

norm_flags=()
[[ "$fix_codegen" -eq 1 ]] && norm_flags+=(--fix-codegen)
[[ "$keep_templates" -eq 1 ]] && norm_flags+=(--keep-templates)
python3 "$here/normalize-image.py" "$dest/Kernel" "${norm_flags[@]}"

if [[ "$dest" == "$here/lean" && "$mode" == "run3" ]]; then
  {
    echo "sources $("$here/sources-digest.sh")"
    echo "generated $("$here/generated-digest.sh")"
    echo "charon $("$CHARON" version)"
    echo "aeneas $aeneas_rev"
  } > "$here/lean/Kernel/Generated.stamp"
fi
