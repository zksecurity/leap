#!/usr/bin/env bash
# remote-run bench/gate/shard-ignored.sh OUT: the CI's run of the elaborator's tests that need the meta layer's images or
# a snapshot, which land's `cargo test` skips (#[ignore]), on one gate VM in the candidate's checkout, as validation's
# fixtures part runs them (bench/ignored-tests.sh): OUT/ignored (ignored.jsonl, ignored/TEST.log).
set -uo pipefail
bash bench/ignored-tests.sh . "$1/ignored"
