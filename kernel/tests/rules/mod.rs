//! The kernel rules of an integration test binary: the process rules are global, so each binary checks under one
//! preset, and every test configures it before its first kernel access.
use leap_kernel::limits::Rules;

/// Configure the process with `rules`; every test of a binary passes the same preset.
pub fn configure(rules: Rules) {
    leap_kernel::limits::configure(rules).expect("each test binary configures one rule set");
}
