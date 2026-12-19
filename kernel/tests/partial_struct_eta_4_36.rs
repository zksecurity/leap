//! The structure eta cases of `partial_struct_eta.rs` under Lean 4.36's rules, as its `try_eta_struct_core`: eta
//! applies only to a saturated constructor, so the four conversions that need an under-applied constructor are
//! declaration type mismatches, while function eta still decides the lambda case.
mod rules;
#[path = "partial_struct_eta/cases.rs"]
mod cases;

use leap_kernel::limits::Rules;

#[test]
fn under_applied_constructor_against_a_neutral_is_rejected() {
    rules::configure(Rules::LEAN_4_36);
    cases::assert_mismatch(cases::under_applied_constructor_against_a_neutral());
}

#[test]
fn under_applied_constructor_with_a_different_field_is_rejected() {
    rules::configure(Rules::LEAN_4_36);
    for alias in [true, false] {
        cases::assert_mismatch(cases::under_applied_constructor_with_a_different_field(alias));
    }
}

#[test]
fn constructor_missing_all_parameters_is_rejected() {
    rules::configure(Rules::LEAN_4_36);
    cases::assert_mismatch(cases::constructor_missing_all_parameters());
}

#[test]
fn field_free_constructor_missing_its_parameter_is_rejected() {
    rules::configure(Rules::LEAN_4_36);
    cases::assert_mismatch(cases::field_free_constructor_missing_its_parameter());
}

#[test]
fn constructor_missing_a_dependent_field_is_rejected() {
    rules::configure(Rules::LEAN_4_36);
    cases::assert_mismatch(cases::constructor_missing_a_dependent_field());
}

#[test]
fn under_applied_constructor_against_a_lambda() {
    rules::configure(Rules::LEAN_4_36);
    cases::under_applied_constructor_against_a_lambda().unwrap();
}

#[test]
fn saturated_constructor_against_a_neutral() {
    rules::configure(Rules::LEAN_4_36);
    cases::saturated_constructor_against_a_neutral().unwrap();
}

#[test]
fn saturated_constructor_with_a_different_field_is_rejected() {
    rules::configure(Rules::LEAN_4_36);
    cases::assert_mismatch(cases::saturated_constructor_with_a_different_field());
}
