//! Structure eta for a constructor applied to at most its parameters and fields under Lean 4.37's rules, as its
//! `try_eta_struct_core`: both sides are applied to fresh variables for the constructor application's remaining
//! binders, then its fields are compared with the projections of the other side. The cases follow Lean 4.37's
//! `tests/elab/12520_1.lean`.
mod rules;
#[path = "partial_struct_eta/cases.rs"]
mod cases;

use leap_kernel::limits::Rules;

#[test]
fn under_applied_constructor_against_a_neutral() {
    rules::configure(Rules::LEAN_4_37);
    cases::under_applied_constructor_against_a_neutral().unwrap();
}

#[test]
fn under_applied_constructor_with_a_different_field_is_rejected() {
    rules::configure(Rules::LEAN_4_37);
    for alias in [true, false] {
        cases::assert_mismatch(cases::under_applied_constructor_with_a_different_field(alias));
    }
}

#[test]
fn constructor_missing_all_parameters() {
    rules::configure(Rules::LEAN_4_37);
    cases::constructor_missing_all_parameters().unwrap();
}

#[test]
fn field_free_constructor_missing_its_parameter() {
    rules::configure(Rules::LEAN_4_37);
    cases::field_free_constructor_missing_its_parameter().unwrap();
}

#[test]
fn constructor_missing_a_dependent_field() {
    rules::configure(Rules::LEAN_4_37);
    cases::constructor_missing_a_dependent_field().unwrap();
}

#[test]
fn under_applied_constructor_against_a_lambda() {
    rules::configure(Rules::LEAN_4_37);
    cases::under_applied_constructor_against_a_lambda().unwrap();
}

#[test]
fn saturated_constructor_against_a_neutral() {
    rules::configure(Rules::LEAN_4_37);
    cases::saturated_constructor_against_a_neutral().unwrap();
}

#[test]
fn saturated_constructor_with_a_different_field_is_rejected() {
    rules::configure(Rules::LEAN_4_37);
    cases::assert_mismatch(cases::saturated_constructor_with_a_different_field());
}
