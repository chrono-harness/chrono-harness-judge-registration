//! Independent expectations for bytes of a component from std::path.
#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
mod git_facts;
#[cfg(verus_keep_ghost)]
mod impact_views;
#[cfg(verus_keep_ghost)]
mod languages;
#[cfg(verus_keep_ghost)]
#[path = "../../registration-fixture/src/lib.rs"]
mod registration_fixture;
#[cfg(verus_keep_ghost)]
#[path = "support/request_fixture.rs"]
mod request_fixture;
#[cfg(verus_keep_ghost)]
#[path = "support/runner_cli.rs"]
mod runner_cli;

#[cfg(not(verus_keep_ghost))]
use chrono_judge_registration as registration;
#[cfg(verus_keep_ghost)]
#[path = "../../judge-registration/src/lib.rs"]
mod registration;
use registration::verified_path_components as policy;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::vpanic as panic;

#[cfg(verus_keep_ghost)]
#[path = "registration_contract.rs"]
mod registration_contract;

#[cfg(verus_keep_ghost)]
mod rust_contract_source;
#[cfg(verus_keep_ghost)]
mod rust_contracts;

verus! {
#[cfg(verus_keep_ghost)]
fn query_order_and_validation_mode_keep_original_results() {
    use registration::route_views::InputValidation;
    use registration::snapshot_queries::required_pair;
    let unused = || -> (r: Result<u8, u8>) requires false, { Ok(0) };
    let failed = || -> (r: Result<u8, u8>) ensures r == Err::<u8, u8>(17), { Err(17) };
    let ready = || -> (r: Result<u8, u8>) ensures r == Ok::<u8, u8>(13), { Ok(13) };
    expect(matches!(required_pair(Err(9u8), unused), Err(9)));
    expect(matches!(required_pair(Ok(7u8), failed), Err(17)));
    expect(matches!(required_pair(Ok(7u8), ready), Ok((7, 13))));
    expect(matches!(InputValidation::Collection.validate(failed, unused), Err(17)));
    expect(matches!(InputValidation::Live.validate(unused, ready), Ok(13)));
}

#[cfg(verus_keep_ghost)]
fn registry_selection_requires_an_entry_and_preserves_the_supplied_binding() {
    use registration::facts::{RegistrySource, registry_source};
    let supplied = 71u8;
    let absent = registry_source("entry", None, Some(&supplied));
    let direct = registry_source("entry", Some(false), Some(&supplied));
    let inferred = registry_source::<u8>("entry", Some(true), None);
    let bound = registry_source("entry", Some(true), Some(&supplied));
    assert(absent matches Err(e) && e@ == "missing configuration entry"@);
    assert(direct matches Ok(RegistrySource::Direct(p)) && p@ == "entry"@);
    assert(inferred matches Ok(RegistrySource::Select(None)));
    assert(bound matches Ok(RegistrySource::Select(Some(value))) && *value == 71u8);
}

#[cfg(verus_keep_ghost)]
fn index_tags_do_not_hide_ordinary_entries() {
    use registration::wire::check_index_tag;
    broadcast use vstd::array::group_array_axioms;
    expect(check_index_tag(&[b'S']));
    expect(!check_index_tag(&[b'S', b'H']));
    expect(!check_index_tag(&[b'H']));
    expect(!check_index_tag(&[]));
    expect(!check_index_tag(&[96u8]));
    expect(check_index_tag(&[b'a']));
    expect(check_index_tag(&[b'z']));
    expect(check_index_tag(&[b'h', b'H']));
    expect(!check_index_tag(&[b'{']));
}

#[cfg(verus_keep_ghost)]
fn project_registry_schema_pairing_and_assertion_helpers() {
    use registration::schema::{
        AssertionOperationError, admit_assertion_operation, assertion_helper_owner,
        assertion_helpers_allowed, assertion_operations_nonempty, project_registry_kind,
        project_registry_language, project_registry_languages, project_registry_pair,
        project_registry_required,
    };
    use vstd::hash_set::StringHashSet;

    expect(matches!(project_registry_languages(Some(1)), Ok(false)));
    expect(matches!(project_registry_languages(Some(2)), Ok(true)));
    expect(project_registry_languages(Some(0)).is_err());
    expect(project_registry_languages(Some(3)).is_err());
    expect(project_registry_languages(None).is_err());
    let legacy_project = project_registry_required(true, false);
    let current_script = project_registry_required(false, true);
    expect(legacy_project.len() == 3 && legacy_project[1] == "kind");
    expect(current_script.len() == 4 && current_script[1] == "path" && current_script[3] == "language");
    proof {
        reveal_strlit("production"); reveal_strlit("test"); reveal_strlit("other");
        reveal_strlit(""); reveal_strlit("rust"); reveal_strlit("probe");
    }
    expect(matches!(project_registry_kind("production"), Ok(true)));
    expect(matches!(project_registry_kind("test"), Ok(false)));
    expect(project_registry_kind("other").is_err());
    expect(project_registry_language(false, None));
    expect(!project_registry_language(true, None));
    expect(!project_registry_language(true, Some("")));
    expect(project_registry_language(true, Some("rust")));

    let forward = project_registry_pair(Some(true), true, false).unwrap();
    let reverse = project_registry_pair(Some(false), false, true).unwrap();
    expect(forward == "test_project" && reverse == "tests_for");
    let wrong_project_field = project_registry_pair(Some(true), false, true).unwrap();
    expect(wrong_project_field == "test_project");
    let script = project_registry_pair(None, true, false).unwrap();
    let test_script = project_registry_pair(None, false, true).unwrap();
    expect(script == "test_script" && test_script == "tests_for");
    expect(project_registry_pair(Some(true), true, true).is_err());
    expect(project_registry_pair(Some(false), false, false).is_err());
    expect(project_registry_pair(None, false, false).is_err());
    expect(project_registry_pair(None, true, true).is_err());

    expect(!assertion_helpers_allowed(false, true));
    expect(!assertion_helpers_allowed(true, false));
    expect(assertion_helpers_allowed(true, true));
    expect(!assertion_helper_owner(0, None, "test"));
    expect(!assertion_helper_owner(1, Some("other"), "test"));
    expect(!assertion_helper_owner(2, Some("test"), "test"));
    expect(assertion_helper_owner(1, Some("test"), "test"));
    expect(!assertion_operations_nonempty(0));
    expect(assertion_operations_nonempty(1));

    let mut seen = StringHashSet::new();
    expect(matches!(admit_assertion_operation(None, &mut seen), Err(AssertionOperationError::ExpectedName)));
    expect(matches!(admit_assertion_operation(Some(""), &mut seen), Err(AssertionOperationError::ExpectedName)));
    expect(admit_assertion_operation(Some("probe"), &mut seen).is_ok());
    let repeated = admit_assertion_operation(Some("probe"), &mut seen);
    expect(matches!(repeated, Err(AssertionOperationError::Duplicate(name)) if name == "probe"));
    expect(admit_assertion_operation(Some("other"), &mut seen).is_ok());
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn registration_reports_the_most_severe_finding_and_its_protocol_exit() {
    use registration::wire::Status::{Error, Fail, Pass, Warn};
    expect(matches!(Pass.with_finding(Fail), Fail));
    expect(matches!(Fail.with_finding(Error), Error));
    expect(matches!(Error.with_finding(Fail), Error));
    expect(matches!(Warn.with_finding(Pass), Warn));
    expect(Pass.exit_code() == 0 && Warn.exit_code() == 0);
    expect(Fail.exit_code() == 1 && Error.exit_code() == 2);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn a_frozen_baseline_requires_comparison_even_during_thaw() {
    use registration::freeze::{Action, transition};
    expect(matches!(transition(true, false, true), Action::Compare));
    expect(matches!(transition(true, true, false), Action::Compare));
    expect(matches!(transition(false, false, false), Action::Freeze));
    expect(matches!(transition(false, true, true), Action::Thawed));
    expect(matches!(transition(false, true, false), Action::Reject));
}

#[cfg(verus_keep_ghost)]
fn frozen_target_requires_comparable_files_and_a_unique_requirement() {
    use registration::freeze::{allowed_target, checked_file, checked_requirement,
        regular_file, removal_allowed, unique_requirement, TargetError};
    proof {
        reveal_strlit("a"); reveal_strlit("b"); reveal_strlit("100644");
        reveal_strlit("100755"); reveal_strlit("120000");
    }
    expect(regular_file("blob", "100755") && !regular_file("blob", "120000"));
    expect(!removal_allowed(false, false) && removal_allowed(true, false));
    let same = allowed_target("a", "a", false);
    let unknown = allowed_target("b", "a", false);
    expect(matches!(same, Err(TargetError::Source)));
    expect(matches!(unknown, Err(TargetError::Unknown)));
    let frozen = Some(("100644", "a"));
    let change = checked_file(frozen, "100644", "b", false);
    let selected = checked_file(frozen, "100644", "b", true);
    let mode = checked_file(frozen, "100755", "b", true);
    expect(change.is_err() && matches!(selected, Ok(true)) && mode.is_err());
    let duplicate = unique_requirement(Some(1u8), true);
    let accepted = checked_requirement(true, true, true, true);
    let missing = checked_requirement(true, true, false, true);
    expect(duplicate.is_err() && accepted.is_ok() && missing.is_err());
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn transition_reader_and_full_planning_preserve_bound_reader_and_retirement_order() {
    use registration::ci_transition::{TransitionReader, transition_reader, full_planning};
    expect(matches!(transition_reader(Some(4u8), false), TransitionReader::Observed(4)));
    expect(matches!(transition_reader(Some(9u8), true), TransitionReader::Observed(9)));
    expect(matches!(transition_reader(None::<u8>, true), TransitionReader::Configured));
    expect(matches!(transition_reader(None::<u8>, false), TransitionReader::History));
    expect(matches!(full_planning(true, 0), Ok(true)));
    expect(matches!(full_planning(true, 1), Err(_)));
    expect(matches!(full_planning(false, 1), Ok(false)));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn workflow_removed_owner_and_optional_replacement_use_candidate_declarations() {
    use registration::workflow_views::{retired_owner, replacement_exists};
    expect(retired_owner(false, false)); expect(!retired_owner(true, false));
    expect(!retired_owner(false, true)); expect(!retired_owner(true, true));
    expect(replacement_exists(false, false).is_ok()); expect(replacement_exists(true, true).is_ok());
    expect(replacement_exists(true, false).is_err());
}

struct ConfigToken { id: u8 }
impl registration::ConfigurationEntry for ConfigToken {
    closed spec fn named(&self, config: &str) -> bool { self.id == 1 && config@ == "active"@ }
    fn matches_config(&self, config: &str) -> (yes: bool) { self.id == 1 && config == "active" }
    closed spec fn same(&self, other: &Self) -> bool { self.id == other.id }
    fn same_edge(&self, other: &Self) -> (same: bool) { self.id == other.id }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn configuration_selects_first_exact_row_and_rejects_only_active_duplicates() {
    use registration::{ConfigurationEntry, active_configuration, unique_active_edges};
    proof { reveal_strlit("active"); reveal_strlit("other"); }
    let shared = vec![ConfigToken {id: 3}, ConfigToken {id: 3}];
    let options = vec![ConfigToken {id: 3}, ConfigToken {id: 1}, ConfigToken {id: 1}];
    let a = active_configuration(&options, "active");
    assert(!options@[0].named("active") && options@[1].named("active"));
    expect(matches!(a, Some(1)));
    expect(active_configuration(&options, "other").is_none());
    let active = vec![ConfigToken {id: 5}, ConfigToken {id: 2}];
    let repeated = vec![ConfigToken {id: 5}, ConfigToken {id: 2}, ConfigToken {id: 5}];
    let cross = vec![ConfigToken {id: 2}, ConfigToken {id: 3}];
    let ok = unique_active_edges(&shared, &active);
    let duplicate = unique_active_edges(&shared, &repeated);
    let duplicate_shared = unique_active_edges(&shared, &cross);
    assert forall|i: int| 0 <= i < active.len() implies #[trigger] registration::edge_is_new(shared@, active@, i) by {
        if i == 0 { assert(active@[i].id == 5); } else { assert(active@[i].id == 2); }
    }
    assert(repeated@[0].same(&repeated@[2]));
    assert(shared@[0].same(&cross@[1]));
    assert(!registration::edge_is_new(shared@, repeated@, 2));
    assert(!registration::edge_is_new(shared@, cross@, 1));
    expect(ok && !duplicate && !duplicate_shared);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn collection_replies_keep_units_planning_or_original_error_and_match_scope() {
    use registration::impact_views::gzip_reply;
    expect(gzip_reply(Some("impact-views-v1"), true));
    expect(!gzip_reply(Some("impact-views-v1"), false));
    expect(!gzip_reply(Some("filemap-view-v1"), true));
    expect(!gzip_reply(None, true));
    use registration::impact_views::{CollectionOutcome, collection_outcome, scope_matches, migration_units_match};
    expect(matches!(collection_outcome(Some(3u8), Err::<u8, _>(9u8)), CollectionOutcome::Needed(3)));
    expect(matches!(collection_outcome(None::<u8>, Err::<u8, _>(9u8)), CollectionOutcome::Error(9)));
    expect(matches!(collection_outcome(Some(3u8), Ok::<u8, u8>(7)), CollectionOutcome::Ready(7)));
    expect(matches!(collection_outcome(None::<u8>, Ok::<u8, u8>(7)), CollectionOutcome::Ready(7)));
    expect(scope_matches(true, false, false));
    expect(scope_matches(true, true, true));
    expect(!scope_matches(false, false, true));
    expect(!scope_matches(true, true, false));
    let a = "a".to_owned();
    let b = "b".to_owned();
    proof { reveal_strlit("a"); reveal_strlit("b"); }
    let units = vec![a.clone(), b.clone()];
    let exchanged = vec![b.clone(), a.clone()];
    let shorter = vec![a];
    expect(migration_units_match(&units, &units));
    let swapped = migration_units_match(&units, &exchanged);
    assert(units@[0]@ != exchanged@[0]@);
    expect(!swapped);
    expect(!migration_units_match(&units, &shorter));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn fixed_unit_assignments_preserve_candidate_base_and_first_error() {
    use registration::collection::assignments;
    let old = || -> (out: Result<u8, u8>) ensures out == Ok::<u8, u8>(7) { Ok(7u8) };
    let rejected = || -> (out: Result<u8, u8>) ensures out == Err::<u8, u8>(3) { Err(3u8) };
    expect(matches!(assignments(Ok(5), true, true, old), Ok((5, Some(7)))));
    expect(matches!(assignments(Ok(5), false, true, rejected), Ok((5, None))));
    expect(matches!(assignments(Ok(5), true, false, rejected), Ok((5, None))));
    expect(matches!(assignments(Err(9), true, true, rejected), Err(9)));
    expect(matches!(assignments(Ok(5), true, true, rejected), Err(3)));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn full_registry_checks_each_declared_selection_field() {
    use registration::registry_selection_matches as selected;
    expect(selected(false, false, false, false, false, false, false));
    expect(selected(true, true, true, true, true, true, true));
    expect(!selected(true, false, true, true, true, true, true));
    expect(!selected(true, true, false, true, true, true, true));
    expect(!selected(true, true, true, false, true, true, true));
    expect(!selected(true, true, true, true, false, true, true));
    expect(!selected(true, true, true, true, true, false, true));
    expect(!selected(true, true, true, true, true, true, false));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn full_registry_requires_both_roots_digest_and_exact_disk_bytes() {
    use registration::{admitted_registration, registry_binding_matches, registry_bytes_match};
    proof { reveal_strlit("expected"); reveal_strlit("different"); }
    expect(registry_binding_matches("expected", "expected", true, true));
    expect(!registry_binding_matches("different", "expected", true, true));
    expect(!registry_binding_matches("expected", "expected", false, true));
    expect(!registry_binding_matches("expected", "expected", true, false));
    let original: &[u8] = &[123, 125, 10];
    let changed_byte: &[u8] = &[123, 125, 32];
    let (removed_byte, _) = original.split_at(2);
    expect(registry_bytes_match(original, original));
    expect(!registry_bytes_match(original, changed_byte));
    expect(!registry_bytes_match(original, removed_byte));
    expect(matches!(admitted_registration(true, true, 7u8), Some(7)));
    expect(admitted_registration(false, true, 7u8).is_none());
    expect(admitted_registration(true, false, 7u8).is_none());
}

#[cfg(verus_keep_ghost)]
fn full_context_requires_fixed_identities_operation_and_supported_mode() {
    use registration::{admit_push_preparation, context_identity_matches, context_mode_matches};
    proof {
        reveal_strlit("base"); reveal_strlit("head"); reveal_strlit("validate.delta");
        reveal_strlit("check"); reveal_strlit("delivery"); reveal_strlit("integration");
    }
    let base = Some("base");
    let head = Some("head");
    let operation = Some("validate.delta");
    expect(context_identity_matches(true, base, head, base, operation, "base", "head"));
    expect(!context_identity_matches(false, base, head, base, operation, "base", "head"));
    expect(!context_identity_matches(true, head, head, base, operation, "base", "head"));
    expect(!context_identity_matches(true, base, base, base, operation, "base", "head"));
    expect(!context_identity_matches(true, base, head, head, operation, "base", "head"));
    expect(!context_identity_matches(true, base, head, base, Some("check"), "base", "head"));
    expect(!context_identity_matches(true, base, head, base, None, "base", "head"));
    expect(context_mode_matches(false, None));
    expect(context_mode_matches(true, Some("integration")));
    expect(context_mode_matches(true, Some("delivery")));
    expect(!context_mode_matches(true, Some("check")));
    expect(!context_mode_matches(true, None));
    expect(admit_push_preparation(true, true, true, true, true));
    expect(registration::admit_registered_push(true, true, true, true));
    expect(!registration::admit_registered_push(false, true, true, true));
    expect(!registration::admit_registered_push(true, false, true, true));
    expect(!registration::admit_registered_push(true, true, false, true));
    expect(!registration::admit_registered_push(true, true, true, false));
    expect(!admit_push_preparation(false, true, true, true, true));
    expect(!admit_push_preparation(true, false, true, true, true));
    expect(!admit_push_preparation(true, true, false, true, true));
    expect(!admit_push_preparation(true, true, true, false, true));
    expect(!admit_push_preparation(true, true, true, true, false));
}

#[cfg(verus_keep_ghost)]
fn first_inventory_requires_all_proposed_documents_and_inactive_enforcement() {
    use registration::initial::initial_state;
    broadcast use vstd::array::group_array_axioms;
    proof { reveal_strlit("proposed"); reveal_strlit("active"); reveal_strlit("not-implemented"); }
    let pending = Some("proposed");
    let statuses = [pending; 5];
    let accepted = initial_state(statuses, Some("not-implemented"));
    let active = initial_state(statuses, Some("active"));
    let absent = initial_state(statuses, None);
    assert(accepted && !active && !absent);
    for i in 0..5usize {
        let mut changed = statuses;
        changed[i] = Some("active");
        assert(changed@[i as int] == Some("active"));
        assert(!registration::facts::same_text(changed@[i as int], "proposed"));
        let accepted = initial_state(changed, Some("not-implemented"));
        assert(!accepted);
    }
}

#[cfg(verus_keep_ghost)]
fn document_lookup_preserves_the_path_and_its_bytes() {
    use registration::registrations::registered_document;
    let original = 73u8;
    let fetch = |p: &str| -> (r: Option<&u8>) ensures
        r == (if p@ == "registered"@ { Some(&original) } else { None }),
    { if p == "registered" { Some(&original) } else { None } };
    proof { reveal_strlit("other"); reveal_strlit("registered"); }
    let good = registered_document(Some("registered"), fetch);
    let absent = registered_document(Some("other"), fetch);
    let no_path = registered_document(None, fetch);
    assert(good == Ok::<_, &str>(&original));
    assert(absent matches Err(e) && e@ == "missing registry bytes"@);
    assert(no_path matches Err(e) && e@ == "missing registry path"@);
}

#[cfg(verus_keep_ghost)]
fn worktree_requires_validation_before_accepting_its_declared_filemap() {
    use registration::worktree::admitted_filemap;
    let accepted = admitted_filemap(Ok(()), Some("map.json"));
    let absent = admitted_filemap(Ok(()), None);
    let wrong = admitted_filemap(Err("config error".to_string()), Some("map.json"));
    let both = admitted_filemap(Err("config error".to_string()), None);
    assert(accepted == Ok::<_, String>("map.json"));
    assert(absent matches Err(e) && e@ == "missing filemap registry path"@);
    assert(wrong matches Err(e) && e@ == "config error"@);
    assert(both matches Err(e) && e@ == "config error"@);
}

#[cfg(verus_keep_ghost)]
fn omitted_units_skip_the_reader_and_declared_units_preserve_its_outcome() {
    use registration::collection::declared_units;
    let unused = || -> (r: Result<Option<u8>, u8>) requires false, { Ok(None) };
    let units = || -> (r: Result<Option<u8>, u8>) ensures r == Ok::<_,u8>(Some(81u8)), { Ok(Some(81)) };
    let failed = || -> (r: Result<Option<u8>, u8>) ensures r == Err::<Option<u8>,_>(15u8), { Err(15) };
    let absent = declared_units(false, unused);
    let present = declared_units(true, units);
    let error = declared_units(true, failed);
    assert(absent == Ok::<Option<u8>, u8>(None));
    assert(present == Ok::<_, u8>(Some(81u8)));
    assert(error == Err::<Option<u8>, _>(15u8));
}

#[cfg(verus_keep_ghost)]
fn input_projection_checks_the_source_before_reading_required_files() {
    use registration::inputs::{endpoint_files, missing_required_file, start_projection};
    let unused = || -> (r: Result<u8, u8>) requires false, { Ok(0) };
    let invalid = || -> (r: Result<u8, u8>) ensures r == Err::<u8, u8>(13), { Err(13) };
    let valid = || -> (r: Result<u8, u8>) ensures r == Ok::<u8, u8>(17), { Ok(17) };
    let null = start_projection(false, unused);
    let failed = start_projection(true, invalid);
    let checked = start_projection(true, valid);
    assert(null == Ok::<Option<u8>, u8>(None) && failed == Err::<Option<u8>, u8>(13));
    assert(checked == Ok::<Option<u8>, u8>(Some(17)));
    let optional = endpoint_files::<u8>(false, None);
    let mandatory = endpoint_files::<u8>(true, None);
    let malformed = endpoint_files::<u8>(false, Some(None));
    assert(optional == Ok::<Option<u8>, &str>(None));
    assert(mandatory matches Err(e) && e@ == "effective input files missing"@);
    assert(malformed matches Err(e) && e@ == "invalid effective input files"@);
    let retired = missing_required_file(false, true, true);
    let active = missing_required_file(false, false, true);
    let present = missing_required_file(true, false, false);
    assert(!retired && active && !present);
}

#[cfg(verus_keep_ghost)]
fn exact_lengths_and_schema_selection_preserve_wire_semantics() {
    use registration::inputs::{schema_pair, valid_length, project_file, identity_for};
    let max = 9007199254740991u64;
    let large = 9007199254740992u64;
    let safe = valid_length(false, Some(max), None);
    let ambiguous = valid_length(false, Some(large), None);
    let canonical = valid_length(true, None, Some((large, true)));
    let padded = valid_length(true, None, Some((large, false)));
    let small_text = valid_length(true, None, Some((max, true)));
    assert(safe.is_ok() && canonical.is_ok());
    assert(ambiguous.is_err() && padded.is_err() && small_text.is_err());
    let old = schema_pair(Some(2), Some(1));
    let new = schema_pair(Some(1), Some(5));
    let legacy = schema_pair(None, Some(1));
    assert(old@ == "chrono-effective-inputs/v2"@ && new@ == old@);
    assert(legacy@ == "chrono-effective-inputs/v1"@);
    let skipped = project_file(true, true, true);
    let current = project_file(true, false, true);
    let unrelated = project_file(false, false, false);
    assert(!skipped && current && !unrelated);
    let exact = || -> (v: u8) ensures v == 2, { 2 };
    let unscoped = || -> (v: u8) ensures v == 1, { 1 };
    let forbidden = || -> (v: u8) requires false, { 0 };
    let v2 = identity_for(true, exact, forbidden);
    let v1 = identity_for(false, forbidden, unscoped);
    assert(v2 == 2 && v1 == 1);
}

#[cfg(verus_keep_ghost)]
fn validation_keeps_the_original_failure_and_reports_a_lone_close_error() {
    use registration::inputs::finish_validation;
    let absent = |_s: u8| -> (v: Result<(), u8>) requires false, { Ok(()) };
    let failed = |s: u8| -> (v: Result<(), u8>) ensures v == Err::<(), u8>(s), { Err(s) };
    let success = |_s: u8| -> (v: Result<(), u8>) ensures v == Ok::<(), u8>(()), { Ok(()) };
    let no_session = finish_validation(Ok(7u8), None, absent);
    let good = finish_validation(Ok(7u8), Some(4u8), success);
    let close_error = finish_validation(Ok(7u8), Some(4u8), failed);
    let both = finish_validation(Err::<u8, _>(5u8), Some(4u8), failed);
    assert(no_session == Ok::<u8,u8>(7) && good == no_session);
    assert(close_error == Err::<u8,u8>(4) && both == Err::<u8,u8>(5));
}

#[cfg(verus_keep_ghost)]
fn coverage_marks_required_rows_only_once() {
    use registration::input_coverage::admit_row;
    let not_registered = || -> (inserted: bool) requires false, { true };
    let new_row = || -> (inserted: bool) ensures inserted, { true };
    let already_present = || -> (inserted: bool) ensures !inserted, { false };
    let unknown = admit_row(false, not_registered);
    let first = admit_row(true, new_row);
    let duplicate = admit_row(true, already_present);
    assert(first && !duplicate && !unknown);
}

#[cfg(verus_keep_ghost)]
fn dispatch_and_delta_keep_endpoint_asymmetry() {
    use registration::entry::{route, Route, Query, InputView};
    use registration::{delta_gaps, affected_project, missing_reference, publication_status};
    let query = route(Some("filemap-tree-view-v1"), false);
    let view = route(Some("test-bindings-v1"), false);
    let extra = route(Some("test-bindings-v1"), true);
    let other = route(Some("rust-contracts"), false);
    assert(query == Route::Query(Query::FilemapTreeView));
    assert(view == Route::InputView(InputView::TestBindings));
    assert(extra == Route::Protocol && other == Route::Protocol);
    let deleted = delta_gaps("D", true, false);
    let moved = delta_gaps("M", false, true);
    let absent = delta_gaps("M", false, false);
    assert(deleted == (false,false) && moved == (false,false) && absent == (true,true));
    let dormant = affected_project(false, true, false, false, false, false);
    let lost = affected_project(false, true, false, true, false, false);
    let existing = missing_reference(false, true, false, false);
    let removed = missing_reference(false, true, true, false);
    assert(!dormant && lost && !existing && removed);
    let failed = publication_status(false, Some("active"));
    let first = publication_status(true, Some("proposed"));
    let active = publication_status(true, Some("active"));
    assert(failed.is_none() && first == Some("none") && active == Some("enabled"));
}

#[cfg(verus_keep_ghost)]
fn negotiated_queries_preserve_local_limits_and_failed_preparation() {
    use registration::entry::{classification_limit, response_bytes, Query};
    use registration::runner_session::{optional_exchange, finish_exchange};
    let ci = response_bytes(&Query::CiTransition, false);
    let collect = response_bytes(&Query::ImpactViews, true);
    let view = response_bytes(&Query::ImpactViews, false);
    assert(ci == 134217728 && collect == 134217728 && view == 268435456);
    let forward = classification_limit("prepare-command-v1");
    let direct = classification_limit("classification-inputs-v1");
    assert(forward == Ok::<u64, &str>(268435456));
    assert(direct == Ok::<u64, &str>(67108864));
    let unused = || -> (r: Result<u8, String>) requires false, { Ok(0) };
    let failed = || -> (r: Result<u8, String>) ensures r matches Err(e) && e@ == "refused"@,
        { Err("refused".to_string()) };
    let closed = optional_exchange(false, unused);
    let rejected = optional_exchange(true, failed);
    assert(closed == Ok::<Option<u8>, String>(None));
    assert(rejected matches Err(e) && e@ == "refused"@);
    let skip = |_:u8, _:Vec<u8>| -> (r: Result<Vec<u8>, String>) requires false, { Ok(Vec::new()) };
    let original = finish_exchange(None, vec![2u8, 5u8], skip);
    assert(original matches Ok(v) && v@ == seq![2u8, 5u8]);
}

#[cfg(verus_keep_ghost)]
fn command_replies_preserve_limits_and_failures() {
    use registration::entry::{bounded_request, diagnostic_exit, contract_exit};
    let bytes = vec![1u8, 2u8];
    let full = bounded_request(bytes, 2);
    let excess = bounded_request(vec![1u8, 2u8], 1);
    assert(full matches Ok(v) && v@ == seq![1u8, 2u8]);
    assert(excess == Err::<Vec<u8>, usize>(1));
    let clean = contract_exit(0);
    let failed = contract_exit(1);
    assert(clean == 0 && failed == 1);
    let hidden = diagnostic_exit(failed, Some(0));
    let preserved = diagnostic_exit(failed, Some(1));
    let error = diagnostic_exit(clean, Some(2));
    let signal = diagnostic_exit(clean, None);
    assert(hidden.is_none() && preserved == Some(1u8) && error == Some(2u8) && signal.is_none());
}

#[cfg(verus_keep_ghost)]
fn command_requires_the_named_protocol_and_exact_arity() {
    use registration::entry::{command, Action};
    broadcast use vstd::array::group_array_axioms;
    proof {
        reveal_strlit("--protocol"); reveal_strlit("rust-contracts"); reveal_strlit("filemap");
        reveal_strlit("initial"); reveal_strlit("current"); reveal_strlit("unknown");
    }
    let first = ["--protocol".to_string(), "initial".to_string()];
    let other = ["--protocol".to_string(), "current".to_string()];
    let bad = ["--protocol".to_string(), "unknown".to_string()];
    let extra = ["--protocol".to_string(), "current".to_string(), "extra".to_string()];
    let a = command(&first, "initial", "current");
    let b = command(&other, "initial", "current");
    let c = command(&bad, "initial", "current");
    let d = command(&extra, "initial", "current");
    assert(a == Action::Protocol(true) && b == Action::Protocol(false));
    assert(c == Action::Invalid && d == Action::Invalid);
}

#[cfg(verus_keep_ghost)]
fn contract_arguments_preserve_scope_and_candidate() {
    use registration::entry::contract_arguments;
    broadcast use vstd::array::group_array_axioms;
    proof { reveal_strlit("--candidate"); reveal_strlit("unit"); }
    let scoped = ["config".to_string(), "unit".to_string(), "--candidate".to_string(), "oid".to_string()];
    let full = ["config".to_string(), "--candidate".to_string(), "oid".to_string()];
    let incomplete = ["config".to_string(), "--candidate".to_string()];
    let repeated = ["config".to_string(), "--candidate".to_string(), "--candidate".to_string(), "oid".to_string()];
    let a = contract_arguments(&scoped);
    let b = contract_arguments(&full);
    let c = contract_arguments(&incomplete);
    let d = contract_arguments(&repeated);
    assert(a matches Ok((config, Some(unit), Some(oid)))
        && config@ == "config"@ && unit@ == "unit"@ && oid@ == "oid"@);
    assert(b matches Ok((config, None, Some(oid))) && config@ == "config"@ && oid@ == "oid"@);
    assert(c.is_err() && d.is_err());
}

#[cfg(verus_keep_ghost)]
fn classification_requires_exactly_one_selector() {
    use registration::entry::classification_selector;
    proof { reveal_strlit("classification-inputs-v1"); reveal_strlit("classification-views-v1"); }
    let named = Some("classification-inputs-v1");
    let allowed = classification_selector(named, Some(83u8), 0);
    let absent = classification_selector(named, None::<u8>, 0);
    let extra = classification_selector(named, Some(83u8), 1);
    let different = classification_selector(Some("classification-views-v1"), Some(83u8), 0);
    let unnamed = classification_selector(None, Some(83u8), 0);
    assert(allowed == Some(Ok::<u8, &str>(83u8)));
    assert(absent matches Some(Err(e)) && e@ == "E_USAGE: classification-inputs-v1 SELECTOR"@);
    assert(extra matches Some(Err(e)) && e@ == "E_USAGE: classification-inputs-v1 SELECTOR"@);
    assert(different.is_none() && unnamed.is_none());
}

#[cfg(verus_keep_ghost)]
fn document_selection_preserves_a_known_document_and_requests_an_unknown_one() {
    use registration::classification_inputs::selected_document;
    let value = 16u8;
    let known = selected_document(true, false, Some(&value));
    let read = selected_document::<u8>(true, false, None);
    let missing = selected_document(false, false, Some(&value));
    let repeated = selected_document(true, true, Some(&value));
    assert(known == Ok::<_, ()>(Some(&value)));
    assert(read == Ok::<Option<&u8>, _>(None));
    assert(missing == Err::<Option<&u8>, _>(()) && repeated == Err::<Option<&u8>, _>(()));
}

#[cfg(verus_keep_ghost)]
fn runner_requires_a_complete_line_and_no_trailing_bytes() {
    use registration::runner_session::{response_body, session_end};
    let empty = response_body(Vec::new());
    let incomplete = response_body(vec![b'{', b'}']);
    let complete = response_body(vec![b'{', b'}', b'\n']);
    assert(empty.is_err() && incomplete.is_err());
    assert(complete matches Ok(v) && v@ == seq![b'{', b'}']);
    let never = || -> (s: String) requires false, { String::new() };
    let failed = || -> (s: String) ensures s@ == "status"@, { "status".to_string() };
    let clean = session_end(0, true, never);
    let extra = session_end(1, false, never);
    let error = session_end(0, false, failed);
    assert(clean.is_ok());
    assert(extra matches Err(e) && e@ == "E_PROTOCOL: trailing runner response"@);
    assert(error matches Err(e) && e@ == "status"@);
}

#[cfg(verus_keep_ghost)]
fn runner_query_preserves_child_failure_before_write_failure_and_decode() {
    use registration::runner_session::{failure_message, query_result};
    let child = || -> (e: u8) ensures e == 8, { 8 };
    let unused = || -> (e: u8) requires false, { 0 };
    let never = || -> (out: Result<u8, u8>) requires false, { Ok(0) };
    let reply = || -> (out: Result<u8, u8>) ensures out == Ok::<u8, u8>(31), { Ok(31) };
    let both = query_result(false, Err(5u8), child, never);
    let write = query_result(true, Err(5u8), unused, never);
    let good = query_result(true, Ok(()), unused, reply);
    assert(both == Err::<u8, u8>(8) && write == Err::<u8, u8>(5) && good == Ok::<u8, u8>(31));
    let fallback = || -> (s: String) ensures s@ == "status"@, { "status".to_string() };
    let forbidden = || -> (s: String) requires false, { String::new() };
    proof { reveal_strlit("original"); }
    let status = failure_message(String::new(), fallback);
    let detail = failure_message("original".to_string(), forbidden);
    assert(status@ == "status"@ && detail@ == "original"@);
}

#[cfg(verus_keep_ghost)]
fn command_record_keeps_the_unmodified_payload_after_one_header_line() {
    use registration::runner_session::command_input;
    broadcast use vstd::array::group_array_axioms;
    let mut header = Vec::new(); header.push(b'{'); header.push(b'}');
    let empty = command_input(header.clone(), &[]);
    let payload = [0u8, b'\n', 255u8];
    let framed = command_input(header, &payload);
    assert(empty@ =~= seq![b'{', b'}', b'\n']);
    assert(framed@ =~= seq![b'{', b'}', b'\n', 0u8, b'\n', 255u8]);
}

#[cfg(verus_keep_ghost)]
fn protocol_reports_the_original_invalid_field_and_preserves_both_limits() {
    use registration::schema::registration_limits;
    let accepted = registration_limits(Some(17), Some(455));
    let both_bad = registration_limits(None, Some(0));
    let no_time = registration_limits(Some(0), Some(455));
    let no_space = registration_limits(Some(17), None);
    let zero_space = registration_limits(Some(17), Some(0));
    assert(accepted == Ok::<_, &str>((17u64, 455u64)));
    assert(both_bad matches Err(e) && e@ == "invalid protocol timeout_seconds"@);
    assert(no_time matches Err(e) && e@ == "invalid protocol timeout_seconds"@);
    assert(no_space matches Err(e) && e@ == "invalid protocol stdout_limit_bytes"@);
    assert(zero_space matches Err(e) && e@ == "invalid protocol stdout_limit_bytes"@);
}

#[cfg(verus_keep_ghost)]
fn input_view_requires_all_three_original_identities() {
    use registration::facts::InputViewIdentity;
    let id = InputViewIdentity { base: "base", candidate: "head", registry: "digest" };
    proof { reveal_strlit("base"); reveal_strlit("head"); reveal_strlit("digest"); }
    let actual = id.matches(Some("base"), Some("head"), Some("digest"));
    assert(actual);
    let actual = id.matches(Some("head"), Some("base"), Some("digest"));
    assert(!actual);
    let actual = id.matches(Some("base"), Some("base"), Some("digest"));
    assert(!actual);
    let actual = id.matches(Some("base"), Some("head"), Some("head"));
    assert(!actual);
    let actual = id.matches(None, Some("head"), Some("digest"));
    assert(!actual);
    let actual = id.matches(Some("base"), None, Some("digest"));
    assert(!actual);
    let actual = id.matches(Some("base"), Some("head"), None);
    assert(!actual);
}

#[cfg(verus_keep_ghost)]
fn routes_bind_the_context_before_choosing_the_input_evidence() {
    use registration::route_views::{input_validation, InputValidation};
    proof { reveal_strlit("context"); reveal_strlit("other"); }
    let live = input_validation(true, Some("context"), "context", false);
    assert(live == Ok::<_, &str>(InputValidation::Live));
    let collect = input_validation(true, Some("context"), "context", true);
    assert(collect == Ok::<_, &str>(InputValidation::Collection));
    let changed = input_validation(true, Some("other"), "context", false);
    let missing = input_validation(true, None, "context", true);
    let unbound = input_validation(false, Some("context"), "context", true);
    assert(changed matches Err(e) && e@ == "route input registration view binding mismatch"@);
    assert(missing matches Err(e) && e@ == "route input registration view binding mismatch"@);
    assert(unbound matches Err(e) && e@ == "route input registration view binding mismatch"@);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn native_unit_evidence_needs_the_admitted_source_and_original_view() {
    use registration::project_views::source_unit_matches;
    expect(source_unit_matches(true, true, true, true));
    expect(!source_unit_matches(false, true, true, true));
    expect(!source_unit_matches(true, false, true, true));
    expect(!source_unit_matches(true, true, false, true));
    expect(!source_unit_matches(true, true, true, false));
}

#[cfg(verus_keep_ghost)]
fn executor_sees_projects_and_scripts_but_excludes_lookalikes() {
    use registration::project_views::project_owner;
    broadcast use vstd::array::group_array_axioms;
    let project = [b'p', b'r', b'o', b'j', b'e', b'c', b't', b':', b'a'];
    let script = [b's', b'c', b'r', b'i', b'p', b't', b':', b'b'];
    let lookalike = [b's', b'c', b'r', b'i', b'p', b't', b's', b':', b'b'];
    let short = [b'p', b'r', b'o', b'j', b'e', b'c', b't'];
    let unrelated = [b't', b'e', b's', b't', b':', b'a'];
    assert(project@.take(8) =~= seq![b'p', b'r', b'o', b'j', b'e', b'c', b't', b':']);
    assert(script@.take(7) =~= seq![b's', b'c', b'r', b'i', b'p', b't', b':']);
    assert(lookalike@[6] != b':');
    let included = project_owner(&project);
    assert(included);
    let included = project_owner(&script);
    assert(included);
    let included = project_owner(&lookalike);
    assert(!included);
    let included = project_owner(&short);
    assert(!included);
    let included = project_owner(&unrelated);
    assert(!included);
}

#[cfg(verus_keep_ghost)]
fn replacement_and_joint_removal_use_the_matching_validator_and_return_original_failures() {
    use registration::transition::decide_retirement;
    let valid = |_to: &u8| -> (r: Result<(), u8>) ensures r == Ok::<(), u8>(()), { Ok(()) };
    let missing = |_to: &u8| -> (r: Result<(), u8>) ensures r == Err::<(), u8>(8), { Err(8) };
    let never_replace = |_to: &u8| -> (r: Result<(), u8>) requires false, { Ok(()) };
    let joint = || -> (r: Result<(), u8>) ensures r == Ok::<(), u8>(()), { Ok(()) };
    let unpaired = || -> (r: Result<(), u8>) ensures r == Err::<(), u8>(13), { Err(13) };
    let never_joint = || -> (r: Result<(), u8>) requires false, { Ok(()) };
    let to = 37u8;
    let accepted = decide_retirement(Some(&to), valid, never_joint);
    assert(accepted == Ok::<_, u8>(Some(&to)));
    let rejected = decide_retirement(Some(&to), missing, never_joint);
    assert(rejected == Err::<Option<&u8>, _>(8u8));
    let accepted = decide_retirement(None, never_replace, joint);
    assert(accepted == Ok::<_, u8>(None::<&u8>));
    let rejected = decide_retirement(None, never_replace, unpaired);
    assert(rejected == Err::<Option<&u8>, _>(13u8));
}

#[cfg(verus_keep_ghost)]
fn workflow_reports_only_missing_baseline_tests() {
    use registration::workflow_views::{test_change, TestChange};
    broadcast use vstd::array::group_array_axioms;
    let baseline_test = [b't', b'e', b's', b't', b':', b'a'];
    let ordinary_node = [b't', b'e', b's', b't', b's', b':', b'a'];
    assert(baseline_test@.take(5) =~= seq![b't', b'e', b's', b't', b':']);
    assert(ordinary_node@[4] != b':');
    let present = || -> (found: bool) ensures found, { true };
    let missing = || -> (found: bool) ensures !found, { false };
    let ordinary = test_change(&ordinary_node, missing);
    assert(ordinary == TestChange::Other);
    let retained = test_change(&baseline_test, present);
    assert(retained == TestChange::Present);
    let removed = test_change(&baseline_test, missing);
    assert(removed == TestChange::Removed);
}

#[cfg(verus_keep_ghost)]
fn workflow_keeps_independent_reports_and_skips_inapplicable_work() {
    use registration::workflow_views::{owner_report, test_reports, workflow_changes, TestChange};
    let never = || -> (out: u8) requires false, { 0 };
    let conflict = || -> (out: u8) ensures out == 3, { 3 };
    let invalid = || -> (out: u8) ensures out == 8, { 8 };
    let ordinary = test_reports(TestChange::Other, 2, never, never);
    assert(ordinary == (None::<u8>, None::<u8>));
    let retained = test_reports(TestChange::Present, 2, conflict, never);
    assert(retained == (Some(3u8), None::<u8>));
    let unique = test_reports(TestChange::Removed, 1, never, invalid);
    assert(unique == (None::<u8>, Some(8u8)));
    let both = test_reports(TestChange::Removed, 2, conflict, invalid);
    assert(both == (Some(3u8), Some(8u8)));
    let test = owner_report(true, false, never);
    let retained_owner = owner_report(false, true, never);
    let removed_owner = owner_report(false, false, invalid);
    assert(test.is_none() && retained_owner.is_none() && removed_owner == Some(8u8));
    let unit = workflow_changes(true, 7u8, never);
    assert(unit == 7);
    let full = workflow_changes(false, 7u8, invalid);
    assert(full == 8);
}

#[cfg(verus_keep_ghost)]
fn historical_owner_lookup_preserves_the_registry_and_kind() {
    use registration::workflow_views::{owner_rows, Owner};
    let project = |k: &'static str, p: &'static str, c: &'static str| -> (out: u8)
        requires k@ == "project"@, p@ == "project:"@, c@ == "projects"@,
        ensures out == 1, { 1 };
    let script = |k: &'static str, p: &'static str, c: &'static str| -> (out: u8)
        requires k@ == "script"@, p@ == "script:"@, c@ == "scripts"@,
        ensures out == 2, { 2 };
    let no_nodes = |_k: &'static str, _p: &'static str, _c: &'static str| -> (out: u8)
        requires false, { 0 };
    let no_judges = || -> (out: u8) requires false, { 0 };
    let judges = || -> (out: u8) ensures out == 3, { 3 };
    let a = owner_rows(Owner::Project, project, no_judges);
    let b = owner_rows(Owner::Script, script, no_judges);
    let c = owner_rows(Owner::Judge, no_nodes, judges);
    assert(a == 1 && b == 2 && c == 3);
}

#[cfg(verus_keep_ghost)]
fn migration_reports_are_bound_to_ordered_units() {
    use registration::test_retirements::migration_original;
    broadcast use vstd::array::group_array_axioms;
    proof { reveal_strlit("a"); reveal_strlit("b"); }
    let names = ["a".to_string(), "b".to_string()];
    let reversed = ["b".to_string(), "a".to_string()];
    let short = ["a".to_string()];
    let receipt = 77u8;
    let valid = migration_original(Some((&names, &receipt)), &names);
    let mismatch = migration_original(Some((&names, &receipt)), &reversed);
    let partial = migration_original(Some((&names, &receipt)), &short);
    let absent = migration_original::<u8>(None, &names);
    assert(valid == Ok::<_, &str>(&receipt));
    assert(mismatch.is_err() && partial.is_err());
    assert(absent matches Err(e) && e@ == "missing original migration inputs for the selected units"@);
}

#[cfg(verus_keep_ghost)]
fn worktree_does_not_replace_an_empty_snapshot_with_a_direct_read() {
    use registration::worktree::snapshot_source;
    let from_tree = |count: usize| -> (value: usize) ensures value == count, { count };
    let no_tree = |_count: usize| -> (value: usize) requires false, { 0 };
    let fallback = || -> (value: usize) ensures value == 19, { 19 };
    let forbidden = || -> (value: usize) requires false, { 0 };
    let empty = snapshot_source(Some(0usize), from_tree, forbidden);
    let direct = snapshot_source(None, no_tree, fallback);
    assert(empty == 0 && direct == 19);
}

#[cfg(verus_keep_ghost)]
fn collection_queries_require_both_the_checkout_and_the_collection_scope() {
    use registration::test_retirements::read_collection;
    let no_read = || -> (r: Result<u8, String>) requires false, { Ok(0) };
    let wrong_checkout = read_collection(false, true, no_read);
    let wrong_scope = read_collection(true, false, no_read);
    assert(wrong_checkout matches Err(e) && e@ == "route collection requires this checkout and a collection scope"@);
    assert(wrong_scope matches Err(e) && e@ == "route collection requires this checkout and a collection scope"@);
    let underlying = || -> (r: Result<u8, String>) ensures r matches Err(e) && e@ == "original"@, { Err("original".to_string()) };
    let failed = read_collection(true, true, underlying);
    assert(failed matches Err(e) && e@ == "original"@);
    let success = || -> (r: Result<u8, String>) ensures r == Ok::<u8, String>(41), { Ok(41) };
    let resolved = read_collection(true, true, success);
    assert(resolved == Ok::<u8, String>(41));
}

#[cfg(verus_keep_ghost)]
fn git_reader_checks_the_requested_endpoint_and_only_returns_a_finished_observation() {
    use registration::historical_git::*;
    expect(session_bound(None, true).is_ok());
    expect(session_bound(Some(true), false).is_err());
    expect(endpoint_for(false, "a", "a", Some("a")).is_err());
    expect(endpoint_for(true, "a", "a", Some("a")).unwrap() == "candidate");
    expect(endpoint_for(true, "b", "a", Some("b")).unwrap() == "base");
    expect(endpoint_for(true, "b", "a", None).is_err());
    let forbidden = || -> (out: Result<u8, String>) requires false, { Ok(0) };
    expect(checkout("base", forbidden).is_err());
    let value = 8u8;
    expect(original_selection(false, Some(&value)).is_none());
    expect(original_selection(true, Some(&value)).is_some());
    expect(same_snapshot(true, "a", "a", true).is_ok());
    expect(same_snapshot(true, "a", "b", true).is_err());
    expect(same_snapshot(false, "a", "a", true).is_err());
    expect(same_snapshot(true, "a", "a", false).is_err());
    expect(observation(true, 7u8).is_none());
    expect(observation(false, 7u8) == Some(7u8));
    let unused = || -> (out: Result<(), u8>) requires false, { Ok(()) };
    let failed = || -> (out: Result<(), u8>) ensures out == Err::<(), u8>(9), { Err(9) };
    let done = || -> (out: Result<(), u8>) ensures out == Ok::<(), u8>(()), { Ok(()) };
    let exchange_error = finished(Err::<u8,u8>(7), unused);
    let close_error = finished(Ok::<u8,u8>(8), failed);
    let receipt = finished(Ok::<u8,u8>(8), done);
    assert(exchange_error == Err::<u8,u8>(7));
    assert(close_error == Err::<u8,u8>(9));
    assert(receipt == Ok::<u8,u8>(8));
}

#[cfg(verus_keep_ghost)]
fn read_completion_retains_the_original_action_and_only_publishes_a_completed_observation() {
    use registration::historical_git::complete_read;
    let publish = |receipt: u8| -> (out: Option<u8>) ensures out == Some(receipt), { Some(receipt) };
    let forbidden = |_receipt: u8| -> (out: Option<u8>) requires false, { None };
    let success = complete_read(Ok::<u8, u8>(7), Ok(31u8), publish);
    assert(success == (Ok::<u8, u8>(7), Some(31u8)));
    let failure = complete_read(Err::<u8, u8>(5), Ok(31u8), publish);
    assert(failure == (Err::<u8, u8>(5), Some(31u8)));
    let suppress = |_receipt: u8| -> (out: Option<u8>) ensures out.is_none(), { None };
    let omitted = complete_read(Err::<u8, u8>(5), Ok(31u8), suppress);
    assert(omitted == (Err::<u8, u8>(5), None::<u8>));
    let close_failed = complete_read(Ok::<u8, u8>(7), Err(9u8), forbidden);
    assert(close_failed == (Err::<u8, u8>(9), None::<u8>));
    let both_failed = complete_read(Err::<u8, u8>(5), Err(9u8), forbidden);
    assert(both_failed == (Err::<u8, u8>(5), None::<u8>));
}

#[cfg(verus_keep_ghost)]
fn ci_observations_follow_the_binding_and_preserve_the_first_error() {
    use registration::ci_transition::complete_transition;
    let requested = complete_transition(Err::<u8, u8>(5), Ok(Some(31u8)), true);
    assert(requested == (Err::<u8, u8>(5), Some(31u8)));
    let unrequested = complete_transition(Ok::<u8, u8>(7), Ok(Some(31u8)), false);
    assert(unrequested == (Ok::<u8, u8>(7), None::<u8>));
    let unopened = complete_transition(Ok::<u8, u8>(7), Ok(None::<u8>), true);
    assert(unopened == (Ok::<u8, u8>(7), None::<u8>));
    let close_failed = complete_transition(Ok::<u8, u8>(7), Err::<Option<u8>, u8>(9), false);
    assert(close_failed == (Err::<u8, u8>(9), None::<u8>));
    let both_failed = complete_transition(Err::<u8, u8>(5), Err::<Option<u8>, u8>(9), true);
    assert(both_failed == (Err::<u8, u8>(5), None::<u8>));
}


fn expect(condition: bool)
    requires condition,
{
    if !condition { panic!(); }
}

pub struct Original(pub u8);

impl registration::impact_views::EndpointDocuments for Original {
    type Snapshot = u8;
    type Error = u8;
    open spec fn projected(&self, config: &str) -> Result<u8,u8> {
        if self.0 < 128 { Ok(self.0) } else { Err(self.0) }
    }
    fn interpret(self, _config: &str) -> (result: Result<u8,u8>) {
        if self.0 < 128 { Ok(self.0) } else { Err(self.0) }
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn endpoint_documents_keep_each_side_and_first_error() {
    use registration::impact_views::interpret_pair;
    expect(matches!(interpret_pair((Original(3),Original(7)), "config"), Ok((3,7))));
    expect(matches!(interpret_pair((Original(3),Original(201)), "config"), Err(201)));
    expect(matches!(interpret_pair((Original(155),Original(7)), "config"), Err(155)));
    expect(matches!(interpret_pair((Original(155),Original(201)), "config"), Err(155)));
}

#[cfg(verus_keep_ghost)]
fn checkout_facts_determine_dirtiness(observed: &str, different: &str, changes: usize)
    requires observed@ != different@, changes > 0,
{
    expect(!registration::checkout_is_dirty(observed, observed, 0, 0));
    expect(registration::checkout_is_dirty(observed, different, 0, 0));
    expect(registration::checkout_is_dirty(observed, observed, changes, 0));
    expect(registration::checkout_is_dirty(observed, observed, 0, changes));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn system_link_components_require_the_expected_node_type() {
    expect(registration::system_alias_node(true, true, false, false, false));
    expect(!registration::system_alias_node(true, false, true, true, false));
    expect(!registration::system_alias_node(false, true, false, false, true));
    expect(registration::system_alias_node(false, false, true, true, false));
    expect(!registration::system_alias_node(false, false, true, false, true));
    expect(registration::system_alias_node(false, false, false, false, true));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn sdk_directory_hops_require_the_selected_root_and_a_sibling_sdk() {
    expect(registration::sdk_alias_at_component(true, false, false));
    expect(registration::sdk_alias_at_component(false, true, true));
    expect(!registration::sdk_alias_at_component(false, false, true));
    expect(!registration::sdk_alias_at_component(false, true, false));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn literal_prefixes_include_only_matching_bytes() {
    broadcast use vstd::array::group_array_axioms;
    // ASCII o, u, t, slash, and a. The uppercase O differs by a single byte.
    let directory = [111u8, 117, 116, 47];
    let name = [111u8, 117, 116];
    expect(policy::has_byte_prefix(&[111u8, 117, 116, 47, 97], &directory));
    expect(policy::has_byte_prefix(&directory, &directory));
    expect(!policy::has_byte_prefix(&name, &directory));
    expect(!policy::has_byte_prefix(&[111u8, 117, 116, 45, 97], &directory));
    expect(!policy::has_byte_prefix(&[79u8, 117, 116, 47, 97], &directory));
    expect(policy::has_byte_prefix(&[111u8, 117, 116, 115], &name));
    expect(policy::has_byte_prefix(&name, &[]));
}

// An asymmetric result distinguishes reversal from preserving repeated paths.
#[cfg(verus_keep_ghost)]
fn ordered_repeats(directory: String, first: String, artifact: String, second: String)
    requires !policy::matches_artifact(first, directory),
        policy::matches_artifact(artifact, directory),
        !policy::matches_artifact(second, directory),
{
    broadcast use vstd::array::group_array_axioms;
    let dirs = [directory];
    let paths = [first.clone(), artifact, first.clone(), second.clone()];
    let kept = policy::outside_artifacts(&dirs, &paths);
    proof {
        reveal_with_fuel(Seq::<_>::filter, 5);
    }
    expect(kept.len() == 3);
    expect(kept[0] == first);
    expect(kept[1] == first);
    expect(kept[2] == second);
}

}
