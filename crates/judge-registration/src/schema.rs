#![allow(unexpected_cfgs)]
use vstd::hash_set::StringHashSet;
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
struct ConfigFeatures {
    current: bool,
    previous: bool,
    git: bool,
    presence: bool,
}

fn config_features(version: Option<u64>) -> (out: ConfigFeatures)
    ensures out.current == (version == Some(5)), out.previous == (version == Some(4)),
        out.git == (version matches Some(v) && 3 <= v <= 5),
        out.presence == (version matches Some(v) && 2 <= v <= 5),
{
    ConfigFeatures {
        current: version == Some(5),
        previous: version == Some(4),
        git: matches!(version, Some(3..=5)),
        presence: matches!(version, Some(2..=5)),
    }
}

fn reservation_kind<T, P, D>(path: bool, exact: P, directory: D) -> (out: std::result::Result<T, String>)
    where P: FnOnce() -> std::result::Result<T, String>, D: FnOnce() -> std::result::Result<T, String>,
    requires path ==> exact.requires(()), !path ==> directory.requires(()),
    ensures if path { exact.ensures((), out) } else { directory.ensures((), out) },
{
    if path { exact() } else { directory() }
}

fn reservation_suffix(text: &[u8]) -> (ok: bool)
    ensures ok == (forall|i:int| 0 <= i < text.len() ==> #[trigger] text@[i] != 47 &&
        text@[i] != 92 && text@[i] != 0 && text@[i] != 10 && text@[i] != 13),
{
    for i in 0..text.len()
        invariant forall|j:int| 0 <= j < i ==> #[trigger] text@[j] != 47 &&
            text@[j] != 92 && text@[j] != 0 && text@[j] != 10 && text@[j] != 13,
    {
        if matches!(text[i], 47 | 92 | 0 | 10 | 13) { return false; }
    }
    true
}

fn source_verdicts<F: FnOnce() -> std::result::Result<Vec<bool>,String>>(sources: usize, check: F)
    -> (out: std::result::Result<(),String>)
    requires sources > 0 ==> check.requires(()),
    ensures if sources == 0 { out == Ok(()) } else {
        (out matches Err(e) && check.ensures((), Err(e))) ||
        exists|rows:Vec<bool>| #[trigger] check.ensures((), Ok(rows)) &&
            if rows.len() == 0 { out == Ok(()) } else {
                out matches Err(e) && e@ == "E_PROTOCOL: unexpected reference path verdicts"@
            }
    },
{
    if sources == 0 { return Ok(()); }
    let rows = check()?;
    assert(check.ensures((), Ok(rows)));
    if !rows.is_empty() { return Err("E_PROTOCOL: unexpected reference path verdicts".to_string()); }
    Ok(())
}

fn legacy_judge<V,H>(legacy: bool, version: V, hash: H) -> (out: std::result::Result<bool,String>)
    where V: FnOnce() -> std::result::Result<(),String>, H: FnOnce() -> std::result::Result<(),String>,
    requires legacy ==> version.requires(()) && hash.requires(()),
    ensures if !legacy { out == Ok(false) } else { match out {
        Ok(remove) => remove && version.ensures((), Ok(())) && hash.ensures((), Ok(())),
        Err(e) => version.ensures((), Err(e)) || (version.ensures((), Ok(())) && hash.ensures((), Err(e))),
    } },
{
    if !legacy { return Ok(false); }
    version()?;
    hash()?;
    Ok(true)
}

fn optional_target(null: bool, text: Option<&str>) -> (out: std::result::Result<(),String>)
    ensures out.is_ok() == (null || (text matches Some(s) && s@.len() > 0)),
        out matches Err(e) ==> e@ == "expected nonempty string"@,
{
    if !null { required_string(text)?; }
    Ok(())
}

fn unit_count(entries: usize) -> (out: std::result::Result<(), &'static str>)
    ensures out == if entries > 0 { Ok(()) } else { Err("execution_units.units must be nonempty") },
{
    if entries == 0 { return Err("execution_units.units must be nonempty"); }
    Ok(())
}

fn historical_profiles(version: Option<u64>) -> (ok: bool)
    ensures ok == (version == Some(2) || version == Some(3)),
{ version == Some(2) || version == Some(3) }

fn transition_profile(version: Option<u64>, declared: bool) -> (ok: bool)
    ensures ok == (version == Some(3) && declared),
{ version == Some(3) && declared }

fn schema_branch<T,Y:FnOnce()->T,N:FnOnce()->T>(enabled:bool, yes:Y, no:N) -> (out:T)
    requires yes.requires(()), no.requires(()),
    ensures if enabled { yes.ensures((),out) } else { no.ensures((),out) },
{
    if enabled { yes() } else { no() }
}

fn schema_field<T,F:FnOnce(T)->std::result::Result<(),String>>(value:Option<T>, check:F)
    -> (out:std::result::Result<(),String>)
    requires forall|v:T| #[trigger] check.requires((v,)),
    ensures match value {
        Some(v) => check.ensures((v,),out), None => out == Ok(()),
    },
{
    match value { Some(v) => check(v), None => Ok(()) }
}

fn historical_selector(equal:bool) -> (out:std::result::Result<(), &'static str>)
    ensures out == if equal { Err("historical version selector must describe a transition") } else { Ok(()) },
{
    if equal { return Err("historical version selector must describe a transition"); }
    Ok(())
}

fn configured_edges(count:usize, rows:bool) -> (out:std::result::Result<(), &'static str>)
    ensures out == if count > 0 { Ok(()) } else if rows {
        Err("configuration edges require nonempty configurations")
    } else { Err("configuration edges require nonempty edges") },
{
    if count > 0 { Ok(()) }
    else if rows { Err("configuration edges require nonempty configurations") }
    else { Err("configuration edges require nonempty edges") }
}

fn length_origin(length:bool, sysroot:bool, system:bool) -> (ok:bool)
    ensures ok == (!length || sysroot || system),
{ !length || sysroot || system }

fn supported_pointer(bytes:&[u8]) -> (valid:bool)
    ensures valid == (bytes.len() > 0 && bytes@[0] == 47),
{ !bytes.is_empty() && bytes[0] == b'/' }

fn allowed_credentials(current:bool, previous:bool) -> (fields:&'static [&'static str])
    ensures fields@ == if current || previous { seq!["credential_environment"] } else { Seq::empty() },
{
    if current || previous { &["credential_environment"] } else { &[] }
}

fn valid_version(version: Option<u64>) -> (ok: bool)
    ensures ok == (version matches Some(n) && n > 0),
{ match version { Some(n) => n > 0, None => false } }

fn method_change(first: bool, from: &str, to: Option<&str>, identical: bool) -> (ok: bool)
    ensures ok == (first && (to matches Some(name) && name@ == from@) && !identical),
{ first && to == Some(from) && !identical }

fn conversion_pair(script: bool, test: bool) -> (ok: bool)
    ensures ok == (script == test),
{ script == test }

fn migration_mapping(from_null: bool, to_null: bool) -> (ok: bool)
    ensures ok == (!from_null || !to_null),
{ !from_null || !to_null }

fn warning_only(acknowledge: Option<bool>) -> (ok: bool)
    ensures ok == (acknowledge == Some(false)),
{ acknowledge == Some(false) }

fn reference_verdicts<F: FnOnce() -> std::result::Result<Vec<bool>, String>>(count: usize, query: F)
    -> (out: std::result::Result<Option<Vec<bool>>, String>)
    requires count > 0 ==> query.requires(()),
    ensures if count == 0 { out == Ok(None) } else { match out {
        Ok(Some(rows)) => rows.len() == count && query.ensures((), Ok(rows)),
        Ok(None) => false,
        Err(e) => query.ensures((), Err(e)) ||
            (e@ == "E_PROTOCOL: incomplete reference path verdicts"@ &&
                exists|rows:Vec<bool>| #[trigger] query.ensures((), Ok(rows)) && rows.len() != count),
    } },
{
    if count == 0 { return Ok(None); }
    let rows = query()?;
    assert(query.ensures((), Ok(rows)));
    if rows.len() != count { return Err("E_PROTOCOL: incomplete reference path verdicts".to_string()); }
    Ok(Some(rows))
}

fn unique_value<'a, T, F>(row: &'a T, key: Option<&str>, field: F) -> (value: &'a T)
    where F: FnOnce(&'a T, &str) -> &'a T,
    requires forall|k: &str| #[trigger] field.requires((row, k)),
    ensures match key { None => value == row, Some(k) => field.ensures((row, k), value) },
{
    match key { Some(k) => field(row, k), None => row }
}

fn distinct_id<'a>(id: &'a str, inserted: bool) -> (out: std::result::Result<(), &'a str>)
    ensures out == if inserted { Ok(()) } else { Err(id) },
{ if inserted { Ok(()) } else { Err(id) } }

fn cost_number(nonnegative: Option<bool>) -> (out: std::result::Result<(), &'static str>)
    ensures out == if nonnegative == Some(true) { Ok(()) } else { Err("expected nonnegative number") },
{ if nonnegative == Some(true) { Ok(()) } else { Err("expected nonnegative number") } }

fn installed_program<'a>(program: &'a str, local: bool) -> (out: std::result::Result<&'a str, ()>)
    ensures out == if local { Ok(program) } else { Err(()) },
{ if local { Ok(program) } else { Err(()) } }

fn version_rows<'a, T, V, F>(field: Option<V>, decode: F) -> (out: std::result::Result<&'a [T], String>)
    where F: FnOnce(V) -> std::result::Result<&'a [T], String>,
    requires forall|v: V| #[trigger] decode.requires((v,)),
    ensures match field {
        None => out matches Ok(rows) && rows.len() == 0,
        Some(v) => decode.ensures((v,), out),
    },
{
    match field { None => Ok(&[]), Some(v) => decode(v) }
}

// Keep the decoded method map for later tools, including across builtin consumers.
fn consumer_binding<T, L, B, E>(builtin: Option<bool>, methods: Option<T>, load: L, bound: B, invalid: E)
    -> (out: std::result::Result<Option<T>, String>)
    where L: FnOnce() -> std::result::Result<T, String>, B: FnOnce(&T) -> bool, E: FnOnce() -> String,
    requires load.requires(()), invalid.requires(()), forall|m: &T| #[trigger] bound.requires((m,)),
    ensures match builtin {
        Some(true) => out == Ok::<Option<T>, String>(methods),
        Some(false) => out matches Err(e) && invalid.ensures((), e),
        None => (methods.is_none() && (out matches Err(e) && load.ensures((), Err(e)))) ||
            exists|m: T, valid: bool| #[trigger] bound.ensures((&m,), valid)
                && (methods == Some(m) || (methods.is_none() && load.ensures((), Ok(m))))
                && (if valid { out == Ok::<Option<T>, String>(Some(m)) }
                    else { out matches Err(e) && invalid.ensures((), e) }),
    },
{
    if let Some(valid) = builtin {
        return if valid { Ok(methods) } else { Err(invalid()) };
    }
    let map = match methods { Some(m) => m, None => load()? };
    assert(methods == Some(map) || (methods.is_none() && load.ensures((), Ok(map))));
    let valid = bound(&map);
    assert(bound.ensures((&map,), valid));
    if !valid { return Err(invalid()); }
    Ok(Some(map))
}

fn version_list<F: FnOnce() -> std::result::Result<usize, String>>(pinned: bool, count: F) -> (out: std::result::Result<bool, String>)
    requires !pinned ==> count.requires(()),
    ensures if pinned { out == Ok(false) } else { match out {
        Err(e) => count.ensures((), Err(e)),
        Ok(valid) => exists|n:usize| #[trigger] count.ensures((), Ok(n)) && valid == (n != 0),
    } },
{
    if pinned { return Ok(false); }
    Ok(count()? > 0)
}
fn fixed_variable(key: &str, forbidden: bool, text: bool) -> (ok: bool)
    ensures ok == (key@.len() > 0 && !forbidden && text),
{ !key.is_empty() && !forbidden && text }

fn xcrun_input(enabled: Option<bool>, location: Option<&str>, relative: bool, sysroot: bool, sdk: bool, system: bool) -> (ok: bool)
    ensures ok == (enabled == Some(true) && (location matches Some(v) && (v@ == "clang"@ || v@ == "ld"@)) && !(relative || sysroot || sdk || system)),
{ enabled == Some(true) && (location == Some("clang") || location == Some("ld")) && !relative && !sysroot && !sdk && !system }

fn system_input(current: bool, relative: bool, sysroot: bool, sdk: bool, length: bool) -> (ok: bool)
    ensures ok == (!relative && !sysroot && !sdk && (current || length)),
{ !relative && !sysroot && !sdk && (current || length) }

fn sdk_input(relative: bool, sysroot: bool) -> (ok: bool)
    ensures ok == (!relative && !sysroot),
{ !relative && !sysroot }

fn sysroot_input(current: bool, relative: bool, length: bool) -> (ok: bool)
    ensures ok == (!relative && (current || length)),
{ !relative && (current || length) }

fn sysroot_program(path: &str) -> (ok: bool)
    ensures ok == (path@ == ".chrono-harness/bin/verus"@ || path@ == ".chrono-harness/bin/rustc"@),
{ path == ".chrono-harness/bin/verus" || path == ".chrono-harness/bin/rustc" }

fn closure_fields<'a>(version: Option<u64>, fields: &'a [&'a str]) -> (out: &'a [&'a str])
    ensures if version matches Some(v) && 3 <= v <= 5 { out == fields } else { out.len() == 0 },
{
    if matches!(version, Some(3..=5)) { fields } else { &[] }
}

fn closure_sections<T, V, E>(scope: Option<Option<&str>>, version: Option<u64>, incomplete: bool,
    bindings: bool, object: bool, coverage: Option<T>, validate: V, invalid: E)
    -> (out: std::result::Result<(), String>)
    where V: FnOnce(T) -> std::result::Result<(), String>, E: FnOnce() -> String,
    requires forall|c: T| #[trigger] validate.requires((c,)), invalid.requires(()),
    ensures if scope.is_some() && !((scope matches Some(Some(s)) && s@ == "selected-tests"@)
        && (version == Some(4) || version == Some(5)) && incomplete && bindings && object) {
        out matches Err(e) && invalid.ensures((), e)
    } else {
        match coverage { None => out == Ok(()), Some(c) => validate.ensures((c,), out) }
    },
{
    if let Some(name) = scope {
        if !closure_scope(version, name, incomplete, bindings, object) { return Err(invalid()); }
    }
    match coverage { Some(c) => validate(c), None => Ok(()) }
}

fn closure_bindings(version: Option<u64>, complete: bool, present: bool) -> (ok: bool)
    ensures ok == (((version matches Some(v) && 3 <= v <= 5) && complete) ==> present),
{ !matches!(version, Some(3..=5)) || !complete || present }

fn closure_scope(version: Option<u64>, scope: Option<&str>, incomplete: bool, bindings: bool, coverage: bool) -> (ok: bool)
    ensures ok == ((scope matches Some(s) && s@ == "selected-tests"@) && (version == Some(4) || version == Some(5)) && incomplete && bindings && coverage),
{ scope == Some("selected-tests") && (version == Some(4) || version == Some(5)) && incomplete && bindings && coverage }

fn required_array<T>(value: Option<&Vec<T>>) -> (out: std::result::Result<&Vec<T>, String>)
    ensures
        out.is_ok() == value.is_some(),
        out matches Ok(rows) ==> value == Some(rows),
        out matches Err(message) ==> message@ == "expected array"@,
{
    match value {
        Some(rows) => Ok(rows),
        None => Err("expected array".to_string()),
    }
}

trait StringElement {
    spec fn text_view(&self) -> Option<Seq<char>>;

    fn text(&self) -> (out: Option<&str>)
        ensures self.text_view() == match out { Some(s) => Some(s@), None => None };
}

spec fn valid_element<T: StringElement>(row: &T, nonempty: bool) -> bool {
    row.text_view() matches Some(s) && (!nonempty || s.len() > 0)
}

fn string_elements<T: StringElement>(rows: &[T], nonempty: bool)
    -> (out: std::result::Result<(), String>)
    ensures
        out.is_ok() == (forall|i: int| 0 <= i < rows.len() ==>
            valid_element(#[trigger] &rows[i], nonempty)),
        out matches Err(message) ==> message@ == if nonempty {
            "expected nonempty string array"@
        } else {
            "expected string array"@
        },
{
    let mut i = 0;
    while i < rows.len()
        invariant
            i <= rows.len(),
            forall|j: int| 0 <= j < i ==> valid_element(#[trigger] &rows[j], nonempty),
        decreases rows.len() - i,
    {
        if !matches!(rows[i].text(), Some(s) if !nonempty || !s.is_empty()) {
            return Err(if nonempty {
                "expected nonempty string array".to_string()
            } else {
                "expected string array".to_string()
            });
        }
        i += 1;
    }
    Ok(())
}

spec fn name_byte(b: u8) -> bool {
    (48 <= b <= 57) || (65 <= b <= 90) || (97 <= b <= 122)
        || b == 46 || b == 45 || b == 95
}

fn registered_name(bytes: &[u8]) -> (valid: bool)
    ensures valid == (bytes.len() > 0 && forall|i: int|
        0 <= i < bytes.len() ==> name_byte(#[trigger] bytes@[i])),
{
    for i in 0..bytes.len()
        invariant forall|j: int| 0 <= j < i ==> name_byte(#[trigger] bytes@[j]),
    {
        let b = bytes[i];
        if !((b'0' <= b && b <= b'9') || (b'A' <= b && b <= b'Z')
            || (b'a' <= b && b <= b'z') || b == b'.' || b == b'-' || b == b'_') {
            return false;
        }
    }
    !bytes.is_empty()
}

fn sysroot_name(text: &str) -> (valid: bool)
    ensures valid == (text@ != "."@ && text@ != ".."@ &&
        vstd::utf8::encode_utf8(text@).len() > 0 &&
        forall|i: int| 0 <= i < vstd::utf8::encode_utf8(text@).len() ==>
            name_byte(#[trigger] vstd::utf8::encode_utf8(text@)[i])),
{
    text != "." && text != ".." && registered_name(text.as_bytes())
}

spec fn canonical_at(bytes: Seq<u8>, i: int) -> bool {
    (i > 0 && bytes[i-1] != 47)
        || (bytes[i] != 47 && !(bytes[i] == 46 && (i+1 == bytes.len() || bytes[i+1] == 47)))
}

/// Relative validation already handles parent components. Reports and literal
/// paths additionally reject empty and single-dot components.
spec fn canonical_bytes(bytes: Seq<u8>) -> bool {
    bytes.len() > 0 && bytes.last() != 47
        && forall|i: int| 0 <= i < bytes.len() ==> #[trigger] canonical_at(bytes, i)
}

fn canonical_path(path: &str) -> (valid: bool)
    ensures valid == canonical_bytes(vstd::utf8::encode_utf8(path@)),
{
    let bytes = path.as_bytes();
    if bytes.is_empty() || bytes[bytes.len() - 1] == b'/' {
        return false;
    }
    for i in 0..bytes.len()
        invariant
            bytes@ == vstd::utf8::encode_utf8(path@),
            forall|j: int| 0 <= j < i ==> #[trigger] canonical_at(bytes@, j),
    {
        if (i == 0 || bytes[i - 1] == b'/')
            && (bytes[i] == b'/' || (bytes[i] == b'.'
                && (i + 1 == bytes.len() || bytes[i + 1] == b'/'))) {
            assert(!canonical_at(bytes@, i as int));
            assert(exists|j: int| 0 <= j < bytes.len() && !#[trigger] canonical_at(bytes@, j));
            return false;
        }
    }
    true
}

spec fn in_state(bytes: Seq<u8>) -> bool {
    let prefix = vstd::utf8::encode_utf8(".chrono-harness/state/"@);
    bytes.len() > prefix.len() && super::verified_path_components::byte_prefix(bytes, prefix)
}

fn state_descendant(path: &str) -> (valid: bool)
    ensures valid == in_state(vstd::utf8::encode_utf8(path@)),
{
    let bytes = path.as_bytes();
    let prefix = ".chrono-harness/state/".as_bytes();
    bytes.len() > prefix.len() && super::verified_path_components::has_byte_prefix(bytes, prefix)
}

spec fn path_byte(b: u8) -> bool {
    b != 0 && b != 10 && b != 13 && b != 92
}

spec fn relative_text(bytes: Seq<u8>) -> bool {
    bytes.len() > 0 && forall|i: int| 0 <= i < bytes.len() ==> path_byte(#[trigger] bytes[i])
}

fn valid_relative_text(bytes: &[u8]) -> (valid: bool)
    ensures valid == relative_text(bytes@),
{
    for i in 0..bytes.len()
        invariant forall|j: int| 0 <= j < i ==> path_byte(#[trigger] bytes@[j]),
    {
        let b = bytes[i];
        if b == 0 || b == 10 || b == 13 || b == 92 {
            return false;
        }
    }
    !bytes.is_empty()
}

enum PathUse { External, Relative, Literal, State }
enum PathError { Metadata, Relative, State, Canonical }

fn admit_path(path: &str, usage: PathUse, metadata: bool, normal: bool)
    -> (result: std::result::Result<(), PathError>)
    ensures ({
        let bytes = vstd::utf8::encode_utf8(path@);
        if metadata { result == Err::<(), _>(PathError::Metadata) }
        else if usage is External { result.is_ok() }
        else if !normal || !relative_text(bytes) { result == Err::<(), _>(PathError::Relative) }
        else if usage is State && !in_state(bytes) { result == Err::<(), _>(PathError::State) }
        else if !(usage is Relative) && !canonical_bytes(bytes) {
            result == Err::<(), _>(PathError::Canonical)
        } else { result.is_ok() }
    }),
{
    if metadata { return Err(PathError::Metadata); }
    if matches!(usage, PathUse::External) { return Ok(()); }
    if !normal || !valid_relative_text(path.as_bytes()) { return Err(PathError::Relative); }
    if matches!(usage, PathUse::State) && !state_descendant(path) { return Err(PathError::State); }
    if !matches!(usage, PathUse::Relative) && !canonical_path(path) {
        return Err(PathError::Canonical);
    }
    Ok(())
}

fn collection_limit(size: Option<u64>) -> (valid: bool)
    ensures valid == (size matches Some(n) && 1 <= n <= 67108864),
{
    matches!(size, Some(n) if n > 0 && n <= 64 * 1024 * 1024)
}

fn shared_operation<T: StringElement, F: FnOnce() -> String>(
    operation: &str, owners: Option<&[T]>, invalid: F,
) -> (out: std::result::Result<(), String>)
    requires invalid.requires(()),
    ensures if operation@.len() == 0 {
        out matches Err(e) && e@ == "empty shared operation"@
    } else { match owners {
        None => out matches Err(e) && e@ == "shared operation owners"@,
        Some(rows) => if rows.len() >= 2 && (forall|i: int|
            0 <= i < rows.len() ==> valid_element(#[trigger] &rows[i], false)) {
            out == Ok(())
        } else { out matches Err(e) && invalid.ensures((), e) },
    } },
{
    if operation.is_empty() { return Err("empty shared operation".to_string()); }
    let Some(rows) = owners else { return Err("shared operation owners".to_string()); };
    if !shared_assignment(rows) { return Err(invalid()); }
    Ok(())
}

fn shared_assignment<T: StringElement>(owners: &[T]) -> (valid: bool)
    ensures valid == (owners.len() >= 2 && forall|i: int|
        0 <= i < owners.len() ==> valid_element(#[trigger] &owners[i], false)),
{
    owners.len() >= 2 && string_elements(owners, false).is_ok()
}

fn required_string(value: Option<&str>) -> (result: std::result::Result<&str, String>)
    ensures
        result.is_ok() == (value matches Some(s) && s@.len() > 0),
        result matches Ok(s) ==> value == Some(s),
        result matches Err(message) ==> message@ == "expected nonempty string"@,
{
    match value {
        Some(text) if !text.is_empty() => Ok(text),
        _ => Err("expected nonempty string".to_string()),
    }
}

fn supported_choice<'a>(text: &'a str, choices: &[&str]) -> (result: std::result::Result<(), &'a str>)
    ensures
        result.is_ok() == (exists|i: int| 0 <= i < choices.len() && #[trigger] choices@[i]@ == text@),
        result matches Err(unsupported) ==> unsupported@ == text@,
{
    for i in 0..choices.len()
        invariant forall|j: int| 0 <= j < i ==> #[trigger] choices@[j]@ != text@,
    {
        if choices[i] == text {
            return Ok(());
        }
    }
    Err(text)
}

fn require_schema_version(version: Option<u64>, versions: &[u64])
    -> (result: std::result::Result<(), &'static str>)
    ensures
        result.is_ok() == (exists|i: int| 0 <= i < versions.len()
            && version == Some(#[trigger] versions@[i])),
        result matches Err(reason) ==> reason@ == "unsupported schema_version; migration evidence required"@,
{
    for i in 0..versions.len()
        invariant forall|j: int| 0 <= j < i ==> version != Some(#[trigger] versions@[j]),
    {
        if version == Some(versions[i]) {
            return Ok(());
        }
    }
    Err("unsupported schema_version; migration evidence required")
}

/// None requests ordinary project lookup. An explicit mismatch is final.
fn builtin_consumer(
    consumer: &str,
    facts_tool_matches: bool,
    local: (Option<&str>, bool),
    ci: (Option<&str>, bool),
    participation: (Option<&str>, bool),
) -> (bound: Option<bool>)
    ensures bound == if consumer@ == "facts_git"@ { Some(facts_tool_matches) }
        else if local.0 matches Some(s) && s@ == consumer@ { Some(local.1) }
        else if ci.0 matches Some(s) && s@ == consumer@ { Some(ci.1) }
        else if participation.0 matches Some(s) && s@ == consumer@ { Some(participation.1) }
        else { None },
{
    if consumer == "facts_git" { Some(facts_tool_matches) }
    else if matches!(local.0, Some(s) if s == consumer) { Some(local.1) }
    else if matches!(ci.0, Some(s) if s == consumer) { Some(ci.1) }
    else if matches!(participation.0, Some(s) if s == consumer) { Some(participation.1) }
    else { None }
}

fn unique_tool_binding(count: usize, first: Option<&str>, tool: Option<&str>) -> (valid: bool)
    ensures valid == (count == 1 && ((first, tool) matches (Some(a), Some(b)) && a@ == b@)),
{
    count == 1 && matches!((first, tool), (Some(a), Some(b)) if a == b)
}

fn version_receipt(fields: Option<usize>, ok: Option<bool>)
    -> (result: std::result::Result<(), String>)
    ensures
        result.is_ok() == (fields == Some(1usize) && ok == Some(true)),
        result matches Err(message) ==> message@ == "tool-version-v1 did not confirm the version contract"@,
{
    if fields == Some(1usize) && ok == Some(true) {
        Ok(())
    } else {
        Err("tool-version-v1 did not confirm the version contract".to_string())
    }
}

fn required_boolean(value: Option<bool>) -> (out: std::result::Result<(), String>)
    ensures
        out.is_ok() == value.is_some(),
        out matches Err(message) ==> message@ == "expected bool"@,
{
    match value {
        Some(_) => Ok(()),
        None => Err("expected bool".to_string()),
    }
}

fn nullable_digest(null: bool, text: Option<&str>) -> (result: std::result::Result<(), String>)
    ensures
        result.is_ok() == (null || (text matches Some(s) && super::wire::digest_text(s@))),
        result matches Err(message) ==> message@ == "invalid SHA-256"@,
{
    if null || matches!(text, Some(s) if super::wire::is_digest(s)) {
        Ok(())
    } else {
        Err("invalid SHA-256".to_string())
    }
}

pub(crate) fn admit_registry_pair(config: Option<u64>, judges: Option<u64>, historical: bool)
    -> (out: std::result::Result<(), &'static str>)
    ensures
        out.is_ok() == ((config == Some(5u64) && judges == Some(2u64))
            || (historical && judges == Some(1u64) && (config matches Some(c) && 1 <= c <= 4))),
        out matches Err(reason) ==> reason@ == "migrate active config to v5 and judges to v2 together"@,
{
    match (config, judges) {
        (Some(5), Some(2)) => Ok(()),
        (Some(c), Some(1)) if historical && 1 <= c && c <= 4 => Ok(()),
        _ => Err("migrate active config to v5 and judges to v2 together"),
    }
}

fn required_judge_fields() -> (fields: [&'static str; 6])
    ensures
        fields[0]@ == "id"@,
        fields[1]@ == "executable"@,
        fields[2]@ == "argv"@,
        fields[3]@ == "selector"@,
        fields[4]@ == "modes"@,
        fields[5]@ == "after"@,
{
    ["id", "executable", "argv", "selector", "modes", "after"]
}

pub(crate) fn project_registry_languages(version: Option<u64>)
    -> (out: std::result::Result<bool, &'static str>)
    ensures match version {
        Some(1) => out == Ok::<_, &str>(false),
        Some(2) => out == Ok::<_, &str>(true),
        _ => out matches Err(message) && message@ == "unsupported schema_version; migration evidence required"@,
    },
{
    match version {
        Some(1) => Ok(false),
        Some(2) => Ok(true),
        _ => Err("unsupported schema_version; migration evidence required"),
    }
}

pub(crate) fn project_registry_required(project: bool, languages: bool)
    -> (fields: Vec<&'static str>)
    ensures
        fields@.len() == if languages { 4int } else { 3int },
        fields@[0]@ == "id"@,
        fields@[1]@ == if project { "kind"@ } else { "path"@ },
        fields@[2]@ == "actions"@,
        languages ==> fields@[3]@ == "language"@,
{
    let identity = if project { "kind" } else { "path" };
    let mut fields = vec!["id", identity, "actions"];
    if languages {
        fields.push("language");
    }
    fields
}

pub(crate) fn project_registry_kind(kind: &str) -> (out: std::result::Result<bool, ()>)
    ensures
        out.is_ok() == (kind@ == "production"@ || kind@ == "test"@),
        out matches Ok(production) ==> production == (kind@ == "production"@),
{
    if kind == "production" {
        Ok(true)
    } else if kind == "test" {
        Ok(false)
    } else {
        Err(())
    }
}

pub(crate) fn project_registry_language(languages: bool, name: Option<&str>) -> (valid: bool)
    ensures valid == (!languages || (name matches Some(text) && text@.len() > 0)),
{
    !languages || matches!(name, Some(text) if !text.is_empty())
}

/// A project names the field required by its kind. A script uses the field it declared.
pub(crate) fn project_registry_pair(
    production: Option<bool>, forward: bool, reverse: bool,
) -> (out: std::result::Result<&'static str, ()>)
    ensures
        out.is_ok() == (forward != reverse),
        out matches Ok(field) ==> field@ == match production {
            Some(true) => "test_project"@,
            Some(false) => "tests_for"@,
            None => if forward { "test_script"@ } else { "tests_for"@ },
        },
{
    if forward == reverse {
        return Err(());
    }
    Ok(match production {
        Some(true) => "test_project",
        Some(false) => "tests_for",
        None if forward => "test_script",
        None => "tests_for",
    })
}

pub(crate) fn assertion_helpers_allowed(languages: bool, tests_for: bool) -> (allowed: bool)
    ensures allowed == (languages && tests_for),
{
    languages && tests_for
}

pub(crate) fn assertion_helper_owner(count: usize, first: Option<&str>, owner: &str) -> (allowed: bool)
    ensures allowed == (count == 1 && (first matches Some(bound) && bound@ == owner@)),
{
    count == 1 && matches!(first, Some(bound) if bound == owner)
}

pub(crate) fn assertion_operations_nonempty(count: usize) -> (allowed: bool)
    ensures allowed == (count > 0),
{
    count > 0
}

pub(crate) enum AssertionOperationError<'a> {
    ExpectedName,
    Duplicate(&'a str),
}

pub(crate) fn admit_assertion_operation<'a>(
    name: Option<&'a str>, seen: &mut StringHashSet,
) -> (out: std::result::Result<(), AssertionOperationError<'a>>)
    requires old(seen).well_formed(),
    ensures
        final(seen).well_formed(),
        match name {
            Some(name) if name@.len() > 0 => {
                &&& if old(seen)@.contains(name@) {
                    out matches Err(AssertionOperationError::Duplicate(value)) && value@ == name@
                } else { out.is_ok() }
                &&& final(seen)@ == old(seen)@.insert(name@)
            }
            _ => out matches Err(AssertionOperationError::ExpectedName) && final(seen)@ == old(seen)@,
        },
{
    match name {
        Some(name) if !name.is_empty() => {
            if !seen.insert(name.to_owned()) {
                return Err(AssertionOperationError::Duplicate(name));
            }
            Ok(())
        }
        _ => Err(AssertionOperationError::ExpectedName),
    }
}

#[verifier::prophetic]
spec fn passed<T, F: Fn(&T) -> std::result::Result<(), String>>(row: &T, check: F) -> bool {
    exists|reply:std::result::Result<(), String>| reply.is_ok() && #[trigger] check.ensures((row,), reply)
}

/// Stop at the first failing row. Preserve the failure produced for that row.
fn check_rows<T, F>(rows: &[T], check: F) -> (out: std::result::Result<(), String>)
    where F: Fn(&T) -> std::result::Result<(), String>,
    requires forall|i:int| 0 <= i < rows.len() ==> #[trigger] check.requires((&rows[i],)),
    ensures match out {
        Ok(()) => forall|i:int| 0 <= i < rows.len() ==> #[trigger] passed(&rows[i], check),
        Err(e) => exists|i:int| 0 <= i < rows.len() && #[trigger] check.ensures((&rows[i],), Err(e))
            && forall|j:int| 0 <= j < i ==> #[trigger] passed(&rows[j], check),
    },
{
    for i in 0..rows.len()
        invariant
            forall|j:int| 0 <= j < rows.len() ==> #[trigger] check.requires((&rows[j],)),
            forall|j:int| 0 <= j < i ==> #[trigger] passed(&rows[j], check),
    {
        let checked = check(&rows[i]);
        assert(check.ensures((&rows[i as int],), checked));
        if let Err(e) = checked { return Err(e); }
        assert(passed(&rows[i as int], check));
    }
    Ok(())
}

fn concrete_inventory(reserved: bool) -> (out: std::result::Result<(), String>)
    ensures out.is_ok() == !reserved,
        out matches Err(e) ==> e@ == "reserved_files requires filemap-tree-view-v1 with a fixed Git tree"@,
{
    if reserved {
        return Err("reserved_files requires filemap-tree-view-v1 with a fixed Git tree".to_string());
    }
    Ok(())
}

fn check_header<V, F, B>(version: Option<u64>, freeze: bool, current: V, frozen: F, basic: B)
    -> (out: std::result::Result<(), String>)
    where V: FnOnce() -> std::result::Result<(), String>,
        F: FnOnce() -> std::result::Result<(), String>,
        B: FnOnce() -> std::result::Result<(), String>,
    requires current.requires(()), frozen.requires(()), basic.requires(()),
    ensures if version == Some(2u64) { current.ensures((), out) }
        else if version == Some(1u64) && freeze { frozen.ensures((), out) }
        else { basic.ensures((), out) },
{
    match version {
        Some(2) => current(),
        Some(1) if freeze => frozen(),
        _ => basic(),
    }
}

fn edge_fields(explicit: bool) -> (keys: &'static [&'static str])
    ensures if explicit { keys@ == seq!["from", "kind", "to"] } else { keys@ == seq!["kind", "to"] },
{
    if explicit { &["from", "kind", "to"] } else { &["kind", "to"] }
}

fn check_edge<T,F,K>(explicit: bool, shape: F, kind: K, source: Option<&str>, target: Option<&str>)
    -> (out: std::result::Result<(), String>)
    where F: FnOnce(bool) -> std::result::Result<T, String>,
        K: FnOnce() -> std::result::Result<(), String>,
    requires shape.requires((explicit,)), kind.requires(()),
    ensures exists|fields:std::result::Result<T, String>| #[trigger] shape.ensures((explicit,), fields)
        && match fields {
            Err(e) => out == Err::<(), String>(e),
            Ok(_) => (out.is_err() && kind.ensures((), out)) ||
                (kind.ensures((), Ok(())) && if (!explicit || (source matches Some(s) && s@.len() > 0))
                    && (target matches Some(t) && t@.len() > 0) { out.is_ok() }
                    else { out matches Err(e) && e@ == "expected nonempty string"@ }),
        },
{
    let fields = shape(explicit);
    assert(shape.ensures((explicit,), fields));
    fields?;
    kind()?;
    if explicit { required_string(source)?; }
    required_string(target)?;
    Ok(())
}

fn check_file_fields<S,E>(owner: Option<&str>, cost: Option<&str>, surface: S, edges: E)
    -> (out: std::result::Result<(), String>)
    where S: FnOnce() -> std::result::Result<(), String>,
        E: FnOnce() -> std::result::Result<(), String>,
    requires surface.requires(()), edges.requires(()),
    ensures if (owner matches Some(o) && o@.len() > 0) && (cost matches Some(c) && c@.len() > 0) {
        (out.is_err() && surface.ensures((), out)) ||
            (surface.ensures((), Ok(())) && edges.ensures((), out))
    } else { out matches Err(e) && e@ == "expected nonempty string"@ },
{
    required_string(owner)?;
    required_string(cost)?;
    surface()?;
    edges()
}

fn action_count(count: Option<usize>) -> (out: std::result::Result<(), &'static str>)
    ensures match count {
        None => out matches Err(e) && e@ == "actions must be an object"@,
        Some(n) => if n == 0 { out matches Err(e) && e@ == "empty actions"@ } else { out.is_ok() },
    },
{
    match count {
        None => Err("actions must be an object"),
        Some(0) => Err("empty actions"),
        Some(_) => Ok(()),
    }
}

fn named_action<F>(name: &str, validate: F) -> (out: std::result::Result<(), String>)
    where F: FnOnce() -> std::result::Result<(), String>,
    requires name@.len() > 0 ==> validate.requires(()),
    ensures if name@.len() == 0 { out matches Err(e) && e@ == "empty action name"@ }
        else { validate.ensures((), out) },
{
    if name.is_empty() { return Err("empty action name".to_string()); }
    validate()
}

fn check_action<T,A,C>(fields: std::result::Result<T, String>, operation: Option<&str>,
    tool: Option<&str>, arguments: A, contract: C) -> (out: std::result::Result<(), String>)
    where A: FnOnce() -> std::result::Result<(), String>, C: FnOnce() -> std::result::Result<(), String>,
    requires arguments.requires(()), contract.requires(()),
    ensures match fields {
        Err(e) => out == Err::<(),String>(e),
        Ok(_) => if (operation matches Some(s) && s@.len() > 0) && (tool matches Some(s) && s@.len() > 0) {
            (out.is_err() && arguments.ensures((), out)) ||
                (arguments.ensures((), Ok(())) && contract.ensures((), out))
        } else { out matches Err(e) && e@ == "expected nonempty string"@ },
    },
{
    fields?;
    required_string(operation)?;
    required_string(tool)?;
    arguments()?;
    contract()
}

fn validate_output<F>(absent: bool, query: F) -> (out: std::result::Result<(), String>)
    where F: FnOnce() -> std::result::Result<(), String>,
    requires !absent ==> query.requires(()),
    ensures if absent { out.is_ok() } else { query.ensures((), out) },
{
    if absent { Ok(()) } else { query() }
}

/// Keep the scheduling decision and translate its specific field error to the caller's diagnostic.
pub(crate) fn registration_limits(time: Option<u64>, size: Option<u64>)
    -> (out: std::result::Result<(u64, u64), &'static str>)
    ensures match (time, size) {
        (Some(t), Some(n)) if t > 0 && n > 0 => out == Ok::<_, &str>((t, n)),
        (None, _) | (Some(0), _) => out matches Err(message) && message@ == "invalid protocol timeout_seconds"@,
        _ => out matches Err(message) && message@ == "invalid protocol stdout_limit_bytes"@,
    },
{
    use super::verified_scheduling::{protocol_limits, ProtocolLimitError};
    match protocol_limits(time, size) {
        Ok(limits) => Ok(limits),
        Err(ProtocolLimitError::Timeout) => Err("invalid protocol timeout_seconds"),
        Err(ProtocolLimitError::Output) => Err("invalid protocol stdout_limit_bytes"),
    }
}
}

#[path = "verified_object_fields.rs"]
mod fields;
pub use fields::*;

#[path = "verified_reference_syntax.rs"]
pub mod reference_syntax;
#[cfg(not(verus_keep_ghost))]
// verus-boundary 00def9b17cbc7827a2aaf6ba59de495fdf73dc2eb7706f7265e546be2d577bc1 Send the declaration batch to compiler-output-v1 using a separate exchange under the default pipe budget.
fn source_declarations<T: serde::de::DeserializeOwned>(request: &Value) -> Result<T> {
    crate::runner_session::bulk_query(
        "chrono-harness",
        "compiler-output-v1",
        None,
        crate::PROJECTS_INPUT_LIMIT as u64,
        request,
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 02bdd374ceae9b7811fbf03a2b414364c349705f391582b24e35309ce1333443 Deserialize the declared forms and supply compiler replies through reference_verdicts to the reference syntax validator.
pub fn validate_reference_syntax(declaration: &Value) -> Result {
    use reference_syntax::ReferenceFields;
    #[derive(serde::Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Reference {
        file: String,
        before: String,
        after: String,
        #[serde(rename = "trailing")]
        _trailing: String,
        #[serde(rename = "suffix_before")]
        _suffix_before: String,
        #[serde(rename = "suffix_after")]
        _suffix_after: String,
        base: u8,
    }
    let forms: Vec<Reference> =
        serde::Deserialize::deserialize(declaration).map_err(|e| e.to_string())?;
    let Some(canonical) = reference_verdicts(forms.len(), || {
        let paths: Vec<_> = forms.iter().map(|form| &form.file).collect();
        source_declarations(&serde_json::json!({
            "operation":"source-declarations", "files":[], "operations":[], "reference_paths":paths
        }))
    })?
    else {
        return Ok(());
    };
    let fields: Vec<_> = forms
        .into_iter()
        .zip(canonical)
        .map(|(form, canonical)| ReferenceFields {
            canonical,
            before: form.before,
            after: form.after,
            base: form.base,
        })
        .collect();
    reference_syntax::validate_reference_syntax(&fields)
}

// Strict SPEC §3 structure. Reference/activation policy is evaluated separately.
#[cfg(not(verus_keep_ghost))]
use crate::wire;
#[cfg(not(verus_keep_ghost))]
// verus-boundary c52ff6ad4ff16533207c33290dc9c8e1b3465a7d7f2d27d1da9320392de6f7ab std::path supplies native components to is_git_metadata and the normal-component observation. Render the error selected by admit_path.
fn check_path(path: &str, usage: PathUse, context: &str) -> Result {
    use std::path::{Component, Path};
    let input = Path::new(path);
    let metadata = input.components().any(|part| {
        crate::verified_path_components::is_git_metadata(part.as_os_str().as_encoded_bytes())
    });
    let normal = input
        .components()
        .all(|part| matches!(part, Component::Normal(_)));
    admit_path(path, usage, metadata, normal).map_err(|reason| match reason {
        PathError::Metadata => format!("protected Git metadata path: {}", input.display()),
        PathError::Relative => format!("invalid relative path: {path:?}"),
        PathError::State => context.into(),
        PathError::Canonical => format!("noncanonical path {path}"),
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 859f5b934d2c9b1db8d705119ad7fd5fb54181593acef255ac5e7fb4c2a76fc8 Pass the original spelling to the native component adapter for relative paths.
pub(crate) fn relative_path(path: &str) -> std::result::Result<(), String> {
    check_path(path, PathUse::Relative, "")
}
#[cfg(not(verus_keep_ghost))]
use serde_json::{Map, Value};
#[cfg(not(verus_keep_ghost))]
use std::collections::BTreeSet;
#[cfg(not(verus_keep_ghost))]
type Result<T = ()> = std::result::Result<T, String>;
#[cfg(not(verus_keep_ghost))]
// verus-boundary e7113727fce522cb89b5c762a49e391610aedb4ed27f89968449359caca4bb0f Borrow JSON keys in map order and concatenate the verified diagnostic parts.
pub fn object<'a>(
    v: &'a Value,
    required: &[&str],
    optional: &[&str],
) -> Result<&'a Map<String, Value>> {
    let object = v.as_object();
    let keys: Vec<&str> = object
        .into_iter()
        .flat_map(|object| object.keys().map(String::as_str))
        .collect();
    validate_object_fields(object, required, optional, &keys)
        .map_err(|error| object_error_parts(error).concat())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 826040f5642915a787c29ea44b710d0c0e7db4f7f9763440f701b1f696e4f56f serde_json borrows an optional string for the verified nonempty value check.
pub fn string(v: &Value) -> Result<&str> {
    required_string(v.as_str())
}
#[cfg(not(verus_keep_ghost))]
impl StringElement for Value {
    // verus-boundary 0428309c6452016882f471cfd53f26cdb5f0ae129d2a820a21a566e8655efe50 serde_json observes a borrowed string or a different JSON type.
    fn text(&self) -> Option<&str> {
        self.as_str()
    }
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary e9259703e7fa24d35ffa65fef9e7f4b6292292e8c75b03ceed2d3382256f5031 serde_json supplies the optional array to required_array.
pub fn array(v: &Value) -> Result<&Vec<Value>> {
    required_array(v.as_array())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary e49b18fb0794c297fd118756163a4929739bc78328c0190324ee306631460462 Pass a borrowed JSON array to the string check that accepts empty text.
fn strings(v: &Value) -> Result {
    string_elements(array(v)?, false)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary ac0f909a74bcd8855712508bc509974d6a77c91b7eee53892c5eb0f7f1969ce9 Pass a borrowed JSON array to the nonempty identifier check.
fn nonempty_strings(v: &Value) -> Result {
    string_elements(array(v)?, true)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 9c3fb1e175d49d5f28acd85731fd55ca0226e16d0a1e70696519cac0d3df6279 Supply native row field lookup to unique_value and ordered set insertion to distinct_id.
fn unique(v: &Value, key: Option<&str>) -> Result {
    let mut seen = BTreeSet::new();
    for row in array(v)? {
        let id = string(unique_value(row, key, |row, k| &row[k]))?;
        distinct_id(id, seen.insert(id)).map_err(|id| format!("duplicate ID {id}"))?;
    }
    Ok(())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 13607512f7475f3b010317a6fbdd39a838e706287b8503bc83f04c4beee6e057 Borrow the JSON string and format the unsupported value returned by supported_choice.
fn choice(v: &Value, choices: &[&str]) -> Result {
    supported_choice(string(v)?, choices).map_err(|s| format!("unsupported value {s}"))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 8209056530f2b7190121057f7ebffc3ddecf3bb0daed486d6f2b19f3e6392721 Borrow a required JSON string and propagate the literal path verdict.
pub(crate) fn path(v: &Value) -> Result {
    literal_path(string(v)?)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 7b83e5b67e3acb9a07fbeacee4e5d721606d3542e881226cb86acaec8d1c455e Project native path components for literal registration without normalizing the bytes.
pub(crate) fn literal_path(p: &str) -> Result {
    check_path(p, PathUse::Literal, "")
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary d7973ebfa0c48eb5cafee703642932c3fb44cc9dd21c9293a503496e425b599c Borrow the JSON path and caller diagnostic for state report admission.
pub(crate) fn state_path(v: &Value, context: &str) -> Result {
    check_path(string(v)?, PathUse::State, context)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 77b40200c098c81b66365bfe2a3ea3761967d01f5e333ac8f4762396a39f22a2 Borrow the JSON array and invoke check_rows with the literal path validator.
fn paths(v: &Value) -> Result {
    check_rows(array(v)?, path)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 0100ab6e0dc859acd423ec3487dc7e224f3e0ce05b513237a0ecf0ecdab0733d serde_json supplies the null flag and borrowed text to the verified digest check.
fn hash(v: &Value) -> Result {
    nullable_digest(v.is_null(), v.as_str())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 861f8dac230edea6b467c0c4001b8e5109806fea3021d11d88747875ba7c03b8 Observe the JSON floating-point value and its sign for cost_number.
fn number(v: &Value) -> Result {
    Ok(cost_number(v.as_f64().map(|n| n >= 0.0))?)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 92eff96bfe45a9367e0eaa40081b2134e901f3d9dce5e7ed15a7294566a506aa serde_json exposes a boolean or the absence of that type to required_boolean.
fn boolean(v: &Value) -> Result {
    required_boolean(v.as_bool())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 4fa8269c4d5ab945fa22063027239dea4b5f4d69a833a94590c30ab7a6a6dba2 Forward schema version one and the caller's field list to common_versions.
fn common(v: &Value, fields: &[&str]) -> Result {
    common_versions(v, fields, &[1])
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 74e64f1a3e0853311f96675653597390057c468e51d1281bb09a96676a340510 Assemble the JSON field list and pass the unsigned version and status to the admission checks.
fn common_versions(v: &Value, fields: &[&str], versions: &[u64]) -> Result {
    let mut required = vec!["schema_version", "status"];
    required.extend(fields);
    object(v, &required, &[])?;
    require_schema_version(v["schema_version"].as_u64(), versions)?;
    choice(&v["status"], &["active", "proposed"])
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary b0c477d520dd0e4da07caf2f2a460373067fd0c8af38d3937cb0ee58bbb45d59 Pass JSON shape, name fields, argument and output validators to check_action.
fn action(v: &Value) -> Result {
    check_action(
        object(v, &["operation", "tool", "argv"], &["output_contract"]),
        v["operation"].as_str(),
        v["tool"].as_str(),
        || strings(&v["argv"]),
        || output_contract(&v["output_contract"]),
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 29be0d9bb7374200816b23b24ea3961c1ea2d19970c86688e9d0c3676a467765 Supply the null flag and the compiler-output-v1 validation request to validate_output.
pub(crate) fn output_contract(v: &Value) -> Result {
    validate_output(v.is_null(), || {
        crate::runner_session::query(
            "chrono-harness",
            "compiler-output-v1",
            None,
            &serde_json::json!({"operation":"validate-contract","contract":v}),
        )
    })
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 49dc2f72a4568e45ae49a485047b367ac9fc89f9741a34051610a268ca3b8d54 Use Serde map length and iteration order with action_count, named_action and try_for_each to retain the first error.
fn actions(v: &Value) -> Result {
    let object = v.as_object();
    action_count(object.map(Map::len))?;
    object
        .into_iter()
        .flatten()
        .try_for_each(|(name, row)| named_action(name, || action(row)))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 5c352f7130f6c087237b79dad25468fde38b43958b59b0b259c2d4ef58e5bc03 Check JSON object shape against edge_fields and pass the kind and endpoint observations through check_edge.
pub(crate) fn edge(v: &Value, from: bool) -> Result {
    check_edge(
        from,
        |explicit| object(v, edge_fields(explicit), &[]),
        || {
            choice(
                &v["kind"],
                &[
                    "compile",
                    "build-input",
                    "runtime-input",
                    "test-execution",
                    "judge-trigger",
                ],
            )
        },
        v["from"].as_str(),
        v["to"].as_str(),
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary c1cb3cf2042004dcd449b98d0cef86fad8ddf885b34e1dc5befffdae5eef9df5 Project the two unsigned JSON fields for registration_limits and copy its error text.
pub(crate) fn protocol_limits(protocol: &Value) -> std::result::Result<(u64, u64), String> {
    registration_limits(
        protocol["timeout_seconds"].as_u64(),
        protocol["stdout_limit_bytes"].as_u64(),
    )
    .map_err(String::from)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 229aa50029887b79895ef27180d637ab07112085b3a2b11171150e7b7e03016a Supply registered JSON tool rows to first_match and native relative path and parent observations to installed_program.
pub(crate) fn installed_member_program<'a>(config: &'a Value, id: &str) -> Result<&'a str> {
    use std::path::Path;
    let tools = array(&config["tools"])?;
    let index = crate::inputs::first_match(tools, |tool| tool["id"] == id)
        .ok_or_else(|| format!("unknown installed tool for input member: {id}"))?;
    let program = string(&tools[index]["program"])?;
    relative_path(program)?;
    installed_program(
        program,
        Path::new(program).parent() == Some(Path::new(".chrono-harness/bin")),
    )
    .map_err(|()| format!("input member requires a registered host-local tool: {id}"))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 2fed152c828481480109acf8c38f9e5928b98a947c5f389fa413bcf5236e352d Send the version query and project the returned object size and boolean field to version_receipt.
pub(crate) fn validate_tool_version(
    requirements: &Value,
    consumers: &[&str],
    stdout: &str,
) -> Result {
    let result: Value = crate::runner_session::query(
        "chrono-harness",
        "tool-version-v1",
        None,
        &serde_json::json!({"requirements":requirements,"consumers":consumers,"stdout":stdout}),
    )?;
    version_receipt(result.as_object().map(Map::len), result["ok"].as_bool())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 1920ec5ee4521d7b5bad80f1aab6fc77130de2bc43b443b56bbaf9e9e3443376 Read version_rows and builtin_consumer facts and supply the lazy method reader and unique tool lookup to consumer_binding.
pub(crate) fn version_consumers(config: &Value, projects: &Value) -> Result {
    let check = &config["canonical_check"];
    let inputs = &check["inputs"];
    let mut methods = None;
    for tool in array(&config["tools"])? {
        let requirements = version_rows(tool.get("version_requirements"), |v| {
            array(v).map(Vec::as_slice)
        })?;
        for requirement in requirements {
            let consumer = string(&requirement["consumer"])?;
            let [local, ci, participation] =
                [&inputs["local"], &inputs["ci"], &check["participation"]]
                    .map(|input| (input["operation"].as_str(), input["tool"] == tool["id"]));
            methods = consumer_binding(
                builtin_consumer(
                    consumer,
                    config["facts_git"]["tool"] == tool["id"],
                    local,
                    ci,
                    participation,
                ),
                methods,
                || crate::execution::methods(projects),
                |map| {
                    let actions = map.get(consumer).map(Vec::as_slice).unwrap_or_default();
                    unique_tool_binding(
                        actions.len(),
                        actions.first().map(|action| action.tool.as_str()),
                        tool["id"].as_str(),
                    )
                },
                || {
                    format!(
                        "E_REFERENCE: version consumer {consumer} does not name a unique action using tool {}",
                        tool["id"]
                    )
                },
            )?;
        }
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary e30d0650992a84836714c7d791a56a1148a975749a20df30f8287cd92e3b61e6 Read JSON objects, filesystem path components and installed declarations. Use config_features, schema_branch, ordered_rows and length_origin for versioned validation.
pub fn config(v: &Value) -> Result {
    let mut fields = vec![
        "enforcement",
        "runner",
        "registries",
        "canonical_check",
        "tools",
        "protocol",
        "semantic_fields",
        "artifacts",
        "environment",
        "input_closure",
    ];
    let features = config_features(v["schema_version"].as_u64());
    let current = features.current;
    crate::inputs::input_stage((), features.git, |()| {
        fields.push("facts_git");
        schema_field(v.get("execution_units"), |units| {
            fields.push("execution_units");
            validate_execution_units(units)?;
            Ok(())
        })?;
        Ok(())
    })?;
    common_versions(v, &fields, &[1, 2, 3, 4, 5])?;
    choice(&v["enforcement"], &["enabled", "not-implemented"])?;
    schema_branch(
        current,
        || -> Result {
            object(&v["runner"], &["path"], &[]).map_err(|e| format!("#/runner: {e}"))?;
            Ok(())
        },
        || -> Result {
            object(&v["runner"], &["path", "version", "sha256"], &[])?;
            string(&v["runner"]["version"])?;
            hash(&v["runner"]["sha256"])?;
            Ok(())
        },
    )?;
    path(&v["runner"]["path"])?;
    let registries = object(
        &v["registries"],
        &["judges", "projects", "filemap", "workflow"],
        &[],
    )?;
    let seen = BTreeSet::new();
    crate::transition::ordered_rows(
        &registries.values().collect::<Vec<_>>(),
        seen,
        |&p, mut seen| {
            path(p)?;
            crate::inputs::admit_observation(seen.insert(string(p)?), || {
                "duplicate registry path".into()
            })?;
            Ok(seen)
        },
    )?;
    crate::inputs::input_stage((), !current && !features.previous, |()| {
        object(&v["canonical_check"], &["operation", "argv"], &[])?;
        Ok(())
    })?;
    choice(&v["canonical_check"]["operation"], &["validate.delta"])?;
    strings(&v["canonical_check"]["argv"])?;
    unique(&v["tools"], Some("id"))?;
    crate::transition::ordered_rows(
        &array(&v["tools"])?.iter().enumerate().collect::<Vec<_>>(),
        (),
        |&(index, t), ()| {
            let required = [
                "id",
                "program",
                "resolution",
                "version_argv",
                "expected_version",
            ];
            schema_branch(
                current,
                || -> Result {
                    object(t, &required[..4], &["version_requirements"])
                        .map_err(|e| format!("#/tools/{index}: {e}"))?;
                    Ok(())
                },
                || {
                    schema_branch(
                        features.previous,
                        || -> Result {
                            object(
                                t,
                                &required[..4],
                                &["expected_version", "version_requirements"],
                            )?;
                            Ok(())
                        },
                        || -> Result {
                            object(t, &required, &[])?;
                            Ok(())
                        },
                    )
                },
            )?;
            string(&t["program"])?;
            choice(&t["resolution"], &["PATH-once"])?;
            strings(&t["version_argv"])?;
            crate::inputs::input_stage((), !t["expected_version"].is_null(), |()| {
                string(&t["expected_version"])?;
                Ok(())
            })?;
            schema_field(t.get("version_requirements"), |requirements| {
                if !version_list(!t["expected_version"].is_null(), || {
                    Ok(array(requirements)?.len())
                })? {
                    return Err(format!(
                        "tool {} needs nonempty version_requirements without an exact pin",
                        t["id"]
                    ));
                }
                validate_tool_version(requirements, &[], "")?;
                Ok(())
            })?;
            Ok(())
        },
    )?;
    object(
        &v["protocol"],
        &["id", "timeout_seconds", "stdout_limit_bytes", "encoding"],
        &[],
    )?;
    choice(&v["protocol"]["id"], &[wire::PROTOCOL])?;
    choice(&v["protocol"]["encoding"], &["UTF-8"])?;
    protocol_limits(&v["protocol"])?;
    crate::transition::ordered_rows(array(&v["semantic_fields"])?, (), |s, ()| {
        object(s, &["path", "pointers", "on"], &[])?;
        path(&s["path"])?;
        strings(&s["pointers"])?;
        choice(&s["on"], &["add-modify-delete", "modify-delete-existing"])?;
        crate::transition::ordered_rows(array(&s["pointers"])?, (), |p, ()| {
            crate::inputs::admit_observation(supported_pointer(string(p)?.as_bytes()), || {
                "invalid semantic pointer".into()
            })?;
            Ok(())
        })?;
        Ok(())
    })?;
    unique(&v["artifacts"], Some("path"))?;
    crate::transition::ordered_rows(array(&v["artifacts"])?, (), |a, ()| {
        object(a, &["path", "owner", "kind", "tracked"], &[])?;
        let p = string(&a["path"])?;
        path(&Value::from(p.strip_suffix('/').unwrap_or(p)))?;
        string(&a["owner"])?;
        string(&a["kind"])?;
        crate::inputs::admit_observation(a["tracked"] == false, || {
            "artifact tracked must be false".into()
        })?;
        Ok(())
    })?;
    object(
        &v["environment"],
        &["inherit", "values", "inputs"],
        allowed_credentials(current, features.previous),
    )?;
    unique(&v["environment"]["inherit"], None)?;
    let fixed = v["environment"]["values"]
        .as_object()
        .ok_or("environment values must be object")?
        .iter()
        .collect::<Vec<_>>();
    crate::transition::ordered_rows(&fixed, (), |&(k, val), ()| {
        crate::inputs::admit_observation(
            fixed_variable(k, k.contains(['=', '\0']), val.is_string()),
            || "invalid environment value".into(),
        )?;
        Ok(())
    })?;
    unique(&v["environment"]["inputs"], Some("id"))?;
    crate::transition::ordered_rows(
        &array(&v["environment"]["inputs"])?
            .iter()
            .enumerate()
            .collect::<Vec<_>>(),
        (),
        |&(index, i), ()| {
            schema_branch(
                features.presence,
                || -> Result {
                    choice(&i["presence"], &["present", "absent"])?;
                    schema_branch(
                        i["presence"] == "absent",
                        || -> Result {
                            object(i, &["id", "location", "presence"], &[])
                                .map_err(|e| format!("#/environment/inputs/{index}: {e}"))?;
                            Ok(())
                        },
                        || -> Result {
                            let optional: &[&str] = schema_branch(
                                features.previous,
                                || {
                                    &[
                                        "relative_to_tool",
                                        "relative_to_sysroot",
                                        "length",
                                        "sdk_alias",
                                        "xcrun_tool",
                                        "system_alias",
                                    ][..]
                                },
                                || &[][..],
                            );
                            schema_branch(
                                current,
                                || -> Result {
                                    object(
                                        i,
                                        &["id", "location", "presence"],
                                        &[
                                            "relative_to_tool",
                                            "relative_to_sysroot",
                                            "sdk_alias",
                                            "xcrun_tool",
                                            "system_alias",
                                        ],
                                    )
                                    .map_err(|e| format!("#/environment/inputs/{index}: {e}"))?;
                                    Ok(())
                                },
                                || -> Result {
                                    object(i, &["id", "location", "presence", "sha256"], optional)?;
                                    hash(&i["sha256"])?;
                                    Ok(())
                                },
                            )?;
                            schema_field(i.get("xcrun_tool"), |tool| {
                                if !xcrun_input(
                                    tool.as_bool(),
                                    i["location"].as_str(),
                                    i.get("relative_to_tool").is_some(),
                                    i.get("relative_to_sysroot").is_some(),
                                    i.get("sdk_alias").is_some(),
                                    i.get("system_alias").is_some(),
                                ) {
                                    return Err(
                                        "xcrun_tool requires an independently bound clang or ld"
                                            .into(),
                                    );
                                }
                                Ok(())
                            })?;
                            schema_field(i.get("system_alias"), |alias| {
                                let location = string(&i["location"])?;
                                if !system_input(
                                    current,
                                    i.get("relative_to_tool").is_some(),
                                    i.get("relative_to_sysroot").is_some(),
                                    i.get("sdk_alias").is_some(),
                                    i["length"].as_u64().is_some(),
                                ) {
                                    return Err(format!(
                                        "{location}: Linux system alias requires its own origin"
                                    ));
                                }
                                crate::system_alias::SystemAlias::parse(
                                    alias,
                                    Some("linux-x86_64"),
                                )
                                .map_err(|e| format!("{location}: {e}"))?
                                .walk(location, false)?;
                                Ok(())
                            })?;
                            schema_field(i.get("sdk_alias"), |alias| {
                                let location = string(&i["location"])?;
                                if !sdk_input(
                                    i.get("relative_to_tool").is_some(),
                                    i.get("relative_to_sysroot").is_some(),
                                ) {
                                    return Err(format!(
                                        "{location}: SDK input requires its own origin"
                                    ));
                                }
                                crate::sdk_alias::SdkAlias::declaration(alias, location)
                                    .map_err(|e| format!("{location}: {e}"))?;
                                Ok(())
                            })?;
                            schema_field(i.get("relative_to_tool"), |tool| {
                                installed_member_program(v, string(tool)?)?;
                                path(&i["location"])?;
                                Ok(())
                            })?;
                            schema_field(i.get("relative_to_sysroot"), |sysroot| {
                                let location = string(&i["location"])?;
                                (|| {
let fields = schema_branch(current, || &["target"][..], || &["target","toolchain"][..]);
schema_branch(current, || -> Result {
                            object(sysroot, &["tool","target"], &[])?;
Ok(()) }, || -> Result {
                            object(sysroot, &["tool", "toolchain", "target"], &[])?;
Ok(()) })?;
                    if !sysroot_input(current, i.get("relative_to_tool").is_some(), i["length"].as_u64().is_some()) {
                            return Err("sysroot input requires its own origin".into());
                        }
                        let tool = string(&sysroot["tool"])?;
                    if !sysroot_program(installed_member_program(v, tool)?) {
                            return Err(
                                "sysroot input requires the registered Verus launcher or native Rust compiler".into()
                            );
                        }
crate::transition::ordered_rows(fields, (), |&field, ()| {
crate::inputs::admit_observation(sysroot_name(string(&sysroot[field])?), || format!("invalid sysroot {field}"))?;
Ok(()) })?;
                        path(&i["location"])
                    })()
                    .map_err(|error| format!("{location}: {error}"))?;
                                Ok(())
                            })?;
                            crate::inputs::admit_observation(
                                length_origin(
                                    i.get("length").is_some(),
                                    i.get("relative_to_sysroot").is_some(),
                                    i.get("system_alias").is_some(),
                                ),
                                || {
                                    "input length requires relative_to_sysroot or system_alias"
                                        .into()
                                },
                            )?;
                            Ok(())
                        },
                    )
                },
                || -> Result {
                    object(i, &["id", "location", "sha256"], &[])?;
                    hash(&i["sha256"])?;
                    Ok(())
                },
            )?;
            let s = string(&i["location"])?;
            schema_branch(
                std::path::Path::new(s).is_absolute(),
                || check_path(s, PathUse::External, ""),
                || path(&i["location"]),
            )?;
            Ok(())
        },
    )?;
    crate::inputs::input_stage((), current, |()| {
        crate::transition::ordered_rows(
            &[
                "validate-git-declaration",
                "validate-preparation-declaration",
            ],
            (),
            |&operation, ()| {
                wire::evidence::<()>(serde_json::json!({"operation":operation,"config":v}))?;
                Ok(())
            },
        )?;
        Ok(())
    })?;
    input_closure(&v["input_closure"], v["schema_version"].as_u64())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 85fc0a2a9f1468ce9a97e8dac77bc62eb79d6d9e7c09287a031624203d91f244 Decode binding records and provide optional fields and coverage shape validation to closure_fields, closure_bindings and closure_sections.
pub(crate) fn input_closure(closure: &Value, version: Option<u64>) -> Result {
    let optional = closure_fields(version, &["bindings", "coverage", "scope"]);
    object(closure, &["status", "unresolved"], optional)?;
    choice(&closure["status"], &["incomplete", "declared-complete"])?;
    strings(&closure["unresolved"])?;
    if !closure_bindings(
        version,
        closure["status"] == "declared-complete",
        closure.get("bindings").is_some(),
    ) {
        return Err("schema v3 declared-complete input closure requires bindings".into());
    }
    if let Some(bindings) = closure.get("bindings") {
        unique(bindings, Some("id"))?;
        for binding in array(bindings)? {
            object(binding, &["id", "consumer", "kind", "inputs"], &[])?;
            string(&binding["id"])?;
            string(&binding["consumer"])?;
            string(&binding["kind"])?;
            nonempty_strings(&binding["inputs"])?;
        }
    }
    closure_sections(
        closure.get("scope").map(Value::as_str),
        version,
        closure["status"] == "incomplete",
        closure["bindings"].is_array(),
        closure["coverage"].is_object(),
        closure.get("coverage"),
        |coverage| crate::input_coverage::shape(coverage, closure),
        || {
            "selected-tests requires a v4 incomplete closure with bindings and explicit coverage"
                .into()
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 5bf037bb8830654ac8191b5001b8523a35622324987b528ceb679c855ba73b48 Read report paths, unit declarations and limit fields, then pass the operation and native owner array to shared_operation.
fn validate_execution_units(v: &Value) -> Result {
    wire::evidence::<()>(
        serde_json::json!({"operation":"report-paths","profile":{"execution_units":v}}),
    )?;
    let fields = object(
        v,
        &[
            "units",
            "shared_operations",
            "collection_limits",
            "report_path",
        ],
        &[],
    )?;
    state_path(
        &fields["report_path"],
        "execution_units.report_path must reside in .chrono-harness/state/",
    )?;
    let units = fields["units"].as_object().ok_or("execution_units.units")?;
    unit_count(units.len())?;
    for (id, unit) in units {
        if !registered_name(id.as_bytes()) {
            return Err(format!("invalid execution unit ID {id}"));
        }
        object(unit, &["tests", "report_path"], &[])?;
        nonempty_strings(&unit["tests"])?;
        state_path(
            &unit["report_path"],
            "execution unit report must reside in .chrono-harness/state/",
        )?;
    }
    let limits = object(
        &fields["collection_limits"],
        &["manifest_bytes", "report_bytes"],
        &[],
    )?;
    for key in ["manifest_bytes", "report_bytes"] {
        if !collection_limit(limits[key].as_u64()) {
            return Err(format!("invalid execution unit limit {key}"));
        }
    }
    let shared = fields["shared_operations"]
        .as_object()
        .ok_or("execution_units.shared_operations")?;
    for (operation, owners) in shared {
        shared_operation(operation, owners.as_array().map(Vec::as_slice), || {
            format!("invalid shared operation assignment {operation}")
        })?;
    }
    Ok(())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 6de670ff14bed24cf95f11d8c7832138cc678bc6aa246d5e5f6918caa86b5e3a Expose the validation result of project_bindings without its native binding map.
pub fn projects(v: &Value) -> Result {
    project_bindings(v).map(|_| ())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary bf58e292301937bebccbac95ce4c0b6ab0ce95b80611344c3637864e4e3bcef4 Read native project and script fields in ordered_rows, preserving project_registry_pair errors and assertion helper owner and operation checks.
pub(crate) fn project_bindings(
    v: &Value,
) -> std::result::Result<
    std::collections::BTreeMap<String, Vec<crate::execution::TestBinding>>,
    String,
> {
    object(
        v,
        &["schema_version", "status", "owners", "projects", "scripts"],
        &[],
    )?;
    let languages = project_registry_languages(v["schema_version"].as_u64())?;
    choice(&v["status"], &["active", "proposed"])?;
    unique(&v["owners"], None)?;
    unique(&v["projects"], Some("id"))?;
    unique(&v["scripts"], Some("id"))?;
    let project_required = project_registry_required(true, languages);
    let script_required = project_registry_required(false, languages);
    crate::transition::ordered_rows(array(&v["projects"])?, (), |p, ()| {
        let owner = |error: String| format!("project {}: {error}", p["id"]);
        object(
            p,
            &project_required,
            &[
                "test_project",
                "tests_for",
                "manifest",
                "lockfile",
                "root",
                "test_groups",
                "assertion_helpers",
            ],
        )
        .map_err(owner)?;
        let kind = string(&p["kind"])?;
        let production =
            project_registry_kind(kind).map_err(|()| format!("unsupported value {kind}"))?;
        crate::inputs::admit_observation(
            project_registry_language(languages, p["language"].as_str()),
            || owner("language: expected nonempty string".into()),
        )?;
        let pair = project_registry_pair(
            Some(production),
            p.get("test_project").is_some(),
            p.get("tests_for").is_some(),
        );
        let pair = match pair {
            Ok(field) => field,
            Err(()) => {
                return Err(format!(
                    "E_TEST_PAIR: project:{} requires exactly one of test_project or tests_for",
                    string(&p["id"])?
                ));
            }
        };
        crate::transition::ordered_rows(&["manifest", "lockfile", "root"], (), |&k, ()| {
            schema_field(p.get(k), |value| {
                path(value)?;
                Ok(())
            })?;
            Ok(())
        })?;
        actions(&p["actions"])?;
        string(&p[pair])?;
        Ok(())
    })?;
    crate::transition::ordered_rows(array(&v["scripts"])?, (), |s, ()| {
        let owner = |error: String| format!("script {} at {}: {error}", s["id"], s["path"]);
        object(
            s,
            &script_required,
            &["test_script", "tests_for", "assertion_helpers"],
        )
        .map_err(owner)?;
        crate::inputs::admit_observation(
            project_registry_language(languages, s["language"].as_str()),
            || owner("language: expected nonempty string".into()),
        )?;
        path(&s["path"])?;
        actions(&s["actions"])?;
        let pair = project_registry_pair(
            None,
            s.get("test_script").is_some(),
            s.get("tests_for").is_some(),
        );
        let pair = match pair {
            Ok(field) => field,
            Err(()) => {
                return Err(format!(
                    "E_TEST_PAIR: script:{} requires exactly one of test_script or tests_for",
                    string(&s["id"])?
                ));
            }
        };
        string(&s[pair])?;
        Ok(())
    })?;
    let bindings = crate::execution::test_bindings(v)?;
    crate::transition::ordered_rows(
        &[("projects", "project"), ("scripts", "script")],
        (),
        |&(key, prefix), ()| {
            crate::transition::ordered_rows(array(&v[key])?, (), |row, ()| {
                schema_field(row.get("assertion_helpers"), |helpers| {
                    crate::inputs::admit_observation(
                        assertion_helpers_allowed(languages, row.get("tests_for").is_some()),
                        || "assertion_helpers requires a schema v2 dedicated test".into(),
                    )?;
                    let owner = format!("{prefix}:{}", string(&row["id"])?);
                    let entries = helpers
                        .as_object()
                        .ok_or("assertion_helpers must map test identities to operations")?
                        .iter()
                        .collect::<Vec<_>>();
                    crate::transition::ordered_rows(&entries, (), |&(test, operations), ()| {
                        let entries = bindings.get(test).map_or(&[][..], Vec::as_slice);
                        let bound = entries.first().map(|entry| entry.owner.as_str());
                        crate::inputs::admit_observation(
                            assertion_helper_owner(entries.len(), bound, &owner),
                            || format!("E_TEST_BINDING: {test} is not a dedicated test of {owner}"),
                        )?;
                        let operations = array(operations)?;
                        crate::inputs::admit_observation(
                            assertion_operations_nonempty(operations.len()),
                            || format!("assertion_helpers: empty operation list for {test}"),
                        )?;
                        let seen = StringHashSet::new();
                        crate::transition::ordered_rows(
                            operations,
                            seen,
                            |operation, mut seen| {
                                match admit_assertion_operation(operation.as_str(), &mut seen) {
                                    Ok(()) => (),
                                    Err(AssertionOperationError::ExpectedName) => {
                                        return Err("expected nonempty string".into());
                                    }
                                    Err(AssertionOperationError::Duplicate(name)) => {
                                        return Err(format!("duplicate ID {name}"));
                                    }
                                }
                                Ok(seen)
                            },
                        )?;
                        Ok(())
                    })
                })?;
                Ok(())
            })?;
            Ok(())
        },
    )?;
    Ok(bindings)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 0662e488536d8f15044df10ac319f201415702a0eac4a3abc11f8c584422f412 Supply reserved_files presence including explicit JSON null to concrete_inventory.
pub(crate) fn require_concrete_filemap(v: &Value) -> Result {
    concrete_inventory(v.get("reserved_files").is_some())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary a70e36576010ac6b6fd10b8597d128a7c0f3c8bcfc5e526c7ce4c748601f459e Supply the JSON version, freeze presence, object fields and status checks to check_header.
pub(crate) fn filemap_header(v: &Value) -> Result {
    check_header(
        v["schema_version"].as_u64(),
        v.get("contract_freeze").is_some(),
        || {
            object(
                v,
                &[
                    "schema_version",
                    "status",
                    "cost_models",
                    "files",
                    "project_edges",
                    "test_costs",
                    "execution_plans",
                ],
                &[
                    "execution_scheduling",
                    "configuration_edges",
                    "require_new_file_classification",
                    "reference_syntax",
                    "contract_freeze",
                ],
            )?;
            choice(&v["status"], &["active", "proposed"])
        },
        || {
            object(
                v,
                &[
                    "schema_version",
                    "status",
                    "cost_models",
                    "files",
                    "project_edges",
                    "test_costs",
                ],
                &["contract_freeze"],
            )?;
            choice(&v["status"], &["active", "proposed"])
        },
        || common(v, &["cost_models", "files", "project_edges", "test_costs"]),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 9c0b218b86c6e983bb1696e5e2c4a674732c6fe3607048a613995726ac3ba168 Project owner and cost, the surface allowlist and registered edge iteration to check_file_fields and check_rows.
fn file_registration(v: &Value) -> Result {
    check_file_fields(
        v["owner"].as_str(),
        v["cost"].as_str(),
        || {
            choice(
                &v["surface"],
                &[
                    "product",
                    "test",
                    "documentation",
                    "membership",
                    "instruction-policy",
                    "judge-policy",
                    "judge-implementation",
                ],
            )
        },
        || check_rows(array(&v["edges"])?, |e| edge(e, false)),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 0d7a2394386ed4f60ec1fe86c1986c35b35dd459d9a8f75012fc1beaafceee12 Supply exact and directory JSON readers to reservation_kind and validate literal paths and reservation_suffix.
pub(crate) fn reservation(v: &Value) -> Result<crate::registrations::ReservationSelector<'_>> {
    use crate::registrations::ReservationSelector;
    object(
        v,
        &["selector", "owner", "surface", "cost", "edges"],
        &["verification"],
    )?;
    file_registration(v)?;
    let selector = &v["selector"];
    reservation_kind(
        selector.get("path").is_some(),
        || {
            object(selector, &["path"], &[])?;
            let path = string(&selector["path"])?;
            literal_path(path)?;
            Ok(ReservationSelector::Path(path))
        },
        || {
            object(selector, &["directory", "suffix"], &[])?;
            let directory = string(&selector["directory"])?;
            literal_path(directory)?;
            let suffix = string(&selector["suffix"])?;
            if !reservation_suffix(suffix.as_bytes()) {
                return Err(format!("invalid FILEMAP reservation suffix: {suffix:?}"));
            }
            Ok(ReservationSelector::Directory { directory, suffix })
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 3467a16866275d8d324c57b75c3c02f85482307c1d47835823edb2975ec54da8 Read FILEMAP JSON and native path components. Select v2 declarations via input_stage and enforce registered policies and configured_edges in order.
pub fn filemap(v: &Value) -> Result {
    require_concrete_filemap(v)?;
    filemap_header(v)?;
    let plan_operations = Vec::new();
    let plan_operations = crate::inputs::input_stage(
        plan_operations,
        v["schema_version"] == 2,
        |mut plan_operations| {
            schema_field(v.get("require_new_file_classification"), |required| {
                boolean(required)?;
                Ok(())
            })?;
            schema_field(v.get("reference_syntax"), |declaration| {
                validate_reference_syntax(declaration)?;
                Ok(())
            })?;
            let plans = crate::execution::plans(v)?;
            for plan in plans.values() {
                plan_operations.extend(plan.operations.iter().cloned());
            }
            schema_field(v.get("execution_scheduling"), |policy| {
                let policy: crate::execution::Scheduling =
                    serde_json::from_value(policy.clone()).map_err(|e| e.to_string())?;
                policy.validate()?;
                Ok(())
            })?;
            Ok(plan_operations)
        },
    )?;
    let costs = v["cost_models"]
        .as_object()
        .ok_or("cost_models object")?
        .values()
        .collect::<Vec<_>>();
    crate::transition::ordered_rows(&costs, (), |&c, ()| {
        object(
            c,
            &["cpu_ms", "wall_ms", "peak_rss_bytes", "io_bytes", "basis"],
            &[],
        )?;
        crate::transition::ordered_rows(
            &["cpu_ms", "wall_ms", "peak_rss_bytes", "io_bytes"],
            (),
            |&k, ()| {
                crate::inputs::input_stage((), !c[k].is_null(), |()| {
                    number(&c[k])?;
                    Ok(())
                })?;
                Ok(())
            },
        )?;
        string(&c["basis"])?;
        Ok(())
    })?;
    let declared_sources = Vec::new();
    unique(&v["files"], Some("path"))?;
    let declared_sources = crate::transition::ordered_rows(
        array(&v["files"])?,
        declared_sources,
        |f, mut declared_sources| {
            object(
                f,
                &["path", "owner", "surface", "cost", "edges"],
                &["symlink", "projection", "verification"],
            )?;
            crate::inputs::input_stage((), !f["verification"].is_null(), |()| {
                declared_sources
                    .push(serde_json::json!({"path":f["path"],"verification":f["verification"]}));
                Ok(())
            })?;
            path(&f["path"])?;
            file_registration(f)?;
            schema_field(f.get("symlink"), |s| {
                let s = string(s)?;
                crate::inputs::admit_observation(!std::path::Path::new(s).is_absolute(), || {
                    "absolute symlink target".into()
                })?;
                Ok(())
            })?;
            schema_field(f.get("projection"), |p| {
                object(p, &["sources", "producer", "scope"], &[])?;
                paths(&p["sources"])?;
                string(&p["producer"])?;
                choice(&p["scope"], &["managed-block", "whole-file"])?;
                Ok(())
            })?;
            Ok(declared_sources)
        },
    )?;
    source_verdicts(declared_sources.len(), || {
        source_declarations(&serde_json::json!({
            "operation":"source-declarations", "files":declared_sources, "operations":plan_operations, "reference_paths":[]
        }))
    })?;
    crate::transition::ordered_rows(array(&v["project_edges"])?, (), |e, ()| {
        edge(e, true)?;
        Ok(())
    })?;
    schema_field(v.get("configuration_edges"), |table| {
        object(table, &["schema", "configurations"], &[])?;
        choice(&table["schema"], &["chrono-filemap-configuration-edges/v1"])?;
        let configurations = array(&table["configurations"])?;
        configured_edges(configurations.len(), true)?;
        unique(&table["configurations"], Some("config"))?;
        crate::transition::ordered_rows(configurations, (), |row, ()| {
            object(row, &["config", "edges"], &[])?;
            path(&row["config"])?;
            crate::inputs::admit_observation(
                crate::inputs::first_match(array(&v["files"])?, |file| {
                    file["path"] == row["config"]
                })
                .is_some(),
                || "configuration edge policy is not a registered file".into(),
            )?;
            let edges = array(&row["edges"])?;
            configured_edges(edges.len(), false)?;
            crate::transition::ordered_rows(edges, (), |e, ()| {
                edge(e, true)?;
                Ok(())
            })?;
            Ok(())
        })?;
        Ok(())
    })?;
    unique(&v["test_costs"], Some("test"))?;
    crate::transition::ordered_rows(array(&v["test_costs"])?, (), |c, ()| {
        object(c, &["test", "cost"], &[])?;
        string(&c["cost"])?;
        Ok(())
    })?;
    Ok(())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 2cdaa3fbc12e5efdd4e52079232f3636c1b8dc7389f6e5f15b1d3f98f1e27e5e Copy JSON bindings, remove historical fields only after legacy_judge, and pass validated records to the scheduling interface.
pub fn judges(v: &Value) -> Result {
    common_versions(v, &["migration_validator", "judges"], &[1, 2])?;
    string(&v["migration_validator"])?;
    unique(&v["judges"], Some("id"))?;
    let mut bindings = array(&v["judges"])?.to_vec();
    for (index, binding) in bindings.iter_mut().enumerate() {
        path(&binding["executable"])?;
        if legacy_judge(
            v["schema_version"] == 1,
            || string(&binding["version"]).map(|_| ()),
            || hash(&binding["sha256"]),
        )? {
            let fields = binding.as_object_mut().ok_or("expected judge object")?;
            fields.remove("version");
            fields.remove("sha256");
        }
        judge_fields(binding).map_err(|e| format!("#/judges/{index}: {e}"))?;
    }
    wire::evidence::<()>(serde_json::json!({"operation":"validate-schedule","bindings":bindings}))?;
    Ok(())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary d5f93bf1bd7b0c90d8659aca89c9414323a6d61771b00f1f678069a73ff6619e Pass the JSON binding and verified judge fields to object without optional fields.
pub(crate) fn judge_fields(binding: &Value) -> Result {
    object(binding, &required_judge_fields(), &[]).map(|_| ())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 30da9a9b686725c95257c7c5c39a6c97c95afc101ede5358f08dbe8a35276d90 Use native version and JSON observations for schema_branch and historical_selector. Check methods, mappings and retirements via ordered_rows.
pub fn workflow(v: &Value) -> Result {
    let fields = [
        "target_branch",
        "feature_prefix",
        "integration_prefix",
        "staleness",
        "stability",
        "semantic_changes_require_integration",
        "mixed_change",
        "integration",
        "retirements",
        "migrations",
    ];
    schema_branch(
        historical_profiles(v["schema_version"].as_u64()),
        || -> Result {
            let mut required = vec!["schema_version", "status", "historical_profiles"];
            required.extend(fields);
            object(v, &required, &[])?;
            choice(&v["status"], &["active", "proposed"])?;
            unique(&v["historical_profiles"], Some("id"))?;
            crate::transition::ordered_rows(
                array(&v["historical_profiles"])?,
                (),
                |profile, ()| {
                    let fields = vec![
                        "id",
                        "script",
                        "test",
                        "mappings",
                        "legacy_records",
                        "ambiguities",
                    ];
                    schema_branch(
                        transition_profile(
                            v["schema_version"].as_u64(),
                            profile.get("from_versions").is_some(),
                        ),
                        || -> Result {
                            let mut fields = fields.clone();
                            fields.extend(["from_versions", "to_versions"]);
                            object(profile, &fields, &["method_replacements"])?;
                            crate::transition::ordered_rows(
                                &["from_versions", "to_versions"],
                                (),
                                |&side, ()| {
                                    let versions = object(
                                        &profile[side],
                                        &["config", "filemap", "projects", "judges", "workflow"],
                                        &[],
                                    )?;
                                    crate::inputs::admit_observation(
                                        crate::inputs::first_match(
                                            &versions.values().collect::<Vec<_>>(),
                                            |v| !valid_version(v.as_u64()),
                                        )
                                        .is_none(),
                                        || {
                                            "historical schema versions must be positive integers"
                                                .into()
                                        },
                                    )?;
                                    Ok(())
                                },
                            )?;
                            historical_selector(
                                profile["from_versions"] == profile["to_versions"],
                            )?;
                            Ok(())
                        },
                        || -> Result {
                            let mut fields = fields.clone();
                            fields.extend(["filemap_version", "profile_path"]);
                            object(profile, &fields, &["method_replacements"])?;
                            path(&profile["profile_path"])?;
                            crate::inputs::admit_observation(
                                profile["filemap_version"] == 1,
                                || {
                                    "only explicitly declared historical FILEMAP v1 profiles are supported".into()
                                },
                            )?;
                            Ok(())
                        },
                    )?;
                    crate::transition::ordered_rows(&["script", "test"], (), |&k, ()| {
                        string(&profile[k])?;
                        Ok(())
                    })?;
                    crate::transition::ordered_rows(
                        array(&profile["mappings"])?,
                        (),
                        |mapping, ()| {
                            object(mapping, &["from", "to"], &[])?;
                            string(&mapping["from"])?;
                            string(&mapping["to"])?;
                            Ok(())
                        },
                    )?;
                    schema_field(profile.get("method_replacements"), |replacements| {
                        let seen = BTreeSet::new();
                        crate::transition::ordered_rows(
                            array(replacements)?,
                            seen,
                            |replacement, mut seen| {
                                object(replacement, &["from", "to", "reason"], &[])?;
                                string(&replacement["reason"])?;
                                crate::transition::ordered_rows(
                                    &["from", "to"],
                                    (),
                                    |&side, ()| {
                                        let method = &replacement[side];
                                        object(
                                            method,
                                            &["owner", "operation", "tool", "argv"],
                                            &["output_contract"],
                                        )?;
                                        crate::transition::ordered_rows(
                                            &["owner", "operation", "tool"],
                                            (),
                                            |&key, ()| {
                                                string(&method[key])?;
                                                Ok(())
                                            },
                                        )?;
                                        strings(&method["argv"])?;
                                        output_contract(&method["output_contract"])?;
                                        Ok(())
                                    },
                                )?;
                                let operation = string(&replacement["from"]["operation"])?;
                                if !method_change(
                                    seen.insert(operation),
                                    operation,
                                    replacement["to"]["operation"].as_str(),
                                    replacement["from"] == replacement["to"],
                                ) {
                                    return Err(
                                        "invalid/duplicate historical method replacement".into()
                                    );
                                }
                                Ok(seen)
                            },
                        )?;
                        Ok(())
                    })?;
                    crate::transition::ordered_rows(
                        array(&profile["legacy_records"])?,
                        (),
                        |record, ()| {
                            object(record, &["collection", "id", "definition", "nodes"], &[])?;
                            choice(&record["collection"], &["scripts"])?;
                            string(&record["id"])?;
                            strings(&record["nodes"])?;
                            Ok(())
                        },
                    )?;
                    crate::transition::ordered_rows(
                        array(&profile["ambiguities"])?,
                        (),
                        |repair, ()| {
                            object(repair, &["node", "definitions", "replacement"], &[])?;
                            string(&repair["node"])?;
                            strings(&repair["definitions"])?;
                            string(&repair["replacement"])?;
                            Ok(())
                        },
                    )?;
                    Ok(())
                },
            )?;
            Ok(())
        },
        || -> Result {
            common(v, &fields)?;
            Ok(())
        },
    )?;
    crate::transition::ordered_rows(
        &["target_branch", "feature_prefix", "integration_prefix"],
        (),
        |&k, ()| {
            string(&v[k])?;
            Ok(())
        },
    )?;
    object(
        &v["staleness"],
        &["max_behind_commits", "max_age_hours", "combine"],
        &[],
    )?;
    crate::transition::ordered_rows(&["max_behind_commits", "max_age_hours"], (), |&k, ()| {
        number(&v["staleness"][k])?;
        Ok(())
    })?;
    choice(&v["staleness"]["combine"], &["any-exceeded"])?;
    unique(&v["stability"], Some("id"))?;
    crate::transition::ordered_rows(array(&v["stability"])?, (), |s, ()| {
        object(s, &["id", "paths", "tests", "reason"], &[])?;
        paths(&s["paths"])?;
        strings(&s["tests"])?;
        string(&s["reason"])?;
        Ok(())
    })?;
    boolean(&v["semantic_changes_require_integration"])?;
    object(
        &v["mixed_change"],
        &["level", "code", "requires_acknowledgement"],
        &[],
    )?;
    choice(&v["mixed_change"]["level"], &["warning"])?;
    string(&v["mixed_change"]["code"])?;
    if !warning_only(v["mixed_change"]["requires_acknowledgement"].as_bool()) {
        return Err("mixed warning cannot require acknowledgement".into());
    }
    object(&v["integration"], &["tests", "bind", "evidence"], &[])?;
    strings(&v["integration"]["tests"])?;
    strings(&v["integration"]["bind"])?;
    path(&v["integration"]["evidence"])?;
    crate::transition::ordered_rows(array(&v["retirements"])?, (), |r, ()| {
        retirement(r)?;
        Ok(())
    })?;
    crate::transition::ordered_rows(array(&v["migrations"])?, (), |m, ()| {
        object(
            m,
            &["from_version", "to_version", "mappings", "reason"],
            &["script", "test"],
        )?;
        crate::transition::ordered_rows(&["from_version", "to_version"], (), |&k, ()| {
            crate::inputs::admit_observation(m[k].as_u64().is_some(), || {
                "migration version must be integer".into()
            })?;
            Ok(())
        })?;
        string(&m["reason"])?;
        crate::inputs::admit_observation(
            conversion_pair(m.get("script").is_some(), m.get("test").is_some()),
            || "data conversion script and test must be declared together".into(),
        )?;
        crate::transition::ordered_rows(&["script", "test"], (), |&k, ()| {
            schema_field(m.get(k), |value| {
                string(value)?;
                Ok(())
            })?;
            Ok(())
        })?;
        crate::transition::ordered_rows(array(&m["mappings"])?, (), |pair, ()| {
            object(pair, &["from", "to"], &[])?;
            crate::inputs::admit_observation(
                migration_mapping(pair["from"].is_null(), pair["to"].is_null()),
                || "empty migration mapping".into(),
            )?;
            crate::transition::ordered_rows(&["from", "to"], (), |&k, ()| {
                optional_target(pair[k].is_null(), pair[k].as_str())?;
                Ok(())
            })?;
            Ok(())
        })?;
        Ok(())
    })?;
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary bcf84c980c23b583cf5b42be87ffca9bdd37a23161f06629e171cb2968bf2dc2 Read retirement identity and reason and pass the replacement null and string observations to optional_target.
pub(crate) fn retirement(r: &Value) -> Result<()> {
    object(r, &["kind", "id", "replacement", "reason"], &[])?;
    choice(&r["kind"], &["project", "test", "script", "judge"])?;
    string(&r["id"])?;
    string(&r["reason"])?;
    optional_target(r["replacement"].is_null(), r["replacement"].as_str())
}
