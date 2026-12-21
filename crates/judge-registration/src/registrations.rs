//! Shared strict registration data; loading does not assert readiness or semantic validity.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
fn local_requirement(parts: Option<(&str, &str)>, owner: &str, strict: bool) -> (ok: bool)
    ensures ok == (parts matches Some((product, name)) && product@ == owner@ &&
        bytes(name).len() > 0 && (forall|i: int| 0 <= i < bytes(name).len() ==>
            id_byte(#[trigger] bytes(name)[i]) && (strict && bytes(name)[i] == 45 ==>
                0 < i && i + 1 < bytes(name).len() && bytes(name)[i - 1] != 45))),
{
    match parts {
        Some((product, name)) => product == owner && criterion_id(name.as_bytes(), strict),
        None => false,
    }
}

fn rule_records<T>(state: Option<&str>, rules: Option<T>) -> (out: std::result::Result<T, &'static str>)
    ensures out == if !(state matches Some(s) && s@ == "current"@) { Err("guide is not current") }
        else { match rules { None => Err("missing rules"), Some(rows) => Ok(rows) } },
{
    if state != Some("current") { return Err("guide is not current"); }
    rules.ok_or("missing rules")
}

fn check_registries<J, P, F, W>(judges: J, projects: P, filemap: F, workflow: W)
    -> (out: std::result::Result<(), String>)
    where J: FnOnce() -> std::result::Result<(), String>, P: FnOnce() -> std::result::Result<(), String>,
          F: FnOnce() -> std::result::Result<(), String>, W: FnOnce() -> std::result::Result<(), String>,
    requires judges.requires(()), projects.requires(()), filemap.requires(()), workflow.requires(()),
    ensures (out.is_err() && judges.ensures((), out)) ||
        (judges.ensures((), Ok(())) && (
            (out.is_err() && projects.ensures((), out)) ||
            (projects.ensures((), Ok(())) && (
                (out.is_err() && filemap.ensures((), out)) ||
                (filemap.ensures((), Ok(())) && workflow.ensures((), out)))))),
{
    judges()?;
    projects()?;
    filemap()?;
    workflow()
}

fn judge_error<T, F: FnOnce() -> T, G: FnOnce() -> T>(current: bool, located: F, plain: G)
    -> (out: T)
    requires located.requires(()), plain.requires(()),
    ensures if current { located.ensures((), out) } else { plain.ensures((), out) },
{
    if current { located() } else { plain() }
}

pub(crate) fn retirement_match(kind: Option<&str>, id: Option<&str>, expected: &str, key: &str) -> (same: bool)
    ensures same == ((kind matches Some(k) && k@ == expected@) && (id matches Some(i) && i@ == key@)),
{ kind == Some(expected) && id == Some(key) }

enum RoleError { Stale, Unsupported }

fn binding_role(listed: Option<bool>, kind: &str) -> (out: std::result::Result<&'static str, RoleError>)
    ensures match listed {
        Some(false) => out == Err::<&str,RoleError>(RoleError::Stale),
        _ => match out {
            Ok(r) => (kind@ == "source"@ && r@ == "implements"@)
                || (kind@ == "proof"@ && r@ == "checks"@)
                || (kind@ == "test"@ && r@ == "checks"@)
                || (kind@ == "document"@ && r@ == "references"@)
                || (kind@ == "rule"@ && r@ == "consumes"@)
                || (kind@ == "host"@ && r@ == "consumes"@),
            Err(e) => e == RoleError::Unsupported && kind@ != "source"@ && kind@ != "proof"@ && kind@ != "test"@
                && kind@ != "document"@ && kind@ != "rule"@ && kind@ != "host"@,
        },
    },
{
    if listed == Some(false) { return Err(RoleError::Stale); }
    binding_relation(kind).ok_or(RoleError::Unsupported)
}

fn effective_config<T, F>(standalone: bool, composed: Option<T>, apply: F)
    -> (out: std::result::Result<T, String>) where F: FnOnce() -> std::result::Result<T, String>,
    requires standalone ==> apply.requires(()),
    ensures if standalone { apply.ensures((), out) } else { match composed {
        Some(value) => out == Ok::<T, String>(value),
        None => out matches Err(e) && e@ == "missing effective config"@,
    } },
{
    if standalone { return apply(); }
    composed.ok_or("missing effective config".to_string())
}

fn finish_filemap<V, T, E, R, C, F>(view: V, tree: Option<T>, expand: R, concrete: C, freeze: F)
    -> (out: std::result::Result<V, E>)
    where R: FnOnce(V, T) -> std::result::Result<V, E>, C: FnOnce(&V) -> std::result::Result<(), E>, F: FnOnce(&V) -> std::result::Result<(), E>,
    requires
        forall|t:T| tree == Some(t) ==> #[trigger] expand.requires((view, t)),
        tree.is_none() ==> concrete.requires((&view,)),
        forall|v:&V| #[trigger] freeze.requires((v,)),
    ensures match tree {
        Some(t) => match out {
            Ok(value) => expand.ensures((view, t), Ok(value)) && freeze.ensures((&value,), Ok(())),
            Err(e) => expand.ensures((view, t), Err(e)) ||
                exists|v:V| #[trigger] expand.ensures((view, t), Ok(v)) && freeze.ensures((&v,), Err(e)),
        },
        None => match out {
            Ok(v) => v == view && concrete.ensures((&view,), Ok(())) && freeze.ensures((&view,), Ok(())),
            Err(e) => concrete.ensures((&view,), Err(e)) ||
                (concrete.ensures((&view,), Ok(())) && freeze.ensures((&view,), Err(e))),
        },
    },
{
    let value = match tree {
        Some(t) => {
            let value = expand(view, t)?;
            assert(expand.ensures((view,t), Ok(value)));
            value
        },
        None => { concrete(&view)?; view },
    };
    freeze(&value)?;
    Ok(value)
}

fn environment_keys<'a>(mut inherited: Vec<&'a str>, mut fixed: Vec<&'a str>)
    -> (out: Vec<&'a str>)
    ensures out@ == inherited@ + fixed@,
{
    inherited.append(&mut fixed);
    inherited
}

fn edge_nodes<'a>(project: bool, from: Option<&'a str>, to: Option<&'a str>)
    -> (out: (Option<&'a str>, Option<&'a str>))
    ensures out == (if project { from } else { None }, to),
{
    (if project { from } else { None }, to)
}

fn alias_owner(owner: &str, identity: &str) -> (bound: bool)
    ensures bound == (owner@ == identity@),
{ owner == identity }

fn append_definition<T>(definitions: &mut Vec<T>, definition: T)
    ensures final(definitions)@ == old(definitions)@.push(definition),
{ definitions.push(definition); }

fn historical_kind<K>(id: &[u8], test: K, script: K) -> (kind: K)
    ensures kind == if id.len() >= 5 && id@[0] == 116 && id@[1] == 101 && id@[2] == 115
        && id@[3] == 116 && id@[4] == 58 { test } else { script },
{
    if historical_test(id) { test } else { script }
}

fn operation_key<'a>(parts: Option<(&'a str,&'a str)>) -> (out: Option<&'a str>)
    ensures out == match parts {
        Some((namespace,key)) if namespace@ == "operation"@ => Some(key),
        _ => None,
    },
{
    match parts {
        Some((namespace,key)) if namespace == "operation" => Some(key),
        _ => None,
    }
}

fn operation_node<'a, F: FnOnce(&'a str) -> bool>(name: Option<&'a str>, referenced: F)
    -> (out: Option<&'a str>)
    requires forall|s: &'a str| name == Some(s) ==> #[trigger] referenced.requires((s,)),
    ensures match name {
        Some(s) => (out == Some(s) && referenced.ensures((s,), true))
            || (out.is_none() && referenced.ensures((s,), false)),
        None => out.is_none(),
    },
{
    let s = name?;
    if referenced(s) { Some(s) } else { None }
}

fn bound_owner<T, F: Fn(&T) -> bool>(bindings: &[T], matches: F) -> (found: bool)
    requires forall|b: &T| #[trigger] matches.requires((b,)),
    ensures if found {
        exists|i:int| 0 <= i < bindings.len() && matches.ensures((&#[trigger] bindings@[i],), true)
    } else {
        forall|i:int| 0 <= i < bindings.len() ==> matches.ensures((&#[trigger] bindings@[i],), false)
    },
{
    for i in 0..bindings.len()
        invariant
            forall|b: &T| #[trigger] matches.requires((b,)),
            forall|j:int| 0 <= j < i ==> matches.ensures((&#[trigger] bindings@[j],), false),
    {
        if matches(&bindings[i]) { return true; }
    }
    false
}

fn changed_entry<K, V, F: FnOnce(&K) -> bool>(key: K, value: V, changed: F)
    -> (out: Option<(K, V)>)
    requires changed.requires((&key,)),
    ensures match out {
        Some(pair) => pair == (key, value) && changed.ensures((&key,), true),
        None => changed.ensures((&key,), false),
    },
{
    if changed(&key) { Some((key, value)) } else { None }
}

fn historical_operation<'a>(id: &[u8], operation: Option<&'a str>) -> (out: Option<&'a str>)
    ensures out == if id.len() >= 5 && id@[0] == 116 && id@[1] == 101 && id@[2] == 115
        && id@[3] == 116 && id@[4] == 58 { operation } else { None },
{
    if historical_test(id) { operation } else { None }
}

fn historical_test(id: &[u8]) -> (yes: bool)
    ensures yes == (id.len() >= 5 && id@[0] == 116 && id@[1] == 101 && id@[2] == 115
        && id@[3] == 116 && id@[4] == 58),
{
    id.len() >= 5 && id[0] == b't' && id[1] == b'e' && id[2] == b's' && id[3] == b't' && id[4] == b':'
}

fn criterion_label(length: usize, oid: bool) -> (ok: bool)
    ensures ok == (length == 40 && oid),
{ length == 40 && oid }

fn coverage_gap(scoped: bool, consumer: bool) -> (out: std::result::Result<bool, ()>)
    ensures out == if consumer { Ok(false) } else if scoped { Ok(true) } else { Err(()) },
{
    if consumer { Ok(false) } else if scoped { Ok(true) } else { Err(()) }
}

enum CriterionError { Invalid, Duplicate }

fn admit_criterion<F: FnOnce() -> bool>(local: bool, label: bool, insert: F)
    -> (out: std::result::Result<(), CriterionError>)
    requires local && label ==> insert.requires(()),
    ensures if !local || !label { out == Err(CriterionError::Invalid) }
        else { match out {
            Ok(()) => insert.ensures((), true),
            Err(CriterionError::Duplicate) => insert.ensures((), false),
            _ => false,
        } },
{
    if !local || !label { return Err(CriterionError::Invalid); }
    if insert() { Ok(()) } else { Err(CriterionError::Duplicate) }
}

fn binding_coverage<T, V, F: FnOnce(T) -> std::result::Result<V, String>>(scope: Option<T>, reconcile: F)
    -> (out: std::result::Result<Option<V>, String>)
    requires forall|s: T| scope == Some(s) ==> #[trigger] reconcile.requires((s,)),
    ensures match scope {
        None => out == Ok(None),
        Some(s) => match out {
            Ok(Some(delta)) => reconcile.ensures((s,), Ok(delta)),
            Err(e) => reconcile.ensures((s,), Err(e)),
            _ => false,
        },
    },
{
    match scope { Some(s) => Ok(Some(reconcile(s)?)), None => Ok(None) }
}

fn previous_graph<B,S,T,A,C,G>(base: Option<B>, eligible: A, scope: C, graph: G)
    -> (out: std::result::Result<Option<(S,T)>,String>)
    where A: FnOnce(&B) -> bool, C: FnOnce(&B) -> std::result::Result<S,String>,
        G: FnOnce(B,&S) -> std::result::Result<T,String>,
    requires forall|b:&B| #[trigger] eligible.requires((b,)),
        forall|b:&B| #[trigger] scope.requires((b,)),
        forall|b:B,s:&S| #[trigger] graph.requires((b,s)),
    ensures match base {
        None => out == Ok(None),
        Some(b) => (eligible.ensures((&b,),false)
            && (out matches Err(e) && e@ == "expected a single base for the same repository"@)) ||
            (eligible.ensures((&b,),true) && (
                (out matches Err(e) && scope.ensures((&b,),Err(e))) ||
                exists|s:S| #[trigger] scope.ensures((&b,),Ok(s)) && match out {
                    Err(e) => graph.ensures((b,&s),Err(e)),
                    Ok(Some((before,old))) => before == s && graph.ensures((b,&s),Ok(old)),
                    _ => false,
                })),
    },
{
    let Some(b) = base else { return Ok(None); };
    if !eligible(&b) { return Err("expected a single base for the same repository".to_string()); }
    let before = scope(&b)?;
    let old = graph(b,&before)?;
    Ok(Some((before,old)))
}

fn first_disposition<F: FnOnce() -> bool>(removed: bool, claim: F) -> (first: bool)
    requires removed ==> claim.requires(()),
    ensures if removed { claim.ensures((), first) } else { !first },
{
    removed && claim()
}

fn lost_binding<T,F: Fn(&T) -> bool>(rows: Option<&[T]>, keeps: F) -> (lost: bool)
    requires forall|row:&T| #[trigger] keeps.requires((row,)),
    ensures match rows {
        None => lost,
        Some(items) => if lost {
            forall|j:int| 0 <= j < items.len() ==> keeps.ensures((&#[trigger] items@[j],), false)
        } else {
            exists|j:int| 0 <= j < items.len() && keeps.ensures((&#[trigger] items@[j],), true)
        },
    },
{
    let Some(items) = rows else { return true; };
    !bound_owner(items, keeps)
}

enum EndpointChange<T> { Added, Changed(T), Same }

fn endpoint_change<T, F: FnOnce(&T) -> bool>(prior: Option<T>, equal: F)
    -> (out: EndpointChange<T>)
    requires forall|t: T| prior == Some(t) ==> #[trigger] equal.requires((&t,)),
    ensures match prior {
        None => out == EndpointChange::<T>::Added,
        Some(t) => match out {
            EndpointChange::Changed(previous) => previous == t && equal.ensures((&t,), false),
            EndpointChange::Same => equal.ensures((&t,), true),
            _ => false,
        },
    },
{
    match prior {
        None => EndpointChange::Added,
        Some(t) => if equal(&t) { EndpointChange::Same } else { EndpointChange::Changed(t) },
    }
}

fn record_change<T,U>(kind: EndpointChange<T>, id: U, added: &mut Vec<U>, changed: &mut Vec<U>)
    -> (previous: Option<T>)
    ensures match kind {
        EndpointChange::Added => previous.is_none() && final(added)@ == old(added)@.push(id)
            && final(changed)@ == old(changed)@,
        EndpointChange::Same => previous.is_none() && final(added)@ == old(added)@
            && final(changed)@ == old(changed)@,
        EndpointChange::Changed(prior) => previous == Some(prior) && final(added)@ == old(added)@
            && final(changed)@ == old(changed)@.push(id),
    },
{
    match kind {
        EndpointChange::Added => { added.push(id); None },
        EndpointChange::Same => None,
        EndpointChange::Changed(prior) => { changed.push(id); Some(prior) },
    }
}

fn binding_scope<T, F: FnOnce() -> std::result::Result<T, String>>(
    criteria: bool, base: bool, successors: usize, load: F,
) -> (out: std::result::Result<Option<T>, String>)
    requires load.requires(()),
    ensures if criteria || base || successors != 0 { match out {
        Ok(Some(scope)) => load.ensures((), Ok(scope)),
        Err(e) => load.ensures((), Err(e)),
        _ => false,
    } } else { out == Ok(None) },
{
    if criteria || base || successors > 0 { Ok(Some(load()?)) } else { Ok(None) }
}

fn same_base(old: &str, new: &str, nested: bool, successors: usize) -> (ok: bool)
    ensures ok == (old@ == new@ && !nested && successors == 0),
{ old == new && !nested && successors == 0 }

fn keeps_binding(role: &str, prior: &str, key: &str, path: &str) -> (ok: bool)
    ensures ok == (role@ == prior@ && (role@ != "rule"@ || key@ == path@)),
{ role == prior && (role != "rule" || key == path) }

fn disposition(removed: bool, first: bool, reason: &str, distinct: usize, count: usize) -> (ok: bool)
    ensures ok == (removed && first && reason@.len() > 0 && distinct == count),
{ removed && first && !reason.is_empty() && distinct == count }

enum MappingError { Invalid, Unknown(usize) }

// An invalid disposition wins even if its first target is absent.
fn check_mapping<T, F: Fn(&T) -> (bool, bool)>(
    removed: bool, first: bool, reason: &str, distinct: usize, targets: &[T], lookup: F,
) -> (out: std::result::Result<Vec<bool>, MappingError>)
    requires forall|t: &T| #[trigger] lookup.requires((t,)),
    ensures if !removed || !first || reason@.len() == 0 || distinct != targets.len() {
        out == Err(MappingError::Invalid)
    } else {
        match out {
            Ok(gaps) => gaps.len() == targets.len() && forall|j: int| 0 <= j < targets.len() ==>
                lookup.ensures((&#[trigger] targets@[j],), (true, gaps@[j])),
            Err(MappingError::Unknown(i)) => i < targets.len()
                && (exists|gap: bool| #[trigger] lookup.ensures((&targets@[i as int],), (false, gap)))
                && forall|j: int| 0 <= j < i ==> (
                    lookup.ensures((&#[trigger] targets@[j],), (true, true)) ||
                    lookup.ensures((&targets@[j],), (true, false))),
            _ => false,
        }
    },
{
    if !disposition(removed, first, reason, distinct, targets.len()) { return Err(MappingError::Invalid); }
    let mut gaps = Vec::new();
    for i in 0..targets.len()
        invariant
            removed && first && reason@.len() != 0 && distinct == targets.len(),
            gaps.len() == i,
            forall|t: &T| #[trigger] lookup.requires((t,)),
            forall|j: int| 0 <= j < i ==> lookup.ensures((&#[trigger] targets@[j],), (true, gaps@[j])),
    {
        let (known, gap) = lookup(&targets[i]);
        if !known {
            assert forall|j: int| 0 <= j < i implies
                lookup.ensures((&#[trigger] targets@[j],), (true, true)) ||
                lookup.ensures((&targets@[j],), (true, false)) by {
                assert(lookup.ensures((&targets@[j],), (true, gaps@[j])));
                if gaps@[j] {
                    assert(lookup.ensures((&targets@[j],), (true, true)));
                } else {
                    assert(lookup.ensures((&targets@[j],), (true, false)));
                }
            }
            return Err(MappingError::Unknown(i));
        }
        gaps.push(gap);
    }
    Ok(gaps)
}

fn trace_allowed(field: bool, kind: &str, trimmed: Option<&str>) -> (ok: bool)
    ensures ok == (!field || (kind@ == "source"@ && (trimmed matches Some(v) && v@.len() > 0))),
{
    if !field { return true; }
    kind == "source" && match trimmed { Some(text) => !text.is_empty(), None => false }
}

enum FileBindingError { Missing, Owner }

fn file_binding(regular: bool, owner: &str, colon: bool, same: bool, kind: &str)
    -> (out: std::result::Result<bool, FileBindingError>)
    ensures out == if !regular { Err(FileBindingError::Missing) }
        else if owner@.len() == 0 || colon || !same { Err(FileBindingError::Owner) }
        else { Ok(kind@ != "document"@) },
{
    if !regular { return Err(FileBindingError::Missing); }
    if owner.is_empty() || colon || !same { return Err(FileBindingError::Owner); }
    Ok(kind != "document")
}

enum LinkError { Requirement, Criterion, Stale, Unsupported, Duplicate(usize) }

fn admit_link<F: FnOnce() -> Option<usize>>(local: bool, label: bool,
    listed: Option<bool>, kind: &str, insert: F) -> (out: std::result::Result<&'static str,LinkError>)
    requires insert.requires(()),
    ensures if !local { out == Err(LinkError::Requirement) }
        else if !label { out == Err(LinkError::Criterion) }
        else if listed == Some(false) { out == Err(LinkError::Stale) }
        else if kind@ != "source"@ && kind@ != "proof"@ && kind@ != "test"@
            && kind@ != "document"@ && kind@ != "rule"@ && kind@ != "host"@ {
            out == Err(LinkError::Unsupported)
        } else { match out {
            Err(LinkError::Duplicate(i)) => insert.ensures((),Some(i)),
            Ok(relation) => insert.ensures((),None) && relation@ ==
                if kind@ == "source"@ { "implements"@ }
                else if kind@ == "proof"@ || kind@ == "test"@ { "checks"@ }
                else if kind@ == "document"@ { "references"@ } else { "consumes"@ },
            _ => false,
        } },
{
    if !local { return Err(LinkError::Requirement); }
    if !label { return Err(LinkError::Criterion); }
    let relation = match binding_role(listed, kind) {
        Err(RoleError::Stale) => return Err(LinkError::Stale),
        Err(RoleError::Unsupported) => return Err(LinkError::Unsupported),
        Ok(relation) => relation,
    };
    if let Some(i) = insert() { return Err(LinkError::Duplicate(i)); }
    Ok(relation)
}

fn decode_link<T,R,F>(kind: Option<&str>, rule: R, file: F) -> (out: std::result::Result<T,String>)
    where R: FnOnce() -> std::result::Result<T,String>, F: FnOnce() -> std::result::Result<T,String>,
    requires rule.requires(()), file.requires(()),
    ensures if kind matches Some(s) && s@ == "rule"@ { rule.ensures((),out) }
        else { file.ensures((),out) },
{
    if kind == Some("rule") { rule() } else { file() }
}

fn check_consumers<S,T,C,R>(scope: Option<T>, state: S, criteria: C, rules: R)
    -> (out: std::result::Result<S,String>)
    where C: FnOnce(S,T) -> S, R: FnOnce() -> std::result::Result<(),String>,
    requires forall|t:T| scope == Some(t) ==> #[trigger] criteria.requires((state,t)), rules.requires(()),
    ensures match scope {
        None => match out {
            Ok(s) => s == state && rules.ensures((),Ok(())),
            Err(e) => rules.ensures((),Err(e)),
        },
        Some(t) => out matches Ok(s) && criteria.ensures((state,t),s),
    },
{
    if let Some(values) = scope { return Ok(criteria(state, values)); }
    rules()?;
    Ok(state)
}

fn binding_inputs<T,P,D,F,B>(paths: P, documents: D, fragments: F, bindings: B)
    -> (out: std::result::Result<T,String>)
    where P: FnOnce() -> std::result::Result<(),String>,
        D: FnOnce() -> std::result::Result<(),String>,
        F: FnOnce() -> std::result::Result<(),String>,
        B: FnOnce() -> std::result::Result<T,String>,
    requires paths.requires(()), documents.requires(()), fragments.requires(()), bindings.requires(()),
    ensures (out matches Err(e) && paths.ensures((),Err(e))) ||
        (paths.ensures((),Ok(())) && (
            (out matches Err(e) && documents.ensures((),Err(e))) ||
            (documents.ensures((),Ok(())) && (
                (out matches Err(e) && fragments.ensures((),Err(e))) ||
                (fragments.ensures((),Ok(())) && bindings.ensures((),out)))))),
{
    paths()?;
    documents()?;
    fragments()?;
    bindings()
}

fn require_input<F: FnOnce() -> String>(accepted: bool, message: F)
    -> (out: std::result::Result<(),String>)
    requires !accepted ==> message.requires(()),
    ensures if accepted { out == Ok(()) } else { out matches Err(e) && message.ensures((),e) },
{
    if !accepted { return Err(message()); }
    Ok(())
}

fn ensure_origins<F: FnOnce() -> std::result::Result<(),String>>(empty: bool, register: F)
    -> (out: std::result::Result<(),String>)
    requires empty ==> register.requires(()),
    ensures if empty { register.ensures((),out) } else { out == Ok(()) },
{
    if empty { register() } else { Ok(()) }
}

fn place_link<'a,S,T,R,F>(state: S, digest: Option<&'a str>, rule: R, file: F)
    -> (out: std::result::Result<T,String>)
    where R: FnOnce(S,&'a str) -> std::result::Result<T,String>,
        F: FnOnce(S) -> std::result::Result<T,String>,
    requires forall|d:&'a str| digest == Some(d) ==> #[trigger] rule.requires((state,d)),
        digest.is_none() ==> file.requires((state,)),
    ensures match digest {
        Some(d) => rule.ensures((state,d),out), None => file.ensures((state,),out),
    },
{
    match digest { Some(d) => rule(state,d), None => file(state) }
}

fn binding_edge<'a>(condition: &'a str, node: &'a str, rule: bool) -> (ends: (&'a str,&'a str))
    ensures ends == if rule { (condition,node) } else { (node,condition) },
{
    if rule { (condition,node) } else { (node,condition) }
}

fn finish_link<S,M>(scoped: bool, state: S, result: std::result::Result<(),String>, missing: M)
    -> (out: std::result::Result<S,String>)
    where M: FnOnce(S,String) -> S,
    requires forall|e:String| #[trigger] missing.requires((state,e)),
    ensures match result {
        Ok(()) => out == Ok(state),
        Err(e) => if scoped { out matches Ok(s) && missing.ensures((state,e),s) }
            else { out == Err::<S,String>(e) },
    },
{
    match binding_result(scoped, result)? {
        None => Ok(state),
        Some(e) => Ok(missing(state,e)),
    }
}

fn binding_result(scoped: bool, result: std::result::Result<(), String>) -> (out: std::result::Result<Option<String>, String>)
    ensures out == match result {
        Ok(()) => Ok(None), Err(e) => if scoped { Ok(Some(e)) } else { Err(e) },
    },
{
    match result {
        Ok(()) => Ok(None),
        Err(e) => if scoped { Ok(Some(e)) } else { Err(e) },
    }
}

fn append_gap(reasons: &mut Vec<String>, reason: String)
    ensures final(reasons)@ == old(reasons)@.push(reason),
{ reasons.push(reason); }

fn missing_fragment(parent: bool, matches_name: bool, present: bool) -> (missing: bool)
    ensures missing == (parent && matches_name && !present),
{ parent && matches_name && !present }

enum TraceError { Missing, Repository, Locale }

fn rule_catalog(trace: bool, repository: &str, locale: Option<&str>) -> (out: std::result::Result<&'static str, TraceError>)
    ensures out == if !trace { Err(TraceError::Missing) }
        else if repository@ != "chrono-harness/chrono-harness-instructions"@ { Err(TraceError::Repository) }
        else if locale matches Some(s) && s@ == "en"@ { Ok("rules.en.json") }
        else if locale matches Some(s) && s@ == "zh-CN"@ { Ok("rules.json") }
        else { Err(TraceError::Locale) },
{
    if !trace { return Err(TraceError::Missing); }
    if repository != "chrono-harness/chrono-harness-instructions" { return Err(TraceError::Repository); }
    if locale == Some("en") { Ok("rules.en.json") }
    else if locale == Some("zh-CN") { Ok("rules.json") }
    else { Err(TraceError::Locale) }
}

fn trace_document(registered: bool, digest: Option<&str>) -> (ok: bool)
    ensures ok == (registered && (digest matches Some(text) && super::wire::digest_text(text@))),
{
    if !registered { return false; }
    match digest { Some(text) => super::wire::is_digest(text), None => false }
}

fn trace_checks<F,R>(published: bool, embedded: bool, digest: Option<&str>, document: F, rules: R)
    -> (out: std::result::Result<(), &'static str>)
    where F: Fn(&'static str) -> bool, R: FnOnce() -> std::result::Result<(), &'static str>,
    requires forall|key:&'static str| #[trigger] document.requires((key,)), rules.requires(()),
    ensures if (published || embedded) && (digest matches Some(d) && super::wire::digest_text(d@)) {
        (document.ensures(("selection",), false) && out == Err("invalid selection registration or digest")) ||
        (document.ensures(("selection",), true) && (
            (document.ensures(("guide",), false) && out == Err("invalid guide registration or digest")) ||
            (document.ensures(("guide",), true) && rules.ensures((),out))))
    } else { out == Err("wrong rule source or missing catalog digest") },
{
    if !trace_document(published || embedded, digest) {
        return Err("wrong rule source or missing catalog digest");
    }
    if !document("selection") { return Err("invalid selection registration or digest"); }
    if !document("guide") { return Err("invalid guide registration or digest"); }
    rules()
}

fn rule_document<F: FnOnce(&str) -> bool>(path: Option<&str>, digest: Option<&str>, registered: F)
    -> (ok: bool)
    requires forall|p:&str| #[trigger] registered.requires((p,)),
    ensures match path {
        None => !ok,
        Some(p) => exists|listed:bool| #[trigger] registered.ensures((p,), listed) &&
            ok == (listed && (digest matches Some(d) && super::wire::digest_text(d@))),
    },
{
    let Some(p) = path else { return false; };
    trace_document(registered(p), digest)
}

fn selected_rule(record: Option<(bool, bool)>, duplicate: bool, digest: &str)
    -> (out: std::result::Result<(), &'static str>)
    ensures out == match record {
        None => Err("missing rule"),
        Some((selected, same)) => if duplicate { Err("ambiguous rule identity") }
            else if !selected { Err("rule not selected") }
            else if !super::wire::digest_text(digest@) || !same { Err("rule sha256 mismatch") }
            else { Ok(()) },
    },
{
    let (selected, same) = record.ok_or("missing rule")?;
    if duplicate { return Err("ambiguous rule identity"); }
    if !selected { return Err("rule not selected"); }
    if !super::wire::is_digest(digest) || !same { return Err("rule sha256 mismatch"); }
    Ok(())
}

spec fn id_byte(b: u8) -> bool { 97 <= b <= 122 || 48 <= b <= 57 || b == 45 }

fn criterion_id(text: &[u8], strict: bool) -> (valid: bool)
    ensures valid == (text.len() > 0 && (forall|i: int| 0 <= i < text.len() ==>
        id_byte(#[trigger] text@[i]) && (strict && text@[i] == 45 ==>
            0 < i && i + 1 < text.len() && text@[i - 1] != 45))),
{
    if text.is_empty() { return false; }
    for i in 0..text.len()
        invariant forall|j: int| 0 <= j < i ==> id_byte(#[trigger] text@[j]) &&
            (strict && text@[j] == 45 ==> 0 < j && j + 1 < text.len() && text@[j - 1] != 45),
    {
        let b = text[i];
        if b == b'-' {
            if strict && (i == 0 || i + 1 == text.len() || text[i - 1] == b'-') { return false; }
        } else if !(b'a' <= b && b <= b'z') && !(b'0' <= b && b <= b'9') { return false; }
    }
    true
}

fn fresh_origin<T, F: FnOnce(T) -> String>(prior: Option<T>, duplicate: F)
    -> (out: std::result::Result<(), String>)
    requires forall|p: T| prior == Some(p) ==> #[trigger] duplicate.requires((p,)),
    ensures match prior {
        Some(p) => out matches Err(message) && duplicate.ensures((p,), message),
        None => out == Ok(()),
    },
{
    match prior { Some(p) => Err(duplicate(p)), None => Ok(()) }
}

fn fragment_removal(kind: &str, replacement: bool) -> (ok: bool)
    ensures ok == (kind@ != "judge"@ && !replacement),
{ kind != "judge" && !replacement }

fn apply_closures(schema: Option<&str>) -> (yes: bool)
    ensures yes == !(schema matches Some(value) && value@ == "chrono-ci-check/v3"@),
{ schema != Some("chrono-ci-check/v3") }

fn read_reservations<T, F: FnOnce() -> std::result::Result<T, String>>(declared: bool, read: F)
    -> (out: std::result::Result<Option<T>, String>)
    requires declared ==> read.requires(()),
    ensures if !declared { out == Ok(None) } else { match out {
        Ok(Some(tree)) => read.ensures((), Ok(tree)),
        Err(e) => read.ensures((), Err(e)),
        _ => false,
    } },
{
    if !declared { return Ok(None); }
    Ok(Some(read()?))
}

fn standalone_profile<'a>(profile: Option<&'a str>, embedded: bool, standalone: bool)
    -> (out: Option<&'a str>)
    ensures out == if !embedded && standalone { profile } else { None },
{
    if embedded || !standalone { None } else { profile }
}

// Keep system alias errors ahead of Xcode admission and SDK parsing.
fn check_alias<T, F: FnOnce(T) -> std::result::Result<(), String>>(alias: Option<T>, parse: F)
    -> (out: std::result::Result<(), String>)
    requires forall|a: T| #[trigger] parse.requires((a,)),
    ensures match alias { Some(a) => parse.ensures((a,), out), None => out == Ok(()) },
{
    match alias { Some(a) => parse(a), None => Ok(()) }
}

fn admit_retirement<F: FnOnce() -> String>(duplicate: Option<usize>, conflict: F)
    -> (out: std::result::Result<(), String>)
    requires conflict.requires(()),
    ensures if duplicate.is_some() { out matches Err(e) && conflict.ensures((), e) }
            else { out == Ok(()) },
{
    if duplicate.is_some() { Err(conflict()) } else { Ok(()) }
}

fn platform_input<S, D, X>(system: S, xcode: bool, platform: Option<&str>, invalid: X, sdk: D)
    -> (out: std::result::Result<(), String>)
    where S: FnOnce() -> std::result::Result<(), String>, X: FnOnce() -> String,
          D: FnOnce() -> std::result::Result<(), String>,
    requires system.requires(()), invalid.requires(()), sdk.requires(()),
    ensures ({
        let allowed = !xcode || (platform matches Some(p) &&
            (p@ == "macos-aarch64"@ || p@ == "macos-x86_64"@));
        (out matches Err(e) && system.ensures((), Err(e))) ||
            (system.ensures((), Ok(())) && if allowed { sdk.ensures((), out) }
                else { out matches Err(e) && invalid.ensures((), e) })
    }),
{
    system()?;
    if !xcode_platform(xcode, platform) { return Err(invalid()); }
    sdk()
}

fn xcode_platform(xcode: bool, platform: Option<&str>) -> (ok: bool)
    ensures ok == (!xcode || (platform matches Some(p) &&
        (p@ == "macos-aarch64"@ || p@ == "macos-x86_64"@))),
{
    !xcode || platform == Some("macos-aarch64") || platform == Some("macos-x86_64")
}

fn reserved_origin(pointer: Option<&str>) -> (reserved: bool)
    ensures reserved == (pointer matches Some(p) &&
        super::verified_path_components::byte_prefix(bytes(p), bytes("/reserved_files/"))),
{
    match pointer {
        Some(p) => super::verified_path_components::has_byte_prefix(p.as_bytes(), "/reserved_files/".as_bytes()),
        None => false,
    }
}

fn route_reservation(origin: Option<(&str, &str)>, root: &str) -> (include: bool)
    ensures include == (origin matches Some((source, pointer)) && source@ == root@
        && super::verified_path_components::byte_prefix(bytes(pointer), bytes("/reserved_files/"))),
{
    match origin {
        Some((source, pointer)) => source == root && reserved_origin(Some(pointer)),
        None => false,
    }
}

fn same_reservations(observed: Option<bool>) -> (out: std::result::Result<(), &'static str>)
    ensures out == if observed == Some(true) { Ok(()) }
        else { Err("original FILEMAP reservations differ from the admitted endpoint") },
{
    if observed == Some(true) { Ok(()) }
    else { Err("original FILEMAP reservations differ from the admitted endpoint") }
}

fn changed_reservation<T, B: Fn(&T) -> bool, N: Fn(&T) -> bool>(rows: &[T], base: B, candidate: N)
    -> (out: Option<usize>)
    requires forall|v: &T| #[trigger] base.requires((v,)),
        forall|v: &T| #[trigger] candidate.requires((v,)),
    ensures match out {
        Some(i) => i < rows.len() && (base.ensures((&rows@[i as int],), true)
            || candidate.ensures((&rows@[i as int],), true))
            && forall|j: int| 0 <= j < i ==> base.ensures((&#[trigger] rows@[j],), false)
                && candidate.ensures((&rows@[j],), false),
        None => forall|j: int| 0 <= j < rows.len() ==> base.ensures((&#[trigger] rows@[j],), false)
            && candidate.ensures((&rows@[j],), false),
    },
{
    for i in 0..rows.len()
        invariant
            forall|v: &T| #[trigger] base.requires((v,)),
            forall|v: &T| #[trigger] candidate.requires((v,)),
            forall|j: int| 0 <= j < i ==> base.ensures((&#[trigger] rows@[j],), false)
                && candidate.ensures((&rows@[j],), false),
    {
        if base(&rows[i]) || candidate(&rows[i]) { return Some(i); }
    }
    None
}

fn first_overlap(selectors: &[ReservationSelector], new: &ReservationSelector) -> (out: Option<usize>)
    ensures match out {
        Some(i) => i < selectors.len() && new.intersects(&selectors@[i as int])
            && forall|j: int| 0 <= j < i ==> !new.intersects(&#[trigger] selectors@[j]),
        None => forall|j: int| 0 <= j < selectors.len() ==> !new.intersects(&#[trigger] selectors@[j]),
    },
{
    for i in 0..selectors.len()
        invariant forall|j: int| 0 <= j < i ==> !new.intersects(&#[trigger] selectors@[j]),
    {
        if new.overlaps(&selectors[i]) { return Some(i); }
    }
    None
}

fn reservation_for(selectors: &[ReservationSelector], name: &str) -> (out: Option<usize>)
    ensures match out {
        Some(i) => i < selectors.len() && selectors@[i as int].selects(name)
            && forall|j: int| 0 <= j < i ==> !#[trigger] selectors@[j].selects(name),
        None => forall|j: int| 0 <= j < selectors.len() ==> !#[trigger] selectors@[j].selects(name),
    },
{
    for i in 0..selectors.len()
        invariant forall|j: int| 0 <= j < i ==> !#[trigger] selectors@[j].selects(name),
    {
        if selectors[i].matches(name) { return Some(i); }
    }
    None
}

fn reserved_blob(index: Option<usize>, directory: bool, regular: bool, symlink: bool)
    -> (out: std::result::Result<Option<usize>, &'static str>)
    ensures out == if index.is_none() || directory { Ok(None) } else if regular { Ok(index) }
        else if symlink { Err("symlink") } else { Err("gitlink") },
{
    if index.is_none() || directory { return Ok(None); }
    if regular { return Ok(index); }
    Err(if symlink { "symlink" } else { "gitlink" })
}

#[verifier::prophetic]
spec fn projection_result<'a,S,T,F:Fn(S,&'a str)->std::result::Result<(S,T),String>>(
    read:F, state:S, path:Option<&'a str>, out:std::result::Result<(S,Option<T>),String>,
) -> bool {
    match path {
        None => out==Ok((state,None)),
        Some(p) => match out {
            Ok((s,Some(value))) => read.ensures((state,p),Ok((s,value))),
            Err(e) => read.ensures((state,p),Err(e)),
            _ => false,
        },
    }
}

fn projected_read<'a,S,T,F:Fn(S,&'a str)->std::result::Result<(S,T),String>>(
    state:S, path:Option<&'a str>, read:&F,
) -> (out:std::result::Result<(S,Option<T>),String>)
    requires forall|p:&'a str| #[trigger] read.requires((state,p)),
    ensures projection_result(*read,state,path,out),
{
    let Some(p)=path else {return Ok((state,None));};
    let (state,value)=read(state,p)?;
    Ok((state,Some(value)))
}

fn projected_pair<'a,S,T,F:Fn(S,&'a str)->std::result::Result<(S,T),String>>(
    state:S, projects:Option<&'a str>, config:Option<&'a str>, read:F,
) -> (out:std::result::Result<(Option<T>,Option<T>),String>)
    requires forall|s:S,p:&'a str| #[trigger] read.requires((s,p)),
    ensures (out matches Err(e) && projection_result(read,state,projects,Err(e))) ||
        exists|next:S, registry:Option<T>|
            #[trigger] projection_result(read,state,projects,Ok((next,registry))) &&
            match out {
                Err(e) => projection_result(read,next,config,Err(e)),
                Ok((r,value)) => r==registry && exists|end:S|
                    #[trigger] projection_result(read,next,config,Ok((end,value))),
            },
{
    let first = projected_read(state,projects,&read);
    assert(projection_result(read,state,projects,first));
    let (next,registry)=first?;
    let second=projected_read(next,config,&read);
    assert(projection_result(read,next,config,second));
    let (_,value)=second?;
    Ok((registry,value))
}

fn fragment_retirement<F:FnOnce()->String>(kind:&str,replacement:bool,error:F)
    -> (out:std::result::Result<(),String>)
    requires error.requires(()),
    ensures if !replacement && kind@!="judge"@ {
        out==Ok(())
    } else { out matches Err(e) && error.ensures((),e) },
{
    if !fragment_removal(kind,replacement) { return Err(error()); }
    Ok(())
}

fn compose_required(siblings: usize, tree: bool, reserved: bool) -> (yes: bool)
    ensures yes == (siblings != 0 || (tree && reserved)),
{ siblings > 0 || (tree && reserved) }

fn sibling_document(source: &str, path: &str, parent: &str, directory: &str, matching: bool)
    -> (yes: bool)
    ensures yes == (source@ != path@ && parent@ == directory@ && matching),
{
    source != path && parent == directory && matching
}

fn fragment_name(name: Option<&str>) -> (out: Option<&str>)
    ensures out == match name {
        Some(s) => if bytes(s).len() >= bytes("filemap.").len() + bytes(".json").len()
            && super::verified_path_components::byte_prefix(bytes(s), bytes("filemap."))
            && byte_suffix(bytes(s), bytes(".json")) { name } else { None },
        None => None,
    },
{
    match name { Some(s) if matches_filemap(s) => Some(s), _ => None }
}

fn inspect_sibling<F: FnOnce() -> std::result::Result<bool, String>>(source: &str, root: &str, inspect: F)
    -> (out: std::result::Result<bool, String>)
    requires source@ != root@ ==> inspect.requires(()),
    ensures if source@ == root@ { out == Ok(false) } else { inspect.ensures((), out) },
{
    if source == root { Ok(false) } else { inspect() }
}

fn sibling_kind(directory: bool, file: bool) -> (out: std::result::Result<bool, &'static str>)
    ensures out == if directory { Ok(false) } else if file { Ok(true) }
        else { Err("expected a regular JSON file") },
{
    if directory { Ok(false) } else if file { Ok(true) } else { Err("expected a regular JSON file") }
}

fn candidate_registry(regular: Option<bool>) -> (out: std::result::Result<(), &'static str>)
    ensures out == if regular == Some(false) { Err("missing regular candidate registry") } else { Ok(()) },
{
    if regular == Some(false) { return Err("missing regular candidate registry"); }
    Ok(())
}

fn registry_pair<M, P>(filemap: M, projects: Option<P>) -> (out: std::result::Result<(M, P), &'static str>)
    ensures out == match projects { Some(p) => Ok((filemap, p)), None => Err("missing projects view") },
{
    Ok((filemap, projects.ok_or("missing projects view")?))
}

/// The configuration owns its own version. Other versions belong to the
/// original documents named by that configuration.
pub(crate) fn original_schema<'a, F>(
    key: &str, effective: &'a str, declared: Option<&'a str>, lookup: F,
) -> (result: std::result::Result<(&'a str, u64), &'static str>)
    where F: FnOnce(&'a str) -> Option<u64>,
    requires forall|path: &'a str| lookup.requires((path,)),
    ensures
        match (if key@ == "config"@ { Some(effective) } else { declared }) {
            None => result matches Err(e) && e@ == "original registry path"@,
            Some(path) => match result {
                Ok(pair) => pair.0 == path && lookup.ensures((path,), Some(pair.1)),
                Err(e) => e@ == "original schema version"@ && lookup.ensures((path,), None),
            },
        },
{
    let path = if key == "config" {
        effective
    } else {
        let Some(declared) = declared else { return Err("original registry path"); };
        declared
    };
    match lookup(path) {
        Some(version) => Ok((path, version)),
        None => Err("original schema version"),
    }
}

/// Resolve a single definition without choosing a winner among colliding aliases.
pub(crate) fn unique_definition<T>(definitions: &[T]) -> (selected: Option<&T>)
    ensures
        selected.is_some() == (definitions.len() == 1),
        selected matches Some(item) ==> *item == definitions@[0],
{
    if definitions.len() == 1 { Some(&definitions[0]) } else { None }
}

/// Missing historical actions must not hide ambiguous declarations.
pub(crate) fn bindings_complete(definitions: usize, operations: usize) -> (keep: bool)
    ensures keep == (definitions == operations),
{
    definitions == operations
}

/// Resolve the declared path first and keep the original document returned by that lookup.
pub(crate) fn registered_document<'a, T, F>(path: Option<&str>, lookup: F)
    -> (answer: std::result::Result<&'a T, &'static str>)
    where F: FnOnce(&str) -> Option<&'a T>,
    requires forall|name: &str| lookup.requires((name,)),
    ensures match path {
        None => answer matches Err(e) && e@ == "missing registry path"@,
        Some(name) => exists|value: Option<&'a T>| #[trigger] lookup.ensures((name,), value)
            && match value {
                Some(original) => answer == Ok::<_, &str>(original),
                None => answer matches Err(e) && e@ == "missing registry bytes"@,
            },
    },
{
    let Some(name) = path else { return Err("missing registry path"); };
    let value = lookup(name);
    assert(lookup.ensures((name,), value));
    match value { Some(original) => Ok(original), None => Err("missing registry bytes") }
}

/// Root ambiguity is preserved for its domain judge; a fragment cannot claim a taken identity.
pub(crate) fn fragment_conflict(original: bool, defined: bool) -> (reject: bool)
    ensures reject == (!original && defined),
{
    !original && defined
}

/// A second root entry stays with the domain judge. Never overwrite its first origin.
fn publish_origin<V, O, W, D>(
    slot: std::result::Result<V, O>, root: bool, write: W, duplicate: D,
) -> (out: std::result::Result<(), String>)
    where W: FnOnce(V), D: FnOnce(O) -> String,
    requires
        forall|v:V| slot == Ok::<_, O>(v) ==> #[trigger] write.requires((v,)),
        forall|o:O| slot == Err::<V, _>(o) && !root ==> #[trigger] duplicate.requires((o,)),
    ensures match slot {
        Ok(v) => out.is_ok() && write.ensures((v,), ()),
        Err(o) => if root { out.is_ok() } else { out matches Err(e) && duplicate.ensures((o,), e) },
    },
{
    match slot {
        Ok(v) => write(v),
        Err(o) => if fragment_conflict(root, true) { return Err(duplicate(o)); },
    }
    Ok(())
}

/// Use the exact rows accepted by the origin check for the subsequent append.
fn append_fragment<T, D, L, R, A>(
    input: Option<std::result::Result<T, String>>, destination: L, register: R, append: A,
) -> (out: std::result::Result<(), String>)
    where L: FnOnce() -> std::result::Result<D, String>,
        R: FnOnce(&T) -> std::result::Result<(), String>, A: FnOnce(D, T),
    requires destination.requires(()),
        forall|rows:T| register.requires((&rows,)),
        forall|dest:D, rows:T| append.requires((dest, rows)),
    ensures match input {
        None => out.is_ok(),
        Some(Err(e)) => out == Err::<(), String>(e),
        Some(Ok(rows)) => exists|target:std::result::Result<D, String>|
            #[trigger] destination.ensures((), target) && match target {
                Err(e) => out == Err::<(), String>(e),
                Ok(dest) => register.ensures((&rows,), out) &&
                    (out.is_ok() ==> append.ensures((dest, rows), ())),
            },
    },
{
    let Some(input) = input else { return Ok(()); };
    let rows = input?;
    let target = destination();
    assert(destination.ensures((), target));
    let dest = target?;
    register(&rows)?;
    append(dest, rows);
    Ok(())
}

/// A declaration cannot create an execution prerequisite.
pub(crate) fn binding_relation(kind: &str) -> (relation: Option<&'static str>)
    ensures
        match relation {
            Some(r) => r@ == "references"@ && kind@ == "document"@
                || r@ == "implements"@ && kind@ == "source"@
                || r@ == "checks"@ && (kind@ == "test"@ || kind@ == "proof"@)
                || r@ == "consumes"@ && (kind@ == "host"@ || kind@ == "rule"@),
            None => kind@ != "document"@ && kind@ != "source"@ && kind@ != "test"@
                && kind@ != "proof"@ && kind@ != "host"@ && kind@ != "rule"@,
        }
{
    if kind == "document" {
        Some("references")
    } else if kind == "source" {
        Some("implements")
    } else if kind == "test" || kind == "proof" {
        Some("checks")
    } else if kind == "host" || kind == "rule" {
        Some("consumes")
    } else {
        None
    }
}

pub(crate) enum ReservationSelector<'a> {
    Path(&'a str),
    Directory { directory: &'a str, suffix: &'a str },
}

pub(crate) open spec fn bytes(value: &str) -> Seq<u8> {
    vstd::utf8::encode_utf8(value@)
}

pub(crate) open spec fn below(path: Seq<u8>, directory: Seq<u8>) -> bool {
    path.len() > directory.len() + 1 && path[directory.len() as int] == 47
        && super::verified_path_components::byte_prefix(path, directory)
}

fn strictly_below(path: &str, directory: &str) -> (yes: bool)
    ensures yes == below(bytes(path), bytes(directory)),
{
    let path = path.as_bytes();
    let directory = directory.as_bytes();
    path.len() > directory.len() && path.len() - directory.len() > 1
        && path[directory.len()] == b'/'
        && super::verified_path_components::has_byte_prefix(path, directory)
}

pub(crate) open spec fn byte_suffix(path: Seq<u8>, suffix: Seq<u8>) -> bool {
    suffix.len() <= path.len() && path.skip((path.len() - suffix.len()) as int) =~= suffix
}

fn has_suffix(path: &str, suffix: &str) -> (yes: bool)
    ensures yes == byte_suffix(bytes(path), bytes(suffix)),
{
    let path = path.as_bytes();
    let suffix = suffix.as_bytes();
    if path.len() < suffix.len() { return false; }
    let (_, tail) = path.split_at(path.len() - suffix.len());
    proof { assert(tail.deep_view() =~= tail@); assert(suffix.deep_view() =~= suffix@); }
    tail == suffix
}

/// The prefix and suffix cannot share a dot, even when the middle is empty.
pub(crate) fn matches_filemap(name: &str) -> (yes: bool)
    ensures yes == (
        bytes(name).len() >= bytes("filemap.").len() + bytes(".json").len()
        && super::verified_path_components::byte_prefix(bytes(name), bytes("filemap."))
        && byte_suffix(bytes(name), bytes(".json"))
    ),
{
    let path = name.as_bytes();
    let prefix = "filemap.".as_bytes();
    super::verified_path_components::has_byte_prefix(path, prefix)
        && path.len() - prefix.len() >= ".json".as_bytes().len()
        && has_suffix(name, ".json")
}

pub(crate) enum RowIdentity {
    Edge,
    Owner,
    Test,
    Id { actions: bool },
}

pub(crate) fn row_identity(key: &str) -> (identity: RowIdentity)
    ensures match identity {
        RowIdentity::Edge => key@ == "project_edges"@,
        RowIdentity::Owner => key@ == "owners"@,
        RowIdentity::Test => key@ == "test_costs"@,
        RowIdentity::Id { actions } =>
            key@ != "project_edges"@ && key@ != "owners"@ && key@ != "test_costs"@
                && actions == (key@ == "projects"@ || key@ == "scripts"@),
    },
{
    if key == "project_edges" {
        RowIdentity::Edge
    } else if key == "owners" {
        RowIdentity::Owner
    } else if key == "test_costs" {
        RowIdentity::Test
    } else {
        RowIdentity::Id { actions: key == "projects" || key == "scripts" }
    }
}

fn row_fields<T>(identity:&RowIdentity, owner:T, test:T, id:T) -> (out:Option<(T,bool)>)
    ensures match *identity {
        RowIdentity::Edge => out.is_none(),
        RowIdentity::Owner => out==Some((owner,false)),
        RowIdentity::Test => out==Some((test,false)),
        RowIdentity::Id{actions} => out==Some((id,actions)),
    },
{
    match identity {
        RowIdentity::Edge => None,
        RowIdentity::Owner => Some((owner,false)),
        RowIdentity::Test => Some((test,false)),
        RowIdentity::Id{actions} => Some((id,*actions)),
    }
}

fn assignment_target<T,L:FnOnce()->Option<T>,E:FnOnce()->String>(
    absent:Option<String>, lookup:L, unknown:E,
) -> (out:std::result::Result<T,String>)
    requires lookup.requires(()), unknown.requires(()),
    ensures match absent {
        Some(e) => out==Err(e),
        None => match out {
            Ok(value) => lookup.ensures((),Some(value)),
            Err(e) => lookup.ensures((),None) && unknown.ensures((),e),
        },
    },
{
    if let Some(e)=absent { return Err(e); }
    match lookup() {
        Some(value) => Ok(value),
        None => Err(unknown()),
    }
}

fn append_local<T,F:FnOnce()->std::result::Result<(),String>>(
    dest:&mut Vec<T>, test:T, record:F,
) -> (out:std::result::Result<(),String>)
    requires record.requires(()),
    ensures record.ensures((),out),
        final(dest)@ == if out.is_ok() { old(dest)@.push(test) } else { old(dest)@ },
{
    record()?;
    dest.push(test);
    Ok(())
}

pub(crate) fn unit_section(schema: Option<&str>) -> (section: &'static str)
    ensures
        if schema matches Some(s) && s@ == "chrono-ci-check/v3"@ {
            section@ == "policy"@
        } else {
            section@ == "execution_units"@
        },
{
    if let Some(s) = schema {
        if s == "chrono-ci-check/v3" { return "policy"; }
    }
    "execution_units"
}

pub(crate) fn missing_profile<'a>(section: &str, present: bool, profile: Option<&'a str>)
    -> (missing: Option<&'a str>)
    ensures missing == (if section@ == "execution_units"@ && !present { profile } else { None }),
{
    if section == "execution_units" && !present { profile } else { None }
}

pub(crate) enum AssignmentError<'a> {
    NotString,
    NoLocalPlan(&'a str),
}

pub(crate) fn local_test<'a, F>(name: Option<&'a str>, contains: F)
    -> (result: std::result::Result<&'a str, AssignmentError<'a>>)
    where F: FnOnce(&'a str) -> bool,
    requires forall|test: &'a str| contains.requires((test,)),
    ensures match name {
        None => result matches Err(AssignmentError::NotString),
        Some(test) => match result {
            Ok(chosen) => chosen == test && contains.ensures((test,), true),
            Err(AssignmentError::NoLocalPlan(missing)) =>
                missing == test && contains.ensures((test,), false),
            _ => false,
        },
    },
{
    let Some(test) = name else { return Err(AssignmentError::NotString); };
    if contains(test) { Ok(test) } else { Err(AssignmentError::NoLocalPlan(test)) }
}

impl<'a> ReservationSelector<'a> {
    pub(crate) open spec fn selects(&self, path: &str) -> bool {
        match self {
            Self::Path(exact) => path@ == exact@,
            Self::Directory { directory, suffix } =>
                below(bytes(path), bytes(directory)) && byte_suffix(bytes(path), bytes(suffix)),
        }
    }

    pub(crate) fn matches(&self, path: &str) -> (yes: bool)
        ensures yes == self.selects(path),
    {
        match self {
            Self::Path(exact) => path == *exact,
            Self::Directory { directory, suffix } =>
                strictly_below(path, directory) && has_suffix(path, suffix),
        }
    }

    pub(crate) open spec fn intersects(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Path(path), _) => other.selects(path),
            (_, Self::Path(path)) => self.selects(path),
            (Self::Directory { directory: a, suffix: x }, Self::Directory { directory: b, suffix: y }) =>
                (a@ == b@ || below(bytes(a), bytes(b)) || below(bytes(b), bytes(a)))
                    && (byte_suffix(bytes(x), bytes(y)) || byte_suffix(bytes(y), bytes(x))),
        }
    }

    /// Compare declaration scopes before consulting the inventory.
    pub(crate) fn overlaps(&self, other: &Self) -> (yes: bool)
        ensures yes == self.intersects(other),
    {
        match (self, other) {
            (Self::Path(path), _) => other.matches(path),
            (_, Self::Path(path)) => self.matches(path),
            (Self::Directory { directory: a, suffix: x }, Self::Directory { directory: b, suffix: y }) =>
                (*a == *b || strictly_below(a, b) || strictly_below(b, a))
                    && (has_suffix(x, y) || has_suffix(y, x)),
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
use crate::facts;
#[cfg(not(verus_keep_ghost))]
use crate::{NodeKind, Result, schema};
#[cfg(not(verus_keep_ghost))]
use serde_json::Value;
#[cfg(not(verus_keep_ghost))]
use std::collections::{BTreeMap, BTreeSet};
#[cfg(not(verus_keep_ghost))]
#[derive(serde::Serialize)]
pub(crate) struct FileOrigin {
    path: String,
    pointer: String,
}

#[cfg(not(verus_keep_ghost))]
#[derive(serde::Serialize)]
struct FilemapView {
    filemap: Value,
    file_origins: BTreeMap<String, FileOrigin>,
    #[serde(skip)]
    definitions: Origins,
    #[serde(skip)]
    fragment_retirements: BTreeMap<(String, String), (String, Value)>,
    #[serde(skip)]
    test_input_closures: Vec<(String, Value)>,
    #[serde(skip_serializing_if = "Option::is_none")]
    projects: Option<Value>,
    #[serde(skip_serializing_if = "Option::is_none")]
    config: Option<Value>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(serde::Deserialize)]
pub(crate) enum TreeMode {
    #[serde(rename = "100644")]
    Regular,
    #[serde(rename = "100755")]
    Executable,
    #[serde(rename = "040000")]
    Directory,
    #[serde(rename = "120000")]
    Symlink,
    #[serde(rename = "160000")]
    Gitlink,
}

#[cfg(not(verus_keep_ghost))]
impl FilemapView {
    // verus-boundary 67bddb62a5f6bae3d2b5616378f495525cb673c26bfade117ea692a9bc11ef5a Decode reservation rows and materialize Git inventory entries using first_overlap, reservation_for and reserved_blob.
    fn expand_reservations(
        &mut self,
        source: &str,
        tree: &BTreeMap<String, TreeMode>,
    ) -> Result<()> {
        let Some(declaration) = self
            .filemap
            .as_object_mut()
            .and_then(|root| root.remove("reserved_files"))
        else {
            return Ok(());
        };
        schema::filemap_header(&self.filemap).map_err(|e| format!("{source}: {e}"))?;
        let reserved =
            schema::array(&declaration).map_err(|e| format!("{source}#/reserved_files: {e}"))?;
        let mut selectors = Vec::with_capacity(reserved.len());
        for (index, row) in reserved.iter().enumerate() {
            let selector = schema::reservation(row)
                .map_err(|e| format!("{source}#/reserved_files/{index}: {e}"))?;
            if let Some(prior) = first_overlap(&selectors, &selector) {
                return Err(format!(
                    "overlapping FILEMAP reservations: {source}#/reserved_files/{prior} and {source}#/reserved_files/{index}"
                ));
            }
            selectors.push(selector);
        }
        for (name, origin) in &self.file_origins {
            schema::literal_path(name)
                .map_err(|e| format!("{}#{}/path: {e}", origin.path, origin.pointer))?;
            if let Some(reservation) = reservation_for(&selectors, name) {
                return Err(format!(
                    "FILEMAP reservation overlaps literal file {name}: {}#{} and {source}#/reserved_files/{reservation}",
                    origin.path, origin.pointer
                ));
            }
        }
        let files = self.filemap["files"].as_array_mut().unwrap();
        for (name, mode) in tree {
            let index = reservation_for(&selectors, name);
            let Some(index) = reserved_blob(index, matches!(mode, TreeMode::Directory),
                matches!(mode, TreeMode::Regular | TreeMode::Executable), matches!(mode, TreeMode::Symlink))
                .map_err(|kind| format!("{source}#/reserved_files/{}: reserved path {name} must be a regular Git blob (found {kind})", index.unwrap()))?
            else { continue; };
            let mut row = reserved[index].clone();
            let fields = row.as_object_mut().unwrap();
            fields.remove("selector");
            fields.insert("path".into(), Value::String(name.clone()));
            files.push(row);
            self.file_origins.insert(
                name.clone(),
                FileOrigin {
                    path: source.into(),
                    pointer: format!("/reserved_files/{index}"),
                },
            );
        }
        Ok(())
    }
}

#[cfg(not(verus_keep_ghost))]
type Origins = BTreeMap<(String, String), String>;

#[cfg(not(verus_keep_ghost))]
// verus-boundary 829b48a8f6623a2152239d27d3b3afed406dd223e9a79be770cd96caa59ab640 Use Rust string replacement for JSON Pointer escaping of tilde and slash in source locations.
fn pointer_key(key: &str) -> String {
    key.replace('~', "~0").replace('/', "~1")
}

// Preserve root-only ambiguities for the existing domain judge. A sibling may
// add a definition, but may never replace an existing declaration.
#[cfg(not(verus_keep_ghost))]
// verus-boundary e1464b52d5e5d194f7fd61873e43b3e372e8b0d6a8cd4e8c9615896437ed83b6 Pass the BTreeMap entry and original location into publish_origin for insertion or conflict reporting.
fn record(
    origins: &mut Origins,
    kind: &str,
    name: &str,
    location: String,
    root: bool,
) -> Result<()> {
    let key = (kind.to_owned(), name.to_owned());
    use std::collections::btree_map::Entry;
    let slot = match origins.entry(key) {
        Entry::Occupied(first) => Err((first, location)),
        Entry::Vacant(entry) => Ok((entry, location)),
    };
    publish_origin(
        slot,
        root,
        |(entry, location)| {
            entry.insert(location);
        },
        |(first, location)| format!("duplicate {kind} {name}: {} and {location}", first.get()),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary e263a8c8379a41c92ca348df2dd2936952060357e98cad42e7f8f744c4ea2e32 Read JSON fields and origin maps for row_identity and row_fields. Record actions and test identities in native map order.
fn record_rows(
    origins: &mut Origins,
    key: &str,
    rows: &[Value],
    source: &str,
    root: bool,
) -> Result<()> {
    let identity = row_identity(key);
    for (index, row) in rows.iter().enumerate() {
        let location = format!("{source}#/{key}/{index}");
        let Some((field, actions)) = row_fields(&identity, row, &row["test"], &row["id"]) else {
            schema::edge(row, true).map_err(|error| format!("{location}: {error}"))?;
            let triple = serde_json::json!([row["from"], row["kind"], row["to"]]);
            record(origins, key, &triple.to_string(), location, root)?;
            continue;
        };
        let name = field
            .as_str()
            .ok_or_else(|| format!("{location}: missing {key} identity"))?;
        record(origins, key, name, location.clone(), root)?;
        if actions {
            let actions = row["actions"]
                .as_object()
                .ok_or_else(|| format!("{location}/actions must be an object"))?;
            for (action, method) in actions {
                let path = format!("{location}/actions/{}", pointer_key(action));
                let operation = method["operation"]
                    .as_str()
                    .ok_or_else(|| format!("{path}/operation must be a string"))?;
                record(origins, "operation", operation, path, root)?;
            }
            let mut entry = serde_json::json!({"projects":[],"scripts":[]});
            entry[key] = serde_json::json!([row]);
            for test in crate::execution::test_bindings(&entry)
                .map_err(|e| format!("{location}: {e}"))?
                .into_keys()
            {
                record(origins, "test binding", &test, location.clone(), root)?;
            }
        }
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 72140a75a716f71ebb352a161a7813073dd603107597b6ba864731eca34d6a2c Supply raw JSON arrays, record_rows and the native Vec append to append_fragment.
fn extend_rows(
    root: &mut Value,
    key: &str,
    root_path: &str,
    fragment: &Value,
    source: &str,
    origins: &mut Origins,
) -> Result<()> {
    append_fragment(
        fragment.get(key).map(|declaration| {
            declaration
                .as_array()
                .ok_or_else(|| format!("{source}#/{key} must be an array"))
        }),
        move || {
            root[key]
                .as_array_mut()
                .ok_or_else(|| format!("{root_path}#/{key} must be an array"))
        },
        |rows| record_rows(origins, key, rows, source, false),
        |original, rows| original.extend(rows.iter().cloned()),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 250f353a01aa1105eaad2aa90103c1971564ea93ff223b74444824bd04fe3a2b Supply JSON destinations and plan lookups to assignment_target, local_test and append_local. Record each origin before insertion.
fn assign_unit_tests(
    config: &mut Value,
    source: &str,
    fragment: &Value,
    origins: &mut Origins,
) -> Result<()> {
    let Some(assignments) = fragment.get("unit_tests") else {
        return Ok(());
    };
    for (unit, tests) in assignments
        .as_object()
        .ok_or_else(|| format!("{source}#/unit_tests must be an object"))?
    {
        let location = format!("{source}#/unit_tests/{}", pointer_key(unit));
        let section = unit_section(config["schema"].as_str());
        let absent = missing_profile(
            section,
            config.get(section).is_some(),
            config["canonical_check"]["profile"].as_str(),
        ).map(|profile| format!(
            "{location}: missing registered standalone unit profile {profile} (chrono-ci-check/v3)"
        ));
        let dest = assignment_target(
            absent,
            || {
                config
                    .get_mut(section)
                    .and_then(|block| block.get_mut("units"))
                    .and_then(|units| units.get_mut(unit))
                    .and_then(|row| row["tests"].as_array_mut())
            },
            || format!("{location}: unknown execution unit {unit}"),
        )?;
        for (index, test) in tests
            .as_array()
            .ok_or_else(|| format!("{location} must be an array"))?
            .iter()
            .enumerate()
        {
            let name = local_test(test.as_str(), |id| {
                fragment["execution_plans"].get(id).is_some()
            })
            .map_err(|error| match error {
                AssignmentError::NotString => format!("{location}/{index}: test must be a string"),
                AssignmentError::NoLocalPlan(name) => format!(
                    "{location}/{index}: missing execution plan {name} in the same fragment"
                ),
            })?;
            append_local(dest, test.clone(), || {
                record(
                    origins,
                    "unit test",
                    name,
                    format!("{location}/{index}"),
                    false,
                )
            })?;
        }
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 2991481382fc290fe1fa4c4c9fcf7250a3b161a1acd7a66252fa8af772afdeeb Read the root, optional projected_pair and sibling JSON, then compose fragments and origins under compose_required, fragment_retirement, apply_closures and finish_filemap.
fn compose_filemap(
    path: &str,
    siblings: Vec<String>,
    mut read: impl FnMut(&str) -> Result<Value>,
    tree: Option<&BTreeMap<String, TreeMode>>,
    projects_path: Option<&str>,
    config_path: Option<&str>,
) -> Result<FilemapView> {
    schema::relative_path(path)?;
    for projected in [projects_path, config_path].into_iter().flatten() {
        schema::relative_path(projected)?;
    }
    let mut root = read(path)?;
    let (mut projects, mut config) =
        projected_pair(&mut read, projects_path, config_path, |reader, path| {
            let document = reader(path)?;
            Ok((reader, document))
        })?;
    let mut origins = BTreeMap::new();
    let mut definitions = Origins::new();
    let mut fragment_retirements = BTreeMap::new();
    let mut test_input_closures = Vec::new();
    if compose_required(
        siblings.len(),
        tree.is_some(),
        root.get("reserved_files").is_some(),
    ) {
        let files = root["files"]
            .as_array()
            .ok_or_else(|| format!("{path}#/files must be an array"))?;
        register_origins(path, files, &mut origins)?;
        if let Some(plans) = root["execution_plans"].as_object() {
            for test in plans.keys() {
                record(
                    &mut definitions,
                    "execution plan",
                    test,
                    format!("{path}#/execution_plans/{}", pointer_key(test)),
                    true,
                )?;
            }
        }
        for key in ["test_costs", "project_edges"] {
            if let Some(rows) = root[key].as_array() {
                record_rows(&mut definitions, key, rows, path, true)?;
            }
        }
        if let (Some(registry), Some(source)) = (&projects, projects_path) {
            for key in ["owners", "projects", "scripts"] {
                if let Some(rows) = registry[key].as_array() {
                    record_rows(&mut definitions, key, rows, source, true)?;
                }
            }
        }
        if let (Some(doc), Some(source)) = (&config, config_path) {
            let section = unit_section(doc["schema"].as_str());
            if let Some(units) = doc[section]["units"].as_object() {
                for (unit, row) in units {
                    if let Some(tests) = row["tests"].as_array() {
                        for (index, name) in tests.iter().enumerate() {
                            if let Some(name) = name.as_str() {
                                record(
                                    &mut definitions,
                                    "unit test",
                                    name,
                                    format!(
                                        "{source}#/{section}/units/{}/tests/{index}",
                                        pointer_key(unit)
                                    ),
                                    true,
                                )?;
                            }
                        }
                    }
                }
            }
        }
        for source in siblings {
            let document = read(&source)?;
            schema::object(
                &document,
                &["files"],
                &[
                    "execution_plans",
                    "project_edges",
                    "test_costs",
                    "owners",
                    "projects",
                    "scripts",
                    "unit_tests",
                    "test_input_closure",
                    "retirements",
                ],
            )
            .map_err(|e| format!("{source}: {e}"))?;
            let rows = document["files"]
                .as_array()
                .ok_or_else(|| format!("{source}#/files must be an array"))?;
            register_origins(&source, rows, &mut origins)?;
            root["files"]
                .as_array_mut()
                .unwrap()
                .extend(rows.iter().cloned());
            if let Some(plans) = document.get("execution_plans") {
                let plans = plans
                    .as_object()
                    .ok_or_else(|| format!("{source}#/execution_plans must be an object"))?;
                let original = root["execution_plans"]
                    .as_object_mut()
                    .ok_or_else(|| format!("{path}#/execution_plans must be an object"))?;
                for (test, plan) in plans {
                    record(
                        &mut definitions,
                        "execution plan",
                        test,
                        format!("{source}#/execution_plans/{}", pointer_key(test)),
                        false,
                    )?;
                    original.insert(test.clone(), plan.clone());
                }
            }
            for key in ["test_costs", "project_edges"] {
                extend_rows(&mut root, key, path, &document, &source, &mut definitions)?;
            }
            if let (Some(registry), Some(root_path)) = (&mut projects, projects_path) {
                for key in ["owners", "projects", "scripts"] {
                    extend_rows(
                        registry,
                        key,
                        root_path,
                        &document,
                        &source,
                        &mut definitions,
                    )?;
                }
            }
            if let Some(config) = &mut config {
                assign_unit_tests(config, &source, &document, &mut definitions)?;
            }
            if let Some(rows) = document.get("retirements") {
                for row in schema::array(rows)? {
                    schema::retirement(row)?;
                    let kind = schema::string(&row["kind"])?;
                    let id = schema::string(&row["id"])?;
                    fragment_retirement(kind, !row["replacement"].is_null(), || {
                        format!(
                            "{source}: fragment retirement requires a jointly removed project, script or test: {kind}:{id}"
                        )
                    })?;
                    let key = (kind.to_owned(), id.to_owned());
                    fresh_origin(
                        fragment_retirements.insert(key, (source.clone(), row.clone())),
                        |_| format!("duplicate fragment retirement {kind}:{id}"),
                    )?;
                }
            }
            if let Some(closure) = document.get("test_input_closure") {
                crate::input_coverage::project_declaration(closure, &document["execution_plans"])
                    .map_err(|e| format!("{source}#/test_input_closure: {e}"))?;
                test_input_closures.push((source, closure.clone()));
            }
        }
    }
    if let Some(target) = config
        .as_mut()
        .filter(|doc| apply_closures(doc["schema"].as_str()))
    {
        crate::input_coverage::apply_project_declarations(
            target,
            config_path.unwrap(),
            &test_input_closures,
        )?;
    }
    let view = FilemapView {
        definitions,
        fragment_retirements,
        test_input_closures,
        filemap: root,
        file_origins: origins,
        projects,
        config,
    };
    finish_filemap(
        view,
        tree,
        |mut view, tree| {
            view.expand_reservations(path, tree)?;
            Ok(view)
        },
        |view| schema::require_concrete_filemap(&view.filemap).map_err(|e| format!("{path}: {e}")),
        |view| crate::freeze::validate(&view.filemap, path),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary acd165a4288e5cdf5a88ea2a737a0f7a58f9cf8daa2144624f65ad524459d189 Read file paths from JSON and update BTreeMap locations after fresh_origin accepts the previous lookup.
fn register_origins(
    source: &str,
    rows: &[Value],
    origins: &mut BTreeMap<String, FileOrigin>,
) -> Result<()> {
    for (index, row) in rows.iter().enumerate() {
        let pointer = format!("/files/{index}");
        let name = row["path"]
            .as_str()
            .ok_or_else(|| format!("{source}#{pointer}/path must be a string"))?;
        fresh_origin(origins.get(name), |first| {
            format!(
                "duplicate FILEMAP path {name}: {}#{} and {source}#{pointer}",
                first.path, first.pointer
            )
        })?;
        origins.insert(
            name.into(),
            FileOrigin {
                path: source.into(),
                pointer,
            },
        );
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 0de94b0ac792b6345e9a00e97a627cb243c0caba3cd22cfede93bfa85418ccfc Split document paths and pass sibling_document matches and document lookup into compose_filemap.
fn from_documents(
    path: &str,
    documents: &BTreeMap<String, Value>,
    tree: Option<&BTreeMap<String, TreeMode>>,
    projects_path: Option<&str>,
    config_path: Option<&str>,
) -> Result<FilemapView> {
    let (parent, _) = path.rsplit_once('/').unwrap_or(("", path));
    let siblings = documents
        .keys()
        .filter(|source| {
            let (directory, name) = source.rsplit_once('/').unwrap_or(("", source.as_str()));
            sibling_document(source, path, parent, directory, matches_filemap(name))
        })
        .cloned()
        .collect();
    compose_filemap(
        path,
        siblings,
        |source| {
            documents
                .get(source)
                .cloned()
                .ok_or_else(|| format!("missing FILEMAP {source}"))
        },
        tree,
        projects_path,
        config_path,
    )
}

/// Read matching files beside the root in lexical order.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 2bdd3595a8a0482656a506da3e916388eebaa4d2b1b9e011ab39d77a36af4528 Project the FILEMAP value from the directory reader without a candidate tree.
pub fn read_filemap(directory: &std::path::Path, path: &str) -> Result<Value> {
    read_filemap_view(directory, path, None, None).map(|view| view.filemap)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 1b98c5aa2b407db381d367679eaff7e60806f9abe88a5cad482bf6912c26e870 Read the candidate directory view and return registry_pair with its projects projection.
pub(crate) fn read_contract_registries(
    directory: &std::path::Path,
    filemap: &str,
    projects: &str,
    tree: Option<&BTreeMap<String, TreeMode>>,
) -> Result<(Value, Value)> {
    let view = read_filemap_view(directory, filemap, Some(projects), tree)?;
    Ok(registry_pair(view.filemap, view.projects)?)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary c1456d66276793ee0864d7ff07f53d0707a9cbbddb531333515433189062f989 Read directory entries and metadata through fragment_name, inspect_sibling and sibling_kind. Sort native paths and decode candidate_registry bytes for composition.
fn read_filemap_view(
    directory: &std::path::Path,
    path: &str,
    projects: Option<&str>,
    tree: Option<&BTreeMap<String, TreeMode>>,
) -> Result<FilemapView> {
    use std::path::Path;
    crate::inputs::checked_path(directory, path)?;
    let parent = Path::new(path).parent().unwrap_or(Path::new(""));
    let mut siblings = Vec::new();
    for entry in std::fs::read_dir(directory.join(parent))
        .map_err(|e| format!("{}: {e}", parent.display()))?
    {
        let entry = entry.map_err(|e| e.to_string())?;
        let name = entry.file_name();
        let Some(name) = fragment_name(name.to_str()) else {
            continue;
        };
        let source = parent.join(name).to_string_lossy().into_owned();
        if inspect_sibling(&source, path, || {
            let kind = entry.file_type().map_err(|e| format!("{source}: {e}"))?;
            sibling_kind(kind.is_dir(), kind.is_file())
                .map_err(|error| format!("{source}: {error}"))
        })? {
            siblings.push(source);
        }
    }
    siblings.sort();
    compose_filemap(
        path,
        siblings,
        |source| {
            candidate_registry(tree.map(|entries| {
                matches!(
                    entries.get(source),
                    Some(TreeMode::Regular | TreeMode::Executable)
                )
            }))
            .map_err(|e| format!("{source}: {e}"))?;
            let bytes = std::fs::read(crate::inputs::checked_path(directory, source)?)
                .map_err(|e| format!("{source}: {e}"))?;
            crate::wire::json(&bytes).map_err(|e| format!("{source}: {e}"))
        },
        tree,
        projects,
        None,
    )
}

/// Compose the scoped CI endpoint from the exact documents supplied by its Git reader.
#[cfg(not(verus_keep_ghost))]
// verus-boundary ac1c81ab8e0c392878477f1e599e336cdc8e2e5ac05cf6b419027e7ddfc8b0a7 Decode the strict document query and serialize the tree-free composed registry view.
pub fn filemap_view(input: impl std::io::Read) -> Result<Value> {
    #[derive(serde::Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Query {
        path: String,
        projects_path: Option<String>,
        config_path: Option<String>,
        #[serde(deserialize_with = "crate::wire::strict_value")]
        documents: BTreeMap<String, Value>,
    }
    let query: Query = serde_json::from_reader(input).map_err(|e| e.to_string())?;
    serde_json::to_value(from_documents(
        &query.path,
        &query.documents,
        None,
        query.projects_path.as_deref(),
        query.config_path.as_deref(),
    )?)
    .map_err(|e| e.to_string())
}

/// Resolve reservations against the caller's fixed Git tree inventory.
#[cfg(not(verus_keep_ghost))]
// verus-boundary c3b9311014bd08ed908c46a310ee06c33f4cba018bba5a39750b1dad07388fe4 Decode the supplied Git inventory and registry documents and serialize their expanded FILEMAP view.
pub fn filemap_tree_view(input: impl std::io::Read) -> Result<Value> {
    #[derive(serde::Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Query {
        path: String,
        projects_path: Option<String>,
        config_path: Option<String>,
        #[serde(deserialize_with = "crate::wire::strict_value")]
        documents: BTreeMap<String, Value>,
        #[serde(deserialize_with = "crate::wire::strict_value")]
        tree: BTreeMap<String, TreeMode>,
    }
    let query: Query = serde_json::from_reader(input).map_err(|e| e.to_string())?;
    schema::literal_path(&query.path)?;
    for path in query.tree.keys() {
        schema::literal_path(path).map_err(|e| format!("tree: {e}"))?;
    }
    serde_json::to_value(from_documents(
        &query.path,
        &query.documents,
        Some(&query.tree),
        query.projects_path.as_deref(),
        query.config_path.as_deref(),
    )?)
    .map_err(|e| e.to_string())
}

/// A trace describes generated bytes, not whether an agent obeyed the rule.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 0b0ffa4c1632c9545f476989cefc046a12788c92d2d34cf9956004936fd2b6e5 Read JSON locations, URLs and digests for rule_catalog, trace_checks, rule_document, matching_rows and selected_rule.
fn check_rule(
    trace: &Value,
    repository: &str,
    rule: &str,
    digest: &str,
    registered: impl Fn(&str) -> bool,
) -> Result<()> {
    let catalog = &trace["source"];
    let filename = rule_catalog(trace.is_object(), repository, catalog["locale"].as_str())
        .map_err(|error| match error {
            TraceError::Missing => "missing rules_trace".to_string(),
            TraceError::Repository => format!("wrong rule repository {repository}"),
            TraceError::Locale => "unknown rule source locale".to_string(),
        })?;
    let published =
        format!("https://raw.githubusercontent.com/{repository}/published-rules/{filename}");
    let embedded = format!("embedded:{filename}");
    Ok(trace_checks(
        catalog["url"] == published,
        catalog["url"] == embedded,
        catalog["sha256"].as_str(),
        |key| {
            let document = &trace[key];
            rule_document(
                document["path"].as_str(),
                document["sha256"].as_str(),
                &registered,
            )
        },
        || {
            let records =
                rule_records(trace["guide"]["state"].as_str(), trace["rules"].as_array())?;
            let (first, duplicate) =
                super::transition::matching_rows(records, |record| record["id"] == rule);
            selected_rule(
                first.map(|row| (row["selected"] == true, row["sha256"] == digest)),
                duplicate,
                digest,
            )
        },
    )?)
}

/// The catalog reader supplies fixed identities and the original documents.
#[cfg(not(verus_keep_ghost))]
#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct BindingQuery {
    repository: String,
    commit: String,
    path: String,
    bindings_path: String,
    #[serde(default, deserialize_with = "crate::wire::strict_value")]
    rules_trace: Value,
    #[serde(deserialize_with = "crate::wire::strict_value")]
    documents: BTreeMap<String, Value>,
    #[serde(deserialize_with = "crate::wire::strict_value")]
    tree: BTreeMap<String, TreeMode>,
    criteria: Option<Vec<String>>,
    base: Option<Box<BindingQuery>>,
    #[serde(default)]
    successors: Vec<Successor>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(serde::Deserialize, serde::Serialize)]
#[serde(deny_unknown_fields)]
struct Successor {
    from: String,
    to: Vec<String>,
    reason: String,
}

/// Match unchanged obligations by owner, requirement and content, never array position.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 081f9d771f2aff3abd3b5470176f60448299aec3179fa1c370eaa868be90fc4f Split versioned criterion keys and supply local_requirement, criterion_label and native map insertion to admit_criterion.
fn criterion_scope(query: &BindingQuery) -> Result<BTreeMap<String, String>> {
    let mut scope = BTreeMap::new();
    let owner = query
        .repository
        .strip_prefix("chrono-harness/chrono-harness-")
        .ok_or("invalid repository")?;
    let version = format!("@{}:criterion:", query.commit);
    for id in query.criteria.as_ref().ok_or("expected fixed criteria")? {
        let (req, label) = id
            .split_once(&version)
            .ok_or_else(|| format!("criteria: wrong version for {id}"))?;
        admit_criterion(
            local_requirement(req.split_once('/'), owner, false),
            criterion_label(label.len(), facts::full_oid(label).is_ok()),
            || scope.insert(format!("{req}:{label}"), id.clone()).is_none(),
        )
        .map_err(|error| match error {
            CriterionError::Invalid => format!("criteria: invalid endpoint {id}"),
            CriterionError::Duplicate => format!("criteria: duplicate endpoint {id}"),
        })?;
    }
    Ok(scope)
}

#[cfg(not(verus_keep_ghost))]
#[derive(Default)]
struct BoundGraph {
    nodes: Vec<Value>,
    edges: Vec<Value>,
    gaps: BTreeMap<String, Vec<String>>,
    // A file or rule endpoint excludes its commit so unrelated commits do not change obligations.
    endpoints: BTreeMap<String, BTreeSet<(String, String, String, Option<String>)>>,
}

#[cfg(not(verus_keep_ghost))]
impl BoundGraph {
    // verus-boundary 739e9ce01fbaaf90ad2c4194318f7edd40ddf429b084ff64b1f222a1f3898027 Obtain the criterion gap vector from its map and retain the diagnostic through append_gap.
    fn missing(&mut self, id: &str, reason: String) {
        append_gap(self.gaps.entry(id.to_owned()).or_default(), reason);
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 95a100d28feffbb0317d8b8c73cfb1890c83a5295d6ca3b13ea0c5fac4f10572 Supply endpoint equality and set membership to previous_graph, endpoint_change, lost_binding, ordered_rows and check_mapping. Store gaps and serialize the delta.
fn reconcile(
    query: &BindingQuery,
    now: &BTreeMap<String, String>,
    current: &mut BoundGraph,
) -> Result<Value> {
    let mut added = Vec::new();
    let mut removed = BTreeSet::new();
    let mut changed = Vec::new();
    let mut prior_gaps = BTreeMap::new();
    if let Some((before, old)) = previous_graph(
        query.base.as_deref(),
        |base| {
            same_base(
                &base.repository,
                &query.repository,
                base.base.is_some(),
                base.successors.len(),
            )
        },
        |base| criterion_scope(base),
        |base, before| binding_graph(base, Some(before)),
    )? {
        prior_gaps = old.gaps;
        for (key, id) in now {
            let change = endpoint_change(before.get(key), |previous| {
                old.endpoints.get(*previous) == current.endpoints.get(id)
            });
            if let Some(previous) = record_change(change, id, &mut added, &mut changed) {
                let candidates = current
                    .endpoints
                    .get(id)
                    .map(|rows| rows.iter().collect::<Vec<_>>());
                let mut losses = Vec::new();
                for (kind, _, path, _) in old.endpoints.get(previous).into_iter().flatten() {
                    let lost = lost_binding(candidates.as_deref(), |(role, _, key, _)| {
                        keeps_binding(role, kind, key, path)
                    });
                    losses = super::apply_if(losses, lost, |mut messages| {
                        messages.push(format!("lost {kind} binding {path} from {previous}"));
                        messages
                    });
                }
                for message in losses {
                    current.missing(id, message);
                }
            }
        }
        for (key, id) in &before {
            removed = super::apply_if(removed, !now.contains_key(key), |mut removed| {
                removed.insert(id.clone());
                removed
            });
        }
    }
    let targets: BTreeSet<_> = now.values().collect();
    let (mapped, current) = super::transition::ordered_rows(
        &query.successors,
        (BTreeSet::new(), current),
        |mapping, (mut mapped, current)| {
            let removed_here = removed.contains(&mapping.from);
            let gaps = check_mapping(
                removed_here,
                first_disposition(removed_here, || mapped.insert(mapping.from.clone())),
                mapping.reason.trim(),
                mapping.to.iter().collect::<BTreeSet<_>>().len(),
                &mapping.to,
                |id| (targets.contains(id), current.gaps.contains_key(id)),
            )
            .map_err(|error| match error {
                MappingError::Invalid => {
                    format!("invalid or duplicate disposition for {}", mapping.from)
                }
                MappingError::Unknown(i) => {
                    format!("unknown successor {} for {}", mapping.to[i], mapping.from)
                }
            })?;
            let current = super::visit_rows(&gaps, current, |graph, i, &gap| {
                super::apply_if(graph, gap, |graph| {
                    graph.missing(
                        &mapping.from,
                        format!("successor {} has unresolved bindings", mapping.to[i]),
                    );
                    graph
                })
            });
            Ok((mapped, current))
        },
    )?;
    for id in removed.difference(&mapped) {
        current.missing(id, "missing retirement or successor".into());
    }
    Ok(
        serde_json::json!({"added":added, "removed":removed, "changed":changed,
        "successors":query.successors, "base_gaps":prior_gaps, "gaps":current.gaps}),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary d4034d2cb178d90ae7e9dec45bf279552bfdb520944ad68d514c363c2c283122 Decode the query, build the native graph and use binding_scope and binding_coverage to select reconciliation before writing the JSON fragment.
pub fn criterion_bindings(input: impl std::io::Read) -> Result<Value> {
    let query: BindingQuery = serde_json::from_reader(input).map_err(|e| e.to_string())?;
    let scope = binding_scope(
        query.criteria.is_some(),
        query.base.is_some(),
        query.successors.len(),
        || criterion_scope(&query),
    )?;
    let mut graph = binding_graph(&query, scope.as_ref())?;
    let mut fragment = serde_json::json!({"schema":"chrono-concepts/v1","repository":query.repository,
        "commit":query.commit,"nodes":graph.nodes,"edges":graph.edges});
    if let Some(delta) =
        binding_coverage(scope.as_ref(), |scope| reconcile(&query, scope, &mut graph))?
    {
        fragment["coverage"] = delta;
    }
    Ok(fragment)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 7fcf077aeb486d6a7c52906bb2708e0adb94f965d8232aca1e9ccae5a1b20850 Supply JSON, mode and path observations to binding_inputs and ordered_rows. Materialize place_link nodes, binding_edge endpoints and finish_link gaps in native collections.
fn binding_graph(
    query: &BindingQuery,
    scope: Option<&BTreeMap<String, String>>,
) -> Result<BoundGraph> {
    use serde::Deserialize;
    use serde_json::json;
    #[derive(serde::Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Binding<'a> {
        requirement: &'a str,
        criterion: &'a str,
        path: &'a str,
        kind: &'a str,
        owner: &'a str,
        #[serde(default)]
        trace: Option<&'a str>,
    }
    #[derive(serde::Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Rule<'a> {
        requirement: &'a str,
        criterion: &'a str,
        rule: &'a str,
        kind: &'a str,
        repository: &'a str,
        sha256: &'a str,
    }
    facts::full_oid(&query.commit)?;
    let valid_id = |s: &str| criterion_id(s.as_bytes(), true);
    let product = query
        .repository
        .strip_prefix("chrono-harness/chrono-harness-")
        .filter(|s| valid_id(s))
        .ok_or("invalid repository")?;
    let regular = |path: &str| {
        matches!(
            query.tree.get(path),
            Some(TreeMode::Regular | TreeMode::Executable)
        )
    };
    let links = &query.bindings_path;
    let tree = query.tree.keys().collect::<Vec<_>>();
    let bindings = binding_inputs(
        || {
            super::transition::ordered_rows(&tree, (), |path, ()| {
                schema::literal_path(path).map_err(|e| format!("tree: {e}"))
            })
        },
        || {
            let documents = query.documents.keys().collect::<Vec<_>>();
            super::transition::ordered_rows(&documents, (), |path, ()| {
                require_input(regular(path), || {
                    format!("{path}: missing regular registry document in tree")
                })
            })
        },
        || {
            let parent = std::path::Path::new(&query.path).parent();
            super::transition::ordered_rows(&tree, (), |&path, ()| {
                let file = std::path::Path::new(path);
                require_input(
                    !missing_fragment(
                        file.parent() == parent,
                        file.file_name()
                            .and_then(|n| n.to_str())
                            .is_some_and(matches_filemap),
                        query.documents.contains_key(path),
                    ),
                    || format!("{path}: missing FILEMAP fragment"),
                )
            })
        },
        || {
            query
                .documents
                .get(links)
                .and_then(Value::as_array)
                .ok_or_else(|| format!("{links}: expected binding array"))
        },
    )?;
    let mut view = from_documents(&query.path, &query.documents, Some(&query.tree), None, None)?;
    let files =
        schema::array(&view.filemap["files"]).map_err(|e| format!("{}#/files: {e}", query.path))?;
    ensure_origins(view.file_origins.is_empty(), || {
        register_origins(&query.path, files, &mut view.file_origins)
    })?;
    let rows = super::index_rows(
        Some(files),
        BTreeMap::new(),
        |row| row["path"].as_str(),
        |mut map, path, row| {
            map.insert(path, row);
            map
        },
    );
    let indexed = bindings.iter().enumerate().collect::<Vec<_>>();
    let (nodes, edges, _, rules, consumers, graph) = super::transition::ordered_rows(
        &indexed,
        (
            BTreeMap::new(),
            Vec::new(),
            BTreeMap::new(),
            Vec::new(),
            BTreeSet::new(),
            BoundGraph::default(),
        ),
        |&(i, row), (mut nodes, mut edges, mut seen, mut rules, mut consumers, mut graph)| {
            let locator = format!("{links}#/{i}");
            let current = format!(
                "{}@{}:criterion:{}",
                row["requirement"].as_str().unwrap_or("?"),
                query.commit,
                row["criterion"].as_str().unwrap_or("?")
            );
            let result = (|| -> Result<()> {
                let (requirement, criterion, kind, key, owner, rule_digest, contract) =
                    decode_link(
                        row["kind"].as_str(),
                        || {
                            let Rule {
                                requirement,
                                criterion,
                                kind,
                                rule,
                                repository,
                                sha256,
                            } = Rule::deserialize(row).map_err(|e| format!("{locator}: {e}"))?;
                            Ok((
                                requirement,
                                criterion,
                                kind,
                                rule,
                                repository,
                                Some(sha256),
                                None,
                            ))
                        },
                        || {
                            let Binding {
                                requirement,
                                criterion,
                                kind,
                                path,
                                owner,
                                trace,
                            } = Binding::deserialize(row).map_err(|e| format!("{locator}: {e}"))?;
                            if !trace_allowed(
                                row.get("trace").is_some(),
                                kind,
                                trace.map(str::trim),
                            ) {
                                return Err(format!(
                                    "{locator}: trace requires a nonempty source contract"
                                ));
                            }
                            Ok((requirement, criterion, kind, path, owner, None, trace))
                        },
                    )?;
                let condition = format!("{requirement}@{}:criterion:{criterion}", query.commit);
                let relation = admit_link(
                local_requirement(requirement.split_once('/'), product, true),
                criterion_label(criterion.len(), facts::full_oid(criterion).is_ok()),
                scope.map(|entries| entries.contains_key(&format!("{requirement}:{criterion}"))),
                kind,
                || seen.insert((requirement, criterion, key, kind), i),
            )
            .map_err(|e| match e {
                LinkError::Requirement => {
                    format!("{locator}: invalid local requirement {requirement}")
                }
                LinkError::Criterion => format!("{locator}: invalid criterion label {criterion}"),
                LinkError::Stale => format!("{locator}: stale binding {condition}"),
                LinkError::Unsupported => format!("{locator}: unsupported kind {kind}"),
                LinkError::Duplicate(previous) => format!(
                    "{locator}: duplicate binding for {condition} {key} with {links}#/{previous}"
                ),
            })?;
                place_link(
                    (&mut nodes, &mut graph, &mut edges),
                    rule_digest,
                    |(nodes, graph, edges), sha256| {
                        let (rule, repository) = (key, owner);
                        let trace = &query.rules_trace;
                        let context = format!("{locator}: {condition} rule {rule}");
                        let parts = rule.split('.').collect::<Vec<_>>();
                        require_input(!bound_owner(&parts, |part| !valid_id(part)), || {
                            format!("{context}: invalid rule ID")
                        })?;
                        check_rule(trace, repository, rule, sha256, |p| {
                            regular(p) && rows.contains_key(p)
                        })
                        .map_err(|e| format!("{context}: {e}"))?;
                        let id = nodes.entry((kind, rule)).or_insert_with(|| {
                    let id = format!(
                        "{product}@{}:rule:registration:{sha256}:{rule}",
                        query.commit
                    );
                    (
                        id,
                        json!({"kind":kind,"stage":"registration","instance":sha256,"key":rule,
                        "source":locator,"repository":repository,"catalog":trace["source"],
                        "selection":trace["selection"],"guide":trace["guide"],"use":"unknown"}),
                    )
                });
                        rules.push(((requirement, criterion), context));
                        graph
                            .endpoints
                            .entry(condition.clone())
                            .or_default()
                            .insert((kind.into(), sha256.into(), rule.into(), None));
                        let (from, to) = binding_edge(&condition, &id.0, true);
                        edges.push(
                            json!({"from":from,"to":to,"relation":relation,"source":locator}),
                        );
                        Ok(())
                    },
                    |(nodes, graph, edges)| {
                        let path = key;
                        let origin = view.file_origins.get(path).ok_or_else(|| {
                            format!(
                                "{locator}: {}#/files has no registration for {path}",
                                query.path
                            )
                        })?;
                        let source = format!("{}#{}", origin.path, origin.pointer);
                        let consumes = file_binding(
                regular(path),
                owner,
                owner.contains(':'),
                rows[path]["owner"] == owner,
                kind,
            )
            .map_err(|error| match error {
                FileBindingError::Missing => {
                    format!("{locator}: {source} missing regular file {path}")
                }
                FileBindingError::Owner => {
                    format!("{locator}: owner {owner} disagrees with {source}/owner for {path}")
                }
            })?;
                        let id = nodes.entry((kind, path)).or_insert_with(|| {
                let id = format!("{product}@{}:{kind}:registration:{owner}:{path}",query.commit);
                (id, json!({"kind":kind,"stage":"registration","instance":owner,"key":path,"source":source}))
            });
                        super::apply_if((&mut consumers, graph), consumes, |(consumers, graph)| {
                            consumers.insert((requirement, criterion));
                            graph
                                .endpoints
                                .entry(condition.clone())
                                .or_default()
                                .insert((
                                    kind.into(),
                                    owner.into(),
                                    path.into(),
                                    contract.map(str::to_owned),
                                ));
                            (consumers, graph)
                        });
                        let (from, to) = binding_edge(&condition, &id.0, false);
                        let edge =
                            json!({"from":from,"to":to,"relation":relation,"source":locator});
                        edges.push(super::write_optional(edge, contract, |mut edge, trace| {
                            edge["trace"] = json!(trace);
                            edge
                        }));
                        Ok(())
                    },
                )
            })();
            let graph = finish_link(scope.is_some(), graph, result, |mut graph, reason| {
                graph.missing(&current, reason);
                graph
            })?;
            Ok((nodes, edges, seen, rules, consumers, graph))
        },
    )?;
    let mut graph = check_consumers(
        scope,
        graph,
        |graph, criteria| {
            let ids = criteria.values().collect::<Vec<_>>();
            super::visit_rows(&ids, graph, |graph, _, &id| {
                let consumer = graph.endpoints.get(id).is_some_and(|items| {
                    bound_owner(&items.iter().collect::<Vec<_>>(), |(kind, _, _, _)| {
                        kind != "rule"
                    })
                });
                super::apply_if(
                    graph,
                    coverage_gap(true, consumer) == Ok(true),
                    |mut graph| {
                        graph.missing(
                            id,
                            format!("{links}: missing file binding beyond documentation"),
                        );
                        graph
                    },
                )
            })
        },
        || {
            super::transition::ordered_rows(&rules, (), |(key, context), ()| {
                coverage_gap(false, consumers.contains(key)).map_err(|()| {
                    format!("{context}: missing file binding beyond documentation")
                })?;
                Ok(())
            })
        },
    )?;
    graph.nodes = nodes.into_values().map(|(_, node)| node).collect();
    graph.edges = edges;
    Ok(graph)
}

#[cfg(not(verus_keep_ghost))]
pub struct Registrations {
    entry_path: String,
    effective_path: String,
    selection: Option<serde_json::Value>,
    entry: Value,
    pub(crate) config: Value,
    pub(crate) source_config_digest: String,
    environment_definitions: BTreeMap<String, Value>,
    pub(crate) judges: Value,
    pub(crate) projects: Value,
    pub(crate) filemap: Value,
    pub(crate) file_origins: BTreeMap<String, FileOrigin>,
    reservation_declarations: Option<Value>,
    pub(crate) workflow: Value,
    pub(crate) fragment_definitions: Origins,
    pub(crate) fragment_retirements: BTreeMap<(String, String), (String, Value)>,
    pub(crate) historical: BTreeMap<String, Vec<(String, Value)>>,
    pub(crate) original_schemas: BTreeMap<String, (String, u64)>,
}
#[cfg(not(verus_keep_ghost))]
/// Validate a caller's fixed registry documents and identify the admitted configuration.
// verus-boundary 02ec51d52eb91bbf08b88fc4326ef97a304c8936600c6095a7829a2c878f965c Deserialize the document set and return the effective path from the loaded registrations.
pub fn check_documents(input: impl std::io::Read) -> Result<String> {
    #[derive(serde::Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Query {
        entry: String,
        documents: BTreeMap<String, Value>,
    }
    let query: Query = serde_json::from_reader(input).map_err(|e| e.to_string())?;
    let registered = Registrations::load(&query.documents, &query.entry)?;
    Ok(registered.effective_config_path().to_owned())
}

#[cfg(not(verus_keep_ghost))]
impl Registrations {
    // verus-boundary d8bd9148efc507855fde768a19b7e33e107cba6cab03345a04219a1c646233eb Supply the document-only tree reader error to load_selected for any requested reservation expansion.
    pub fn load(v: &BTreeMap<String, Value>, config_path: &str) -> Result<Self> {
        Self::load_selected(v, config_path, None, || {
            Err("reserved_files requires filemap-tree-view-v1 with a fixed Git tree".into())
        })
    }

    // verus-boundary 07a254ca7ad31f27d01ebdca5d37def3327e963dcceeef593d3f4dc900967fac Read selected JSON registries and native tree modes. Use ordered_rows for platform_input and retirement admission before check_registries and scheduling.
    pub(crate) fn load_selected(
        v: &BTreeMap<String, Value>,
        config_path: &str,
        selection: Option<&Value>,
        read_tree: impl FnOnce() -> Result<BTreeMap<String, TreeMode>>,
    ) -> Result<Self> {
        let identity = facts::selected_registry_identity(v, config_path, selection)
            .map_err(|e| format!("configuration selection: {e}"))?;
        let config = v
            .get(&identity.effective_path)
            .ok_or("missing effective config")?
            .clone();
        schema::config(&config).map_err(|e| format!("config: {}: {e}", identity.effective_path))?;
        let platform = identity
            .selection
            .as_ref()
            .and_then(|s| s["platform"].as_str());
        super::transition::ordered_rows(
            config["environment"]["inputs"].as_array().unwrap(),
            (),
            |input, ()| {
                platform_input(
                    || {
                        check_alias(input.get("system_alias"), |alias| {
                            crate::system_alias::SystemAlias::parse(alias, platform)
                                .map(|_| ())
                                .map_err(|e| format!("config: {}: {e}", input["location"]))
                        })
                    },
                    input.get("xcrun_tool").is_some(),
                    platform,
                    || {
                        format!(
                            "Xcode tool requires a selected macOS platform: {}",
                            input["location"]
                        )
                    },
                    || {
                        check_alias(input.get("sdk_alias"), |alias| {
                            crate::sdk_alias::SdkAlias::parse(alias)?
                                .bind_platform(platform)
                                .map(|_| ())
                                .map_err(|e| format!("config: {}: {e}", input["location"]))
                        })
                    },
                )
            },
        )?;
        let get = |k: &str| -> Result<Value> {
            registered_document(config["registries"][k].as_str(), |path| v.get(path))
                .cloned()
                .map_err(String::from)
        };
        let map_path = config["registries"]["filemap"]
            .as_str()
            .ok_or("missing registry path")?;
        let projects_path = config["registries"]["projects"]
            .as_str()
            .ok_or("missing projects registry path")?;
        // A standalone host names the unit policy in canonical_check.profile.
        // The host configuration and the check policy retain their separate schemas.
        let profile = config["canonical_check"]["profile"].as_str();
        let standalone_path = standalone_profile(
            profile,
            config.get("execution_units").is_some(),
            profile
                .and_then(|path| v.get(path))
                .is_some_and(|doc| doc["schema"] == "chrono-ci-check/v3"),
        );
        let reservation_declarations = v.get(map_path).and_then(|doc| doc.get("reserved_files"));
        let tree = read_reservations(reservation_declarations.is_some(), read_tree)?;
        let view = from_documents(
            map_path,
            v,
            tree.as_ref(),
            Some(projects_path),
            Some(standalone_path.unwrap_or(&identity.effective_path)),
        )?;
        let merged_config = effective_config(standalone_path.is_some(), view.config, || {
            let mut host = config.clone();
            crate::input_coverage::apply_project_declarations(
                &mut host,
                &identity.effective_path,
                &view.test_input_closures,
            )?;
            Ok(host)
        })?;
        let workflow = get("workflow")?;
        let workflow = crate::inputs::input_stage(
            workflow,
            !view.fragment_retirements.is_empty(),
            |mut workflow| {
                let rows = workflow["retirements"]
                    .as_array_mut()
                    .ok_or("workflow retirements must be an array")?;
                let fragments = view.fragment_retirements.iter().collect::<Vec<_>>();
                super::transition::ordered_rows(
                    &fragments,
                    rows,
                    |&((kind, id), (_, row)), rows| {
                        let duplicate = crate::inputs::first_match(rows, |r| {
                            retirement_match(r["kind"].as_str(), r["id"].as_str(), kind, id)
                        });
                        admit_retirement(duplicate, || {
                            format!("duplicate workflow and fragment retirement {kind}:{id}")
                        })?;
                        append_definition(rows, row.clone());
                        Ok(rows)
                    },
                )?;
                Ok(workflow)
            },
        )?;
        let mut s = Self {
            fragment_definitions: view.definitions,
            fragment_retirements: view.fragment_retirements,
            entry: v[config_path].clone(),
            entry_path: identity.entry_path,
            effective_path: identity.effective_path,
            selection: identity.selection,
            judges: get("judges")?,
            projects: view.projects.ok_or("missing projects registry")?,
            filemap: view.filemap,
            file_origins: view.file_origins,
            reservation_declarations: reservation_declarations.cloned(),
            workflow,
            environment_definitions: Self::environment_definitions(&config["environment"]),
            config: merged_config,
            source_config_digest: crate::wire::digest(&config)?,
            historical: BTreeMap::new(),
            original_schemas: Self::schemas_selected(v, config_path, selection)?,
        };
        check_registries(
            || {
                schema::judges(&s.judges).map_err(|e| {
                    judge_error(
                        config["schema_version"] == 5,
                        || format!("judges: {}: {e}", config["registries"]["judges"]),
                        || format!("judges: {e}"),
                    )
                })
            },
            || schema::projects(&s.projects).map_err(|e| format!("projects: {e}")),
            || schema::filemap(&s.filemap).map_err(|e| format!("filemap: {e}")),
            || schema::workflow(&s.workflow).map_err(|e| format!("workflow: {e}")),
        )?;
        s.require_versions(true)?;
        schema::version_consumers(s.config(), s.projects())?;
        s.filemap = crate::select_filemap(&s.filemap, Some(&s.effective_path))?;
        crate::execution::scheduling(s.filemap(), s.projects(), &s.config()["artifacts"])?;
        Ok(s)
    }
    // verus-boundary b6fdf4e0a10485b6204958354ba5d501736937243b0afc27e1aeaf2f05334922 Read both JSON versions and format their locations around the verified rejection reason.
    pub(crate) fn require_versions(&self, historical: bool) -> Result<()> {
        let config = &self.config["schema_version"];
        let judges = &self.judges["schema_version"];
        schema::admit_registry_pair(config.as_u64(), judges.as_u64(), historical).map_err(
            |reason| {
                format!(
                    "{}#/schema_version={config}, {}#/schema_version={judges}: {reason}",
                    self.effective_path, self.config["registries"]["judges"]
                )
            },
        )
    }

    /// Keep original shards and root declarations for a document-only consumer.
    /// Materialize only the rows admitted from this endpoint's reserved paths.
    // verus-boundary 5461205893bec4e1a2ddef7568dd81da9753b8a0ee6dc1152e3610f33fbc8c1c Project optional file origins into route_reservation and append admitted rows after same_reservations checks the original JSON.
    pub fn documents_for_routes(
        &self,
        mut originals: BTreeMap<String, Value>,
    ) -> Result<BTreeMap<String, Value>> {
        if let Some(reservations) = &self.reservation_declarations {
            let path = schema::string(&self.config()["registries"]["filemap"])?;
            let root = originals.get_mut(path).ok_or("missing original FILEMAP")?;
            let fields = root.as_object_mut().ok_or("invalid original FILEMAP")?;
            same_reservations(
                fields
                    .remove("reserved_files")
                    .as_ref()
                    .map(|value| value == reservations),
            )?;
            let files = fields
                .get_mut("files")
                .and_then(Value::as_array_mut)
                .ok_or("missing original FILEMAP files")?;
            for row in schema::array(&self.filemap()["files"])? {
                let name = schema::string(&row["path"])?;
                if route_reservation(
                    self.file_origins
                        .get(name)
                        .map(|origin| (origin.path.as_str(), origin.pointer.as_str())),
                    path,
                ) {
                    files.push(row.clone());
                }
            }
        }
        Ok(originals)
    }

    // verus-boundary 3e29e6f382617f75c066bf22b2ec06bc500bfc4f62ccfbf8ddab7bb6186bf581 Project both native pointer lookups through reserved_origin and supply the lazy DELTA reader to read_reservations and changed_reservation.
    pub(crate) fn validate_reservation_delta(
        &self,
        current: &Self,
        read_delta: impl FnOnce() -> Result<Vec<crate::wire::Delta>>,
    ) -> Result<()> {
        let reserved = |registry: &Self, path: &str| {
            reserved_origin(
                registry
                    .file_origins
                    .get(path)
                    .map(|origin| origin.pointer.as_str()),
            )
        };
        if let Some(rows) = read_reservations(
            self.reservation_declarations != current.reservation_declarations,
            read_delta,
        )? {
            if let Some(i) = changed_reservation(
                &rows,
                |change| reserved(self, &change.path),
                |change| reserved(current, &change.path),
            ) {
                return Err(format!(
                    "changed reserved path {} requires unchanged base declarations",
                    rows[i].path
                ));
            }
        }
        Ok(())
    }

    // verus-boundary baa7966993a27694e8245b31d679e9766f9aa08824680f28065e8f9af64a9b1b Read environment JSON for index_rows and environment_keys. Store each observed value and credential membership via visit_rows.
    fn environment_definitions(environment: &Value) -> BTreeMap<String, Value> {
        let inherited = super::index_rows(
            Some(environment["inherit"].as_array().unwrap()),
            BTreeSet::new(),
            Value::as_str,
            |mut names, name, _| {
                names.insert(name);
                names
            },
        );
        let credentials = super::index_rows(
            environment["credential_environment"].as_array(),
            BTreeSet::new(),
            Value::as_str,
            |mut names, name, _| {
                names.insert(name);
                names
            },
        );
        let fixed = environment["values"].as_object().unwrap();
        let keys = environment_keys(
            inherited.iter().copied().collect(),
            fixed.keys().map(String::as_str).collect(),
        );
        super::visit_rows(&keys, BTreeMap::new(), |mut definitions, _, &key| {
            definitions.insert(
                format!("environment:{key}"),
                serde_json::json!({
                    "inherit": inherited.contains(key),
                    "value": fixed.get(key),
                    "credential": credentials.contains(key),
                }),
            );
            definitions
        })
    }
    /// Structurally validated values; semantic admissibility is still registration policy.
    // verus-boundary 4a85f4dccc18e3ed4d2f258d39e384b186048d04f250836506370f88026db427 Borrow the validated JSON configuration for downstream policy readers.
    pub fn config(&self) -> &Value {
        &self.config
    }
    /// Stable CLI/profile entry identity supplied by the caller.
    // verus-boundary 67b150081589aa395172823802246004ec7b61c7c182bfc790ebed6a83361185 Return the caller's stored entry path without resolving a platform.
    pub fn entry_path(&self) -> &str {
        &self.entry_path
    }
    // verus-boundary df6cb494e392ff397a33232fec9021359bc811250ebc6472d92a291b90b602b7 Expose the original entry JSON without substituting its selected document.
    pub fn entry(&self) -> &Value {
        &self.entry
    }
    /// Direct policy path selected for this endpoint.
    // verus-boundary a523483769286c719508e610a9fceffe5429f6daab70793cc082d2254edce99f Borrow the path already resolved by the configuration identity provider.
    pub fn effective_config_path(&self) -> &str {
        &self.effective_path
    }
    /// Selector binding metadata, when the entry was a platform map.
    // verus-boundary 6ffe9588b4f744ae63896d5b25b526e01b3aef6b5fdd5aa5c45e3b771b73a092 Borrow the optional platform metadata from the identity response.
    pub fn selection(&self) -> Option<&Value> {
        self.selection.as_ref()
    }
    // verus-boundary 86635dbf67fba6d2ce65c914df0e0c262f30a38b9f817893f65d3bd79b393251 Read selection metadata and original document versions for original_schema and store the returned path and version pairs.
    pub(crate) fn schemas_selected(
        v: &BTreeMap<String, Value>,
        config_path: &str,
        selection: Option<&Value>,
    ) -> Result<BTreeMap<String, (String, u64)>> {
        let effective =
            facts::selected_registry_identity(v, config_path, selection)?.effective_path;
        let config = v.get(&effective).ok_or("missing effective config")?;
        let mut out = BTreeMap::new();
        for key in ["config", "projects", "filemap", "judges", "workflow"] {
            let (path, version) = original_schema(
                key,
                &effective,
                config["registries"][key].as_str(),
                |path| v.get(path).and_then(|doc| doc["schema_version"].as_u64()),
            )?;
            out.insert(key.into(), (path.into(), version));
        }
        Ok(out)
    }
    /// Fixed original schema identities, before an explicit historical decoder.
    // verus-boundary 8d2e0521876a5d68214bd0266d68eb81bbc7ecfb6e8f3b2b9f45af6e60b0bb74 Borrow the stored schema records for the historical impact response.
    pub fn original_schemas(&self) -> &BTreeMap<String, (String, u64)> {
        &self.original_schemas
    }
    /// Public FILEMAP projection. Historical definitions contribute node identities.
    // verus-boundary 1086f4e214a4af72c9a8f0e00a632237881a573e7e0f7efe6b662b883beb3eeb Serialize the selected path, FILEMAP and node inventory for the public registry view.
    pub fn filemap_view(&self) -> Value {
        serde_json::json!({
            "path": self.config()["registries"]["filemap"],
            "filemap": self.filemap(),
            "nodes": self.nodes(),
        })
    }
    /// Provide interpreted documents for changed registry paths. The classifier
    /// selects its semantic inputs and reads any additional named Git blobs.
    // verus-boundary cdbde0a76a1d29a99c6112eb3dca91970f49ac2027315aab7661db6015276333 Supply native path membership to changed_entry for both surfaces and interpreted documents, and serialize the projected maps.
    pub fn classification_view(&self, changed: &BTreeSet<&str>) -> Value {
        let paths = &self.config()["registries"];
        let mut surfaces = BTreeMap::new();
        for file in self.filemap()["files"].as_array().unwrap() {
            let path = file["path"].as_str().unwrap();
            if let Some((name, surface)) =
                changed_entry(path, &file["surface"], |p| changed.contains(p))
            {
                surfaces.entry(name).or_insert(surface);
            }
        }
        let documents: BTreeMap<_, _> = [
            (self.effective_config_path(), self.config()),
            (paths["judges"].as_str().unwrap(), self.judges()),
            (paths["projects"].as_str().unwrap(), self.projects()),
            (paths["filemap"].as_str().unwrap(), self.filemap()),
            (paths["workflow"].as_str().unwrap(), self.workflow()),
        ]
        .into_iter()
        .filter_map(|(path, doc)| changed_entry(path, doc, |p| changed.contains(p)))
        .collect();
        serde_json::json!({
            "endpoint": {"workflow":paths["workflow"], "surfaces":surfaces,
                         "semantic_fields":self.config()["semantic_fields"]},
            "documents":documents, "warning_code":self.workflow()["mixed_change"]["code"],
        })
    }
    // verus-boundary b286fc91b8aa887ff7112e2095b78e1ab33b35aab045ab99db6ca949e09c8a48 Borrow the validated JSON judge registry for protocol consumers.
    pub fn judges(&self) -> &Value {
        &self.judges
    }
    // verus-boundary c349cde4665e926427c64597c15eeeb0cc503fe00c3dd5bffdfa917423d327b7 Forward the composed JSON project registry to execution consumers.
    pub fn projects(&self) -> &Value {
        &self.projects
    }
    // verus-boundary be8ba16e4ef24e8c77b4d11dc94e9a3152259b2fc44763690257c447b2505ba7 Borrow the selected JSON filemap for downstream project and route views.
    pub fn filemap(&self) -> &Value {
        &self.filemap
    }
    // verus-boundary 92a991e6dd13fb4bf9c1df9a9f659b58634182eb53de499fc6829149d173f254 Forward the admitted workflow document to protocol consumers.
    pub fn workflow(&self) -> &Value {
        &self.workflow
    }
    // verus-boundary 4707a57e044c05cc4ead1be600096645c8942dff88e965859a69b4262af7ef71 Collect the keys of the complete node_data inventory into an ordered set.
    pub fn nodes(&self) -> BTreeSet<String> {
        self.node_data().into_keys().collect()
    }
    // verus-boundary 36b4f56d6f9f44ff50bfd808d1707e737ce8c102e46586d048d9facf0e1a17f8 Resolve native test bindings and feed execution fields to historical_operation before comparing definition counts through bindings_complete.
    pub fn test_bindings(&self) -> BTreeMap<String, Vec<crate::execution::TestBinding>> {
        let mut bindings =
            crate::execution::test_bindings(&self.projects).expect("validated test bindings");
        for (test, definitions) in &self.historical {
            for (owner, row) in definitions {
                if let Some(operation) = historical_operation(
                    test.as_bytes(),
                    row["actions"]["execute"]["operation"].as_str(),
                ) {
                    bindings
                        .entry(test.clone())
                        .or_default()
                        .push(crate::execution::TestBinding {
                            owner: owner.clone(),
                            action: "execute".into(),
                            operation: operation.into(),
                        });
                }
            }
        }
        // An incomplete or ambiguous original definition must never turn a
        // remaining valid definition into a uniquely executable alias.
        let nodes = self.node_data();
        bindings.retain(|test, bindings| {
            bindings_complete(nodes[test].definitions.len(), bindings.len())
        });
        bindings
    }
    // verus-boundary b5c4414594f3d74d296afb9c519f5f359408d2c7f6f2feddb84d239400149bc2 Collect the operation strings from each admitted test binding vector in order.
    pub(crate) fn test_operations(&self) -> BTreeMap<String, Vec<String>> {
        self.test_bindings()
            .into_iter()
            .map(|(test, bindings)| {
                (
                    test,
                    bindings
                        .into_iter()
                        .map(|binding| binding.operation)
                        .collect(),
                )
            })
            .collect()
    }
    /// The authoritative node inventory. Every definition is retained, including alias collisions.
    /// Values borrow immutable validated data; only `NodeView::unique` resolves a single definition.
    // verus-boundary b38f0e268a3a1b03c94bd1e9cde5bea436a606f27ca8dcf9c8c607caaa3361f4 Index native JSON declarations and references in visit_rows order. Bind aliases via bound_owner, collect operation_key from edge_nodes and retain historical_kind definitions via append_definition.
    pub fn node_data(&self) -> BTreeMap<String, NodeView<'_>> {
        let bindings =
            crate::execution::test_bindings(&self.projects).expect("validated test bindings");
        let bindings = bindings.iter().collect::<Vec<_>>();
        let groups = [
            ("file", NodeKind::File, &self.filemap, "files", "path"),
            (
                "project",
                NodeKind::Project,
                &self.projects,
                "projects",
                "id",
            ),
            ("script", NodeKind::Script, &self.projects, "scripts", "id"),
            (
                "input",
                NodeKind::Input,
                &self.config["environment"],
                "inputs",
                "id",
            ),
            ("judge", NodeKind::Judge, &self.judges, "judges", "id"),
            ("tool", NodeKind::Tool, &self.config, "tools", "id"),
        ];
        let nodes = super::visit_rows(
            &groups,
            BTreeMap::new(),
            |nodes, _, &(prefix, kind, value, key, id)| {
                super::visit_rows(
                    value[key].as_array().unwrap(),
                    nodes,
                    |mut nodes, _, row| {
                        let identity = format!("{prefix}:{}", row[id].as_str().unwrap());
                        let definition = NodeDefinition {
                            identity: identity.clone(),
                            value: row,
                        };
                        nodes.insert(
                            identity.clone(),
                            NodeView {
                                kind,
                                definitions: vec![definition.clone()],
                            },
                        );
                        super::visit_rows(&bindings, nodes, |nodes, _, &(test, owners)| {
                            let owns = bound_owner(owners, |binding| {
                                alias_owner(&binding.owner, &identity)
                            });
                            super::apply_if(nodes, owns, |mut nodes| {
                                let alias = nodes.entry(test.clone()).or_insert_with(|| NodeView {
                                    kind: NodeKind::Test,
                                    definitions: vec![],
                                });
                                append_definition(&mut alias.definitions, definition.clone());
                                nodes
                            })
                        })
                    },
                )
            },
        );
        // A reference selects a declaration; it cannot define the operation.
        let closure = &self.config["input_closure"];
        let consumers = [
            closure["bindings"].as_array(),
            closure["coverage"]["required"].as_array(),
        ];
        let referenced = super::visit_rows(&consumers, BTreeSet::new(), |refs, _, &rows| {
            super::index_rows(
                rows,
                refs,
                |row| operation_key(row["consumer"].as_str()?.split_once(':')),
                |mut refs, key, _| {
                    refs.insert(key);
                    refs
                },
            )
        });
        let edges = |refs, rows, project| {
            let rows: &[Value] = rows;
            super::visit_rows(rows, refs, |refs: BTreeSet<_>, _, edge| {
                let (from, to) = edge_nodes(project, edge["from"].as_str(), edge["to"].as_str());
                super::visit_rows(&[from, to], refs, |refs, _, &node| {
                    let key = operation_key(node.and_then(|n| n.split_once(':')));
                    super::write_optional(refs, key, |mut refs, key| {
                        refs.insert(key);
                        refs
                    })
                })
            })
        };
        let referenced = edges(
            referenced,
            self.filemap["project_edges"].as_array().unwrap().as_slice(),
            true,
        );
        let referenced = super::visit_rows(
            self.filemap["files"].as_array().unwrap(),
            referenced,
            |refs, _, file| edges(refs, file["edges"].as_array().unwrap().as_slice(), false),
        );
        let check = &self.config["canonical_check"];
        let declarations = [check, &check["inputs"]["local"], &check["inputs"]["ci"]];
        let nodes = super::visit_rows(&declarations, nodes, |nodes, _, &declaration| {
            let selected = operation_node(declaration["operation"].as_str(), |op| {
                referenced.contains(op)
            });
            super::write_optional(nodes, selected, |mut nodes, operation| {
                let identity = format!("operation:{operation}");
                nodes.insert(
                    identity.clone(),
                    NodeView {
                        kind: NodeKind::Operation,
                        definitions: vec![NodeDefinition {
                            identity,
                            value: declaration,
                        }],
                    },
                );
                nodes
            })
        });
        let environment = self.environment_definitions.iter().collect::<Vec<_>>();
        let nodes = super::visit_rows(
            &environment,
            nodes,
            |mut nodes, _, &(identity, definition)| {
                nodes.insert(
                    identity.clone(),
                    NodeView {
                        kind: NodeKind::Environment,
                        definitions: vec![NodeDefinition {
                            identity: identity.clone(),
                            value: definition,
                        }],
                    },
                );
                nodes
            },
        );
        let history = self.historical.iter().collect::<Vec<_>>();
        super::visit_rows(&history, nodes, |mut nodes, _, &(identity, definitions)| {
            let view = nodes.entry(identity.clone()).or_insert_with(|| NodeView {
                kind: historical_kind(identity.as_bytes(), NodeKind::Test, NodeKind::Script),
                definitions: vec![],
            });
            super::visit_rows(
                definitions,
                &mut view.definitions,
                |entries, _, (source, value)| {
                    append_definition(
                        entries,
                        NodeDefinition {
                            identity: source.clone(),
                            value,
                        },
                    );
                    entries
                },
            );
            nodes
        })
    }
}
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, serde::Serialize)]
pub struct NodeDefinition<'a> {
    /// Identity of the defining record, e.g. project:t or script:t for the alias test:t.
    pub identity: String,
    pub value: &'a Value,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, serde::Serialize)]
pub struct NodeView<'a> {
    pub kind: NodeKind,
    pub definitions: Vec<NodeDefinition<'a>>,
}
#[cfg(not(verus_keep_ghost))]
impl<'a> NodeView<'a> {
    // verus-boundary 1369950368be1f830561c2750c0791505ebe08ccd3b4a3121f56944d2013e453 Borrow all native JSON node definitions for unique_definition.
    pub fn unique(&self) -> Option<&NodeDefinition<'a>> {
        unique_definition(&self.definitions)
    }
}
