/-
Audit of the library `Paper`. `scripts/audit.sh` runs this file after `import` lines for every module
of the library. It fails unless:

1. every declaration of the library uses no axiom besides `propext`, `Classical.choice` and
   `Quot.sound` (so no `sorry`, no `native_decide`, no `axiom` of its own);
2. every claim, that is, every `def` of type `Prop` in `Paper.Statements` (claims of the paper) or in
   `Paper.Cited` (results taken from the literature), has a docstring and no universe parameters;
3. every claim `Paper.Statements.X` has a proof `Paper.Proofs.X` whose hypotheses are claims and
   whose conclusion is `Paper.Statements.X`;
4. no declaration outside `Paper.Main` uses a claim's proof `Paper.Proofs.Y` (other than itself) or
   `Paper.Main`, directly or through other declarations of the library: each proof stands on the
   claims it assumes, as the paper's proof does. Nothing else concludes a claim: only
   `Paper.Proofs.X` and `Paper.Main.X` have a type ending in `Paper.Statements.X` or `Paper.Cited.*`;
5. every claim `Paper.Statements.X` has `Paper.Main.X`, whose hypotheses are results of
   `Paper.Cited` and whose conclusion is `Paper.Statements.X`.

It prints the hypotheses of every proof (the dependency graph of the formalization) and, as warnings,
the hypotheses a proof does not use.
-/
open Lean

namespace PaperAudit

def stdAxioms : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

def usedConsts (info : ConstantInfo) : Array Name :=
  info.type.getUsedConstants ++ ((info.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[]

/-- The binder types of the leading `∀`s and the conclusion. -/
partial def telescope : Expr → Array Expr × Expr
  | .forallE _ t b _ => let (ts, c) := telescope b; (#[t] ++ ts, c)
  | .mdata _ e => telescope e
  | e => (#[], e)

/-- The body under the first `n` lambdas, if there are that many. -/
partial def underLambdas : Nat → Expr → Option Expr
  | 0, e => some e
  | n + 1, .lam _ _ b _ => underLambdas n b
  | n, .mdata _ e => underLambdas n e
  | _, _ => none

/-- Axioms a constant depends on, memoized over the whole environment. -/
partial def axiomsOf (c : Name) : StateT (Std.HashMap Name (Array Name)) CoreM (Array Name) := do
  if let some a := (← get).get? c then return a
  modify (·.insert c #[])
  let some info := (← getEnv).find? c | return #[]
  let mut out : Array Name := if info matches .axiomInfo _ then #[c] else #[]
  for d in usedConsts info do
    for a in ← axiomsOf d do
      unless out.contains a do out := out.push a
  modify (·.insert c out)
  return out

/-- Forbidden constants reachable from `c` through declarations of the library, memoized. -/
partial def reach (inLib forbidden : Name → Bool) (c : Name) :
    StateT (Std.HashMap Name (Array Name)) CoreM (Array Name) := do
  if let some a := (← get).get? c then return a
  modify (·.insert c #[])
  let some info := (← getEnv).find? c | return #[]
  let mut out : Array Name := #[]
  for d in usedConsts info do
    if forbidden d then
      unless out.contains d do out := out.push d
    else if inLib d then
      for e in ← reach inLib forbidden d do
        unless out.contains e do out := out.push e
  modify (·.insert c out)
  return out

def isPropDef (info : ConstantInfo) : Bool :=
  info matches .defnInfo _ && info.type == .sort .zero

end PaperAudit

open PaperAudit in
#eval show CoreM Unit from do
  let env ← getEnv
  let modOf (c : Name) : Option Name := (env.getModuleIdxFor? c).map (env.header.moduleNames[·]!)
  let inLib (c : Name) : Bool := ((modOf c).map (`Paper).isPrefixOf).getD false
  let lib := env.constants.toList.filter (inLib ·.1) |>.map (·.1) |>.toArray
  let isClaimIn (ns c : Name) : Bool :=
    ns.isPrefixOf c && !c.isInternal && ((env.find? c).map isPropDef).getD false
  let stmts := lib.filter (isClaimIn `Paper.Statements)
  let cited := lib.filter (isClaimIn `Paper.Cited)
  let isClaim (c : Name) := isClaimIn `Paper.Statements c || isClaimIn `Paper.Cited c
  let proofName (c : Name) := c.replacePrefix `Paper.Statements `Paper.Proofs
  let mainName (c : Name) := c.replacePrefix `Paper.Statements `Paper.Main
  let proofs := stmts.map proofName
  let forbidden (c : Name) : Bool := proofs.contains c || (`Paper.Main).isPrefixOf c
  let mut errors : Array String := #[]
  let mut warnings : Array String := #[]
  -- 1. axioms
  let (_, axMemo) ← (lib.forM fun c => discard <| axiomsOf c).run {}
  for c in lib do
    let bad := (axMemo.getD c #[]).filter (!stdAxioms.contains ·)
    unless bad.isEmpty do errors := errors.push s!"axioms: {c} uses {bad}"
  -- 2. claims
  for c in stmts ++ cited do
    if (← findDocString? env c).isNone then errors := errors.push s!"docstring: {c} has none"
    if let some info := env.find? c then
      unless info.levelParams.isEmpty do errors := errors.push s!"universes: {c} has universe parameters"
  -- 3. proofs, and the dependency graph
  IO.println "# Dependency graph: each proof with the claims it assumes"
  for c in stmts do
    let p := proofName c
    let some info := env.find? p | errors := errors.push s!"proof: {c} has no {p}"; continue
    unless info matches .thmInfo _ do errors := errors.push s!"proof: {p} is not a theorem"
    unless info.levelParams.isEmpty do errors := errors.push s!"universes: {p} has universe parameters"
    let (hyps, concl) := telescope info.type
    unless concl == .const c [] do errors := errors.push s!"proof: {p} does not conclude {c}"
    let names := hyps.map fun h => if h.isConst && isClaim h.constName! then h.constName! else .anonymous
    if names.contains .anonymous then
      errors := errors.push s!"proof: {p} has a hypothesis that is not a claim"
    IO.println s!"{c.replacePrefix `Paper.Statements .anonymous} <- {names.toList.map (·.replacePrefix `Paper .anonymous)}"
    match (info.value? (allowOpaque := true)).bind (underLambdas hyps.size) with
    | none => warnings := warnings.push s!"unused hypotheses: cannot check {p}"
    | some body =>
      for i in [0:hyps.size] do
        unless body.hasLooseBVar (hyps.size - 1 - i) do
          warnings := warnings.push s!"unused hypothesis: {p} does not use {names[i]!}"
  -- 4. independence of the proofs
  let mut memo : Std.HashMap Name (Array Name) := {}
  for c in lib do
    if (`Paper.Main).isPrefixOf c then continue
    let (r, m) ← (reach inLib forbidden c).run memo
    memo := m
    let r := r.filter (· != c)
    unless r.isEmpty do errors := errors.push s!"independence: {c} uses {r}"
  for c in lib do
    if proofs.contains c || (`Paper.Main).isPrefixOf c || c.isInternal then continue
    let some info := env.find? c | continue
    let (_, concl) := telescope info.type
    if concl.isConst && isClaim concl.constName! then
      errors := errors.push s!"independence: {c} proves the claim {concl.constName!} outside its proof"
  -- 5. Main
  for c in stmts do
    let q := mainName c
    let some info := env.find? q | errors := errors.push s!"main: {c} has no {q}"; continue
    let (hyps, concl) := telescope info.type
    unless concl == .const c [] do errors := errors.push s!"main: {q} does not conclude {c}"
    unless hyps.all (fun h => h.isConst && isClaimIn `Paper.Cited h.constName!) do
      errors := errors.push s!"main: {q} has a hypothesis that is not a cited result"
  IO.println s!"# {stmts.size} claims of the paper, {cited.size} cited results, {lib.size} declarations"
  for w in warnings do IO.println s!"warning: {w}"
  for e in errors do IO.println s!"error: {e}"
  unless errors.isEmpty do throwError s!"audit failed: {errors.size} errors"
  IO.println "# audit passed"
