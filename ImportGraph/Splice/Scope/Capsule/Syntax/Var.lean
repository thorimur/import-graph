module

public import ImportGraph.Splice.Scope.Capsule.Basic.Var

import ImportGraph.Splice.Scope.Capsule.Capture.Var
import ImportGraph.Splice.Scope.Capsule.Parser
import ImportGraph.Lean.Syntax

open Lean Parser Elab Command

public section

namespace ImportGraph.Splice.ScopeCapsule.Var

open ImportGraph.Splice Scope ScopeCapsule

-- Note that this cannot (in general) be made more efficient by relying on `numVars`, as the
-- variables may have been modified.
/-- Collects the binders from `vars`, deduplicating as appropriate. -/
def toBinders (vars : Array Var) : Array (TSyntax ``Parser.Term.bracketedBinder) := Id.run do
  let mut varDecls : Array (TSyntax ``Parser.Term.bracketedBinder) := #[]
  for var in vars do
    unless varDecls.contains var.srcDecl do
      varDecls := varDecls.push var.srcDecl
  return varDecls

/-- Reifies the binders of `vars` into `variable ...` syntax if there are any.
Removes any trailing whitespace from variables. -/
def toVariableSyntax? {m} [Monad m] [MonadQuotation m] (vars : Array Var) :
    m (Option (TSyntax ``Parser.Command.variable)) :=
  if vars.isEmpty then return none else
  let binders := toBinders vars |>.map (·.unsetTrailing)
  `(Parser.Command.variable| variable $binders*)

/-- Reifies the `include`d variables among `vars` into `include ...` syntax if there are any. -/
def toIncludeSyntax? {m} [Monad m] [MonadQuotation m] (vars : Array Var) :
    m (Option (TSyntax ``reifiedIncludeStx)) := do
  let mut idxs := #[]
  for h : i in 0...vars.size do
    if vars[i].isIncluded then
      idxs := idxs.push <| Syntax.mkNatLit i (.fromRef (← getRef))
  if idxs.isEmpty then return none
  `(reifiedIncludeStx| include $idxs*)

/-- Reifies the `omit`ted variables among `vars` into `omit ...` syntax if there are any. -/
def toOmitSyntax? {m} [Monad m] [MonadQuotation m] (vars : Array Var) :
    m (Option (TSyntax ``reifiedOmitStx)) := do
  let mut idxs := #[]
  for h : i in 0...vars.size do
    if vars[i].isOmitted then
      idxs := idxs.push <| Syntax.mkNatLit i (.fromRef (← getRef))
  if idxs.isEmpty then return none
  `(reifiedOmitStx| omit $idxs*)

/--
Reifies `vars` into `variable ...` syntax, followed by `include ...` and `omit ...` as needed.
-/
def toSyntax? {m} [Monad m] [MonadQuotation m] (vars : Array Var) :
    m (Option (TSyntax ``reifiedVariableStx)) := do
  let some variableStx ← toVariableSyntax? vars | return none
  `(reifiedVariableStx| $variableStx $(← toIncludeSyntax? vars)? $(← toOmitSyntax? vars)?)

/-- Read an `Array Var` from reified variable syntax. -/
def ofSyntax? : TSyntax ``reifiedVariableStx → Option (Array Var)
  | `(reifiedVariableStx| variable $varDecls* $[include $includeIdxs*]? $[omit $omitIdxs*]?) => do
    let mut vars := #[]
    for varDecl in varDecls do
      let new := Var.ofBracketedBinder varDecl
      if new.isEmpty then none
      vars := vars ++ new
    if let some includeIdxs := includeIdxs then
      for idx in includeIdxs do
        vars := vars.modify idx.getNat ({ · with isIncluded := true })
    if let some omitIdxs := omitIdxs then
      for idx in omitIdxs do
        vars := vars.modify idx.getNat ({ · with isOmitted := true })
    return vars
  | _ => none

-- TODO: move?

/-- Produces surface `include` syntax from `Var`s. -/
def toRawIncludeSyntax? {m} [Monad m] [MonadQuotation m] (vars : Array Var) :
    m (Option (TSyntax ``Parser.Command.include)) := do
  let ids := vars.filterMap fun var => do
    guard var.isIncluded
    let (_, id) ← var.id?
    -- Ignore holes, just in case, since these cannot be `include`d
    let `(ident|$id:ident) := id | none
    return id.unsetTrailing
  if ids.isEmpty then return none
  `(Parser.Command.include| include $ids*)

/-- Produces surface `omit` syntax from `Var`s. -/
def toRawOmitSyntax? {m} [Monad m] [MonadQuotation m] (vars : Array Var) :
    m (Option (TSyntax ``Parser.Command.omit)) := do
  let mut omittedBinder : TSyntaxArray [`ident, ``Parser.Term.instBinder] := #[]
  for var in vars do
    unless var.isOmitted do continue
    if var.binderInfo matches .instImplicit then
      if let `(Parser.Term.instBinder|$binder:instBinder) := var.srcDecl then
        omittedBinder := omittedBinder.push binder
    else if let some (_, id) := var.id? then
      if let `(ident|$id:ident) := id then
        omittedBinder := omittedBinder.push id
  if omittedBinder.isEmpty then return none
  `(Parser.Command.omit| omit $omittedBinder*)
