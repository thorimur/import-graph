module

public import ImportGraph.Splice.Scope.Capsule.Basic.Var

import ImportGraph.Splice.Scope.Capsule.Parser

open Lean Parser Elab Command

public section

namespace ImportGraph.Splice.ScopeCapsule.Var

open ImportGraph.Splice ScopeCapsule

-- Note that this cannot (in general) be made more efficient by relying on `numVars`, as the
-- variables may have been modified.
/-- Collects the binders from `vars`, deduplicating as appropriate. -/
def toBinders (vars : Array Var) : Array (TSyntax ``Parser.Term.bracketedBinder) := Id.run do
  let mut varDecls : Array (TSyntax ``Parser.Term.bracketedBinder) := #[]
  for var in vars do
    unless varDecls.contains var.srcDecl do
      varDecls := varDecls.push var.srcDecl
  return varDecls
