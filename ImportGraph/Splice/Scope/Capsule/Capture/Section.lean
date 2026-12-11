module

public import ImportGraph.Splice.Scope.Capsule.Basic.Section
public import Lean.Elab.Command

open Lean Meta Elab Command

public section

namespace ImportGraph.Splice

open ImportGraph.Splice

namespace Lean.Elab.Command.Scope

/-- Whether the given scope's current section has `@[expose]`. -/
def isExposed (s : Scope) : Bool :=
  s.attrs.any fun
    | `(Parser.Term.attrInstance| expose) => true
    | _ => false

@[inline] def captureSections (s : Scope) :
    ScopeCapsule.Section :=
  { s with isExposed := s.isExposed }
