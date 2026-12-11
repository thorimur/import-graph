module

public import ImportGraph.Splice.Scope.Capsule.Basic.Core
public import ImportGraph.Splice.Scope.Capsule.Syntax.Open
public import ImportGraph.Splice.Scope.Capsule.Syntax.Options
public import ImportGraph.Splice.Scope.Capsule.Syntax.Section
public import ImportGraph.Splice.Scope.Capsule.Syntax.Var

import ImportGraph.Splice.Scope.Capsule.Parser
import ImportGraph.Splice.Scope.Modify

open Lean Parser Elab Command

public section

namespace ImportGraph.Splice

open Scope ImportGraph.Splice

namespace ScopeCapsule

section universes

/-- Reifies the current level names into `universe ...` syntax if there are any. -/
def levelNamesToSyntax? {m} [Monad m] [MonadQuotation m] (levelNames : List Name) :
    m (Option (TSyntax ``Parser.Command.universe)) := do
  if levelNames.isEmpty then pure none else
    some <$> `(Parser.Command.universe| universe $(levelNames.toArray.reverse.map mkIdent)*)

end universes

section namespaces

/-- Reifies the current namespace into `namespace ...` syntax if not in the root namespace. -/
def currNamespaceToSyntax? {m} [Monad m] [MonadQuotation m] (ns : Name) :
    m (Option (TSyntax ``Parser.Command.namespace)) := do
  if ns.isAnonymous then pure none else `(Parser.Command.namespace| namespace $(mkIdent ns))

end namespaces

@[inherit_doc Splice.extraActiveScopes]
def extraActiveScopes (s : ScopeCapsule) : NameSet :=
  Splice.extraActiveScopes s.activeScopes s.currNamespace s.openDecls

/-- Reifies aspects of the current scope into a `scopeStx` scope specification. See `scopeStx`. -/
def toSyntax {m} [Monad m] [MonadQuotation m] (s : ScopeCapsule) : m (TSyntax ``scopeStx) := do
  let sectionHeader ← s.toSection.toSyntax
  let universes ← levelNamesToSyntax? s.levelNames
  let namespaceStx ← currNamespaceToSyntax? s.currNamespace
  let opens ← Lean.OpenDecl.listToCmdSyntax? s.openDecls
  let extraOpenScoped ← Lean.OpenDecl.toOpenScopeCmdSyntax? s.extraActiveScopes
  let setOptions ← s.userOpts.toSyntax?
  let variables ← Var.toSyntax? s.vars
  `(scopeStx| $[$sectionHeader section]?
    $[$universes]?
    $[$namespaceStx]?
    $[$opens]?
    $[$extraOpenScoped]?
    $[$setOptions]?
    $[$variables]?)
    /- TODO: technically the variable parsing could change if a scope is opened earlier. This is
    probably important...it'll mean (1) detecting if any variable syntax is scoped (2) writing a
    more detailed parser for `scopeStx` that opens the named scopes! -/

    -- We also could account for `open (scoped) ... in variable` but it would have to be ad-hoc.
