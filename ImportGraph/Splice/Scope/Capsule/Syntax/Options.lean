module

public import Lean.Data.Options
public import ImportGraph.Lean.Syntax

import ImportGraph.Splice.Scope.Capsule.Parser

open Lean Parser Elab Command

public section

namespace ImportGraph.Splice

open Scope ImportGraph.Splice

/-- Reifies the given `Options` into `set_options ...` syntax if there are any. -/
def Lean.Options.toSyntax? {m} [Monad m] [MonadQuotation m] (opts : Options) :
    m (Option (TSyntax ``reifiedSetOptionsStx)) := do
  let mut kvs := #[]
  for (key, val) in opts do
    let some val := val.toSetOptionValueSyntax? | continue
    kvs := kvs.push <|← `(reifiedOptionKeyValue| $(mkIdent key) $val)
  if kvs.isEmpty then pure none else some <$> `(reifiedSetOptionsStx| set_options $kvs,*)
