-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
namespace CosetCSPAudit
open Lean Elab Command

def checks : List Name := [`CosetCSP.FeitThompson, `CosetCSP.SchreierConjecture]

partial def inputs : Expr → NameSet
  | .forallE _ domain body _ => Id.run do
    let mut found := inputs body
    for name in domain.getUsedConstants do
      if checks.contains name then found := found.insert name
    return found
  | .letE _ _ _ body _ | .mdata _ body => inputs body
  | _ => {}

def report (name : Name) : CommandElabM Unit := do
  let decl ← getConstInfo name
  let deps := ((inputs decl.type).toList.map Name.toString).mergeSort (· ≤ ·)
  logInfo m!"CHECK_INPUTS|{name}|{String.intercalate "," deps}|END"
end CosetCSPAudit
