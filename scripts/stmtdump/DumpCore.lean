open Lean Meta Elab Command

namespace StmtDump

def roots : List Name := [`ErdosStraus, `Optimality, `Density, `Xi5, `Challenge, `Solution,
  `ErdosTrackA, `Audit, `ErdosStrausOptimality, `ErdosStrausDensity]

def isProj (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx =>
    let m := env.header.moduleNames[idx.toNat]!
    roots.contains m.getRoot
  | none => true

partial def closure (env : Environment) (todo : List Name) (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | n :: rest =>
    if seen.contains n || !isProj env n then closure env rest seen else
    let seen := seen.insert n
    match env.find? n with
    | none => closure env rest seen
    | some ci =>
      let deps := ci.type.getUsedConstants.toList ++
        (match ci with
         | .defnInfo d => d.value.getUsedConstants.toList
         | .inductInfo i => i.ctors
         | .ctorInfo c => [c.induct]
         | .recInfo r => r.all
         | _ => [])
      closure env (deps ++ rest) seen

def kindOf : ConstantInfo → String
  | .defnInfo _ => "def" | .thmInfo _ => "thm" | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "ind"
  | .ctorInfo _ => "ctor" | .recInfo _ => "rec"

def valHash : ConstantInfo → String
  | .defnInfo d => toString d.value.hash
  | _ => "-"

syntax (name := dumpCmd) "#dump_stmts " ident* : command

@[command_elab dumpCmd] def elabDump : CommandElab := fun stx => do
  let ids := stx[1].getArgs
  let env ← getEnv
  for id in ids do
    let n := id.getId
    match env.find? n with
    | none => logInfo m!"MISSING {n}"
    | some ci =>
      let s ← liftTermElabM do
        withOptions (fun o => (o.set `pp.fullNames true).set `format.width (100000 : Nat)) do
          let f ← ppExpr ci.type
          pure (toString f)
      IO.println s!"THM {n}\n  TYPE {s.replace "\n" " "}\n  TYPEHASH {ci.type.hash}"
      let cl := closure env (ci.type.getUsedConstants.toList) {}
      for d in cl.toList.toArray.qsort (fun a b => a.toString < b.toString) do
        if let some di := env.find? d then
          IO.println s!"  DEP {d} {kindOf di} {di.type.hash} {valHash di}"

end StmtDump

namespace StmtDump
open Lean Meta Elab Command

syntax (name := dumpModCmd) "#dump_module " ident : command

@[command_elab dumpModCmd] def elabDumpMod : CommandElab := fun stx => do
  let m := stx[1].getId
  let env ← getEnv
  let some idx := env.getModuleIdx? m | logError m!"no module {m}"
  let names := (env.header.moduleData[idx.toNat]!).constNames
  let names := names.filter (fun n => !n.isInternal)
  for n in names.qsort (fun a b => a.toString < b.toString) do
    if let some ci := env.find? n then
      let s ← liftTermElabM do
        withOptions (fun o => (o.set `pp.fullNames true).set `format.width (100000 : Nat)) do
          pure (toString (← ppExpr ci.type))
      IO.println s!"{kindOf ci} {n} : {s.replace "\n" " "}\n  HASH {ci.type.hash} {valHash ci}"
end StmtDump
