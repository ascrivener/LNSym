/-
Copyright (c) 2026 The LNSym PVM-recompiler fork contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Armv9.Instrs64
open Lean Meta Elab Command

/-- The constant names of lean-sail's `CoeT Int x Nat` instance(s). -/
def coeIntNatInstances (env : Environment) : List Name :=
  env.constants.fold (init := []) fun acc n ci =>
    if n.toString.startsWith "Sail.instCoeTInt" || n.toString.startsWith "instCoeTInt" then
      if (ci.type.getUsedConstants.contains ``Nat) then n :: acc else acc
    else acc

/-- Transitively collect the definitions reachable from `root` inside the Armv9 / Sail namespaces,
    and report which of them mention any of `bad`. -/
partial def auditFrom (env : Environment) (bad : List Name) (root : Name) : List Name := Id.run do
  let mut seen : NameSet := {}
  let mut stack := [root]
  let mut hits : List Name := []
  while !stack.isEmpty do
    let n := stack.head!
    stack := stack.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    let some v := ci.value? | continue
    let used := v.getUsedConstants
    if used.any (bad.contains ·) then hits := n :: hits
    for c in used do
      let s := c.toString
      if (s.startsWith "Armv9." || s.startsWith "Sail.") && !seen.contains c then
        stack := c :: stack
  return hits

elab "#coe_audit " ids:ident* : command => do
  let env ← getEnv
  let bad := [``Int.toNat]
  logInfo m!"flagging uses of {bad} (coercions are unfolded at elaboration, so the instance name never appears)"
  for id in ids do
    let n := id.getId
    let hits := auditFrom env bad n
    logInfo m!"{n}: {if hits.isEmpty then "no use" else s!"USES coercion in {hits}"}"

#coe_audit Armv9.Functions.decode_add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg
  Armv9.Functions.decode_msub_aarch64_instrs_integer_arithmetic_mul_uniform_add_sub
  Armv9.Functions.decode_umulh_aarch64_instrs_integer_arithmetic_mul_widening_64_128hi
  Armv9.Functions.decode_clz_int_aarch64_instrs_integer_arithmetic_cnt
  Armv9.Functions.decode_rbit_int_aarch64_instrs_integer_arithmetic_rbit
  Armv9.Functions.decode_smulh_aarch64_instrs_integer_arithmetic_mul_widening_64_128hi
  Armv9.Functions.asl_Int
