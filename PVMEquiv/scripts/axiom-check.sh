#!/usr/bin/env bash
# Check that every theorem in every module under PVMEquiv/Equiv/ depends only on propext,
# Classical.choice and Quot.sound. The module list is enumerated from the directory (no hand list).
set -euo pipefail
cd "$(dirname "$0")/.."
{
  for f in $(find Equiv -name '*.lean' | sort); do
    m=$(echo "${f%.lean}" | tr '/' '.')
    echo "import $m"
  done
  cat <<'LEAN'
open Lean Elab Command

elab "#check_equiv_axioms" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  let mut bad : Array (Name × Array Name) := #[]
  for (c, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? c | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`Equiv).isPrefixOf mod do continue
    unless ci matches .thmInfo _ do continue
    if c.isInternal then continue
    let axs ← liftCoreM (Lean.collectAxioms c)
    checked := checked + 1
    let extra := axs.filter (fun a => !allowed.contains a)
    unless extra.isEmpty do bad := bad.push (c, extra)
  if bad.isEmpty then
    logInfo m!"axiom check: {checked} theorems in Equiv.* use only propext, Classical.choice, Quot.sound"
  else
    throwError m!"axiom check FAILED: {bad}"

#check_equiv_axioms
LEAN
} > AxiomCheck.lean
lake env lean AxiomCheck.lean
