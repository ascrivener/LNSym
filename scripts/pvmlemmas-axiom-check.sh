#!/usr/bin/env bash
# Check that every theorem in every module under PVMLemmas/ depends only on propext,
# Classical.choice and Quot.sound. The module list is enumerated from the directory (no hand list).
set -euo pipefail
cd "$(dirname "$0")/.."
out=$(mktemp -d)/PVMLemmasAxiomCheck.lean
{
  for f in $(find PVMLemmas -name '*.lean' | sort); do
    echo "import $(echo "${f%.lean}" | tr '/' '.')"
  done
  cat <<'LEAN'
open Lean Elab Command

elab "#check_pvmlemmas_axioms" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  let mut bad : Array (Name × Array Name) := #[]
  for (c, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? c | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`PVMLemmas).isPrefixOf mod do continue
    unless ci matches .thmInfo _ do continue
    if c.isInternal then continue
    let axs ← liftCoreM (Lean.collectAxioms c)
    checked := checked + 1
    let extra := axs.filter (fun a => !allowed.contains a)
    unless extra.isEmpty do bad := bad.push (c, extra)
  if checked == 0 then throwError "axiom check: no theorems found in PVMLemmas.*"
  if bad.isEmpty then
    logInfo m!"axiom check: {checked} theorems in PVMLemmas.* use only propext, Classical.choice, Quot.sound"
  else
    throwError m!"axiom check FAILED: {bad}"

#check_pvmlemmas_axioms
LEAN
} > "$out"
lake env lean "$out"
