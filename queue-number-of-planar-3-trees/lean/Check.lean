import Five

open QueueProof QueueProof.Stacking

/-! Both proofs must inhabit this closed proposition. -/
private def Target : Prop :=
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (H : SimpleGraph (Corner V)),
      Stacked H ∧ ¬ Nonempty (QueueLayout H 4)

example : Target := planar_five_lower_bound
example : Target := planar_five_lower_bound_ultra

-- Print the major steps. The audit below also checks private proofs and supplementary results.
#print axioms QueueProof.QueueLayout.noRainbow
#print axioms Five.Shortcuts.chainBound
#print axioms Five.chainBound
#print axioms Five.Tree.stacked
#print axioms Five.Tree.StableLevels.expansionChainBound
#print axioms Five.expansion
#print axioms Five.Ultra.expansion
#print axioms Five.Shortcuts.noInternalThree
#print axioms Five.OrderedExpansion.internalOne
#print axioms Five.OrderedExpansion.heavy
#print axioms Five.OrderedExpansion.unit
#print axioms Five.OrderedExpansion.false
#print axioms planar_five_lower_bound_ultra
#print axioms planar_five_lower_bound

/-! Audit of the proof dependencies. These commands examine
the compiled declarations. Neither proof imports this audit module. -/
open Lean in
run_cmd do
  let env ← getEnv
  let shared := [``Five.chainBound, ``Five.Shortcuts.chainBound,
    ``Five.OrderedExpansion.false, ``QueueProof.Stacking.build,
    ``QueueProof.QueueLayout.noRainbow, ``Five.Tree.StableLevels.expansionChainBound,
    ``Five.Shortcuts.noInternalThree, ``Five.Shortcuts.finiteIsolation,
    ``Five.Shortcuts.rich, ``Five.Shortcuts.middleThree, ``Five.Shortcuts.fiveTriangles,
    ``Five.Shortcuts.maximalExists]
  let viaTree := [``Five.konig, ``Five.Tree.project, ``Five.expansion]
  let viaUltra := [``Five.Ultra.agrees, ``Five.Ultra.expansion]
  let extras := [``Five.OrderedExpansion.reverseGroups, ``Five.OrderedExpansion.isolation,
    ``Five.OrderedExpansion.noInternalThree, ``Five.Triangle.separated,
    ``Five.OrderedExpansion.maximalExists, ``Five.Tree.afterDeletion]
  -- Each route needs its own visited set so a shared dependency cannot mask a missing one.
  for (target, required, excluded) in [
      (``planar_five_lower_bound, viaTree, viaUltra),
      (``planar_five_lower_bound_ultra, viaUltra, viaTree)] do
    let (_, s) := ((CollectAxioms.collect target).run env).run {}
    for n in shared ++ required do
      unless s.visited.contains n do throwError "{target} no longer uses {n}"
    for n in extras ++ excluded do
      if s.visited.contains n then throwError "{target} unexpectedly uses {n}"

  -- The two final theorems and all other project theorems now share one axiom audit.
  let mut state : CollectAxioms.State := {}
  let mut count := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless mod.getRoot == `Five || mod.getRoot == `QueueProof do continue
    for decl in data.constants do
      unless decl.isTheorem do continue
      let (_, s) := ((CollectAxioms.collect decl.name).run env).run state
      for a in s.axioms do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
          throwError "{decl.name} uses an unexpected axiom {a}"
      state := { s with axioms := #[] }
      count := count + 1
  for target in [``planar_five_lower_bound, ``planar_five_lower_bound_ultra] do
    unless state.visited.contains target do throwError "The audit missed {target}"
  logInfo m!"Checked axiom dependencies of {count} theorem declarations"
