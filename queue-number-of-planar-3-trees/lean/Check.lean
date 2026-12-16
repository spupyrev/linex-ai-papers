import Five

open QueueProof QueueProof.Stacking

/-! Both proofs must inhabit this closed proposition. -/
private def Target : Prop :=
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (H : SimpleGraph (Corner V)),
      Stacked H ∧ ¬ Nonempty (QueueLayout H 4)

example : Target := planar_five_lower_bound
example : Target := planar_five_lower_bound_ultra

#print axioms Five.layoutBound
#print axioms Five.Bounded.attained
#print axioms Five.rank_strict
#print axioms Five.Groups.sum_heights
#print axioms Five.Forest.disjoint
#print axioms Five.Forest.Fan.infinite
#print axioms Five.Forest.Fan.paired_disjoint
#print axioms Five.Forest.Fan.fresh
#print axioms Five.Groups.reflect_chain
#print axioms Five.Groups.within_height
#print axioms Five.OrderedExpansion.reflect
#print axioms Five.OrderedExpansion.reverseGroups
#print axioms Five.OrderedExpansion.infinite
#print axioms Five.lemNesting
#print axioms Five.Groups.medianRule
#print axioms Five.Groups.twoSpoke
#print axioms Five.Shortcuts.pivotPair
#print axioms Five.Shortcuts.medianRule
#print axioms Five.Shortcuts.sharp_one
#print axioms Five.Shortcuts.sharp_two
#print axioms Five.Shortcuts.twoSpokeSharp
#print axioms Five.Ramsey.pairs
#print axioms Five.chainBound
#print axioms Five.OrderedExpansion.maximality
#print axioms Five.OrderedExpansion.eqCount
#print axioms Five.OrderedExpansion.lemNine
#print axioms Five.selectionA
#print axioms Five.selectionB
#print axioms Five.OrderedExpansion.fanEdgesA
#print axioms Five.OrderedExpansion.fanEdgesB
#print axioms Five.OrderedExpansion.escape
#print axioms Five.OrderedExpansion.escapeTwo
#print axioms Five.markedEdge
#print axioms Five.Forest.Fan.marked_eq
#print axioms Five.OrderedExpansion.isolation
#print axioms Five.OrderedExpansion.noInternalThree
#print axioms Five.OrderedExpansion.rich
#print axioms Five.Shortcuts.lemSeven
#print axioms Five.Shortcuts.lemNine
#print axioms Five.Shortcuts.sideBow
#print axioms Five.Shortcuts.pathFive
#print axioms Five.Shortcuts.rich
#print axioms Five.OrderedExpansion.noInternalTwo
#print axioms Five.OrderedExpansion.internalOne
#print axioms Five.OrderedExpansion.lemO
#print axioms Five.OrderedExpansion.lemSprime
#print axioms Five.OrderedExpansion.Batch.lemS
#print axioms Five.OrderedExpansion.Batch.boundaryPairs
#print axioms Five.OrderedExpansion.heavy
#print axioms Five.OrderedExpansion.middleIndependent
#print axioms Five.OrderedExpansion.clP1
#print axioms Five.OrderedExpansion.clP1Three
#print axioms Five.OrderedExpansion.unitOne
#print axioms Five.OrderedExpansion.lemR
#print axioms Five.OrderedExpansion.spokes
#print axioms Five.OrderedExpansion.twoGroups
#print axioms Five.OrderedExpansion.outsideThreeNeighbours
#print axioms Five.OrderedExpansion.unit
#print axioms Five.OrderedExpansion.maximalExists
#print axioms Five.OrderedExpansion.false
#print axioms Five.Shortcuts.middleThree
#print axioms Five.Shortcuts.fiveTriangles
#print axioms Five.Shortcuts.crossExists
#print axioms Five.Shortcuts.maximalExists
#print axioms Five.Tree.forest
#print axioms Five.Tree.deleted
#print axioms Five.Tree.connectedPrivate
#print axioms Five.Tree.connected
#print axioms Five.Tree.stacked
#print axioms Five.Tree.copies
#print axioms Five.Tree.grouped
#print axioms Five.Grouped.restrict
#print axioms Five.Tree.inhabitedOmega
#print axioms Five.Tree.project
#print axioms Five.konig
#print axioms Five.Tree.compatible
#print axioms Five.Tree.Sequence.expansionChainBound
#print axioms Five.expansion
#print axioms Five.Tree.afterDeletion
#print axioms Five.Approx.chains
#print axioms Five.Approx.internal
#print axioms Five.Shortcuts.fanTwo
#print axioms Five.Shortcuts.primeThree
#print axioms Five.Shortcuts.chainBound
#print axioms Five.Shortcuts.pathSix
#print axioms Five.Tree.privateLevel
#print axioms Five.Tree.StableLevels.expansionChainBound
#print axioms Five.OrderedExpansion.cleanMarked
#print axioms Five.Shortcuts.finiteIsolation
#print axioms Five.Shortcuts.inner
#print axioms Five.Shortcuts.noInternalThree
#print axioms Five.Shortcuts.twoSpoke
#print axioms Five.Ultra.agrees
#print axioms Five.Ultra.expansion
#print axioms Five.lowerBoundOfExpansion
#print axioms planar_five_lower_bound_ultra
#print axioms planar_five_lower_bound

/-! Audit of the proof dependencies. These commands examine
the compiled declarations. Neither proof imports this audit module. -/
open Lean in
run_cmd do
  let env ← getEnv
  let shared := [``Five.OrderedExpansion.false, ``QueueProof.Stacking.build,
    ``QueueProof.QueueLayout.noRainbow, ``Five.Tree.StableLevels.expansionChainBound,
    ``Five.Shortcuts.noInternalThree, ``Five.Shortcuts.finiteIsolation,
    ``Five.Shortcuts.rich, ``Five.Shortcuts.middleThree, ``Five.Shortcuts.fiveTriangles,
    ``Five.Shortcuts.maximalExists]
  let viaTree := [``Five.konig, ``Five.Tree.project, ``Five.expansion]
  let viaUltra := [``Five.Ultra.agrees, ``Five.Ultra.expansion]
  let extras := [``Five.OrderedExpansion.reverseGroups, ``Five.OrderedExpansion.isolation,
    ``Five.OrderedExpansion.noInternalThree, ``Five.Triangle.separated]
  for (target, required, excluded) in [
      (``planar_five_lower_bound, viaTree, viaUltra),
      (``planar_five_lower_bound_ultra, viaUltra, viaTree)] do
    let (_, s) := ((CollectAxioms.collect target).run env).run {}
    for a in s.axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "{target} uses an unexpected foundational assumption {a}"
    for n in shared ++ required do
      unless s.visited.contains n do throwError "{target} no longer uses {n}"
    for n in extras ++ excluded do
      if s.visited.contains n then throwError "{target} unexpectedly uses {n}"
