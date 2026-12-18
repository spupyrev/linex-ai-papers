import Track180

open Q33 Track180 Classical

/-! Check both conclusions of `thm:main` as closed propositions. -/
private def Target : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    Planar G → Nonempty (TrackLayout G 180)

example : Target := Track180.planar_tracks

-- Expand the vertical path condition to expose adjacency, depth and coverage.
private def QuotientTarget : Prop :=
  ∀ {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G),
    G.Connected → (∀ d, (R.face ^ 3) d = d) →
    G.edgeFinset.card + 2 ≤ Fintype.card V + PhaseC.faceCount R →
    ∀ o : G.Dart, ∃ P : LayeredPartition G Port, P.layer = G.dist o.fst ∧
      (∀ i : Set.range P.part, ∃ L : List V, L ≠ [] ∧ L.Nodup ∧
        L.Chain' (fun u v => G.Adj u v ∧ P.layer u + 1 = P.layer v) ∧
        ∀ v, v ∈ L ↔ P.index v = i) ∧
      Nonempty (TrackLayout P.quotient 60)

example : QuotientTarget := @Track180.vertical_quotient

-- Check the general factor-three lift independently of the disk recursion.
example {V α : Type} {G : SimpleGraph V} {k : ℕ} (P : LayeredPartition G α) :
    Nonempty (TrackLayout P.quotient k) → Nonempty (TrackLayout G (3 * k)) :=
  Nonempty.map P.lift

#print axioms Track180.planar_tracks
#print axioms Track180.triangulated
#print axioms Track180.vertical_quotient
#print axioms Track180.LayeredPartition.lift
#print axioms Track180.Vertical.paths
#print axioms Track180.quotientLayout

#print axioms Track180.Clique.nice
#print axioms Track180.reserve
#print axioms Track180.MapData.Route.contact
#print axioms Track180.MapData.Peel.two_cut
#print axioms Track180.MapData.solve
#print axioms Q33.PhaseC.labelled_step
#print axioms Q33.PhaseC.triangulate

-- Audit all theorems in the imported project modules, including private
-- helpers. Share the set of visited constants across dependency walks.
open Lean in
run_cmd do
  let env ← getEnv
  let mut state : CollectAxioms.State := {}
  let mut count := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless mod.getRoot == `Q33 || mod.getRoot == `Track180 do continue
    for decl in data.constants do
      unless decl.isTheorem do continue
      let (_, s) := ((CollectAxioms.collect decl.name).run env).run state
      for a in s.axioms do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
          throwError "{decl.name} uses an unexpected axiom {a}"
      state := { s with axioms := #[] }
      count := count + 1
  for name in [``Track180.vertical_quotient, ``Track180.planar_tracks] do
    unless state.visited.contains name do
      throwError "The audit missed {name}"
  logInfo m!"Checked axiom dependencies of {count} theorem declarations"
