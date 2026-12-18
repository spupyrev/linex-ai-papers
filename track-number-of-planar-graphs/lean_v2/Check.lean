import Track180

open Planar Track180 Classical

/-! Check `thm:upper` and `cor:planar` as a closed proposition. -/
private def Target : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (KTree G 2 → Nonempty (TrackLayout G 12)) ∧
    (KTree G 3 → Nonempty (TrackLayout G 96)) ∧
    (PlanarThreeTree G → Nonempty (TrackLayout G 20)) ∧
    (IsPlanar G → Nonempty (TrackLayout G 180))

example : Target := @Track180.upper_bounds

-- Check the recurrence after Theorem 1 and the first three applications.
example : ∀ {V : Type} [Fintype V] {G : SimpleGraph V} {k : ℕ},
    0 < k → KTree G k → ∃ L : TrackLayout G (bounds k).1, CliqueClasses L (bounds k).2 :=
  @Track180.ktree_tracks

example {V : Type} [Fintype V] {G : SimpleGraph V} (h : KTree G 2) :
    ∃ L : TrackLayout G 12, CliqueClasses L 6 := two_classes h

example {V : Type} [Fintype V] {G : SimpleGraph V} (h : KTree G 3) :
    ∃ L : TrackLayout G 96, CliqueClasses L 42 := ktree_tracks (by decide) h

example {V : Type} [Fintype V] {G : SimpleGraph V} (h : KTree G 4) :
    Nonempty (TrackLayout G 4224) := four_tracks h

-- Check the quotient bound independently of the lift (`lem:lift`).
private def QuotientTarget : Prop :=
  ∀ {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G),
    G.Connected → (∀ d, (R.face ^ 3) d = d) →
    G.edgeFinset.card + 2 ≤ Fintype.card V + Planar.faceCount R →
    ∀ o : G.Dart, ∃ P : LayeredPartition G (Site × Fin 3),
      P.layer = G.dist o.fst ∧ Nonempty (TrackLayout P.bags 20)

example : QuotientTarget := @Track180.tripod_quotient

example {V α : Type} {G : SimpleGraph V} {k l : ℕ}
    (P : LayeredPartition G (α × Fin l)) :
    Nonempty (TrackLayout P.bags k) → Nonempty (TrackLayout G (3 * (l * k))) :=
  Nonempty.map P.liftWidth

-- The initial triangle and a single insertion give K₄.
example : PlanarThreeTree (⊤ : SimpleGraph (Fin 4)) := by
  let f : Face (Fin 4) := ![0,1,2]
  have inj : Function.Injective f := by unfold Function.Injective; decide
  have start := Stacking.triangle (G := ⊤) f inj
    (fun _ _ h => inj.ne h)
  have miss : ∀ i, f i ≠ 3 := by decide
  have full : ∀ u, u = 3 ∨ ∃ i, f i = u := by decide
  letI : DecidableEq (Fin 4) := fun x y => Classical.propDecidable (x = y)
  have step := start.stack f (Set.mem_singleton _) 3 (by simpa using miss) (by
    intro u hu
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    exact iff_of_true (show (3 : Fin 4) ≠ f i from (miss i).symm) ⟨i,rfl⟩)
  rw [show insert 3 (Finset.univ.image f) = Finset.univ by ext u; simpa using full u] at step
  exact ⟨_,step⟩

-- The complete graph on k+1 vertices also has a k-tree construction.
example (k : ℕ) : KTree (⊤ : SimpleGraph (Fin (k+1))) k := by
  refine ⟨by simp,?_⟩
  suffices ∀ s : Finset (Fin (k+1)), KTreeOn ⊤ k s from this _
  intro s
  induction s using Finset.induction_on with
  | empty => exact .empty
  | @insert v s hv ih =>
    have small : s.card ≤ k := by
      have := Finset.card_le_univ (insert v s)
      rw [Finset.card_insert_of_not_mem hv,Fintype.card_fin] at this
      omega
    convert ih.add v hv s (Finset.Subset.refl _) (min_eq_right small).symm
      (fun _ _ _ _ ne => ne) (fun u hu => iff_of_true
        (show v ≠ u by rintro rfl; contradiction) hu) using 1
    ext; simp

#print axioms Track180.upper_bounds
#print axioms Track180.two_tracks
#print axioms Track180.three_tracks
#print axioms Track180.planar_three_tracks
#print axioms Track180.planar_tracks

#print axioms Track180.ktree_tracks
#print axioms Track180.four_tracks
#print axioms Track180.Words.Edge.mono
#print axioms Track180.Board.joint_nice
#print axioms Track180.KTreeOn.embed
#print axioms Track180.Stacking.place

#print axioms Track180.tripod_quotient
#print axioms Track180.LayeredPartition.liftWidth

-- Audit all theorems in the imported project modules, including private
-- helpers. Share the set of visited constants across dependency walks.
open Lean in
run_cmd do
  let env ← getEnv
  let mut state : CollectAxioms.State := {}
  let mut count := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless mod.getRoot == `Planar || mod.getRoot == `Track180 do continue
    for decl in data.constants do
      unless decl.isTheorem do continue
      let (_, s) := ((CollectAxioms.collect decl.name).run env).run state
      for a in s.axioms do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
          throwError "{decl.name} uses an unexpected axiom {a}"
      state := { s with axioms := #[] }
      count := count + 1
  for name in [``Track180.upper_bounds, ``Track180.two_tracks, ``Track180.three_tracks,
               ``Track180.planar_three_tracks, ``Track180.planar_tracks, ``Track180.ktree_tracks,
               ``Track180.four_tracks, ``Track180.tripod_quotient] do
    unless state.visited.contains name do
      throwError "The audit missed {name}"
  logInfo m!"Checked axiom dependencies of {count} theorem declarations"
