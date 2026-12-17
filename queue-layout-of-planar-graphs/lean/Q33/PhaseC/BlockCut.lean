import Q33.PhaseC.BlockSector

/-!
# Starting a walk inside a block (`lem:multi-p3t`)

Choose a block whose lower incidences precede its upper incidences. Move
the preceding blocks and the lower part of the chosen block to the end.
Incidences to one child are in one block and have the same class, so this
cut preserves their order. Darts missing from both intervals still take
part in the shifted walk and in the sector test.
-/

namespace Q33.PhaseC.Setup.Creator
open SimpleGraph Classical PhaseB
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Setup V G} {u : S.T} (N : S.Creator u)

/-- Darts relevant to the interval separation. -/
def Active (S : Setup V G) (u : S.T) (e : G.Dart) : Prop :=
  S.tri e.fst = u ∧ (S.IsT e.fst e.snd ∨ S.IsM e.fst e.snd)

/-- Darts to be moved past the end of the walk. -/
def Front (j : Fin 3) (e : G.Dart) : Prop :=
  N.block e < j ∨ (N.block e = j ∧ S.IsM e.fst e.snd)

def Rotated (j : Fin 3) (e f : G.Dart) : Prop :=
  (¬ N.Front j e ∧ N.Front j f) ∨ ((N.Front j e ↔ N.Front j f) ∧ N.raw e < N.raw f)

/-- The lower part of the pivot block comes first in the uncut order. -/
def Pivot (j : Fin 3) : Prop :=
  ∀ e f, S.tri e.fst = u → S.tri f.fst = u → N.block e = j → N.block f = j →
    S.IsM e.fst e.snd → S.IsT f.fst f.snd → N.raw e < N.raw f

theorem front_lt {j : Fin 3} (pivot : N.Pivot j) {e f : G.Dart}
    (ae : Active S u e) (af : Active S u f) (fe : N.Front j e) (nf : ¬ N.Front j f) :
    N.index e < N.index f := by
  have ge : j ≤ N.block f := le_of_not_gt (fun h => nf (.inl h))
  have le : N.block e ≤ j := fe.elim le_of_lt (fun h => h.1.le)
  rw [N.index_lt_iff ae.1 af.1]
  rcases (le.trans ge).eq_or_lt with eq|lt
  · have e₁ := le_antisymm le (ge.trans_eq eq.symm)
    have e₂ := eq.symm.trans e₁
    exact pivot _ _ ae.1 af.1 e₁ e₂ ((fe.resolve_left e₁.not_lt).2)
      (af.2.resolve_right (fun m => nf (.inr ⟨e₂, m⟩)))
  · exact Prod.Lex.left _ _ lt

/-- A shift implementing the comparisons on all relevant darts. -/
def Realizes (j : Fin 3) (st : ℕ) : Prop :=
  st < N.keys.card ∧ ∀ e f, Active S u e → Active S u f →
    (N.shifted st e < N.shifted st f ↔ N.Rotated j e f)

theorem realize {j : Fin 3} (p : N.Pivot j) : ∃ st, N.Realizes j st := by
  by_cases h : ∃ n, ∃ e, Active S u e ∧ ¬ N.Front j e ∧ N.index e = n
  · obtain ⟨x, ax, nx, ex⟩ := Nat.find_spec h
    have bound := N.index_lt ax.1
    have spec (e) (ae : Active S u e) : N.index e < Nat.find h ↔ N.Front j e := by
      constructor
      · intro l
        by_contra no
        exact (not_lt.mpr (Nat.find_min' h ⟨e, ae, no, rfl⟩)) l
      · intro f
        exact (N.front_lt p ae ax f nx).trans_eq ex
    have b : Nat.find h < N.keys.card := ex ▸ bound
    refine ⟨Nat.find h, b, ?_⟩
    intro e f ae af
    rw [N.shift_order b ae.1 af.1, ← not_lt, spec e ae, spec f af]
    rfl
  · have all (e) (ae : Active S u e) : N.Front j e := by
      by_contra no
      exact h ⟨_, e, ae, no, rfl⟩
    refine ⟨0, N.card_pos, ?_⟩
    intro e f ae af
    rw [N.shift_order N.card_pos ae.1 af.1]
    simp [Rotated, all e ae, all f af]

theorem active_high {e : G.Dart} (ta : S.tri e.fst = u) (h : S.tlev u < S.L e.snd) :
    Active S u e := by
  have n : S.tri e.fst ≠ S.tri e.snd := by
    intro eq
    have l := S.tlev_tri e.snd
    rw [← eq, ta] at l
    omega
  have la : S.L e.fst = S.tlev u := by rw [← S.tlev_tri, ta]
  have l : S.L e.snd = S.L e.fst + 1 := by have := (S.adj_lev e.adj n).2; omega
  refine ⟨ta, ?_⟩
  have cls : 2 ≤ (S.tcls (S.tri e.fst) (S.tri e.snd)).val := by
    rw [S.tcls_bind n l]
    simp [bcls]
  rcases cls.eq_or_lt with eq|lt
  · exact .inl (.inr ⟨l, eq.symm⟩)
  · exact .inr (.inr ⟨l, lt⟩)

theorem same_front {e f : G.Dart} (j : Fin 3) (te : S.tri e.fst = u) (tf : S.tri f.fst = u)
    (le : S.tlev u < S.L e.snd) (same : (S.vtx e.snd).1 = (S.vtx f.snd).1) :
    N.Front j e ↔ N.Front j f := by
  have lf : S.tlev u < S.L f.snd := by rw [S.vtx_lev, ← same, ← S.vtx_lev]; exact le
  have hi {x : G.Dart} (tx : S.tri x.fst = u) (lx : S.tlev u < S.L x.snd) :
      S.IsM x.fst x.snd ↔ 3 ≤ 2 + (S.role (S.vtx x.fst) (S.vtx x.snd).1).val := by
    have ne : S.tri x.fst ≠ S.tri x.snd := fun eq =>
      lx.ne (by rw [← S.tlev_tri, ← eq, tx])
    have l : S.L x.snd = S.L x.fst + 1 := by
      have := (S.adj_lev x.adj ne).2
      rw [← tx, S.tlev_tri] at lx
      omega
    unfold IsM
    rw [S.tcls_bind ne l]
    simp [l, bcls]
  unfold Front
  rw [N.binding_block te tf le same, hi te le, hi tf lf, same, S.vtx_tri (S.tri_eq (te.trans tf.symm))]

theorem realized_sector {j : Fin 3} {st : ℕ} (r : N.Realizes j st) : N.Sector st := by
  apply N.sector st r.1
  intro e f te tf le same
  have lf : S.tlev u < S.L f.snd := by rw [S.vtx_lev, ← same, ← S.vtx_lev]; exact le
  have ae := active_high te le
  have af := active_high tf lf
  have eq := N.same_front j te tf le same
  have h := (r.2 e f ae af)
  rw [N.shift_order r.1 te tf, Rotated] at h
  have ord := N.index_lt_iff te tf
  by_cases a : N.Front j e
  · simp only [a, eq.mp a, not_true_eq_false, false_and, true_iff, true_and, false_or, ← ord] at h
    omega
  · have b := mt eq.mpr a
    simp only [a, b, not_false_eq_true, true_and, false_or, iff_self, ← ord] at h
    omega

end Q33.PhaseC.Setup.Creator
