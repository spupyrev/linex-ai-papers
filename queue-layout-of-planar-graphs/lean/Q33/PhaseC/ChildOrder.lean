import Q33.PhaseC.Rotation
import Q33.P3T.Merge

/-!
# The common order of child components (`sec:new-assignment`)

The owner is the parent component and the ordered triple of its corners.
Its Boolean flag records a proof obligation for the augmented triangle,
so the flag plays no part in identifying a tie. Merge the three local
sequences independently for each owner, then use the resulting priorities
in the breadth-first order. All three binding queues use that one order.
-/

namespace Q33.PhaseC.Setup
open SimpleGraph Classical P3T
variable {V : Type} [Fintype V] {G : SimpleGraph V} (S : Setup V G)

/-- The key shared by children with one owner. -/
noncomputable def ownerKey (k : S.K) : Option (S.K × E3 × E3 × E3) :=
  (S.cpar k).map fun p => (p.1, p.2.1)

/-- The three first-edge lists, indexed by the role of the parent endpoint
in the owner. The positions of absent entries are irrelevant. -/
structure Lists where
  present : Fin 3 → S.K → Prop
  idx : Fin 3 → S.K → ℕ
  common : ∀ k, present 1 k → present 2 k → present 0 k
  agree : ∀ i x y, S.ownerKey x = S.ownerKey y →
    present 0 x → present 0 y → present i x → present i y →
    idx i x < idx i y → idx 0 x < idx 0 y

variable {S} (L : S.Lists)

/-- Within each owner, the rank respects every local list. -/
def Lists.Preserves (r : S.K → ℕ) : Prop :=
  ∀ i x y, S.ownerKey x = S.ownerKey y → L.present i x → L.present i y →
    L.idx i x < L.idx i y → r x < r y

/-- Merge each owner's three lists (`sec:new-assignment`). This also
rules out every directed cycle, since priorities strictly increase. -/
theorem Lists.merge : ∃ r, L.Preserves r := by
  let A (k : S.K) (i : Fin 3) (x : S.K) := S.ownerKey x = S.ownerKey k ∧ L.present i x
  have compat (k : S.K) (i : Fin 3) : Agrees (A k 0) (A k i) (L.idx 0) (L.idx i) :=
    fun x y bx by' ix iy => L.agree i x y (bx.1.trans by'.1.symm) bx.2 by'.2 ix.2 iy.2
  have localOrder (k : S.K) : ∃ r, ∀ i, Respects (A k i) (L.idx i) r := by
    obtain ⟨r, b, m, t⟩ := merge_three (A k 0) (A k 1) (A k 2)
      (L.idx 0) (L.idx 1) (L.idx 2) (compat k 1) (compat k 2)
      (fun x mx tx => ⟨mx.1, L.common x mx.2 tx.2⟩)
    exact ⟨r, fun i => by fin_cases i <;> assumption⟩
  -- Use one representative per owner, independent of the child.
  let repr (f : Option (S.K × E3 × E3 × E3)) := if h : ∃ k, S.ownerKey k = f then
    Classical.choose h else none
  have spec (x : S.K) : S.ownerKey (repr (S.ownerKey x)) = S.ownerKey x := by
    have hx : ∃ k, S.ownerKey k = S.ownerKey x := ⟨x, rfl⟩
    unfold repr
    rw [dif_pos hx]
    exact Classical.choose_spec hx
  choose r hr using localOrder
  refine ⟨fun k => r (repr (S.ownerKey k)) k, ?_⟩
  intro i x y eq hx hy lt
  beta_reduce
  rw [eq]
  exact hr _ i ⟨eq.trans (spec y).symm, hx⟩ ⟨(spec y).symm, hy⟩ lt

/-- Priorities resolve ties between children of any one owner. -/
theorem rank_owner (S : Setup V G) (r : S.K → ℕ) {x y : S.K}
    (eq : S.ownerKey x = S.ownerKey y) (l : r x < r y) :
    (S.reorder r).tower.rank x < (S.reorder r).tower.rank y := by
  have ne : x ≠ y := fun e => (lt_irrefl _ (e ▸ l : r y < r y))
  unfold ownerKey at eq
  cases x with
  | none =>
    cases y with
    | none => exact (ne rfl).elim
    | some y => simp only [cpar] at eq; split_ifs at eq <;> simp at eq
  | some x =>
    cases y with
    | none => simp only [cpar] at eq; split_ifs at eq <;> simp at eq
    | some y =>
      obtain ⟨p, f, hp⟩ : ∃ p f, S.cpar (some x) = some (p, f) := by
        simp only [cpar]; split_ifs <;> exact ⟨_, _, rfl⟩
      obtain ⟨q, g, hq⟩ : ∃ q g, S.cpar (some y) = some (q, g) := by
        simp only [cpar]; split_ifs <;> exact ⟨_, _, rfl⟩
      rw [hp, hq] at eq
      change some (p, f.1) = some (q, g.1) at eq
      simp only [Option.some.injEq, Prod.mk.injEq] at eq
      obtain ⟨rfl, e⟩ := eq
      apply (S.reorder r).rank_priority hp hq e
      rw [S.reorder_priority r x, S.reorder_priority r y]
      exact l

/-- The global component ranks realize the merged comparisons. -/
theorem Lists.globalOrder : ∃ r : S.K → ℕ, ∀ i x y, S.ownerKey x = S.ownerKey y →
    L.present i x → L.present i y → L.idx i x < L.idx i y →
    (S.reorder r).tower.rank x < (S.reorder r).tower.rank y := by
  obtain ⟨r, hr⟩ := L.merge
  refine ⟨r, ?_⟩
  intro i x y eq hx hy lt
  have l := hr i x y eq hx hy lt
  exact S.rank_owner r eq l

end Q33.PhaseC.Setup
