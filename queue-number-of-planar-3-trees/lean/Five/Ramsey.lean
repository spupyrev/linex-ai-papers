import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort

/-! ## Ramsey for pairs, finite colours (lem:chain-bound, lines 567–574)

First make the colour of each pair depend only on its earlier point,
then pigeonhole these colours. We only evaluate c on increasing pairs.
-/
namespace Five.Ramsey
open Finset
variable {α C : Type} [LinearOrder α] [Fintype C] [Nonempty C]

/-- Lines 567–574. A sufficient size for a sequence with constant rows. -/
def rows : ℕ → ℕ → ℕ
  | _,0 => 0
  | q,t+1 => q * rows q t + 1

theorem constantRows (c : α → α → C) (t : ℕ) (s : Finset α)
    (size : rows (Fintype.card C) t ≤ s.card) :
    ∃ (f : Fin t → α) (d : Fin t → C), StrictMono f ∧
      (∀ i, f i ∈ s) ∧ ∀ i j, i < j → c (f i) (f j) = d i := by
  classical
  induction t generalizing s with
  | zero =>
    exact ⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ t ih =>
    rw [rows] at size
    have non : s.Nonempty := card_pos.mp (by omega)
    let a := s.min' non
    have ma : a ∈ s := min'_mem _ _
    obtain ⟨z,_,hz⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
      (s := s.erase a) (t := univ) (f := c a) (n := rows (Fintype.card C) t)
      (fun _ _ => mem_univ _) univ_nonempty (by rw [card_univ,card_erase_of_mem ma]; omega)
    obtain ⟨f,d,m,u,h⟩ := ih _ hz
    have p (i) := mem_filter.mp (u i)
    have inS (i) := (mem_erase.mp (p i).1).2
    refine ⟨Fin.cons a f,Fin.cons z d,?_,?_,?_⟩
    · intro i j l
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp at l ⊢
      · rename_i k
        exact lt_of_le_of_ne (s.min'_le _ (inS k)) (mem_erase.mp (p k).1).1.symm
      exact m l
    · intro i
      cases i using Fin.cases <;> simp only [Fin.cons_zero,Fin.cons_succ]
      · exact ma
      exact inS _
    · intro i j l
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp at l ⊢
      · exact (p _).2
      exact h _ _ l

/-- Lines 567–574. A finite ordered homogeneous subsequence for any
finite palette, with a bound independent of the input colouring. -/
theorem pairs (c : α → α → C) (r : ℕ) (s : Finset α)
    (size : rows (Fintype.card C) (Fintype.card C * r) ≤ s.card) :
    ∃ (f : Fin r → α) (z : C), StrictMono f ∧ (∀ i, f i ∈ s) ∧
      ∀ i j, i < j → c (f i) (f j) = z := by
  classical
  obtain ⟨f,d,m,u,h⟩ := constantRows c _ s size
  obtain ⟨z,hz⟩ := Fintype.exists_le_card_fiber_of_mul_le_card d
    (n := r) (by rw [Fintype.card_fin])
  let t := univ.filter (fun i => d i = z)
  let g := t.orderEmbOfCardLe hz
  refine ⟨f ∘ g,z,m.comp g.strictMono,fun _ => u _,?_⟩
  intro i j l
  exact (h _ _ (g.strictMono l)).trans (mem_filter.mp (t.orderEmbOfCardLe_mem hz i)).2

end Five.Ramsey

namespace Five
variable {α β : Type} {S : Set α} {T : Set β}

/-- Lines 734–735. Infinite pigeonhole with a finite set of possible values. -/
theorem infiniteFibre (s : S.Infinite) (t : T.Finite) (f : α → β) (maps : ∀ i ∈ S, f i ∈ T) :
    ∃ b ∈ T, {i | i ∈ S ∧ f i = b}.Infinite := by
  by_contra! h
  simp only [Set.not_infinite] at h
  apply s
  apply (t.biUnion (t := fun b => {i | i ∈ S ∧ f i = b}) h).subset
  exact fun i hi => Set.mem_iUnion₂.mpr ⟨f i,maps i hi,hi,rfl⟩

end Five
