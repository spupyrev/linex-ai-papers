import Q33.PhaseC.SlotUniqueness
import Q33.PhaseC.AugmentedNeighbors

/-!
# Slots inside a slot

A slot node below a slot `S` of the same component has an address extending
that of `S`, and its ends are ends of `S` or vertices inside `S`
(`slot_desc`).
-/

namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V}

namespace Setup
variable (S : Setup V G)

/-- Subtrees in both directions are equal. -/
theorem sub_antisymm {t N : DTree G} (ht : S.t₀.Sub t) (h₁ : t.Sub N) (h₂ : N.Sub t) : t = N := by
  rcases sub_inv h₁ with e|⟨s, P, d, ch, j, hs, rfl⟩
  · exact e.symm
  · exfalso
    have g := good_sub S.R S.hr0 S.hpar S.o S.g (ht.trans hs)
    have l1 := child_size S.R S.hr0 S.hpar S.o g j
    have l2 : size t.reg ≤ size (ch j).reg :=
      size_sub S.R S.hr0 S.hpar S.o (good_sub S.R S.hr0 S.hpar S.o S.g (ht.trans h₁)) h₂
    have l3 : size s ≤ size t.reg := size_sub S.R S.hr0 S.hpar S.o (good_sub S.R S.hr0 S.hpar S.o S.g ht) hs
    omega

/-- **Slots below a slot.** -/
theorem slot_desc {c₀ B N : DTree G} {p pN : List (Fin 3)} {eL eR eLN eRN : E3} {iL iR iLN iRN : Fin 3}
    (hB : SlotRel S.R S.hr0 S.hpar S.L S.t₀ c₀ B p eL eR iL iR)
    {sB : G.Dart → F2} {PB : Fin 3 → List G.Dart} {dB : G.Dart} {chB : Fin 3 → DTree G}
    (eB : B = .node sB PB dB chB)
    (hN : SlotRel S.R S.hr0 S.hpar S.L S.t₀ c₀ N pN eLN eRN iLN iRN) (hsub : B.Sub N)
    (neN : ∃ e, N.reg e = 1) :
    (∃ q, pN = p ++ q) ∧ (eLN = eL ∨ eLN = eR ∨ ∃ q, eLN = .inr (p ++ q)) ∧
      (eRN = eL ∨ eRN = eR ∨ ∃ q, eRN = .inr (p ++ q)) := by
  have tB := S.slot_node hB
  have neB : ∃ e, B.reg e = 1 := by rw [eB]; rw [eB] at tB; exact (good_sub S.R S.hr0 S.hpar S.o S.g tB).2.1
  -- the case `B = N`
  have same : ∀ {N : DTree G} {pN : List (Fin 3)} {eLN eRN : E3} {iLN iRN : Fin 3},
      SlotRel S.R S.hr0 S.hpar S.L S.t₀ c₀ N pN eLN eRN iLN iRN → N = B →
      (∃ q, pN = p ++ q) ∧ (eLN = eL ∨ eLN = eR ∨ ∃ q, eLN = .inr (p ++ q)) ∧
        (eRN = eL ∨ eRN = eR ∨ ∃ q, eRN = .inr (p ++ q)) := by
    intro N pN eLN eRN iLN iRN h e
    obtain ⟨-, rfl⟩ := S.slot_unique hB h e neB
    subst e
    obtain ⟨-, rfl, rfl, -, -⟩ := slot_det S.R S.hr0 S.hpar hB h
    exact ⟨⟨[], by simp⟩, .inl rfl, .inr (.inl rfl)⟩
  -- `B` is not the component root
  have notroot : ∀ {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G},
      (∀ x ∈ (DTree.node s P d ch).bdry, S.L x.fst = minLev S.L (.node s P d ch)) →
      B.Sub (.node s P d ch) → S.t₀.Sub (.node s P d ch) → (DTree.node s P d ch).Sub B → False := by
    intro s P d ch hroot h1 h2 h3
    have e := S.sub_antisymm h2 h3 h1
    have I := slot_inv S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 hB
    rw [eB] at I
    have tB' : S.t₀.Sub (.node sB PB dB chB) := eB ▸ tB
    have hrs := (good_sub S.R S.hr0 S.hpar S.o S.g tB').2.2.1.1
    have hnr := (slot_types S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 I hrs).2.2
    rw [← eB, ← e] at hnr
    exact hnr hroot
  revert hsub neN
  induction hN with
  | @root s P d ch j hsub' hrs hroot hj =>
    intro hsub neN
    rcases S.sub_child_inv tB hsub' neN hsub with q|q
    · exact same (SlotRel.root j hsub' hrs hroot hj) q.symm
    · exfalso
      obtain ⟨hc, -, -⟩ := slot_root S.R S.hr0 S.hpar hB
      exact notroot hroot q hsub' (slot_sub S.R S.hr0 S.hpar hB)
  | @left c N p₁ eL₁ eR₁ iL₁ iR₁ s P d ch h₁ hN₁ hrs ih =>
    subst hN₁
    intro hsub neN
    have t₁ := S.slot_node h₁
    have ne₁ : ∃ e, (DTree.node s P d ch).reg e = 1 := by
      obtain ⟨e, he⟩ := neN
      exact ⟨e, child_reg_sub S.R S.hr0 S.hpar S.o (good_sub S.R S.hr0 S.hpar S.o S.g t₁) _ e he⟩
    rcases S.sub_child_inv tB t₁ neN hsub with q|q
    · exact same (SlotRel.left h₁ rfl hrs) q.symm
    · obtain ⟨⟨q₁, hq₁⟩, l1, r1⟩ := ih hB same q ne₁
      subst hq₁
      refine ⟨⟨q₁ ++ _, by rw [List.append_assoc]⟩, l1, ?_⟩
      split_ifs
      · exact .inr (.inr ⟨q₁, rfl⟩)
      · exact l1
  | @right c N p₁ eL₁ eR₁ iL₁ iR₁ s P d ch h₁ hN₁ hrs ih =>
    subst hN₁
    intro hsub neN
    have t₁ := S.slot_node h₁
    have ne₁ : ∃ e, (DTree.node s P d ch).reg e = 1 := by
      obtain ⟨e, he⟩ := neN
      exact ⟨e, child_reg_sub S.R S.hr0 S.hpar S.o (good_sub S.R S.hr0 S.hpar S.o S.g t₁) _ e he⟩
    rcases S.sub_child_inv tB t₁ neN hsub with q|q
    · exact same (SlotRel.right h₁ rfl hrs) q.symm
    · obtain ⟨⟨q₁, hq₁⟩, l1, r1⟩ := ih hB same q ne₁
      subst hq₁
      refine ⟨⟨q₁ ++ _, by rw [List.append_assoc]⟩, ?_, r1⟩
      split_ifs
      · exact .inr (.inr ⟨q₁, rfl⟩)
      · exact r1
  | @top c N p₁ eL₁ eR₁ iL₁ iR₁ s P d ch h₁ hN₁ hrs hreal hnf hc ih =>
    subst hN₁
    intro hsub neN
    have t₁ := S.slot_node h₁
    have ne₁ : ∃ e, (DTree.node s P d ch).reg e = 1 := by
      obtain ⟨e, he⟩ := neN
      exact ⟨e, child_reg_sub S.R S.hr0 S.hpar S.o (good_sub S.R S.hr0 S.hpar S.o S.g t₁) _ e he⟩
    rcases S.sub_child_inv tB t₁ neN hsub with q|q
    · exact same (SlotRel.top h₁ rfl hrs hreal hnf hc) q.symm
    · obtain ⟨⟨q₁, hq₁⟩, -, -⟩ := ih hB same q ne₁
      subst hq₁
      exact ⟨⟨q₁ ++ [1], by rw [List.append_assoc]⟩, .inr (.inr ⟨q₁, rfl⟩), .inr (.inr ⟨q₁, rfl⟩)⟩

end Setup
end Q33.PhaseC
