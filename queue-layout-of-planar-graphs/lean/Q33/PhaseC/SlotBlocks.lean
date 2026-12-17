import Q33.PhaseC.FaceItems

/-!
# Identifying the three blocks of a slot (`lem:multi-p3t`)
-/
namespace Q33.PhaseC.Setup.Creator
open SimpleGraph Classical P3T PhaseB
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Setup V G} {u : S.T} (N : S.Creator u)

def Cycle (b : Fin 3) : Prop :=
  N.kind b = 0 ∧ ((N.kind (b+1) = 2 ∧ N.kind (b+2) = 3) ∨
    (N.kind (b+1) = 1 ∧ N.kind (b+2) = 2))

theorem cycle_inj {b : Fin 3} (cy : N.Cycle b) : Function.Injective N.kind := by
  intro i j
  rcases fin3_cases i b with hi|hi|hi <;>
    rcases fin3_cases j b with hj|hj|hj <;> rw [hi,hj] <;> try exact fun _ => rfl
  all_goals
    rcases cy with ⟨a,⟨x,y⟩|⟨x,y⟩⟩ <;> simp only [a,x,y] <;> intro bad <;> exact absurd bad (by decide)

theorem pick_kind {b j : Fin 3} (cy : N.Cycle b) {t : Fin 4} (ht : N.kind j = t) :
    pick S.L (minLev S.L N.node) N.ch t = j :=
  pick_of (fun _ => ⟨fun h => N.cycle_inj cy (h.trans ht.symm), fun e => e.symm ▸ ht⟩)

variable {c : DTree G} {p : List (Fin 3)} {l r : E3} {i k b j : Fin 3}
    (h : SlotRel S.R S.hr0 S.hpar S.L S.t₀ c N.node p l r i k) (cy : N.Cycle b)
include h cy

theorem left_block (hj : N.kind j = 0) {e : G.Dart} (te : S.tri e.fst = u) (be : N.block e = j) :
    SlotRel S.R S.hr0 S.hpar S.L S.t₀ c (N.ch j) (p ++ [0]) l (.inr p) 1 2 := by
  have hs := SlotRel.left h rfl N.hrs
  have ne := N.block_seg te
  rw [be] at ne
  rw [N.pick_kind cy hj] at hs
  simp only [N.real, true_and, ne_eq, ne, if_false, not_false_eq_true, if_true] at hs
  exact hs

theorem right_block (hj : N.kind j = 2) {e : G.Dart} (te : S.tri e.fst = u) (be : N.block e = j) :
    SlotRel S.R S.hr0 S.hpar S.L S.t₀ c (N.ch j) (p ++ [2]) (.inr p) r 2 0 := by
  have hs := SlotRel.right h rfl N.hrs
  have ne := N.block_seg te
  rw [be] at ne
  rw [N.pick_kind cy hj] at hs
  simp only [N.real, true_and, ne_eq, ne, if_false, not_false_eq_true, if_true] at hs
  exact hs

theorem top_block (hj : N.kind j = 1) {e : G.Dart} (te : S.tri e.fst = u) (be : N.block e = j) :
    SlotRel S.R S.hr0 S.hpar S.L S.t₀ c (N.ch j) (p ++ [1]) (.inr p) (.inr p) 2 2 := by
  have no : ¬ ∃ z, N.kind z = 3 := by
    rintro ⟨z,hz⟩
    have alt (v : Fin 3) : N.kind v = N.kind b ∨ N.kind v = N.kind (b+1) ∨ N.kind v = N.kind (b+2) :=
      (fin3_cases v b).imp (congrArg _) (Or.imp (congrArg _) (congrArg _))
    have x := alt j; have y := alt z
    rcases cy with ⟨a,⟨d,f⟩|⟨d,f⟩⟩ <;> rw [a,d,f] at x y <;> omega
  have ne := N.block_seg te
  rw [be] at ne
  have hs := SlotRel.top h rfl N.hrs N.real no (by rw [N.pick_kind cy hj]; exact ne)
  rw [N.pick_kind cy hj] at hs
  exact hs

theorem top_upper (hj : N.kind j = 1) {e : G.Dart} (te : S.tri e.fst = u) (be : N.block e = j) :
    ¬ S.IsM e.fst e.snd :=
  N.slot_up (N.top_block h cy hj te be) (.inr (.inl hj)) (.inr (.inr ⟨rfl,rfl⟩))
    te be (N.slot_address h te)

theorem left_upper (hj : N.kind j = 0) (high : S.tracks c r + 2 = S.tracks c l)
    {e : G.Dart} (te : S.tri e.fst = u) (be : N.block e = j) : ¬ S.IsM e.fst e.snd := by
  have ht : S.tracks c (.inr p) = apex (S.tracks c l) (S.tracks c r) := S.slot_apex_hgt h rfl N.hrs
  have lt : S.tracks c (.inr p) < S.tracks c l := by rw [ht]; unfold apex; split_ifs <;> omega
  exact N.slot_up (N.left_block h cy hj te be) (.inl hj)
    (.inl ⟨rfl,fun eq => lt.ne (congrArg (S.tracks c) eq.symm),lt⟩) te be (N.slot_address h te)

theorem right_upper (hj : N.kind j = 2) (high : S.tracks c l + 2 = S.tracks c r)
    {e : G.Dart} (te : S.tri e.fst = u) (be : N.block e = j) : ¬ S.IsM e.fst e.snd := by
  have ht : S.tracks c (.inr p) = apex (S.tracks c l) (S.tracks c r) := S.slot_apex_hgt h rfl N.hrs
  have lt : S.tracks c (.inr p) < S.tracks c r := by rw [ht]; unfold apex; split_ifs; omega
  exact N.slot_up (N.right_block h cy hj te be) (.inr (.inr rfl))
    (.inr (.inl ⟨rfl,fun eq => lt.ne (congrArg (S.tracks c) eq),lt⟩)) te be (N.slot_address h te)

omit cy in
theorem cycle_cases :
    ∃ b, N.Cycle b ∧ (N.kind (b+1) = 2 ∧ N.kind (b+2) = 3 ∨
      l = r ∧ N.kind (b+1) = 1 ∧ N.kind (b+2) = 2) := by
  by_cases eq : l = r
  · obtain ⟨b,a,g⟩ := S.slot_blocks h rfl
    exact ⟨b,⟨a,g⟩,g.imp_right (fun z => ⟨eq,z⟩)⟩
  have ik : i ≠ k := by
    rintro rfl
    obtain ⟨_,_,_,nl,_,_,al,ar,_⟩ :=
      slot_inv S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 h
    obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ nl
    have m := List.mem_map_of_mem (f := fun d : G.Dart => d.fst) hz
    exact eq (atE_unique S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 (al _ m).2 (ar _ m).2).2
  obtain ⟨b,a,g⟩ := S.stack_blocks h ik rfl
  exact ⟨b,⟨a,.inl g⟩,.inl g⟩

end Q33.PhaseC.Setup.Creator
