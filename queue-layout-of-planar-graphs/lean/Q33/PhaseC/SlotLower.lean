import Q33.PhaseC.SlotUpper

/-!
# The lower neighbours of a slot apex (`lem:multi-p3t`)

In reverse order the possible neighbours are the root of the left
subtree, the left end, the right end and the root of the right subtree.
Repeated ends occupy one position.
-/
namespace Q33.PhaseC.Setup.Creator
open SimpleGraph Classical P3T PhaseB
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Setup V G} {u : S.T} (N : S.Creator u)
    {c : DTree G} {p : List (Fin 3)} {l r : E3} {i k b : Fin 3}

def lowerIndex (p : List (Fin 3)) (l r x : E3) : ℕ :=
  if x = l then 1 else if x = r then 2 else if x = .inr (p ++ [0]) then 0 else 3

def Lower (H : E3 → ℕ) (p : List (Fin 3)) (l r x : E3) (t : Fin 4) : Prop :=
  (x = l ∧ (t = 0 ∨ t = 3)) ∨ (x = r ∧ (t = 2 ∨ t = 3)) ∨
  (x = .inr (p ++ [0]) ∧ t = 0 ∧ H l < H x) ∨
  (x = .inr (p ++ [2]) ∧ t = 2 ∧ H r < H x)

variable (h : SlotRel S.R S.hr0 S.hpar S.L S.t₀ c N.node p l r i k)
    (cy : N.Cycle b)
include h

theorem lower_root {B : DTree G} {q : List (Fin 3)} {x y : E3} {i' k' : Fin 3}
    (rel : SlotRel S.R S.hr0 S.hpar S.L S.t₀ c B q x y i' k') (xy : x ≠ y)
    (endpt : x = .inr p ∨ y = .inr p)
    {e : G.Dart} (a : Neighbor S u e) (m : Mark S .mb e)
    {q' : List (Fin 3)} (addr : Addr S e = .inr (q ++ q')) :
    Addr S e = .inr q ∧ S.tracks c (Addr S e) = apex (S.tracks c x) (S.tracks c y) := by
  obtain ⟨_,v⟩ := S.vtx_atE (N.slot_address h a.1)
  have edge := (S.level_model e.adj (a.1.trans_ne a.2.1.symm) (neighbor_level a).symm).2
  have low : S.tracks c (Addr S e) < S.tracks c (.inr p) :=
    (show S.tracks c (Addr S e) < apex (S.tracks c l) (S.tracks c r) from N.nbr_side h a .mb m).trans_eq
      (S.slot_apex_hgt h rfl N.hrs).symm
  rw [v,show (S.vtx e.snd).2 = _ from addr] at edge
  rw [addr] at low ⊢
  have nbr := slot_nbr_aug S.R S.hr0 S.hpar rel xy (q := q')
  have nil : q' = [] := by
    rcases endpt with rfl|rfl
    · exact (nbr.2 edge).resolve_right fun ⟨_,_,lt⟩ => lt_asymm lt low
    · exact (nbr.1 edge).resolve_right fun ⟨_,_,lt⟩ => lt_asymm lt low
  subst q'
  constructor
  · rw [List.append_nil]
  · exact (slot_hgt S.R S.hr0 S.hpar rel []).trans
      (GT.aug_own (toGT S.R S.hr0 S.hpar S.L B) _ _).2.2

include cy in
theorem lower_cases {e : G.Dart} (a : Neighbor S u e) (m : Mark S .mb e) :
    Lower (S.tracks c) p l r (Addr S e) (N.kind (N.block e)) := by
  rcases N.nbr_cases h cy a with t|t|⟨z,q,hz,eq⟩
  · exact .inl t
  · exact .inr (.inl t)
  have out := slot_ends_out S.R S.hr0 S.hpar h
  have low : S.tracks c (Addr S e) < S.tracks c (.inr p) :=
    (show S.tracks c (Addr S e) < apex (S.tracks c l) (S.tracks c r) from N.nbr_side h a .mb m).trans_eq
      (S.slot_apex_hgt h rfl N.hrs).symm
  fin_cases z
  · have t : N.kind (N.block e) = 0 := Fin.ext hz
    have rel := N.left_block h cy t a.1 rfl
    have ne : l ≠ .inr p := by simpa using out.1 []
    obtain ⟨addr,lev⟩ := N.lower_root h rel ne (.inr rfl) a m (q' := q) (by simpa using eq)
    refine .inr (.inr (.inl ⟨addr,t,?_⟩))
    unfold apex at lev; split_ifs at lev <;> omega
  · exact (N.top_upper h cy (Fin.ext hz) a.1 rfl m).elim
  · have t : N.kind (N.block e) = 2 := Fin.ext hz
    have rel := N.right_block h cy t a.1 rfl
    have ne : r ≠ .inr p := by simpa using out.2 []
    obtain ⟨addr,lev⟩ := N.lower_root h rel ne.symm (.inl rfl) a m (q' := q) (by simpa using eq)
    refine .inr (.inr (.inr ⟨addr,t,?_⟩))
    unfold apex at lev; split_ifs at lev <;> omega

omit h in
theorem lower_left {H : E3 → ℕ} {x : E3} (lo : Lower H p l r x 0) :
    x = l ∨ x = .inr (p ++ [0]) := by
  rcases lo with ⟨e,-⟩|⟨_,bad⟩|⟨e,-⟩|⟨_,bad,-⟩
  · exact .inl e
  · exact absurd bad (by decide)
  · exact .inr e
  · exact absurd bad (by decide)

omit h in
theorem lower_right {H : E3 → ℕ} {x : E3} (lo : Lower H p l r x 2) :
    x = r ∨ x = .inr (p ++ [2]) := by
  rcases lo with ⟨_,bad⟩|⟨e,-⟩|⟨_,bad,-⟩|⟨e,-⟩
  · exact absurd bad (by decide)
  · exact .inl e
  · exact absurd bad (by decide)
  · exact .inr e

theorem lower_sorted {x y : E3} {s t : Fin 4}
    (a : Lower (S.tracks c) p l r x s) (d : Lower (S.tracks c) p l r y t)
    (lt : lowerIndex p l r x < lowerIndex p l r y)
    (eq : S.tracks c x = S.tracks c y) : bef3 x y := by
  have ends := (slot_ends S.R S.hr0 S.hpar h).2
  have out := slot_ends_out S.R S.hr0 S.hpar h
  have ord := S.higher_end h
  have l0 := (out.1 [0]).symm
  have l2 := (out.1 [2]).symm
  have r0 := (out.2 [0]).symm
  have r2 := (out.2 [2]).symm
  have neq : (Sum.inr (p ++ [2]) : E3) ≠ .inr (p ++ [0]) := by simp
  rcases a with ⟨ax,-⟩|⟨ax,-⟩|⟨ax,_,hx⟩|⟨ax,_,hx⟩ <;>
    rcases d with ⟨ay,-⟩|⟨ay,-⟩|⟨ay,_,hy⟩|⟨ay,_,hy⟩ <;> subst x y <;>
    simp only [lowerIndex, if_pos, if_neg, l0,l2,r0,r2,neq,lt_self_iff_false] at lt
  all_goals first
    | contradiction
    | exact ord.1 (by omega) _
    | exact ord.2 (by omega) _
    | exact in3_lr _ _ _
    | (rw [← ends eq] at lt; simp at lt)
    | (rw [← ends eq.symm] at lt; simp at lt)
    | (split_ifs at lt <;> omega)

end Q33.PhaseC.Setup.Creator
