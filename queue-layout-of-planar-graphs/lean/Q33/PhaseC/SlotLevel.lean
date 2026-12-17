import Q33.PhaseC.SlotLower

/-!
# Level order and contiguity at all slot tripods (`lem:multi-p3t`)

The pattern is needed only to infer that a preceding neighbour is
on the same side of the cut.
-/
namespace Q33.PhaseC.Setup.Creator
open SimpleGraph Classical P3T PhaseB
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Setup V G} {u : S.T} (N : S.Creator u)
    {c : DTree G} {p : List (Fin 3)} {l r : E3} {i k b : Fin 3}
    (h : SlotRel S.R S.hr0 S.hpar S.L S.t₀ c N.node p l r i k)
    (cy : N.Cycle b) (shape : N.kind (b+1) = 2 ∧ N.kind (b+2) = 3 ∨
      l = r ∧ N.kind (b+1) = 1 ∧ N.kind (b+2) = 2)
include h

theorem lower_strict {x y : E3} {s t : Fin 4} (a : Lower (S.tracks c) p l r x s)
    (d : Lower (S.tracks c) p l r y t) (diff : x ≠ y)
    (cmp : x = .inr (p ++ [0]) ∨ y = .inr (p ++ [2]) ∨ (x = l ∧ y = r)) :
    lowerIndex p l r x < lowerIndex p l r y := by
  have out := slot_ends_out S.R S.hr0 S.hpar h
  have l0 := (out.1 [0]).symm
  have l2 := (out.1 [2]).symm
  have r0 := (out.2 [0]).symm
  have r2 := (out.2 [2]).symm
  have n : (Sum.inr (p ++ [2]) : E3) ≠ .inr (p ++ [0]) := by simp
  rcases cmp with rfl|rfl|⟨rfl,rfl⟩
  · simp only [lowerIndex, if_neg l0, if_neg r0, if_pos rfl, if_neg diff.symm]
    split_ifs <;> decide
  · simp only [lowerIndex, if_neg l2, if_neg r2, if_neg n]
    rcases a with ⟨e,-⟩|⟨e,-⟩|⟨e,-⟩|⟨e,-⟩
    · rw [if_pos e]; decide
    · rw [e,if_pos (rfl : r = r)]; split_ifs <;> decide
    · rw [e,if_neg l0,if_neg r0,if_pos rfl]; decide
    · exact (diff e).elim
  · simp [lowerIndex, diff.symm]

include cy shape in
theorem lower_cmp {e f : G.Dart} (a : Neighbor S u e) (d : Neighbor S u f)
    (me : Mark S .mb e) (mf : Mark S .mb f)
    (ne : S.tri e.snd ≠ S.tri f.snd) (read : N.Reads (N.startBlock c l r) .mb e f) :
    lowerIndex p l r (Addr S e) < lowerIndex p l r (Addr S f) := by
  have ce := N.lower_cases h cy a me
  have cf := N.lower_cases h cy d mf
  have diff := N.nbr_diff h a d ne
  apply N.lower_strict h ce cf diff
  by_cases e0 : Addr S e = .inr (p ++ [0])
  · exact .inl e0
  by_cases f2 : Addr S f = .inr (p ++ [2])
  · exact .inr (.inl f2)
  right; right
  have out := slot_ends_out S.R S.hr0 S.hpar h
  have el (he : N.kind (N.block e) = 0) : Addr S e = l :=
    (lower_left (he ▸ ce : Lower _ _ _ _ _ 0)).resolve_right e0
  have fr (hf : N.kind (N.block f) = 2) : Addr S f = r :=
    (lower_right (hf ▸ cf : Lower _ _ _ _ _ 2)).resolve_right f2
  rcases N.lower_read me mf read with ⟨same,lt⟩|lt
  · generalize hz : N.kind (N.block f) = z
    fin_cases z
    · have L := el (same.symm ▸ hz)
      have inside := N.inside_cmp h cy d a ne.symm same.symm lt (z := 0) (congrArg Fin.val hz)
      rcases inside with ⟨-,fl⟩|⟨bad,-⟩|⟨q,t,_,et,_⟩
      · exact (diff (L.trans fl.symm)).elim
      · exact absurd bad (by decide)
      · exact (out.1 _ (L.symm.trans et)).elim
    · exact (N.top_upper h cy hz d.1 rfl mf).elim
    · have R := fr hz
      have inside := N.inside_cmp h cy d a ne.symm same.symm lt (z := 2) (congrArg Fin.val hz)
      rcases inside with ⟨bad,-⟩|⟨-,er⟩|⟨q,t,fq,_,_⟩
      · exact absurd bad (by decide)
      · exact (diff (er.trans R.symm)).elim
      · exact (out.2 _ (R.symm.trans fq)).elim
    · exact And.symm (N.face_order h hz d a rfl same ne.symm lt)
  rcases N.lower_blocks h cy shape a.1 d.1 me mf lt with ⟨he,hf⟩|⟨he,hf⟩|⟨he,hf⟩
  · have L := el he
    exact ⟨L,(N.face_neighbor h hf d rfl).resolve_left (fun fl => diff (L.trans fl.symm))⟩
  · exact ⟨el he,fr hf⟩
  · have R := fr hf
    exact ⟨(N.face_neighbor h he a rfl).resolve_right (fun er => diff (er.trans R.symm)),R⟩

omit h in
theorem slot_level {j : Fin 3} (ins : N.InSlot j) (pattern : N.Pattern j) : N.LevelOrder j := by
  obtain ⟨c,p,l,r,i,k,h,rfl⟩ := ins
  obtain ⟨b,cy,shape⟩ := N.cycle_cases h
  refine N.level_of_compare pattern (fun X x y => match X with
    | .t => bef3 x y
    | .mb => lowerIndex p l r x < lowerIndex p l r y) ?_ ?_
  · intro X x y; cases X
    · exact bef3_asymm _ _
    · exact lt_asymm
  intro X e f a d me mf ne read
  cases X
  · have o := N.upper_cmp h cy shape a d me mf ne read
    exact ⟨o,fun _ => o⟩
  · have o := N.lower_cmp h cy shape a d me mf ne read
    refine ⟨o,fun eq => N.lower_sorted h (N.lower_cases h cy a me) (N.lower_cases h cy d mf) o ?_⟩
    rwa [N.nbr_height h a, N.nbr_height h d] at eq

end Q33.PhaseC.Setup.Creator
