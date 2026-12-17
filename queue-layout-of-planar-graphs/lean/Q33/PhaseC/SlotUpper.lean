import Q33.PhaseC.SlotRange

/-!
# The upper traversal at a slot apex (`lem:multi-p3t`, property iii)

The only possible endpoint outside the subtree is the higher end.
For a left end it comes first, for a right end last.
-/
namespace Q33.PhaseC.Setup.Creator
open SimpleGraph Classical P3T PhaseB
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Setup V G} {u : S.T} (N : S.Creator u)
    {c : DTree G} {p : List (Fin 3)} {l r : E3} {i k b : Fin 3}
    (h : SlotRel S.R S.hr0 S.hpar S.L S.t₀ c N.node p l r i k)
    (cy : N.Cycle b)
include h cy

theorem upper_cases {e : G.Dart} (a : Neighbor S u e) (m : Mark S .t e) :
    (Addr S e = l ∧ S.tracks c r + 2 = S.tracks c l ∧
        (N.kind (N.block e) = 0 ∨ N.kind (N.block e) = 3)) ∨
    (Addr S e = r ∧ S.tracks c l + 2 = S.tracks c r ∧
        (N.kind (N.block e) = 2 ∨ N.kind (N.block e) = 3)) ∨
    ∃ (z : Fin 3), ∃ q, (N.kind (N.block e)).val = z.val ∧ Addr S e = .inr (p ++ z :: q) := by
  have s : apex (S.tracks c l) (S.tracks c r) < S.tracks c (Addr S e) := N.nbr_side h a .t m
  rcases N.nbr_cases h cy a with ⟨eq,g⟩|⟨eq,g⟩|inn
  · rw [eq] at s; exact .inl ⟨eq, by unfold apex at s; split_ifs at s <;> omega,g⟩
  · rw [eq] at s; exact .inr (.inl ⟨eq, by unfold apex at s; split_ifs at s <;> omega,g⟩)
  · exact .inr (.inr inn)

theorem upper_cmp (shape : N.kind (b+1) = 2 ∧ N.kind (b+2) = 3 ∨
      l = r ∧ N.kind (b+1) = 1 ∧ N.kind (b+2) = 2)
    {e f : G.Dart} (a : Neighbor S u e) (d : Neighbor S u f)
    (me : Mark S .t e) (mf : Mark S .t f)
    (ne : S.tri e.snd ≠ S.tri f.snd) (read : N.Reads (N.startBlock c l r) .t e f) :
    bef3 (Addr S e) (Addr S f) := by
  have diff := N.nbr_diff h a d ne
  have ce := N.upper_cases h cy a me
  have cf := N.upper_cases h cy d mf
  by_cases el : Addr S e = l
  · have high := N.nbr_side h a .t me
    rw [el] at high ⊢
    rcases cf with ⟨eq,-⟩|⟨-,ht,-⟩|⟨z,q,-,eq⟩
    · exact (diff (el.trans eq.symm)).elim
    · change apex _ _ < _ at high
      have := apex_lt_left high; omega
    · rw [eq]; exact (S.higher_end h).1 (apex_lt_left high) _
  by_cases fr : Addr S f = r
  · have high := N.nbr_side h d .t mf
    rw [fr] at high ⊢
    rcases ce with ⟨-,ht,-⟩|⟨eq,-⟩|⟨z,q,-,eq⟩
    · change apex _ _ < _ at high
      have := apex_lt_right high; omega
    · exact (diff (eq.trans fr.symm)).elim
    · rw [eq]; exact (S.higher_end h).2 (apex_lt_right high) _
  rcases N.upper_read me mf read with ⟨same,lt⟩|lt
  · by_cases face : N.kind (N.block e) = 3
    · have o := N.face_order h face a d rfl same.symm ne lt
      have high := N.nbr_side h a .t me
      have high' := N.nbr_side h d .t mf
      change Addr S e = r ∧ Addr S f = l at o
      rw [o.1] at high; rw [o.2] at high'
      exact False.elim <| lt_asymm (apex_lt_right high) (apex_lt_left high')
    let z : Fin 3 := ⟨(N.kind (N.block e)).val,by omega⟩
    rcases N.inside_cmp h cy a d ne same lt (z := z) rfl with ⟨-,bad⟩|⟨-,bad⟩|⟨q,t,eq,eq',ord⟩
    · exact el bad |>.elim
    · exact fr bad |>.elim
    · rw [eq,eq']; exact (in3_prefix p _ _).mpr (by rw [in3, if_pos rfl]; exact ord)
  have order := N.upper_blocks cy shape lt
  rcases ce with ⟨eq,-⟩|⟨eq,high,he⟩|⟨z,q,hz,eq⟩
  · exact (el eq).elim
  · rcases cf with ⟨-,hl,-⟩|⟨eq',-⟩|⟨t,w,ht,-⟩
    · omega
    · exact (fr eq').elim
    · omega
  rcases cf with ⟨-,hl,hf⟩|⟨eq',-⟩|⟨t,w,ht,eq'⟩
  · omega
  · exact (fr eq').elim
  · have zt : z < t := by omega
    rw [eq,eq']
    exact (in3_prefix p _ _).mpr (by rw [in3,if_neg zt.ne]; exact zt)

end Q33.PhaseC.Setup.Creator
