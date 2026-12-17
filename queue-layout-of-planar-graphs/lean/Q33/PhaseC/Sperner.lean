import Q33.PhaseC.Homology

/-!
# Sperner's lemma for face sets of a triangulated map (`sec:tripod-decomposition`)

Let every face of the rotation system be a triangle, let `s` be a set of
faces (a function invariant under the face permutation) and colour the
vertices with `0, 1, 2`. If an odd number of boundary darts of `s` join
colours `0` and `1`, some face of `s` is trichromatic. The proof counts the
darts of `s` joining colours `0` and `1` in two ways, mod 2: once by edges
(interior edges count twice) and once by faces (a triangle has an odd number
of such darts exactly when it is trichromatic).
-/
namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G)

/-- The dart joins colours `0` and `1`. -/
def Is01 (col : V → Fin 3) (d : G.Dart) : Prop :=
  (col d.fst = 0 ∧ col d.snd = 1) ∨ (col d.fst = 1 ∧ col d.snd = 0)

/-- The triangular face of `d` has three colours. -/
def Trichromatic (col : V → Fin 3) (d : G.Dart) : Prop :=
  col d.fst ≠ col d.snd ∧ col d.snd ≠ col (R.face d).snd ∧ col d.fst ≠ col (R.face d).snd

noncomputable def ind01 (col : V → Fin 3) (d : G.Dart) : F2 := if Is01 col d then 1 else 0

omit [Fintype V] in
theorem ind01_symm (col : V → Fin 3) (d : G.Dart) : ind01 col d.symm = ind01 col d := by
  unfold ind01 Is01
  simp only [Dart.symm_toProd, Prod.fst_swap, Prod.snd_swap]
  congr 1
  apply propext
  tauto

theorem parity3 : ∀ a b c : Fin 3,
    ((if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then (1 : F2) else 0) +
      (if (b = 0 ∧ c = 1) ∨ (b = 1 ∧ c = 0) then 1 else 0) +
      (if (c = 0 ∧ a = 1) ∨ (c = 1 ∧ a = 0) then 1 else 0)) =
      if a ≠ b ∧ b ≠ c ∧ a ≠ c then 1 else 0 := by decide

theorem F2_cases : ∀ x : F2, x = 0 ∨ x = 1 := by decide

/-- **Sperner's lemma** (mod 2). -/
theorem sperner (tri : ∀ d, (R.face ^ 3) d = d) {s : G.Dart → F2} (hs : s ∈ Inv R)
    (col : V → Fin 3)
    (hb : (∑ d : G.Dart, if s d = 1 ∧ Is01 col d ∧ s d.symm = 0 then (1 : F2) else 0) = 1) :
    ∃ d, s d = 1 ∧ Trichromatic R col d := by
  by_contra hno
  push_neg at hno
  let h : G.Dart → F2 := fun d => s d * ind01 col d
  -- counting by edges
  have split : ∀ d, h d = s d * s d.symm * ind01 col d +
      (if s d = 1 ∧ Is01 col d ∧ s d.symm = 0 then (1 : F2) else 0) := by
    intro d
    simp only [h, ind01]
    rcases F2_cases (s d) with a|a <;> rcases F2_cases (s d.symm) with b|b <;>
      by_cases c : Is01 col d <;> simp [a, b, c] <;> decide
  have inner : (∑ d : G.Dart, s d * s d.symm * ind01 col d) = 0 := by
    apply Finset.sum_ninvolution Dart.symm
    · intro d
      rw [Dart.symm_symm, ind01_symm, mul_comm (s d.symm) (s d), ← two_mul,
        show (2 : F2) = 0 from rfl, zero_mul]
    · intro d _; exact d.symm_ne
    · intro d; exact Finset.mem_univ _
    · intro d; exact Dart.symm_symm d
  have byEdges : (∑ d, h d) = 1 := by
    rw [Finset.sum_congr rfl (fun d _ => split d), Finset.sum_add_distrib, inner, zero_add, hb]
  -- counting by faces
  have shift : ∀ n : ℕ, (∑ d, h ((R.face ^ n) d)) = ∑ d, h d := fun n =>
    Fintype.sum_equiv (R.face ^ n) _ _ (fun _ => rfl)
  have sface : ∀ n (d : G.Dart), s ((R.face ^ n) d) = s d := by
    intro n
    induction n with
    | zero => intro d; rfl
    | succ n ih => intro d; rw [pow_succ', Equiv.Perm.mul_apply, hs, ih]
  have fst1 : ∀ d : G.Dart, (R.face d).fst = d.snd := fun d => by rw [R.face_apply, R.fst_next]; rfl
  have face_tri : ∀ d, h d + h (R.face d) + h ((R.face ^ 2) d) =
      s d * (if Trichromatic R col d then 1 else 0) := by
    intro d
    simp only [h]
    have e0 : s (R.face d) = s d := hs d
    have e00 : s (R.face (R.face d)) = s d := (hs _).trans (hs d)
    rw [show (R.face ^ 2) d = R.face (R.face d) from rfl, e0, e00]
    rw [← mul_add, ← mul_add]
    congr 1
    have e1 : (R.face (R.face d)).fst = (R.face d).snd := fst1 _
    have e2 : (R.face (R.face d)).snd = d.fst := by
      have := fst1 (R.face (R.face d))
      rw [show R.face (R.face (R.face d)) = (R.face ^ 3) d from rfl, tri] at this
      exact this.symm
    have := parity3 (col d.fst) (col d.snd) (col (R.face d).snd)
    unfold ind01 Is01 Trichromatic
    simp only [fst1, e1, e2]
    convert this
  have byFaces : (∑ d, h d) = 0 := by
    have three : (∑ d, h d) = (∑ d, h d) + (∑ d, h ((R.face ^ 1) d)) +
        ∑ d, h ((R.face ^ 2) d) := by
      rw [shift 1, shift 2]
      have : ∀ x : F2, x = x + x + x := by decide
      exact this _
    rw [three, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro d _
    rw [pow_one, face_tri d]
    by_cases hd : s d = 1
    · rw [if_neg (hno d hd), mul_zero]
    · rcases F2_cases (s d) with a|a
      · rw [a, zero_mul]
      · exact absurd a hd
  rw [byFaces] at byEdges
  exact absurd byEdges (by decide)

omit [Fintype V] in
theorem sum_D1 [Fintype V] (g : G.Dart → F2) (a : V → F2) :
    (∑ v, a v * D1 g v) = ∑ d : G.Dart, a d.fst * g d := by
  change (∑ v, a v * ∑ d : G.Dart, if d.fst = v then g d else 0) = _
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1; funext d
  rw [Finset.sum_eq_single d.fst]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

/-- The boundary darts with exactly one endpoint of a given colour are even
in number: the boundary of a face set has even degree at every vertex. -/
theorem boundary_colour_even {s : G.Dart → F2} (hs : s ∈ Inv R) (col : V → Fin 3) (k : Fin 3) :
    (∑ d : G.Dart, s d * (1 + s d.symm) *
      ((if col d.fst = k then 1 else 0) + (if col d.snd = k then 1 else 0))) = 0 := by
  have reidx : (∑ d : G.Dart, s d * (1 + s d.symm) * (if col d.snd = k then (1 : F2) else 0)) =
      ∑ d : G.Dart, s d.symm * (1 + s d) * (if col d.fst = k then (1 : F2) else 0) := by
    refine Fintype.sum_equiv dartReverse _ _ (fun d => ?_)
    simp [dartReverse, Dart.symm_symm]
  rw [show (∑ d : G.Dart, s d * (1 + s d.symm) *
      ((if col d.fst = k then (1 : F2) else 0) + (if col d.snd = k then 1 else 0))) =
      (∑ d : G.Dart, s d * (1 + s d.symm) * (if col d.fst = k then (1 : F2) else 0)) +
      ∑ d : G.Dart, s d * (1 + s d.symm) * (if col d.snd = k then (1 : F2) else 0) by
    rw [← Finset.sum_add_distrib]; congr 1; funext d; ring]
  rw [reidx, ← Finset.sum_add_distrib]
  have h2 : ∀ d : G.Dart, s d * (1 + s d.symm) * (if col d.fst = k then (1 : F2) else 0) +
      s d.symm * (1 + s d) * (if col d.fst = k then (1 : F2) else 0) =
      (if col d.fst = k then 1 else 0) * D2 s d := by
    intro d
    change _ = _ * (s d + s d.symm)
    have : ∀ x : F2, x * x = x := by decide
    have t : ∀ x : F2, x + x = 0 := by decide
    have e : s d * (1 + s d.symm) + s d.symm * (1 + s d) = s d + s d.symm := by
      have := t (s d * s d.symm)
      linear_combination this
    linear_combination (if col d.fst = k then (1 : F2) else 0) * e
  rw [Finset.sum_congr rfl (fun d _ => h2 d)]
  rw [← sum_D1 (D2 s) (fun v => if col v = k then 1 else 0), D1_D2 R hs]
  simp

theorem bichromatic_split : ∀ a b : Fin 3,
    (if a ≠ b then (1 : F2) else 0) =
      (if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then 1 else 0) +
      ((if a = 2 then 1 else 0) + (if b = 2 then 1 else 0)) := by decide

/-- **Sperner's lemma, boundary form.** An odd number of bichromatic
boundary darts forces a trichromatic face. -/
theorem sperner_bichromatic (tri : ∀ d, (R.face ^ 3) d = d) {s : G.Dart → F2} (hs : s ∈ Inv R)
    (col : V → Fin 3)
    (hb : (∑ d : G.Dart, if s d = 1 ∧ s d.symm = 0 ∧ col d.fst ≠ col d.snd
      then (1 : F2) else 0) = 1) :
    ∃ d, s d = 1 ∧ Trichromatic R col d := by
  apply sperner R tri hs col
  have ind : ∀ d : G.Dart, (if s d = 1 ∧ s d.symm = 0 ∧ col d.fst ≠ col d.snd then (1 : F2) else 0) =
      s d * (1 + s d.symm) * (if col d.fst ≠ col d.snd then 1 else 0) := by
    intro d
    rcases F2_cases (s d) with a|a <;> rcases F2_cases (s d.symm) with b|b <;>
      by_cases c : col d.fst ≠ col d.snd <;> simp [a, b, c] <;> decide
  have ind' : ∀ d : G.Dart, (if s d = 1 ∧ Is01 col d ∧ s d.symm = 0 then (1 : F2) else 0) =
      s d * (1 + s d.symm) * (if Is01 col d then 1 else 0) := by
    intro d
    rcases F2_cases (s d) with a|a <;> rcases F2_cases (s d.symm) with b|b <;>
      by_cases c : Is01 col d <;> simp [a, b, c] <;> decide
  rw [Finset.sum_congr rfl (fun d _ => ind' d)]
  rw [Finset.sum_congr rfl (fun d _ => ind d)] at hb
  have ev := boundary_colour_even R hs col 2
  have : ∀ d : G.Dart, s d * (1 + s d.symm) * (if col d.fst ≠ col d.snd then (1 : F2) else 0) =
      s d * (1 + s d.symm) * (if Is01 col d then 1 else 0) +
      s d * (1 + s d.symm) * ((if col d.fst = 2 then 1 else 0) + (if col d.snd = 2 then 1 else 0)) := by
    intro d
    rw [bichromatic_split, Is01]
    ring
  rw [Finset.sum_congr rfl (fun d _ => this d), Finset.sum_add_distrib, ev, add_zero] at hb
  exact hb

end Q33.PhaseC
