import Q33.PhaseC.OwnerFace

/-!
# Restriction of the face options to a specified end (`sec:new-assignment`)
-/
namespace Q33.PhaseC.Setup
open SimpleGraph Classical P3T

variable {H : E3 → ℕ} {p : Address} {l r : E3} {i : Fin 3} {f : Triangle} {real : Prop}

theorem FaceOptions.ends (opt : FaceOptions H p l r real f)
    (ht : H (point p) = apex (H l) (H r))
    (nl : ∀ q, l ≠ point (p ++ q)) (nr : ∀ q, r ≠ point (p ++ q)) :
    (corner3 f i = l → EndShape H p l r 0 i f) ∧
    (corner3 f i = r → EndShape H p r l 2 i f) := by
  have pl : point p ≠ l := by simpa using (nl []).symm
  have pr : point p ≠ r := by simpa using (nr []).symm
  have a : Under p (point p) := ⟨[],by simp⟩
  have z : ∀ x, point (p ++ x) ≠ l := fun x => (nl x).symm
  have w : ∀ x, point (p ++ x) ≠ r := fun x => (nr x).symm
  cases opt with
  | same eq =>
    subst r
    have h : H l + 1 = H (point p) := by rw [ht]; simp [apex]
    fin_cases i <;> simp [corner3,EndShape,pl,z,h,a]
  | _ =>
    have ne : l ≠ r := by rintro rfl; omega
    have u : H l + 1 = H (point p) ∨ H r + 1 = H (point p) := by
      unfold apex at ht; split_ifs at ht <;> omega
    fin_cases i <;> simp only [corner3,pl,pr,z,w,ne,ne.symm,eq_self_iff_true, false_implies,
      true_implies, and_true,true_and,Fin.zero_eta,Fin.reduceFinMk]
    all_goals (simp [EndShape,a,pl,pr,ne,ne.symm]; unfold apex at ht; split_ifs at ht <;> omega)

end Q33.PhaseC.Setup
