import Q33.PhaseC.OwnerSlot

/-!
# Comparing the owners above their bottom (`lem:multi-p3t`, part ii)

For a fixed upper role a block admits at most one owner. Read the
blocks in reverse order, left, face, right. A strict increase at any
one corner suffices by monotonicity of the three roles.
-/
namespace Q33.PhaseC.Setup
open SimpleGraph Classical P3T

def Advances (f g : Triangle) : Prop :=
  f = g ∨ bef3 f.1 g.1 ∨ bef3 f.2.1 g.2.1 ∨ bef3 f.2.2 g.2.2

variable {H : E3 → ℕ} {p : Address} {l r : E3} {i : Fin 3} {f g : Triangle}

theorem triangle_total (ne : f ≠ g) : faceLt' (tlt H) f g ∨ faceLt' (tlt H) g f := by
  by_cases eq : f.1 = g.1
  · by_cases eq' : f.2.1 = g.2.1
    · have last : f.2.2 ≠ g.2.2 := fun e => ne (Prod.ext eq (Prod.ext eq' e))
      exact (tlt_total H last).imp (fun h => .inr (.inr ⟨eq,eq',h⟩))
        (fun h => .inr (.inr ⟨eq.symm,eq'.symm,h⟩))
    exact (tlt_total H eq').imp (fun h => .inr (.inl ⟨eq,h⟩))
      (fun h => .inr (.inl ⟨eq.symm,h⟩))
  exact (tlt_total H eq).imp Or.inl Or.inl

theorem Advances.lex {E : List (E3 × E3)} (a : Advances f g) (ne : f ≠ g)
    (pl : P3T.Planar H bef3 E) (af : Tri3 H f ∧ Sides E f) (ag : Tri3 H g ∧ Sides E g)
    (same : corner3 f i = corner3 g i) : faceLt' (tlt H) f g := by
  apply (triangle_total ne).resolve_right
  intro rev
  obtain ⟨b,m,t⟩ := faces_mono' pl ag af rev
  have eq : H f.1 = H g.1 ∧ H f.2.1 = H g.2.1 ∧ H f.2.2 = H g.2.2 := by
    obtain ⟨h1,h2⟩ := af.1
    obtain ⟨h3,h4⟩ := ag.1
    have := congrArg H same
    fin_cases i <;> simp [corner3] at this <;> omega
  have no {x y : E3} (p : y = x ∨ tlt H y x) (e : H x = H y) (q : bef3 x y) : False := by
    rcases p with rfl|lt
    · exact bef3_irrefl _ q
    exact tlt_asymm H (.inr ⟨e,q⟩) lt
  rcases a with e|h|h|h
  · exact ne e
  · exact no b eq.1 h
  · exact no m eq.2.1 h
  · exact no t eq.2.2 h

abbrev branch (p : Address) (z : Fin 3) : E3 := point (p ++ [z])

def SideOwner (H : E3 → ℕ) (p : Address) (l : E3) (z w : Fin 3) (i : Fin 3) (f : Triangle) : Prop :=
  (i = 1 ∧ H l + 1 = H (point p) ∧ f = (l,point p,branch p z)) ∨
  (i = 1 ∧ H l + 2 = H (point p) ∧ f = (branch p z,point p,branch (p ++ [z]) w)) ∨
  (i = 2 ∧ H l + 2 = H (point p) ∧ f = (l,branch p z,point p))

def CenterOwner (H : E3 → ℕ) (p : Address) (l r : E3) (i : Fin 3) (f : Triangle) : Prop :=
  (i = 1 ∧ l = r ∧ f = (l,point p,branch p 0)) ∨
  (i = 1 ∧ H l + 1 = H r ∧ f = (r,point p,branch p 2)) ∨
  (i = 1 ∧ H r + 1 = H l ∧ f = (l,point p,branch p 0)) ∨
  (i = 1 ∧ H l + 2 = H r ∧ f = (l,point p,r)) ∨
  (i = 1 ∧ H r + 2 = H l ∧ f = (r,point p,l)) ∨
  (i = 2 ∧ H l + 1 = H r ∧ f = (l,r,point p)) ∨
  (i = 2 ∧ H r + 1 = H l ∧ f = (r,l,point p))

theorem FaceOptions.center {real : Prop} (opt : FaceOptions H p l r real f)
    (yes : real) (nl : ∀ q, l ≠ point (p ++ q)) (nr : ∀ q, r ≠ point (p ++ q))
    (role : corner3 f i = point p) (nz : i ≠ 0) : CenterOwner H p l r i f := by
  have pl : l ≠ point p := by simpa using nl []
  have pr : r ≠ point p := by simpa using nr []
  have a : branch p 0 ≠ point p ∧ branch p 2 ≠ point p := by
    simp [branch,point]
  cases opt <;> fin_cases i <;>
    simp [corner3,pl,pr,yes,show point (p ++ [0]) ≠ point p from a.1,
      show point (p ++ [2]) ≠ point p from a.2] at role nz
  all_goals (simp only [CenterOwner,branch,if_pos yes]; solve_by_elim (maxDepth := 12) [Or.inl,Or.inr,And.intro,Eq.refl])
end Q33.PhaseC.Setup
