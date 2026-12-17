import Q33.PhaseC.LowerBinding

/-!
# Bottom contacts on either side of a face (`sec:new-assignment`)

A middle corner common to two branches is the new apex. The top
corners then break the tie in left-to-right order.
-/
namespace Q33.PhaseC.Setup
open SimpleGraph Classical P3T

def BottomLE (H : E3 → ℕ) (f g : Triangle) : Prop :=
  f = g ∨ faceLt' (tlt H) f g

def Wing (H : E3 → ℕ) (p : Address) (x : E3) (real : Prop) (z : Fin 3) (f : Triangle) : Prop :=
  f.1 = x ∧ H x + 1 = H f.2.1 ∧
    (Under (p ++ [z]) f.2.1 ∨ (real ∧ f.2.1 = point p ∧ f.2.2 = branch p z))

variable {H : E3 → ℕ} {p : Address} {l r x : E3} {f g : Triangle} {real : Prop} {z w : Fin 3}

theorem middle_before (base : f.1 = g.1) (ht : H f.2.1 = H g.2.1) (lt : bef3 f.2.1 g.2.1) :
    BottomLE H f g := .inr (.inr (.inl ⟨base,.inr ⟨ht,lt⟩⟩))

theorem top_before (base : f.1 = g.1) (mid : f.2.1 = g.2.1) (ht : H f.2.2 = H g.2.2)
    (lt : bef3 f.2.2 g.2.2) : BottomLE H f g :=
  .inr (.inr (.inr ⟨base,mid,.inr ⟨ht,lt⟩⟩))

theorem EndShape.wing {q : Address} {b : E3}
    (sh : EndShape H q x b z 0 f)
    (path : q = p ++ [z] ∨ q = p ++ [z,z])
    (eq : b = x ∨ (b = point p ∧ q = p ++ [z] ∧ real)) : Wing H p x real z f := by
  obtain ⟨_,base,ht,u⟩ := sh.resolve_right (by rintro (⟨bad,_⟩|⟨bad,_⟩|⟨bad,_⟩) <;> exact absurd bad (by decide))
  refine ⟨base,ht,?_⟩
  rcases u with ⟨t,e⟩|⟨e,a⟩
  · left
    rcases path with rfl|rfl
    · exact ⟨t,e⟩
    · exact ⟨z::t,by simpa using e⟩
  rcases eq with rfl|⟨rfl,rfl,hr⟩
  · rw [e] at ht; omega
  · exact .inr ⟨hr,e,a⟩

theorem wings (a : Wing H p x real 0 f) (b : Wing H p x real 2 g)
    (tie : real → H x + 1 = H (point p) → H (branch p 0) = H (branch p 2)) :
    BottomLE H f g := by
  have base := a.1.trans b.1.symm
  have ht := a.2.1.symm.trans b.2.1
  rcases a.2.2 with ⟨q,e⟩|⟨yes,e,t⟩ <;> rcases b.2.2 with ⟨q',e'⟩|⟨_,e',t'⟩
  · apply middle_before base ht; rw [e,e',List.append_assoc,List.append_assoc]; exact in3_lr p q q'
  · apply middle_before base ht; rw [e,e',List.append_assoc]; exact in3_left p q
  · apply middle_before base ht; rw [e,e',List.append_assoc]; exact in3_right p q'
  · apply top_before base (e.trans e'.symm)
    · rw [t,t']; exact tie yes (a.2.1.trans (congrArg H e))
    · rw [t,t']; exact in3_lr p [] []

theorem FaceOptions.bottom_unique (a : FaceOptions H p l r real f)
    (b : FaceOptions H p l r real g) (eq : f.1 = g.1)
    (nl : l ≠ point p) (nr : r ≠ point p) : f = g := by
  by_cases same : l = r
  · subst r
    have aux {t} (opt : FaceOptions H p l l real t) :
        t = (l,point p,point (p ++ [if real then 0 else 1])) := by cases opt <;> first | rfl | omega
    exact (aux a).trans (aux b).symm
  cases a <;> cases b <;> first
    | rfl
    | contradiction
    | omega
    | (simp [nl,nr,nl.symm,nr.symm,same,Ne.symm same] at eq)

end Q33.PhaseC.Setup
