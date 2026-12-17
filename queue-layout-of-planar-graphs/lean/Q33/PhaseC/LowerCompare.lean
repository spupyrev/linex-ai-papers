import Q33.PhaseC.LowerOwners

/-!
# Order of lower contacts across the three blocks (`lem:multi-p3t`)
-/
namespace Q33.PhaseC.Setup
open SimpleGraph Classical P3T
variable {H : E3 → ℕ} {p : Address} {l r : E3} {i : Fin 3} {f g : Triangle}

theorem SideOwner.unique {z w : Fin 3}
    (a : SideOwner H p l z w i f) (b : SideOwner H p l z w i g) : f = g := by
  rcases a with ⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;>
    rcases b with ⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> first | rfl | omega

theorem CenterOwner.unique (a : CenterOwner H p l r i f) (b : CenterOwner H p l r i g) : f = g := by
  by_cases eq : l = r
  · subst r
    simp [CenterOwner] at a b
    exact a.2.trans b.2.symm
  rcases a with ⟨_,bad,_⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩
  · contradiction
  all_goals rcases b with ⟨_,bad,_⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;>
    first | contradiction | rfl | omega

variable (ht : H (point p) = apex (H l) (H r))
    (left : H r < H l → ∀ q, bef3 l (point (p ++ q)))
    (right : H l < H r → ∀ q, bef3 (point (p ++ q)) r)

include ht left right
omit ht in
theorem left_right_owner (a : SideOwner H p l 0 2 i f) (b : SideOwner H p r 2 0 i g) :
    Advances f g := by
  have lr : bef3 (branch p 0) (branch p 2) := in3_lr p [] []
  rcases a with ⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;>
    rcases b with ⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩
  all_goals first
    | exact .inr (.inr (.inr lr))
    | exact .inr (.inr (.inl lr))
    | exact .inr (.inl lr)
    | (apply Or.inr; apply Or.inl; apply left; omega)
    | (apply Or.inr; apply Or.inl; apply right; omega)
    | omega

omit left in
theorem left_face_owner (a : SideOwner H p l 0 2 i f) (b : CenterOwner H p l r i g) :
    Advances f g := by
  have lr : bef3 (branch p 0) (branch p 2) := in3_lr p [] []
  rcases b with ⟨_,eq,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩
  · subst r; simp [apex] at ht
    rcases a with ⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> first | exact .inl rfl | omega
  all_goals rcases a with ⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> first
    | exact .inl rfl
    | exact .inr (.inr (.inr lr))
    | (apply Or.inr; apply Or.inl; apply right; omega)
    | (apply Or.inr; apply Or.inr; apply Or.inl; apply right; omega)
    | (apply Or.inr; apply Or.inr; apply Or.inr; apply right; omega)
    | (unfold apex at ht; split_ifs at ht <;> omega)

omit right in
theorem face_right_owner (a : CenterOwner H p l r i f) (b : SideOwner H p r 2 0 i g) :
    Advances f g := by
  have lr : bef3 (branch p 0) (branch p 2) := in3_lr p [] []
  rcases a with ⟨_,eq,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩
  · subst r; simp [apex] at ht
    rcases b with ⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> first | exact .inr (.inr (.inr lr)) | omega
  all_goals rcases b with ⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> first
    | exact .inl rfl
    | exact .inr (.inr (.inr lr))
    | (apply Or.inr; apply Or.inl; apply left; omega)
    | (apply Or.inr; apply Or.inr; apply Or.inl; apply left; omega)
    | (apply Or.inr; apply Or.inr; apply Or.inr; apply left; omega)
    | (unfold apex at ht; split_ifs at ht <;> omega)

end Q33.PhaseC.Setup
