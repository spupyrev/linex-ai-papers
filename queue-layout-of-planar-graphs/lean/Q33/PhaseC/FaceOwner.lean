import Q33.PhaseC.OwnerShape

/-!
# Unique assignment on bounded regions (`sec:new-assignment`)

An owner is specified by the assignment rule. Several triangles can
contain the vertices of a digon. The rule still singles out one owner.
The statement also covers a face that has no child component.
-/
namespace Q33.PhaseC.Setup
open SimpleGraph Classical P3T
variable {V : Type} [Fintype V] {G : SimpleGraph V} (S : Setup V G) {F : DTree G}

theorem unique_owner (sub : S.t₀.Sub F) (root : RootT S.L F) (ne : ∃ d, F.reg d = 1) :
    ∃! o, S.Assigned F o := by
  rcases root_face S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 S.rootT S.min0 sub root with
    zero|⟨D,N,p,l,r,face⟩
  · refine ⟨_,.inl ⟨zero,rfl⟩,?_⟩
    rintro o (⟨_,rfl⟩|⟨x,⟨_,_,_,h⟩,_⟩)
    · rfl
    · change minLev S.L F = 0 at zero
      omega
  · have h : S.PF F (D,N,p,l,r) := face
    refine ⟨_,.inr ⟨_,h,rfl⟩,?_⟩
    rintro o (⟨zero,_⟩|⟨x,h',rfl⟩)
    · obtain ⟨_,_,_,eq⟩ := h
      omega
    · cases S.pf_unique ne h h'
      rfl

end Q33.PhaseC.Setup
