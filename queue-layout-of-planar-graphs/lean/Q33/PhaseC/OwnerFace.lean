import Q33.PhaseC.OwnerShape

/-!
# The possible owners of components in one face (`sec:new-assignment`)

A contact sees the original face or the triangle across the upper
side. A repeated end gives the same owner throughout the face.
-/
namespace Q33.PhaseC.Setup
open SimpleGraph Classical P3T

inductive FaceOptions (H : E3 → ℕ) (p : Address) (l r : E3) (real : Prop) : Triangle → Prop
  | same (eq : l = r) : FaceOptions H p l r real
      (l,point p,point (p ++ [if real then 0 else 1]))
  | lr (a : H l + 1 = H r) : FaceOptions H p l r real (l,r,point p)
  | rl (a : H r + 1 = H l) : FaceOptions H p l r real (r,l,point p)
  | lp (a : H l + 2 = H r) : FaceOptions H p l r real (l,point p,r)
  | rp (a : H r + 2 = H l) : FaceOptions H p l r real (r,point p,l)
  | right (a : H l + 1 = H r) : FaceOptions H p l r real (r,point p,point (p ++ [2]))
  | left (a : H r + 1 = H l) : FaceOptions H p l r real (l,point p,point (p ++ [0]))
  | aboveR (a : H l + 2 = H r) : FaceOptions H p l r real (point p,r,point (p ++ [2]))
  | aboveL (a : H r + 2 = H l) : FaceOptions H p l r real (point p,l,point (p ++ [0]))

variable {V : Type} [Fintype V] {G : SimpleGraph V} (S : Setup V G)
    {D : DTree G} {x l r : E3} {p : Address} {i k j z : Fin 3}
    {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (h : SlotRel S.R S.hr0 S.hpar S.L S.t₀ D (.node s P d ch) p l r i k)
    (hrs : ¬ Interior s S.o.fst)
    (face : ctype S.L (minLev S.L (.node s P d ch)) (ch j) = 3)

include h hrs face
theorem owner_options (c : DTree G) :
    FaceOptions (S.tracks D) p l r (∃ i v, OnPath S.hr0 S.hpar hrs (corner S.R d i) v)
      (S.ownerOf c D (.node s P d ch) p l r).1 := by
  obtain ⟨bs,eq⟩ := slot_ends S.R S.hr0 S.hpar h
  unfold Bs Sp at bs
  unfold ownerOf tracks
  split
  next a =>
    have lt := a.1
    simp only [acrossR,mF,frame,sortFace,apex,List.append_nil]
    split_ifs <;> simp only [List.append_nil] <;> first | omega | (apply FaceOptions.right; omega) | (apply FaceOptions.aboveR; omega)
  split
  next a =>
    have lt := a.1
    simp only [acrossL,mF,frame,sortFace,apex,List.append_nil]
    split_ifs <;> simp only [List.append_nil] <;> first | omega | (apply FaceOptions.left; omega) | (apply FaceOptions.aboveL; omega)
  have hj : ∃ j, ctype S.L (minLev S.L (.node s P d ch)) (ch j) = 3 := ⟨_,face⟩
  unfold ownerAt
  rw [toGT,dif_pos hrs]
  by_cases real : ∃ i v, OnPath S.hr0 S.hpar hrs (corner S.R d i) v
  · rw [if_pos real]
    simp only [GT.ofaces,decide_eq_true hj,if_true,List.singleton_append,List.cons_append]
    split
    next e => simpa [real,mF,frame,point] using
      (FaceOptions.same (eq e) :
        FaceOptions (S.tracks D) p l r (∃ i v, OnPath S.hr0 S.hpar hrs (corner S.R d i) v) _)
    simp only [mF,frame,sortFace,List.append_nil]
    split_ifs <;> simp only [List.append_nil] <;> first | (apply FaceOptions.lr; omega) | (apply FaceOptions.rl; omega) | (apply FaceOptions.lp; omega) | (apply FaceOptions.rp; omega)
  · rw [if_neg real]
    simp only [GT.ofaces,decide_eq_true hj,if_true,List.singleton_append,List.cons_append]
    split
    next e => simpa [real,mF,frame,point] using
      (FaceOptions.same (eq e) :
        FaceOptions (S.tracks D) p l r (∃ i v, OnPath S.hr0 S.hpar hrs (corner S.R d i) v) _)
    simp only [mF,frame,sortFace,List.append_nil]
    split_ifs <;> simp only [List.append_nil] <;> first | (apply FaceOptions.lr; omega) | (apply FaceOptions.rl; omega) | (apply FaceOptions.lp; omega) | (apply FaceOptions.rp; omega)

theorem face_options {e : G.Dart} {f : Triangle} (a : S.OwnedAt D x z e f)
    (me : (ch j).reg e = 1) :
    FaceOptions (S.tracks D) p l r (∃ i v, OnPath S.hr0 S.hpar hrs (corner S.R d i) v) f := by
  have mn : minLev S.L (.node s P d ch) = minLev S.L D :=
    slot_min S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 h
  obtain ⟨c,hc,vb,pf,_⟩ := S.face_binding (FaceRel.mid h rfl hrs j face) a.src me
    (a.level.trans (congrArg Nat.succ mn.symm)) a.up
  obtain ⟨b,par⟩ := a.par
  rw [vb,S.cpar_of_pf pf] at par
  have ef : (S.ownerOf c D (.node s P d ch) p l r).1 = f := congrArg Prod.fst (Prod.mk.inj (Option.some.inj par)).2
  rw [← ef]
  exact S.owner_options h hrs face c

end Q33.PhaseC.Setup
