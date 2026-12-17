import Q33.PhaseC.UpperOwners

/-!
# Bottom comparisons with the face at a slot end
-/
namespace Q33.PhaseC.Setup
open SimpleGraph Classical P3T

structure FrameOrder (H : E3 → ℕ) (p : Address) (l r : E3) (real : Prop) : Prop where
  left : H r < H l → ∀ q, bef3 l (point (p ++ q))
  right : H l < H r → ∀ q, bef3 (point (p ++ q)) r
  nl : l ≠ point p
  nr : r ≠ point p
  ht : H (point p) = apex (H l) (H r)
  L : real → H (branch p 0) = apex (H l) (H (point p))
  R : real → H (branch p 2) = apex (H (point p)) (H r)

theorem frame_order {V : Type} [Fintype V] {G : SimpleGraph V} (S : Setup V G)
    {D : DTree G} {l r : E3} {p : Address} {i k : Fin 3}
    {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (h : SlotRel S.R S.hr0 S.hpar S.L S.t₀ D (.node s P d ch) p l r i k)
    (hrs : ¬ Interior s S.o.fst) :
    FrameOrder (S.tracks D) p l r (∃ i v, OnPath S.hr0 S.hpar hrs (corner S.R d i) v) := by
  obtain ⟨nl,nr⟩ := slot_ends_out S.R S.hr0 S.hpar h
  obtain ⟨left,right⟩ := S.higher_end h
  have ht : S.tracks D (point p) = apex (S.tracks D l) (S.tracks D r) := S.slot_apex_hgt h rfl hrs
  refine ⟨left,right,by simpa using nl [],by simpa using nr [],ht,?_,?_⟩
  all_goals
    intro yes
    obtain ⟨_,_,_,_,_,_,h0,h2⟩ := real_side S.R S.hr0 S.hpar (L := S.L) (P := P)
      (ch := ch) hrs yes (S.tracks D l) (S.tracks D r)
    rw [ht]
    first
      | exact (slot_hgt S.R S.hr0 S.hpar h [0]).trans h0
      | exact (slot_hgt S.R S.hr0 S.hpar h [2]).trans h2

namespace FrameOrder
variable {H : E3 → ℕ} {p : Address} {l r : E3} {f g : Triangle} {real : Prop}
    (o : FrameOrder H p l r real)
include o

theorem tie (eq : l = r) (yes : real) : H (branch p 0) = H (branch p 2) := by
  rw [o.L yes,o.R yes,eq,apex_swap]

theorem left_face (a : Wing H p l real 0 f) (opt : FaceOptions H p l r real g)
    (base : g.1 = l) : BottomLE H f g := by
  have ht := o.ht
  have cmp (t : E3) (hh : H l + 1 = H (point p))
      (tied : real → t = branch p 0 ∨ (H l + 2 = H r ∧ t = r)) :
      BottomLE H f (l,point p,t) := by
    rcases a.2.2 with ⟨q,e⟩|⟨yes,e,b⟩
    · apply middle_before a.1 (a.2.1.symm.trans hh)
      change bef3 f.2.1 (point p); rw [e,List.append_assoc]; exact in3_left p q
    rcases tied yes with eq|⟨high,eq⟩
    · exact .inl (Prod.ext a.1 (Prod.ext e (b.trans eq.symm)))
    · apply top_before a.1 e
      · change H f.2.2 = H t
        rw [eq,b,o.L yes,← hh]; unfold apex; split_ifs <;> omega
      · change bef3 f.2.2 t; rw [eq,b]; exact o.right (by omega) _
  cases opt with
  | same eq =>
    apply cmp
    · rw [ht,eq]; simp [apex]
    · exact fun yes => .inl (by simp [yes,branch])
  | lr h =>
    apply middle_before a.1 (a.2.1.symm.trans h)
    rcases a.2.2 with ⟨q,e⟩|⟨_,e,_⟩
    · rw [e,List.append_assoc]; exact o.right (by omega) _
    · rw [e]; simpa using o.right (by omega) []
  | lp h => exact cmp _ (by rw [ht]; unfold apex; split_ifs; omega) (fun _ => .inr ⟨h,rfl⟩)
  | left h => exact cmp _ (by rw [ht]; unfold apex; split_ifs <;> omega) (fun _ => .inl rfl)
  | aboveL | aboveR => exact (o.nl base.symm).elim
  | _ => change r = l at base; subst r; omega

theorem face_right (opt : FaceOptions H p l r real f) (base : f.1 = r)
    (b : Wing H p r real 2 g) : BottomLE H f g := by
  have ht := o.ht
  have cmp (t : E3) (hh : H r + 1 = H (point p))
      (tied : real → t = branch p 2 ∨ (H r + 2 = H l ∧ t = l) ∨ (l = r ∧ t = branch p 0)) :
      BottomLE H (r,point p,t) g := by
    rcases b.2.2 with ⟨q,e⟩|⟨yes,e,a⟩
    · apply middle_before b.1.symm (hh.symm.trans b.2.1)
      change bef3 (point p) g.2.1; rw [e,List.append_assoc]; exact in3_right p q
    rcases tied yes with eq|⟨high,eq⟩|⟨same,eq⟩
    · exact .inl (Prod.ext b.1.symm (Prod.ext e.symm (eq.trans a.symm)))
    · apply top_before b.1.symm e.symm
      · change H t = H g.2.2
        rw [eq,a,o.R yes,← hh]; unfold apex; split_ifs <;> omega
      · change bef3 t g.2.2; rw [eq,a]; exact o.left (by omega) _
    · apply top_before b.1.symm e.symm
      · change H t = H g.2.2; rw [eq,a]; exact o.tie same yes
      · change bef3 t g.2.2; rw [eq,a]; exact in3_lr p [] []
  cases opt with
  | same eq =>
    rw [eq]; apply cmp
    · rw [ht,eq]; simp [apex]
    · exact fun yes => .inr (.inr ⟨eq,by simp [yes,branch]⟩)
  | rl h =>
    apply middle_before b.1.symm (h.symm.trans b.2.1)
    rcases b.2.2 with ⟨q,e⟩|⟨_,e,_⟩
    · rw [e,List.append_assoc]; exact o.left (by omega) _
    · rw [e]; simpa using o.left (by omega) []
  | rp h => exact cmp _ (by rw [ht]; unfold apex; split_ifs <;> omega) (fun _ => .inr (.inl ⟨h,rfl⟩))
  | right h => exact cmp _ (by rw [ht]; unfold apex; split_ifs <;> omega) (fun _ => .inl rfl)
  | aboveL | aboveR => exact (o.nr base.symm).elim
  | _ => change l = r at base; subst l; omega

end FrameOrder
end Q33.PhaseC.Setup
