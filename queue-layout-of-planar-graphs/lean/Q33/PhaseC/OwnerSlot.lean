import Q33.PhaseC.OwnerChild

/-!
# Owners seen at the ends throughout a slot (`sec:new-assignment`)

Follow the binding dart down the decomposition. The only way to
retain an outside middle corner is to retain both ends at once.
-/
namespace Q33.PhaseC.Setup
open SimpleGraph Classical P3T
variable {V : Type} [Fintype V] {G : SimpleGraph V} (S : Setup V G)
    {D : DTree G} {x l r : E3} {p : Address} {i k j z : Fin 3}
    {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (h : SlotRel S.R S.hr0 S.hpar S.L S.t₀ D (.node s P d ch) p l r i k)
    (hrs : ¬ Interior s S.o.fst)

include h hrs in
theorem left_child (kind : ctype S.L (minLev S.L (.node s P d ch)) (ch j) = 0) :
    ∃ q b w, SlotRel S.R S.hr0 S.hpar S.L S.t₀ D (ch j) q l b 1 w ∧
      (q = p ++ [0] ∨ q = p ++ [0,0]) ∧
      (b = l ∨ (b = point p ∧ q = p ++ [0] ∧ ∃ i v, OnPath S.hr0 S.hpar hrs (corner S.R d i) v)) := by
  have I := slot_inv S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 h
  have eq : pick S.L (minLev S.L (.node s P d ch)) ch 0 = j := S.kind_inj h ((slot_types S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 I hrs).1.trans kind.symm)
  have rel := SlotRel.left h rfl hrs
  rw [eq] at rel
  refine ⟨_,_,_,rel,?_,?_⟩
  · split <;> simp
  · split
    next a =>
      have ne := a.2
      exact .inr ⟨rfl,by simp [ne],a.1⟩
    · exact .inl rfl

include h hrs in
theorem right_child (kind : ctype S.L (minLev S.L (.node s P d ch)) (ch j) = 2) :
    ∃ q b w, SlotRel S.R S.hr0 S.hpar S.L S.t₀ D (ch j) q b r w 0 ∧
      (q = p ++ [2] ∨ q = p ++ [2,2]) ∧
      (b = r ∨ (b = point p ∧ q = p ++ [2] ∧ ∃ i v, OnPath S.hr0 S.hpar hrs (corner S.R d i) v)) := by
  have I := slot_inv S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 h
  have eq : pick S.L (minLev S.L (.node s P d ch)) ch 2 = j := S.kind_inj h ((slot_types S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 I hrs).2.1.trans kind.symm)
  have rel := SlotRel.right h rfl hrs
  rw [eq] at rel
  refine ⟨_,_,_,rel,?_,?_⟩
  · split <;> simp
  · split
    next a =>
      have ne := a.2
      exact .inr ⟨rfl,by simp [ne],a.1⟩
    · exact .inl rfl

def EndBounds (H : E3 → ℕ) (p : Address) (l r x : E3) (z : Fin 3) (f : Triangle) : Prop :=
  (x = l → EndShape H p l r 0 z f) ∧ (x = r → EndShape H p r l 2 z f)

theorem EndShape.same {H : E3 → ℕ} {f : Triangle} {a b : Fin 3} (sh : EndShape H p l l a z f) :
    EndShape H p l l b z f := by
  rcases sh with t|⟨_,ht,_⟩|⟨_,ht,_⟩|⟨_,ht,_⟩ <;> first | exact .inl t | omega

theorem slot_bounds {B : DTree G} {e : G.Dart} {f : Triangle}
    (rel : SlotRel S.R S.hr0 S.hpar S.L S.t₀ D B p l r i k)
    (a : S.OwnedAt D x z e f) (me : B.reg e = 1) (out : ¬ Interior B.reg e.fst) :
    EndBounds (S.tracks D) p l r x z f := by
  suffices ind : ∀ n (F : DTree G), size F.reg ≤ n → ∀ {q u v b t},
      SlotRel S.R S.hr0 S.hpar S.L S.t₀ D F q u v b t → F.reg e = 1 → ¬ Interior F.reg e.fst →
      EndBounds (S.tracks D) q u v x z f from ind _ _ le_rfl rel me out
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rintro F sz p l r i k h mem outside
  have g := good_sub S.R S.hr0 S.hpar S.o S.g (S.slot_node h)
  cases F with
  | leaf => exact (g.2 ⟨_,mem⟩).elim
  | node s P d ch =>
    obtain ⟨hrs,-⟩ := g.2.2.1
    have gt : minLev S.L D + 1 < S.L e.snd := by rw [a.up,a.level]; omega
    obtain ⟨j,m⟩ := S.binding_child h hrs gt mem
    have n1 := S.no_top h hrs a.level outside m
    have out' : ¬ Interior (ch j).reg e.fst := fun inn =>
      outside (fun y hy => reg_sub S.R S.hr0 S.hpar S.o g (.child j .refl) y (inn _ hy))
    have step := fun {q u v b t} (rel : SlotRel S.R S.hr0 S.hpar S.L S.t₀ D (ch j) q u v b t) => ih _ (lt_of_lt_of_le (child_size S.R S.hr0 S.hpar S.o g j) sz) (ch j) le_rfl rel
    have ht : S.tracks D (point p) = apex (S.tracks D l) (S.tracks D r) := S.slot_apex_hgt h rfl hrs
    obtain ⟨nl,nr⟩ := slot_ends_out S.R S.hr0 S.hpar h
    have np : x ≠ point p := by
      rcases a.boundary h mem outside with eq|eq <;> rw [eq] <;>
        first | simpa using nl [] | simpa using nr []
    generalize htj : ctype S.L (minLev S.L (.node s P d ch)) (ch j) = u
    fin_cases u
    · obtain ⟨q,b,w,left,path,eb⟩ := S.left_child h hrs htj
      have xl : x = l := (a.boundary left m out').elim id
        (fun eq => eq.trans (eb.resolve_right (fun z => np (eq.trans z.1))))
      have sh := EndShape.extend ht path (eb.imp_right (fun z => ⟨z.1,z.2.1⟩))
        ((step left m out').1 xl)
      exact ⟨fun _ => sh,fun xr => by have eq := xl.symm.trans xr; rw [← eq] at sh ⊢; exact sh.same⟩
    · exact (n1 htj).elim
    · obtain ⟨q,b,w,right,path,eb⟩ := S.right_child h hrs htj
      have xr : x = r := (a.boundary right m out').elim
        (fun eq => eq.trans (eb.resolve_right (fun z => np (eq.trans z.1)))) id
      have sh := EndShape.extend (ht.trans (apex_swap _ _)) path (eb.imp_right (fun z => ⟨z.1,z.2.1⟩))
        ((step right m out').2 xr)
      exact ⟨fun xl => by have eq := xl.symm.trans xr; rw [← eq] at sh ⊢; exact sh.same,fun _ => sh⟩
    · have opt := (S.face_options h hrs htj a m).ends (i := z) ht nl nr
      exact ⟨fun eq => opt.1 (a.role.trans eq),fun eq => opt.2 (a.role.trans eq)⟩

end Q33.PhaseC.Setup
