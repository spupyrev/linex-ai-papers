import Q33.PhaseC.WingSplit

/-!
# The order of bottom contacts within one slot (`lem:multi-p3t`, part ii)
-/
namespace Q33.PhaseC.Setup
open SimpleGraph Classical P3T
variable {V : Type} [Fintype V] {G : SimpleGraph V} (S : Setup V G)
    {D F : DTree G} {x l r : E3} {p : Address} {i k : Fin 3}

def BelowSlot (D F A : DTree G) : Prop :=
  F.Sub A ∧ ∃ p l r i k, SlotRel S.R S.hr0 S.hpar S.L S.t₀ D A p l r i k

def UniformBottom (D : DTree G) (x : E3) (A : DTree G) : Prop :=
  ∀ e d, A.reg e = 1 → A.reg d = 1 → S.Compare D x e d

theorem bottom_child {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (h : SlotRel S.R S.hr0 S.hpar S.L S.t₀ D (.node s P d ch) p l r i k)
    (hrs : ¬ Interior s S.o.fst) (sub : F.Sub (.node s P d ch))
    (out : ∀ v, S.AtAddr D x v → ¬ Interior s v) (j : Fin 3) :
    S.BelowSlot D F (ch j) ∨ S.UniformBottom D x (ch j) := by
  generalize eq : ctype S.L (minLev S.L (.node s P d ch)) (ch j) = t
  fin_cases t
  · obtain ⟨_,_,_,rel,_⟩ := S.left_child h hrs eq
    exact .inl ⟨.child j sub,_,_,_,_,_,rel⟩
  · exact .inr fun _ _ m _ _ _ a _ => (S.no_top h hrs a.level (out _ a.src) m eq).elim
  · obtain ⟨_,_,_,rel,_⟩ := S.right_child h hrs eq
    exact .inl ⟨.child j sub,_,_,_,_,_,rel⟩
  · right
    intro e d me md f g a b
    have fr := S.frame_order h hrs
    have base : f.1 = x := a.role
    exact .inl ((S.face_options h hrs eq a me).bottom_unique (S.face_options h hrs eq b md)
      (base.trans b.role.symm) fr.nl fr.nr)

theorem rs_bottom (slot : SlotRel S.R S.hr0 S.hpar S.L S.t₀ D F p l r i k)
    (outside : ∀ v, S.AtAddr D x v → ¬ Interior F.reg v)
    (B : Bdry G) (bd : D2 F.reg = listChain B.L) (out : ∀ e ∈ B.L, F.reg e = 0)
    (C : List G.Dart) (chain : C.Chain' fun e f => e.snd = f.fst)
    (mem : ∀ i (h : i < C.length), C[i] ∈ B.L) (inj : ChordInj C)
    (xv : ∀ i (h : i + 1 < C.length), S.AtAddr D x C[i].snd) :
    ∀ lo hi, TSC C F.bdry (S.AtAddr D x) lo hi →
      RS S.R C F.reg id (S.Bottom D x) (S.Compare D x) F.reg := by
  have hs := S.slot_node slot
  have g := good_sub S.R S.hr0 S.hpar S.o S.g hs
  have inv := good_inv S.R S.hr0 S.hpar S.o g
  have reg {A : DTree G} (sub : F.Sub A) := reg_sub S.R S.hr0 S.hpar S.o g sub
  have ext' {A : DTree G} (sub : F.Sub A) (v) (a : S.AtAddr D x v) (hi : Interior A.reg v) :=
    outside v a (fun e he => reg sub e (hi e he))
  refine rs_engine S.R S.hr0 S.hpar S.o S.tri3 id (S.Bottom D x) (S.Compare D x) inv B bd out _
    C chain mem inj xv (S.BelowSlot D F) (S.UniformBottom D x)
    ?_ (fun _ a _ _ _ _ _ _ _ me md _ _ _ _ => a _ _ me md) ?_ ?_ ?_ F ⟨.refl,_,_,_,_,_,slot⟩
  · rintro A ⟨sub,_⟩
    have hA := hs.trans sub
    refine ⟨good_sub S.R S.hr0 S.hpar S.o S.g hA,excl_sub S.R S.hr0 S.hpar S.o S.g S.excl_root hA,
      reg sub,ext' sub,?_⟩
    intro i e he f hf a
    exact S.atE_tri a (S.addr_inside a) (owned_sub S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g
      (segOwned_root S.R S.o _ S.hseg) hA i f hf e he)
  · rintro A ⟨_,_,_,_,_,_,h⟩ all'
    obtain ⟨_,_,⟨v,hv,hL⟩,_,_,_,_,_,_,mn⟩ :=
      slot_inv S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 h
    have a := S.X_lev (all' v hv) rfl
    have eq : S.L v = minLev S.L D := hL.trans mn
    omega
  · rintro s P d ch ⟨sub,p,l,r,i,z,h⟩ hrs A B' C' κ Y k₀ nd c own _ _
    have next := S.bottom_child h hrs sub (ext' sub)
    have none := S.center_not_bottom (x := x) h hrs (c+1)
    refine ⟨next _,next _,?_,fun _ => ⟨fun _ _ _ _ bad _ => (none bad).elim,
      fun _ _ _ bad _ _ => (none bad).elim⟩⟩
    rintro e f _ _ me mf ⟨_,a⟩ _ _
    obtain ⟨b,hb,cy⟩ := S.slot_blocks h rfl
    have ord := (along_cycle (t := fun j => ctype S.L (minLev S.L (.node s P d ch)) (ch j)) (c := c) (b := b) hb cy (S.wing_run h hrs nd own)).1
      (S.no_top h hrs a.level (ext' sub _ a.src) me)
    exact S.wing_pair h hrs (ext' sub) me mf ord
  · rintro s P d ch ⟨sub,p,l,r,i,z,h⟩ hrs A B' C' κ Y k₀ nd c own _ nxt
    have next := S.bottom_child h hrs sub (ext' sub)
    refine ⟨next _,next _,next _,?_⟩
    intro e f _ _ ae af _ diff
    obtain ⟨b,hb,cy⟩ := S.slot_blocks h rfl
    have eq : κ (c-1) = κ c + 1 := by have := nd.2.2.1 (c-1); simp at this; exact this.symm
    have own' : ∀ e ∈ ![A,B',C'] (κ (c-1)), S.AtAddr D x e.fst := by rw [eq]; exact nxt
    obtain ⟨left,face,right⟩ := (along_cycle (t := fun j => ctype S.L (minLev S.L (.node s P d ch)) (ch j)) (c := c) (b := b) hb cy (S.wing_run h hrs nd own)).2 (S.wing_run h hrs nd own')
    have ne (j : Fin 3) : e ≠ (S.R.face ^ (j : ℕ)) d := fun eq => S.center_not_bottom h hrs j (x := x) (eq ▸ ae)
    have nf (j : Fin 3) : f ≠ (S.R.face ^ (j : ℕ)) d := fun eq => S.center_not_bottom h hrs j (x := x) (eq ▸ af)
    simp only [ne (c+1),ne c,nf (c+1),nf c,or_false,false_or,and_false] at diff
    rcases diff with ⟨a,t|t⟩|⟨a,t⟩
    · exact S.wing_pair h hrs (ext' sub) a t (.inl ⟨left,face⟩)
    · exact S.wing_pair h hrs (ext' sub) a t (.inr (.inl ⟨left,right⟩))
    · exact S.wing_pair h hrs (ext' sub) a t (.inr (.inr ⟨face,right⟩))

end Q33.PhaseC.Setup
