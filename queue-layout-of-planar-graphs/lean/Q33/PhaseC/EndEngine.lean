import Q33.PhaseC.EndConfig

/-!
# The chord order at the high end (`lem:multi-p3t`)

Use the one-run step of the rotation induction. The central dart
goes either to the new apex or to the preceding boundary run.
In the second case the intervening chord has no internal vertex.
-/
namespace Q33.PhaseC.Setup
open SimpleGraph Classical P3T
variable {V : Type} [Fintype V] {G : SimpleGraph V} (S : Setup V G)
    {D F : DTree G} {x l r : E3} {first : Bool} {p : List (Fin 3)} {i z : Fin 3}

theorem end_center {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (h : SlotRel S.R S.hr0 S.hpar S.L S.t₀ D (.node s P d ch) p l r i z)
    {hrs : ¬ Interior s S.o.fst} {A B C : List G.Dart} {k : Fin 3 → Fin 3}
    {Y : Fin 3 → List G.Dart} {k₀ : Fin 3 → G.Dart}
    (nd : NodeData S.R S.hr0 S.hpar s P d ch hrs A B C k Y k₀)
    (j : Fin 3) (nil : pathTo S.hr0 S.hpar hrs ((S.R.face ^ (j : ℕ)) d).fst = []) :
    S.AtAddr D (.inr p) ((S.R.face ^ (j : ℕ)) d).snd ∨
    ((ch j).seg 2 = [] ∧ ∃ e ∈ ![A,B,C] (k j), ((S.R.face ^ (j : ℕ)) d).snd = e.fst) := by
  let t := (S.R.face ^ (j : ℕ)) d
  rcases self_onPath_or S.hr0 S.hpar hrs (v := t.snd) with path|⟨n,-⟩
  · left
    rw [(corner_face S.R S.tri3 j).2]
    unfold t at path
    rw [(corner_face S.R S.tri3 j).2] at path
    exact .inr ⟨_,_,_,_,_,_,h,⟨_,_,_,_,hrs,j+1,rfl,path⟩,rfl⟩
  obtain ⟨_,hr,_,_,hc,hp,_,head,_⟩ := nd
  have pn : pathTo S.hr0 S.hpar hrs t.snd = [] := by
    apply List.eq_nil_of_length_eq_zero; rw [pathTo_length]; exact n
  have chord := hc j
  change _ = revWalk (pathTo S.hr0 S.hpar hrs t.fst) ++ t :: pathTo S.hr0 S.hpar hrs t.snd at chord
  rw [pn,show pathTo S.hr0 S.hpar hrs t.fst = [] from nil] at chord
  exact .inr ⟨(List.cons.inj chord).2,((ch j).seg 0).head (hp j),
    by rw [hr]; exact List.mem_append_right _ (List.head_mem _),
    ((head _ _).trans (pathTo_nil_hit S.hr0 S.hpar hrs pn)).symm⟩

theorem rs_end (hs : S.t₀.Sub F) (slot : S.HighSlot D F x first F)
    (outside : ∀ v, S.AtAddr D x v → ¬ Interior F.reg v)
    (B : Bdry G) (bd : D2 F.reg = listChain B.L) (out : ∀ e ∈ B.L, F.reg e = 0)
    (C : List G.Dart) (chain : C.Chain' fun e f => e.snd = f.fst)
    (mem : ∀ i (h : i < C.length), C[i] ∈ B.L) (inj : ChordInj C)
    (xv : ∀ i (h : i + 1 < C.length), S.AtAddr D x C[i].snd) :
    S.EndSorted D x first C F.reg F := by
  have g := good_sub S.R S.hr0 S.hpar S.o S.g hs
  have inv := good_inv S.R S.hr0 S.hpar S.o g
  have reg {A : DTree G} (sub : F.Sub A) := reg_sub S.R S.hr0 S.hpar S.o g sub
  refine rs_engine S.R S.hr0 S.hpar S.o S.tri3 id (S.Live D x) (S.OrderedAt first) inv B bd out _
    C chain mem inj xv (S.HighSlot D F x first) (S.EndSorted D x first C F.reg)
    ?_ (fun _ a => a) ?_ ?_ ?_ F slot
  · rintro A ⟨sub,_⟩
    have hA := hs.trans sub
    refine ⟨good_sub S.R S.hr0 S.hpar S.o S.g hA,excl_sub S.R S.hr0 S.hpar S.o S.g S.excl_root hA,
      reg sub,fun v a hi => outside v a (fun e he => reg sub e (hi e he)),?_⟩
    intro i e he f hf a
    exact S.atE_tri a (S.addr_inside a) (owned_sub S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g
      (segOwned_root S.R S.o _ S.hseg) hA i f hf e he)
  · rintro A ⟨_,_,_,_,_,_,h,_⟩ all'
    obtain ⟨_,_,⟨v,hv,hL⟩,_,_,_,_,_,_,mn⟩ :=
      slot_inv S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 h
    have a := S.X_lev (all' v hv) rfl
    have eq : S.L v = minLev S.L D := hL.trans mn
    omega
  · rintro s P d ch ⟨sub,p,l,r,i,z,h,hi⟩ hrs A B' C' k Y k₀ nd c own prev _
    let t := (S.R.face ^ ((c+1 : Fin 3) : ℕ)) d
    have mn : minLev S.L (.node s P d ch) = minLev S.L D :=
      slot_min S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 h
    rcases (S.end_config h nd hi own prev).2 with ⟨eq,xe,pk,face,low⟩|⟨eq,xe,pk,face,left⟩ <;>
      subst first <;> subst x
    · obtain ⟨next,up⟩ := S.end_left h hrs sub pk
      have faceOrd := S.end_sorted h hrs face hi inv B bd out (reg (.child c sub)) C chain mem inj xv
      have gt := fun {e} (me : (ch c).reg e = 1) (a : S.Live D l e) (u : S.Upper e) =>
        (S.end_runs h hrs face hi a me u).1
      refine ⟨next.imp_right (fun a => S.all_sorted a C F.reg),.inr faceOrd,?_,?_⟩
      · exact fun e f _ _ me mf ae af _ tf => up (gt mf af tf) e me ae
      · intro nil
        have tc (a : S.Live D l t) : S.Upper t ↔ S.tracks D l < S.tracks D (.inr p) := by
          rcases S.end_center h nd (c+1) nil with b|⟨_,e,he,eq⟩
          · exact S.live_level a b
          have lt : S.L t.snd = minLev S.L D := (congrArg S.L eq).trans ((low _ he).trans mn)
          have lv := S.X_lev a.1 rfl
          rcases a.2 with (⟨-,q,-⟩|⟨q,-⟩)|(⟨-,q,-⟩|⟨q,-⟩) <;> omega
        exact ⟨fun e _ me ae at' _ tt => up ((tc at').mp tt) e me ae,
          fun f _ mf at' af _ tf => (tc at').mpr (gt mf af tf)⟩
    · obtain ⟨next,up⟩ := S.end_right h hrs sub pk
      have faceOrd := S.end_sorted h hrs face hi inv B bd out (reg (.child (c+1) sub)) C chain mem inj xv
      have gt := fun {e} (me : (ch (c+1)).reg e = 1) (a : S.Live D r e) (u : S.Upper e) =>
        S.end_runs h hrs face hi a me u
      refine ⟨.inr faceOrd,next.imp_right (fun a => S.all_sorted a C F.reg),?_,?_⟩
      · exact fun e f _ _ me mf ae af _ te => up (gt me ae te).1 f mf af
      · intro nil
        rcases S.end_center h nd (c+1) nil with b|⟨empty,e,he,eq⟩
        · exact ⟨fun e _ me ae at' _ te => (S.live_level at' b).mpr (gt me ae te).1,
            fun f _ mf at' af _ tt => up ((S.live_level at' b).mp tt) f mf af⟩
        · have atL : S.AtAddr D l t.snd := eq.symm ▸ left e he
          have lt := (hi.resolve_left (by simp)).2.2
          exact ⟨fun e _ me ae _ _ te => ((gt me ae te).2.1 empty).elim,
            fun _ _ _ at' _ _ tt => (lt_asymm lt ((S.live_level at' atL).mp tt)).elim⟩
  · rintro s P d ch ⟨_,_,_,_,_,_,h,hi⟩ hrs A B' C' k Y k₀ nd c own prev nxt
    have no := (S.end_config h nd hi own prev).1
    obtain ⟨_,hr,hk,_,_,nz,_⟩ := nd
    have eq : k (c-1) = k c + 1 := by have := hk (c-1); simp at this; exact this.symm
    have m : ((ch (c-1)).seg 0).head (nz _) ∈ ![A,B',C'] (k c + 1) := by
      rw [← eq,hr]; exact List.mem_append_right _ (List.head_mem _)
    exact (no _ m (nxt _ m)).elim

end Q33.PhaseC.Setup
