import Q33.PhaseC.DigonStep

/-!
# Darts along a digon side form an initial or final interval

This is the local face comparison needed for the reassignment of digons
on the upper side of a triangle in `sec:new-assignment`.
-/
namespace Q33.PhaseC.Setup.Corners
open SimpleGraph Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Setup V G}
    {F : DTree G} {X Y : V → Prop} {first : Bool} (H : S.Corners F X Y)
include H

theorem central_side {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (h : Follow F X Y first (.node s P d ch))
    {hrs : ¬ Interior s S.o.fst} {A B C : List G.Dart}
    {k : Fin 3 → Fin 3} {Y₁ : Fin 3 → List G.Dart} {k₀ : Fin 3 → G.Dart}
    (nd : NodeData S.R S.hr0 S.hpar s P d ch hrs A B C k Y₁ k₀)
    {j : Fin 3} (own : ∀ e ∈ ![A,B,C] (k j), X e.fst)
    (nil : pathTo S.hr0 S.hpar hrs ((S.R.face ^ ((j+1 : Fin 3) : ℕ)) d).fst = [])
    (near : Beside F X Y ((S.R.face ^ ((j+1 : Fin 3) : ℕ)) d)) :
    first = true ∧ (ch (j+1)).seg 2 = [] := by
  have ord := run_at h nd own
  obtain ⟨_,hr,hk,_,hc,hp,_,head,_⟩ := nd
  let t := (S.R.face ^ ((j+1 : Fin 3) : ℕ)) d
  have on : ind (orbit S.R d) t = 1 := by
    unfold ind; rw [if_pos ((mem_orbit S.R).mpr ⟨((j+1 : Fin 3) : ℕ), rfl⟩)]
  have y := H.center h.1 h.2.1 on near
  have pn : pathTo S.hr0 S.hpar hrs t.snd = [] := by
    rcases self_onPath_or S.hr0 S.hpar hrs (v := t.snd) with p|⟨n,-⟩
    · exact ((H.outside h.1 (onPath_interior S.hr0 S.hpar hrs p)).2 y).elim
    · apply List.eq_nil_of_length_eq_zero; rw [pathTo_length]; exact n
  have mem : ((ch (j+1)).seg 0).head (hp _) ∈ ![A,B,C] (k (j+1)) := by
    rw [hr]; exact List.mem_append_right _ (List.head_mem _)
  have ey : (((ch (j+1)).seg 0).head (hp _)).fst = t.snd :=
    (head _ _).trans (pathTo_nil_hit S.hr0 S.hpar hrs pn)
  have idx := (ord _ _ mem).2.mp (ey.symm ▸ y)
  constructor
  · cases first
    · change k (j+1) = k j + 1 at idx
      exact absurd (hk j) (by rw [idx]; exact (by decide : ∀ a : Fin 3, a+1+1 ≠ a) _)
    · rfl
  · have chord := hc (j+1)
    change _ = revWalk (pathTo S.hr0 S.hpar hrs t.fst) ++ t :: pathTo S.hr0 S.hpar hrs t.snd at chord
    rw [pn,show pathTo S.hr0 S.hpar hrs t.fst = [] from nil] at chord
    exact (List.cons.inj chord).2

omit H [Fintype V] in
theorem other {A : DTree G} (runs : Runs X Y first A) :
    ∃ v ∈ A.bdry.map (fun e => e.fst), ¬ X v ∧ ¬ Y v := by
  obtain ⟨full,i,ord⟩ := runs
  obtain ⟨j,hx,hy⟩ : ∃ j : Fin 3, j ≠ i ∧ j ≠ (if first then i-1 else i+1) :=
    (by decide : ∀ i : Fin 3, ∀ f : Bool, ∃ j : Fin 3, j ≠ i ∧ j ≠ (if f then i-1 else i+1)) i first
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ (full j)
  refine ⟨e.fst,List.mem_map_of_mem ?_,mt (ord j e he).1.mp hx,mt (ord j e he).2.mp hy⟩
  unfold DTree.bdry; rw [List.mem_append, List.mem_append]
  fin_cases j
  · exact .inl (.inl he)
  · exact .inl (.inr he)
  · exact .inr he

theorem rs_beside (runs : Runs X Y first F)
    {D : G.Dart → F2} (inv : D ∈ Inv S.R) (B : Bdry G)
    (bd : D2 D = listChain B.L) (out : ∀ e ∈ B.L, D e = 0)
    (sub : ∀ e, F.reg e = 1 → D e = 1)
    (C : List G.Dart) (chain : C.Chain' fun e f => e.snd = f.fst)
    (mem : ∀ i (h : i < C.length), C[i] ∈ B.L) (inj : ChordInj C)
    (x : ∀ i (h : i + 1 < C.length), X C[i].snd)
    {lo hi : ℕ} (ts : TSC C F.bdry X lo hi) :
    RS S.R C D id (fun _ => True)
      (fun e f => if first then Beside F X Y f → Beside F X Y e
        else Beside F X Y e → Beside F X Y f) F.reg := by
  have free : Free F X Y F := by
    rintro ⟨Z,hz,pair,zf⟩
    have eq := S.sub_antisymm H.sub hz zf
    subst Z
    obtain ⟨v,hv,nx,ny⟩ := other runs
    exact (pair.1 v hv).elim nx ny
  refine rs_engine S.R S.hr0 S.hpar S.o S.tri3 _ _ _ inv B bd out X C chain mem inj x
    (Follow F X Y first) (Uniform F X Y) ?_ ?_ ?_ ?_ ?_ F ⟨.refl,free,runs⟩ lo hi ts
  · intro A h
    have subA := H.sub.trans h.1
    refine ⟨good_sub S.R S.hr0 S.hpar S.o S.g subA,excl_sub S.R S.hr0 S.hpar S.o S.g S.excl_root subA,
      fun e he => sub e (reg_sub S.R S.hr0 S.hpar S.o (good_sub S.R S.hr0 S.hpar S.o S.g H.sub) h.1 e he),
      fun _ xv hi => (H.outside h.1 hi).1 xv,?_⟩
    obtain ⟨_,ord⟩ := h.2.2.order
    exact fun i e he f hf xe => (ord i f hf).1.mpr ((ord i e he).1.mp xe)
  · intro A uni _ _ _ e f _ _ he hf _ _ _ _
    cases first
    · exact (uni _ _ he hf).mp
    · exact (uni _ _ he hf).mpr
  · intro A h mono
    obtain ⟨v,hv,nx,_⟩ := other h.2.2
    exact (nx (mono v hv)).elim
  · intro s P d ch h hrs A B' C' k Y₁ k₀ nd j own _ _
    obtain ⟨a,b,split⟩ := H.side_split h nd own
    refine ⟨a,b,?_,?_⟩
    · intro e f _ _ he hf _ _ _
      cases first
      · exact fun near => (split _ he near).elim
      · exact fun near => (split.1 _ hf near).elim
    · intro nil
      have middle := H.central_side h nd own nil
      cases first
      · exact ⟨fun e _ he _ _ _ near => (split _ he near).elim,
          fun _ _ _ _ _ _ near => (Bool.false_ne_true (middle near).1).elim⟩
      · exact ⟨fun e _ he _ _ _ near => split.2 (middle near).2 e he,
          fun e _ he _ _ _ near => (split.1 _ he near).elim⟩
  · intro s P d ch h hrs A B' C' k Y₁ k₀ nd j own _ own'
    have ord := run_at h nd own
    have m : ((ch (j-1)).seg 0).head (nd.2.2.2.2.2.1 _) ∈ ![A,B',C'] (k j + 1) := by
      have pred : k (j-1) = k j + 1 := by have := nd.2.2.1 (j-1); simp at this; exact this.symm
      rw [← pred,nd.2.1]; exact List.mem_append_right _ (List.head_mem _)
    have bad := (ord _ _ m).1.mp (own' _ m)
    exact absurd bad ((by decide : ∀ i : Fin 3, i+1 ≠ i) _)

end Q33.PhaseC.Setup.Corners
