import Q33.PhaseC.BindingRotation

/-!
# Binding edges in a face region (`sec:new-assignment`)

A region with a single boundary level starts its own component context.
For an edge entering its interior, the component at the far end is
therefore rooted in this region. Uniqueness of the parent face makes the
choice in `cpar` immaterial.
-/
namespace Q33.PhaseC.Setup
open SimpleGraph Classical P3T
variable {V : Type} [Fintype V] {G : SimpleGraph V} (S : Setup V G)

theorem root_place {F : DTree G} (root : RootT S.L F) (ctx : Option (DTree G × List (Fin 3))) (v : V) :
    place S.R S.hr0 S.hpar S.L F ctx v = place S.R S.hr0 S.hpar S.L F none v := by
  cases F with
  | leaf => rfl
  | node s P d ch =>
    have hr : ∀ x ∈ (DTree.node s P d ch).bdry, S.L x.fst = minLev S.L (.node s P d ch) :=
      fun _ hx => root _ (List.mem_map_of_mem hx)
    simp only [place, cctx, if_pos hr]

theorem root_contains {F c : DTree G} (hs : S.t₀.Sub F) (hr : RootT S.L F)
    {v : V} (hv : Interior F.reg v) {hc : S.IsRoot c} (eq : (S.vtx v).1 = some ⟨c,hc⟩) :
    F.Sub c := by
  have hi : Interior S.t₀.reg v :=
    fun e he => reg_sub S.R S.hr0 S.hpar S.o S.g hs e (hv e he)
  obtain ⟨c',p,_,ev,_,ep⟩ := S.vtx_int hi
  rw [ev] at eq
  simp only [Option.some.injEq, Subtype.mk.injEq] at eq
  subst c'
  obtain ⟨ctx,hctx⟩ := place_sub S.R S.hr0 S.hpar S.o S.hdeg S.hG (L := S.L) S.g hs
  rw [hctx v hv, S.root_place hr] at ep
  rcases place_ext S.R S.hr0 S.hpar S.L F none v with h|⟨_,_,_,bad,_⟩|⟨_,_,h,sub⟩
  · rw [h] at ep; cases ep
  · cases bad
  · rw [h] at ep; cases ep; exact sub

theorem root_inside {F c : DTree G} (hs : S.t₀.Sub F) (sub : F.Sub c)
    {v : V} {hc : S.IsRoot c} (eq : (S.vtx v).1 = some ⟨c,hc⟩) :
    Interior F.reg v := by
  have hi : Interior S.t₀.reg v := by
    by_contra no; rw [S.vtx_out no] at eq; cases eq
  obtain ⟨c',p,_,ev,atv,_⟩ := S.vtx_int hi
  rw [ev] at eq
  simp only [Option.some.injEq, Subtype.mk.injEq] at eq
  subst c'
  exact fun e he => reg_sub S.R S.hr0 S.hpar S.o (good_sub S.R S.hr0 S.hpar S.o S.g hs)
    sub e (S.atE_int atv e he)

theorem root_dart {F c : DTree G} (hs : S.t₀.Sub F) (hr : RootT S.L F)
    {e : G.Dart} {hc : S.IsRoot c} (eq : (S.vtx e.snd).1 = some ⟨c,hc⟩)
    (gt : minLev S.L F < S.L e.snd) : F.reg e = 1 ↔ F.Sub c := by
  have g := good_sub S.R S.hr0 S.hpar S.o S.g hs
  have inv := good_inv S.R S.hr0 S.hpar S.o g
  constructor
  · intro me
    have far := far_end S.R inv (good_D2 S.R S.hr0 S.hpar S.o g)
      (closed_of_good S.R S.hr0 S.hpar S.o g ⟨_,me⟩) me
    exact S.root_contains hs hr (far.resolve_left (fun bd => gt.ne (hr _ bd).symm)) eq
  · intro sub
    rw [← inv e]
    exact S.root_inside hs sub eq _ (face_fst' S.R e)

theorem cpar_of_pf {c D N : DTree G} {p : List (Fin 3)} {l r : E3} {hc : S.IsRoot c}
    (h : InFace S.R S.hr0 S.hpar S.L S.t₀ D N p l r c) :
    S.cpar (some ⟨c,hc⟩) = some (some ⟨D,S.pf_root (x := (D,N,p,l,r)) h⟩,S.ownerOf c D N p l r) := by
  have hp : ∃ x, S.PF c x := ⟨(D,N,p,l,r),h⟩
  have ne : ∃ e, c.reg e = 1 := by
    obtain ⟨sub,_,s,P,d,ch,_,eq,_⟩ := hc
    rw [eq] at sub ⊢
    exact (good_sub S.R S.hr0 S.hpar S.o S.g sub).2.1
  have uniq := S.pf_unique ne (Classical.choose_spec hp) (x' := (D,N,p,l,r)) h
  simp only [cpar,dif_pos hp]
  generalize_proofs h1 h2
  exact Prod.ext (congrArg some (Subtype.ext (congrArg Prod.fst uniq)))
    (congrArg (fun x : DTree G × DTree G × List (Fin 3) × E3 × E3 =>
      S.ownerOf c x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) uniq) |> congrArg some

theorem face_root {D N F : DTree G} {p : List (Fin 3)} {l r : E3}
    (h : FaceRel S.R S.hr0 S.hpar S.L S.t₀ D N p l r F) :
    S.t₀.Sub F ∧ RootT S.L F ∧ minLev S.L F = minLev S.L N + 1 := by
  obtain ⟨hs,ne,bd⟩ := face_inv S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 h
  have hr : RootT S.L F := rootT_of ne (fun x hx => (bd x hx).1)
  obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ ne
  have m := List.mem_map_of_mem (f := fun d : G.Dart => d.fst) hz
  exact ⟨hs,hr,(hr _ m).symm.trans (bd _ m).1⟩

theorem face_binding {D N F : DTree G} {p : List (Fin 3)} {l r x : E3}
    (h : FaceRel S.R S.hr0 S.hpar S.L S.t₀ D N p l r F)
    {e : G.Dart} (a : AtE S.R S.hr0 S.hpar S.L S.t₀ D e.fst x)
    (me : F.reg e = 1) (lev : S.L e.fst = minLev S.L N + 1) (up : S.L e.snd = S.L e.fst + 1) :
    ∃ c, ∃ hc : S.IsRoot c, (S.vtx e.snd).1 = some ⟨c,hc⟩ ∧
      InFace S.R S.hr0 S.hpar S.L S.t₀ D N p l r c ∧
      ((S.tcls (S.tri e.fst) (S.tri e.snd)).val = 2 ↔ (S.ownerOf c D N p l r).1.1 = x) := by
  obtain ⟨hs,hr,level⟩ := S.face_root h
  obtain ⟨c,q,hc,vb,_,_⟩ := S.vtx_int (S.positive_int (a := e.snd) (by omega))
  have eq : (S.vtx e.snd).1 = some ⟨c,hc⟩ := by rw [vb]
  have hsub := (S.root_dart hs hr eq (by omega)).mp me
  have mc : minLev S.L c = minLev S.L N + 1 := by
    have l' := S.vtx_lev e.snd
    rw [eq] at l'; change S.L e.snd = minLev S.L c + 1 at l'
    omega
  have pf : InFace S.R S.hr0 S.hpar S.L S.t₀ D N p l r c := ⟨F,h,hsub,mc⟩
  refine ⟨c,hc,eq,pf,?_⟩
  obtain ⟨_,va⟩ := S.vtx_atE a
  rw [S.bind_two_iff e.adj (S.bind_ne up) up, eq, S.cpar_of_pf pf, va]
  constructor
  · rintro ⟨k,f,hp,ha⟩; cases hp; exact (Prod.mk.inj ha).2.symm
  · intro hx
    exact ⟨_,_,rfl,Prod.ext rfl hx.symm⟩

end Q33.PhaseC.Setup
