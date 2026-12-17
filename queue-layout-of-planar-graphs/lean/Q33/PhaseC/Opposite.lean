import Q33.PhaseC.Bridge

/-!
# Opposite boundary orders at two corners (`sec:new-assignment`)

At each split, the contact at one of the corners must follow the other
component down the tree. If the components are nested, the same corner
keeps following until a single-level boundary separates the components.
-/
namespace Q33.PhaseC.Setup
open SimpleGraph Classical P3T
variable {V : Type} [Fintype V] {G : SimpleGraph V} (S : Setup V G)
    {u v : S.T} {F A B : DTree G} {e f : G.Dart}
    {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}

def Forces (u v : S.T) (e : G.Dart) (D B : DTree G) : Prop :=
  ∀ {s P d ch}, D.Sub (.node s P d ch) → (DTree.node s P d ch).Sub B → s e = 1 →
    ∀ j, (ch j).Sub B → S.PairSides u v (ch j) → (ch j).reg e = 1

theorem follow_down (ne : u ≠ v) (lev : S.tlev u = S.tlev v)
    {a b : G.Dart} (x : S.Bridge u B a) (y : S.Bridge v B b)
    (rt : S.IsRoot A) (la : minLev S.L A = S.tlev u) (dst : (S.vtx e.snd).1 = some ⟨A,rt⟩)
    {D : DTree G} (force : S.Forces u v e D B) (df : D.Sub F)
    (af : A.Sub F) (fb : F.Sub B) (me : F.reg e = 1)
    (side : S.PairSides u v F) (n0 : F.seg 0 ≠ []) (n1 : F.seg 1 ≠ [])
    (gt : ∀ z ∈ F.seg 2, S.tlev u < S.L z.fst) : F.Sub A := by
  have H : S.Corners A (S.AtT u) (S.AtT v) := by
    refine ⟨rt.1,rt.2.1,fun w h g => ne ((show S.tri w = u from h).symm.trans g),?_⟩
    intro w h
    rw [← S.tlev_tri,la]
    rcases h with h|h
    · rw [show S.tri w = u from h]
    · rw [show S.tri w = v from h,lev]
  induction F with
  | leaf => exact ((good_sub S.R S.hr0 S.hpar S.o S.g (rt.1.trans af)).2 ⟨e,me⟩).elim

  | node s P d ch ih =>
    have sub := rt.1.trans af
    by_cases emp : P 2 = []
    · have dig := digon_of_labels side.1 side.2 n0 n1 emp
      obtain ⟨root,eq⟩ := H.digon_level af dig
      exact (S.root_dart sub root dst (by rw [eq,S.vtx_lev,dst,clev]; exact Nat.lt_succ_self _)).mp me
    have no : Label (.node s P d ch) 2 (fun w => ¬ S.AtT u w ∧ ¬ S.AtT v w) := by
      intro z hz
      have h := (gt z hz).ne'
      rw [← la] at h
      exact ⟨fun t => h (H.level _ (.inl t)),fun t => h (H.level _ (.inr t))⟩
    rcases sub_top fb with eq|⟨j,hj⟩
    · obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ emp
      have g := x.root.2.1
      have l := x.level
      rw [eq] at g l
      exact ((gt z hz).ne ((g _ (List.mem_map_of_mem (List.mem_append_right _ hz))).trans l).symm).elim
    have extu : S.Outside u (.node s P d ch) := fun _ t i => (H.outside af i).1 t
    have extv : S.Outside v (.node s P d ch) := fun _ t i => (H.outside af i).2 t
    have h := DTree.Sub.child j sub
    have pair := S.sides sub ne extu extv
      (x.touch h (S.outside_sub sub extu (.child j .refl)) hj)
      (y.touch h (S.outside_sub sub extv (.child j .refl)) hj)
    have keep := S.keep_sides sub ne side no (by
      intro i; fin_cases i
      · exact n0
      · exact n1
      · exact emp) pair
    have g := good_sub S.R S.hr0 S.hpar S.o S.g sub
    obtain ⟨hrs,_⟩ := g.2.2.1
    obtain ⟨_,_,path,w0,w1⟩ := child_segs S.R S.hr0 S.hpar S.o S.tri3 g hrs j
    refine (DTree.Sub.child j .refl).trans (ih j (.child j df) (.child j af) hj (force df fb me j hj keep) keep w0 w1 ?_)
    intro z hz
    obtain ⟨_,hp⟩ := path _ hz
    rw [← la]
    exact S.interior_above sub (H.lower af) (onPath_interior S.hr0 S.hpar hrs hp)


theorem follow_child (ne : u ≠ v) (lev : S.tlev u = S.tlev v)
    {a b : G.Dart} (x : S.Bridge u B a) (y : S.Bridge v B b)
    (rt : S.IsRoot A) (la : minLev S.L A = S.tlev u) (dst : (S.vtx e.snd).1 = some ⟨A,rt⟩)
    (force : S.Forces u v e (.node s P d ch) B)
    (sub : S.t₀.Sub (.node s P d ch)) (me : s e = 1)
    {j} (fb : (ch j).Sub B) (side : S.PairSides u v (ch j)) : (ch j).Sub A := by
  have m := force .refl ((DTree.Sub.child j .refl).trans fb) me j fb side
  rcases laminar S.R S.hr0 S.hpar S.o S.g rt.1 (.child j sub)
      ⟨e,by
        rw [← good_inv S.R S.hr0 S.hpar S.o (good_sub S.R S.hr0 S.hpar S.o S.g rt.1) e]
        exact S.root_inside rt.1 .refl dst _ (face_fst' S.R e),m⟩ with af|fa
  swap; · exact fa
  rcases S.sub_child_inv rt.1 sub ⟨_,m⟩ af with eq|up
  · rw [eq]; exact .refl
  have g := good_sub S.R S.hr0 S.hpar S.o S.g sub
  obtain ⟨hrs,_⟩ := g.2.2.1
  obtain ⟨_,_,path,n0,n1⟩ := child_segs S.R S.hr0 S.hpar S.o S.tri3 g hrs j
  refine S.follow_down ne lev x y rt la dst force (.child j .refl) af fb m side n0 n1 ?_
  intro z hz
  obtain ⟨_,p⟩ := path _ hz
  rw [← la]
  exact S.interior_above rt.1 (fun _ h => (rt.2.1 _ h).ge)
    (fun t ht => reg_sub S.R S.hr0 S.hpar S.o (good_sub S.R S.hr0 S.hpar S.o S.g rt.1)
      up t (onPath_interior S.hr0 S.hpar hrs p t ht))


variable {S} {a b : G.Dart} {j k : Fin 3}
    (N : S.Creator u) (M : S.Creator v)
    (ne : u ≠ v)
    (x : S.Bridge u A e) (y : S.Bridge v A f)
    (x' : S.Bridge u B a) (y' : S.Bridge v B b)

include N ne x x' y' in
theorem push_earlier (nf : (N.ch j).Sub F) (out : S.Outside v F) (lt : N.raw e < N.raw a) :
    S.Forces v u e F B := by
  intro s P d ch h fb m i ib pair
  have sub := (DTree.Sub.child j N.sub).trans (nf.trans h)
  have lev := x'.level.symm.trans y'.level
  have other := y'.touch sub (S.outside_sub ((DTree.Sub.child j N.sub).trans nf) out h) fb
  have pull := N.pull ne lev.ge x.src x'.src m (x'.mem sub fb) other (nf.trans h) lt
  by_contra no
  have g := good_sub S.R S.hr0 S.hpar S.o S.g sub
  obtain ⟨hrs,_⟩ := g.2.2.1
  exact ne (S.segment_unique (child_segs S.R S.hr0 S.hpar S.o S.tri3 g hrs i).2.2.2.1
    ((pull i).2 (x'.mem (.child i sub) ib) no) pair.1)

include N ne x x' y' in
theorem push_later (nf : (N.ch j).Sub F) (out : S.Outside v F) (lt : N.raw a < N.raw e) :
    S.Forces u v e F B := by
  intro s P d ch h fb m i ib pair
  have subF := (DTree.Sub.child j N.sub).trans nf
  have sub := subF.trans h
  have lev := x'.level.symm.trans y'.level
  have other := y'.touch sub (S.outside_sub subF out h) fb
  have pull := N.pull ne lev.ge x'.src x.src (x'.mem sub fb) m other (nf.trans h) lt
  by_contra no
  have g := good_sub S.R S.hr0 S.hpar S.o S.g sub
  obtain ⟨hrs,_⟩ := g.2.2.1
  exact ne (S.segment_unique (child_segs S.R S.hr0 S.hpar S.o S.tri3 g hrs i).2.2.2.2
    ((pull i).1 (x'.mem (.child i sub) ib) no) pair.2)

include N M ne x y x' y' in
theorem opposite (diff : A ≠ B) (nf : (N.ch j).Sub F) (mf : (M.ch k).Sub F)
    (fa : F.Sub A) (fb : F.Sub B) (l : N.raw e < N.raw a) (r : M.raw f < M.raw b) : False := by
  have lev := x.level.symm.trans y.level
  induction F with
  | leaf =>
    have sub := (DTree.Sub.child j N.sub).trans nf
    exact (good_sub S.R S.hr0 S.hpar S.o S.g sub).2 ⟨e,x.mem sub fa⟩
  | node s P d ch ih =>
    have sub := (DTree.Sub.child j N.sub).trans nf
    have ou := N.outside_below nf
    have ov := M.outside_below mf
    rcases sub_top fb with eq|⟨i,h⟩
    · rcases sub_top fa with eq'|⟨i,h⟩
      · exact diff (eq'.trans eq.symm)
      have sub' := DTree.Sub.child i sub
      have pair := S.sides sub ne ou ov
        (x.touch sub' (N.outside_below (.child i nf)) h)
        (y.touch sub' (M.outside_below (.child i mf)) h)
      apply ih i (.child i nf) (.child i mf) h
      rcases pair with p|p
      · exact S.follow_child ne lev x y x'.root x'.level x'.dest
          (push_later N ne x' x y nf ov l) sub (x'.mem sub fb) h p
      · exact S.follow_child ne.symm lev.symm y x y'.root y'.level y'.dest
          (push_later M ne.symm y' y x mf ou r) sub (y'.mem sub fb) h p
    · have sub' := DTree.Sub.child i sub
      have pair := S.sides sub ne ou ov
        (x'.touch sub' (N.outside_below (.child i nf)) h)
        (y'.touch sub' (M.outside_below (.child i mf)) h)
      refine ih i (.child i nf) (.child i mf) ?_ h
      rcases pair with p|p
      · exact S.follow_child ne lev x' y' y.root x.level y.dest
          (push_earlier M ne.symm y y' x' mf ou r) sub (y.mem sub fa) h p
      · exact S.follow_child ne.symm lev.symm y' x' x.root y.level x.dest
          (push_earlier N ne x x' y' nf ov l) sub (x.mem sub fa) h p

end Q33.PhaseC.Setup
