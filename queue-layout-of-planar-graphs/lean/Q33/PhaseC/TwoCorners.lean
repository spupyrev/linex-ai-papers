import Q33.PhaseC.FaceSplit

/-!
# Consistency at two corners (`lem:multi-p3t`, part ii)

Two incident components cannot appear in the same clockwise order at
the bottom and at another corner. This uses arbitrary contacts and
therefore applies to the first contacts in the two directed lists.
-/
namespace Q33.PhaseC.Setup
open SimpleGraph Classical P3T
variable {V : Type} [Fintype V] {G : SimpleGraph V} (S : Setup V G)
    {u v : S.T} {F A B : DTree G} {e f : G.Dart}
    {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    {a b : G.Dart} {key key' : V → V → ℕ}

namespace Creator
variable {S} (N : S.Creator u) (M : S.Creator v)

theorem node_ne (ne : u ≠ v) : N.node ≠ M.node := by
  cases N with
  | mk s P d ch sub hrs vert =>
    cases M with
    | mk s' P' d' ch' sub' hrs' vert' =>
      intro eq
      cases eq
      exact ne ((S.tri_rep u).symm.trans ((vert' _).mp ((vert _).mpr (S.tri_rep u))))

theorem later (ne : u ≠ v) (sub : N.node.Sub M.node)
    (num : N.Numbering key) (num' : M.Numbering key')
    (x : S.Bridge u A e) (y : S.Bridge v A f) (x' : S.Bridge u B a) (y' : S.Bridge v B b)
    (diff : A ≠ B) (mixed : S.Mixed e a f b)
    (lt : key e.fst e.snd < key a.fst a.snd)
    (lt' : key' f.fst f.snd < key' b.fst b.snd) : False := by
  obtain ⟨j,hj⟩ := (sub_top sub).resolve_left (Ne.symm (N.node_ne M ne))
  have out := N.outside_below hj
  have fa : M.node.Sub A := (DTree.Sub.child _ .refl).trans (y.below M)
  have fb : M.node.Sub B := (DTree.Sub.child _ .refl).trans (y'.below M)
  have me := x.mem M.sub fa
  have ma := x'.mem M.sub fb
  have g := good_sub S.R S.hr0 S.hpar S.o S.g N.sub
  have lift := reg_sub S.R S.hr0 S.hpar S.o (g.2.2.2 j) hj
  have p : N.block e = j := blk_eq S.R S.hr0 S.hpar S.o g (lift e me)
  have q : N.block a = j := blk_eq S.R S.hr0 S.hpar S.o g (lift a ma)
  have raw := N.same_clock num x.src x'.src (p.trans q.symm)
    (mixed.symm.imp (fun t => t.2.2) (fun t => ⟨t.1,t.2.1⟩)) lt
  by_cases same : M.block f = M.block b
  · have raw' := M.same_clock num' y.src y'.src same
      (mixed.imp (fun t => t.2.2) (fun t => ⟨t.1,t.2.1⟩)) lt'
    exact opposite N M ne x y x' y' diff ((DTree.Sub.child (M.block f) hj))
      .refl (y.below M) (by rw [same]; exact y'.below M) raw raw'
  have lev := x.level.symm.trans y.level
  have touch := x.touch M.sub out fa
  have other : ∃ z ∈ M.node.bdry.map (fun d => d.fst), S.tri z ≠ u := by
    by_contra! all'
    have L : ∀ z ∈ M.node.bdry.map (fun d => d.fst), S.L z = S.tlev v := by
      intro z hz; rw [← S.tlev_tri,all' _ hz,lev]
    obtain ⟨z,hz,_⟩ := touch
    have m := minLev_eq (fun z hz => (L z hz).ge) ⟨_,hz,L _ hz⟩
    exact Nat.succ_ne_self _ (M.tlev_eq.symm.trans m.symm)
  obtain ⟨z,hz,nz⟩ := other
  have low : S.tlev (S.tri z) ≤ S.tlev u := by rw [S.tlev_tri,lev]; exact (M.low_bdry hz).2
  have pull := N.pull nz.symm low x.src x'.src me ma (show S.Touch (S.tri z) M.node from ⟨_,hz,rfl⟩) hj raw
  have parts := node_parts S.R S.hr0 S.hpar S.o (good_sub S.R S.hr0 S.hpar S.o S.g M.sub)
  have ae := x.mem (.child _ M.sub) (y.below M)
  have ba := x'.mem (.child _ M.sub) (y'.below M)
  exact M.split_clock num' x y x' y' out (x.touch M.sub out fa) mixed same
    ((pull _).1 ae (fun m => same (parts.2.2.1 _ _ _ m ba)))
    ((pull _).2 ba (fun m => same (parts.2.2.1 _ _ _ ae m))) lt'


theorem clockwise (ne : u ≠ v)
    (num : N.Numbering key) (num' : M.Numbering key')
    (x : S.Bridge u A e) (y : S.Bridge v A f) (x' : S.Bridge u B a) (y' : S.Bridge v B b)
    (diff : A ≠ B) (mixed : S.Mixed e a f b)
    (lt : key e.fst e.snd < key a.fst a.snd) :
    key' b.fst b.snd < key' f.fst f.snd := by
  rcases lt_trichotomy (key' b.fst b.snd) (key' f.fst f.snd) with h|h|h
  · exact h
  · have eq := M.num_inj num' y'.src y.src h
    subst b
    exact (diff (congrArg Subtype.val (Option.some.inj (y.dest.symm.trans y'.dest)))).elim
  have s : N.node.Sub A := (DTree.Sub.child _ .refl).trans (x.below N)
  have t : M.node.Sub A := (DTree.Sub.child _ .refl).trans (y.below M)
  rcases laminar S.R S.hr0 S.hpar S.o S.g N.sub M.sub ⟨e,x.mem N.sub s,x.mem M.sub t⟩ with z|z
  · exact (N.later M ne z num num' x y x' y' diff mixed lt h).elim
  · exact (M.later N ne.symm z num' num y x y' x' diff mixed.symm h lt).elim

end Creator
end Q33.PhaseC.Setup
