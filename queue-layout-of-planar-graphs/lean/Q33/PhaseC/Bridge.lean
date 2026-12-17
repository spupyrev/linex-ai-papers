import Q33.PhaseC.Pull

/-!
# Two corners incident with the same component (`lem:multi-p3t`)
-/
namespace Q33.PhaseC.Setup
open SimpleGraph Classical P3T
variable {V : Type} [Fintype V] {G : SimpleGraph V} (S : Setup V G)
    {u v : S.T} {F A B : DTree G} {e f : G.Dart}
    {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}

structure Bridge (u : S.T) (A : DTree G) (e : G.Dart) : Prop where
  src : S.tri e.fst = u
  up : S.L e.snd = S.L e.fst + 1
  root : S.IsRoot A
  dest : (S.vtx e.snd).1 = some ⟨A,root⟩

namespace Bridge
variable {S} (a : S.Bridge u A e)
include a

theorem level : minLev S.L A = S.tlev u := by
  have h := S.vtx_lev e.snd
  rw [a.dest,a.up,← S.tlev_tri,a.src] at h
  exact Nat.succ.inj h.symm

theorem high : S.tlev u < S.L e.snd := by rw [a.up,← S.tlev_tri,a.src]; omega

theorem mem (sub : S.t₀.Sub F) (fa : F.Sub A) : F.reg e = 1 := by
  rw [← good_inv S.R S.hr0 S.hpar S.o (good_sub S.R S.hr0 S.hpar S.o S.g sub) e]
  exact S.root_inside sub fa a.dest _ (face_fst' S.R e)

theorem touch (sub : S.t₀.Sub F) (out : S.Outside u F) (fa : F.Sub A) : S.Touch u F :=
  S.contact_touch sub out a.src (a.mem sub fa)

theorem below (N : S.Creator u) : (N.ch (N.block e)).Sub A := by
  have no : ¬ A.Sub N.node := by
    intro h
    have inn : Interior A.reg e.fst := fun b hb =>
      reg_sub S.R S.hr0 S.hpar S.o (good_sub S.R S.hr0 S.hpar S.o S.g a.root.1)
        h b (N.interior a.src b hb)
    have gt := S.interior_above a.root.1 (fun _ m => (a.root.2.1 _ m).ge) inn
    rw [a.level,← S.tlev_tri,a.src] at gt
    exact lt_irrefl _ gt
  have sub := (laminar S.R S.hr0 S.hpar S.o S.g N.sub a.root.1
    ⟨e,N.interior a.src e rfl,a.mem a.root.1 .refl⟩).resolve_right no
  rcases sub_top sub with eq|⟨j,hj⟩
  · exact (no (eq.symm ▸ DTree.Sub.refl)).elim
  · have eq : N.block e = j := blk_eq S.R S.hr0 S.hpar S.o
      (good_sub S.R S.hr0 S.hpar S.o S.g N.sub) (a.mem (.child j N.sub) hj)
    rwa [eq]

end Bridge

theorem segment_unique {j} (nz : F.seg j ≠ []) (a : S.Segment u F j) (b : S.Segment v F j) : u = v := by
  obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ nz
  exact (show S.tri _ = u from a z hz).symm.trans (b z hz)

theorem touch_side (sub : S.t₀.Sub (.node s P d ch)) (out : S.Outside u (.node s P d ch))
    {j} (t : S.Touch u (ch j)) : S.Segment u (ch j) 0 ∨ S.Segment u (ch j) 1 := by
  obtain ⟨_,m,t⟩ := t
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp m
  simp only [DTree.bdry,List.mem_append] at hz
  rcases hz with (h|h)|h
  · exact .inl (S.segment_own (.child j sub) h t)
  · exact .inr (S.segment_own (.child j sub) h t)
  · have g := good_sub S.R S.hr0 S.hpar S.o S.g sub
    obtain ⟨hrs,_⟩ := g.2.2.1
    obtain ⟨_,p⟩ := (child_segs S.R S.hr0 S.hpar S.o S.tri3 g hrs j).2.2.1 z h
    exact (out _ t (onPath_interior S.hr0 S.hpar hrs p)).elim

def PairSides (u v : S.T) (F : DTree G) := S.Segment u F 0 ∧ S.Segment v F 1

theorem sides (sub : S.t₀.Sub (.node s P d ch)) (ne : u ≠ v)
    (ou : S.Outside u (.node s P d ch)) (ov : S.Outside v (.node s P d ch))
    {j} (a : S.Touch u (ch j)) (b : S.Touch v (ch j)) :
    S.PairSides u v (ch j) ∨ S.PairSides v u (ch j) := by
  have g := good_sub S.R S.hr0 S.hpar S.o S.g sub
  obtain ⟨hrs,_⟩ := g.2.2.1
  obtain ⟨_,_,_,n0,n1⟩ := child_segs S.R S.hr0 S.hpar S.o S.tri3 g hrs j
  rcases S.touch_side sub ou a with a|a <;> rcases S.touch_side sub ov b with b|b
  · exact (ne (S.segment_unique n0 a b)).elim
  · exact .inl ⟨a,b⟩
  · exact .inr ⟨b,a⟩
  · exact (ne (S.segment_unique n1 a b)).elim


/-- If both old corners survive into a child of a three-run region they
retain their order. -/
theorem keep_sides (sub : S.t₀.Sub (.node s P d ch)) (ne : u ≠ v)
    (side : S.PairSides u v (.node s P d ch))
    (no : Label (.node s P d ch) 2 (fun w => ¬ S.AtT u w ∧ ¬ S.AtT v w))
    (full : ∀ i, P i ≠ []) {j}
    (next : S.PairSides u v (ch j) ∨ S.PairSides v u (ch j)) : S.PairSides u v (ch j) := by
  apply next.resolve_right
  intro flip
  have g := good_sub S.R S.hr0 S.hpar S.o S.g sub
  have x := excl_sub S.R S.hr0 S.hpar S.o S.g S.excl_root sub
  obtain ⟨hrs,X,Y,Z,k,Y₁,k₀,_,_,_,_,_,hall,hr,hk,h1,h2,hp,head,_⟩ :=
    node_cyc S.R S.hr0 S.hpar S.o S.tri3 g x
  obtain ⟨rfl,rfl,rfl⟩ := hall (full 0) (full 1) (full 2)
  have pieces := seg_in_runs S.R S.hr0 S.hpar S.tri3 hrs hr hk h1 h2 hp head j
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ (hp j)
  have m := pieces.1 a ha
  obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil _ (child_segs S.R S.hr0 S.hpar S.o S.tri3 g hrs j).2.2.2.2
  obtain ⟨z,hz,eq⟩ := pieces.2 b hb
  generalize k j = i at m hz
  fin_cases i
  · exact ne ((show S.tri a.fst = u from side.1 a m).symm.trans (flip.1 a ha))
  · exact (no z hz).1 (eq.symm ▸ flip.2 b hb)
  · exact (no a m).2 (flip.1 a ha)

end Q33.PhaseC.Setup
