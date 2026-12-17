import Q33.PhaseC.Traverse

/-!
# Reading across children (`sec:new-assignment`)

At a split the earlier dart exits through the second boundary run of
its child, the later dart through the first. This also handles a central
dart between the two children.
-/
namespace Q33.PhaseC.Setup
open SimpleGraph Classical P3T
variable {V : Type} [Fintype V] {G : SimpleGraph V} (S : Setup V G)
    {u v : S.T} {F A B : DTree G} {e f : G.Dart}
    {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}

def Pull (u : S.T) (ch : Fin 3 → DTree G) (e f : G.Dart) :=
  ∀ j, ((ch j).reg e = 1 → (ch j).reg f ≠ 1 → S.Segment u (ch j) 1) ∧
    ((ch j).reg f = 1 → (ch j).reg e ≠ 1 → S.Segment u (ch j) 0)

theorem pull_rs (sub : S.t₀.Sub (.node s P d ch))
    (hXint : S.Outside u (.node s P d ch))
    (touch : S.Touch u (.node s P d ch))
    (nonmono : ∃ v ∈ (DTree.node s P d ch).bdry.map (fun e => e.fst), ¬ S.AtT u v)
    {Dt : G.Dart → F2} (hDt : Dt ∈ Inv S.R) (Bt : Bdry G) (hDtB : D2 Dt = listChain Bt.L)
    (xDt : ∀ b ∈ Bt.L, Dt b = 0) (subD : ∀ e, s e = 1 → Dt e = 1)
    (C : List G.Dart) (chC : C.Chain' fun a b : G.Dart => a.snd = b.fst)
    (CDt : ∀ i (h : i < C.length), C[i] ∈ Bt.L) (cinj : ChordInj C)
    (hX : ∀ i (h : i + 1 < C.length), S.AtT u C[i].snd)
    {lo hi : ℕ} (T : TSC C (DTree.node s P d ch).bdry (S.AtT u) lo hi) :
    RS S.R C Dt id (fun _ => True) (S.Pull u ch) s := by
  have g := good_sub S.R S.hr0 S.hpar S.o S.g sub
  have x := excl_sub S.R S.hr0 S.hpar S.o S.g S.excl_root sub
  have hseg : ∀ i, ∀ b ∈ P i, ∀ d ∈ P i, S.AtT u b.fst → S.AtT u d.fst :=
    fun i b hb d hd tv => S.segment_own sub (i := i) hb tv d hd
  obtain ⟨hrs,A,B,C',k,Y,k₀,eR,hrun,hk,hs1,hs2,hP,clc,hhead,_,_,unif,c,r1,r0⟩ :=
    x_runs S.R S.hr0 S.hpar S.o S.tri3 g x (S.AtT u) hseg touch nonmono
  have htrip : ∀ c, ∀ b ∈ (ch c).seg 2, ¬ S.AtT u b.fst := by
    intro c b hb tv
    obtain ⟨_,path⟩ := (child_segs S.R S.hr0 S.hpar S.o S.tri3 g hrs c).2.2.1 b hb
    exact hXint _ tv (onPath_interior S.hr0 S.hpar hrs path)
  have parts := node_parts S.R S.hr0 S.hpar S.o g
  have ih : ∀ j, RS S.R C Dt id (fun _ => True) (S.Pull u ch) (ch j).reg := by
    intro j e f _ _ a b _ _ _ _ i
    exact ⟨fun m no => (no ((parts.2.2.1 j i e a m) ▸ b)).elim,
      fun m no => (no ((parts.2.2.1 j i f b m) ▸ a)).elim⟩
  let side (z : Fin 3) (e : G.Dart) := ∀ i, (ch i).reg e = 1 → S.Segment u (ch i) z
  have center (z q : Fin 3) : side z ((S.R.face ^ (q : ℕ)) d) := by
    intro i m
    have on : ind (orbit S.R d) ((S.R.face ^ (q : ℕ)) d) = 1 := by
      unfold ind; rw [if_pos ((mem_orbit S.R).mpr ⟨_,rfl⟩)]
    exact (zero_ne_one ((parts.2.1 _ _ m).symm.trans on)).elim
  have cross {e f} (a : side 1 e) (b : side 0 f) : S.Pull u ch e f :=
    fun j => ⟨fun m _ => a j m,fun m _ => b j m⟩
  have pieces := seg_in_runs S.R S.hr0 S.hpar S.tri3 hrs hrun hk hs1 hs2 hP hhead
  have left {e : G.Dart} {j} (m : (ch j).reg e = 1)
      (h : ∀ a ∈ ![A,B,C'] (k j + 1), S.AtT u a.fst) : side 1 e := by
    intro i b
    obtain rfl := parts.2.2.1 j i e m b
    intro a ha
    obtain ⟨z,hz,eq⟩ := (pieces _).2 a ha
    rw [← eq]; exact h _ hz
  have right {e : G.Dart} {j} (m : (ch j).reg e = 1)
      (h : ∀ a ∈ ![A,B,C'] (k j), S.AtT u a.fst) : side 0 e := by
    intro i b
    obtain rfl := parts.2.2.1 j i e m b
    exact fun a ha => h _ ((pieces _).1 a ha)
  have a {e} (m : (ch (c+1)).reg e = 1) := left m (by rw [hk]; exact r1)
  have b {e} (m : (ch c).reg e = 1) := right m r1
  rcases unif (k c+1) with r2|r2
  · refine nsl2 S.R S.hr0 S.hpar S.o S.tri3 g x hrs hDt Bt hDtB xDt subD (S.AtT u) C chC CDt cinj hX T
      hXint hseg htrip nonmono eR hrun hk hs1 hs2 hP hhead clc c r1 r0 r2 (ih _) (ih _) (ih _) ?_
    intro e f _ _ _ _ _
    have a' {e} (m : (ch c).reg e = 1) := left m r2
    have b' {e} (m : (ch (c-1)).reg e = 1) := right m (by
      have h := hk (c-1); rw [sub_add_cancel] at h; rw [← h]; exact r2)
    rintro (⟨p,q⟩|⟨p,q⟩|⟨p,rfl⟩|⟨p,rfl⟩)
    · apply cross
      · rcases p with m|rfl
        · exact a m
        · exact center _ _
      · rcases q with m|rfl|m
        · exact b m
        · exact center _ _
        · exact b' m
    · refine cross ?_ (b' q)
      rcases p with m|rfl
      · exact a' m
      · exact center _ _
    · exact cross (a p) (center _ _)
    · exact cross (a' p) (center _ _)
  · refine nsl1 S.R S.hr0 S.hpar S.o S.tri3 g x hrs hDt Bt hDtB xDt subD (S.AtT u) C chC CDt cinj hX T
      hXint hseg htrip nonmono eR hrun hk hs1 hs2 hP hhead c r1 r0 r2 (ih _) (ih _) ?_ ?_
    · exact fun _ _ _ _ p q _ _ _ => cross (a p) (b q)
    · exact fun _ => ⟨fun _ _ p _ _ _ => cross (a p) (center _ _),
        fun _ _ q _ _ _ => cross (center _ _) (b q)⟩


namespace Creator
variable {S} (N : S.Creator u) {j : Fin 3}
theorem outside_below (fa : (N.ch j).Sub A) : S.Outside u A :=
  S.outside_sub (.child j N.sub) (fun _ t => N.outside_child t j) fa

theorem pull (ne : u ≠ v) (lev : S.tlev v ≤ S.tlev u)
    (te : S.tri e.fst = u) (tf : S.tri f.fst = u)
    (me : s e = 1) (mf : s f = 1) (other : S.Touch v (.node s P d ch))
    (fa : (N.ch j).Sub (.node s P d ch)) (lt : N.raw e < N.raw f) : S.Pull u ch e f := by
  have g := good_sub S.R S.hr0 S.hpar S.o S.g N.sub
  have x := excl_sub S.R S.hr0 S.hpar S.o S.g S.excl_root N.sub
  have gj := g.2.2.2 j
  have xj := excl_child S.R S.hr0 S.hpar S.o g x j
  have sub := (DTree.Sub.child j N.sub).trans fa
  have lift := reg_sub S.R S.hr0 S.hpar S.o gj fa
  have a := lift e me
  have b := lift f mf
  obtain ⟨B,eb⟩ := good_bdry S.R S.hr0 S.hpar S.o gj ⟨_,b⟩
  obtain ⟨lo,hi,ts⟩ := N.descend_tsc (A := .node s P d ch) ne lev te me other fa
  have rs := S.pull_rs sub (N.outside_below fa) (S.contact_touch sub (N.outside_below fa) te me)
    (S.not_mono sub ne lev other .refl) (good_inv S.R S.hr0 S.hpar S.o gj) B
    (by rw [eb]; exact good_D2 S.R S.hr0 S.hpar S.o gj)
    (by rw [eb]; exact xj) lift _ (bch_chain S.R S.hr0 S.hpar N.hrs j)
    (by rw [eb]; exact bch_in S.R S.hr0 S.hpar S.o S.tri3 g x N.hrs j)
    (bch_inj S.R S.hr0 S.hpar S.o S.tri3 g N.hrs j) (N.chord_tv j) ts
  exact rs e f (S.onC_block N.sub N.hrs j a ((N.vertices _).mpr te))
    (S.onC_block N.sub N.hrs j b ((N.vertices _).mpr tf)) me mf
    (N.block_order te tf (blk_eq S.R S.hr0 S.hpar S.o g a)
      (blk_eq S.R S.hr0 S.hpar S.o g b) lt) trivial trivial (fun eq => lt.ne (congrArg N.raw eq))

end Creator
end Q33.PhaseC.Setup
