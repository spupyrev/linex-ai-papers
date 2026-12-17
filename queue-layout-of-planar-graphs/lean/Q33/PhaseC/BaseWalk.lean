import Q33.PhaseC.NodeWalk

/-!
# Level neighbours at a component root (`lem:multi-p3t`)

The component root is on track zero. Its level neighbours and outgoing
bindings all belong to the upper interval. A level neighbour lies in the
slot of its incident block. The block number and the relative in-order
within that block give exactly the in-order of its address.
-/

namespace Q33.PhaseC.Setup
open SimpleGraph Classical P3T PhaseB
variable {V : Type} [Fintype V] {G : SimpleGraph V} (S : Setup V G)

theorem level_span {a b : V} (ab : G.Adj a b) (n : S.tri a ≠ S.tri b) (l : S.L b = S.L a) :
    Sp (S.hx (S.vtx a)) (S.hx (S.vtx b)) := by
  obtain ⟨eq, edge⟩ := S.level_model ab n l.symm
  unfold hx
  rw [← eq]
  rcases edge with e|e
  · exact GC.edges_sp _ _ e
  · exact sp_symm (GC.edges_sp _ _ e)

theorem level_pos {a b : V} (ab : G.Adj a b) (n : S.tri a ≠ S.tri b) (l : S.L b = S.L a) :
    S.pos (S.tri a) < S.pos (S.tri b) ↔ S.hx (S.vtx a) < S.hx (S.vtx b) := by
  have eq := (S.level_model ab n l.symm).1
  have sp := S.level_span ab n l
  unfold Sp hx at sp
  rw [S.pos_lt_iff, S.tv_tri, S.tv_tri]
  unfold hx
  rw [← eq] at sp ⊢
  constructor
  · intro h
    rcases S.vlt_tlt h eq with h|⟨e, -⟩
    · exact h
    · omega
  · exact fun h => .inr ⟨eq, .inl h⟩

namespace Creator
variable {S} {u : S.T} (N : S.Creator u)

abbrev node : DTree G := .node N.s N.P N.d N.ch

theorem interior {a : V} (ta : S.tri a = u) : Interior N.s a := by
  obtain ⟨_, h⟩ := (N.vertices a).mpr ta
  exact onPath_interior S.hr0 S.hpar N.hrs h

theorem level {a : V} (ta : S.tri a = u) : S.L a = minLev S.L N.node + 1 := by
  obtain ⟨_, h⟩ := (N.vertices a).mpr ta
  exact lev_tri S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g N.sub N.hrs h

theorem root_address (hr : RootT S.L N.node) {a : V} (ta : S.tri a = u) :
    AtE S.R S.hr0 S.hpar S.L S.t₀ N.node a (.inr []) :=
  .inl ⟨by
    obtain ⟨i, h⟩ := (N.vertices a).mpr ta
    exact ⟨_, _, _, _, N.hrs, i, rfl, h⟩, rfl, N.sub, fun _ hx => hr _ (List.mem_map_of_mem hx)⟩

theorem root_height (hr : RootT S.L N.node) {a : V} (ta : S.tri a = u) :
    S.hx (S.vtx a) = 0 := by
  obtain ⟨_, e⟩ := S.vtx_atE (N.root_address hr ta)
  rw [e]; rfl

theorem root_noM (hr : RootT S.L N.node) {a b : V} (e : G.Adj a b)
    (ta : S.tri a = u) : ¬ S.IsM a b := by
  have zero := N.root_height hr ta
  rintro (⟨n, l, lt⟩|⟨l, cl⟩)
  · have := (S.level_pos e.symm n.symm l.symm).mp lt
    omega
  · obtain ⟨_, _, _, -, ha, -, lt, -⟩ :=
      S.bind_low_corner e (S.bind_ne l) l (by omega)
    unfold hx at zero
    rw [ha] at zero
    exact Nat.not_lt_zero _ (lt.trans_eq zero)

/-- The dart opposite a corner of the central triangle can leave the
tripod only for the boundary of its region. -/
theorem child_or_boundary {e : G.Dart} (ta : S.tri e.fst = u) (nb : S.tri e.snd ≠ u) :
    (N.ch (blk S.R N.d N.ch e)).reg e = 1 ∨
      e.snd ∈ N.node.bdry.map (fun a => a.fst) := by
  have g := good_sub S.R S.hr0 S.hpar S.o S.g N.sub
  have part := node_parts S.R S.hr0 S.hpar S.o g
  rcases part.1 e (N.interior ta e rfl) with ⟨j, hj⟩|h
  · left; rwa [blk_eq S.R S.hr0 S.hpar S.o g hj]
  right
  obtain ⟨cl, -⟩ := node_closed S.R S.hr0 S.hpar S.o S.hdeg S.hG g
  apply nbr_on_bdry S.R g.1.1 g.1.2.1 cl (N.interior ta) e.adj.symm
  intro hi
  have hm : e ∈ [N.d, S.R.face N.d, S.R.face (S.R.face N.d)] := by
    simp only [ind, mem_orbit] at h
    split_ifs at h with hf
    · exact (sameFace_tri S.R S.tri3).mp hf
    · exact absurd h (by decide)
  obtain ⟨i, ei⟩ : ∃ i : Fin 3, e = (S.R.face ^ (i : ℕ)) N.d := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm|hm|hm
    · exact ⟨0, hm⟩
    · exact ⟨1, hm⟩
    · exact ⟨2, by rw [hm]; simp [pow_two]⟩
  have ec := (congrArg (fun f : G.Dart => f.snd) ei).trans (corner_face S.R S.tri3 i).2
  apply nb
  apply (N.vertices _).mp
  rw [ec] at hi ⊢
  refine ⟨i+1, 0, Nat.pos_of_ne_zero ?_, rfl⟩
  intro h0
  have no := hit_not_interior S.hr0 S.hpar N.hrs (corner S.R N.d (i+1))
  unfold hit at no
  rw [h0] at no
  exact no hi

noncomputable def block (e : G.Dart) := blk S.R N.d N.ch e

theorem block_seg {e : G.Dart} (ta : S.tri e.fst = u) :
    (N.ch (N.block e)).seg 2 ≠ [] := by
  have g := good_sub S.R S.hr0 S.hpar S.o S.g N.sub
  have x := excl_sub S.R S.hr0 S.hpar S.o S.g S.excl_root N.sub
  have m := xdart_mem S.R S.hr0 S.hpar S.o S.tri3 S.hdeg S.hG g x N.hrs ((N.vertices e.fst).mpr ta)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hc, -⟩ :=
    chord_fwd S.R S.hr0 S.hpar S.o g x (N.block e)
  intro nil
  unfold bxs bch at m
  unfold block at hc nil
  rw [← hc, nil] at m
  simp at m

theorem root_slot (hr : RootT S.L N.node) {e : G.Dart} (ta : S.tri e.fst = u) :
    SlotRel S.R S.hr0 S.hpar S.L S.t₀ N.node (N.ch (N.block e)) [N.block e]
      (.inr []) (.inr []) 2 2 :=
  .root _ N.sub N.hrs (fun _ hx => hr _ (List.mem_map_of_mem hx)) (N.block_seg ta)

theorem root_neighbor (hr : RootT S.L N.node) {e : G.Dart}
    (ta : S.tri e.fst = u) (nb : S.tri e.snd ≠ u) (l : S.L e.snd = S.tlev u) :
    (N.ch (N.block e)).reg e = 1 ∧ ∃ q, AtE S.R S.hr0 S.hpar S.L S.t₀ N.node
      e.snd (.inr (N.block e :: q)) := by
  have lev : S.L e.snd = minLev S.L N.node + 1 := by
    exact l.trans ((congrArg S.tlev ta.symm).trans ((S.tlev_tri _).trans (N.level ta)))
  have m : (N.ch (N.block e)).reg e = 1 :=
    (N.child_or_boundary ta nb).resolve_right (fun b => by have := hr _ b; omega)
  have a := N.root_address hr ta
  have n : S.own e.fst ≠ S.own e.snd := S.tri_ne (fun eq => nb (eq.symm.trans ta))
  obtain ⟨addr, atb, -⟩ := S.nbr_item (S.atE_root a) [] (.inr []) (.inr []) a e.adj n
    (by rw [l, ← ta, S.tlev_tri])
  have gj := (good_sub S.R S.hr0 S.hpar S.o S.g N.sub).2.2.2 (N.block e)
  have far := far_end S.R (good_inv S.R S.hr0 S.hpar S.o gj) (good_D2 S.R S.hr0 S.hpar S.o gj)
    (closed_of_good S.R S.hr0 S.hpar S.o gj ⟨e, m⟩) m
  refine ⟨m, ?_⟩
  rcases S.slot_addr (N.root_slot hr ta) far lev atb with rfl|rfl|⟨q, rfl⟩
  · exact (n ((S.atE_X a atb).mp rfl).symm).elim
  · exact (n ((S.atE_X a atb).mp rfl).symm).elim
  · exact ⟨q, atb⟩

/-- The same-level neighbours in the walk at a root are in uniform
in-order, including comparisons across different blocks. -/
theorem root_inorder (hr : RootT S.L N.node) {e f : G.Dart}
    (ta : S.tri e.fst = u) (tc : S.tri f.fst = u) (nb : S.tri e.snd ≠ u) (nd : S.tri f.snd ≠ u)
    (lb : S.L e.snd = S.tlev u) (ld : S.L f.snd = S.tlev u) (ne : S.tri e.snd ≠ S.tri f.snd)
    (lt : N.raw e < N.raw f) : bef3 (S.vtx e.snd).2 (S.vtx f.snd).2 := by
  obtain ⟨me, p, ap⟩ := N.root_neighbor hr ta nb lb
  obtain ⟨mf, q, aq⟩ := N.root_neighbor hr tc nd ld
  obtain ⟨hc, ep⟩ := S.vtx_atE ap
  obtain ⟨_, eq⟩ := S.vtx_atE aq
  rw [ep, eq]
  have be : N.block e ≤ N.block f := by
    have h := lt
    simp only [raw, wkey, Prod.Lex.lt_iff, ofLex_toLex] at h
    exact Fin.le_def.mpr (h.elim le_of_lt (fun z => z.1.le))
  change in3 (N.block e :: p) (N.block f :: q)
  rw [in3]
  rcases be.eq_or_lt with same|less
  · rw [if_pos same]
    rw [← same] at mf aq eq
    have ne' : p ≠ q := by
      rintro rfl
      exact ne (Subtype.ext (S.vtx_inj (ep.trans eq.symm)))
    obtain ⟨_, hv⟩ := (N.vertices _).mpr ta
    have r := S.rs_block N.sub N.hrs hv hc (N.root_address hr ta) _ (N.root_slot hr ta) (.inl rfl)
    have ev := (N.vertices _).mpr ta
    have fv := (N.vertices _).mpr tc
    have a := r e f (S.onC_block N.sub N.hrs _ me ev) (S.onC_block N.sub N.hrs _ mf fv) me mf
      ((S.wkey_lt_iff N.sub N.hrs ev fv rfl same.symm).mp lt)
    have oi (x : V) (t : List (Fin 3)) (h : S.vtx x = (some ⟨N.node,hc⟩, .inr (N.block e :: t))) :
        S.oi hc [N.block e] (.inr []) (.inr []) x = some (.inr t) := by
      simp [Setup.oi, h, lc]
    beta_reduce at a
    rw [oi _ _ ep, oi _ _ eq, lc_L] at a
    obtain ⟨x, y, ex, ey, bf⟩ := a ⟨_, rfl, by simp⟩ ⟨_, rfl, by simp⟩ (by simp [ne'])
    cases ex; cases ey; exact bf
  · rw [if_neg less.ne]; exact less

theorem key_zero_lt {a b c d : V} (ab : G.Adj a b) (cd : G.Adj c d)
    (ta : S.tri a = u) (tc : S.tri c = u) :
    N.key 0 a b < N.key 0 c d ↔ N.raw ⟨(a,b), ab⟩ < N.raw ⟨(c,d), cd⟩ := by
  have z : 0 < N.keys.card := Nat.zero_lt_of_lt (N.index_lt (e := ⟨(a,b),ab⟩) ta)
  rw [N.key_eq _ ab, N.key_eq _ cd, N.shift_order z ta tc]
  simp

theorem root_compare (hr : RootT S.L N.node) {a b c d : V} (ab : G.Adj a b) (cd : G.Adj c d)
    (ta : S.tri a = u) (tc : S.tri c = u) (nb : S.tri b ≠ u) (nd : S.tri d ≠ u)
    (lb : S.L b = S.tlev u) (ld : S.L d = S.tlev u) (ne : S.tri b ≠ S.tri d)
    (lt : N.key 0 a b < N.key 0 c d) :
    bef3 (S.tv (S.tri b)).2 (S.tv (S.tri d)).2 := by
  rw [S.tv_tri, S.tv_tri]
  exact N.root_inorder hr ta tc nb nd lb ld ne ((N.key_zero_lt ab cd ta tc).mp lt)

theorem key_bound {a b : V} (ab : G.Adj a b) (ta : S.tri a = u) (st : ℕ) :
    N.key st a b < N.keys.card := by
  rw [N.key_eq _ ab]
  exact Nat.mod_lt _ (Nat.zero_lt_of_lt (N.index_lt (e := ⟨(a,b),ab⟩) ta))

theorem root_track (hr : RootT S.L N.node) {a b : V} (ab : G.Adj a b)
    (ta : S.tri a = u) (nb : u ≠ S.tri b) (lb : S.L b = S.tlev u) :
    S.hx (S.tv (S.tri b)) = (S.tcls u (S.tri b)).val + 1 := by
  have s := S.level_span ab (ta.trans_ne nb) (lb.trans ((congrArg S.tlev ta.symm).trans (S.tlev_tri a)))
  have l : S.tlev u = S.tlev (S.tri b) := by rw [S.tlev_tri, lb]
  have h : S.hx (S.tv u) = 0 := by
    have e := N.root_height hr ta
    rwa [← S.tv_tri, ta] at e
  rw [← S.tv_tri a, ← S.tv_tri b, ta, h] at s
  rw [tcls, if_pos l, lcls, h]
  unfold Sp at s
  rcases s with s|s|s|s
  · rw [if_pos (Or.inl s)]
    exact s.symm
  · exact (Nat.succ_ne_zero _ s).elim
  · rw [← s]; rfl
  · exact (Nat.succ_ne_zero _ s).elim

theorem card_pos : 0 < N.keys.card := by
  obtain ⟨e, he⟩ := S.hdeg (S.rep u)
  exact Nat.zero_lt_of_lt (N.index_lt (e := e) (by rw [he, S.tri_rep]))

/-- A sector is the part of the link between two contacts of one child.
There is no nonloop level or backward edge in it (`lem:new-structure`). -/
def Sector (st : ℕ) : Prop :=
  ∀ a b c d e f, G.Adj a b → G.Adj c d → G.Adj e f →
    S.tri a = u → S.tri c = u → S.tri e = u → S.tri d ≠ u →
    S.L b = S.tlev u + 1 → S.L f = S.tlev u + 1 → (S.vtx b).1 = (S.vtx f).1 →
    N.key st a b ≤ N.key st c d → N.key st c d ≤ N.key st e f → S.tlev u + 1 ≤ S.L d

/-- At component roots all nonloop level incidences are in the upper
interval. Use the initial block order without a shift. -/
theorem root_link (hr : RootT S.L N.node) (sector : N.Sector 0) :
    S.Link u (N.key 0) N.keys.card where
  inj := N.key_inj N.card_pos
  arc := N.key_arc N.card_pos
  upper _ _ ab ta _ := N.key_bound ab ta 0
  lower _ _ ab ta hm := (N.root_noM hr ab ta hm).elim
  contig X a b c d e f ab cd ef ta tc te nb nd lb ld tf h₁ h₂ mem := by
    cases X with
    | mb => exact absurd (N.key_bound ef te 0) (not_lt.mpr mem)
    | t =>
      by_contra ne
      have bf := N.root_compare hr ab cd ta tc nb nd lb ld (Ne.symm ne) h₁
      have df := N.root_compare hr cd ef tc te nd (tf.trans_ne nb) ld
        ((S.same_level tf).trans lb) (fun eq => ne (eq.trans tf)) h₂
      rw [tf] at df
      exact bef3_asymm _ _ bf df
  level X a b c d ab cd ta tc nb nd lb ld cl ne mem lt := by
    cases X with
    | mb => exact absurd (N.key_bound cd tc 0) (not_lt.mpr mem)
    | t =>
      have bf := N.root_compare hr ab cd ta tc nb.symm nd.symm lb ld ne lt
      have h₁ := S.comp_edge ab (ta.trans_ne nb) (by rw [ta, S.tlev_tri, lb])
      have h₂ := S.comp_edge cd (tc.trans_ne nd) (by rw [tc, S.tlev_tri, ld])
      rw [ta] at h₁
      rw [tc] at h₂
      have eq := h₁.symm.trans h₂
      have he : S.hx (S.tv (S.tri b)) = S.hx (S.tv (S.tri d)) := by
        rw [N.root_track hr ab ta nb lb, N.root_track hr cd tc nd ld, cl]
      unfold hx at he
      rw [← eq] at he
      exact S.pos_lt (.inr ⟨eq, .inr ⟨he, bf⟩⟩)
  sector := sector
  outer hz := by
    have := N.level (S.tri_rep u)
    change S.L (S.rep u) = 0 at hz
    omega

end Creator
end Q33.PhaseC.Setup
