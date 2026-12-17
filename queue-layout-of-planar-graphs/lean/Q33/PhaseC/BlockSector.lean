import Q33.PhaseC.SectorCut

/-!
# Contacts of a child component in a block (`lem:new-structure`)

The boundary of each child region has level at most that of the tripod.
A walk on the next level stays in one region. Thus all contacts of a
component use one block, where the separating-edge argument applies.
-/
namespace Q33.PhaseC.Setup.Creator
open SimpleGraph Classical PhaseB
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Setup V G} {u : S.T} (N : S.Creator u)

theorem tlev_eq : S.tlev u = minLev S.L N.node + 1 := N.level (S.tri_rep u)

theorem low_bdry {v : V} (h : v ∈ N.node.bdry.map (fun e => e.fst)) : S.Low u v := by
  refine ⟨?_, ?_⟩
  · intro tv
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    have out := excl_sub S.R S.hr0 S.hpar S.o S.g S.excl_root N.sub e he
    have inn : N.node.reg e = 1 := N.interior tv e rfl
    exact zero_ne_one (out.symm.trans inn)
  · rw [N.tlev_eq]
    exact (bdry_range S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g N.sub _ h).2

theorem child_level (j : Fin 3) {v : V} (h : v ∈ (N.ch j).bdry.map (fun e => e.fst)) :
    S.L v ≤ S.tlev u := by
  have g := good_sub S.R S.hr0 S.hpar S.o S.g N.sub
  rcases child_bdry_cases S.R S.hr0 S.hpar S.o S.hG S.tri3 g N.hrs j h with a|a
  · exact (N.low_bdry a.1).2
  · rw [← S.tlev_tri, (N.vertices _).mp a]

theorem high_interior {j : Fin 3} {e : G.Dart} (h : (N.ch j).reg e = 1)
    (l : S.tlev u < S.L e.snd) : Interior (N.ch j).reg e.snd := by
  have g := (good_sub S.R S.hr0 S.hpar S.o S.g N.sub).2.2.2 j
  have far := far_end S.R (good_inv S.R S.hr0 S.hpar S.o g) (good_D2 S.R S.hr0 S.hpar S.o g)
    (closed_of_good S.R S.hr0 S.hpar S.o g ⟨e,h⟩) h
  exact far.resolve_left (fun b => not_le.mpr l (N.child_level _ b))

theorem high_stays {j : Fin 3} {x y : V} (hi : Interior (N.ch j).reg x)
    (h : Via G (fun v => S.tlev u < S.L v) x y) : Interior (N.ch j).reg y := by
  obtain ⟨p, hp⟩ := h
  induction p with
  | nil => exact hi
  | @cons a b c ab w ih =>
    rw [Walk.support_cons] at hp
    have hw := fun z hz => hp z (List.mem_cons_of_mem _ hz)
    exact ih (N.high_interior (e := ⟨(a,b),ab⟩) (hi _ rfl) (hw b w.start_mem_support)) hw

theorem binding_mem {e : G.Dart} (ta : S.tri e.fst = u) (l : S.tlev u < S.L e.snd) :
    (N.ch (N.block e)).reg e = 1 := by
  have ne : S.tri e.snd ≠ u := fun h => l.ne (by rw [← S.tlev_tri, h])
  exact (N.child_or_boundary ta ne).resolve_right (fun b => not_le.mpr l (N.low_bdry b).2)

theorem binding_block {e f : G.Dart} (te : S.tri e.fst = u) (tf : S.tri f.fst = u)
    (le : S.tlev u < S.L e.snd) (same : (S.vtx e.snd).1 = (S.vtx f.snd).1) :
    N.block e = N.block f := by
  have l : S.L f.snd = S.L e.snd := by rw [S.vtx_lev, S.vtx_lev, same]
  have hi := N.high_interior (N.binding_mem te le) le
  have hi' := N.high_stays hi ((S.component_connected (Nat.zero_lt_of_lt le) same).mono
    (fun _ h => le.trans_eq h.symm))
  have f' := N.high_interior (N.binding_mem tf (le.trans_eq l.symm)) (le.trans_eq l.symm)
  have g := good_sub S.R S.hr0 S.hpar S.o S.g N.sub
  exact (node_parts S.R S.hr0 S.hpar S.o g).2.2.1 _ _ f.symm (hi' _ rfl) (f' _ rfl)

noncomputable abbrev chord (j : Fin 3) := bch S.R S.hr0 S.hpar N.hrs N.d j

theorem first_low (j : Fin 3) (h0 : 0 < (N.chord j).length) :
    S.Low u (N.chord j)[0].fst := by
  have g := good_sub S.R S.hr0 S.hpar S.o S.g N.sub
  have x := excl_sub S.R S.hr0 S.hpar S.o S.g S.excl_root N.sub
  obtain ⟨_, _, _, _, _, _, Y, _, k, _, _, _, _, _, h1, hc, -⟩ :=
    chord_fwd S.R S.hr0 S.hpar S.o g x j
  have eq : N.chord j = k :: (N.ch j).seg 2 := hc.symm
  have in1 : k ∈ (N.ch j).seg 1 := by rw [h1]; simp
  have e : (N.chord j)[0] = k := by simp [eq]
  rw [e]
  exact N.low_bdry ((child_segs S.R S.hr0 S.hpar S.o S.tri3 g N.hrs j).2.1 k in1)

theorem chord_mem (j : Fin 3) {e : G.Dart} (he : e ∈ N.chord j) : e ∈ (N.ch j).bdry := by
  have g := good_sub S.R S.hr0 S.hpar S.o S.g N.sub
  have x := excl_sub S.R S.hr0 S.hpar S.o S.g S.excl_root N.sub
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  exact bch_in S.R S.hr0 S.hpar S.o S.tri3 g x N.hrs j i hi

theorem sweep {j : Fin 3} (ne : ∃ e, (N.ch j).reg e = 1) :
    Sweep S.R (N.chord j) (N.ch j).reg := by
  have g := good_sub S.R S.hr0 S.hpar S.o S.g N.sub
  have x := excl_sub S.R S.hr0 S.hpar S.o S.g S.excl_root N.sub
  have gj := g.2.2.2 j
  have xj := excl_child S.R S.hr0 S.hpar S.o g x j
  obtain ⟨B, eb⟩ := good_bdry S.R S.hr0 S.hpar S.o gj ne
  have mem : ∀ i (h : i < (N.chord j).length), (N.chord j)[i] ∈ B.L :=
    fun _ _ => by rw [eb]; exact N.chord_mem j (List.getElem_mem _)
  have chain : (N.chord j).Chain' (fun a b => a.snd = b.fst) := bch_chain S.R S.hr0 S.hpar (d := N.d) N.hrs j
  refine ⟨chain, bch_inj S.R S.hr0 S.hpar S.o S.tri3 g N.hrs j,
    fun i h => B.ne_symm_of (mem (i+1) h) (mem i (by omega)),
    fun e he => xj e (N.chord_mem j he), ?_⟩
  intro i h e he
  have eq : (N.chord j)[i].snd = (N.chord j)[i+1].fst := by
    simpa using List.chain'_iff_get.mp chain i (by omega)
  exact wedge_iff S.R (good_inv S.R S.hr0 S.hpar S.o gj) B
    (by rw [eb]; exact good_D2 S.R S.hr0 S.hpar S.o gj) (by rw [eb]; exact xj)
    (mem i (by omega)) (mem (i+1) h) eq (he.trans eq)

theorem chord_tv (j : Fin 3) (i : ℕ) (hi : i+1 < (N.chord j).length) :
    S.tri (N.chord j)[i].snd = u :=
  (N.vertices _).mp (bch_tv S.R S.hr0 S.hpar S.tri3 N.hrs j i hi)

theorem block_or_chord {e : G.Dart} (t : S.tri e.fst = u) :
    (N.ch (N.block e)).reg e = 1 ∨ e ∈ N.chord (N.block e) := by
  have g := good_sub S.R S.hr0 S.hpar S.o S.g N.sub
  rcases (node_parts S.R S.hr0 S.hpar S.o g).1 e (N.interior t e rfl) with ⟨j,h⟩|h
  · left; unfold block; rwa [blk_eq S.R S.hr0 S.hpar S.o g h]
  right
  have hm : e ∈ [N.d, S.R.face N.d, S.R.face (S.R.face N.d)] := by
    simp only [ind, mem_orbit] at h
    split_ifs at h with hf
    · exact (sameFace_tri S.R S.tri3).mp hf
    · exact absurd h (by decide)
  obtain ⟨i, rfl⟩ : ∃ i : Fin 3, e = (S.R.face ^ (i : ℕ)) N.d := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, by simp [pow_two]⟩
  unfold block
  rw [t0_blk S.R S.hr0 S.hpar S.o S.tri3 g i]
  exact List.mem_append_right _ (List.mem_cons_self)

/-- A nonloop central face dart is last in the block, past all its
interior incidences. -/
theorem before_inside {j : Fin 3} {e f : G.Dart} (te : S.tri e.fst = u) (ne : S.tri e.snd ≠ u)
    (be : N.block e = j) (hf : OnC (N.chord j) (N.ch j).reg f)
    (lt : klex (keyC S.R (N.chord j) e) (keyC S.R (N.chord j) f)) :
    OnC (N.chord j) (N.ch j).reg e := by
  have g := good_sub S.R S.hr0 S.hpar S.o S.g N.sub
  have x := excl_sub S.R S.hr0 S.hpar S.o S.g S.excl_root N.sub
  have m := xdart_mem S.R S.hr0 S.hpar S.o S.tri3 S.hdeg S.hG g x N.hrs ((N.vertices e.fst).mpr te)
  change e.fst ∈ bxs S.R S.hr0 S.hpar N.hrs N.d (N.block e) at m
  rw [be] at m
  obtain ⟨i, hi, -, si, -⟩ := S.vix_dst N.hrs (e := e) (ch := N.ch) be m
  change i+1 < (N.chord j).length at hi
  refine ⟨⟨i, hi, si.symm⟩, ?_⟩
  have alt := N.block_or_chord te
  rw [be] at alt
  rcases alt with he|he
  · exact he
  obtain ⟨⟨k, hk, sk⟩, df⟩ := hf
  have W := N.sweep (j := j) ⟨_, df⟩
  obtain ⟨B, eb⟩ := good_bdry S.R S.hr0 S.hpar S.o (g.2.2.2 j) ⟨_, df⟩
  have eq : e = (N.chord j)[i+1] := B.eq_of_fst
    (by rw [eb]; exact N.chord_mem j he)
    (by rw [eb]; exact N.chord_mem j (List.getElem_mem _)) (si.symm.trans (W.cons i hi))
  have last : ¬ i+1+1 < (N.chord j).length := by
    intro h
    rw [eq] at ne
    exact ne (N.chord_tv _ _ h)
  rw [keyC_eq S.R W.inj (i := i) (by omega) si.symm, keyC_eq S.R W.inj (i := k) (by omega) sk] at lt
  have ik : i = k := by simp only [klex] at lt; omega
  subst k
  have r := (W.wedge i hi f sk).mp df
  rw [eq] at lt
  simp only [klex] at lt
  omega

theorem block_mono {e f : G.Dart} (lt : N.raw e < N.raw f) : N.block e ≤ N.block f := by
  have := lex3_lt lt
  exact Fin.le_def.mpr (this.elim le_of_lt (fun h => h.1.le))

theorem block_order {e f : G.Dart} {j : Fin 3} (te : S.tri e.fst = u) (tf : S.tri f.fst = u)
    (be : N.block e = j) (bf : N.block f = j) (lt : N.raw e < N.raw f) :
    klex (keyC S.R (N.chord j) e) (keyC S.R (N.chord j) f) :=
  (S.wkey_lt_iff N.sub N.hrs ((N.vertices _).mpr te) ((N.vertices _).mpr tf) be bf).mp lt

/-- **Child sector before the cyclic shift.** The two contacts have the
same block. A low incidence between them would separate a connected
component on the next level. -/
theorem raw_sector {a m b : G.Dart}
    (ta : S.tri a.fst = u) (tm : S.tri m.fst = u) (tb : S.tri b.fst = u)
    (nm : S.tri m.snd ≠ u) (high : S.tlev u < S.L a.snd) (same : (S.vtx a.snd).1 = (S.vtx b.snd).1)
    (l : N.raw a < N.raw m) (r : N.raw m < N.raw b) : S.tlev u < S.L m.snd := by
  by_contra! low
  have hb : S.tlev u < S.L b.snd := by rw [S.vtx_lev, ← same, ← S.vtx_lev]; exact high
  let j := N.block a
  have bj : N.block b = j := (N.binding_block ta tb high same).symm
  have mj : N.block m = j := le_antisymm ((N.block_mono r).trans_eq bj) (N.block_mono l)
  have ma : (N.ch j).reg a = 1 := N.binding_mem ta high
  have mb : (N.ch j).reg b = 1 := by rw [← bj]; exact N.binding_mem tb hb
  have oa := S.onC_block N.sub N.hrs j ma ((N.vertices _).mpr ta)
  have ob := S.onC_block N.sub N.hrs j mb ((N.vertices _).mpr tb)
  have am := N.block_order ta tm rfl mj l
  have bm := N.block_order tm tb mj bj r
  have om := N.before_inside tm nm mj ob bm
  have W := N.sweep (j := j) ⟨a, ma⟩
  have h0 : 0 < (N.chord j).length := by
    obtain ⟨i, hi, -⟩ := om.1
    omega
  have level : 0 < S.tlev u := by rw [N.tlev_eq]; omega
  have lo := S.low_connected level (a := m.snd) ⟨nm, low⟩ (N.first_low j h0)
  have hi := (S.component_connected (Nat.zero_lt_of_lt high) same).mono
    (Q := fun v => S.tlev u < S.L v) (fun _ h => high.trans_eq h.symm)
  refine W.separates S.hG S.euler (fun v => S.tri v = u) (S.Low u) (fun v => S.tlev u < S.L v)
    (fun _ t q => q.1 t) (fun v t h => h.ne (by rw [← S.tlev_tri, t]))
    (fun _ q => not_lt.mpr q.2) (N.chord_tv j) ?_ h0 oa om ob am bm ⟨nm, low⟩ lo hi
  intro e he
  have mem := N.chord_mem j he
  have g := (good_sub S.R S.hr0 S.hpar S.o S.g N.sub).2.2.2 j
  have cl := closed_of_good S.R S.hr0 S.hpar S.o g ⟨a,ma⟩
  exact ⟨not_lt.mpr (N.child_level j (List.mem_map_of_mem mem)),
    not_lt.mpr (N.child_level j (closed_snd_mem cl mem))⟩

/-- The chosen cut does not split the binding edges of any one child. -/
def Unsplit (st : ℕ) : Prop :=
  ∀ a b : G.Dart, S.tri a.fst = u → S.tri b.fst = u → S.tlev u < S.L a.snd →
    (S.vtx a.snd).1 = (S.vtx b.snd).1 → (N.index a < st ↔ N.index b < st)

theorem sector (st : ℕ) (hs : st < N.keys.card) (unsplit : N.Unsplit st) : N.Sector st := by
  intro a b c d e f ab cd ef ta tc te nd lb lf same le₁ le₂
  rcases le₁.eq_or_lt with eq|lt
  · obtain ⟨-, rfl⟩ := N.key_inj hs a b c d ⟨ab, .inl (S.bind_ne (by rw [lb, ← ta, S.tlev_tri]))⟩
      ⟨cd, .inl (tc.trans_ne nd.symm)⟩ ta tc eq
    exact lb.ge
  rcases le₂.eq_or_lt with eq|lt'
  · have h := N.key_inj hs c d e f ⟨cd, .inl (tc.trans_ne nd.symm)⟩
      ⟨ef, .inl (S.bind_ne (by rw [lf, ← te, S.tlev_tri]))⟩ tc te eq
    exact h.2.symm ▸ lf.ge
  rw [N.key_eq st ab, N.key_eq st cd, N.shift_order hs ta tc] at lt
  rw [N.key_eq st cd, N.key_eq st ef, N.shift_order hs tc te] at lt'
  have high : S.tlev u < S.L b := by omega
  have eq := unsplit ⟨(a,b),ab⟩ ⟨(e,f),ef⟩ ta te high same
  rcases lt with l|⟨l, p⟩ <;> rcases lt' with r|⟨r,q⟩
  · omega
  · omega
  · omega
  · exact N.raw_sector ta tc te nd high same p q

theorem root_rotation (hr : RootT S.L N.node) : S.Link u (N.key 0) N.keys.card :=
  N.root_link hr (N.sector 0 N.card_pos (by intro a b _ _ _ _; simp))

end Q33.PhaseC.Setup.Creator
