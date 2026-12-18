import Q33.PhaseC.TowerSetup

/-!
# Vertices of the tower

Every vertex has a vertex of the tower (`Setup.vtx`): its component and its
address there. Outer vertices are the three vertices of the outer triangle.
The tower vertex is constant on tripods and determines the tripod.
-/
namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V}

namespace Setup
variable (S : Setup V G)

/-- Addresses of the outer vertices in the outer triangle. -/
noncomputable def outerAddr (v : V) : E3 :=
  if v = S.o.fst then .inr [] else if v = S.o.snd then .inr [0] else .inr [0, 0]

/-- The place of a vertex in the tower. -/
noncomputable def vtx (v : V) : S.K × E3 :=
  match place S.R S.hr0 S.hpar S.L S.t₀ none v with
  | some (c, q) => (if h : S.IsRoot c then some ⟨c, h⟩ else none, .inr q)
  | none => (none, S.outerAddr v)

theorem vtx_int {v : V} (hv : Interior S.t₀.reg v) :
    ∃ c q, ∃ h : S.IsRoot c, S.vtx v = (some ⟨c, h⟩, .inr q) ∧
      AtE S.R S.hr0 S.hpar S.L S.t₀ c v (.inr q) ∧ place S.R S.hr0 S.hpar S.L S.t₀ none v = some (c, q) := by
  obtain ⟨c, q, hc, hat, hp⟩ := place_some S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 S.rootT hv
  have hp' : place S.R S.hr0 S.hpar S.L S.t₀ none v = some (c, q) := hp
  have hc' : S.IsRoot c := hc
  refine ⟨c, q, hc', ?_, hat, hp'⟩
  unfold vtx; rw [hp']; simp only; rw [dif_pos hc']

theorem place_out {v : V} (hv : ¬ Interior S.t₀.reg v) : place S.R S.hr0 S.hpar S.L S.t₀ none v = none := by
  have g := S.g
  cases ht : S.t₀ with
  | leaf s P => rfl
  | node s P d ch =>
    rw [ht] at g hv
    obtain ⟨hrs, -⟩ := g.2.2.1
    have hpn : ¬ ∃ i, OnPath S.hr0 S.hpar hrs (corner S.R d i) v := fun ⟨i, h⟩ =>
      hv (onPath_interior S.hr0 S.hpar hrs h)
    have nc : ∀ j, ¬ Interior (ch j).reg v := fun j h =>
      hv fun e he => child_reg_sub S.R S.hr0 S.hpar S.o g j e (h e he)
    simp only [place, dif_pos hrs, if_neg hpn, if_neg (nc 0), if_neg (nc 1), if_neg (nc 2)]

theorem vtx_out {v : V} (hv : ¬ Interior S.t₀.reg v) : S.vtx v = (none, S.outerAddr v) := by
  unfold vtx; rw [S.place_out hv]

/-- Tripods have constant places. -/
theorem place_tri {u v : V} (hu : Interior S.t₀.reg u) (h : S.own u = S.own v) :
    place S.R S.hr0 S.hpar S.L S.t₀ none u = place S.R S.hr0 S.hpar S.L S.t₀ none v := by
  obtain ⟨s, P, d, ch, hsub, hrs, hpu, hou⟩ := node_of S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g hu
  have hpv := same_node S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g hsub hrs (h.symm.trans hou)
  obtain ⟨ctx, hc⟩ := place_sub S.R S.hr0 S.hpar S.o S.hdeg S.hG (L := S.L) S.g hsub
  rw [hc u (onPath_interior S.hr0 S.hpar hrs hpu), hc v (onPath_interior S.hr0 S.hpar hrs hpv)]
  simp only [place, dif_pos hrs, if_pos (⟨_, hpu⟩ : ∃ i, OnPath S.hr0 S.hpar hrs (corner S.R d i) u),
    if_pos (⟨_, hpv⟩ : ∃ i, OnPath S.hr0 S.hpar hrs (corner S.R d i) v)]

theorem own_int {u v : V} (hu : Interior S.t₀.reg u) (h : S.own u = S.own v) : Interior S.t₀.reg v := by
  by_contra hv
  have e := h
  unfold own Q33.PhaseC.own at e
  rw [if_pos hu, if_neg hv] at e
  cases e

/-- **Tower vertices are constant on tripods.** -/
theorem vtx_tri {u v : V} (h : S.own u = S.own v) : S.vtx u = S.vtx v := by
  by_cases hu : Interior S.t₀.reg u
  · obtain ⟨c, q, hc, hu1, -, hp⟩ := S.vtx_int hu
    obtain ⟨c', q', hc', hv1, -, hp'⟩ := S.vtx_int (S.own_int hu h)
    rw [hu1, hv1]
    rw [S.place_tri hu h] at hp
    rw [hp] at hp'
    cases hp'
    rfl
  · have hv : ¬ Interior S.t₀.reg v := fun hv => hu (S.own_int hv h.symm)
    have e := h
    unfold own Q33.PhaseC.own at e
    rw [if_neg hu, if_neg hv] at e
    cases e; rfl

end Setup
end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V}

namespace Setup
variable (S : Setup V G)

theorem reg_eq : S.t₀.reg = inner S.R S.o := S.hreg

theorem outer_of {v : V} (hv : ¬ Interior S.t₀.reg v) : v = S.o.fst ∨ v = S.o.snd ∨ v = (S.R.face S.o).snd := by
  rw [S.reg_eq, interior_inner S.R S.tri3] at hv
  push_neg at hv; exact hv

theorem outer_distinct : S.o.fst ≠ S.o.snd ∧ S.o.snd ≠ (S.R.face S.o).snd ∧ S.o.fst ≠ (S.R.face S.o).snd := by
  have nd := (outer_closed S.R S.tri3 S.o).2.2.2
  have f1 : (S.R.face S.o).fst = S.o.snd := face_fst' S.R S.o
  have f2 : (S.R.face (S.R.face S.o)).fst = (S.R.face S.o).snd := face_fst' S.R _
  simp only [List.map_cons, List.map_nil, f1, f2, List.nodup_cons, List.mem_cons, List.mem_singleton,
    not_or, List.not_mem_nil, not_false_eq_true, and_true, List.nodup_nil] at nd
  exact ⟨nd.1.1, nd.2, nd.1.2⟩

/-- **Tower vertices determine tripods.** -/
theorem vtx_inj {u v : V} (h : S.vtx u = S.vtx v) : S.own u = S.own v := by
  by_cases hu : Interior S.t₀.reg u <;> by_cases hv : Interior S.t₀.reg v
  · obtain ⟨c, q, hc, hu1, hat, -⟩ := S.vtx_int hu
    obtain ⟨c', q', hc', hv1, hat', -⟩ := S.vtx_int hv
    rw [hu1, hv1] at h
    simp only [Prod.mk.injEq, Option.some.injEq, Subtype.mk.injEq, Sum.inr.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact atE_same S.R S.hr0 S.hpar S.o S.hdeg S.hG S.g hat hat'
  · obtain ⟨c, q, hc, hu1, -⟩ := S.vtx_int hu
    rw [hu1, S.vtx_out hv] at h; simp at h
  · obtain ⟨c, q, hc, hv1, -⟩ := S.vtx_int hv
    rw [hv1, S.vtx_out hu] at h; simp at h
  · rw [S.vtx_out hu, S.vtx_out hv] at h
    simp only [Prod.mk.injEq, true_and] at h
    obtain ⟨d1, d2, d3⟩ := S.outer_distinct
    have huv : u = v := by
      unfold outerAddr at h
      rcases S.outer_of hu with rfl|rfl|rfl <;> rcases S.outer_of hv with rfl|rfl|rfl <;>
        simp_all [Ne.symm d1, Ne.symm d2, Ne.symm d3]
    rw [huv]

/-- **The level of a tripod is the level of its component.** -/
theorem vtx_lev (v : V) : S.L v = S.clev (S.vtx v).1 := by
  by_cases hv : Interior S.t₀.reg v
  · obtain ⟨c, q, hc, h1, hat, -⟩ := S.vtx_int hv
    rw [h1]
    simp only [clev]
    rcases hat with ⟨⟨s, P, d, ch, hrs, i, rfl, hi⟩, -, hsub, -⟩|⟨N, p, eL, eR, iL, iR, hrel, ⟨s, P, d, ch, hrs, i, rfl, hi⟩, -⟩
    · exact lev_tri S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g hsub hrs hi
    · have hs := (slot_root S.R S.hr0 S.hpar hrel).1.trans (slot_sub S.R S.hr0 S.hpar hrel)
      exact (lev_tri S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g hs hrs hi).trans
        (congrArg (· + 1) (slot_min S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 hrel))
  · rw [S.vtx_out hv]
    simp only [clev]
    have hb : v ∈ S.t₀.bdry.map (fun e => e.fst) := by
      unfold DTree.bdry; rw [S.hseg]
      rcases S.outer_of hv with rfl|rfl|rfl
      · simp [rootSeg]
      · simp [rootSeg, face_fst' S.R S.o]
      · simp [rootSeg, face_fst' S.R (S.R.face S.o)]
    exact root_levels S.R S.hG S.o S.hr0 S.hpar S.g v hb

end Setup
end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V}

namespace Setup
variable (S : Setup V G)

/-- Tripods: the labels of vertices. -/
abbrev T := Set.range S.own

/-- The tripod of a vertex. -/
noncomputable def tri (v : V) : S.T := ⟨S.own v, v, rfl⟩

/-- A vertex of a tripod. -/
noncomputable def rep (t : S.T) : V := Classical.choose t.2

theorem own_rep (t : S.T) : S.own (S.rep t) = t.1 := Classical.choose_spec t.2

theorem tri_rep (t : S.T) : S.tri (S.rep t) = t := Subtype.ext (S.own_rep t)

/-- The tower vertex of a tripod. -/
noncomputable def tv (t : S.T) : S.K × E3 := S.vtx (S.rep t)

theorem tv_tri (v : V) : S.tv (S.tri v) = S.vtx v := S.vtx_tri (S.own_rep _)

theorem tv_inj {s t : S.T} (h : S.tv s = S.tv t) : s = t := by
  apply Subtype.ext
  rw [← S.own_rep s, ← S.own_rep t]
  exact S.vtx_inj h

/-- The global order of tower vertices. -/
def vlt (x y : S.K × E3) : Prop := S.tower.lt x y

theorem vlt_irrefl (x : S.K × E3) : ¬ S.vlt x x := by
  rintro (h|⟨-, h⟩)
  · exact lt_irrefl _ h
  · exact tlt_irrefl _ _ h

theorem vlt_trans {x y z : S.K × E3} (h1 : S.vlt x y) (h2 : S.vlt y z) : S.vlt x z := by
  rcases h1 with h1|⟨e1, h1⟩ <;> rcases h2 with h2|⟨e2, h2⟩
  · exact .inl (lt_trans h1 h2)
  · rw [e2] at h1; exact .inl h1
  · rw [← e1] at h2; exact .inl h2
  · refine .inr ⟨e1.trans e2, ?_⟩
    rw [← e1] at h2
    exact tlt_trans _ h1 h2

theorem vlt_total {x y : S.K × E3} (h : x ≠ y) : S.vlt x y ∨ S.vlt y x := by
  by_cases hk : x.1 = y.1
  · have hx : x.2 ≠ y.2 := fun e => h (Prod.ext hk e)
    rcases tlt_total (S.tower.C x.1).aug.H hx with q|q
    · exact .inl (.inr ⟨hk, q⟩)
    · right; refine .inr ⟨hk.symm, ?_⟩; rw [← hk]; exact q
  · have hr : S.tower.rank x.1 ≠ S.tower.rank y.1 := fun e => hk (S.tower.rank_inj _ _ e)
    rcases lt_or_gt_of_ne hr with q|q
    · exact .inl (.inl q)
    · exact .inr (.inl q)

/-- Positions of tripods in the global order. -/
noncomputable def pos (t : S.T) : ℕ := (Finset.univ.filter fun t' => S.vlt (S.tv t') (S.tv t)).card

theorem pos_lt {s t : S.T} (h : S.vlt (S.tv s) (S.tv t)) : S.pos s < S.pos t := by
  apply Finset.card_lt_card
  refine ⟨fun x hx => ?_, fun hs => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact S.vlt_trans hx h
  · have : s ∈ Finset.univ.filter fun t' => S.vlt (S.tv t') (S.tv t) := by simp [h]
    have := hs this
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact S.vlt_irrefl _ this

theorem pos_lt_iff {s t : S.T} : S.pos s < S.pos t ↔ S.vlt (S.tv s) (S.tv t) := by
  refine ⟨fun h => ?_, S.pos_lt⟩
  by_cases e : s = t
  · rw [e] at h; exact absurd h (lt_irrefl _)
  · have ne : S.tv s ≠ S.tv t := fun h' => e (S.tv_inj h')
    rcases S.vlt_total ne with q|q
    · exact q
    · exact absurd (S.pos_lt q) (by omega)

theorem pos_inj : Function.Injective S.pos := by
  intro s t h
  by_contra e
  have ne : S.tv s ≠ S.tv t := fun h' => e (S.tv_inj h')
  rcases S.vlt_total ne with q|q
  · exact absurd (S.pos_lt q) (by omega)
  · exact absurd (S.pos_lt q) (by omega)

/-- Levels of tripods. -/
noncomputable def tlev (t : S.T) : ℕ := S.L (S.rep t)

/-- Ranks of components of tripods. -/
noncomputable def tcomp (t : S.T) : ℕ := S.tower.rank (S.tv t).1

theorem tlev_tv (t : S.T) : S.tlev t = S.clev (S.tv t).1 := S.vtx_lev _

theorem lev_mono {s t : S.T} (h : S.pos s < S.pos t) : S.tlev s ≤ S.tlev t := by
  rw [S.pos_lt_iff] at h
  rw [S.tlev_tv, S.tlev_tv]
  rcases h with h|⟨e, -⟩
  · by_contra hc
    push_neg at hc
    exact absurd (S.tower.rank_lev _ _ hc) (by omega)
  · rw [e]

theorem comp_mono {s t : S.T} (h : S.pos s < S.pos t) : S.tcomp s ≤ S.tcomp t := by
  rw [S.pos_lt_iff] at h
  unfold tcomp
  rcases h with h|⟨e, -⟩
  · exact h.le
  · rw [e]

end Setup
end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (d_out : G.Dart) (hdeg : ∀ v : V, ∃ e : G.Dart, e.fst = v) (hG : G.Connected)
  (tri3 : ∀ e, (R.face ^ 3) e = e)

include tri3 in
/-- **Vertices of a tripod on the chord pieces.** A vertex on the path of corner
`j` or `j + 1` lies on the chord piece of child `j`. -/
theorem seg2_paths {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (g : Good R hr0 hpar d_out (.node s P d ch)) (hrs : ¬ Interior s r) (j : Fin 3) {v : V}
    (hv : OnPath hr0 hpar hrs (corner R d j) v ∨ OnPath hr0 hpar hrs (corner R d (j + 1)) v) :
    v ∈ ((ch j).seg 2).map (fun e => e.fst) := by
  obtain ⟨-, -, ⟨hrs', step⟩, -⟩ := g
  obtain ⟨A, B', C, hA, hB, hC, eR, iA, iB, iC, -, hd, tri, d12, d23, d13, X, Y, T₀, LX, L₃, LY, L₂, L₀,
    L₁, -, -, -, -, -, kids⟩ := step
  obtain ⟨-, -, -, -, -, -, -, -, -, kk, X₁, Y₁, Y₂, k₀, hP, hY, -, -, -, ori⟩ := kids j
  set x := (R.face ^ (j : ℕ)) d with hx
  -- the corners of child `j`
  have cf : corner R d j = x.fst ∧ corner R d (j + 1) = x.snd := by
    have f1 : (R.face d).fst = d.snd := face_fst' R d
    have f2 : (R.face (R.face d)).fst = (R.face d).snd := face_fst' R _
    have s3 : (R.face (R.face d)).snd = d.fst := by
      have := face_fst' R (R.face (R.face d))
      rw [show R.face (R.face (R.face d)) = (R.face ^ 3) d from rfl, tri3] at this
      exact this.symm
    fin_cases j
    · exact ⟨rfl, rfl⟩
    · exact ⟨by simp [hx, f1, corner], by simp [hx, corner]⟩
    · exact ⟨by simp [hx, pow_two, f2, corner], by simp [hx, pow_two, s3, corner]⟩
  rw [cf.1, cf.2] at hv
  have hvi : Interior s v := by rcases hv with h|h <;> exact onPath_interior hr0 hpar hrs h
  -- `v` is a vertex of the chord, not its first one
  have inC : v ∈ (chordOf hr0 hpar hrs x).map (fun e => e.fst) := by
    rw [chordOf_fsts]
    rcases hv with ⟨k, hk, rfl⟩|⟨k, hk, rfl⟩
    · rcases Nat.eq_zero_or_pos k with rfl|kp
      · exact List.mem_append_right _ List.mem_cons_self
      · apply List.mem_append_left
        rw [List.mem_reverse]
        have hl : k - 1 < (pathTo hr0 hpar hrs x.fst).length := by rw [pathTo_length]; omega
        refine List.mem_map.mpr ⟨_, List.getElem_mem hl, ?_⟩
        have := (upDarts_get hpar x.fst (hitN hr0 hpar hrs x.fst) (iter_ne_root hr0 hpar hrs x.fst) (k - 1)
          (by rw [upDarts_length]; omega)).2
        unfold pathTo
        rw [this]; congr 1; omega
    · apply List.mem_append_right; apply List.mem_cons_of_mem
      have hl : k < (pathTo hr0 hpar hrs x.snd).length := by rw [pathTo_length]; exact hk
      exact List.mem_map.mpr ⟨_, List.getElem_mem hl, (upDarts_get hpar x.snd _ _ k hl).1⟩
  have notHead : v ≠ ((chordOf hr0 hpar hrs x).head (chordOf_ne hr0 hpar hrs x)).fst := by
    rw [chordOf_head]; intro e; rw [e] at hvi; exact hit_not_interior hr0 hpar hrs x.fst hvi
  have notLast : v ≠ ((chordOf hr0 hpar hrs x).getLast (chordOf_ne hr0 hpar hrs x)).snd := by
    rw [chordOf_last]; intro e; rw [e] at hvi; exact hit_not_interior hr0 hpar hrs x.snd hvi
  rcases ori with ⟨e, -, -⟩|⟨e, -, -⟩
  · -- reversed chord
    have : v ∈ (revWalk (chordOf hr0 hpar hrs x)).tail.map (fun e => e.fst) := by
      rw [List.map_tail, revWalk_fsts, List.tail_reverse]
      apply List.mem_reverse.mpr
      have hC : chordOf hr0 hpar hrs x ≠ [] := chordOf_ne hr0 hpar hrs x
      rw [chain_snds_eq (chordOf_chain hr0 hpar hrs x) hC, List.dropLast_concat]
      rw [fsts_cons' _ hC, List.mem_cons] at inC
      exact inC.resolve_left notHead
    rw [← e] at this; simpa using this
  · -- the chord itself
    have : v ∈ (chordOf hr0 hpar hrs x).tail.map (fun e => e.fst) := by
      obtain ⟨c₀, rest, hc⟩ := List.exists_cons_of_ne_nil (chordOf_ne hr0 hpar hrs x)
      have hh : ((chordOf hr0 hpar hrs x).head (chordOf_ne hr0 hpar hrs x)).fst = c₀.fst := by simp [hc]
      rw [hc] at inC ⊢
      simp only [List.map_cons, List.mem_cons, List.tail_cons] at inC ⊢
      rcases inC with h|h
      · exact absurd (h.trans hh.symm) notHead
      · exact h
    rw [← e] at this; simpa using this

end Q33.PhaseC
