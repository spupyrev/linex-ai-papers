import Q33.PhaseC.SlotKinds

/-!
# Shape of the walk inside a block

In a block where the tripod `x` is the right end, level neighbours below `x`
come before those above it along the walk (and symmetrically).
-/

namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V}

namespace Setup
variable (S : Setup V G)

/-- Darts of a block at tripod vertices start on its chord. -/
theorem onC_block {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (hsub : S.t₀.Sub (.node s P d ch)) (hrs : ¬ Interior s S.o.fst) (j : Fin 3) {e : G.Dart}
    (he : (ch j).reg e = 1) (htv : TV S.R S.hr0 S.hpar hrs d e.fst) :
    OnC (bch S.R S.hr0 S.hpar hrs d j) (ch j).reg e := by
  have gN := good_sub S.R S.hr0 S.hpar S.o S.g hsub
  have xN := excl_sub S.R S.hr0 S.hpar S.o S.g S.excl_root hsub
  have hj := blk_eq S.R S.hr0 S.hpar S.o gN he
  have m := xdart_mem S.R S.hr0 S.hpar S.o S.tri3 S.hdeg S.hG gN xN hrs htv
  rw [hj] at m
  obtain ⟨i, hi, -, si, -⟩ := S.vix_dst hrs hj m
  exact ⟨⟨i, hi, si.symm⟩, he⟩

/-- Items of level neighbours. -/
theorem nbr_item {c₀ : DTree G} (hc₀ : S.IsRoot c₀) (p : List (Fin 3)) (eL eR : E3)
    {x₀ b : V} {ax : E3} (hat : AtE S.R S.hr0 S.hpar S.L S.t₀ c₀ x₀ ax)
    (hadj : G.Adj x₀ b) (hown : S.own x₀ ≠ S.own b) (hl : S.L x₀ = S.L b) :
    ∃ a, AtE S.R S.hr0 S.hpar S.L S.t₀ c₀ b a ∧ S.oi hc₀ p eL eR b = some (lc p eL eR a) := by
  obtain ⟨hcx, ex⟩ := S.vtx_atE hat
  have lm := S.level_model hadj (fun e => hown (congrArg Subtype.val e)) hl
  rw [ex] at lm
  by_cases hbi : Interior S.t₀.reg b
  · obtain ⟨c, q, hc, eb, atb, -⟩ := S.vtx_int hbi
    rw [eb] at lm
    have : c = c₀ := by
      have := congrArg (fun k : S.K => Option.map Subtype.val k) lm.1; simpa using this.symm
    subst this
    exact ⟨_, atb, S.oi_atE hc₀ p eL eR atb⟩
  · rw [S.vtx_out hbi] at lm; cases lm.1

end Setup
end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V}

theorem apex_lt_right {a b : ℕ} (h : apex a b < b) : a < b := by
  unfold apex at h; split_ifs at h <;> omega

theorem apex_lt_left {a b : ℕ} (h : apex a b < a) : b < a := by
  unfold apex at h; split_ifs at h <;> omega

namespace Setup
variable (S : Setup V G)

/-- Vertices of a tripod share its address. -/
theorem atE_tri {c₀ : DTree G} {x₀ u : V} {ax : E3} (hat : AtE S.R S.hr0 S.hpar S.L S.t₀ c₀ x₀ ax)
    (hxi : Interior S.t₀.reg x₀) (h : S.own u = S.own x₀) : AtE S.R S.hr0 S.hpar S.L S.t₀ c₀ u ax := by
  have hui : Interior S.t₀.reg u := S.own_int hxi h.symm
  obtain ⟨c, q, hc, eu, atu, -⟩ := S.vtx_int hui
  obtain ⟨_, ex⟩ := S.vtx_atE hat
  have := S.vtx_tri h
  rw [eu, ex] at this
  simp only [Prod.mk.injEq] at this
  obtain ⟨e1, e2⟩ := this
  have : c = c₀ := by have := congrArg (fun k : S.K => Option.map Subtype.val k) e1; simpa using this
  subst this; rw [← e2]; exact atu

/-- **Lower items first** in a block where the tripod is the right end. -/
theorem lower_first {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (hsub : S.t₀.Sub (.node s P d ch)) (hrs : ¬ Interior s S.o.fst) {x₀ : V} {i : Fin 3}
    (hx₀ : OnPath S.hr0 S.hpar hrs (corner S.R d i) x₀)
    {c₀ : DTree G} (hc₀ : S.IsRoot c₀) {ax : E3} (hat : AtE S.R S.hr0 S.hpar S.L S.t₀ c₀ x₀ ax)
    (j : Fin 3) {p : List (Fin 3)} {eL eR : E3} {iL iR : Fin 3}
    (hB : SlotRel S.R S.hr0 S.hpar S.L S.t₀ c₀ (ch j) p eL eR iL iR) (hR : ax = eR) (hne : eL ≠ eR)
    {e e' : G.Dart} (he : (ch j).reg e = 1) (he' : (ch j).reg e' = 1)
    (hxe : S.own e.fst = S.own x₀) (hxe' : S.own e'.fst = S.own x₀)
    (hl : S.L e.snd = S.L x₀) (hl' : S.L e'.snd = S.L x₀)
    (hn : S.own e.snd ≠ S.own x₀) (hn' : S.own e'.snd ≠ S.own x₀) (hbb : S.own e.snd ≠ S.own e'.snd)
    (hlt : S.wkey hrs d ch e < S.wkey hrs d ch e')
    {a a' : E3} (ha : AtE S.R S.hr0 S.hpar S.L S.t₀ c₀ e.snd a)
    (ha' : AtE S.R S.hr0 S.hpar S.L S.t₀ c₀ e'.snd a')
    (low : (toGC S.R S.hr0 S.hpar S.L c₀).aug.H a' < (toGC S.R S.hr0 S.hpar S.L c₀).aug.H ax) :
    (toGC S.R S.hr0 S.hpar S.L c₀).aug.H a < (toGC S.R S.hr0 S.hpar S.L c₀).aug.H ax := by
  have gN := good_sub S.R S.hr0 S.hpar S.o S.g hsub
  have hxi : Interior S.t₀.reg x₀ := fun f hf =>
    reg_sub S.R S.hr0 S.hpar S.o S.g hsub f (onPath_interior S.hr0 S.hpar hrs hx₀ f hf)
  have hse := slot_ends_out S.R S.hr0 S.hpar hB
  have tv : ∀ f : G.Dart, S.own f.fst = S.own x₀ → TV S.R S.hr0 S.hpar hrs d f.fst :=
    fun f h => (S.tv_own hsub hrs hx₀ _).mpr h
  -- the far ends are in the block
  have inBlk : ∀ f : G.Dart, (ch j).reg f = 1 →
      f.snd ∈ (ch j).bdry.map (fun e => e.fst) ∨ Interior (ch j).reg f.snd := by
    intro f hf
    have gj := gN.2.2.2 j
    exact far_end S.R (good_inv S.R S.hr0 S.hpar S.o gj) (good_D2 S.R S.hr0 S.hpar S.o gj)
      (closed_of_good S.R S.hr0 S.hpar S.o gj ⟨f, hf⟩) hf
  have levc : ∀ f : G.Dart, S.L f.snd = S.L x₀ → S.L f.snd = minLev S.L c₀ + 1 := by
    intro f h; rw [h, S.X_lev hat rfl]
  have addr : ∀ (f : G.Dart), (ch j).reg f = 1 → S.L f.snd = S.L x₀ → ∀ {a : E3},
      AtE S.R S.hr0 S.hpar S.L S.t₀ c₀ f.snd a → a = eL ∨ a = eR ∨ ∃ q, a = .inr (p ++ q) :=
    fun f hf hlf _ h => S.slot_addr hB (inBlk f hf) (levc f hlf) h
  -- not the tripod itself
  have ne_ax : ∀ {f : G.Dart} {a : E3}, S.own f.snd ≠ S.own x₀ →
      AtE S.R S.hr0 S.hpar S.L S.t₀ c₀ f.snd a → a ≠ ax := by
    intro f a h ha e; subst e; exact h ((S.atE_X hat ha).mp rfl)
  -- the items
  have ia : S.oi hc₀ p eL eR e.snd = some (lc p eL eR a) := S.oi_atE hc₀ p eL eR ha
  have ia' : S.oi hc₀ p eL eR e'.snd = some (lc p eL eR a') := S.oi_atE hc₀ p eL eR ha'
  have lcR : lc p eL eR eR = .inl true := lc_R (Ne.symm hne)
  have lcL : lc p eL eR eL = .inl false := lc_L p eL eR
  -- the relevant cases of an address
  have cases_a : ∀ {f : G.Dart} {a : E3}, (ch j).reg f = 1 → S.L f.snd = S.L x₀ →
      S.own f.snd ≠ S.own x₀ → AtE S.R S.hr0 S.hpar S.L S.t₀ c₀ f.snd a →
      a = eL ∨ ∃ q, a = .inr (p ++ q) := by
    intro f a hf hlf hnf haf
    rcases addr f hf hlf haf with h|h|h
    · exact .inl h
    · exact absurd (h.trans hR.symm) (ne_ax hnf haf)
    · exact .inr h
  -- the walk order gives the in-order of items
  have rs := S.rs_block hsub hrs hx₀ hc₀ hat j hB (.inr hR)
  have ord : ordI (some (lc p eL eR a)) (some (lc p eL eR a')) := by
    rw [← ia, ← ia']
    have hj := blk_eq S.R S.hr0 S.hpar S.o gN he
    have hj' := blk_eq S.R S.hr0 S.hpar S.o gN he'
    refine rs e e' (S.onC_block hsub hrs j he (tv e hxe)) (S.onC_block hsub hrs j he' (tv e' hxe')) he he'
      ((S.wkey_lt_iff hsub hrs (tv e hxe) (tv e' hxe') hj hj').mp hlt) ?_ ?_ ?_
    · beta_reduce; rw [ia, hR, lcR]
      refine ⟨_, rfl, ?_⟩
      rcases cases_a he hl hn ha with rfl|⟨q, rfl⟩
      · rw [lcL]; simp
      · rw [lc_sub hse]; simp
    · beta_reduce; rw [ia', hR, lcR]
      refine ⟨_, rfl, ?_⟩
      rcases cases_a he' hl' hn' ha' with rfl|⟨q, rfl⟩
      · rw [lcL]; simp
      · rw [lc_sub hse]; simp
    · beta_reduce; rw [ia, ia']
      intro h
      apply hbb
      have h' := Option.some.inj h
      have aa : a = a' := by
        rcases cases_a he hl hn ha with rfl|⟨q, rfl⟩ <;> rcases cases_a he' hl' hn' ha' with rfl|⟨q', rfl⟩
        · rfl
        · rw [lcL, lc_sub hse] at h'; cases h'
        · rw [lcL, lc_sub hse] at h'; cases h'
        · rw [lc_sub hse, lc_sub hse] at h'; cases h'; rfl
      subst aa
      exact atE_same S.R S.hr0 S.hpar S.o S.hdeg S.hG S.g ha ha'
  obtain ⟨u, u', eu, eu', hbef⟩ := ord
  cases eu; cases eu'
  -- the later item is the root of the block
  have atx' := S.atE_tri hat hxi hxe'
  rcases cases_a he' hl' hn' ha' with rfl|⟨q', rfl⟩
  · rw [lcL] at hbef
    rcases cases_a he hl hn ha with rfl|⟨q, rfl⟩
    · rw [lcL] at hbef; exact absurd hbef (bef3_irrefl _)
    · rw [lc_sub hse] at hbef; simp [bef3] at hbef
  · have bn' := (S.block_nbr hB hne atx' (S.own_int hxi hxe'.symm) e'.adj
      (fun h => hn' (h.symm.trans hxe'))
      (by rw [hl', S.X_lev hat hxe', S.X_lev hat rfl]) ha').1 hR
    rcases bn' with rfl|⟨q'', rfl, hup⟩
    · -- root of the block, below `x`: the earlier item is the other end
      have hroot := slot_hgt S.R S.hr0 S.hpar hB []
      obtain ⟨-, -, k3⟩ := GT.aug_own (toGT S.R S.hr0 S.hpar S.L (ch j))
        ((toGC S.R S.hr0 S.hpar S.L c₀).aug.H eL) ((toGC S.R S.hr0 S.hpar S.L c₀).aug.H eR)
      rw [hroot, k3, hR] at low
      have hLR := apex_lt_right low
      have atx := S.atE_tri hat hxi hxe
      rw [lc_sub hse (q := [])] at hbef
      rcases cases_a he hl hn ha with rfl|⟨q, rfl⟩
      · rw [hR]; exact hLR
      · exfalso
        rw [lc_sub hse] at hbef
        have bn := (S.block_nbr hB hne atx (S.own_int hxi hxe.symm) e.adj
          (fun h => hn (h.symm.trans hxe))
          (by rw [hl, S.X_lev hat hxe, S.X_lev hat rfl]) ha).1 hR
        rcases bn with rfl|⟨q'', rfl, -⟩
        · simp [bef3, in3] at hbef
        · simp [bef3, in3] at hbef
    · exact absurd hup (by rw [hR] at low ⊢; omega)

/-- **Lower items last** in a block where the tripod is the left end. -/
theorem lower_last {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (hsub : S.t₀.Sub (.node s P d ch)) (hrs : ¬ Interior s S.o.fst) {x₀ : V} {i : Fin 3}
    (hx₀ : OnPath S.hr0 S.hpar hrs (corner S.R d i) x₀)
    {c₀ : DTree G} (hc₀ : S.IsRoot c₀) {ax : E3} (hat : AtE S.R S.hr0 S.hpar S.L S.t₀ c₀ x₀ ax)
    (j : Fin 3) {p : List (Fin 3)} {eL eR : E3} {iL iR : Fin 3}
    (hB : SlotRel S.R S.hr0 S.hpar S.L S.t₀ c₀ (ch j) p eL eR iL iR) (hL : ax = eL) (hne : eL ≠ eR)
    {e e' : G.Dart} (he : (ch j).reg e = 1) (he' : (ch j).reg e' = 1)
    (hxe : S.own e.fst = S.own x₀) (hxe' : S.own e'.fst = S.own x₀)
    (hl : S.L e.snd = S.L x₀) (hl' : S.L e'.snd = S.L x₀)
    (hn : S.own e.snd ≠ S.own x₀) (hn' : S.own e'.snd ≠ S.own x₀) (hbb : S.own e.snd ≠ S.own e'.snd)
    (hlt : S.wkey hrs d ch e < S.wkey hrs d ch e')
    {a a' : E3} (ha : AtE S.R S.hr0 S.hpar S.L S.t₀ c₀ e.snd a)
    (ha' : AtE S.R S.hr0 S.hpar S.L S.t₀ c₀ e'.snd a')
    (low : (toGC S.R S.hr0 S.hpar S.L c₀).aug.H a < (toGC S.R S.hr0 S.hpar S.L c₀).aug.H ax) :
    (toGC S.R S.hr0 S.hpar S.L c₀).aug.H a' < (toGC S.R S.hr0 S.hpar S.L c₀).aug.H ax := by
  have gN := good_sub S.R S.hr0 S.hpar S.o S.g hsub
  have hxi : Interior S.t₀.reg x₀ := fun f hf =>
    reg_sub S.R S.hr0 S.hpar S.o S.g hsub f (onPath_interior S.hr0 S.hpar hrs hx₀ f hf)
  have hse := slot_ends_out S.R S.hr0 S.hpar hB
  have tv : ∀ f : G.Dart, S.own f.fst = S.own x₀ → TV S.R S.hr0 S.hpar hrs d f.fst :=
    fun f h => (S.tv_own hsub hrs hx₀ _).mpr h
  -- the far ends are in the block
  have inBlk : ∀ f : G.Dart, (ch j).reg f = 1 →
      f.snd ∈ (ch j).bdry.map (fun e => e.fst) ∨ Interior (ch j).reg f.snd := by
    intro f hf
    have gj := gN.2.2.2 j
    exact far_end S.R (good_inv S.R S.hr0 S.hpar S.o gj) (good_D2 S.R S.hr0 S.hpar S.o gj)
      (closed_of_good S.R S.hr0 S.hpar S.o gj ⟨f, hf⟩) hf
  have levc : ∀ f : G.Dart, S.L f.snd = S.L x₀ → S.L f.snd = minLev S.L c₀ + 1 := by
    intro f h; rw [h, S.X_lev hat rfl]
  have addr : ∀ (f : G.Dart), (ch j).reg f = 1 → S.L f.snd = S.L x₀ → ∀ {a : E3},
      AtE S.R S.hr0 S.hpar S.L S.t₀ c₀ f.snd a → a = eL ∨ a = eR ∨ ∃ q, a = .inr (p ++ q) :=
    fun f hf hlf _ h => S.slot_addr hB (inBlk f hf) (levc f hlf) h
  -- not the tripod itself
  have ne_ax : ∀ {f : G.Dart} {a : E3}, S.own f.snd ≠ S.own x₀ →
      AtE S.R S.hr0 S.hpar S.L S.t₀ c₀ f.snd a → a ≠ ax := by
    intro f a h ha e; subst e; exact h ((S.atE_X hat ha).mp rfl)
  -- the items
  have ia : S.oi hc₀ p eL eR e.snd = some (lc p eL eR a) := S.oi_atE hc₀ p eL eR ha
  have ia' : S.oi hc₀ p eL eR e'.snd = some (lc p eL eR a') := S.oi_atE hc₀ p eL eR ha'
  have lcR : lc p eL eR eR = .inl true := lc_R (Ne.symm hne)
  have lcL : lc p eL eR eL = .inl false := lc_L p eL eR
  -- the relevant cases of an address
  have cases_a : ∀ {f : G.Dart} {a : E3}, (ch j).reg f = 1 → S.L f.snd = S.L x₀ →
      S.own f.snd ≠ S.own x₀ → AtE S.R S.hr0 S.hpar S.L S.t₀ c₀ f.snd a →
      a = eR ∨ ∃ q, a = .inr (p ++ q) := by
    intro f a hf hlf hnf haf
    rcases addr f hf hlf haf with h|h|h
    · exact absurd (h.trans hL.symm) (ne_ax hnf haf)
    · exact .inl h
    · exact .inr h
  -- the walk order gives the in-order of items
  have rs := S.rs_block hsub hrs hx₀ hc₀ hat j hB (.inl hL)
  have ord : ordI (some (lc p eL eR a)) (some (lc p eL eR a')) := by
    rw [← ia, ← ia']
    have hj := blk_eq S.R S.hr0 S.hpar S.o gN he
    have hj' := blk_eq S.R S.hr0 S.hpar S.o gN he'
    refine rs e e' (S.onC_block hsub hrs j he (tv e hxe)) (S.onC_block hsub hrs j he' (tv e' hxe')) he he'
      ((S.wkey_lt_iff hsub hrs (tv e hxe) (tv e' hxe') hj hj').mp hlt) ?_ ?_ ?_
    · beta_reduce; rw [ia, hL, lcL]
      refine ⟨_, rfl, ?_⟩
      rcases cases_a he hl hn ha with rfl|⟨q, rfl⟩
      · rw [lcR]; simp
      · rw [lc_sub hse]; simp
    · beta_reduce; rw [ia', hL, lcL]
      refine ⟨_, rfl, ?_⟩
      rcases cases_a he' hl' hn' ha' with rfl|⟨q, rfl⟩
      · rw [lcR]; simp
      · rw [lc_sub hse]; simp
    · beta_reduce; rw [ia, ia']
      intro h
      apply hbb
      have h' := Option.some.inj h
      have aa : a = a' := by
        rcases cases_a he hl hn ha with rfl|⟨q, rfl⟩ <;> rcases cases_a he' hl' hn' ha' with rfl|⟨q', rfl⟩
        · rfl
        · rw [lcR, lc_sub hse] at h'; cases h'
        · rw [lcR, lc_sub hse] at h'; cases h'
        · rw [lc_sub hse, lc_sub hse] at h'; cases h'; rfl
      subst aa
      exact atE_same S.R S.hr0 S.hpar S.o S.hdeg S.hG S.g ha ha'
  obtain ⟨u, u', eu, eu', hbef⟩ := ord
  cases eu; cases eu'
  have atx := S.atE_tri hat hxi hxe
  have atx' := S.atE_tri hat hxi hxe'
  rcases cases_a he hl hn ha with rfl|⟨q, rfl⟩
  · rw [lcR] at hbef; simp [bef3] at hbef
  · have bn := (S.block_nbr hB hne atx (S.own_int hxi hxe.symm) e.adj
      (fun h => hn (h.symm.trans hxe))
      (by rw [hl, S.X_lev hat hxe, S.X_lev hat rfl]) ha).2 hL
    rcases bn with rfl|⟨q'', rfl, hup⟩
    · -- the earlier item is the root of the block, below `x`
      have hroot := slot_hgt S.R S.hr0 S.hpar hB []
      obtain ⟨-, -, k3⟩ := GT.aug_own (toGT S.R S.hr0 S.hpar S.L (ch j))
        ((toGC S.R S.hr0 S.hpar S.L c₀).aug.H eL) ((toGC S.R S.hr0 S.hpar S.L c₀).aug.H eR)
      rw [hroot, k3, hL] at low
      have hRL := apex_lt_left low
      rw [lc_sub hse (q := [])] at hbef
      rcases cases_a he' hl' hn' ha' with rfl|⟨q', rfl⟩
      · rw [hL]; exact hRL
      · exfalso
        rw [lc_sub hse] at hbef
        have bn' := (S.block_nbr hB hne atx' (S.own_int hxi hxe'.symm) e'.adj
          (fun h => hn' (h.symm.trans hxe'))
          (by rw [hl', S.X_lev hat hxe', S.X_lev hat rfl]) ha').2 hL
        rcases bn' with rfl|⟨q3, rfl, -⟩
        · exact bef3_irrefl _ hbef
        · simp [bef3, in3] at hbef
    · exact absurd hup (by rw [hL] at low ⊢; omega)

end Setup
end Q33.PhaseC
