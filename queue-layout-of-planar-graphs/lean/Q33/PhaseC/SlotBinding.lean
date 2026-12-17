import Q33.PhaseC.SlotDescent
import Q33.PhaseC.BindingRoles
import Q33.PhaseC.BlockShape

/-!
# Binding edges inside a slot

For a binding edge from the tripod `x₀` into a slot `B` with `x₀` as an end,
the owner of the child component is a face of a slot node below `B`; its
corners are ends of `B` or vertices inside `B` (`bind_in_slot`). Hence, if
the other end of `B` lies above `x₀`, then `x₀` is the bottom of the owner and
the edge has class `2` (`bind_up_right`, `bind_up_left`).
-/

namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V}

namespace Setup
variable (S : Setup V G)

theorem atE_int {c : DTree G} {v : V} {e : E3} (h : AtE S.R S.hr0 S.hpar S.L S.t₀ c v e) :
    Interior c.reg v := by
  rcases h with ⟨⟨s, P, d, ch, hrs, i, rfl, hi⟩, -, -, -⟩|⟨N, p, eL, eR, iL, iR, hrel, ⟨s, P, d, ch, hrs, i, hN, hi⟩, -⟩
  · exact onPath_interior S.hr0 S.hpar hrs hi
  · have hcN := slot_sub S.R S.hr0 S.hpar hrel
    have hc := (slot_root S.R S.hr0 S.hpar hrel).1
    have gc := good_sub S.R S.hr0 S.hpar S.o S.g hc
    subst hN
    intro e he
    exact reg_sub S.R S.hr0 S.hpar S.o gc hcN e (onPath_interior S.hr0 S.hpar hrs hi e he)

/-- Frames land on the ends or inside the slot. -/
theorem frame_cases (p : List (Fin 3)) (eL eR y : E3) :
    frame p eL eR y = eL ∨ frame p eL eR y = eR ∨ ∃ q, frame p eL eR y = .inr (p ++ q) := by
  rcases y with (_|_)|q
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr ⟨q, rfl⟩)

/-- The corners of the owner of a component in the face of a slot node are
framed by the slot. -/
theorem ownerOf_frame {c D N : DTree G} {p : List (Fin 3)} {eL eR : E3} {iL iR : Fin 3}
    (hrel : SlotRel S.R S.hr0 S.hpar S.L S.t₀ D N p eL eR iL iR)
    {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (hN : N = .node s P d ch) (hrs : ¬ Interior s S.o.fst) {j : Fin 3}
    (hj : ctype S.L (minLev S.L N) (ch j) = 3) :
    ∃ f : E3 × E3 × E3, (S.ownerOf c D N p eL eR).1 = mF (frame p eL eR) f := by
  unfold ownerOf
  split_ifs
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · unfold ownerAt
    subst hN
    obtain ⟨f₀, rest, e⟩ := toGT_ofaces_cons (R := S.R) (hr0 := S.hr0) (hpar := S.hpar) (L := S.L)
      (P := P) (ch := ch) hrs ⟨j, hj⟩ ((toGC S.R S.hr0 S.hpar S.L D).aug.H eL) ((toGC S.R S.hr0 S.hpar S.L D).aug.H eR)
    rw [e]
    exact ⟨f₀.1, rfl⟩

/-- **The owner of a component bound inside a slot.** -/
theorem bind_in_slot {c₀ B : DTree G} {p : List (Fin 3)} {eL eR : E3} {iL iR : Fin 3}
    (hB : SlotRel S.R S.hr0 S.hpar S.L S.t₀ c₀ B p eL eR iL iR)
    {sB : G.Dart → F2} {PB : Fin 3 → List G.Dart} {dB : G.Dart} {chB : Fin 3 → DTree G}
    (eB : B = .node sB PB dB chB)
    {x₀ : V} {ax : E3} (hx : AtE S.R S.hr0 S.hpar S.L S.t₀ c₀ x₀ ax) (hxi : Interior S.t₀.reg x₀)
    {a b : V} (hab : G.Adj a b) (ha : S.own a = S.own x₀) (hl : S.L b = S.L a + 1)
    (hreg : B.reg ⟨(a, b), hab⟩ = 1) :
    ∃ k' f, S.cpar (S.vtx b).1 = some (k', f) ∧ k' = (S.vtx x₀).1 ∧
      ∀ r, corner3 f.1 r = eL ∨ corner3 f.1 r = eR ∨ ∃ q, corner3 f.1 r = .inr (p ++ q) := by
  have hai : Interior S.t₀.reg a := S.own_int hxi ha.symm
  have hat : AtE S.R S.hr0 S.hpar S.L S.t₀ c₀ a ax := S.atE_tri hx hxi ha
  have hne : S.own a ≠ S.own b := by
    intro e
    have h1 := S.X_lev hx ha
    have h2 := S.X_lev hx (e.symm.trans ha)
    omega
  have hb : Interior S.t₀.reg b := by
    by_contra hb; have := S.out_lev hb; omega
  obtain ⟨c, q, hct, hrc, hp, hac, hla⟩ := bind_edge S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 S.rootT
    hb hab hne hl
  obtain ⟨c', q', hc', e1, atb, hp'⟩ := S.vtx_int hb
  have hp2 : place S.R S.hr0 S.hpar S.L S.t₀ none b = some (c, q) := hp
  rw [hp2] at hp'
  cases hp'
  have hrc' : RootT S.L c := hrc
  have hla' : S.L a = minLev S.L c := hla
  -- `c` lies below `B`
  have tB := S.slot_node hB
  have gB := good_sub S.R S.hr0 S.hpar S.o S.g tB
  have I := slot_inv S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 hB
  obtain ⟨-, hrange, ⟨y, hy, hly⟩, -, -, -, -, -, -, hmin⟩ := I
  have lc0 : S.L a = minLev S.L c₀ + 1 := S.X_lev hx ha
  -- a region below a face region of `c₀`'s level cannot contain `B`
  have notIn : ∀ {F : DTree G}, S.t₀.Sub F → (∀ v ∈ F.bdry.map (fun e => e.fst), minLev S.L c₀ + 1 ≤ S.L v) →
      F.Sub B → False := by
    intro F hF hge hFB
    obtain ⟨ge, -⟩ := low_labels S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g hF (ℓ := minLev S.L c₀ + 1) hge hFB
    have := ge y hy
    have e2 : S.L y = minLev S.L c₀ := hly.trans hmin
    change minLev S.L c₀ + 1 ≤ S.L y at this
    omega
  have bB : Interior B.reg b := by
    rcases far_end S.R (good_inv S.R S.hr0 S.hpar S.o gB) (good_D2 S.R S.hr0 S.hpar S.o gB)
      (by obtain ⟨Bt, eBt⟩ := good_bdry S.R S.hr0 S.hpar S.o gB ⟨_, hreg⟩
          rw [← eBt]; exact ⟨by intro h; have := Bt.hm; simp [h] at this, Bt.chain, Bt.wrap, Bt.nd⟩) hreg
      with h|h
    · exfalso
      have := (hrange b h).2
      change S.L b ≤ minLev S.L B + 1 at this
      have e3 : minLev S.L B = minLev S.L c₀ := hmin
      omega
    · exact h
  have bc : Interior c.reg b := S.atE_int atb
  have common : c.reg (⟨(b, a), hab.symm⟩ : G.Dart) = 1 ∧ B.reg (⟨(b, a), hab.symm⟩ : G.Dart) = 1 :=
    ⟨bc _ rfl, bB _ rfl⟩
  have cB : B.Sub c := by
    rcases laminar S.R S.hr0 S.hpar S.o S.g tB hct ⟨_, common.2, common.1⟩ with h|h
    · exact h
    · exfalso
      exact notIn hct (fun v hv => by rw [hrc' v hv, ← hla', lc0]) h
  -- the face data of `c`
  have hlev1 : 1 ≤ minLev S.L c := by rw [← hla', lc0]; omega
  have hpf : ∃ x, S.PF c x := by
    rcases root_face S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 S.rootT S.min0 hct hrc with h|h
    · exfalso; change minLev S.L c = 0 at h; omega
    · obtain ⟨D, N, p', eL', eR', h⟩ := h
      exact ⟨(D, N, p', eL', eR'), h⟩
  have hcpar : S.cpar (S.vtx b).1 = some (some ⟨(Classical.choose hpf).1, S.pf_root (Classical.choose_spec hpf)⟩,
      S.ownerOf c (Classical.choose hpf).1 (Classical.choose hpf).2.1 (Classical.choose hpf).2.2.1
        (Classical.choose hpf).2.2.2.1 (Classical.choose hpf).2.2.2.2) := by
    rw [e1]; simp only [cpar]; rw [dif_pos hpf]
  refine ⟨_, _, hcpar, ?_, ?_⟩
  · -- the parent component is `c₀`
    obtain ⟨-, hat'⟩ := inface_labels S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0
      (Classical.choose_spec hpf) hrc' a hac
    have hD : (Classical.choose hpf).1 = c₀ := by
      rcases hat' with h|h|h <;> exact (atE_unique S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 h hat).1
    obtain ⟨_, ex⟩ := S.vtx_atE hx
    rw [ex]
    congr 1
    exact Subtype.ext hD
  · -- the corners
    set x := Classical.choose hpf with hxdef
    have hF := Classical.choose_spec hpf
    rw [← hxdef] at hF
    obtain ⟨F, hFr, hFc, hlevF⟩ := hF
    obtain ⟨iL', iR', s, P, d, ch, j, hrel, hN, hrs, hj, hs⟩ := S.face_top hFr
    obtain ⟨-, hat'⟩ := inface_labels S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0
      ⟨F, hFr, hFc, hlevF⟩ hrc' a hac
    have hD : x.1 = c₀ := by
      rcases hat' with h|h|h <;> exact (atE_unique S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 h hat).1
    have hrelx := hrel
    rw [hD] at hrel
    -- the slot node lies below `B`
    have tN := S.slot_node hrel
    rw [hN] at tN
    have t0 : S.t₀.Sub (ch j) := .child j tN
    have hc0 := hs.trans hFc
    have ej : (ch j).reg (⟨(b, a), hab.symm⟩ : G.Dart) = 1 :=
      reg_sub S.R S.hr0 S.hpar S.o (good_sub S.R S.hr0 S.hpar S.o S.g t0) hc0 _ common.1
    have fl : ∀ v ∈ (ch j).bdry.map (fun e => e.fst), minLev S.L c₀ + 1 ≤ S.L v := by
      intro v hv
      have := ((face_inv S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0
        (FaceRel.mid hrel hN hrs j hj)).2.2 v hv).1
      have mN : minLev S.L x.2.1 = minLev S.L c₀ := by
        have := slot_min S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 hrel
        exact this
      change S.L v = minLev S.L x.2.1 + 1 at this
      omega
    have BN : B.Sub x.2.1 := by
      rcases laminar S.R S.hr0 S.hpar S.o S.g tB t0 ⟨_, common.2, ej⟩ with h|h
      · rcases S.sub_child_inv tB tN ⟨_, ej⟩ h with h'|h'
        · exfalso; exact notIn t0 fl (by rw [h']; exact .refl)
        · rw [hN]; exact h'
      · exfalso; exact notIn t0 fl h
    obtain ⟨-, l1, r1⟩ := S.slot_desc hB eB hrel BN ⟨_, by rw [hN]; exact (good_sub S.R S.hr0 S.hpar S.o S.g tN).2.1.choose_spec⟩
    obtain ⟨⟨q₀, hq₀⟩, -, -⟩ := S.slot_desc hB eB hrel BN ⟨_, by rw [hN]; exact (good_sub S.R S.hr0 S.hpar S.o S.g tN).2.1.choose_spec⟩
    obtain ⟨f, hf⟩ := S.ownerOf_frame (c := c) hrelx hN hrs hj
    intro r
    have hc : corner3 (S.ownerOf c x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2).1 r =
        frame x.2.2.1 x.2.2.2.1 x.2.2.2.2 (corner3 f r) := by
      rw [hf]; fin_cases r <;> rfl
    rw [hc]
    rcases frame_cases x.2.2.1 x.2.2.2.1 x.2.2.2.2 (corner3 f r) with h|h|⟨q, h⟩ <;> rw [h]
    · exact l1
    · exact r1
    · rw [hq₀, List.append_assoc]; exact .inr (.inr ⟨_, rfl⟩)

/-- Sides of genuine owners are augmented edges. -/
theorem owner_sides {k k' : S.K} {f : (E3 × E3 × E3) × Bool} (h : S.cpar k = some (k', f))
    (g : f.2 = true) : Sides (S.compGC k').aug.edges f.1 :=
  ((S.cpar_face k k' f h).elim (fun m => (S.compGC k').ofaces_ok f m g) (fun q => q.2)).2

/-- **A lower corner of the owner of a binding edge.** If the parent end of a
binding edge is not the bottom of the owner, the bottom is a lower vertex
adjacent to it in the augmented layout. -/
theorem bind_low_corner {a b : V} (hab : G.Adj a b) (hne : S.tri a ≠ S.tri b) (hl : S.L b = S.L a + 1)
    (h2 : (S.tcls (S.tri a) (S.tri b)).val ≠ 2) :
    ∃ k' f r, S.cpar (S.vtx b).1 = some (k', f) ∧ S.vtx a = (k', corner3 f.1 r) ∧ r ≠ 0 ∧
      (S.compGC k').aug.H (corner3 f.1 0) < (S.compGC k').aug.H (corner3 f.1 r) ∧
      ((corner3 f.1 0, corner3 f.1 r) ∈ (S.compGC k').aug.edges ∨
        (corner3 f.1 r, corner3 f.1 0) ∈ (S.compGC k').aug.edges) := by
  obtain ⟨k', f, p, r, e, gen⟩ := S.bind_model hab hne hl
  have r0 : r ≠ 0 := by
    rintro rfl
    exact h2 ((S.bind_two_iff hab hne hl).mpr ⟨k', f, p, e⟩)
  have g := gen r0
  obtain ⟨t1, t2⟩ := S.owner_tri p g
  obtain ⟨s1, s2, -⟩ := S.owner_sides p g
  refine ⟨k', f, r, p, e, r0, ?_, ?_⟩
  · fin_cases r
    · exact absurd rfl r0
    · show _ < (S.compGC k').aug.H f.1.2.1; simp only [corner3]; omega
    · show _ < (S.compGC k').aug.H f.1.2.2; simp only [corner3]; omega
  · fin_cases r
    · exact absurd rfl r0
    · exact s1
    · exact s2

/-- Heights of the apex of a slot node. -/
theorem slot_apex_hgt {c₀ B : DTree G} {p : List (Fin 3)} {eL eR : E3} {iL iR : Fin 3}
    (hB : SlotRel S.R S.hr0 S.hpar S.L S.t₀ c₀ B p eL eR iL iR)
    {sB : G.Dart → F2} {PB : Fin 3 → List G.Dart} {dB : G.Dart} {chB : Fin 3 → DTree G}
    (eB : B = .node sB PB dB chB) (hrs : ¬ Interior sB S.o.fst) :
    (toGC S.R S.hr0 S.hpar S.L c₀).aug.H (.inr p) =
      apex ((toGC S.R S.hr0 S.hpar S.L c₀).aug.H eL) ((toGC S.R S.hr0 S.hpar S.L c₀).aug.H eR) := by
  have := slot_hgt S.R S.hr0 S.hpar hB []
  rw [List.append_nil] at this
  rw [this, eB]
  exact toGT_aug S.R S.hr0 S.hpar hrs _ _

/-- **Binding edges at the lower end of a slot have class `2`.** -/
theorem bind_up {c₀ B : DTree G} {p : List (Fin 3)} {eL eR : E3} {iL iR : Fin 3}
    (hB : SlotRel S.R S.hr0 S.hpar S.L S.t₀ c₀ B p eL eR iL iR)
    {sB : G.Dart → F2} {PB : Fin 3 → List G.Dart} {dB : G.Dart} {chB : Fin 3 → DTree G}
    (eB : B = .node sB PB dB chB)
    {x₀ : V} {ax : E3} (hx : AtE S.R S.hr0 S.hpar S.L S.t₀ c₀ x₀ ax) (hxi : Interior S.t₀.reg x₀)
    (hup : ∀ q, ((ax, .inr (p ++ q)) ∈ (toGC S.R S.hr0 S.hpar S.L c₀).aug.edges ∨
        (.inr (p ++ q), ax) ∈ (toGC S.R S.hr0 S.hpar S.L c₀).aug.edges) →
        (toGC S.R S.hr0 S.hpar S.L c₀).aug.H ax < (toGC S.R S.hr0 S.hpar S.L c₀).aug.H (.inr (p ++ q)))
    (hends : ∀ e', (e' = eL ∨ e' = eR) → e' = ax ∨
        (toGC S.R S.hr0 S.hpar S.L c₀).aug.H ax < (toGC S.R S.hr0 S.hpar S.L c₀).aug.H e')
    {a b : V} (hab : G.Adj a b) (ha : S.own a = S.own x₀) (hl : S.L b = S.L a + 1)
    (hreg : B.reg ⟨(a, b), hab⟩ = 1) :
    (S.tcls (S.tri a) (S.tri b)).val = 2 := by
  have hne : S.tri a ≠ S.tri b := by
    intro e
    have h1 := S.X_lev hx ha
    have h2 := S.X_lev hx ((congrArg Subtype.val e).symm.trans ha)
    omega
  by_contra h2
  obtain ⟨k', f, r, hc, e, r0, hlt, hadj⟩ := S.bind_low_corner hab hne hl h2
  obtain ⟨k'', f', hc', hk, hcor⟩ := S.bind_in_slot hB eB hx hxi hab ha hl hreg
  rw [hc] at hc'
  cases hc'
  obtain ⟨_, ex⟩ := S.vtx_atE hx
  rw [S.vtx_tri ha, ex] at e
  simp only [Prod.mk.injEq] at e
  obtain ⟨-, er⟩ := e
  have hk' : S.compGC k' = toGC S.R S.hr0 S.hpar S.L c₀ := by rw [hk, ex]; rfl
  have hlt' : (toGC S.R S.hr0 S.hpar S.L c₀).aug.H (corner3 f.1 0) <
      (toGC S.R S.hr0 S.hpar S.L c₀).aug.H ax := by
    have := hlt; rw [hk', ← er] at this; exact this
  have hadj' : (corner3 f.1 0, ax) ∈ (toGC S.R S.hr0 S.hpar S.L c₀).aug.edges ∨
      (ax, corner3 f.1 0) ∈ (toGC S.R S.hr0 S.hpar S.L c₀).aug.edges := by
    have := hadj; rw [hk', ← er] at this; exact this
  rcases hcor 0 with h|h|⟨q, h⟩
  · rw [h] at hlt'
    rcases hends eL (.inl rfl) with h'|h'
    · rw [h'] at hlt'; exact lt_irrefl _ hlt'
    · exact lt_asymm hlt' h'
  · rw [h] at hlt'
    rcases hends eR (.inr rfl) with h'|h'
    · rw [h'] at hlt'; exact lt_irrefl _ hlt'
    · exact lt_asymm hlt' h'
  · rw [h] at hlt' hadj'
    exact lt_asymm hlt' (hup q (hadj'.elim .inr .inl))

/-- Augmented neighbours of the right end inside a slot, when the left end is higher. -/
theorem hup_right {c₀ B : DTree G} {p : List (Fin 3)} {eL eR : E3} {iL iR : Fin 3}
    (hB : SlotRel S.R S.hr0 S.hpar S.L S.t₀ c₀ B p eL eR iL iR)
    {sB : G.Dart → F2} {PB : Fin 3 → List G.Dart} {dB : G.Dart} {chB : Fin 3 → DTree G}
    (eB : B = .node sB PB dB chB) (hrs : ¬ Interior sB S.o.fst) (hne : eL ≠ eR)
    (hlt : (toGC S.R S.hr0 S.hpar S.L c₀).aug.H eR < (toGC S.R S.hr0 S.hpar S.L c₀).aug.H eL) :
    ∀ q, ((eR, .inr (p ++ q)) ∈ (toGC S.R S.hr0 S.hpar S.L c₀).aug.edges ∨
        (.inr (p ++ q), eR) ∈ (toGC S.R S.hr0 S.hpar S.L c₀).aug.edges) →
      (toGC S.R S.hr0 S.hpar S.L c₀).aug.H eR < (toGC S.R S.hr0 S.hpar S.L c₀).aug.H (.inr (p ++ q)) := by
  intro q hq
  rcases (slot_nbr_aug S.R S.hr0 S.hpar hB hne (q := q)).1 hq with rfl|⟨q', -, h⟩
  · rw [List.append_nil, S.slot_apex_hgt hB eB hrs]
    have := (apex_bs (slot_ends S.R S.hr0 S.hpar hB).1).2.2.1
    rw [min_eq_right hlt.le] at this; exact this
  · exact h

/-- Augmented neighbours of the left end inside a slot, when the right end is higher. -/
theorem hup_left {c₀ B : DTree G} {p : List (Fin 3)} {eL eR : E3} {iL iR : Fin 3}
    (hB : SlotRel S.R S.hr0 S.hpar S.L S.t₀ c₀ B p eL eR iL iR)
    {sB : G.Dart → F2} {PB : Fin 3 → List G.Dart} {dB : G.Dart} {chB : Fin 3 → DTree G}
    (eB : B = .node sB PB dB chB) (hrs : ¬ Interior sB S.o.fst) (hne : eL ≠ eR)
    (hlt : (toGC S.R S.hr0 S.hpar S.L c₀).aug.H eL < (toGC S.R S.hr0 S.hpar S.L c₀).aug.H eR) :
    ∀ q, ((eL, .inr (p ++ q)) ∈ (toGC S.R S.hr0 S.hpar S.L c₀).aug.edges ∨
        (.inr (p ++ q), eL) ∈ (toGC S.R S.hr0 S.hpar S.L c₀).aug.edges) →
      (toGC S.R S.hr0 S.hpar S.L c₀).aug.H eL < (toGC S.R S.hr0 S.hpar S.L c₀).aug.H (.inr (p ++ q)) := by
  intro q hq
  rcases (slot_nbr_aug S.R S.hr0 S.hpar hB hne (q := q)).2 hq with rfl|⟨q', -, h⟩
  · rw [List.append_nil, S.slot_apex_hgt hB eB hrs]
    have := (apex_bs (slot_ends S.R S.hr0 S.hpar hB).1).2.2.1
    rw [min_eq_left hlt.le] at this; exact this
  · exact h

/-- Augmented neighbours of the end of a pendant slot inside it are higher. -/
theorem hup_pend {c₀ B : DTree G} {p : List (Fin 3)} {e : E3} {iL iR : Fin 3}
    (hB : SlotRel S.R S.hr0 S.hpar S.L S.t₀ c₀ B p e e iL iR) :
    ∀ q, ((e, .inr (p ++ q)) ∈ (toGC S.R S.hr0 S.hpar S.L c₀).aug.edges ∨
        (.inr (p ++ q), e) ∈ (toGC S.R S.hr0 S.hpar S.L c₀).aug.edges) →
      (toGC S.R S.hr0 S.hpar S.L c₀).aug.H e < (toGC S.R S.hr0 S.hpar S.L c₀).aug.H (.inr (p ++ q)) := by
  intro q hq
  have hse := slot_ends_out S.R S.hr0 S.hpar hB
  have nb := GT.nbr (toGT S.R S.hr0 S.hpar S.L B).aug _ _ (.inl rfl :
    Bs ((toGC S.R S.hr0 S.hpar S.L c₀).aug.H e) ((toGC S.R S.hr0 S.hpar S.L c₀).aug.H e))
  have hg := slot_hgt S.R S.hr0 S.hpar hB q
  -- the local end of `e`
  have loc : ∀ y : E3, frame p e e y = e → y = .inl false ∨ y = .inl true := by
    intro y hy
    rcases y with (_|_)|r'
    · exact .inl rfl
    · exact .inr rfl
    · exact absurd hy.symm (hse.1 r')
  have adj : ∃ y, (y = .inl false ∨ y = .inl true) ∧ EAdj (toGT S.R S.hr0 S.hpar S.L B).aug.edges (.inr q) y := by
    rcases hq with he|he
    · obtain ⟨⟨y, z⟩, he', ee⟩ := slot_edges_rev_aug S.R S.hr0 S.hpar hB _ he q (.inr rfl)
      simp only [mP, Prod.mk.injEq] at ee
      have hz := frame_inr hse ee.2.symm
      subst hz
      exact ⟨y, loc y ee.1.symm, .inr he'⟩
    · obtain ⟨⟨y, z⟩, he', ee⟩ := slot_edges_rev_aug S.R S.hr0 S.hpar hB _ he q (.inl rfl)
      simp only [mP, Prod.mk.injEq] at ee
      have hy := frame_inr hse ee.1.symm
      subst hy
      exact ⟨z, loc z ee.2.symm, .inl he'⟩
  have ap := (apex_bs (.inl rfl : Bs ((toGC S.R S.hr0 S.hpar S.L c₀).aug.H e)
    ((toGC S.R S.hr0 S.hpar S.L c₀).aug.H e))).2.2.1
  rw [min_self] at ap
  obtain ⟨y, hy, hadj⟩ := adj
  rw [hg]
  rcases hy with rfl|rfl
  · rcases nb.2 q hadj with ⟨rfl, h⟩|⟨q', -, h⟩
    · rw [h]; exact ap
    · exact h
  · rcases nb.1 q hadj with ⟨rfl, h⟩|⟨q', -, h⟩
    · rw [h]; exact ap
    · exact h

/-- `x₀` (at `ax`) is the lower end, or both ends, of a slot with ends `eL`, `eR`. -/
def UpAt (H : E3 → ℕ) (ax eL eR : E3) : Prop :=
  (ax = eR ∧ eL ≠ eR ∧ H eR < H eL) ∨ (ax = eL ∧ eL ≠ eR ∧ H eL < H eR) ∨ (ax = eL ∧ eR = eL)

theorem up_hyps {c₀ B : DTree G} {p : List (Fin 3)} {eL eR : E3} {iL iR : Fin 3}
    (hB : SlotRel S.R S.hr0 S.hpar S.L S.t₀ c₀ B p eL eR iL iR)
    {sB : G.Dart → F2} {PB : Fin 3 → List G.Dart} {dB : G.Dart} {chB : Fin 3 → DTree G}
    (eB : B = .node sB PB dB chB) (hrs : ¬ Interior sB S.o.fst) {ax : E3}
    (hU : UpAt (toGC S.R S.hr0 S.hpar S.L c₀).aug.H ax eL eR) :
    (∀ q, ((ax, .inr (p ++ q)) ∈ (toGC S.R S.hr0 S.hpar S.L c₀).aug.edges ∨
        (.inr (p ++ q), ax) ∈ (toGC S.R S.hr0 S.hpar S.L c₀).aug.edges) →
        (toGC S.R S.hr0 S.hpar S.L c₀).aug.H ax < (toGC S.R S.hr0 S.hpar S.L c₀).aug.H (.inr (p ++ q))) ∧
    (∀ e', (e' = eL ∨ e' = eR) → e' = ax ∨
        (toGC S.R S.hr0 S.hpar S.L c₀).aug.H ax < (toGC S.R S.hr0 S.hpar S.L c₀).aug.H e') := by
  rcases hU with ⟨rfl, hne, hlt⟩|⟨rfl, hne, hlt⟩|⟨rfl, rfl⟩
  · refine ⟨S.hup_right hB eB hrs hne hlt, ?_⟩
    rintro e' (rfl|rfl)
    · exact .inr hlt
    · exact .inl rfl
  · refine ⟨S.hup_left hB eB hrs hne hlt, ?_⟩
    rintro e' (rfl|rfl)
    · exact .inl rfl
    · exact .inr hlt
  · exact ⟨S.hup_pend hB, fun e' h => .inl (h.elim id id)⟩

/-- **Level neighbours at the lower end of a slot are later.** -/
theorem up_level {c₀ B : DTree G} {p : List (Fin 3)} {eL eR : E3} {iL iR : Fin 3}
    (hB : SlotRel S.R S.hr0 S.hpar S.L S.t₀ c₀ B p eL eR iL iR)
    {sB : G.Dart → F2} {PB : Fin 3 → List G.Dart} {dB : G.Dart} {chB : Fin 3 → DTree G}
    (eB : B = .node sB PB dB chB) (hrs : ¬ Interior sB S.o.fst)
    {x₀ : V} {ax : E3} (hx : AtE S.R S.hr0 S.hpar S.L S.t₀ c₀ x₀ ax) (hxi : Interior S.t₀.reg x₀)
    (hU : UpAt (toGC S.R S.hr0 S.hpar S.L c₀).aug.H ax eL eR)
    {a b : V} (hab : G.Adj a b) (ha : S.own a = S.own x₀) (hl : S.L b = S.L a)
    (hown : S.own a ≠ S.own b) (hreg : B.reg ⟨(a, b), hab⟩ = 1) :
    S.pos (S.tri a) < S.pos (S.tri b) := by
  obtain ⟨hup, hends⟩ := S.up_hyps hB eB hrs hU
  have hne : S.tri a ≠ S.tri b := fun e => hown (congrArg Subtype.val e)
  obtain ⟨ek, em⟩ := S.level_model hab hne hl.symm
  have hat : AtE S.R S.hr0 S.hpar S.L S.t₀ c₀ a ax := S.atE_tri hx hxi ha
  obtain ⟨_, eva⟩ := S.vtx_atE hat
  have hai : Interior S.t₀.reg a := S.own_int hxi ha.symm
  have hbi : Interior S.t₀.reg b := by
    by_contra hb
    have := S.out_lev hb
    have h1 := S.int_lev hai
    omega
  obtain ⟨c, q, hc, evb, atb, -⟩ := S.vtx_int hbi
  rw [eva, evb] at ek
  have hcc : c = c₀ := by
    have := congrArg (fun k : S.K => Option.map Subtype.val k) ek
    simpa using this.symm
  subst hcc
  rw [eva, evb] at em
  -- the place of `b` relative to the slot
  have tB := S.slot_node hB
  have gB := good_sub S.R S.hr0 S.hpar S.o S.g tB
  have hbB : b ∈ B.bdry.map (fun e => e.fst) ∨ Interior B.reg b := by
    obtain ⟨Bt, eBt⟩ := good_bdry S.R S.hr0 S.hpar S.o gB ⟨_, hreg⟩
    have := far_end S.R (good_inv S.R S.hr0 S.hpar S.o gB) (good_D2 S.R S.hr0 S.hpar S.o gB)
      (by rw [← eBt]; exact ⟨by intro h; have := Bt.hm; simp [h] at this, Bt.chain, Bt.wrap, Bt.nd⟩) hreg
    exact this
  have hlb : S.L b = minLev S.L c + 1 := by rw [hl]; exact S.X_lev hx ha
  have hH : (toGC S.R S.hr0 S.hpar S.L c).aug.H ax < (toGC S.R S.hr0 S.hpar S.L c).aug.H (.inr q) := by
    rcases S.slot_addr hB hbB hlb atb with h|h|⟨q', h⟩
    · rcases hends _ (.inl h) with h'|h'
      · exfalso; rw [h'] at atb
        exact hown ((atE_same S.R S.hr0 S.hpar S.o S.hdeg S.hG S.g hat atb))
      · exact h'
    · rcases hends _ (.inr h) with h'|h'
      · exfalso; rw [h'] at atb
        exact hown ((atE_same S.R S.hr0 S.hpar S.o S.hdeg S.hG S.g hat atb))
      · exact h'
    · rw [h]; exact hup q' (by rw [← h]; exact em)
  rw [S.pos_lt_iff, S.tv_tri, S.tv_tri, eva, evb]
  exact .inr ⟨rfl, .inl hH⟩

/-! ## Upper and lower incidences (`lem:multi-p3t`) -/

/-- Incidences of `I_t`. -/
def IsT (a b : V) : Prop :=
  (S.tri a ≠ S.tri b ∧ S.L b = S.L a ∧ S.pos (S.tri a) < S.pos (S.tri b)) ∨
    (S.L b = S.L a + 1 ∧ (S.tcls (S.tri a) (S.tri b)).val = 2)

/-- Incidences of `I_mb`. -/
def IsM (a b : V) : Prop :=
  (S.tri a ≠ S.tri b ∧ S.L b = S.L a ∧ S.pos (S.tri b) < S.pos (S.tri a)) ∨
    (S.L b = S.L a + 1 ∧ 3 ≤ (S.tcls (S.tri a) (S.tri b)).val)

theorem not_TM {a b : V} (ht : S.IsT a b) (hm : S.IsM a b) : False := by
  rcases ht with ⟨-, l, p⟩|⟨l, c⟩ <;> rcases hm with ⟨-, l', p'⟩|⟨l', c'⟩
    <;> omega

/-- **No lower incidence at the lower end of a slot.** -/
theorem up_noM {c₀ B : DTree G} {p : List (Fin 3)} {eL eR : E3} {iL iR : Fin 3}
    (hB : SlotRel S.R S.hr0 S.hpar S.L S.t₀ c₀ B p eL eR iL iR)
    {sB : G.Dart → F2} {PB : Fin 3 → List G.Dart} {dB : G.Dart} {chB : Fin 3 → DTree G}
    (eB : B = .node sB PB dB chB) (hrs : ¬ Interior sB S.o.fst)
    {x₀ : V} {ax : E3} (hx : AtE S.R S.hr0 S.hpar S.L S.t₀ c₀ x₀ ax) (hxi : Interior S.t₀.reg x₀)
    (hU : UpAt (toGC S.R S.hr0 S.hpar S.L c₀).aug.H ax eL eR)
    {a b : V} (hab : G.Adj a b) (ha : S.own a = S.own x₀) (hreg : B.reg ⟨(a, b), hab⟩ = 1) :
    ¬ S.IsM a b := by
  rintro (⟨hne, hl, hp⟩|⟨hl, hc⟩)
  · have := S.up_level hB eB hrs hx hxi hU hab ha hl (fun e => hne (Subtype.ext e)) hreg
    omega
  · obtain ⟨hup, hends⟩ := S.up_hyps hB eB hrs hU
    have := S.bind_up hB eB hx hxi hup hends hab ha hl hreg
    omega

end Setup
end Q33.PhaseC
