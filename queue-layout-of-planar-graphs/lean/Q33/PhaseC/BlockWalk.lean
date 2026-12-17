import Q33.PhaseC.SlotWalk

/-!
# The walk at the node of a tripod

For the node `N` creating the tripod of `x₀`, the blocks of the walk are the
children of `N`. A child that is a slot of the component of `x₀` with `x₀`
as an end has its items in increasing block-relative in-order (`rs_block`).
-/

namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V}

namespace Setup
variable (S : Setup V G)

/-- The root region excludes its boundary darts. -/
theorem excl_root : Excl S.t₀ := by
  intro b hb
  rw [S.reg_eq, inner_apply S.R S.tri3, if_pos]
  unfold DTree.bdry at hb
  rw [S.hseg] at hb
  simpa [rootSeg] using hb

/-- Tripod vertices of a node are the vertices with the label of any of them. -/
theorem tv_own {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (hsub : S.t₀.Sub (.node s P d ch)) (hrs : ¬ Interior s S.o.fst) {x₀ : V} {i : Fin 3}
    (hx₀ : OnPath S.hr0 S.hpar hrs (corner S.R d i) x₀) (v : V) :
    TV S.R S.hr0 S.hpar hrs d v ↔ S.own v = S.own x₀ := by
  obtain ⟨dd, h1, h2⟩ := onTri_own S.R S.hr0 S.hpar S.o S.hdeg S.hG S.g hsub
    (x := x₀) ⟨s, P, d, ch, hrs, i, rfl, hx₀⟩
  constructor
  · rintro ⟨i', hv⟩
    have := h2 v ⟨s, P, d, ch, hrs, i', rfl, hv⟩
    exact this.trans h1.symm
  · intro h
    have e : S.own v = .inl (some dd) := h.trans h1
    have hdd : dd = d := by
      have := node_tid S.R S.hr0 S.hpar (s := s) (P := P) (ch := ch) hrs hx₀
      have hi : Interior S.t₀.reg x₀ := fun e he =>
        reg_sub S.R S.hr0 S.hpar S.o S.g hsub e (onPath_interior S.hr0 S.hpar hrs hx₀ e he)
      have h1' := h1
      unfold Setup.own Q33.PhaseC.own at h1'
      rw [if_pos hi, (tid_sub S.R S.hr0 S.hpar S.o S.hdeg S.hG S.g hsub
        (onPath_interior S.hr0 S.hpar hrs hx₀)).1, this] at h1'
      simp at h1'; exact h1'.symm
    subst hdd
    exact ⟨_, same_node S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g hsub hrs e⟩

/-- **Slot blocks.** In a child of the node of `x₀` that is a slot of its
component with `x₀` as an end, the walk meets the items in increasing order. -/
theorem rs_block {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (hsub : S.t₀.Sub (.node s P d ch)) (hrs : ¬ Interior s S.o.fst) {x₀ : V} {i : Fin 3}
    (hx₀ : OnPath S.hr0 S.hpar hrs (corner S.R d i) x₀)
    {c₀ : DTree G} (hc₀ : S.IsRoot c₀) {ax : E3} (hat : AtE S.R S.hr0 S.hpar S.L S.t₀ c₀ x₀ ax)
    (j : Fin 3) {p : List (Fin 3)} {eL eR : E3} {iL iR : Fin 3}
    (hB : SlotRel S.R S.hr0 S.hpar S.L S.t₀ c₀ (ch j) p eL eR iL iR) (hend : ax = eL ∨ ax = eR) :
    RS S.R (bch S.R S.hr0 S.hpar hrs d j) (ch j).reg (fun e => S.oi hc₀ p eL eR e.snd)
      (slI (lc p eL eR ax)) ordI (ch j).reg := by
  have gN := good_sub S.R S.hr0 S.hpar S.o S.g hsub
  have xN := excl_sub S.R S.hr0 S.hpar S.o S.g S.excl_root hsub
  have gj := gN.2.2.2 j
  have xj := excl_child S.R S.hr0 S.hpar S.o gN xN j
  by_cases h2 : 2 ≤ (bch S.R S.hr0 S.hpar hrs d j).length
  swap
  · rintro e e' ⟨⟨i', hi', -⟩, -⟩; omega
  by_cases hne : ∃ e, (ch j).reg e = 1
  swap
  · push_neg at hne; intro e e' _ _ Ee; exact absurd Ee (hne e)
  obtain ⟨Bt, eBt⟩ := good_bdry S.R S.hr0 S.hpar S.o gj hne
  have hXe : (fun v => S.own v = S.own x₀) = TV S.R S.hr0 S.hpar hrs d :=
    funext fun v => propext (S.tv_own hsub hrs hx₀ v).symm
  have T := block_tsc S.R S.hr0 S.hpar S.o S.tri3 S.hdeg S.hG gN xN hrs j h2
  rw [← hXe] at T
  have hXB : ∀ v, S.own v = S.own x₀ → ¬ Interior (ch j).reg v := by
    intro v hv hint
    have tv := (S.tv_own hsub hrs hx₀ v).mpr hv
    obtain ⟨i', hi'⟩ := tv
    exact path_not_child S.R S.hr0 S.hpar S.o S.hdeg S.hG gN hrs j v ⟨i', hi'⟩ hint
  have nLR : ∀ (h : eL ≠ ax), eR = ax := fun h => (hend.resolve_left (Ne.symm h)).symm
  refine S.rs_slot hc₀ hB hat xj hXB (good_inv S.R S.hr0 S.hpar S.o gj) Bt
    (by rw [eBt]; exact good_D2 S.R S.hr0 S.hpar S.o gj) (by rw [eBt]; exact xj) (fun _ h => h)
    _ (bch_chain S.R S.hr0 S.hpar hrs j) (by rw [eBt]; exact bch_in S.R S.hr0 S.hpar S.o S.tri3 gN xN hrs j)
    (bch_inj S.R S.hr0 S.hpar S.o S.tri3 gN hrs j)
    (fun i' h => (S.tv_own hsub hrs hx₀ _).mp (bch_tv S.R S.hr0 S.hpar S.tri3 hrs j i' h))
    (ch j) ⟨[], eL, eR, iL, iR, by simpa using hB, hend, .refl, ?_, ?_⟩ _ _ T
  · intro h q; rw [lc_L]; trivial
  · intro h q
    have : eR ≠ eL := fun e => h (hend.elim (fun h1 => e.trans h1.symm) (fun h2 => h2.symm))
    rw [lc_R this]; trivial

end Setup
end Q33.PhaseC
