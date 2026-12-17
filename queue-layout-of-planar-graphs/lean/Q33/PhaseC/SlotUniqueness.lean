import Q33.PhaseC.SlotKinds

/-!
# Uniqueness of slot data

A node of the decomposition tree has a unique parent (`parent_unique`), so a
slot node determines its component root and its address (`slot_unique`);
with `slot_det` it also determines its ends.
-/

namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (d_out : G.Dart)

/-- **Parents are unique.** -/
theorem parent_unique {t₀ : DTree G} (g : Good R hr0 hpar d_out t₀)
    {s₁ s₂ : G.Dart → F2} {P₁ P₂ : Fin 3 → List G.Dart} {d₁ d₂ : G.Dart} {ch₁ ch₂ : Fin 3 → DTree G}
    (h₁ : t₀.Sub (.node s₁ P₁ d₁ ch₁)) (h₂ : t₀.Sub (.node s₂ P₂ d₂ ch₂)) {j₁ j₂ : Fin 3} {N : DTree G}
    (e₁ : ch₁ j₁ = N) (e₂ : ch₂ j₂ = N) (ne : ∃ e, N.reg e = 1) :
    DTree.node s₁ P₁ d₁ ch₁ = .node s₂ P₂ d₂ ch₂ ∧ j₁ = j₂ := by
  obtain ⟨e, he⟩ := ne
  have g₁ := good_sub R hr0 hpar d_out g h₁
  have g₂ := good_sub R hr0 hpar d_out g h₂
  have r₁ : s₁ e = 1 := child_reg_sub R hr0 hpar d_out g₁ j₁ e (e₁ ▸ he)
  have r₂ : s₂ e = 1 := child_reg_sub R hr0 hpar d_out g₂ j₂ e (e₂ ▸ he)
  -- one direction of the comparison
  have key : ∀ {s₁ s₂ : G.Dart → F2} {P₁ P₂ : Fin 3 → List G.Dart} {d₁ d₂ : G.Dart}
      {ch₁ ch₂ : Fin 3 → DTree G} {j₁ j₂ : Fin 3}, Good R hr0 hpar d_out (.node s₁ P₁ d₁ ch₁) →
      Good R hr0 hpar d_out (.node s₂ P₂ d₂ ch₂) →
      (DTree.node s₁ P₁ d₁ ch₁).Sub (.node s₂ P₂ d₂ ch₂) → ch₁ j₁ = N → ch₂ j₂ = N →
      DTree.node s₁ P₁ d₁ ch₁ = .node s₂ P₂ d₂ ch₂ ∧ j₁ = j₂ := by
    intro s₁ s₂ P₁ P₂ d₁ d₂ ch₁ ch₂ j₁ j₂ g₁ g₂ hs e₁ e₂
    rcases sub_top hs with q|⟨j, hj⟩
    · refine ⟨q.symm, ?_⟩
      injection q with _ _ _ q4
      subst q4
      exact ((node_parts R hr0 hpar d_out g₂).2.2.1 j₂ j₁ e (e₂ ▸ he) (e₁ ▸ he)).symm
    · exfalso
      -- `N` lies in the child `j` of the first node
      have gj := g₁.2.2.2 j
      have inj : (ch₁ j).reg e = 1 := reg_sub R hr0 hpar d_out gj hj e
        (child_reg_sub R hr0 hpar d_out g₂ j₂ e (e₂ ▸ he))
      have jj : j = j₁ := (node_parts R hr0 hpar d_out g₁).2.2.1 j j₁ e inj (e₁ ▸ he)
      subst jj
      have l1 : size s₂ ≤ size (ch₁ j).reg := size_sub R hr0 hpar d_out gj hj
      have l2 := child_size R hr0 hpar d_out g₂ j₂
      rw [e₂, ← e₁] at l2
      omega
  rcases laminar R hr0 hpar d_out g h₁ h₂ ⟨e, r₁, r₂⟩ with q|q
  · exact key g₁ g₂ q e₁ e₂
  · obtain ⟨a, b⟩ := key g₂ g₁ q e₂ e₁
    exact ⟨a.symm, b.symm⟩

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V}

namespace Setup
variable (S : Setup V G)

theorem slot_node {c N : DTree G} {p : List (Fin 3)} {eL eR : E3} {iL iR : Fin 3}
    (h : SlotRel S.R S.hr0 S.hpar S.L S.t₀ c N p eL eR iL iR) : S.t₀.Sub N :=
  (slot_root S.R S.hr0 S.hpar h).1.trans (slot_sub S.R S.hr0 S.hpar h)

/-- The top child of a slot node without a face child is its pendant child. -/
theorem top_type {c N : DTree G} {p : List (Fin 3)} {eL eR : E3} {iL iR : Fin 3}
    (h : SlotRel S.R S.hr0 S.hpar S.L S.t₀ c N p eL eR iL iR)
    {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (hN : N = .node s P d ch) (_hrs : ¬ Interior s S.o.fst)
    (hnf : ¬ ∃ j, ctype S.L (minLev S.L (.node s P d ch)) (ch j) = 3) :
    ctype S.L (minLev S.L (.node s P d ch)) (ch (pick S.L (minLev S.L (.node s P d ch)) ch 1)) = 1 := by
  obtain ⟨c', -, h2|h2⟩ := S.slot_blocks h hN
  · subst hN; exact absurd ⟨_, h2.2⟩ hnf
  · subst hN; exact pick_spec ⟨_, h2.1⟩

/-- **Slot nodes determine their component and address.** -/
theorem slot_unique {c N : DTree G} {p : List (Fin 3)} {eL eR : E3} {iL iR : Fin 3}
    (h : SlotRel S.R S.hr0 S.hpar S.L S.t₀ c N p eL eR iL iR) :
    ∀ {c' N' : DTree G} {p' : List (Fin 3)} {eL' eR' : E3} {iL' iR' : Fin 3},
      SlotRel S.R S.hr0 S.hpar S.L S.t₀ c' N' p' eL' eR' iL' iR' → N' = N → (∃ e, N.reg e = 1) →
      c = c' ∧ p = p' := by
  have g := S.g
  induction h with
  | @root s P d ch j hsub hrs hroot hj =>
    intro c' N' p' eL' eR' iL' iR' h' eN ne
    cases h' with
    | @root s' P' d' ch' j' hsub' hrs' hroot' hj' =>
      obtain ⟨e1, e2⟩ := parent_unique S.R S.hr0 S.hpar S.o g hsub' hsub eN rfl ne
      injection e1 with a1 a2 a3 a4
      subst a1 a2 a3 a4 e2
      exact ⟨rfl, rfl⟩
    | @left c₁ N₁ p₁ eL₁ eR₁ iL₁ iR₁ s' P' d' ch' h₁ hN₁ hrs' =>
      subst hN₁
      obtain ⟨e1, -⟩ := parent_unique S.R S.hr0 S.hpar S.o g (S.slot_node h₁) hsub eN rfl ne
      have I := slot_inv S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 h₁
      have hnr := (slot_types S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 I hrs').2.2
      rw [e1] at hnr
      exact absurd hroot hnr
    | @right c₁ N₁ p₁ eL₁ eR₁ iL₁ iR₁ s' P' d' ch' h₁ hN₁ hrs' =>
      subst hN₁
      obtain ⟨e1, -⟩ := parent_unique S.R S.hr0 S.hpar S.o g (S.slot_node h₁) hsub eN rfl ne
      have I := slot_inv S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 h₁
      have hnr := (slot_types S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 I hrs').2.2
      rw [e1] at hnr
      exact absurd hroot hnr
    | @top c₁ N₁ p₁ eL₁ eR₁ iL₁ iR₁ s' P' d' ch' h₁ hN₁ hrs' _ _ _ =>
      subst hN₁
      obtain ⟨e1, -⟩ := parent_unique S.R S.hr0 S.hpar S.o g (S.slot_node h₁) hsub eN rfl ne
      have I := slot_inv S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 h₁
      have hnr := (slot_types S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 I hrs').2.2
      rw [e1] at hnr
      exact absurd hroot hnr
  | @left c N p eL eR iL iR s P d ch h hN hrs ih =>
    subst hN
    intro c' N' p' eL' eR' iL' iR' h' eN ne
    have hsub := S.slot_node h
    have I := slot_inv S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 h
    obtain ⟨t0, t2, hnr⟩ := slot_types S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 I hrs
    have t0 : ctype S.L (minLev S.L (DTree.node s P d ch)) (ch (pick S.L (minLev S.L (DTree.node s P d ch)) ch 0)) = 0 := t0
    have t2 : ctype S.L (minLev S.L (DTree.node s P d ch)) (ch (pick S.L (minLev S.L (DTree.node s P d ch)) ch 2)) = 2 := t2
    cases h' with
    | @root s' P' d' ch' j' hsub' hrs' hroot' hj' =>
      obtain ⟨e1, -⟩ := parent_unique S.R S.hr0 S.hpar S.o g hsub' hsub eN rfl ne
      rw [e1] at hroot'
      exact absurd hroot' hnr
    | @left c₁ N₁ p₁ eL₁ eR₁ iL₁ iR₁ s' P' d' ch' h₁ hN₁ hrs' =>
      subst hN₁
      obtain ⟨e1, -⟩ := parent_unique S.R S.hr0 S.hpar S.o g (S.slot_node h₁) hsub eN rfl ne
      injection e1 with a1 a2 a3 a4
      subst a1 a2 a3 a4
      obtain ⟨rfl, rfl⟩ := ih h₁ rfl (good_sub S.R S.hr0 S.hpar S.o S.g hsub).2.1
      exact ⟨rfl, rfl⟩
    | @right c₁ N₁ p₁ eL₁ eR₁ iL₁ iR₁ s' P' d' ch' h₁ hN₁ hrs' =>
      subst hN₁
      obtain ⟨e1, e2⟩ := parent_unique S.R S.hr0 S.hpar S.o g (S.slot_node h₁) hsub eN rfl ne
      injection e1 with a1 a2 a3 a4
      subst a1 a2 a3 a4
      have x1 := congrArg (fun j => ctype S.L (minLev S.L (DTree.node s' P' d' ch')) (ch' j)) e2
      simp only [t0, t2] at x1
      exact absurd x1 (by decide)
    | @top c₁ N₁ p₁ eL₁ eR₁ iL₁ iR₁ s' P' d' ch' h₁ hN₁ hrs' hreal hnf hc =>
      subst hN₁
      obtain ⟨e1, e2⟩ := parent_unique S.R S.hr0 S.hpar S.o g (S.slot_node h₁) hsub eN rfl ne
      injection e1 with a1 a2 a3 a4
      subst a1 a2 a3 a4
      have t1 := S.top_type h₁ rfl hrs hnf
      have x1 := congrArg (fun j => ctype S.L (minLev S.L (DTree.node s' P' d' ch')) (ch' j)) e2
      simp only [t0, t1] at x1
      exact absurd x1 (by decide)
  | @right c N p eL eR iL iR s P d ch h hN hrs ih =>
    subst hN
    intro c' N' p' eL' eR' iL' iR' h' eN ne
    have hsub := S.slot_node h
    have I := slot_inv S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 h
    obtain ⟨t0, t2, hnr⟩ := slot_types S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 I hrs
    have t0 : ctype S.L (minLev S.L (DTree.node s P d ch)) (ch (pick S.L (minLev S.L (DTree.node s P d ch)) ch 0)) = 0 := t0
    have t2 : ctype S.L (minLev S.L (DTree.node s P d ch)) (ch (pick S.L (minLev S.L (DTree.node s P d ch)) ch 2)) = 2 := t2
    cases h' with
    | @root s' P' d' ch' j' hsub' hrs' hroot' hj' =>
      obtain ⟨e1, -⟩ := parent_unique S.R S.hr0 S.hpar S.o g hsub' hsub eN rfl ne
      rw [e1] at hroot'
      exact absurd hroot' hnr
    | @left c₁ N₁ p₁ eL₁ eR₁ iL₁ iR₁ s' P' d' ch' h₁ hN₁ hrs' =>
      subst hN₁
      obtain ⟨e1, e2⟩ := parent_unique S.R S.hr0 S.hpar S.o g (S.slot_node h₁) hsub eN rfl ne
      injection e1 with a1 a2 a3 a4
      subst a1 a2 a3 a4
      have x1 := congrArg (fun j => ctype S.L (minLev S.L (DTree.node s' P' d' ch')) (ch' j)) e2
      simp only [t0, t2] at x1
      exact absurd x1 (by decide)
    | @right c₁ N₁ p₁ eL₁ eR₁ iL₁ iR₁ s' P' d' ch' h₁ hN₁ hrs' =>
      subst hN₁
      obtain ⟨e1, -⟩ := parent_unique S.R S.hr0 S.hpar S.o g (S.slot_node h₁) hsub eN rfl ne
      injection e1 with a1 a2 a3 a4
      subst a1 a2 a3 a4
      obtain ⟨rfl, rfl⟩ := ih h₁ rfl (good_sub S.R S.hr0 S.hpar S.o S.g hsub).2.1
      exact ⟨rfl, rfl⟩
    | @top c₁ N₁ p₁ eL₁ eR₁ iL₁ iR₁ s' P' d' ch' h₁ hN₁ hrs' hreal hnf hc =>
      subst hN₁
      obtain ⟨e1, e2⟩ := parent_unique S.R S.hr0 S.hpar S.o g (S.slot_node h₁) hsub eN rfl ne
      injection e1 with a1 a2 a3 a4
      subst a1 a2 a3 a4
      have t1 := S.top_type h₁ rfl hrs hnf
      have x1 := congrArg (fun j => ctype S.L (minLev S.L (DTree.node s' P' d' ch')) (ch' j)) e2
      simp only [t2, t1] at x1
      exact absurd x1 (by decide)
  | @top c N p eL eR iL iR s P d ch h hN hrs hreal hnf hc ih =>
    subst hN
    intro c' N' p' eL' eR' iL' iR' h' eN ne
    have hsub := S.slot_node h
    have I := slot_inv S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 h
    obtain ⟨t0, t2, hnr⟩ := slot_types S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 I hrs
    have t0 : ctype S.L (minLev S.L (DTree.node s P d ch)) (ch (pick S.L (minLev S.L (DTree.node s P d ch)) ch 0)) = 0 := t0
    have t2 : ctype S.L (minLev S.L (DTree.node s P d ch)) (ch (pick S.L (minLev S.L (DTree.node s P d ch)) ch 2)) = 2 := t2
    have t1 := S.top_type h rfl hrs hnf
    cases h' with
    | @root s' P' d' ch' j' hsub' hrs' hroot' hj' =>
      obtain ⟨e1, -⟩ := parent_unique S.R S.hr0 S.hpar S.o g hsub' hsub eN rfl ne
      rw [e1] at hroot'
      exact absurd hroot' hnr
    | @left c₁ N₁ p₁ eL₁ eR₁ iL₁ iR₁ s' P' d' ch' h₁ hN₁ hrs' =>
      subst hN₁
      obtain ⟨e1, e2⟩ := parent_unique S.R S.hr0 S.hpar S.o g (S.slot_node h₁) hsub eN rfl ne
      injection e1 with a1 a2 a3 a4
      subst a1 a2 a3 a4
      have x1 := congrArg (fun j => ctype S.L (minLev S.L (DTree.node s' P' d' ch')) (ch' j)) e2
      simp only [t0, t1] at x1
      exact absurd x1 (by decide)
    | @right c₁ N₁ p₁ eL₁ eR₁ iL₁ iR₁ s' P' d' ch' h₁ hN₁ hrs' =>
      subst hN₁
      obtain ⟨e1, e2⟩ := parent_unique S.R S.hr0 S.hpar S.o g (S.slot_node h₁) hsub eN rfl ne
      injection e1 with a1 a2 a3 a4
      subst a1 a2 a3 a4
      have x1 := congrArg (fun j => ctype S.L (minLev S.L (DTree.node s' P' d' ch')) (ch' j)) e2
      simp only [t2, t1] at x1
      exact absurd x1 (by decide)
    | @top c₁ N₁ p₁ eL₁ eR₁ iL₁ iR₁ s' P' d' ch' h₁ hN₁ hrs' hreal' hnf' hc' =>
      subst hN₁
      obtain ⟨e1, -⟩ := parent_unique S.R S.hr0 S.hpar S.o g (S.slot_node h₁) hsub eN rfl ne
      injection e1 with a1 a2 a3 a4
      subst a1 a2 a3 a4
      obtain ⟨rfl, rfl⟩ := ih h₁ rfl (good_sub S.R S.hr0 S.hpar S.o S.g hsub).2.1
      exact ⟨rfl, rfl⟩

end Setup
end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V}

namespace Setup
variable (S : Setup V G)

/-- The face child at the top of a face relation. -/
theorem face_top {D N F : DTree G} {p : List (Fin 3)} {eL eR : E3}
    (h : FaceRel S.R S.hr0 S.hpar S.L S.t₀ D N p eL eR F) :
    ∃ iL iR s P d ch j, SlotRel S.R S.hr0 S.hpar S.L S.t₀ D N p eL eR iL iR ∧ N = .node s P d ch ∧
      ¬ Interior s S.o.fst ∧ ctype S.L (minLev S.L N) (ch j) = 3 ∧ (ch j).Sub F := by
  induction h with
  | mid hrel hN hrs j hj => exact ⟨_, _, _, _, _, _, j, hrel, hN, hrs, hj, .refl⟩
  | sub _ hF j _ ih =>
    obtain ⟨iL, iR, s', P', d', ch', j', hrel, hN, hrs, hj', hsub⟩ := ih
    subst hF
    exact ⟨iL, iR, s', P', d', ch', j', hrel, hN, hrs, hj', .child j hsub⟩

/-- Inversion of a subtree relation ending at a child. -/
theorem sub_child_inv {t : DTree G} (ht : S.t₀.Sub t) {s : G.Dart → F2} {P : Fin 3 → List G.Dart}
    {d : G.Dart} {ch : Fin 3 → DTree G} (hN : S.t₀.Sub (.node s P d ch)) {j : Fin 3}
    (ne : ∃ e, (ch j).reg e = 1) (h : t.Sub (ch j)) : t = ch j ∨ t.Sub (.node s P d ch) := by
  generalize eX : ch j = X at h ne ⊢
  cases h with
  | refl => exact .inl rfl
  | @child s' P' d' ch' j' h' =>
    right
    have h₂ : S.t₀.Sub (.node s' P' d' ch') := ht.trans h'
    obtain ⟨e1, -⟩ := parent_unique S.R S.hr0 S.hpar S.o S.g h₂ hN rfl eX ne
    rw [← e1]; exact h'

/-- **The face data of a component is unique.** -/
theorem pf_unique {c : DTree G} (ne : ∃ e, c.reg e = 1) {x x' : DTree G × DTree G × List (Fin 3) × E3 × E3}
    (hx : S.PF c x) (hx' : S.PF c x') : x = x' := by
  obtain ⟨D, N, p, eL, eR⟩ := x
  obtain ⟨D', N', p', eL', eR'⟩ := x'
  obtain ⟨F, hF, hFc, hlev⟩ := hx
  obtain ⟨F', hF', hF'c, hlev'⟩ := hx'
  simp only at hF hFc hlev hF' hF'c hlev'
  obtain ⟨iL, iR, s, P, d, ch, j, hrel, hN, hrs, hj, hs⟩ := S.face_top hF
  obtain ⟨iL', iR', s', P', d', ch', j', hrel', hN', hrs', hj', hs'⟩ := S.face_top hF'
  have tN := S.slot_node hrel
  have tN' := S.slot_node hrel'
  rw [hN] at tN
  rw [hN'] at tN'
  have t0 : S.t₀.Sub (ch j) := .child j tN
  have t0' : S.t₀.Sub (ch' j') := .child j' tN'
  have hc0 := hs.trans hFc
  have hc0' := hs'.trans hF'c
  obtain ⟨e, he⟩ := ne
  have g0 := good_sub S.R S.hr0 S.hpar S.o S.g t0
  have g0' := good_sub S.R S.hr0 S.hpar S.o S.g t0'
  have ej : (ch j).reg e = 1 := reg_sub S.R S.hr0 S.hpar S.o g0 hc0 e he
  have ej' : (ch' j').reg e = 1 := reg_sub S.R S.hr0 S.hpar S.o g0' hc0' e he
  have mm : minLev S.L N = minLev S.L N' := by omega
  -- the boundary of a face child is on the level above its node
  have fl : ∀ {D N : DTree G} {p : List (Fin 3)} {eL eR : E3} {iL iR : Fin 3} {s : G.Dart → F2}
      {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G} {j : Fin 3},
      SlotRel S.R S.hr0 S.hpar S.L S.t₀ D N p eL eR iL iR → N = .node s P d ch → ¬ Interior s S.o.fst →
      ctype S.L (minLev S.L N) (ch j) = 3 →
      ∀ x ∈ (ch j).bdry.map (fun e => e.fst), S.L x = minLev S.L N + 1 := by
    intro D N p eL eR iL iR s P d ch j hrel hN hrs hj x hx
    exact ((face_inv S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0
      (FaceRel.mid hrel hN hrs j hj)).2.2 x hx).1
  -- a node inside a face child has its boundary above the level of the face child's node
  have inside : ∀ {N₁ N₂ : DTree G} {s₁ : G.Dart → F2} {P₁ : Fin 3 → List G.Dart} {d₁ : G.Dart}
      {ch₁ : Fin 3 → DTree G} {j₁ : Fin 3}, S.t₀.Sub (ch₁ j₁) →
      (∀ x ∈ (ch₁ j₁).bdry.map (fun e => e.fst), S.L x = minLev S.L N₁ + 1) →
      (ch₁ j₁).Sub N₂ → N₂.bdry ≠ [] → minLev S.L N₁ + 1 ≤ minLev S.L N₂ := by
    intro N₁ N₂ s₁ P₁ d₁ ch₁ j₁ ht hb hsub hne
    obtain ⟨ge, -⟩ := low_labels S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g ht
      (ℓ := minLev S.L N₁ + 1) (fun x hx => (hb x hx).ge) hsub
    have hne' : N₂.bdry.map (fun e => S.L e.fst) ≠ [] := by
      intro h; apply hne; exact List.map_eq_nil_iff.mp h
    obtain ⟨b, hb', eb⟩ := List.mem_map.mp (lmin_mem hne')
    unfold minLev; rw [← eb]; exact ge _ (List.mem_map_of_mem hb')
  have nbN : ∀ {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G},
      S.t₀.Sub (.node s P d ch) → (DTree.node s P d ch).bdry ≠ [] := by
    intro s P d ch h
    have gN := good_sub S.R S.hr0 S.hpar S.o S.g h
    exact (node_closed S.R S.hr0 S.hpar S.o S.hdeg S.hG gN).1.1
  have same : ch j = ch' j' := by
    rcases laminar S.R S.hr0 S.hpar S.o S.g t0 t0' ⟨e, ej, ej'⟩ with q|q
    · rcases S.sub_child_inv t0 tN' ⟨e, ej'⟩ q with q|q
      · exact q
      · exfalso
        have := inside (N₁ := N) (s₁ := s) (P₁ := P) (d₁ := d) (ch₁ := ch) (j₁ := j) t0
          (fl hrel hN hrs hj) q (nbN tN')
        rw [← hN'] at this
        omega
    · rcases S.sub_child_inv t0' tN ⟨e, ej⟩ q with q|q
      · exact q.symm
      · exfalso
        have := inside (N₁ := N') (s₁ := s') (P₁ := P') (d₁ := d') (ch₁ := ch') (j₁ := j') t0'
          (fl hrel' hN' hrs' hj') q (nbN tN)
        rw [← hN] at this
        omega
  obtain ⟨e1, -⟩ := parent_unique S.R S.hr0 S.hpar S.o S.g tN tN' same rfl ⟨e, ej'⟩
  rw [← hN, ← hN'] at e1
  subst e1
  obtain ⟨rfl, rfl⟩ := S.slot_unique hrel hrel' rfl (by rw [hN]; exact (good_sub S.R S.hr0 S.hpar S.o S.g tN).2.1)
  obtain ⟨-, rfl, rfl, -, -⟩ := slot_det S.R S.hr0 S.hpar hrel hrel'
  rfl

end Setup
end Q33.PhaseC
