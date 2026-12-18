import Q33.PhaseC.FaceWalk

/-!
# The walk order along slots of a component

Inside a slot of the component of a tripod `x` with `x` as an end, the
items met by the walk at `x` (tripods of the component, by their addresses
relative to the block) appear in increasing in-order.
-/

namespace Q33.P3T

theorem in3_prefix : ∀ (p a b : List (Fin 3)), in3 (p ++ a) (p ++ b) ↔ in3 a b
  | [], _, _ => Iff.rfl
  | x :: p, a, b => by simp only [List.cons_append, in3, if_true]; exact in3_prefix p a b

theorem in3_left (p q : List (Fin 3)) : in3 (p ++ 0 :: q) p := by
  have := (in3_prefix p (0 :: q) []).mpr (by simp [in3])
  simpa using this

theorem in3_right (p q : List (Fin 3)) : in3 p (p ++ 2 :: q) := by
  have := (in3_prefix p [] (2 :: q)).mpr (by simp [in3])
  simpa using this

theorem in3_lr (p q q' : List (Fin 3)) : in3 (p ++ 0 :: q) (p ++ 2 :: q') :=
  (in3_prefix p _ _).mpr (by simp [in3])

end Q33.P3T

namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)

/-- **The ends of a slot lie outside its subtree.** -/
theorem slot_ends_out {L : V → ℕ} {t₀ c N : DTree G} {p : List (Fin 3)} {eL eR : E3} {iL iR : Fin 3}
    (h : SlotRel R hr0 hpar L t₀ c N p eL eR iL iR) :
    (∀ q, eL ≠ .inr (p ++ q)) ∧ (∀ q, eR ≠ .inr (p ++ q)) := by
  have len : ∀ (p q : List (Fin 3)) (k : Fin 3) (q' : List (Fin 3)), (Sum.inr p : E3) ≠ .inr (p ++ k :: q') := by
    intro p _ k q' e; have := congrArg List.length (Sum.inr.inj e); simp at this
  induction h with
  | root j hsub hrs hroot hj =>
    exact ⟨fun q e => (by simp at e), fun q e => (by simp at e)⟩
  | @left c N p eL eR iL iR s P d ch h hN hrs ih =>
    have lenA : ∀ (A q : List (Fin 3)), A ≠ [] → (Sum.inr p : E3) ≠ .inr (p ++ A ++ q) := by
      intro A q hA e
      have h' := congrArg List.length (Sum.inr.inj e)
      simp only [List.length_append] at h'
      have := List.length_pos_iff.mpr hA; omega
    by_cases w : (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L N) ch 0)).seg 2 = []
    · have w' : ¬ ((∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L N) ch 0)).seg 2 ≠ []) := fun h => h.2 w.2
      simp only [if_pos w, if_neg w']
      exact ⟨fun q e => ih.1 ([0, 0] ++ q) (by simp [e]), fun q e => ih.1 ([0, 0] ++ q) (by simp [e])⟩
    · by_cases w' : (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L N) ch 0)).seg 2 ≠ []
      · simp only [if_neg w, if_pos w']
        exact ⟨fun q e => ih.1 ([0] ++ q) (by simp [e]), fun q e => lenA [0] q (by simp) (by simp [e])⟩
      · simp only [if_neg w, if_neg w']
        exact ⟨fun q e => ih.1 ([0] ++ q) (by simp [e]), fun q e => ih.1 ([0] ++ q) (by simp [e])⟩
  | @right c N p eL eR iL iR s P d ch h hN hrs ih =>
    have lenA : ∀ (A q : List (Fin 3)), A ≠ [] → (Sum.inr p : E3) ≠ .inr (p ++ A ++ q) := by
      intro A q hA e
      have h' := congrArg List.length (Sum.inr.inj e)
      simp only [List.length_append] at h'
      have := List.length_pos_iff.mpr hA; omega
    by_cases w : (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L N) ch 2)).seg 2 = []
    · have w' : ¬ ((∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L N) ch 2)).seg 2 ≠ []) := fun h => h.2 w.2
      simp only [if_pos w, if_neg w']
      exact ⟨fun q e => ih.2 ([2, 2] ++ q) (by simp [e]), fun q e => ih.2 ([2, 2] ++ q) (by simp [e])⟩
    · by_cases w' : (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch (pick L (minLev L N) ch 2)).seg 2 ≠ []
      · simp only [if_neg w, if_pos w']
        exact ⟨fun q e => lenA [2] q (by simp) (by simp [e]), fun q e => ih.2 ([2] ++ q) (by simp [e])⟩
      · simp only [if_neg w, if_neg w']
        exact ⟨fun q e => ih.2 ([2] ++ q) (by simp [e]), fun q e => ih.2 ([2] ++ q) (by simp [e])⟩
  | @top c N p eL eR iL iR s P d ch h hN hrs hreal hnf hc ih =>
    exact ⟨fun q e => (len p [] 1 q (by simp [e])), fun q e => (len p [] 1 q (by simp [e]))⟩

/-- Slots with two end segments have two distinct ends. -/
theorem stack_ne {L : V → ℕ} {t₀ c N : DTree G} {p : List (Fin 3)} {eL eR : E3} {iL iR : Fin 3}
    (h : SlotRel R hr0 hpar L t₀ c N p eL eR iL iR) (hi : iL ≠ iR) : eL ≠ eR := by
  rcases slot_cases R hr0 hpar h with ⟨-, -, -, -, -, -, -, -, -, -, rfl, rfl⟩|
    ⟨q, eL₀, eR₀, iL₀, iR₀, s, P, d, ch, hrs, hq, H⟩
  · exact absurd rfl hi
  · have se := slot_ends_out R hr0 hpar hq
    rcases H with ⟨-, -, rfl, rfl, rfl, rfl⟩|⟨-, -, rfl, rfl, rfl, rfl⟩|⟨-, -, -, -, rfl, rfl⟩
    · split_ifs at hi ⊢
      · exact fun e => se.1 [] (by rw [e]; simp)
      · exact absurd rfl hi
    · split_ifs at hi ⊢
      · exact fun e => se.2 [] (by rw [← e]; simp)
      · exact absurd rfl hi
    · exact absurd rfl hi

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V}

namespace Setup
variable (S : Setup V G)

/-- Addresses relative to a block: its ends become `.inl false`, `.inl true`,
its subtree addresses lose the block prefix. -/
def lc (p₀ : List (Fin 3)) (eL₀ eR₀ : E3) (a : E3) : E3 :=
  if a = eL₀ then .inl false else if a = eR₀ then .inl true else
    match a with
    | .inr q => .inr (q.drop p₀.length)
    | .inl b => .inl b

theorem lc_sub {p₀ : List (Fin 3)} {eL₀ eR₀ : E3}
    (hse : (∀ q, eL₀ ≠ .inr (p₀ ++ q)) ∧ (∀ q, eR₀ ≠ .inr (p₀ ++ q))) (q : List (Fin 3)) :
    lc p₀ eL₀ eR₀ (.inr (p₀ ++ q)) = .inr q := by
  unfold lc
  rw [if_neg (fun h => hse.1 q h.symm), if_neg (fun h => hse.2 q h.symm)]
  simp

theorem lc_L (p₀ : List (Fin 3)) (eL₀ eR₀ : E3) : lc p₀ eL₀ eR₀ eL₀ = .inl false := by
  unfold lc; rw [if_pos rfl]

theorem lc_R {p₀ : List (Fin 3)} {eL₀ eR₀ : E3} (h : eR₀ ≠ eL₀) : lc p₀ eL₀ eR₀ eR₀ = .inl true := by
  unfold lc; rw [if_neg h, if_pos rfl]

/-- The item of a vertex for a block of the component rooted at `c₀`. -/
noncomputable def oi {c₀ : DTree G} (hc₀ : S.IsRoot c₀) (p₀ : List (Fin 3)) (eL₀ eR₀ : E3) (v : V) :
    Option E3 :=
  if (S.vtx v).1 = some ⟨c₀, hc₀⟩ then some (lc p₀ eL₀ eR₀ (S.vtx v).2) else none

/-- Selected items: tripods of the component other than `x`. -/
def slI (a₀ : E3) (b : Option E3) : Prop := ∃ a, b = some a ∧ a ≠ a₀

/-- The order of items: in-order of block-relative addresses. -/
def ordI (b b' : Option E3) : Prop := ∃ a a', b = some a ∧ b' = some a' ∧ bef3 a a'

variable {c₀ : DTree G} (hc₀ : S.IsRoot c₀) (p₀ : List (Fin 3)) (eL₀ eR₀ : E3)

theorem oi_atE {v : V} {a : E3} (h : AtE S.R S.hr0 S.hpar S.L S.t₀ c₀ v a) :
    S.oi hc₀ p₀ eL₀ eR₀ v = some (lc p₀ eL₀ eR₀ a) := by
  obtain ⟨hc, e⟩ := S.vtx_atE h
  unfold oi; rw [e]; simp

theorem oi_lev {v : V} (h : S.L v ≠ minLev S.L c₀ + 1) : S.oi hc₀ p₀ eL₀ eR₀ v = none := by
  unfold oi
  rw [if_neg]
  intro e
  apply h
  rw [S.vtx_lev v, e]; rfl

theorem oi_place_ne {v : V} {c : DTree G} {q : List (Fin 3)}
    (hp : place S.R S.hr0 S.hpar S.L S.t₀ none v = some (c, q)) (hc : c ≠ c₀) :
    S.oi hc₀ p₀ eL₀ eR₀ v = none := by
  unfold oi vtx
  rw [hp]
  simp only
  rw [if_neg]
  split_ifs with h
  · intro e; apply hc; have := congrArg (fun x => Option.map Subtype.val x) e; simpa using this
  · simp

theorem oi_place_none {v : V} (hp : place S.R S.hr0 S.hpar S.L S.t₀ none v = none) :
    S.oi hc₀ p₀ eL₀ eR₀ v = none := by
  unfold oi vtx
  rw [hp]
  simp

theorem oi_place_eq {v : V} {q : List (Fin 3)}
    (hse : (∀ q, eL₀ ≠ .inr (p₀ ++ q)) ∧ (∀ q, eR₀ ≠ .inr (p₀ ++ q)))
    (hp : place S.R S.hr0 S.hpar S.L S.t₀ none v = some (c₀, p₀ ++ q)) :
    S.oi hc₀ p₀ eL₀ eR₀ v = some (.inr q) := by
  unfold oi vtx
  rw [hp]
  simp only
  rw [dif_pos hc₀, if_pos rfl, lc_sub hse]

/-- **Items inside a child of a slot node.** -/
theorem oi_int {N : DTree G} {p' : List (Fin 3)} {eL eR : E3} {iL iR : Fin 3}
    (hrel : SlotRel S.R S.hr0 S.hpar S.L S.t₀ c₀ N (p₀ ++ p') eL eR iL iR)
    (hse : (∀ q, eL₀ ≠ .inr (p₀ ++ q)) ∧ (∀ q, eR₀ ≠ .inr (p₀ ++ q)))
    {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (hN : N = .node s P d ch) (hrs : ¬ Interior s S.o.fst) (j : Fin 3) {v : V}
    (hv : Interior (ch j).reg v) :
    (∀ A, cctx S.R S.hr0 S.hpar S.L s P d ch hrs (some (c₀, p₀ ++ p')) j = some (c₀, p₀ ++ p' ++ A) →
      S.oi hc₀ p₀ eL₀ eR₀ v = none ∨ ∃ q, S.oi hc₀ p₀ eL₀ eR₀ v = some (.inr (p' ++ A ++ q))) ∧
    (cctx S.R S.hr0 S.hpar S.L s P d ch hrs (some (c₀, p₀ ++ p')) j = none →
      S.oi hc₀ p₀ eL₀ eR₀ v = none) := by
  subst hN
  have h0c := (slot_root S.R S.hr0 S.hpar hrel).1
  have hcN := slot_sub S.R S.hr0 S.hpar hrel
  have hsubN : S.t₀.Sub (.node s P d ch) := h0c.trans hcN
  have gN := good_sub S.R S.hr0 S.hpar S.o S.g hsubN
  have gc := good_sub S.R S.hr0 S.hpar S.o S.g h0c
  have hvN : Interior (DTree.node s P d ch).reg v := fun e he => child_reg_sub S.R S.hr0 S.hpar S.o gN j e (hv e he)
  have e1 : place S.R S.hr0 S.hpar S.L S.t₀ none v = place S.R S.hr0 S.hpar S.L (ch j)
      (cctx S.R S.hr0 S.hpar S.L s P d ch hrs (some (c₀, p₀ ++ p')) j) v :=
    (place_slot S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 hrel v hvN).trans
      (place_child S.R S.hr0 S.hpar S.o S.hdeg S.hG gN hrs _ j hv)
  have nc : ∀ c' : DTree G, (ch j).Sub c' → c' ≠ c₀ := by
    rintro c' hj rfl
    have z1 := size_sub S.R S.hr0 S.hpar S.o (gN.2.2.2 j) hj
    have z2 := size_sub S.R S.hr0 S.hpar S.o gc hcN
    have z3 := child_size S.R S.hr0 S.hpar S.o gN j
    have z4 : size (DTree.node s P d ch).reg = size s := rfl
    omega
  refine ⟨fun a ha => ?_, fun ha => ?_⟩
  · rw [ha] at e1
    rcases place_ext S.R S.hr0 S.hpar S.L (ch j) (some (c₀, p₀ ++ p' ++ a)) v with H|⟨c, p, q, hcx, H⟩|⟨c', q, H, hs⟩
    · exact .inl (S.oi_place_none hc₀ p₀ eL₀ eR₀ (e1.trans H))
    · cases hcx
      refine .inr ⟨q, S.oi_place_eq hc₀ p₀ eL₀ eR₀ hse (e1.trans (H.trans ?_))⟩
      simp
    · exact .inl (S.oi_place_ne hc₀ p₀ eL₀ eR₀ (e1.trans H) (nc c' hs))
  · rw [ha] at e1
    rcases place_ext S.R S.hr0 S.hpar S.L (ch j) none v with H|⟨c, p, q, hcx, H⟩|⟨c', q, H, hs⟩
    · exact S.oi_place_none hc₀ p₀ eL₀ eR₀ (e1.trans H)
    · cases hcx
    · exact S.oi_place_ne hc₀ p₀ eL₀ eR₀ (e1.trans H) (nc c' hs)

/-- The address of a vertex determines whether it is on the tripod of `x₀`. -/
theorem atE_X {x₀ v : V} {ax a : E3} (hx₀ : AtE S.R S.hr0 S.hpar S.L S.t₀ c₀ x₀ ax)
    (hv : AtE S.R S.hr0 S.hpar S.L S.t₀ c₀ v a) : (a = ax ↔ S.own v = S.own x₀) := by
  obtain ⟨_, e1⟩ := S.vtx_atE hx₀
  obtain ⟨_, e2⟩ := S.vtx_atE hv
  constructor
  · rintro rfl; exact S.vtx_inj (e2.trans e1.symm)
  · intro h
    have := S.vtx_tri h
    rw [e1, e2] at this
    exact (Prod.mk.inj this).2

theorem X_lev {x₀ v : V} {ax : E3} (hx₀ : AtE S.R S.hr0 S.hpar S.L S.t₀ c₀ x₀ ax)
    (h : S.own v = S.own x₀) : S.L v = minLev S.L c₀ + 1 := by
  obtain ⟨_, e1⟩ := S.vtx_atE hx₀
  rw [S.vtx_lev v, S.vtx_tri h, e1]; rfl

/-- **Configurations of a slot node at a tripod run.** -/
theorem slot_config {N : DTree G} {p : List (Fin 3)} {eL eR : E3} {iL iR : Fin 3}
    (hrel : SlotRel S.R S.hr0 S.hpar S.L S.t₀ c₀ N p eL eR iL iR)
    {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (hN : N = .node s P d ch) (hrs : ¬ Interior s S.o.fst)
    {A B' C' : List G.Dart} {k : Fin 3 → Fin 3} {Y₁ : Fin 3 → List G.Dart} {k₀ : Fin 3 → G.Dart}
    (ND : NodeData S.R S.hr0 S.hpar s P d ch hrs A B' C' k Y₁ k₀)
    {x₀ : V} {ax : E3} (hx₀ : AtE S.R S.hr0 S.hpar S.L S.t₀ c₀ x₀ ax) (hend : ax = eL ∨ ax = eR) (c : Fin 3)
    (r1 : ∀ e ∈ ![A, B', C'] (k c), S.own e.fst = S.own x₀)
    (r0 : ∀ e ∈ ![A, B', C'] (k c - 1), ¬ S.own e.fst = S.own x₀) :
    (ax = eL ∧ eR ≠ eL ∧ (∀ e ∈ ![A, B', C'] (k c - 1), S.L e.fst = minLev S.L N) ∧
        (∀ e ∈ ![A, B', C'] (k c + 1), S.L e.fst = minLev S.L N + 1 ∧
          AtE S.R S.hr0 S.hpar S.L S.t₀ c₀ e.fst eR)) ∨
    (ax = eR ∧ eL ≠ eR ∧ (∀ e ∈ ![A, B', C'] (k c - 1), S.L e.fst = minLev S.L N + 1 ∧
          AtE S.R S.hr0 S.hpar S.L S.t₀ c₀ e.fst eL) ∧
        (∀ e ∈ ![A, B', C'] (k c + 1), S.L e.fst = minLev S.L N)) ∨
    (eL = ax ∧ eR = ax ∧ (∀ e ∈ ![A, B', C'] (k c - 1), S.L e.fst = minLev S.L N) ∧
        ((∀ e ∈ ![A, B', C'] (k c + 1), S.L e.fst = minLev S.L N) ∨
          ∀ e ∈ ![A, B', C'] (k c + 1), S.own e.fst = S.own x₀)) := by
  have I := slot_inv S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 hrel
  subst hN
  obtain ⟨hsub, hrange, -, hnL, hnR, h1, hSL, hSR, hst, hmin⟩ := I
  obtain ⟨eR', hrun, hk, hs1, hs2, hP, clc, hhead, hin, hall⟩ := ND
  set m := minLev S.L (DTree.node s P d ch)
  have gN := good_sub S.R S.hr0 S.hpar S.o S.g hsub
  have segL := lev_seg S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 hsub
  have Xm : ∀ v, S.own v = S.own x₀ → S.L v = m + 1 := fun v h => by
    rw [S.X_lev hx₀ h]; exact congrArg (· + 1) hmin.symm
  have inB : ∀ q : Fin 3, ∀ e ∈ ![A, B', C'] q, e.fst ∈ (DTree.node s P d ch).bdry.map (fun e => e.fst) := by
    intro q e he; rw [eR']; apply List.mem_map_of_mem
    fin_cases q
    · exact List.mem_append_left _ (List.mem_append_left _ he)
    · exact List.mem_append_left _ (List.mem_append_right _ he)
    · exact List.mem_append_right _ he
  -- runs have uniform levels and tripod membership
  have runL : ∀ q : Fin 3, ∀ a ∈ ![A, B', C'] q, ∀ b ∈ ![A, B', C'] q, S.L a.fst = S.L b.fst := by
    intro q a ha b hb
    obtain ⟨i, hi⟩ := hin q
    exact segL i a (hi a ha) b (hi b hb)
  -- level m+1 boundary vertices are at the ends
  have hiE : ∀ v ∈ (DTree.node s P d ch).bdry.map (fun e => e.fst), S.L v = m + 1 →
      AtE S.R S.hr0 S.hpar S.L S.t₀ c₀ v eL ∨ AtE S.R S.hr0 S.hpar S.L S.t₀ c₀ v eR := by
    intro v hv hl
    rcases h1 v hv hl with h|h
    · exact .inl (hSL v h).2
    · exact .inr (hSR v h).2
  obtain ⟨z, zm⟩ : ∃ z, z ∈ ![A, B', C'] (k c) := ⟨_, by rw [hrun c]; exact List.mem_append_right _ (List.head_mem (hP c))⟩
  have xz := r1 z zm
  have own_seg := owned_sub S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g (segOwned_root S.R S.o _ S.hseg) hsub
  have runX : ∀ q : Fin 3, ∀ a ∈ ![A, B', C'] q, ∀ b ∈ ![A, B', C'] q,
      S.own a.fst = S.own x₀ → S.own b.fst = S.own x₀ := by
    intro q a ha b hb h
    obtain ⟨i, hi⟩ := hin q
    rw [← h]; exact (own_seg i a (hi a ha) b (hi b hb)).symm
  have fsts : ∀ i : Fin 3, ∀ e ∈ P i, e.fst ∈ ((DTree.node s P d ch).seg i).map (fun e => e.fst) :=
    fun i e he => List.mem_map_of_mem he
  by_cases hii : iL = iR
  · -- one end segment: both ends are `x`
    subst hii
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hnL
    have e1 := (hSL _ (List.mem_map_of_mem hy)).2
    have e2 := (hSR _ (List.mem_map_of_mem hy)).2
    have eLR := (atE_unique S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 e1 e2).2
    have hL : eL = ax := by rcases hend with h|h <;> [exact h.symm; exact eLR.trans h.symm]
    have lowm : ∀ q : Fin 3, ∀ e ∈ ![A, B', C'] q, ¬ S.own e.fst = S.own x₀ → S.L e.fst = m := by
      intro q e he hn
      rcases hrange _ (inB q e he) with ⟨l1, l2⟩
      by_contra hne
      have hl : S.L e.fst = m + 1 := by
        have : S.L e.fst ≤ m + 1 := l2
        have : m ≤ S.L e.fst := l1
        omega
      rcases hiE _ (inB q e he) hl with h|h
      · exact hn ((S.atE_X hx₀ h).mp hL)
      · exact hn ((S.atE_X hx₀ h).mp (eLR.symm.trans hL))
    refine .inr (.inr ⟨hL, eLR.symm.trans hL, fun e he => lowm _ e he (r0 e he), ?_⟩)
    by_cases hx : ∃ e ∈ ![A, B', C'] (k c + 1), S.own e.fst = S.own x₀
    · obtain ⟨e₀, he₀, x₀e⟩ := hx
      exact .inr fun e he => runX _ e₀ he₀ e he x₀e
    · push_neg at hx
      exact .inl fun e he => lowm _ e he (hx e he)
  · -- two end segments: runs are the segments
    obtain ⟨allne, ℓ, hℓL, hℓR, hℓ⟩ := hst hii
    obtain ⟨hA, hB, hC⟩ := hall (allne 0) (allne 1) (allne 2)
    have hv : ![A, B', C'] = P := by rw [hA, hB, hC]; exact vec3 P
    have sne := stack_ne S.R S.hr0 S.hpar hrel hii
    rw [hv] at zm r0 r1 ⊢
    have three : ∀ q : Fin 3, q = ℓ ∨ q = ℓ + 1 ∨ q = ℓ + 2 := by
      intro q; generalize ℓ = a; fin_cases q <;> fin_cases a <;> decide
    rcases three (k c) with h|h|h
    · exfalso
      have h1 : S.L z.fst = m := hℓ _ (fsts _ z (h ▸ zm))
      have h2 : S.L z.fst = m + 1 := Xm _ xz
      omega
    · -- `x` is the left end
      have hz := (hSL _ (fsts _ z (by rw [hℓL, ← h]; exact zm))).2
      have hL : eL = ax := (S.atE_X hx₀ hz).mpr xz
      refine .inl ⟨hL.symm, Ne.symm sne, fun e he => ?_, fun e he => ?_⟩
      · exact hℓ _ (fsts _ e (by rw [show ℓ = k c - 1 by rw [h]; ring]; exact he))
      · exact hSR _ (fsts _ e (by rw [hℓR, show ℓ + 2 = k c + 1 by rw [h]; ring]; exact he))
    · -- `x` is the right end
      have hz := (hSR _ (fsts _ z (by rw [hℓR, ← h]; exact zm))).2
      have hR : eR = ax := (S.atE_X hx₀ hz).mpr xz
      refine .inr (.inl ⟨hR.symm, sne, fun e he => ?_, fun e he => ?_⟩)
      · exact hSL _ (fsts _ e (by rw [hℓL, show ℓ + 1 = k c - 1 by rw [h]; ring]; exact he))
      · exact hℓ _ (fsts _ e (by
          rw [show ℓ = k c + 1 from by rw [h]; exact (by decide : ∀ a : Fin 3, a = a + 2 + 1) ℓ]; exact he))

end Setup
end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)

omit [Fintype V] in
/-- The first vertices of the two parent segments of a child lie on the runs. -/
theorem seg_heads (tri3 : ∀ e, (R.face ^ 3) e = e) {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart}
    {ch : Fin 3 → DTree G} {hrs : ¬ Interior s r}
    {A B' C' : List G.Dart} {k : Fin 3 → Fin 3} {Y₁ : Fin 3 → List G.Dart} {k₀ : Fin 3 → G.Dart}
    (ND : NodeData R hr0 hpar s P d ch hrs A B' C' k Y₁ k₀) (L : V → ℕ) (j : Fin 3) :
    (∃ e ∈ ![A, B', C'] (k j), segLev L ((ch j).seg 0) = L e.fst) ∧
    (∃ e ∈ ![A, B', C'] (k j + 1), segLev L ((ch j).seg 1) = L e.fst) := by
  obtain ⟨eR, hrun, hk, hs1, hs2, hP, clc, hhead, hin, hall⟩ := ND
  have kc1 : k (j - 1) = k j + 1 := by have := hk (j - 1); simp at this; rw [← this]
  constructor
  · obtain ⟨e, l, hl⟩ := List.exists_cons_of_ne_nil (hP j)
    refine ⟨e, by rw [hrun j, hl]; simp, by rw [hl]; rfl⟩
  · rw [hs1 j]
    rcases hY : Y₁ j with _|⟨e, l⟩
    · refine ⟨((ch (j - 1)).seg 0).head (hP (j - 1)), by
        rw [← kc1, hrun (j - 1)]; exact List.mem_append_right _ (List.head_mem _), ?_⟩
      simp only [List.nil_append, segLev]
      congr 1
      rw [hhead (j - 1)]
      have k0f : (k₀ j).fst = hit hr0 hpar hrs ((R.face ^ (j : ℕ)) d).fst := by
        have hh' : ∀ (l : List G.Dart) (h : l ≠ []), k₀ j :: (ch j).seg 2 = l → l.head h = k₀ j := by
          intro l h e; subst e; rfl
        have := chordOf_head hr0 hpar hrs ((R.face ^ (j : ℕ)) d)
        rw [hh' _ _ (hs2 j)] at this; exact this
      rw [k0f]; congr 1
      have := face_fst' R ((R.face ^ ((j - 1 : Fin 3) : ℕ)) d)
      rw [face_pred R tri3 d j] at this; exact this
    · refine ⟨e, by rw [← kc1, hrun (j - 1), show j - 1 + 1 = j by ring, hY]; simp, ?_⟩
      simp [segLev]

omit [Fintype V] in
theorem pick_of {L : V → ℕ} {m : ℕ} {ch : Fin 3 → DTree G} {t : Fin 4} {j₀ : Fin 3}
    (h : ∀ j, ctype L m (ch j) = t ↔ j = j₀) : pick L m ch t = j₀ := by
  unfold pick
  fin_cases j₀
  · rw [if_pos ((h 0).mpr rfl)]; rfl
  · rw [if_neg (fun e => absurd ((h 0).mp e) (by decide)), if_pos ((h 1).mpr rfl)]; rfl
  · rw [if_neg (fun e => absurd ((h 0).mp e) (by decide)), if_neg (fun e => absurd ((h 1).mp e) (by decide))]
    rfl

/-- Contexts of the children of a slot node. -/
theorem cctx_slot {L : V → ℕ} {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart}
    {ch : Fin 3 → DTree G} (hrs : ¬ Interior s r) (c : DTree G) (p : List (Fin 3))
    (hnr : ¬ ∀ x ∈ (DTree.node s P d ch).bdry, L x.fst = minLev L (.node s P d ch)) (j : Fin 3) :
    (j = pick L (minLev L (.node s P d ch)) ch 0 →
      cctx R hr0 hpar L s P d ch hrs (some (c, p)) j = some (c, p ++
        (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch j).seg 2 = [] then [0, 0] else [0]))) ∧
    (j ≠ pick L (minLev L (.node s P d ch)) ch 0 → j = pick L (minLev L (.node s P d ch)) ch 2 →
      cctx R hr0 hpar L s P d ch hrs (some (c, p)) j = some (c, p ++
        (if (∃ i v, OnPath hr0 hpar hrs (corner R d i) v) ∧ (ch j).seg 2 = [] then [2, 2] else [2]))) ∧
    ((∃ j', ctype L (minLev L (.node s P d ch)) (ch j') = 3) → j ≠ pick L (minLev L (.node s P d ch)) ch 0 →
      j ≠ pick L (minLev L (.node s P d ch)) ch 2 → cctx R hr0 hpar L s P d ch hrs (some (c, p)) j = none) := by
  unfold cctx
  rw [if_neg hnr]
  refine ⟨fun h => by simp only; rw [if_pos h], fun h1 h2 => by simp only; rw [if_neg h1, if_pos h2],
    fun hf h1 h2 => by simp only; rw [if_neg h1, if_neg h2, if_neg (fun h => h.2.1 hf)]⟩

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V}

namespace Setup
variable (S : Setup V G) {c₀ : DTree G} (hc₀ : S.IsRoot c₀) (p₀ : List (Fin 3)) (eL₀ eR₀ : E3)

/-- Items of the tripod of a slot node. -/
theorem oi_tau (hse : (∀ q, eL₀ ≠ .inr (p₀ ++ q)) ∧ (∀ q, eR₀ ≠ .inr (p₀ ++ q)))
    {N : DTree G} {p' : List (Fin 3)} {eL eR : E3} {iL iR : Fin 3}
    (hrel : SlotRel S.R S.hr0 S.hpar S.L S.t₀ c₀ N (p₀ ++ p') eL eR iL iR)
    {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (hN : N = .node s P d ch) (hrs : ¬ Interior s S.o.fst) {i : Fin 3} {v : V}
    (hv : OnPath S.hr0 S.hpar hrs (corner S.R d i) v) :
    S.oi hc₀ p₀ eL₀ eR₀ v = some (.inr p') := by
  rw [S.oi_atE hc₀ p₀ eL₀ eR₀ (a := .inr (p₀ ++ p')) (.inr ⟨N, p₀ ++ p', eL, eR, iL, iR, hrel,
    ⟨s, P, d, ch, hrs, i, hN, hv⟩, rfl⟩), lc_sub hse]

/-- **Items of a child of a slot node.** -/
theorem slot_child_items (hse : (∀ q, eL₀ ≠ .inr (p₀ ++ q)) ∧ (∀ q, eR₀ ≠ .inr (p₀ ++ q)))
    {N : DTree G} {p' : List (Fin 3)} {eL eR : E3} {iL iR : Fin 3}
    (hrel : SlotRel S.R S.hr0 S.hpar S.L S.t₀ c₀ N (p₀ ++ p') eL eR iL iR)
    {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (hN : N = .node s P d ch) (hrs : ¬ Interior s S.o.fst)
    {A B' C' : List G.Dart} {k : Fin 3 → Fin 3} {Y₁ : Fin 3 → List G.Dart} {k₀ : Fin 3 → G.Dart}
    (ND : NodeData S.R S.hr0 S.hpar s P d ch hrs A B' C' k Y₁ k₀) (j : Fin 3) {e : G.Dart}
    (he : (ch j).reg e = 1) {a₀ : E3} (se : slI a₀ (S.oi hc₀ p₀ eL₀ eR₀ e.snd)) :
    (∃ a ∈ ![A, B', C'] (k j), S.oi hc₀ p₀ eL₀ eR₀ e.snd = S.oi hc₀ p₀ eL₀ eR₀ a.fst) ∨
    (∃ a ∈ ![A, B', C'] (k j + 1), S.oi hc₀ p₀ eL₀ eR₀ e.snd = S.oi hc₀ p₀ eL₀ eR₀ a.fst) ∨
    ((ch j).seg 2 ≠ [] ∧ S.oi hc₀ p₀ eL₀ eR₀ e.snd = some (.inr p')) ∨
    (∃ t q, cctx S.R S.hr0 S.hpar S.L s P d ch hrs (some (c₀, p₀ ++ p')) j = some (c₀, p₀ ++ p' ++ t) ∧
      S.oi hc₀ p₀ eL₀ eR₀ e.snd = some (.inr (p' ++ t ++ q))) := by
  have I := slot_inv S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 hrel
  have hrel' := hrel
  subst hN
  have hsub := (slot_root S.R S.hr0 S.hpar hrel).1.trans (slot_sub S.R S.hr0 S.hpar hrel)
  have gN := good_sub S.R S.hr0 S.hpar S.o S.g hsub
  have hnr : ¬ ∀ x ∈ (DTree.node s P d ch).bdry, S.L x.fst = minLev S.L (.node s P d ch) :=
    (slot_types S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 I hrs).2.2
  obtain ⟨eR', hrun, hk, hs1, hs2, hP, clc, hhead, hin, hall⟩ := ND
  rcases child_items S.R S.hr0 S.hpar S.o S.tri3 gN hrs hrun hk hs1 hs2 hP hhead clc j he with
    ⟨a, ha, ea⟩|⟨a, ha, ea⟩|⟨a, ha, ea⟩|hi
  · exact .inl ⟨a, ha, by rw [ea]⟩
  · exact .inr (.inl ⟨a, ha, by rw [ea]⟩)
  · obtain ⟨i, hi⟩ := seg2_onPath S.R S.hr0 S.hpar S.tri3 hrs j (hs2 j) ha
    exact .inr (.inr (.inl ⟨List.ne_nil_of_mem ha, by
      rw [← ea]; exact S.oi_tau hc₀ p₀ eL₀ eR₀ hse hrel' rfl hrs hi⟩))
  · have key : cctx S.R S.hr0 S.hpar S.L s P d ch hrs (some (c₀, p₀ ++ p')) j = none ∨
        ∃ t, cctx S.R S.hr0 S.hpar S.L s P d ch hrs (some (c₀, p₀ ++ p')) j = some (c₀, p₀ ++ p' ++ t) := by
      unfold cctx; rw [if_neg hnr]; simp only
      split_ifs
      · exact .inr ⟨_, rfl⟩
      · exact .inr ⟨_, rfl⟩
      · exact .inr ⟨_, rfl⟩
      · exact .inr ⟨_, rfl⟩
      · exact .inr ⟨_, rfl⟩
      · exact .inl rfl
    have oiI := S.oi_int hc₀ p₀ eL₀ eR₀ hrel' hse rfl hrs j hi
    obtain ⟨b, hb, -⟩ := se
    rcases key with h|⟨t, h⟩
    · rw [oiI.2 h] at hb; cases hb
    · rcases oiI.1 t h with h'|⟨q, h'⟩
      · rw [h'] at hb; cases hb
      · exact .inr (.inr (.inr ⟨t, q, h, h'⟩))

/-- **Items of the face darts of a slot node.** -/
theorem slot_t0_items (hse : (∀ q, eL₀ ≠ .inr (p₀ ++ q)) ∧ (∀ q, eR₀ ≠ .inr (p₀ ++ q)))
    {N : DTree G} {p' : List (Fin 3)} {eL eR : E3} {iL iR : Fin 3}
    (hrel : SlotRel S.R S.hr0 S.hpar S.L S.t₀ c₀ N (p₀ ++ p') eL eR iL iR)
    {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (hN : N = .node s P d ch) (hrs : ¬ Interior s S.o.fst)
    {A B' C' : List G.Dart} {k : Fin 3 → Fin 3} {Y₁ : Fin 3 → List G.Dart} {k₀ : Fin 3 → G.Dart}
    (ND : NodeData S.R S.hr0 S.hpar s P d ch hrs A B' C' k Y₁ k₀) (i : Fin 3) :
    (∃ a ∈ ![A, B', C'] (k i), S.oi hc₀ p₀ eL₀ eR₀ ((S.R.face ^ (i : ℕ)) d).snd = S.oi hc₀ p₀ eL₀ eR₀ a.fst ∧
      pathTo S.hr0 S.hpar hrs ((S.R.face ^ (i : ℕ)) d).snd = []) ∨
    S.oi hc₀ p₀ eL₀ eR₀ ((S.R.face ^ (i : ℕ)) d).snd = some (.inr p') := by
  obtain ⟨eR', hrun, hk, hs1, hs2, hP, clc, hhead, hin, hall⟩ := ND
  rcases self_onPath_or S.hr0 S.hpar hrs (v := ((S.R.face ^ (i : ℕ)) d).snd) with h|⟨h0, -⟩
  · right
    have cf := (corner_face S.R S.tri3 (d := d) i).2
    rw [cf] at h ⊢
    exact S.oi_tau hc₀ p₀ eL₀ eR₀ hse hrel hN hrs h
  · left
    have hp : pathTo S.hr0 S.hpar hrs ((S.R.face ^ (i : ℕ)) d).snd = [] := by
      apply List.eq_nil_of_length_eq_zero; rw [pathTo_length]; exact h0
    refine ⟨((ch i).seg 0).head (hP i), by rw [hrun i]; exact List.mem_append_right _ (List.head_mem _), ?_, hp⟩
    rw [hhead i, pathTo_nil_hit S.hr0 S.hpar hrs hp]

end Setup
end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V}

namespace Setup
variable (S : Setup V G)

theorem ordI_ne {u1 u2 : Option E3} (h : ordI u1 u2) : u1 ≠ u2 := by
  rintro rfl
  obtain ⟨a, a', e1, e2, hb⟩ := h
  rw [e1] at e2; cases e2; exact bef3_irrefl _ hb

theorem ordI_LR {p' : List (Fin 3)} {b b' : Option E3}
    (hb : b = some (.inr p') ∨ ∃ q, b = some (.inr (p' ++ 0 :: q)))
    (hb' : b' = some (.inr p') ∨ ∃ q, b' = some (.inr (p' ++ 2 :: q))) (ne : b ≠ b') : ordI b b' := by
  rcases hb with rfl|⟨q, rfl⟩ <;> rcases hb' with rfl|⟨q', rfl⟩
  · exact absurd rfl ne
  · exact ⟨_, _, rfl, rfl, in3_right p' q'⟩
  · exact ⟨_, _, rfl, rfl, in3_left p' q⟩
  · exact ⟨_, _, rfl, rfl, in3_lr p' q q'⟩

/-- Family of slots with `x` as an end, inside a block. -/
def SlotFam {c₀ : DTree G} (p₀ : List (Fin 3)) (eL₀ eR₀ : E3) (B : DTree G) (ax : E3) (F : DTree G) : Prop :=
  ∃ p' eL eR iL iR, SlotRel S.R S.hr0 S.hpar S.L S.t₀ c₀ F (p₀ ++ p') eL eR iL iR ∧
    (ax = eL ∨ ax = eR) ∧ B.Sub F ∧
    (eL ≠ ax → ∀ q, bef3 (lc p₀ eL₀ eR₀ eL) (.inr (p' ++ q))) ∧
    (eR ≠ ax → ∀ q, bef3 (.inr (p' ++ q)) (lc p₀ eL₀ eR₀ eR))

/-- **The walk along slots** is increasing in block-relative in-order. -/
theorem rs_slot {c₀ : DTree G} (hc₀ : S.IsRoot c₀) {p₀ : List (Fin 3)} {eL₀ eR₀ : E3} {iL₀ iR₀ : Fin 3}
    {B : DTree G} (hB : SlotRel S.R S.hr0 S.hpar S.L S.t₀ c₀ B p₀ eL₀ eR₀ iL₀ iR₀)
    {x₀ : V} {ax : E3} (hx₀ : AtE S.R S.hr0 S.hpar S.L S.t₀ c₀ x₀ ax)
    (xB : Excl B) (hXB : ∀ v, S.own v = S.own x₀ → ¬ Interior B.reg v)
    {Dt : G.Dart → F2} (hDt : Dt ∈ Inv S.R) (Bt : Bdry G) (hDtB : D2 Dt = listChain Bt.L)
    (xDt : ∀ b ∈ Bt.L, Dt b = 0) (hBD : ∀ e, B.reg e = 1 → Dt e = 1)
    (C : List G.Dart) (chC : C.Chain' fun a b : G.Dart => a.snd = b.fst)
    (CDt : ∀ i (h : i < C.length), C[i] ∈ Bt.L) (cinj : ChordInj C)
    (hX : ∀ i (h : i + 1 < C.length), S.own C[i].snd = S.own x₀) :
    ∀ F, S.SlotFam (c₀ := c₀) p₀ eL₀ eR₀ B ax F →
      ∀ lo hi, TSC C F.bdry (fun v => S.own v = S.own x₀) lo hi →
      RS S.R C Dt (fun e => S.oi hc₀ p₀ eL₀ eR₀ e.snd) (slI (lc p₀ eL₀ eR₀ ax)) ordI F.reg := by
  have hse := slot_ends_out S.R S.hr0 S.hpar hB
  have h0B := (slot_root S.R S.hr0 S.hpar hB).1.trans (slot_sub S.R S.hr0 S.hpar hB)
  have gB := good_sub S.R S.hr0 S.hpar S.o S.g h0B
  have inB : ∀ F, B.Sub F → ∀ e, F.reg e = 1 → B.reg e = 1 := fun F h => reg_sub S.R S.hr0 S.hpar S.o gB h
  have own_seg : ∀ F, S.t₀.Sub F → SegOwned S.own F := fun F h =>
    owned_sub S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g (segOwned_root S.R S.o _ S.hseg) h
  have oiX : ∀ v, S.own v = S.own x₀ → S.oi hc₀ p₀ eL₀ eR₀ v = some (lc p₀ eL₀ eR₀ ax) := by
    intro v hv
    rw [show S.oi hc₀ p₀ eL₀ eR₀ v = S.oi hc₀ p₀ eL₀ eR₀ x₀ by unfold oi; rw [S.vtx_tri hv]]
    exact S.oi_atE hc₀ p₀ eL₀ eR₀ hx₀
  have nslX : ∀ v, S.own v = S.own x₀ → ¬ slI (lc p₀ eL₀ eR₀ ax) (S.oi hc₀ p₀ eL₀ eR₀ v) := by
    rintro v hv ⟨a, ha, hne⟩; rw [oiX v hv] at ha; cases ha; exact hne rfl
  have oiSeg : ∀ F, S.t₀.Sub F → ∀ i : Fin 3, ∀ e ∈ F.seg i, ∀ e' ∈ F.seg i,
      S.oi hc₀ p₀ eL₀ eR₀ e.fst = S.oi hc₀ p₀ eL₀ eR₀ e'.fst := by
    intro F h i e he e' he'
    unfold oi; rw [S.vtx_tri (own_seg F h i e he e' he')]
  have xOn : ∀ e, OnC C Dt e → S.own e.fst = S.own x₀ := by
    rintro e ⟨⟨i, hi, fi⟩, -⟩; rw [fi]; exact hX i hi
  -- face children are done by `rs_face`
  have faceDone : ∀ F, B.Sub F → (∀ v, Interior F.reg v → S.oi hc₀ p₀ eL₀ eR₀ v = none) →
      ∀ u1 u2, ordI u1 u2 → u1 ≠ u2 →
      (∀ e, F.reg e = 1 → S.own e.fst = S.own x₀ → slI (lc p₀ eL₀ eR₀ ax) (S.oi hc₀ p₀ eL₀ eR₀ e.snd) →
        S.oi hc₀ p₀ eL₀ eR₀ e.snd = u1 ∨ S.oi hc₀ p₀ eL₀ eR₀ e.snd = u2) →
      FI (fun v => S.own v = S.own x₀) (S.oi hc₀ p₀ eL₀ eR₀) u1 u2 F →
      ∀ lo hi, TSC C F.bdry (fun v => S.own v = S.own x₀) lo hi →
      RS S.R C Dt (fun e => S.oi hc₀ p₀ eL₀ eR₀ e.snd) (slI (lc p₀ eL₀ eR₀ ax)) ordI F.reg := by
    intro F hBF hint u1 u2 h12 n12 hU fi lo hi T
    have h0F := h0B.trans hBF
    obtain ⟨a1, a2, e1, e2, -⟩ := id h12
    exact rs_face S.R S.hr0 S.hpar S.o S.tri3 _ _ _ hDt Bt hDtB xDt _ C chC CDt cinj hX
      (S.oi hc₀ p₀ eL₀ eR₀) u1 u2 h12 n12 (fun e => rfl) nslX
      (good_sub S.R S.hr0 S.hpar S.o S.g h0F) (excl_sub S.R S.hr0 S.hpar S.o gB xB hBF)
      (fun e he => hBD e (inB F hBF e he)) (fun v xv hv => hXB v xv (fun e he => inB F hBF e (hv e he)))
      (fun F' h' i e he e' he' hx => by rw [← hx]; exact (own_seg F' (h0F.trans h') i e he e' he').symm)
      (fun F' h' => oiSeg F' (h0F.trans h')) hU
      (fun v hv => by rw [hint v hv, e1, e2]; exact ⟨fun h => (by cases h), fun h => (by cases h)⟩)
      F .refl fi lo hi T
  -- a single selected item
  have single : ∀ (F : DTree G) (u : Option E3),
      (∀ e, F.reg e = 1 → S.own e.fst = S.own x₀ → slI (lc p₀ eL₀ eR₀ ax) (S.oi hc₀ p₀ eL₀ eR₀ e.snd) →
        S.oi hc₀ p₀ eL₀ eR₀ e.snd = u) →
      ∀ lo hi, TSC C F.bdry (fun v => S.own v = S.own x₀) lo hi →
      RS S.R C Dt (fun e => S.oi hc₀ p₀ eL₀ eR₀ e.snd) (slI (lc p₀ eL₀ eR₀ ax)) ordI F.reg := by
    intro F u hu lo hi T e e' oe oe' Ee Ee' _ se se' ne
    exact absurd ((hu e Ee (xOn e oe) se).trans (hu e' Ee' (xOn e' oe') se').symm) ne
  refine rs_engine S.R S.hr0 S.hpar S.o S.tri3 _ _ _ hDt Bt hDtB xDt _ C chC CDt cinj hX
    (S.SlotFam (c₀ := c₀) p₀ eL₀ eR₀ B ax)
    (fun F => ∀ lo hi, TSC C F.bdry (fun v => S.own v = S.own x₀) lo hi →
      RS S.R C Dt (fun e => S.oi hc₀ p₀ eL₀ eR₀ e.snd) (slI (lc p₀ eL₀ eR₀ ax)) ordI F.reg)
    ?_ (fun F h => h) ?_ ?_ ?_
  · rintro F ⟨p', eL, eR, iL, iR, hrel, -, hBF, -⟩
    have h0F := h0B.trans hBF
    exact ⟨good_sub S.R S.hr0 S.hpar S.o S.g h0F, excl_sub S.R S.hr0 S.hpar S.o gB xB hBF,
      fun e he => hBD e (inB F hBF e he), fun v xv hv => hXB v xv (fun e he => inB F hBF e (hv e he)),
      fun i e he e' he' h => by rw [← h]; exact (own_seg F h0F i e he e' he').symm⟩
  · rintro F ⟨p', eL, eR, iL, iR, hrel, -, -, -⟩ allX
    exfalso
    obtain ⟨-, -, ⟨y, hy, hly⟩, -, -, -, -, -, -, hmin⟩ :=
      slot_inv S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 hrel
    have h1 : S.L y = minLev S.L c₀ + 1 := S.X_lev hx₀ (allX y hy)
    have h2 : S.L y = minLev S.L F := hly
    have h3 : minLev S.L F = minLev S.L c₀ := hmin
    omega
  · intro s P d ch hQ hrs A B' C' k Y₁ k₀ ND c r1 r0 r2
    obtain ⟨p', eL, eR, iL, iR, hrel, hend, hBF, FL, FR⟩ := hQ
    have I := slot_inv S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 hrel
    have hmin : minLev S.L (DTree.node s P d ch) = minLev S.L c₀ := I.2.2.2.2.2.2.2.2.2
    have hnr : ¬ ∀ x ∈ (DTree.node s P d ch).bdry, S.L x.fst = minLev S.L (.node s P d ch) :=
      (slot_types S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 I hrs).2.2
    have hXN : ∀ v, S.own v = S.own x₀ → ¬ Interior s v :=
      fun v xv hv => hXB v xv (fun e he => inB _ hBF e (hv e he))
    have ND' := ND
    obtain ⟨eR', hrun, hk, hs1, hs2, hP, clc, hhead, hin, hall⟩ := ND'
    have kc1 : k (c - 1) = k c + 1 := by have := hk (c - 1); simp at this; rw [← this]
    have kc2 : k (c + 1) = k c - 1 := by have := hk c; rw [← this]; ring
    have kc3 : k (c + 1) + 1 = k c := hk c
    have kc4 : k (c - 1) + 1 = k c - 1 := by
      rw [kc1]; exact (by decide : ∀ q : Fin 3, q + 1 + 1 = q - 1) _
    have nslM : ∀ v, S.L v = minLev S.L (DTree.node s P d ch) →
        ¬ slI (lc p₀ eL₀ eR₀ ax) (S.oi hc₀ p₀ eL₀ eR₀ v) := by
      rintro v hv ⟨a, ha, -⟩
      rw [S.oi_lev hc₀ p₀ eL₀ eR₀ (by rw [hv, hmin]; omega)] at ha; cases ha
    have Xm : ∀ v, S.own v = S.own x₀ → S.L v = minLev S.L (DTree.node s P d ch) + 1 :=
      fun v h => by rw [S.X_lev hx₀ h, hmin]
    have ctJ : ∀ j (l0 l1 : ℕ), (∀ e ∈ ![A, B', C'] (k j), S.L e.fst = l0) →
        (∀ e ∈ ![A, B', C'] (k j + 1), S.L e.fst = l1) →
        ctype S.L (minLev S.L (DTree.node s P d ch)) (ch j) =
          if l0 = minLev S.L (DTree.node s P d ch) then (if l1 = minLev S.L (DTree.node s P d ch) then 1 else 0)
          else (if l1 = minLev S.L (DTree.node s P d ch) then 2 else 3) := by
      intro j l0 l1 h0 h1
      obtain ⟨⟨e, he, e0⟩, ⟨e', he', e1⟩⟩ := seg_heads S.R S.hr0 S.hpar S.tri3 ND S.L j
      unfold ctype; rw [e0, e1, h0 e he, h1 e' he']
    have three : ∀ j : Fin 3, j = c + 1 ∨ j = c ∨ j = c - 1 := by
      intro j; generalize c = q; fin_cases j <;> fin_cases q <;> decide
    have pk : ∀ (t : Fin 4) (j₀ : Fin 3), ctype S.L (minLev S.L (DTree.node s P d ch)) (ch j₀) = t →
        (∀ j, j ≠ j₀ → ctype S.L (minLev S.L (DTree.node s P d ch)) (ch j) ≠ t) →
        pick S.L (minLev S.L (DTree.node s P d ch)) ch t = j₀ := fun t j₀ h1 h2 =>
      pick_of (fun j => ⟨fun h => by_contra (fun hn => h2 j hn h), fun h => h ▸ h1⟩)
    have cc := fun j => cctx_slot S.R S.hr0 S.hpar (L := S.L) hrs c₀ (p₀ ++ p') hnr j
    have segR := fun j => seg_in_runs S.R S.hr0 S.hpar S.tri3 hrs hrun hk hs1 hs2 hP hhead j
    have runne : ∀ c' : Fin 3, ∃ z, z ∈ ![A, B', C'] (k c') :=
      fun c' => ⟨_, by rw [hrun c']; exact List.mem_append_right _ (List.head_mem (hP c'))⟩
    have ci := fun j (e : G.Dart) (he : (ch j).reg e = 1)
      (se : slI (lc p₀ eL₀ eR₀ ax) (S.oi hc₀ p₀ eL₀ eR₀ e.snd)) =>
      S.slot_child_items hc₀ p₀ eL₀ eR₀ hse hrel rfl hrs ND j he se
    have ti := fun i => S.slot_t0_items hc₀ p₀ eL₀ eR₀ hse hrel rfl hrs ND i
    have gN := good_sub S.R S.hr0 S.hpar S.o S.g (h0B.trans hBF)
    have hcm : ∀ e ∈ ![A, B', C'] (k c), S.L e.fst = minLev S.L (DTree.node s P d ch) + 1 :=
      fun e he => Xm _ (r1 e he)
    -- the left and right children as slots
    have leftQ : pick S.L (minLev S.L (DTree.node s P d ch)) ch 0 = c + 1 → ax = eL →
        S.SlotFam (c₀ := c₀) p₀ eL₀ eR₀ B ax (ch (c + 1)) := by
      intro hp hL
      have hl := SlotRel.left (t₀ := S.t₀) hrel rfl hrs
      rw [hp] at hl
      refine ⟨p' ++ (if (∃ i v, OnPath S.hr0 S.hpar hrs (corner S.R d i) v) ∧ (ch (c + 1)).seg 2 = [] then [0, 0] else [0]), eL, _, 1, _,
        by rw [← List.append_assoc]; exact hl, .inl hL, .child _ hBF, fun h => absurd hL.symm h, ?_⟩
      intro hne q
      by_cases hc : (∃ i v, OnPath S.hr0 S.hpar hrs (corner S.R d i) v) ∧ (ch (c + 1)).seg 2 ≠ []
      · have hc' : ¬ ((∃ i v, OnPath S.hr0 S.hpar hrs (corner S.R d i) v) ∧ (ch (c + 1)).seg 2 = []) := fun h => hc.2 h.2
        simp only [if_pos hc, if_neg hc'] at hne ⊢
        rw [lc_sub hse]; show in3 ((p' ++ [0]) ++ q) p'; simpa using in3_left p' q
      · simp only [if_neg hc] at hne; exact absurd hL.symm hne
    have rightQ : ∀ j, pick S.L (minLev S.L (DTree.node s P d ch)) ch 2 = j → ax = eR →
        S.SlotFam (c₀ := c₀) p₀ eL₀ eR₀ B ax (ch j) := by
      intro j hp hR
      have hl := SlotRel.right (t₀ := S.t₀) hrel rfl hrs
      rw [hp] at hl
      refine ⟨p' ++ (if (∃ i v, OnPath S.hr0 S.hpar hrs (corner S.R d i) v) ∧ (ch j).seg 2 = [] then [2, 2] else [2]), _, eR, _, 0,
        by rw [← List.append_assoc]; exact hl, .inr hR, .child _ hBF, ?_, fun h => absurd hR.symm h⟩
      intro hne q
      by_cases hc : (∃ i v, OnPath S.hr0 S.hpar hrs (corner S.R d i) v) ∧ (ch j).seg 2 ≠ []
      · have hc' : ¬ ((∃ i v, OnPath S.hr0 S.hpar hrs (corner S.R d i) v) ∧ (ch j).seg 2 = []) := fun h => hc.2 h.2
        simp only [if_pos hc, if_neg hc'] at hne ⊢
        rw [lc_sub hse]; show in3 p' ((p' ++ [2]) ++ q); simpa using in3_right p' q
      · simp only [if_neg hc] at hne; exact absurd hR.symm hne
    -- items of the left and right children
    have leftI : ∀ j, pick S.L (minLev S.L (DTree.node s P d ch)) ch 0 = j →
        (∀ a ∈ ![A, B', C'] (k j), ¬ slI (lc p₀ eL₀ eR₀ ax) (S.oi hc₀ p₀ eL₀ eR₀ a.fst)) →
        (∀ a ∈ ![A, B', C'] (k j + 1), ¬ slI (lc p₀ eL₀ eR₀ ax) (S.oi hc₀ p₀ eL₀ eR₀ a.fst)) →
        ∀ e, (ch j).reg e = 1 → slI (lc p₀ eL₀ eR₀ ax) (S.oi hc₀ p₀ eL₀ eR₀ e.snd) →
        S.oi hc₀ p₀ eL₀ eR₀ e.snd = some (.inr p') ∨ ∃ q, S.oi hc₀ p₀ eL₀ eR₀ e.snd = some (.inr (p' ++ 0 :: q)) := by
      intro j hp n0 n1 e he se
      rcases ci j e he se with ⟨a, ha, ea⟩|⟨a, ha, ea⟩|⟨-, ea⟩|⟨t, q, hcx, ea⟩
      · exact absurd (ea ▸ se) (n0 a ha)
      · exact absurd (ea ▸ se) (n1 a ha)
      · exact .inl ea
      · rw [(cc j).1 hp.symm] at hcx
        have ht := (List.append_cancel_left (congrArg Prod.snd (Option.some.inj hcx))).symm
        rw [ht] at ea
        split_ifs at ea
        · exact .inr ⟨0 :: q, by rw [ea]; simp⟩
        · exact .inr ⟨q, by rw [ea]; simp⟩
    have rightI : ∀ j, pick S.L (minLev S.L (DTree.node s P d ch)) ch 2 = j →
        pick S.L (minLev S.L (DTree.node s P d ch)) ch 0 ≠ j →
        (∀ a ∈ ![A, B', C'] (k j), ¬ slI (lc p₀ eL₀ eR₀ ax) (S.oi hc₀ p₀ eL₀ eR₀ a.fst)) →
        (∀ a ∈ ![A, B', C'] (k j + 1), ¬ slI (lc p₀ eL₀ eR₀ ax) (S.oi hc₀ p₀ eL₀ eR₀ a.fst)) →
        ∀ e, (ch j).reg e = 1 → slI (lc p₀ eL₀ eR₀ ax) (S.oi hc₀ p₀ eL₀ eR₀ e.snd) →
        S.oi hc₀ p₀ eL₀ eR₀ e.snd = some (.inr p') ∨ ∃ q, S.oi hc₀ p₀ eL₀ eR₀ e.snd = some (.inr (p' ++ 2 :: q)) := by
      intro j hp hp0 n0 n1 e he se
      rcases ci j e he se with ⟨a, ha, ea⟩|⟨a, ha, ea⟩|⟨-, ea⟩|⟨t, q, hcx, ea⟩
      · exact absurd (ea ▸ se) (n0 a ha)
      · exact absurd (ea ▸ se) (n1 a ha)
      · exact .inl ea
      · rw [(cc j).2.1 (Ne.symm hp0) hp.symm] at hcx
        have ht := (List.append_cancel_left (congrArg Prod.snd (Option.some.inj hcx))).symm
        rw [ht] at ea
        split_ifs at ea
        · exact .inr ⟨2 :: q, by rw [ea]; simp⟩
        · exact .inr ⟨q, by rw [ea]; simp⟩
    have nX : ∀ q : Fin 3, (∀ a ∈ ![A, B', C'] q, S.own a.fst = S.own x₀) →
        ∀ a ∈ ![A, B', C'] q, ¬ slI (lc p₀ eL₀ eR₀ ax) (S.oi hc₀ p₀ eL₀ eR₀ a.fst) :=
      fun q h a ha => nslX _ (h a ha)
    have nM : ∀ q : Fin 3, (∀ a ∈ ![A, B', C'] q, S.L a.fst = minLev S.L (DTree.node s P d ch)) →
        ∀ a ∈ ![A, B', C'] q, ¬ slI (lc p₀ eL₀ eR₀ ax) (S.oi hc₀ p₀ eL₀ eR₀ a.fst) :=
      fun q h a ha => nslM _ (h a ha)
    rcases S.slot_config hrel rfl hrs ND hx₀ hend c r1 r0 with ⟨hL, nLR, lA, lB⟩|⟨hR, nLR, lA, lB⟩|⟨hL, hR, lA, lB|lB⟩
    · -- `x` is the left end of a stack slot: parts left | face
      have ctA : ctype S.L (minLev S.L (DTree.node s P d ch)) (ch (c + 1)) = 0 := by
        rw [ctJ (c + 1) (minLev S.L (DTree.node s P d ch)) (minLev S.L (DTree.node s P d ch) + 1) (by rw [kc2]; exact lA) (by rw [kc3]; exact hcm)]; simp
      have ctM : ctype S.L (minLev S.L (DTree.node s P d ch)) (ch c) = 3 := by
        rw [ctJ c (minLev S.L (DTree.node s P d ch) + 1) (minLev S.L (DTree.node s P d ch) + 1) hcm (fun e he => (lB e he).1)]; simp
      have ctB : ctype S.L (minLev S.L (DTree.node s P d ch)) (ch (c - 1)) = 2 := by
        rw [ctJ (c - 1) (minLev S.L (DTree.node s P d ch) + 1) (minLev S.L (DTree.node s P d ch)) (by rw [kc1]; exact fun e he => (lB e he).1)
          (by rw [kc4]; exact lA)]; simp
      have hp0 : pick S.L (minLev S.L (DTree.node s P d ch)) ch 0 = c + 1 := pk 0 (c + 1) ctA (fun j hj => by
        rcases three j with rfl|rfl|rfl
        · exact absurd rfl hj
        · rw [ctM]; decide
        · rw [ctB]; decide)
      have hp2 : pick S.L (minLev S.L (DTree.node s P d ch)) ch 2 = c - 1 := pk 2 (c - 1) ctB (fun j hj => by
        rcases three j with rfl|rfl|rfl
        · rw [ctA]; decide
        · rw [ctM]; decide
        · exact absurd rfl hj)
      have hc0 : c ≠ pick S.L (minLev S.L (DTree.node s P d ch)) ch 0 := by rw [hp0]; exact (by decide : ∀ q : Fin 3, q ≠ q + 1) c
      have hc2 : c ≠ pick S.L (minLev S.L (DTree.node s P d ch)) ch 2 := by rw [hp2]; exact (by decide : ∀ q : Fin 3, q ≠ q - 1) c
      have cnone := (cc c).2.2 ⟨c, ctM⟩ hc0 hc2
      have nRA : eR ≠ ax := fun h => nLR (h.trans hL)
      have h12 : ordI (some (.inr p')) (some (lc p₀ eL₀ eR₀ eR)) := ⟨_, _, rfl, rfl, by simpa using FR nRA []⟩
      have hU : ∀ e, (ch c).reg e = 1 → slI (lc p₀ eL₀ eR₀ ax) (S.oi hc₀ p₀ eL₀ eR₀ e.snd) →
          S.oi hc₀ p₀ eL₀ eR₀ e.snd = some (.inr p') ∨ S.oi hc₀ p₀ eL₀ eR₀ e.snd = some (lc p₀ eL₀ eR₀ eR) := by
        intro e he se
        rcases ci c e he se with ⟨a, ha, ea⟩|⟨a, ha, ea⟩|⟨-, ea⟩|⟨t, q, hcx, -⟩
        · exact absurd (ea ▸ se) (nslX _ (r1 a ha))
        · right; rw [ea, S.oi_atE hc₀ p₀ eL₀ eR₀ (lB a ha).2]
        · exact .inl ea
        · rw [cnone] at hcx; cases hcx
      have lI := leftI (c + 1) hp0 (by rw [kc2]; exact nM _ lA) (by rw [kc3]; exact nX _ r1)
      refine ⟨.inl (leftQ hp0 hL), .inr ?_, ?_, ?_⟩
      · refine faceDone (ch c) (.child c hBF) (fun v hv => (S.oi_int hc₀ p₀ eL₀ eR₀ hrel hse rfl hrs c hv).2 cnone)
          _ _ h12 (ordI_ne h12) (fun e he _ se => hU e he se) ?_
        rintro i ⟨z, hz, xz⟩ ⟨⟨a, ha, ea⟩, ⟨b, hb, eb⟩⟩
        fin_cases i
        · obtain ⟨a', ha', ea'⟩ := (segR c).2 a ha
          have : S.oi hc₀ p₀ eL₀ eR₀ a.fst = some (lc p₀ eL₀ eR₀ eR) := by
            rw [← ea', S.oi_atE hc₀ p₀ eL₀ eR₀ (lB a' ha').2]
          exact ordI_ne h12 (ea.symm.trans this)
        · obtain ⟨a', ha', ea'⟩ := (segR c).2 z hz
          exact nRA ((S.atE_X hx₀ (lB a' ha').2).mpr (by rw [ea']; exact xz))
        · obtain ⟨i', hi'⟩ := seg2_onPath S.R S.hr0 S.hpar S.tri3 hrs c (hs2 c) hz
          exact hXN _ xz (onPath_interior S.hr0 S.hpar hrs hi')
      · intro e e' oe oe' he he' se se' ne
        rcases lI e he se with hl|⟨q, hl⟩ <;> rcases hU e' he' se' with hr|hr
        · exact absurd (hl.trans hr.symm) ne
        · show ordI _ _; rw [hl, hr]; exact h12
        · show ordI _ _; rw [hl, hr]; exact ⟨_, _, rfl, rfl, in3_left p' q⟩
        · show ordI _ _; rw [hl, hr]; exact ⟨_, _, rfl, rfl, FR nRA (0 :: q)⟩
      · intro hp
        have tτ : slI (lc p₀ eL₀ eR₀ ax) (S.oi hc₀ p₀ eL₀ eR₀ ((S.R.face ^ ((c + 1 : Fin 3) : ℕ)) d).snd) →
            S.oi hc₀ p₀ eL₀ eR₀ ((S.R.face ^ ((c + 1 : Fin 3) : ℕ)) d).snd = some (.inr p') := by
          intro sτ
          rcases ti (c + 1) with ⟨a, ha, ea, -⟩|h
          · rw [kc2] at ha; exact absurd (ea ▸ sτ) (nM _ lA a ha)
          · exact h
        refine ⟨fun e oe he se sτ ne => ?_, fun e' oe' he' sτ se' ne => ?_⟩
        · show ordI _ _
          rw [tτ sτ] at ne ⊢
          rcases lI e he se with hl|⟨q, hl⟩
          · exact absurd hl ne
          · rw [hl]; exact ⟨_, _, rfl, rfl, in3_left p' q⟩
        · show ordI _ _
          rw [tτ sτ] at ne ⊢
          rcases hU e' he' se' with hr|hr
          · exact absurd hr.symm ne
          · rw [hr]; exact h12
    · -- `x` is the right end of a stack slot: parts face | right
      have ctA : ctype S.L (minLev S.L (DTree.node s P d ch)) (ch (c + 1)) = 3 := by
        rw [ctJ (c + 1) (minLev S.L (DTree.node s P d ch) + 1) (minLev S.L (DTree.node s P d ch) + 1) (by rw [kc2]; exact fun e he => (lA e he).1)
          (by rw [kc3]; exact hcm)]; simp
      have ctM : ctype S.L (minLev S.L (DTree.node s P d ch)) (ch c) = 2 := by
        rw [ctJ c (minLev S.L (DTree.node s P d ch) + 1) (minLev S.L (DTree.node s P d ch)) hcm lB]; simp
      have ctB : ctype S.L (minLev S.L (DTree.node s P d ch)) (ch (c - 1)) = 0 := by
        rw [ctJ (c - 1) (minLev S.L (DTree.node s P d ch)) (minLev S.L (DTree.node s P d ch) + 1) (by rw [kc1]; exact lB)
          (by rw [kc4]; exact fun e he => (lA e he).1)]; simp
      have hp0 : pick S.L (minLev S.L (DTree.node s P d ch)) ch 0 = c - 1 := pk 0 (c - 1) ctB (fun j hj => by
        rcases three j with rfl|rfl|rfl
        · rw [ctA]; decide
        · rw [ctM]; decide
        · exact absurd rfl hj)
      have hp2 : pick S.L (minLev S.L (DTree.node s P d ch)) ch 2 = c := pk 2 c ctM (fun j hj => by
        rcases three j with rfl|rfl|rfl
        · rw [ctA]; decide
        · exact absurd rfl hj
        · rw [ctB]; decide)
      have hc0 : c + 1 ≠ pick S.L (minLev S.L (DTree.node s P d ch)) ch 0 := by rw [hp0]; exact (by decide : ∀ q : Fin 3, q + 1 ≠ q - 1) c
      have hc2 : c + 1 ≠ pick S.L (minLev S.L (DTree.node s P d ch)) ch 2 := by rw [hp2]; exact (by decide : ∀ q : Fin 3, q + 1 ≠ q) c
      have cnone := (cc (c + 1)).2.2 ⟨c + 1, ctA⟩ hc0 hc2
      have nLA : eL ≠ ax := fun h => nLR (h.trans hR)
      have h12 : ordI (some (lc p₀ eL₀ eR₀ eL)) (some (.inr p')) := ⟨_, _, rfl, rfl, by simpa using FL nLA []⟩
      have hU : ∀ e, (ch (c + 1)).reg e = 1 → slI (lc p₀ eL₀ eR₀ ax) (S.oi hc₀ p₀ eL₀ eR₀ e.snd) →
          S.oi hc₀ p₀ eL₀ eR₀ e.snd = some (lc p₀ eL₀ eR₀ eL) ∨
          ((ch (c + 1)).seg 2 ≠ [] ∧ S.oi hc₀ p₀ eL₀ eR₀ e.snd = some (.inr p')) := by
        intro e he se
        rcases ci (c + 1) e he se with ⟨a, ha, ea⟩|⟨a, ha, ea⟩|h|⟨t, q, hcx, -⟩
        · rw [kc2] at ha; left; rw [ea, S.oi_atE hc₀ p₀ eL₀ eR₀ (lA a ha).2]
        · rw [kc3] at ha; exact absurd (ea ▸ se) (nslX _ (r1 a ha))
        · exact .inr h
        · rw [cnone] at hcx; cases hcx
      have rI := rightI c hp2 (by rw [hp0]; exact (by decide : ∀ q : Fin 3, q - 1 ≠ q) c) (nX _ r1) (nM _ lB)
      refine ⟨.inr ?_, .inl (rightQ c hp2 hR), ?_, ?_⟩
      · refine faceDone (ch (c + 1)) (.child _ hBF)
          (fun v hv => (S.oi_int hc₀ p₀ eL₀ eR₀ hrel hse rfl hrs (c + 1) hv).2 cnone)
          _ _ h12 (ordI_ne h12) (fun e he _ se => (hU e he se).imp id (fun h => h.2)) ?_
        rintro i ⟨z, hz, xz⟩ ⟨⟨a, ha, ea⟩, ⟨b, hb, eb⟩⟩
        fin_cases i
        · have hz' := (segR (c + 1)).1 z hz
          rw [kc2] at hz'
          exact nLA ((S.atE_X hx₀ (lA z hz').2).mpr xz)
        · obtain ⟨i', hi'⟩ := seg2_onPath S.R S.hr0 S.hpar S.tri3 hrs (c + 1) (hs2 (c + 1)) ha
          have : S.oi hc₀ p₀ eL₀ eR₀ a.fst = some (.inr p') := S.oi_tau hc₀ p₀ eL₀ eR₀ hse hrel rfl hrs hi'
          exact ordI_ne h12 (ea.symm.trans this)
        · obtain ⟨i', hi'⟩ := seg2_onPath S.R S.hr0 S.hpar S.tri3 hrs (c + 1) (hs2 (c + 1)) hz
          exact hXN _ xz (onPath_interior S.hr0 S.hpar hrs hi')
      · intro e e' oe oe' he he' se se' ne
        rcases hU e he se with hl|⟨-, hl⟩ <;> rcases rI e' he' se' with hr|⟨q, hr⟩
        · show ordI _ _; rw [hl, hr]; exact h12
        · show ordI _ _; rw [hl, hr]; exact ⟨_, _, rfl, rfl, FL nLA (2 :: q)⟩
        · exact absurd (hl.trans hr.symm) ne
        · show ordI _ _; rw [hl, hr]; exact ⟨_, _, rfl, rfl, in3_right p' q⟩
      · intro hp
        rcases ti (c + 1) with ⟨a, ha, ea, hpa⟩|hτ
        · -- the far corner is a hit on the left end: the face child has no tripod segment
          rw [kc2] at ha
          have eτ : S.oi hc₀ p₀ eL₀ eR₀ ((S.R.face ^ ((c + 1 : Fin 3) : ℕ)) d).snd = some (lc p₀ eL₀ eR₀ eL) := by
            rw [ea, S.oi_atE hc₀ p₀ eL₀ eR₀ (lA a ha).2]
          have s2 : (ch (c + 1)).seg 2 = [] := by
            have := hs2 (c + 1)
            unfold chordOf at this
            rw [hp, hpa] at this
            simp only [revWalk, List.reverse_nil, List.map_nil, List.nil_append] at this
            exact (List.cons.inj this).2
          refine ⟨fun e oe he se sτ ne => ?_, fun e' oe' he' sτ se' ne => ?_⟩
          · exfalso
            rcases hU e he se with hl|⟨h2, -⟩
            · exact ne (hl.trans eτ.symm)
            · exact h2 s2
          · show ordI _ _
            rw [eτ]
            rcases rI e' he' se' with hr|⟨q, hr⟩
            · rw [hr]; exact h12
            · rw [hr]; exact ⟨_, _, rfl, rfl, FL nLA (2 :: q)⟩
        · refine ⟨fun e oe he se sτ ne => ?_, fun e' oe' he' sτ se' ne => ?_⟩
          · show ordI _ _
            rw [hτ] at ne ⊢
            rcases hU e he se with hl|⟨-, hl⟩
            · rw [hl]; exact h12
            · exact absurd hl ne
          · show ordI _ _
            rw [hτ] at ne ⊢
            exact ordI_LR (.inl rfl) (rI e' he' se') ne
    · -- a pendant slot, one run: parts left | right
      have ctA : ctype S.L (minLev S.L (DTree.node s P d ch)) (ch (c + 1)) = 0 := by
        rw [ctJ (c + 1) (minLev S.L (DTree.node s P d ch)) (minLev S.L (DTree.node s P d ch) + 1) (by rw [kc2]; exact lA) (by rw [kc3]; exact hcm)]; simp
      have ctM : ctype S.L (minLev S.L (DTree.node s P d ch)) (ch c) = 2 := by
        rw [ctJ c (minLev S.L (DTree.node s P d ch) + 1) (minLev S.L (DTree.node s P d ch)) hcm lB]; simp
      have ctB : ctype S.L (minLev S.L (DTree.node s P d ch)) (ch (c - 1)) = 1 := by
        rw [ctJ (c - 1) (minLev S.L (DTree.node s P d ch)) (minLev S.L (DTree.node s P d ch)) (by rw [kc1]; exact lB) (by rw [kc4]; exact lA)]; simp
      have hp0 : pick S.L (minLev S.L (DTree.node s P d ch)) ch 0 = c + 1 := pk 0 (c + 1) ctA (fun j hj => by
        rcases three j with rfl|rfl|rfl
        · exact absurd rfl hj
        · rw [ctM]; decide
        · rw [ctB]; decide)
      have hp2 : pick S.L (minLev S.L (DTree.node s P d ch)) ch 2 = c := pk 2 c ctM (fun j hj => by
        rcases three j with rfl|rfl|rfl
        · rw [ctA]; decide
        · exact absurd rfl hj
        · rw [ctB]; decide)
      have lI := leftI (c + 1) hp0 (by rw [kc2]; exact nM _ lA) (by rw [kc3]; exact nX _ r1)
      have rI := rightI c hp2 (by rw [hp0]; exact (by decide : ∀ q : Fin 3, q + 1 ≠ q) c) (nX _ r1) (nM _ lB)
      refine ⟨.inl (leftQ hp0 hL.symm), .inl (rightQ c hp2 hR.symm), ?_, ?_⟩
      · intro e e' oe oe' he he' se se' ne
        exact ordI_LR (lI e he se) (rI e' he' se') ne
      · intro hp
        have tτ : slI (lc p₀ eL₀ eR₀ ax) (S.oi hc₀ p₀ eL₀ eR₀ ((S.R.face ^ ((c + 1 : Fin 3) : ℕ)) d).snd) →
            S.oi hc₀ p₀ eL₀ eR₀ ((S.R.face ^ ((c + 1 : Fin 3) : ℕ)) d).snd = some (.inr p') := by
          intro sτ
          rcases ti (c + 1) with ⟨a, ha, ea, -⟩|h
          · rw [kc2] at ha; exact absurd (ea ▸ sτ) (nM _ lA a ha)
          · exact h
        refine ⟨fun e oe he se sτ ne => ?_, fun e' oe' he' sτ se' ne => ?_⟩
        · exact ordI_LR (lI e he se) (.inl (tτ sτ)) ne
        · exact ordI_LR (.inl (tτ sτ)) (rI e' he' se') ne
    · exfalso
      obtain ⟨z, hz⟩ := runne (c - 1)
      rw [kc1] at hz
      exact r2 z hz (lB z hz)

  · intro s P d ch hQ hrs A B' C' k Y₁ k₀ ND c r1 r0 r2
    obtain ⟨p', eL, eR, iL, iR, hrel, hend, hBF, FL, FR⟩ := hQ
    have I := slot_inv S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 hrel
    have hmin : minLev S.L (DTree.node s P d ch) = minLev S.L c₀ := I.2.2.2.2.2.2.2.2.2
    have hnr : ¬ ∀ x ∈ (DTree.node s P d ch).bdry, S.L x.fst = minLev S.L (.node s P d ch) :=
      (slot_types S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 I hrs).2.2
    have hXN : ∀ v, S.own v = S.own x₀ → ¬ Interior s v :=
      fun v xv hv => hXB v xv (fun e he => inB _ hBF e (hv e he))
    have ND' := ND
    obtain ⟨eR', hrun, hk, hs1, hs2, hP, clc, hhead, hin, hall⟩ := ND'
    have kc1 : k (c - 1) = k c + 1 := by have := hk (c - 1); simp at this; rw [← this]
    have kc2 : k (c + 1) = k c - 1 := by have := hk c; rw [← this]; ring
    have kc3 : k (c + 1) + 1 = k c := hk c
    have kc4 : k (c - 1) + 1 = k c - 1 := by
      rw [kc1]; exact (by decide : ∀ q : Fin 3, q + 1 + 1 = q - 1) _
    have nslM : ∀ v, S.L v = minLev S.L (DTree.node s P d ch) →
        ¬ slI (lc p₀ eL₀ eR₀ ax) (S.oi hc₀ p₀ eL₀ eR₀ v) := by
      rintro v hv ⟨a, ha, -⟩
      rw [S.oi_lev hc₀ p₀ eL₀ eR₀ (by rw [hv, hmin]; omega)] at ha; cases ha
    have Xm : ∀ v, S.own v = S.own x₀ → S.L v = minLev S.L (DTree.node s P d ch) + 1 :=
      fun v h => by rw [S.X_lev hx₀ h, hmin]
    have ctJ : ∀ j (l0 l1 : ℕ), (∀ e ∈ ![A, B', C'] (k j), S.L e.fst = l0) →
        (∀ e ∈ ![A, B', C'] (k j + 1), S.L e.fst = l1) →
        ctype S.L (minLev S.L (DTree.node s P d ch)) (ch j) =
          if l0 = minLev S.L (DTree.node s P d ch) then (if l1 = minLev S.L (DTree.node s P d ch) then 1 else 0)
          else (if l1 = minLev S.L (DTree.node s P d ch) then 2 else 3) := by
      intro j l0 l1 h0 h1
      obtain ⟨⟨e, he, e0⟩, ⟨e', he', e1⟩⟩ := seg_heads S.R S.hr0 S.hpar S.tri3 ND S.L j
      unfold ctype; rw [e0, e1, h0 e he, h1 e' he']
    have three : ∀ j : Fin 3, j = c + 1 ∨ j = c ∨ j = c - 1 := by
      intro j; generalize c = q; fin_cases j <;> fin_cases q <;> decide
    have pk : ∀ (t : Fin 4) (j₀ : Fin 3), ctype S.L (minLev S.L (DTree.node s P d ch)) (ch j₀) = t →
        (∀ j, j ≠ j₀ → ctype S.L (minLev S.L (DTree.node s P d ch)) (ch j) ≠ t) →
        pick S.L (minLev S.L (DTree.node s P d ch)) ch t = j₀ := fun t j₀ h1 h2 =>
      pick_of (fun j => ⟨fun h => by_contra (fun hn => h2 j hn h), fun h => h ▸ h1⟩)
    have cc := fun j => cctx_slot S.R S.hr0 S.hpar (L := S.L) hrs c₀ (p₀ ++ p') hnr j
    have segR := fun j => seg_in_runs S.R S.hr0 S.hpar S.tri3 hrs hrun hk hs1 hs2 hP hhead j
    have runne : ∀ c' : Fin 3, ∃ z, z ∈ ![A, B', C'] (k c') :=
      fun c' => ⟨_, by rw [hrun c']; exact List.mem_append_right _ (List.head_mem (hP c'))⟩
    have ci := fun j (e : G.Dart) (he : (ch j).reg e = 1)
      (se : slI (lc p₀ eL₀ eR₀ ax) (S.oi hc₀ p₀ eL₀ eR₀ e.snd)) =>
      S.slot_child_items hc₀ p₀ eL₀ eR₀ hse hrel rfl hrs ND j he se
    have ti := fun i => S.slot_t0_items hc₀ p₀ eL₀ eR₀ hse hrel rfl hrs ND i
    have gN := good_sub S.R S.hr0 S.hpar S.o S.g (h0B.trans hBF)
    have hcm : ∀ e ∈ ![A, B', C'] (k c), S.L e.fst = minLev S.L (DTree.node s P d ch) + 1 :=
      fun e he => Xm _ (r1 e he)
    obtain ⟨z₂, hz₂⟩ := runne (c - 1)
    rw [kc1] at hz₂
    -- the left and right children as slots
    have leftQ : pick S.L (minLev S.L (DTree.node s P d ch)) ch 0 = c + 1 → ax = eL →
        S.SlotFam (c₀ := c₀) p₀ eL₀ eR₀ B ax (ch (c + 1)) := by
      intro hp hL
      have hl := SlotRel.left (t₀ := S.t₀) hrel rfl hrs
      rw [hp] at hl
      refine ⟨p' ++ (if (∃ i v, OnPath S.hr0 S.hpar hrs (corner S.R d i) v) ∧ (ch (c + 1)).seg 2 = [] then [0, 0] else [0]), eL, _, 1, _,
        by rw [← List.append_assoc]; exact hl, .inl hL, .child _ hBF, fun h => absurd hL.symm h, ?_⟩
      intro hne q
      by_cases hc : (∃ i v, OnPath S.hr0 S.hpar hrs (corner S.R d i) v) ∧ (ch (c + 1)).seg 2 ≠ []
      · have hc' : ¬ ((∃ i v, OnPath S.hr0 S.hpar hrs (corner S.R d i) v) ∧ (ch (c + 1)).seg 2 = []) := fun h => hc.2 h.2
        simp only [if_pos hc, if_neg hc'] at hne ⊢
        rw [lc_sub hse]; show in3 ((p' ++ [0]) ++ q) p'; simpa using in3_left p' q
      · simp only [if_neg hc] at hne; exact absurd hL.symm hne
    have rightQ : ∀ j, pick S.L (minLev S.L (DTree.node s P d ch)) ch 2 = j → ax = eR →
        S.SlotFam (c₀ := c₀) p₀ eL₀ eR₀ B ax (ch j) := by
      intro j hp hR
      have hl := SlotRel.right (t₀ := S.t₀) hrel rfl hrs
      rw [hp] at hl
      refine ⟨p' ++ (if (∃ i v, OnPath S.hr0 S.hpar hrs (corner S.R d i) v) ∧ (ch j).seg 2 = [] then [2, 2] else [2]), _, eR, _, 0,
        by rw [← List.append_assoc]; exact hl, .inr hR, .child _ hBF, ?_, fun h => absurd hR.symm h⟩
      intro hne q
      by_cases hc : (∃ i v, OnPath S.hr0 S.hpar hrs (corner S.R d i) v) ∧ (ch j).seg 2 ≠ []
      · have hc' : ¬ ((∃ i v, OnPath S.hr0 S.hpar hrs (corner S.R d i) v) ∧ (ch j).seg 2 = []) := fun h => hc.2 h.2
        simp only [if_pos hc, if_neg hc'] at hne ⊢
        rw [lc_sub hse]; show in3 p' ((p' ++ [2]) ++ q); simpa using in3_right p' q
      · simp only [if_neg hc] at hne; exact absurd hR.symm hne
    -- items of the left and right children
    have leftI : ∀ j, pick S.L (minLev S.L (DTree.node s P d ch)) ch 0 = j →
        (∀ a ∈ ![A, B', C'] (k j), ¬ slI (lc p₀ eL₀ eR₀ ax) (S.oi hc₀ p₀ eL₀ eR₀ a.fst)) →
        (∀ a ∈ ![A, B', C'] (k j + 1), ¬ slI (lc p₀ eL₀ eR₀ ax) (S.oi hc₀ p₀ eL₀ eR₀ a.fst)) →
        ∀ e, (ch j).reg e = 1 → slI (lc p₀ eL₀ eR₀ ax) (S.oi hc₀ p₀ eL₀ eR₀ e.snd) →
        S.oi hc₀ p₀ eL₀ eR₀ e.snd = some (.inr p') ∨ ∃ q, S.oi hc₀ p₀ eL₀ eR₀ e.snd = some (.inr (p' ++ 0 :: q)) := by
      intro j hp n0 n1 e he se
      rcases ci j e he se with ⟨a, ha, ea⟩|⟨a, ha, ea⟩|⟨-, ea⟩|⟨t, q, hcx, ea⟩
      · exact absurd (ea ▸ se) (n0 a ha)
      · exact absurd (ea ▸ se) (n1 a ha)
      · exact .inl ea
      · rw [(cc j).1 hp.symm] at hcx
        have ht := (List.append_cancel_left (congrArg Prod.snd (Option.some.inj hcx))).symm
        rw [ht] at ea
        split_ifs at ea
        · exact .inr ⟨0 :: q, by rw [ea]; simp⟩
        · exact .inr ⟨q, by rw [ea]; simp⟩
    have rightI : ∀ j, pick S.L (minLev S.L (DTree.node s P d ch)) ch 2 = j →
        pick S.L (minLev S.L (DTree.node s P d ch)) ch 0 ≠ j →
        (∀ a ∈ ![A, B', C'] (k j), ¬ slI (lc p₀ eL₀ eR₀ ax) (S.oi hc₀ p₀ eL₀ eR₀ a.fst)) →
        (∀ a ∈ ![A, B', C'] (k j + 1), ¬ slI (lc p₀ eL₀ eR₀ ax) (S.oi hc₀ p₀ eL₀ eR₀ a.fst)) →
        ∀ e, (ch j).reg e = 1 → slI (lc p₀ eL₀ eR₀ ax) (S.oi hc₀ p₀ eL₀ eR₀ e.snd) →
        S.oi hc₀ p₀ eL₀ eR₀ e.snd = some (.inr p') ∨ ∃ q, S.oi hc₀ p₀ eL₀ eR₀ e.snd = some (.inr (p' ++ 2 :: q)) := by
      intro j hp hp0 n0 n1 e he se
      rcases ci j e he se with ⟨a, ha, ea⟩|⟨a, ha, ea⟩|⟨-, ea⟩|⟨t, q, hcx, ea⟩
      · exact absurd (ea ▸ se) (n0 a ha)
      · exact absurd (ea ▸ se) (n1 a ha)
      · exact .inl ea
      · rw [(cc j).2.1 (Ne.symm hp0) hp.symm] at hcx
        have ht := (List.append_cancel_left (congrArg Prod.snd (Option.some.inj hcx))).symm
        rw [ht] at ea
        split_ifs at ea
        · exact .inr ⟨2 :: q, by rw [ea]; simp⟩
        · exact .inr ⟨q, by rw [ea]; simp⟩
    have nX : ∀ q : Fin 3, (∀ a ∈ ![A, B', C'] q, S.own a.fst = S.own x₀) →
        ∀ a ∈ ![A, B', C'] q, ¬ slI (lc p₀ eL₀ eR₀ ax) (S.oi hc₀ p₀ eL₀ eR₀ a.fst) :=
      fun q h a ha => nslX _ (h a ha)
    have nM : ∀ q : Fin 3, (∀ a ∈ ![A, B', C'] q, S.L a.fst = minLev S.L (DTree.node s P d ch)) →
        ∀ a ∈ ![A, B', C'] q, ¬ slI (lc p₀ eL₀ eR₀ ax) (S.oi hc₀ p₀ eL₀ eR₀ a.fst) :=
      fun q h a ha => nslM _ (h a ha)
    rcases S.slot_config hrel rfl hrs ND hx₀ hend c r1 r0 with ⟨hL, nLR, -, lB⟩|⟨-, -, -, lB⟩|⟨hL, hR, lA, lB|lB⟩
    · exfalso
      exact nLR (((S.atE_X hx₀ (lB z₂ hz₂).2).mpr (r2 z₂ hz₂)).trans hL)
    · exfalso; have := Xm _ (r2 z₂ hz₂); have := lB z₂ hz₂; omega
    · exfalso; have := Xm _ (r2 z₂ hz₂); have := lB z₂ hz₂; omega
    · have ctA : ctype S.L (minLev S.L (DTree.node s P d ch)) (ch (c + 1)) = 0 := by
        rw [ctJ (c + 1) (minLev S.L (DTree.node s P d ch)) (minLev S.L (DTree.node s P d ch) + 1) (by rw [kc2]; exact lA) (by rw [kc3]; exact hcm)]; simp
      have ctM : ctype S.L (minLev S.L (DTree.node s P d ch)) (ch c) = 3 := by
        rw [ctJ c (minLev S.L (DTree.node s P d ch) + 1) (minLev S.L (DTree.node s P d ch) + 1) hcm (fun e he => Xm _ (lB e he))]; simp
      have ctB : ctype S.L (minLev S.L (DTree.node s P d ch)) (ch (c - 1)) = 2 := by
        rw [ctJ (c - 1) (minLev S.L (DTree.node s P d ch) + 1) (minLev S.L (DTree.node s P d ch)) (by rw [kc1]; exact fun e he => Xm _ (lB e he))
          (by rw [kc4]; exact lA)]; simp
      have hp0 : pick S.L (minLev S.L (DTree.node s P d ch)) ch 0 = c + 1 := pk 0 (c + 1) ctA (fun j hj => by
        rcases three j with rfl|rfl|rfl
        · exact absurd rfl hj
        · rw [ctM]; decide
        · rw [ctB]; decide)
      have hp2 : pick S.L (minLev S.L (DTree.node s P d ch)) ch 2 = c - 1 := pk 2 (c - 1) ctB (fun j hj => by
        rcases three j with rfl|rfl|rfl
        · rw [ctA]; decide
        · rw [ctM]; decide
        · exact absurd rfl hj)
      have hc0 : c ≠ pick S.L (minLev S.L (DTree.node s P d ch)) ch 0 := by rw [hp0]; exact (by decide : ∀ q : Fin 3, q ≠ q + 1) c
      have hc2 : c ≠ pick S.L (minLev S.L (DTree.node s P d ch)) ch 2 := by rw [hp2]; exact (by decide : ∀ q : Fin 3, q ≠ q - 1) c
      have cnone := (cc c).2.2 ⟨c, ctM⟩ hc0 hc2
      have lI := leftI (c + 1) hp0 (by rw [kc2]; exact nM _ lA) (by rw [kc3]; exact nX _ r1)
      have rI := rightI (c - 1) hp2 (by rw [hp0]; exact (by decide : ∀ q : Fin 3, q + 1 ≠ q - 1) c)
        (by rw [kc1]; exact nX _ lB) (by rw [kc4]; exact nM _ lA)
      have mI : ∀ e, (ch c).reg e = 1 → slI (lc p₀ eL₀ eR₀ ax) (S.oi hc₀ p₀ eL₀ eR₀ e.snd) →
          S.oi hc₀ p₀ eL₀ eR₀ e.snd = some (.inr p') := by
        intro e he se
        rcases ci c e he se with ⟨a, ha, ea⟩|⟨a, ha, ea⟩|⟨-, ea⟩|⟨t, q, hcx, -⟩
        · exact absurd (ea ▸ se) (nslX _ (r1 a ha))
        · exact absurd (ea ▸ se) (nslX _ (lB a ha))
        · exact ea
        · rw [cnone] at hcx; cases hcx
      have t1 : slI (lc p₀ eL₀ eR₀ ax) (S.oi hc₀ p₀ eL₀ eR₀ ((S.R.face ^ ((c + 1 : Fin 3) : ℕ)) d).snd) →
          S.oi hc₀ p₀ eL₀ eR₀ ((S.R.face ^ ((c + 1 : Fin 3) : ℕ)) d).snd = some (.inr p') := by
        intro sτ
        rcases ti (c + 1) with ⟨a, ha, ea, -⟩|h
        · rw [kc2] at ha; exact absurd (ea ▸ sτ) (nM _ lA a ha)
        · exact h
      have t2 : slI (lc p₀ eL₀ eR₀ ax) (S.oi hc₀ p₀ eL₀ eR₀ ((S.R.face ^ (c : ℕ)) d).snd) →
          S.oi hc₀ p₀ eL₀ eR₀ ((S.R.face ^ (c : ℕ)) d).snd = some (.inr p') := by
        intro sτ
        rcases ti c with ⟨a, ha, ea, -⟩|h
        · exact absurd (ea ▸ sτ) (nX _ r1 a ha)
        · exact h
      refine ⟨.inl (leftQ hp0 hL.symm), .inr (single (ch c) _ (fun e he _ se => mI e he se)),
        .inl (rightQ (c - 1) hp2 hR.symm), ?_⟩
      intro e e' oe oe' se se' ne hpart
      have LZ : ∀ y, ((ch (c + 1)).reg y = 1 ∨ y = (S.R.face ^ ((c + 1 : Fin 3) : ℕ)) d ∨ (ch c).reg y = 1 ∨
          y = (S.R.face ^ (c : ℕ)) d) → slI (lc p₀ eL₀ eR₀ ax) (S.oi hc₀ p₀ eL₀ eR₀ y.snd) →
          S.oi hc₀ p₀ eL₀ eR₀ y.snd = some (.inr p') ∨
            ∃ q, S.oi hc₀ p₀ eL₀ eR₀ y.snd = some (.inr (p' ++ 0 :: q)) := by
        rintro y (hy|rfl|hy|rfl) sy
        · exact lI y hy sy
        · exact .inl (t1 sy)
        · exact .inl (mI y hy sy)
        · exact .inl (t2 sy)
      have RZ : ∀ y, ((ch c).reg y = 1 ∨ y = (S.R.face ^ ((c + 1 : Fin 3) : ℕ)) d ∨
          y = (S.R.face ^ (c : ℕ)) d ∨ (ch (c - 1)).reg y = 1) →
          slI (lc p₀ eL₀ eR₀ ax) (S.oi hc₀ p₀ eL₀ eR₀ y.snd) →
          S.oi hc₀ p₀ eL₀ eR₀ y.snd = some (.inr p') ∨
            ∃ q, S.oi hc₀ p₀ eL₀ eR₀ y.snd = some (.inr (p' ++ 2 :: q)) := by
        rintro y (hy|rfl|rfl|hy) sy
        · exact .inl (mI y hy sy)
        · exact .inl (t1 sy)
        · exact .inl (t2 sy)
        · exact rI y hy sy
      rcases hpart with ⟨h1|h1, h2|h2|h2⟩|⟨h1|h1, h2⟩|⟨h1, h2⟩|⟨h1, h2⟩
      · exact ordI_LR (LZ e (.inl h1) se) (RZ e' (.inl h2) se') ne
      · exact ordI_LR (LZ e (.inl h1) se) (RZ e' (.inr (.inr (.inl h2))) se') ne
      · exact ordI_LR (LZ e (.inl h1) se) (RZ e' (.inr (.inr (.inr h2))) se') ne
      · exact ordI_LR (LZ e (.inr (.inl h1)) se) (RZ e' (.inl h2) se') ne
      · exact ordI_LR (LZ e (.inr (.inl h1)) se) (RZ e' (.inr (.inr (.inl h2))) se') ne
      · exact ordI_LR (LZ e (.inr (.inl h1)) se) (RZ e' (.inr (.inr (.inr h2))) se') ne
      · exact ordI_LR (LZ e (.inr (.inr (.inl h1))) se) (RZ e' (.inr (.inr (.inr h2))) se') ne
      · exact ordI_LR (LZ e (.inr (.inr (.inr h1))) se) (RZ e' (.inr (.inr (.inr h2))) se') ne
      · exact ordI_LR (LZ e (.inl h1) se) (RZ e' (.inr (.inl h2)) se') ne
      · exact ordI_LR (LZ e (.inr (.inr (.inl h1))) se) (RZ e' (.inr (.inr (.inl h2))) se') ne

end Setup
end Q33.PhaseC
