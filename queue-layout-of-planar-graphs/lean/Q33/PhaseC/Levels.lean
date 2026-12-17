import Q33.PhaseC.Assign

/-!
# Levels of tripods (`sec:new-quotient`)

The level of a tripod is one more than the least level on the boundary of its
region; the three outer vertices have level `0`. On every boundary the levels
differ by at most one (`within_subE`), so adjacent tripods have levels
differing by at most one, and a tripod is never below a label of its region
(`lev_edge`).
-/
namespace Q33.PhaseC
open SimpleGraph Classical

/-- Least element of a list (`0` for the empty list). -/
def lmin : List ℕ → ℕ
  | [] => 0
  | [a] => a
  | a :: b :: l => min a (lmin (b :: l))

theorem lmin_le : ∀ {l : List ℕ} {a : ℕ}, a ∈ l → lmin l ≤ a
  | [], _, h => by simp at h
  | [x], a, h => by simp at h; subst h; exact le_rfl
  | x :: y :: l, a, h => by
    rcases List.mem_cons.mp h with rfl|h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (lmin_le h)

theorem lmin_mem : ∀ {l : List ℕ}, l ≠ [] → lmin l ∈ l
  | [], h => absurd rfl h
  | [x], _ => by simp [lmin]
  | x :: y :: l, _ => by
    unfold lmin
    rcases le_total x (lmin (y :: l)) with h|h
    · rw [min_eq_left h]; exact List.mem_cons_self
    · rw [min_eq_right h]; exact List.mem_cons_of_mem _ (lmin_mem (List.cons_ne_nil _ _))

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (d_out : G.Dart) (hdeg : ∀ v : V, ∃ e : G.Dart, e.fst = v) (hG : G.Connected)
  (tri3 : ∀ e, (R.face ^ 3) e = e)

include hG tri3 in
/-- A boundary vertex of a child is a boundary vertex of the parent off the new
tripod, or a vertex of the new tripod. -/
theorem child_bdry_cases {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart}
    {ch : Fin 3 → DTree G} (g : Good R hr0 hpar d_out (.node s P d ch)) (hrs : ¬ Interior s r)
    (j : Fin 3) {x : V} (hx : x ∈ (ch j).bdry.map fun e => e.fst) :
    (x ∈ (DTree.node s P d ch).bdry.map (fun e => e.fst) ∧
      ¬ ∃ i, OnPath hr0 hpar hrs (corner R d i) x) ∨ ∃ i, OnPath hr0 hpar hrs (corner R d i) x := by
  have g' := g
  obtain ⟨-, -, ⟨hrs', step⟩, -⟩ := g'
  obtain ⟨A, B', C, hA, hB, hC, eR, iA, iB, iC, -, -, -, -, -, -, X, Y, T₀, LX, L₃, LY, L₂, L₀,
    L₁, -, -, -, -, -, kids⟩ := step
  obtain ⟨-, -, q0, q1, q2, -⟩ := kids j
  have hx' : x ∈ ((ch j).seg 0).map (fun e => e.fst) ∨ x ∈ ((ch j).seg 1).map (fun e => e.fst) ∨
      x ∈ ((ch j).seg 2).map fun e => e.fst := by
    unfold DTree.bdry at hx; simp only [List.map_append, List.mem_append] at hx; tauto
  have run : ∀ {Q : List G.Dart}, (∃ Rn ∈ [A, B', C], ∀ e ∈ Q, e.fst ∈ Rn.map fun d => d.fst) →
      x ∈ Q.map (fun e => e.fst) → x ∈ (DTree.node s P d ch).bdry.map (fun e => e.fst) ∧
        ¬ ∃ i, OnPath hr0 hpar hrs (corner R d i) x := by
    rintro Q ⟨Rn, hRn, hQ⟩ hxQ
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hxQ
    obtain ⟨k, hk⟩ : ∃ k : Fin 3, ∀ x ∈ Rn, x ∈ P k := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hRn
      rcases hRn with rfl|rfl|rfl
      · exact iA
      · exact iB
      · exact iC
    obtain ⟨y, hy, ey⟩ := List.mem_map.mp (hQ e he)
    have hyb : e.fst ∈ (DTree.node s P d ch).bdry.map fun e => e.fst := by
      rw [← ey]; apply List.mem_map_of_mem
      unfold DTree.bdry DTree.seg; simp only [List.mem_append]
      have := hk y hy; fin_cases k <;> simp_all
    have hni := bdry_not_int R hr0 hpar d_out hG g hyb
    exact ⟨hyb, fun ⟨i, hi⟩ => hni (onPath_interior hr0 hpar hrs hi)⟩
  rcases hx' with hx'|hx'|hx'
  · exact .inl (run q0 hx')
  · exact .inl (run q1 hx')
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx'
    exact .inr (chord_tail_corner R hr0 hpar hrs tri3 j (q2 e he))

/-- The level rule: one more than the least level on the boundary. -/
noncomputable def levF (env : V → ℕ) (_ : G.Dart → F2) (P : Fin 3 → List G.Dart) (_ : G.Dart) : ℕ :=
  lmin ((P 0 ++ P 1 ++ P 2).map fun e => env e.fst) + 1

/-- Levels on a boundary differ by at most one. -/
def Within (env : V → ℕ) (t : DTree G) : Prop :=
  ∀ x ∈ t.bdry.map (fun e => e.fst), ∀ y ∈ t.bdry.map (fun e => e.fst), env x ≤ env y + 1

include hG hdeg in
theorem within_bounds {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart}
    {ch : Fin 3 → DTree G} (g : Good R hr0 hpar d_out (.node s P d ch)) {env : V → ℕ}
    (hw : Within env (.node s P d ch)) {y : V} (hy : y ∈ (DTree.node s P d ch).bdry.map fun e => e.fst) :
    levF env s P d ≤ env y + 1 ∧ env y ≤ levF env s P d := by
  obtain ⟨⟨hne, -⟩, -⟩ := node_closed R hr0 hpar d_out hdeg hG g
  have hb : (DTree.node s P d ch).bdry = P 0 ++ P 1 ++ P 2 := rfl
  have mem := lmin_mem (l := (P 0 ++ P 1 ++ P 2).map fun e => env e.fst) (by simpa using hne)
  obtain ⟨y₀, hy₀, e₀⟩ := List.mem_map.mp mem
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
  have hle := lmin_le (List.mem_map_of_mem (f := fun e : G.Dart => env e.fst) (hb ▸ hc))
  have up := hw c.fst hy y₀.fst (by rw [hb]; exact List.mem_map_of_mem hy₀)
  unfold levF
  simp only at e₀ hle
  constructor <;> omega

include hG hdeg tri3 in
/-- **Levels on every boundary differ by at most one.** -/
theorem within_subE {t N : DTree G} (g : Good R hr0 hpar d_out t) {env envN : V → ℕ}
    (h0 : Within env t) (h : t.SubE R hr0 hpar levF env N envN) : Within envN N := by
  induction h with
  | refl => exact h0
  | @child s P d ch envN j hrs h ih =>
    have gn := good_sub R hr0 hpar d_out g (subE_sub R hr0 hpar levF h)
    have vals : ∀ x ∈ (ch j).bdry.map (fun e => e.fst),
        levF envN s P d ≤ DTree.upd R hr0 hpar levF envN s P d hrs x + 1 ∧
          DTree.upd R hr0 hpar levF envN s P d hrs x ≤ levF envN s P d := by
      intro x hx
      unfold DTree.upd
      rcases child_bdry_cases R hr0 hpar d_out hG tri3 gn hrs j hx with ⟨hb, hn⟩|hp
      · rw [if_neg hn]; exact within_bounds R hr0 hpar d_out hdeg hG gn ih hb
      · rw [if_pos hp]; omega
    intro x hx y hy
    have := vals x hx; have := vals y hy
    omega

/-- The level of a vertex: by the level rule, starting from level `0`
on the outer boundary. -/
noncomputable def levV (t₀ : DTree G) : V → ℕ := t₀.assign R hr0 hpar levF fun _ => 0

include hG hdeg tri3 in
/-- **Levels of adjacent tripods.** For an edge between distinct labels, with an
interior end, the levels differ by at most one. The tripod of the node given by
`edge_label` is never below the other end. -/
theorem lev_edge {t₀ : DTree G} (g : Good R hr0 hpar d_out t₀) {a b : V}
    (ha : Interior t₀.reg a) (hab : G.Adj a b)
    (hne : own R hr0 hpar t₀ a ≠ own R hr0 hpar t₀ b) :
    levV R hr0 hpar t₀ a ≤ levV R hr0 hpar t₀ b + 1 ∧ levV R hr0 hpar t₀ b ≤ levV R hr0 hpar t₀ a + 1 := by
  obtain ⟨s, P, d, ch, hsub, H⟩ := edge_label R hr0 hpar d_out hdeg hG tri3 g ha hab hne
  obtain ⟨envN, hE⟩ := subE_of_sub R hr0 hpar d_out levF g (fun _ => 0) hsub
  have gn := good_sub R hr0 hpar d_out g hsub
  have hw := within_subE R hr0 hpar d_out hdeg hG tri3 g (fun _ _ _ _ => Nat.le_succ 0) hE
  have key : ∀ x y, (∃ hrs : ¬ Interior s r, ∃ i, OnPath hr0 hpar hrs (corner R d i) x) →
      y ∈ (DTree.node s P d ch).bdry.map (fun e => e.fst) →
      levV R hr0 hpar t₀ y ≤ levV R hr0 hpar t₀ x ∧ levV R hr0 hpar t₀ x ≤ levV R hr0 hpar t₀ y + 1 := by
    rintro x y ⟨hrs, i, hx⟩ hy
    have e1 : levV R hr0 hpar t₀ x = levF envN s P d := by
      unfold levV
      rw [assign_subE R hr0 hpar d_out hdeg hG levF g hE (onPath_interior hr0 hpar hrs hx),
        assign_path R hr0 hpar levF envN hrs hx]
    have e2 : levV R hr0 hpar t₀ y = envN y :=
      (env_bdry R hr0 hpar d_out hdeg hG levF tri3 g hE hy).symm
    have := within_bounds R hr0 hpar d_out hdeg hG gn hw hy
    rw [e1, e2]; omega
  rcases H with ⟨-, hx, hy⟩|⟨-, hx, hy⟩
  · have := key a b hx hy; omega
  · have := key b a hx hy; omega

end Q33.PhaseC
