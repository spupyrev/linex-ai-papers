import Q33.PhaseC.Owners

/-!
# Top-down assignments over the decomposition tree

`DTree.assign f t env v` assigns a value to every vertex: boundary vertices of
the root keep their value in `env`, and the vertices of the tripod of a node
receive `f env s P d`, computed from the values on the node's boundary. The
environment of a child is the parent's, updated on the new tripod (`upd`).
`SubE` records the environments along the tree.

* `assign_subE`: the value of an interior vertex is computed in any subtree.
* `env_bdry`: the environment of a subtree agrees with the assignment on its
  boundary vertices.

Levels (`lev`) are the first instance: a tripod has level one more than the
least level of its region's boundary.
-/
namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)

namespace DTree

/-- The environment of the children of a node. -/
noncomputable def upd {β : Type} (f : (V → β) → (G.Dart → F2) → (Fin 3 → List G.Dart) → G.Dart → β)
    (env : V → β) (s : G.Dart → F2) (P : Fin 3 → List G.Dart) (d : G.Dart) (h : ¬ Interior s r) :
    V → β :=
  fun w => if ∃ j, OnPath hr0 hpar h (corner R d j) w then f env s P d else env w

/-- Top-down assignment of values to vertices. -/
noncomputable def assign {β : Type}
    (f : (V → β) → (G.Dart → F2) → (Fin 3 → List G.Dart) → G.Dart → β) :
    DTree G → (V → β) → V → β
  | leaf _ _, env, v => env v
  | node s P d ch, env, v =>
    if h : ¬ Interior s r then
      if ∃ j, OnPath hr0 hpar h (corner R d j) v then f env s P d
      else if Interior (ch 0).reg v then assign f (ch 0) (upd R hr0 hpar f env s P d h) v
      else if Interior (ch 1).reg v then assign f (ch 1) (upd R hr0 hpar f env s P d h) v
      else if Interior (ch 2).reg v then assign f (ch 2) (upd R hr0 hpar f env s P d h) v
      else env v
    else env v

/-- Subtrees with their environments. -/
inductive SubE {β : Type} (f : (V → β) → (G.Dart → F2) → (Fin 3 → List G.Dart) → G.Dart → β)
    (t : DTree G) (env : V → β) : DTree G → (V → β) → Prop
  | refl : SubE f t env t env
  | child {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
      {envN : V → β} (j : Fin 3) (h : ¬ Interior s r) :
      SubE f t env (.node s P d ch) envN → SubE f t env (ch j) (upd R hr0 hpar f envN s P d h)

end DTree

variable (d_out : G.Dart) (hdeg : ∀ v : V, ∃ e : G.Dart, e.fst = v) (hG : G.Connected)
  {β : Type} (f : (V → β) → (G.Dart → F2) → (Fin 3 → List G.Dart) → G.Dart → β)

include hdeg in
/-- Children of a node are disjoint. -/
theorem child_disj {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (g : Good R hr0 hpar d_out (.node s P d ch)) (u : V) :
    (¬ (Interior (ch 0).reg u ∧ Interior (ch 1).reg u)) ∧
    (¬ (Interior (ch 0).reg u ∧ Interior (ch 2).reg u)) ∧
    ¬ (Interior (ch 1).reg u ∧ Interior (ch 2).reg u) := by
  obtain ⟨-, -, ⟨hrs, step⟩, -⟩ := g
  obtain ⟨A, B', C, hA, hB, hC, eR, iA, iB, iC, -, hd, tri, d12, d23, d13, X, Y, T₀, LX, L₃, LY, L₂, L₀,
    L₁, -, sp₃, sp₂, sp₁, -, -⟩ := step
  obtain ⟨hX, h₃, -, dis₃, sX, s₃, -⟩ := sp₃
  obtain ⟨hY, h₂, -, dis₂, sY, s₂, -⟩ := sp₂
  obtain ⟨hT, h₁, -, dis₁, sT, s₁, -⟩ := sp₁
  obtain ⟨e, he⟩ := hdeg u
  exact ⟨fun ⟨h0, h1⟩ => dis₃ e ⟨sY e (s₁ e (h1 e he)), h0 e he⟩,
    fun ⟨h0, h2⟩ => dis₃ e ⟨s₂ e (h2 e he), h0 e he⟩,
    fun ⟨h1, h2⟩ => dis₂ e ⟨s₁ e (h1 e he), h2 e he⟩⟩

omit [Fintype V] in
theorem assign_path {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (env : V → β) (hrs : ¬ Interior s r) {i : Fin 3} {v : V} (h : OnPath hr0 hpar hrs (corner R d i) v) :
    (DTree.node s P d ch).assign R hr0 hpar f env v = f env s P d := by
  simp only [DTree.assign, dif_pos hrs, if_pos (⟨i, h⟩ : ∃ j, OnPath hr0 hpar hrs (corner R d j) v)]

include hdeg hG in
theorem assign_child {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (g : Good R hr0 hpar d_out (.node s P d ch)) (env : V → β) (hrs : ¬ Interior s r) (j : Fin 3)
    {v : V} (hv : Interior (ch j).reg v) :
    (DTree.node s P d ch).assign R hr0 hpar f env v =
      (ch j).assign R hr0 hpar f (DTree.upd R hr0 hpar f env s P d hrs) v := by
  have hpn : ¬ ∃ i, OnPath hr0 hpar hrs (corner R d i) v := fun h =>
    path_not_child R hr0 hpar d_out hdeg hG g hrs j v h hv
  obtain ⟨d01, d02, d12⟩ := child_disj R hr0 hpar d_out hdeg g v
  fin_cases j
  · have h0 : Interior (ch 0).reg v := hv
    simp only [DTree.assign, dif_pos hrs, if_neg hpn, if_pos h0]; rfl
  · have h1 : Interior (ch 1).reg v := hv
    have h0 : ¬ Interior (ch 0).reg v := fun h0 => d01 ⟨h0, h1⟩
    simp only [DTree.assign, dif_pos hrs, if_neg hpn, if_neg h0, if_pos h1]; rfl
  · have h2 : Interior (ch 2).reg v := hv
    have h0 : ¬ Interior (ch 0).reg v := fun h0 => d02 ⟨h0, h2⟩
    have h1 : ¬ Interior (ch 1).reg v := fun h1 => d12 ⟨h1, h2⟩
    simp only [DTree.assign, dif_pos hrs, if_neg hpn, if_neg h0, if_neg h1, if_pos h2]; rfl

/-- Outside the region of a good tree the assignment is the environment. -/
theorem assign_out {t : DTree G} (g : Good R hr0 hpar d_out t) (env : V → β) {v : V}
    (hv : ¬ Interior t.reg v) : t.assign R hr0 hpar f env v = env v := by
  cases t with
  | leaf s P => rfl
  | node s P d ch =>
    obtain ⟨hrs, -⟩ := g.2.2.1
    have hv' : ¬ Interior s v := hv
    have hpn : ¬ ∃ i, OnPath hr0 hpar hrs (corner R d i) v := fun ⟨i, h⟩ =>
      hv' (onPath_interior hr0 hpar hrs h)
    have nc : ∀ j, ¬ Interior (ch j).reg v := fun j h =>
      hv' fun e he => child_reg_sub R hr0 hpar d_out g j e (h e he)
    simp only [DTree.assign, dif_pos hrs, if_neg hpn, if_neg (nc 0), if_neg (nc 1), if_neg (nc 2)]

omit [Fintype V] in
theorem subE_sub {t N : DTree G} {env envN : V → β} (h : t.SubE R hr0 hpar f env N envN) : t.Sub N := by
  induction h with
  | refl => exact .refl
  | child j _ _ ih => exact .child j ih

theorem subE_of_sub {t N : DTree G} (g : Good R hr0 hpar d_out t) (env : V → β) (h : t.Sub N) :
    ∃ envN, t.SubE R hr0 hpar f env N envN := by
  induction h with
  | refl => exact ⟨env, .refl⟩
  | @child s P d ch j h ih =>
    obtain ⟨envN, hN⟩ := ih
    obtain ⟨hrs, -⟩ := (good_sub R hr0 hpar d_out g h).2.2.1
    exact ⟨_, .child j hrs hN⟩

include hdeg hG in
/-- The value of an interior vertex is computed in any subtree containing it. -/
theorem assign_subE {t N : DTree G} (g : Good R hr0 hpar d_out t) {env envN : V → β}
    (h : t.SubE R hr0 hpar f env N envN) {v : V} (hv : Interior N.reg v) :
    t.assign R hr0 hpar f env v = N.assign R hr0 hpar f envN v := by
  induction h with
  | refl => rfl
  | @child s P d ch envN j hrs h ih =>
    have gn := good_sub R hr0 hpar d_out g (subE_sub R hr0 hpar f h)
    have hv' : Interior (DTree.node s P d ch).reg v :=
      fun e he => child_reg_sub R hr0 hpar d_out gn j e (hv e he)
    rw [ih hv']
    exact assign_child R hr0 hpar d_out hdeg hG f gn envN hrs j hv

include hG in
/-- Vertices of a boundary list of a good tree are not interior to it. -/
theorem bdry_not_int {t : DTree G} (g : Good R hr0 hpar d_out t) {x : V}
    (hx : x ∈ t.bdry.map fun e => e.fst) : ¬ Interior t.reg x := by
  have ok : RegOK R (r := r) d_out t.reg t.seg := by cases t <;> exact g.1
  obtain ⟨hs, hsL, hout, -, hcl⟩ := ok
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
  by_cases hz : listChain (t.seg 0 ++ t.seg 1 ++ t.seg 2) = 0
  · intro hi
    have kc := inv_ker_const R hG hs (LinearMap.mem_ker.mpr (by rw [hsL, hz]))
    have := kc c d_out; rw [hi c rfl, hout] at this; exact absurd this (by decide)
  · have h1 := closed_chain_one (hcl hz) hz hc
    exact not_int_of_bdry R hs (c := c) (by rw [hsL, h1]; decide)

include hdeg hG in
/-- **The environment of a subtree is the assignment on its boundary.** -/
theorem env_bdry (tri3 : ∀ e, (R.face ^ 3) e = e) {t N : DTree G} (g : Good R hr0 hpar d_out t)
    {env envN : V → β} (h : t.SubE R hr0 hpar f env N envN) {x : V}
    (hx : x ∈ N.bdry.map fun e => e.fst) : envN x = t.assign R hr0 hpar f env x := by
  induction h generalizing x with
  | refl => exact (assign_out R hr0 hpar d_out f g env (bdry_not_int R hr0 hpar d_out hG g hx)).symm
  | @child s P d ch envN j hrs h ih =>
    have gn := good_sub R hr0 hpar d_out g (subE_sub R hr0 hpar f h)
    obtain ⟨-, -, ⟨hrs', step⟩, -⟩ := gn
    obtain ⟨A, B', C, hA, hB, hC, eR, iA, iB, iC, -, -, -, -, -, -, X, Y, T₀, LX, L₃, LY, L₂, L₀,
      L₁, -, -, -, -, -, kids⟩ := step
    obtain ⟨-, -, q0, q1, q2, -⟩ := kids j
    have hx' : x ∈ ((ch j).seg 0).map (fun e => e.fst) ∨ x ∈ ((ch j).seg 1).map (fun e => e.fst) ∨
        x ∈ ((ch j).seg 2).map fun e => e.fst := by
      unfold DTree.bdry at hx; simp only [List.map_append, List.mem_append] at hx; tauto
    -- vertices in a run of the parent keep their value
    have run : ∀ {Q : List G.Dart}, (∃ Rn ∈ [A, B', C], ∀ e ∈ Q, e.fst ∈ Rn.map fun d => d.fst) →
        x ∈ Q.map (fun e => e.fst) → DTree.upd R hr0 hpar f envN s P d hrs x =
          t.assign R hr0 hpar f env x := by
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
      have hni := bdry_not_int R hr0 hpar d_out hG (good_sub R hr0 hpar d_out g (subE_sub R hr0 hpar f h)) hyb
      have hpn : ¬ ∃ i, OnPath hr0 hpar hrs (corner R d i) e.fst := fun ⟨i, hi⟩ =>
        hni (onPath_interior hr0 hpar hrs hi)
      unfold DTree.upd; rw [if_neg hpn]
      exact ih hyb
    rcases hx' with hx'|hx'|hx'
    · exact run q0 hx'
    · exact run q1 hx'
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx'
      obtain ⟨i, hi⟩ := chord_tail_corner R hr0 hpar hrs tri3 j (q2 e he)
      have hin : Interior (DTree.node s P d ch).reg e.fst := onPath_interior hr0 hpar hrs hi
      unfold DTree.upd; rw [if_pos ⟨i, hi⟩, assign_subE R hr0 hpar d_out hdeg hG f g h hin,
        assign_path R hr0 hpar f envN hrs hi]

end Q33.PhaseC
