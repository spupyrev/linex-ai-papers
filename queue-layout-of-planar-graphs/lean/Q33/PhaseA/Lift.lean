import Q33.PhaseA.Expand
import Mathlib.Data.Prod.Lex

/-!
# Phase A, step 2: lifting to the original vertices (`sec:new-compatibility`)

The vertices of `G` are ordered by layer, then by tripod, then by port
(the key `(layer v, xpos v)` in lexicographic order). Since a vertical path
meets each layer at most once (`Data.sep`), the key is injective and gives a
linear order. A tripod may have fewer than three vertices in a layer.

| edges | assignment | queues |
|---|---|---:|
| between tripods | family `Q`, its colour `c`, direction `d` | 30 |
| within a tripod and layer | blocks have at most three vertices | 1 |
| within a tripod across layers | no 3-rainbow, two-queue lemma | 2 |

The direction `d` is `0` within a layer and otherwise `1` or `2` depending on
whether the edge goes forward or backward in the port order, read from its
lower-layer endpoint.
-/
namespace Q33.PhaseA
open QueueProof Five

variable {V : Type} {G : SimpleGraph V} (D : Data G)

/-- Sort key of the final order: layer, then tripod, then port. -/
def Data.key (v : V) : ℕ ×ₗ ℕ := toLex (D.layer v, D.xpos v)

theorem Data.key_inj : Function.Injective D.key := by
  intro u v h
  simp only [Data.key, toLex_inj, Prod.mk.injEq] at h
  obtain ⟨l, x⟩ := h
  have := D.port_lt u; have := D.port_lt v
  unfold Data.xpos at x
  have t : D.tri u = D.tri v := D.pos_inj (by omega)
  exact D.sep u v t (Fin.ext (by omega)) l

/-- The final vertex order of `G`. -/
def Data.ord : LinearOrder V := LinearOrder.lift' D.key D.key_inj

theorem Data.lt_iff {a b : V} :
    D.ord.lt a b ↔ D.layer a < D.layer b ∨ (D.layer a = D.layer b ∧ D.xpos a < D.xpos b) :=
  Prod.Lex.lt_iff

/-- Edges inside one tripod joining two layers. -/
def Data.Cross : SimpleGraph V where
  Adj u v := G.Adj u v ∧ D.tri u = D.tri v ∧ D.layer u ≠ D.layer v
  symm := fun _ _ ⟨e,t,l⟩ => ⟨e.symm,t.symm,Ne.symm l⟩
  loopless := fun _ ⟨e,_,_⟩ => G.loopless _ e

/-- The cross-layer intra-tripod edges have no 3-rainbow. A 3-rainbow lies in
one tripod and two consecutive layers; its outermost and innermost edges join
the first and third vertical paths in opposite directions (`Data.noncross`). -/
theorem Data.crossNoThree : ¬ @Has V D.Cross D.ord.lt 3 := by
  letI := D.ord
  rintro ⟨x, y, adj, nest⟩
  obtain ⟨i, j, k, h1, h2, h3, h4, h5⟩ := ordered3 (fun i => (adj i).2) nest
  obtain ⟨⟨e₁,t₁,l₁⟩,o₁⟩ := adj i
  obtain ⟨⟨e₂,t₂,l₂⟩,o₂⟩ := adj j
  obtain ⟨⟨e₃,t₃,l₃⟩,o₃⟩ := adj k
  have r₁ := D.layer_adj _ _ e₁; have s₁ := D.layer_adj _ _ e₁.symm
  have r₂ := D.layer_adj _ _ e₂; have s₂ := D.layer_adj _ _ e₂.symm
  have r₃ := D.layer_adj _ _ e₃; have s₃ := D.layer_adj _ _ e₃.symm
  rw [D.lt_iff] at h1 h2 h3 h4 h5 o₁ o₂ o₃
  have u₁ := congrArg D.pos t₁; have u₂ := congrArg D.pos t₂; have u₃ := congrArg D.pos t₃
  unfold Data.xpos at h1 h2 h3 h4 h5 o₁ o₂ o₃
  have := D.port_lt (x i); have := D.port_lt (x j); have := D.port_lt (x k)
  have := D.port_lt (y i); have := D.port_lt (y j); have := D.port_lt (y k)
  have P12 : D.pos (D.tri (x i)) = D.pos (D.tri (x j)) := by omega
  have P13 : D.pos (D.tri (x i)) = D.pos (D.tri (x k)) := by omega
  exact D.noncross (x i) (y i) (x k) (y k) e₁ e₃ t₁.symm (D.pos_inj P13.symm)
    (D.pos_inj (by omega)) (by omega) (by omega) (by omega)
    (Fin.ext (by show (D.port (x i)).val = 0; omega))
    (Fin.ext (by show (D.port (y i)).val = 2; omega))
    (Fin.ext (by show (D.port (x k)).val = 2; omega))
    (Fin.ext (by show (D.port (y k)).val = 0; omega))

/-- Two queues for the cross-layer intra-tripod edges (first lemma, `k = 2`). -/
noncomputable def Data.crossQueues : QueueLayout D.Cross 2 :=
  letI := D.ord
  Q33.twoQueues D.crossNoThree

theorem Data.crossQueues_ord : D.crossQueues.ord = D.ord := rfl

/-- The direction of an edge between tripods: `0` within a layer, `1`
forward and `2` backward in the port order from the lower layer. -/
def Data.dir (u v : V) : ℕ :=
  if D.layer u = D.layer v then 0
  else if D.layer u < D.layer v then (if D.xpos u < D.xpos v then 1 else 2)
  else (if D.xpos v < D.xpos u then 1 else 2)

theorem Data.dir_symm (u v : V) : D.dir v u = D.dir u v := by
  unfold Data.dir
  by_cases h : D.layer u = D.layer v
  · simp [h]
  · have h' : D.layer v ≠ D.layer u := Ne.symm h
    rcases lt_or_gt_of_ne h with l|l
    · simp [h, h', l, not_lt.mpr l.le]
    · simp [h, h', l, not_lt.mpr l.le]

theorem Data.dir_lt (u v : V) : D.dir u v < 3 := by
  unfold Data.dir; split_ifs <;> omega

theorem Data.dir_spec (u v : V) :
    (D.layer u = D.layer v ∧ D.dir u v = 0) ∨
    (D.layer u < D.layer v ∧ D.xpos u < D.xpos v ∧ D.dir u v = 1) ∨
    (D.layer u < D.layer v ∧ D.xpos v ≤ D.xpos u ∧ D.dir u v = 2) ∨
    (D.layer v < D.layer u ∧ D.xpos v < D.xpos u ∧ D.dir u v = 1) ∨
    (D.layer v < D.layer u ∧ D.xpos u ≤ D.xpos v ∧ D.dir u v = 2) := by
  unfold Data.dir; split_ifs <;> omega

theorem Data.familyAdj {u v : V} (e : G.Adj u v) (n : D.tri u ≠ D.tri v) :
    (D.Family (D.cls u v e)).Adj (D.xpos u) (D.xpos v) := ⟨u,v,e,n,rfl,rfl,rfl⟩

open Classical in
/-- The colour of the expanded edge `xy` in the two-queue layout of family
`Q`. Every parallel copy of the expanded edge receives this colour. -/
noncomputable def Data.col (Q : Fin 5) (x y : ℕ) : ℕ :=
  if h : (D.Family Q).Adj x y then ((D.familyQueues Q).queue x y h).val else 0

theorem Data.col_eq {Q : Fin 5} {x y : ℕ} (h : (D.Family Q).Adj x y) :
    D.col Q x y = ((D.familyQueues Q).queue x y h).val := by
  classical
  unfold Data.col; rw [dif_pos h]

theorem Data.col_symm (Q : Fin 5) (x y : ℕ) : D.col Q y x = D.col Q x y := by
  classical
  by_cases h : (D.Family Q).Adj x y
  · rw [D.col_eq h, D.col_eq h.symm, (D.familyQueues Q).queue_symm]
  · unfold Data.col
    rw [dif_neg h, dif_neg (fun h' => h h'.symm)]

theorem Data.col_lt (Q : Fin 5) (x y : ℕ) : D.col Q x y < 2 := by
  classical
  unfold Data.col; split_ifs
  · exact Fin.isLt _
  · omega

open Classical in
/-- The colour of a cross-layer intra-tripod edge. -/
noncomputable def Data.crossCol (u v : V) : ℕ :=
  if h : D.Cross.Adj u v then (D.crossQueues.queue u v h).val else 0

theorem Data.crossCol_eq {u v : V} (h : D.Cross.Adj u v) :
    D.crossCol u v = (D.crossQueues.queue u v h).val := by
  classical
  unfold Data.crossCol; rw [dif_pos h]

theorem Data.crossCol_symm (u v : V) : D.crossCol v u = D.crossCol u v := by
  classical
  by_cases h : D.Cross.Adj u v
  · rw [D.crossCol_eq h, D.crossCol_eq h.symm, D.crossQueues.queue_symm]
  · unfold Data.crossCol
    rw [dif_neg h, dif_neg (fun h' => h h'.symm)]

theorem Data.crossCol_lt (u v : V) : D.crossCol u v < 2 := by
  classical
  unfold Data.crossCol; split_ifs
  · exact Fin.isLt _
  · omega

open Classical in
/-- The queue (as a natural number below 33) of an edge of `G`. -/
noncomputable def Data.qval (u v : V) (e : G.Adj u v) : ℕ :=
  if D.tri u ≠ D.tri v then
    10 * D.dir u v + 2 * (D.cls u v e).val + D.col (D.cls u v e) (D.xpos u) (D.xpos v)
  else if D.layer u = D.layer v then 30
  else 31 + D.crossCol u v

theorem Data.qval_lt (u v : V) (e : G.Adj u v) : D.qval u v e < 33 := by
  unfold Data.qval
  have := D.dir_lt u v
  have := (D.cls u v e).isLt
  have := D.col_lt (D.cls u v e) (D.xpos u) (D.xpos v)
  have := D.crossCol_lt u v
  split_ifs <;> omega

theorem Data.qval_symm (u v : V) (e : G.Adj u v) : D.qval v u e.symm = D.qval u v e := by
  unfold Data.qval
  rw [D.cls_symm u v e, D.dir_symm, D.col_symm, D.crossCol_symm]
  by_cases n : D.tri u = D.tri v
  · simp [n, eq_comm]
  · simp [n, Ne.symm n]

/-- Two edges of one queue never nest in the final order. -/
theorem Data.qval_no_nest (a b c d : V) (e : G.Adj a b) (f : G.Adj c d)
    (n : Nests D.ord.lt a b c d) : D.qval a b e ≠ D.qval c d f := by
  obtain ⟨n1, n2, n3⟩ := n
  have ab : D.ord.lt a b := by
    letI := D.ord
    exact lt_trans n1 (lt_trans n2 n3)
  have cd := n2
  have n1' := n1; have n2' := n2; have n3' := n3
  rw [D.lt_iff] at n1 n2 n3 ab cd
  have rab := D.layer_adj _ _ e; have sab := D.layer_adj _ _ e.symm
  have rcd := D.layer_adj _ _ f; have scd := D.layer_adj _ _ f.symm
  intro eq
  unfold Data.qval at eq
  have := D.dir_lt a b; have := D.dir_lt c d
  have q1 := (D.cls a b e).isLt; have q2 := (D.cls c d f).isLt
  have k1 := D.col_lt (D.cls a b e) (D.xpos a) (D.xpos b)
  have k2 := D.col_lt (D.cls c d f) (D.xpos c) (D.xpos d)
  have k3 := D.crossCol_lt a b; have k4 := D.crossCol_lt c d
  by_cases nab : D.tri a = D.tri b <;> by_cases ncd : D.tri c = D.tri d
  · -- both edges inside tripods
    simp only [nab, ncd, ne_eq, not_true_eq_false, if_false] at eq
    by_cases lab : D.layer a = D.layer b <;> by_cases lcd : D.layer c = D.layer d
    · -- a block of one tripod in one layer has at most three vertices
      unfold Data.xpos at n1 n2 n3
      have := D.port_lt a; have := D.port_lt b; have := D.port_lt c; have := D.port_lt d
      have := congrArg D.pos nab; have := congrArg D.pos ncd
      omega
    · rw [if_pos lab, if_neg lcd] at eq; omega
    · rw [if_neg lab, if_pos lcd] at eq; omega
    · rw [if_neg lab, if_neg lcd] at eq
      have hab : D.Cross.Adj a b := ⟨e, nab, lab⟩
      have hcd : D.Cross.Adj c d := ⟨f, ncd, lcd⟩
      rw [D.crossCol_eq hab, D.crossCol_eq hcd] at eq
      exact D.crossQueues.no_nest a b c d hab hcd ⟨n1', n2', n3'⟩ (Fin.ext (by omega))
  · simp only [nab, ncd, ne_eq, not_true_eq_false, not_false_eq_true, if_false, if_true] at eq
    split_ifs at eq <;> omega
  · simp only [nab, ncd, ne_eq, not_true_eq_false, not_false_eq_true, if_false, if_true] at eq
    split_ifs at eq <;> omega
  · -- both edges between tripods
    simp only [nab, ncd, ne_eq, not_false_eq_true, if_true] at eq
    have dd : D.dir a b = D.dir c d := by omega
    have QQ : D.cls a b e = D.cls c d f := Fin.ext (by omega)
    rw [← QQ] at eq k2
    have cc : D.col (D.cls a b e) (D.xpos a) (D.xpos b) =
        D.col (D.cls a b e) (D.xpos c) (D.xpos d) := by omega
    have fab := D.familyAdj e nab
    have fcd := D.familyAdj f ncd
    rw [← QQ] at fcd
    have xab := D.xpos_ne nab; have xcd := D.xpos_ne ncd
    have L := (D.familyQueues (D.cls a b e)).no_nest
    have s1 := D.dir_spec a b; have s2 := D.dir_spec c d
    by_cases fw : D.layer a = D.layer b ∨ D.xpos a < D.xpos b
    · rw [D.col_eq fab, D.col_eq fcd] at cc
      exact L _ _ _ _ fab fcd ⟨by omega, by omega, by omega⟩ (Fin.ext cc)
    · rw [← D.col_symm _ (D.xpos a), ← D.col_symm _ (D.xpos c),
        D.col_eq fab.symm, D.col_eq fcd.symm] at cc
      exact L _ _ _ _ fcd.symm fab.symm ⟨by omega, by omega, by omega⟩ (Fin.ext cc.symm)

/-- **Phase A checkpoint.** The data of `Data G` yields a 33-queue layout of
`G` with the order by layer, tripod and port: `3 × (5 × 2) + 1 + 2 = 33`. -/
noncomputable def Data.layout : QueueLayout G 33 where
  ord := D.ord
  queue u v e := ⟨D.qval u v e, D.qval_lt u v e⟩
  queue_symm u v e := Fin.ext (D.qval_symm u v e)
  no_nest a b c d e f n eq := D.qval_no_nest a b c d e f n (congrArg Fin.val eq)

theorem phaseA {V : Type} {G : SimpleGraph V} (D : Data G) : Nonempty (QueueLayout G 33) :=
  ⟨D.layout⟩

end Q33.PhaseA
