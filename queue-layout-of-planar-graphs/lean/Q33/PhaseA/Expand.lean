import Q33.PhaseA.Data
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort

/-!
# Phase A, step 1: expanding the quotient (`sec:new-path-reordering`,
`lem:new-path-order`)

Each tripod is replaced by the consecutive block of its ordered ports.
An initial tripod uses only one port, so its block has one occupied
position. For each of the five queues of `Ĥ`, the simple graph
`Family Q` on expanded positions joins two port positions whenever some
edge of `G` of class `Q` joins them. Parallel copies of an edge, repeated
opposite tripods and repeated child components all collapse to the same
pair of positions, while the witnessing edges of `G` are retained.

`Data.noThree` shows that no family contains a 3-rainbow and
`Data.noEleven` deduces `lem:new-path-order`. The ten queues of `Ĥ^△` are
`Data.tenQueues`.
-/
namespace Q33.PhaseA
open QueueProof Five

variable {V : Type} {G : SimpleGraph V} (D : Data G)

/-- The edges of class `Q` of the expanded quotient `Ĥ^△`, as a simple
graph on port positions. -/
def Data.Family (Q : Fin 5) : SimpleGraph ℕ where
  Adj x y := ∃ a b, ∃ e : G.Adj a b, D.tri a ≠ D.tri b ∧ D.cls a b e = Q ∧
    D.xpos a = x ∧ D.xpos b = y
  symm := fun _ _ ⟨a,b,e,n,c,hx,hy⟩ => ⟨b,a,e.symm,n.symm,D.cls_eq_symm e c,hy,hx⟩
  loopless := fun _ ⟨_,_,_,n,_,hx,hy⟩ => D.xpos_ne n (hx.trans hy.symm)

/-- The expanded quotient `Ĥ^△` (all five classes). -/
def Data.Expanded : SimpleGraph ℕ where
  Adj x y := ∃ Q, (D.Family Q).Adj x y
  symm := fun _ _ ⟨Q,h⟩ => ⟨Q,h.symm⟩
  loopless := fun _ ⟨_,h⟩ => (D.Family _).loopless _ h

/-- Three pairwise nested oriented edges in a linear order are a rainbow
in some ordering of their indices. -/
theorem ordered3 {α : Type} [LinearOrder α] {a b : Fin 3 → α} (pos : ∀ i, a i < b i)
    (h : ∀ i j, i ≠ j →
      Nests (· < ·) (a i) (b i) (a j) (b j) ∨ Nests (· < ·) (a j) (b j) (a i) (b i)) :
    ∃ i j k : Fin 3, a i < a j ∧ a j < a k ∧ a k < b k ∧ b k < b j ∧ b j < b i := by
  rcases h 0 1 (by decide) with ⟨x1,x2,x3⟩|⟨x1,x2,x3⟩ <;>
  rcases h 0 2 (by decide) with ⟨y1,y2,y3⟩|⟨y1,y2,y3⟩ <;>
  rcases h 1 2 (by decide) with ⟨z1,z2,z3⟩|⟨z1,z2,z3⟩
  · exact ⟨0,1,2,x1,z1,pos 2,z3,x3⟩
  · exact ⟨0,2,1,y1,z1,pos 1,z3,y3⟩
  · exact absurd (y1.trans (x1.trans z1)) (lt_irrefl _)
  · exact ⟨2,0,1,y1,x1,pos 1,x3,y3⟩
  · exact ⟨1,0,2,x1,y1,pos 2,y3,x3⟩
  · exact absurd (x1.trans (y1.trans z1)) (lt_irrefl _)
  · exact ⟨1,2,0,z1,y1,pos 0,y3,z3⟩
  · exact ⟨2,1,0,z1,x1,pos 0,x3,z3⟩

/-- `lem:new-structure`(iii) in use: two distinct tripods cannot be joined
by three edges using three distinct ports at both ends. -/
theorem Data.not_full {x₁ y₁ x₂ y₂ x₃ y₃ : V} (e₁ : G.Adj x₁ y₁) (e₂ : G.Adj x₂ y₂)
    (e₃ : G.Adj x₃ y₃) (hst : D.tri x₁ ≠ D.tri y₁)
    (hx₂ : D.tri x₂ = D.tri x₁) (hx₃ : D.tri x₃ = D.tri x₁)
    (hy₂ : D.tri y₂ = D.tri y₁) (hy₃ : D.tri y₃ = D.tri y₁)
    (px : (D.port x₁).val ≠ (D.port x₂).val ∧ (D.port x₁).val ≠ (D.port x₃).val ∧
      (D.port x₂).val ≠ (D.port x₃).val)
    (py : (D.port y₁).val ≠ (D.port y₂).val ∧ (D.port y₁).val ≠ (D.port y₃).val ∧
      (D.port y₂).val ≠ (D.port y₃).val) : False := by
  obtain ⟨p, h|h⟩ := D.miss _ _ hst
  · have := D.port_lt x₁; have := D.port_lt x₂; have := D.port_lt x₃; have := p.isLt
    have c : (D.port x₁).val = p.val ∨ (D.port x₂).val = p.val ∨ (D.port x₃).val = p.val := by
      omega
    rcases c with c|c|c
    · exact h _ _ e₁ rfl rfl (Fin.ext c)
    · exact h _ _ e₂ hx₂ hy₂ (Fin.ext c)
    · exact h _ _ e₃ hx₃ hy₃ (Fin.ext c)
  · have := D.port_lt y₁; have := D.port_lt y₂; have := D.port_lt y₃; have := p.isLt
    have c : (D.port y₁).val = p.val ∨ (D.port y₂).val = p.val ∨ (D.port y₃).val = p.val := by
      omega
    rcases c with c|c|c
    · exact h _ _ e₁.symm rfl rfl (Fin.ext c)
    · exact h _ _ e₂.symm hy₂ hx₂ (Fin.ext c)
    · exact h _ _ e₃.symm hy₃ hx₃ (Fin.ext c)

/-- The three edges of a rainbow share a tripod on one side. This replaces
the triangle case of `lem:new-path-order`: if the rainbow
`a₁ < a₂ < a₃ < b₃ < b₂ < b₁` has no common left tripod and no common right
tripod, two of its edges have four distinct tripods and nest in `≺_Ĥ`. -/
theorem Data.common_side {a₁ b₁ a₂ b₂ a₃ b₃ : V}
    (e₁ : G.Adj a₁ b₁) (e₂ : G.Adj a₂ b₂) (e₃ : G.Adj a₃ b₃)
    (n₁ : D.tri a₁ ≠ D.tri b₁) (n₂ : D.tri a₂ ≠ D.tri b₂) (n₃ : D.tri a₃ ≠ D.tri b₃)
    (c₂ : D.cls a₂ b₂ e₂ = D.cls a₁ b₁ e₁) (c₃ : D.cls a₃ b₃ e₃ = D.cls a₁ b₁ e₁)
    (h : D.xpos a₁ < D.xpos a₂ ∧ D.xpos a₂ < D.xpos a₃ ∧ D.xpos a₃ < D.xpos b₃ ∧
      D.xpos b₃ < D.xpos b₂ ∧ D.xpos b₂ < D.xpos b₁) :
    (D.pos (D.tri a₁) = D.pos (D.tri a₂) ∧ D.pos (D.tri a₂) = D.pos (D.tri a₃)) ∨
    (D.pos (D.tri b₁) = D.pos (D.tri b₂) ∧ D.pos (D.tri b₂) = D.pos (D.tri b₃)) := by
  have q12 := D.queue a₁ b₁ a₂ b₂ e₁ e₂ n₁ n₂ c₂.symm
  have q23 := D.queue a₂ b₂ a₃ b₃ e₂ e₃ n₂ n₃ (c₂.trans c₃.symm)
  have q13 := D.queue a₁ b₁ a₃ b₃ e₁ e₃ n₁ n₃ c₃.symm
  have m₁ := D.pos_ne n₁; have m₂ := D.pos_ne n₂; have m₃ := D.pos_ne n₃
  simp only [Data.xpos] at h
  have := D.port_lt a₁; have := D.port_lt a₂; have := D.port_lt a₃
  have := D.port_lt b₁; have := D.port_lt b₂; have := D.port_lt b₃
  omega

/-- **Core of `lem:new-path-order`.** Three edges of one queue of `Ĥ`
between distinct tripods never form a 3-rainbow in the port order. -/
theorem Data.core {a₁ b₁ a₂ b₂ a₃ b₃ : V}
    (e₁ : G.Adj a₁ b₁) (e₂ : G.Adj a₂ b₂) (e₃ : G.Adj a₃ b₃)
    (n₁ : D.tri a₁ ≠ D.tri b₁) (n₂ : D.tri a₂ ≠ D.tri b₂) (n₃ : D.tri a₃ ≠ D.tri b₃)
    (c₂ : D.cls a₂ b₂ e₂ = D.cls a₁ b₁ e₁) (c₃ : D.cls a₃ b₃ e₃ = D.cls a₁ b₁ e₁)
    (h : D.xpos a₁ < D.xpos a₂ ∧ D.xpos a₂ < D.xpos a₃ ∧ D.xpos a₃ < D.xpos b₃ ∧
      D.xpos b₃ < D.xpos b₂ ∧ D.xpos b₂ < D.xpos b₁) : False := by
  have side := D.common_side e₁ e₂ e₃ n₁ n₂ n₃ c₂ c₃ h
  have m₁ := D.pos_ne n₁; have m₂ := D.pos_ne n₂; have m₃ := D.pos_ne n₃
  have h' := h
  simp only [Data.xpos] at h'
  have := D.port_lt a₁; have := D.port_lt a₂; have := D.port_lt a₃
  have := D.port_lt b₁; have := D.port_lt b₂; have := D.port_lt b₃
  rcases side with ⟨A12,A23⟩|⟨B12,B23⟩
  · -- common left tripod `u`: ports `β,α,γ` are `a₁,a₂,a₃`
    have t2 := D.tri_of_pos A12.symm
    have t3 := D.tri_of_pos (A12.trans A23).symm
    have p0 : D.port a₁ = 0 := Fin.ext (by show (D.port a₁).val = 0; omega)
    have p1 : D.port a₂ = 1 := Fin.ext (by show (D.port a₂).val = 1; omega)
    have p2 : D.port a₃ = 2 := Fin.ext (by show (D.port a₃).val = 2; omega)
    have nb2 : D.tri b₂ ≠ D.tri a₁ := fun e => m₂ (by rw [e, A12])
    have nb3 : D.tri b₃ ≠ D.tri a₁ := fun e => m₃ (by rw [e, A12, A23])
    -- the opposite tripods of all three edges
    have allSame : D.tri b₁ = D.tri b₃ → False := by
      intro t13
      have B13 := congrArg D.pos t13
      have t12 : D.tri b₂ = D.tri b₁ := D.tri_of_pos (by omega)
      exact D.not_full e₁ e₂ e₃ n₁ t2 t3 t12 t13.symm (by omega) (by omega)
    by_cases hQ : (D.cls a₁ b₁ e₁).val < 2
    · have l := D.level_ports a₁ b₁ a₂ b₂ a₃ b₃ e₁ e₂ e₃ c₂ c₃ hQ t2 t3 p0 p1 p2
        n₁.symm nb2 nb3 (.inl (by omega))
      by_cases t13 : D.tri b₁ = D.tri b₃
      · exact allSame t13
      · have := l t13; omega
    · have hQ' : 2 ≤ (D.cls a₁ b₁ e₁).val := by omega
      have l1 := D.binding_lev a₁ b₁ e₁ n₁ hQ'
      have l2 := D.binding_lev a₂ b₂ e₂ n₂ (by rw [c₂]; exact hQ')
      have l3 := D.binding_lev a₃ b₃ e₃ n₃ (by rw [c₃]; exact hQ')
      have o1 := D.lev_le (s := D.tri a₁) (t := D.tri b₁) (by omega)
      have o2 := D.lev_le (s := D.tri a₂) (t := D.tri b₂) (by omega)
      have o3 := D.lev_le (s := D.tri a₃) (t := D.tri b₃) (by omega)
      rw [t2] at l2 o2
      rw [t3] at l3 o3
      have k := D.binding_ports a₁ b₁ a₂ b₂ a₃ b₃ e₁ e₂ e₃ c₂ c₃ hQ' t2 t3 p0 p1 p2
        (by omega) (by omega) (by omega)
      exact k ⟨D.comp_le (by omega), D.comp_le (by omega)⟩
  · -- common right tripod `w`: ports `β,α,γ` are `b₃,b₂,b₁`
    have t2 := D.tri_of_pos B12.symm
    have t3 := D.tri_of_pos (B12.trans B23).symm
    have p0 : D.port b₃ = 0 := Fin.ext (by show (D.port b₃).val = 0; omega)
    have p1 : D.port b₂ = 1 := Fin.ext (by show (D.port b₂).val = 1; omega)
    have p2 : D.port b₁ = 2 := Fin.ext (by show (D.port b₁).val = 2; omega)
    have allSame : D.tri a₁ = D.tri a₂ → D.tri a₁ = D.tri a₃ → False := by
      intro t12 t13
      exact D.not_full e₁ e₂ e₃ n₁ t12.symm t13.symm t2 t3 (by
        have := congrArg D.pos t12; have := congrArg D.pos t13; omega) (by omega)
    by_cases hQ : (D.cls a₁ b₁ e₁).val < 2
    · have cs₃ := D.cls_symm a₃ b₃ e₃
      have l := D.level_ports b₃ a₃ b₂ a₂ b₁ a₁ e₃.symm e₂.symm e₁.symm
        ((D.cls_symm a₂ b₂ e₂).trans (c₂.trans (c₃.symm.trans cs₃.symm)))
        ((D.cls_symm a₁ b₁ e₁).trans (c₃.symm.trans cs₃.symm))
        (by rw [cs₃, c₃]; exact hQ)
        (by rw [t2, t3]) (by rw [t3]) p0 p1 p2
        n₃ (fun e => m₂ (by rw [e, B23]))
        (fun e => m₁ (by rw [e, B12, B23]))
        (.inr (by omega))
      by_cases t13 : D.tri a₃ = D.tri a₁
      · have A13 := congrArg D.pos t13
        exact allSame (D.tri_of_pos (by omega)) t13.symm
      · have := l t13; omega
    · have hQ' : 2 ≤ (D.cls a₁ b₁ e₁).val := by omega
      have l1 := D.binding_lev a₁ b₁ e₁ n₁ hQ'
      have l2 := D.binding_lev a₂ b₂ e₂ n₂ (by rw [c₂]; exact hQ')
      have l3 := D.binding_lev a₃ b₃ e₃ n₃ (by rw [c₃]; exact hQ')
      have o1 := D.lev_le (s := D.tri a₁) (t := D.tri b₁) (by omega)
      have o2 := D.lev_le (s := D.tri a₂) (t := D.tri b₂) (by omega)
      have o3 := D.lev_le (s := D.tri a₃) (t := D.tri b₃) (by omega)
      have r12 := D.binding_parent a₁ b₁ a₂ b₂ e₁ e₂ c₂.symm hQ' (by omega) (by omega)
        (by rw [t2])
      have r13 := D.binding_parent a₁ b₁ a₃ b₃ e₁ e₃ c₃.symm hQ' (by omega) (by omega)
        (by rw [t3])
      exact allSame r12 r13

/-- `lem:new-path-order`, per queue: the edges of `Ĥ^△` coming from one
queue of `Ĥ` contain no 3-rainbow in the port order. -/
theorem Data.noThree (Q : Fin 5) : ¬ Has (D.Family Q) (· < ·) 3 := by
  rintro ⟨x, y, adj, nest⟩
  obtain ⟨i, j, k, h1, h2, h3, h4, h5⟩ := ordered3 (fun i => (adj i).2) nest
  obtain ⟨a₁, b₁, e₁, n₁, c₁, hx₁, hy₁⟩ := (adj i).1
  obtain ⟨a₂, b₂, e₂, n₂, c₂, hx₂, hy₂⟩ := (adj j).1
  obtain ⟨a₃, b₃, e₃, n₃, c₃, hx₃, hy₃⟩ := (adj k).1
  exact D.core e₁ e₂ e₃ n₁ n₂ n₃ (c₂.trans c₁.symm) (c₃.trans c₁.symm)
    ⟨by rw [hx₁, hx₂]; exact h1, by rw [hx₂, hx₃]; exact h2, by rw [hx₃, hy₃]; exact h3,
     by rw [hy₃, hy₂]; exact h4, by rw [hy₂, hy₁]; exact h5⟩

/-- **`lem:new-path-order`.** The expanded quotient has no 11-rainbow in the
port order. -/
theorem Data.noEleven : ¬ Has D.Expanded (· < ·) 11 := by
  classical
  rintro ⟨x, y, adj, nest⟩
  choose Q hQ using fun i => (adj i).1
  obtain ⟨q, big⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (f := Q) (n := 2)
    (by simp)
  obtain ⟨t, sub, card⟩ := Finset.exists_subset_card_eq (s := Finset.univ.filter fun i => Q i = q)
    (n := 3) big
  let f := t.orderEmbOfFin card
  have mem : ∀ i, Q (f i) = q := fun i => by
    have := sub (t.orderEmbOfFin_mem card i)
    simpa using this
  apply D.noThree q
  refine ⟨x ∘ f, y ∘ f, fun i => ⟨?_, (adj (f i)).2⟩, fun i j n => nest _ _ (f.injective.ne n)⟩
  have := hQ (f i)
  rw [mem i] at this
  exact this

/-- Each family has a two-queue layout in the port order (first lemma, `k = 2`). -/
noncomputable def Data.familyQueues (Q : Fin 5) : QueueLayout (D.Family Q) 2 :=
  Q33.twoQueues (D.noThree Q)

/-- Ten queues for `Ĥ^△` in the port order. -/
noncomputable def Data.tenQueues : QueueLayout D.Expanded 10 :=
  Q33.layoutOfBounded (Q33.bounded_of_not_has D.noEleven)

end Q33.PhaseA
