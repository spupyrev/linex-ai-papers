import Mathlib.Tactic.Linarith

/-!
# Cyclic arcs of rotation positions

The rotation at a vertex is numbered `0, …, n-1` along a traversal.
A set of positions is a *cyclic arc* if it is an interval `[a,b]` or the
complement of an open interval, `[0,a] ∪ [b,n)`. Ports are cyclic arcs
(`lem:new-structure`(ii)). The lemmas below are the order facts used in
`sec:new-path-reordering` and the proof of `lem:new-admissible-ports`.
-/
namespace Q33.PhaseB

/-- `S` is a cyclic arc of the positions `0, …, n-1`. -/
def CycArc (S : ℕ → Prop) (n : ℕ) : Prop :=
  ∃ a b, (∀ k < n, (S k ↔ a ≤ k ∧ k ≤ b)) ∨ (∀ k < n, (S k ↔ k ≤ a ∨ b ≤ k))

variable {S : ℕ → Prop} {n : ℕ}

/-- An arc meeting both sides of the cut at `len` contains one of the two
junctions `{len-1, len}` or `{n-1, 0}`. -/
theorem CycArc.junction (h : CycArc S n) {x y len : ℕ} (hx : S x) (hy : S y)
    (xl : x < len) (ly : len ≤ y) (yn : y < n) :
    (S (len - 1) ∧ S len) ∨ (S 0 ∧ S (n - 1)) := by
  obtain ⟨a, b, h|h⟩ := h
  · rw [h x (by omega)] at hx; rw [h y yn] at hy
    rw [h (len - 1) (by omega), h len (by omega), h 0 (by omega), h (n-1) (by omega)]
    omega
  · rw [h x (by omega)] at hx; rw [h y yn] at hy
    rw [h (len - 1) (by omega), h len (by omega), h 0 (by omega), h (n-1) (by omega)]
    omega

/-- Arc reasoning for `β` before `γ`: if `a₀ < b₀` lie in different arcs
and `b₀ < g < b` with `b₀, b ∈ S` and `g ∉ S`, then `a₀ ∈ S`. -/
theorem CycArc.wrap_left (h : CycArc S n) {a₀ b₀ g b : ℕ} (h0 : S b₀) (hb : S b)
    (hg : ¬ S g) (ab : a₀ < b₀) (bg : b₀ < g) (gb : g < b) (bn : b < n) : S a₀ := by
  obtain ⟨p, q, h|h⟩ := h
  · rw [h b₀ (by omega)] at h0; rw [h b bn] at hb; rw [h g (by omega)] at hg
    omega
  · rw [h b₀ (by omega)] at h0; rw [h b bn] at hb; rw [h g (by omega)] at hg
    rw [h a₀ (by omega)]
    omega

/-- Arc reasoning for the terminal `α` run: if `a₀ < b₀ < x < g` with
`a₀, x ∈ S`, `b₀ ∉ S`, then `g ∈ S`. -/
theorem CycArc.wrap_right (h : CycArc S n) {a₀ b₀ x g : ℕ} (ha : S a₀) (hx : S x)
    (hb : ¬ S b₀) (ab : a₀ < b₀) (bx : b₀ < x) (xg : x < g) (gn : g < n) : S g := by
  obtain ⟨p, q, h|h⟩ := h
  · rw [h a₀ (by omega)] at ha; rw [h x (by omega)] at hx; rw [h b₀ (by omega)] at hb
    omega
  · rw [h a₀ (by omega)] at ha; rw [h x (by omega)] at hx; rw [h b₀ (by omega)] at hb
    rw [h g gn]
    omega

/-- An arc with a point strictly between `t₁` and `t₂` but containing
neither lies strictly between them. -/
theorem CycArc.inside (h : CycArc S n) {t₁ t₂ b : ℕ} (hb : S b) (h1 : ¬ S t₁) (h2 : ¬ S t₂)
    (tb : t₁ < b) (bt : b < t₂) (tn : t₂ < n) : ∀ k < n, S k → t₁ < k ∧ k < t₂ := by
  intro k kn hk
  obtain ⟨p, q, h|h⟩ := h
  · rw [h b (by omega)] at hb; rw [h t₁ (by omega)] at h1; rw [h t₂ tn] at h2
    rw [h k kn] at hk
    omega
  · rw [h b (by omega)] at hb; rw [h t₁ (by omega)] at h1; rw [h t₂ tn] at h2
    rw [h k kn] at hk
    omega

end Q33.PhaseB
