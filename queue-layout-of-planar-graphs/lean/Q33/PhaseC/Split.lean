import Q33.PhaseC.Jordan

/-!
# Splitting a region along a chord (`sec:tripod-decomposition`)

Let `s` be a region bounded by a simple cycle `C`, with a dart `d_out`
outside it. Split the boundary as `C = c₁ + c₂` (mod 2) into two even edge
chains, each edge of which lies on `C` or has a dart in the region. Then
`s` is the disjoint union of two regions with boundaries `c₁` and `c₂`.

This is how the recursion of the tripod decomposition cuts a region: the
new tripod is removed by successive chord cuts. Containment in `s` uses the
Jordan theorem for `C` (the outside of `s` is connected); disjointness is
parity.
-/
namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G)
  (hG : G.Connected) (euler : G.edgeFinset.card + 2 ≤ Fintype.card V + faceCount R)
include hG euler

theorem F2_add_self (a : F2) : a + a = 0 := by
  rcases F2_cases a with e|e <;> rw [e] <;> rfl

/-- A face chain with prescribed boundary, vanishing at a chosen dart. -/
theorem exists_side_at {c : G.Dart → F2} (hc : c ∈ Sym G) (hb : D1 c = 0) (d₀ : G.Dart) :
    ∃ x ∈ Inv R, D2 x = c ∧ x d₀ = 0 := by
  obtain ⟨x, hx, hxb⟩ := exists_sides hG R euler hc hb
  have hD : D2 x = c := funext hxb
  rcases F2_cases (x d₀) with e|e
  · exact ⟨x, hx, hD, e⟩
  · have h1 : D2 (fun _ : G.Dart => (1 : F2)) = 0 := by
      funext d; change (1 : F2) + 1 = 0; rfl
    refine ⟨x + fun _ => 1, (Inv R).add_mem hx (fun _ => rfl), ?_, ?_⟩
    · rw [map_add, hD, h1, add_zero]
    · change x d₀ + 1 = 0; rw [e]; rfl

/-- **Chord split.** -/
theorem chord_split {m : ℕ} (C : SimpleCycle G m) {s : G.Dart → F2} (hs : s ∈ Inv R)
    (hsC : D2 s = C.chain) {d_out : G.Dart} (hout : s d_out = 0)
    {c₁ c₂ : G.Dart → F2} (h₁ : c₁ ∈ Sym G) (h₂ : c₂ ∈ Sym G) (b₁ : D1 c₁ = 0) (b₂ : D1 c₂ = 0)
    (sum : c₁ + c₂ = C.chain)
    (inside : ∀ d, (c₁ d = 1 ∨ c₂ d = 1) → C.chain d = 1 ∨ s d = 1 ∨ s d.symm = 1) :
    ∃ x₁ ∈ Inv R, ∃ x₂ ∈ Inv R, D2 x₁ = c₁ ∧ D2 x₂ = c₂ ∧ x₁ + x₂ = s ∧
      (∀ d, ¬ (x₁ d = 1 ∧ x₂ d = 1)) ∧ (∀ d, x₁ d = 1 → s d = 1) ∧ (∀ d, x₂ d = 1 → s d = 1) := by
  obtain ⟨x₁, hx₁, d₁, o₁⟩ := exists_side_at R hG euler h₁ b₁ d_out
  obtain ⟨x₂, hx₂, d₂, o₂⟩ := exists_side_at R hG euler h₂ b₂ d_out
  -- the outside of `s` is one side of `C`
  obtain ⟨y, hy, hyb, reach⟩ := C.jordan_sides R hG euler d_out
  have sy : D2 (s + y) = 0 := by
    rw [map_add, hsC, hyb]; funext e
    simp only [Pi.add_apply, Pi.zero_apply]; exact F2_add_self R hG euler _
  have ys : ∀ d, s d = 0 → Relation.ReflTransGen (Step R C.chain) d_out d := by
    intro d hd
    rw [reach]
    have kc := inv_ker_const R hG ((Inv R).add_mem hs hy) (LinearMap.mem_ker.mpr sy) d d_out
    simp only [Pi.add_apply, hd, hout, zero_add] at kc
    exact kc
  -- each side vanishes outside `s`
  have outside : ∀ {x c : G.Dart → F2}, x ∈ Inv R → D2 x = c → x d_out = 0 →
      (∀ d, c d = 1 → C.chain d = 1 ∨ s d = 1 ∨ s d.symm = 1) → ∀ d, s d = 0 → x d = 0 := by
    intro x c hx hxc ho hc d hd
    suffices ∀ e, Relation.ReflTransGen (Step R C.chain) d_out e → s e = 0 → x e = 0 from
      this d (ys d hd) hd
    intro e re
    induction re with
    | refl => intro _; exact ho
    | @tail a b _ st ih =>
      intro hb
      rcases st with h|⟨h, hc0⟩
      · have ha : s a = 0 := by rw [← hs a, ← h]; exact hb
        rw [h, hx a, ih ha]
      · have hb' : s a.symm = 0 := h ▸ hb
        have ha : s a = 0 := by
          have := congrFun hsC a
          change s a + s a.symm = C.chain a at this
          rw [hc0, hb', add_zero] at this
          exact this
        have hca : c a = 0 := by
          rcases F2_cases (c a) with e|e
          · exact e
          · rcases hc a e with h1|h1|h1
            · rw [hc0] at h1; exact absurd h1 (by decide)
            · rw [ha] at h1; exact absurd h1 (by decide)
            · rw [hb'] at h1; exact absurd h1 (by decide)
        have := congrFun hxc a
        change x a + x a.symm = c a at this
        rw [hca, ih ha, zero_add] at this
        rw [h]; exact this
  have z₁ := outside hx₁ d₁ o₁ (fun d h => inside d (.inl h))
  have z₂ := outside hx₂ d₂ o₂ (fun d h => inside d (.inr h))
  have s3 : D2 (x₁ + x₂ + s) = 0 := by
    rw [map_add, map_add, d₁, d₂, hsC, ← sum]; funext e
    simp only [Pi.add_apply, Pi.zero_apply]
    exact (by decide : ∀ a b : F2, a + b + (a + b) = 0) _ _
  have sum' : x₁ + x₂ = s := by
    have kc := inv_ker_const R hG ((Inv R).add_mem ((Inv R).add_mem hx₁ hx₂) hs)
      (LinearMap.mem_ker.mpr s3)
    funext d
    have := kc d d_out
    simp only [Pi.add_apply, o₁, o₂, hout, add_zero] at this
    exact (by decide : ∀ a b c : F2, a + b + c = 0 → a + b = c) _ _ _ this
  have pos : ∀ {x : G.Dart → F2}, (∀ d, s d = 0 → x d = 0) → ∀ d, x d = 1 → s d = 1 := by
    intro x hz d hd
    rcases F2_cases (s d) with e|e
    · rw [hz d e] at hd; exact absurd hd (by decide)
    · exact e
  refine ⟨x₁, hx₁, x₂, hx₂, d₁, d₂, sum', ?_, pos z₁, pos z₂⟩
  rintro d ⟨e1, e2⟩
  have h1 := congrFun sum' d
  simp only [Pi.add_apply, e1, e2] at h1
  have h2 := pos z₁ d e1
  rw [← h1] at h2
  exact absurd h2 (by decide)

end Q33.PhaseC
