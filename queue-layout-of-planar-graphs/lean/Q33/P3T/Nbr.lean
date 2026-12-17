import Q33.P3T.GT

/-!
# Neighbours of the ends of a slot

In a slot with outer ends at heights `a`, `b`, the vertices adjacent to the
right end are the apex or vertices of the right subtree strictly above `b`
(and symmetrically on the left). Hence only the apex can lie below an end.
-/
namespace Q33.P3T

theorem apex_gt_right {a b : ℕ} (h : Bs a b) : b < apex (apex a b) b := by
  rcases h with rfl|h
  · unfold apex; split_ifs <;> omega
  · unfold Sp at h; unfold apex; split_ifs <;> omega

theorem apex_gt_left {a b : ℕ} (h : Bs a b) : a < apex a (apex a b) := by
  rcases h with rfl|h
  · unfold apex; split_ifs <;> omega
  · unfold Sp at h; unfold apex; split_ifs <;> omega

theorem mE_true {k : Fin 3} {pe qe x : E3} (h : mE k pe qe x = .inl true) :
    (x = .inl false ∧ pe = .inl true) ∨ (x = .inl true ∧ qe = .inl true) := by
  rcases x with (_|_)|q
  · exact .inl ⟨rfl, h⟩
  · exact .inr ⟨rfl, h⟩
  · simp [mE] at h

theorem mE_false {k : Fin 3} {pe qe x : E3} (h : mE k pe qe x = .inl false) :
    (x = .inl false ∧ pe = .inl false) ∨ (x = .inl true ∧ qe = .inl false) := by
  rcases x with (_|_)|q
  · exact .inl ⟨rfl, h⟩
  · exact .inr ⟨rfl, h⟩
  · simp [mE] at h

theorem bs_refl (a : ℕ) : Bs a a := .inl rfl

theorem bs_apex_r {a b : ℕ} (h : Bs a b) : Bs (apex a b) b := .inr (apex_bs h).2.1

theorem bs_apex_l {a b : ℕ} (h : Bs a b) : Bs a (apex a b) := .inr (apex_bs h).1

/-- Adjacency in an edge list, in either orientation. -/
def EAdj (E : List (E3 × E3)) (x y : E3) : Prop := (x, y) ∈ E ∨ (y, x) ∈ E

theorem eadj_map {g : E3 → E3} {E : List (E3 × E3)} {x y : E3} (h : EAdj (E.map (mP g)) x y) :
    ∃ x' y', EAdj E x' y' ∧ g x' = x ∧ g y' = y := by
  rcases h with h|h
  · obtain ⟨⟨u, v⟩, hm, he⟩ := List.mem_map.mp h
    simp only [mP, Prod.mk.injEq] at he
    exact ⟨u, v, .inl hm, he.1, he.2⟩
  · obtain ⟨⟨u, v⟩, hm, he⟩ := List.mem_map.mp h
    simp only [mP, Prod.mk.injEq] at he
    exact ⟨v, u, .inr hm, he.2, he.1⟩

theorem eadj_append {E F : List (E3 × E3)} {x y : E3} (h : EAdj (E ++ F) x y) : EAdj E x y ∨ EAdj F x y := by
  rcases h with h|h <;> rcases List.mem_append.mp h with h'|h'
  · exact .inl (.inl h')
  · exact .inr (.inl h')
  · exact .inl (.inr h')
  · exact .inr (.inr h')

theorem mE_inr' {k : Fin 3} {pe qe x : E3} {q : List (Fin 3)} (h : mE k pe qe x = .inr q) :
    (x = .inl false ∧ pe = .inr q) ∨ (x = .inl true ∧ qe = .inr q) ∨ ∃ q', x = .inr q' ∧ q = k :: q' := by
  rcases x with (_|_)|q'
  · exact .inl ⟨rfl, h⟩
  · exact .inr (.inl ⟨rfl, h⟩)
  · simp only [mE, Sum.inr.injEq] at h; exact .inr (.inr ⟨q', rfl, h.symm⟩)

namespace GT

/-- **Neighbours of the ends.** -/
theorem nbr : ∀ (t : GT) (a b : ℕ), Bs a b →
    (∀ q, EAdj t.edges (.inr q) (.inl true) →
      (q = [] ∧ t.hgt a b [] = apex a b) ∨ (∃ q', q = 2 :: q' ∧ b < t.hgt a b q)) ∧
    (∀ q, EAdj t.edges (.inr q) (.inl false) →
      (q = [] ∧ t.hgt a b [] = apex a b) ∨ (∃ q', q = 0 :: q' ∧ a < t.hgt a b q)) := by
  intro t
  induction t with
  | leaf => intro a b _; refine ⟨fun q h => ?_, fun q h => ?_⟩ <;> rcases h with h|h <;> simp [edges] at h
  | split two l r ihl ihr =>
    intro a b hab
    obtain ⟨lR, lL⟩ := ihl a a (bs_refl a)
    obtain ⟨rR, rL⟩ := ihr b b (bs_refl b)
    have gb : ∀ q', ((q' = [] ∧ r.hgt b b [] = apex b b) ∨ (∃ q'', q' = 2 :: q'' ∧ b < r.hgt b b q')) ∨
        ((q' = [] ∧ r.hgt b b [] = apex b b) ∨ (∃ q'', q' = 0 :: q'' ∧ b < r.hgt b b q')) → b < r.hgt b b q' := by
      intro q' h
      rcases h with (⟨rfl, e⟩|⟨_, _, h⟩)|(⟨rfl, e⟩|⟨_, _, h⟩)
      · rw [e]; unfold apex; split_ifs <;> omega
      · exact h
      · rw [e]; unfold apex; split_ifs <;> omega
      · exact h
    have ga : ∀ q', ((q' = [] ∧ l.hgt a a [] = apex a a) ∨ (∃ q'', q' = 2 :: q'' ∧ a < l.hgt a a q')) ∨
        ((q' = [] ∧ l.hgt a a [] = apex a a) ∨ (∃ q'', q' = 0 :: q'' ∧ a < l.hgt a a q')) → a < l.hgt a a q' := by
      intro q' h
      rcases h with (⟨rfl, e⟩|⟨_, _, h⟩)|(⟨rfl, e⟩|⟨_, _, h⟩)
      · rw [e]; unfold apex; split_ifs <;> omega
      · exact h
      · rw [e]; unfold apex; split_ifs <;> omega
      · exact h
    constructor
    · intro q h
      rcases eadj_append h with h|h
      · exfalso
        obtain ⟨x', y', -, -, ey⟩ := eadj_map h
        rcases mE_true ey with ⟨-, h⟩|⟨-, h⟩ <;> cases h
      · obtain ⟨x', y', hxy, ex, ey⟩ := eadj_map h
        rcases mE_inr' ex with ⟨-, h⟩|⟨-, h⟩|⟨q', rfl, rfl⟩
        · cases h
        · cases h
        · right; refine ⟨q', rfl, ?_⟩
          show b < r.hgt b b q'
          apply gb
          rcases mE_true ey with ⟨rfl, -⟩|⟨rfl, -⟩
          · exact .inr (rL q' hxy)
          · exact .inl (rR q' hxy)
    · intro q h
      rcases eadj_append h with h|h
      · obtain ⟨x', y', hxy, ex, ey⟩ := eadj_map h
        rcases mE_inr' ex with ⟨-, h⟩|⟨-, h⟩|⟨q', rfl, rfl⟩
        · cases h
        · cases h
        · right; refine ⟨q', rfl, ?_⟩
          show a < l.hgt a a q'
          apply ga
          rcases mE_false ey with ⟨rfl, -⟩|⟨rfl, -⟩
          · exact .inr (lL q' hxy)
          · exact .inl (lR q' hxy)
      · exfalso
        obtain ⟨x', y', -, -, ey⟩ := eadj_map h
        rcases mE_false ey with ⟨-, h⟩|⟨-, h⟩ <;> cases h
  | node two lτ rτ l t r ihl iht ihr =>
    intro a b hab
    have hR : Bs (if rτ then apex a b else b) b := by split_ifs; exact bs_apex_r hab; exact bs_refl b
    have hL : Bs a (if lτ then apex a b else a) := by split_ifs; exact bs_apex_l hab; exact bs_refl a
    obtain ⟨rR, rL⟩ := ihr _ b hR
    obtain ⟨lR, lL⟩ := ihl a _ hL
    have gR : b < apex (if rτ then apex a b else b) b := by
      split_ifs; exact apex_gt_right hab; unfold apex; split_ifs <;> omega
    have gL : a < apex a (if lτ then apex a b else a) := by
      split_ifs; exact apex_gt_left hab; unfold apex; split_ifs <;> omega
    constructor
    · intro q h
      rcases eadj_append h with h|h
      rcases eadj_append h with h|h
      rcases eadj_append h with h|h
      · left
        rcases h with h|h <;> simp at h <;> exact ⟨h, rfl⟩
      · exfalso
        obtain ⟨x', y', -, -, ey⟩ := eadj_map h
        rcases mE_true ey with ⟨-, h⟩|⟨-, h⟩
        · cases h
        · split_ifs at h <;> cases h
      · exfalso
        obtain ⟨x', y', -, -, ey⟩ := eadj_map h
        rcases mE_true ey with ⟨-, h⟩|⟨-, h⟩ <;> cases h
      · obtain ⟨x', y', hxy, ex, ey⟩ := eadj_map h
        rcases mE_inr' ex with ⟨-, h⟩|⟨-, h⟩|⟨q', rfl, rfl⟩
        · split_ifs at h
          · cases h; exact .inl ⟨rfl, rfl⟩
        · cases h
        · right; refine ⟨q', rfl, ?_⟩
          show b < r.hgt (if rτ then apex a b else b) b q'
          rcases mE_true ey with ⟨rfl, h⟩|⟨rfl, -⟩
          · have nr : rτ = false := by cases rτ <;> simp_all
            subst nr
            simp only [Bool.false_eq_true, if_false] at rL gR ⊢
            rcases rL q' hxy with ⟨rfl, e⟩|⟨_, _, h⟩
            · rw [e]; exact gR
            · exact h
          · rcases rR q' hxy with ⟨rfl, e⟩|⟨_, _, h⟩
            · rw [e]; exact gR
            · exact h
    · intro q h
      rcases eadj_append h with h|h
      rcases eadj_append h with h|h
      rcases eadj_append h with h|h
      · left
        rcases h with h|h <;> simp at h <;> exact ⟨h, rfl⟩
      · obtain ⟨x', y', hxy, ex, ey⟩ := eadj_map h
        rcases mE_inr' ex with ⟨-, h⟩|⟨-, h⟩|⟨q', rfl, rfl⟩
        · cases h
        · split_ifs at h
          · cases h; exact .inl ⟨rfl, rfl⟩
        · right; refine ⟨q', rfl, ?_⟩
          show a < l.hgt a (if lτ then apex a b else a) q'
          rcases mE_false ey with ⟨rfl, -⟩|⟨rfl, h⟩
          · rcases lL q' hxy with ⟨rfl, e⟩|⟨_, _, h⟩
            · rw [e]; exact gL
            · exact h
          · have nl : lτ = false := by cases lτ <;> simp_all
            subst nl
            simp only [Bool.false_eq_true, if_false] at lR gL ⊢
            rcases lR q' hxy with ⟨rfl, e⟩|⟨_, _, h⟩
            · rw [e]; exact gL
            · exact h
      · exfalso
        obtain ⟨x', y', -, -, ey⟩ := eadj_map h
        rcases mE_false ey with ⟨-, h⟩|⟨-, h⟩ <;> cases h
      · exfalso
        obtain ⟨x', y', -, -, ey⟩ := eadj_map h
        rcases mE_false ey with ⟨-, h⟩|⟨-, h⟩
        · split_ifs at h <;> cases h
        · cases h

end GT
end Q33.P3T
