import Q33.P3T.GT
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The tower of general components and the binding queues

Each child component sits in an owner face of its parent. Several children
may share an owner, with ties resolved by a common priority. Vertices are ordered by component rank,
then by the track order of the augmented component (`tlt`).

`GTower.bind_queue`: for each role `r` (`0` bottom, `1` middle, `2` top), two
binding edges from the role-`r` corners of the parent owners never nest. For
the middle and top roles both owners are genuine triangles.
-/
namespace Q33.P3T

theorem tlt_irrefl (H : E3 → ℕ) (x : E3) : ¬ tlt H x x := by
  rintro (h|⟨-, h⟩)
  · exact lt_irrefl _ h
  · exact bef3_irrefl _ h

theorem tlt_asymm (H : E3 → ℕ) {x y : E3} (h : tlt H x y) : ¬ tlt H y x := by
  rintro h'
  rcases h with h|⟨h1, h2⟩ <;> rcases h' with h'|⟨h1', h2'⟩
  · omega
  · omega
  · omega
  · exact bef3_asymm _ _ h2 h2'

theorem tlt_total (H : E3 → ℕ) {x y : E3} (h : x ≠ y) : tlt H x y ∨ tlt H y x := by
  rcases lt_trichotomy (H x) (H y) with q|q|q
  · exact .inl (.inl q)
  · rcases bef3_total x y h with q'|q'
    · exact .inl (.inr ⟨q, q'⟩)
    · exact .inr (.inr ⟨q.symm, q'⟩)
  · exact .inr (.inl q)

theorem in3_trans : ∀ x y z : List (Fin 3), in3 x y → in3 y z → in3 x z
  | [], [], _, h, _ => by simp [in3] at h
  | [], _ :: _, [], h1, h2 => by simp only [in3] at h1 h2; exact absurd h2 h1
  | [], b :: q, c :: w, h1, h2 => by
    simp only [in3] at h1 h2 ⊢
    split_ifs at h2 with hbc
    · rw [← hbc]; exact h1
    · intro hc; subst hc; exact absurd h2 (by simp [Fin.lt_def])
  | _ :: _, [], [], _, h => by simp [in3] at h
  | a :: p, [], c :: w, h1, h2 => by
    simp only [in3] at h1 h2 ⊢
    subst h1
    rw [if_neg (Ne.symm h2)]
    exact Fin.pos_iff_ne_zero.mpr h2
  | a :: p, b :: q, [], h1, h2 => by
    simp only [in3] at h1 h2 ⊢
    subst h2
    split_ifs at h1 with hab
    · exact hab
    · exact absurd h1 (by simp [Fin.lt_def])
  | a :: p, b :: q, c :: w, h1, h2 => by
    simp only [in3] at h1 h2 ⊢
    by_cases hab : a = b <;> by_cases hbc : b = c
    · subst hab hbc; rw [if_pos rfl] at h1 h2 ⊢; exact in3_trans p q w h1 h2
    · subst hab; rw [if_pos rfl] at h1; rw [if_neg hbc] at h2 ⊢; exact h2
    · subst hbc; rw [if_neg hab] at h1 ⊢; rw [if_pos rfl] at h2; exact h1
    · rw [if_neg hab] at h1; rw [if_neg hbc] at h2
      rw [if_neg (fun e => by subst e; exact absurd (lt_trans h1 h2) (lt_irrefl _))]
      exact lt_trans h1 h2

theorem bef3_trans : ∀ x y z : E3, bef3 x y → bef3 y z → bef3 x z
  | .inl false, .inl false, _, h, _ => by simp [bef3] at h
  | .inl false, .inl true, _, _, h => by simp [bef3] at h
  | .inl false, .inr _, .inl false, _, h => by simp [bef3] at h
  | .inl false, .inr _, .inl true, _, _ => by simp [bef3]
  | .inl false, .inr _, .inr _, _, _ => by simp [bef3]
  | .inl true, _, _, h, _ => by simp [bef3] at h
  | .inr _, .inl false, _, h, _ => by simp [bef3] at h
  | .inr _, .inl true, _, _, h => by simp [bef3] at h
  | .inr _, .inr _, .inl false, _, h => by simp [bef3] at h
  | .inr _, .inr _, .inl true, _, _ => by simp [bef3]
  | .inr p, .inr q, .inr w, h1, h2 => by simp only [bef3] at h1 h2 ⊢; exact in3_trans p q w h1 h2

theorem tlt_trans (H : E3 → ℕ) {x y z : E3} (h1 : tlt H x y) (h2 : tlt H y z) : tlt H x z := by
  rcases h1 with h1|⟨e1, h1⟩ <;> rcases h2 with h2|⟨e2, h2⟩
  · exact .inl (lt_trans h1 h2)
  · exact .inl (by omega)
  · exact .inl (by omega)
  · exact .inr ⟨e1.trans e2, bef3_trans _ _ _ h1 h2⟩

/-- The corner of a face for a role: `0` bottom, `1` middle, `2` top. -/
def corner3 (f : E3 × E3 × E3) : Fin 3 → E3
  | 0 => f.1
  | 1 => f.2.1
  | 2 => f.2.2

/-- A tower of general components. -/
structure GTower where
  K : Type
  C : K → GC
  lev : K → ℕ
  par : K → Option (K × ((E3 × E3 × E3) × Bool))
  par_lev : ∀ k k' f, par k = some (k', f) → lev k = lev k' + 1
  par_face : ∀ k k' f, par k = some (k', f) → f.2 = true →
    Tri3 (C k').aug.H f.1 ∧ Sides (C k').aug.edges f.1
  rank : K → ℕ
  rank_inj : ∀ k k', rank k = rank k' → k = k'
  rank_lev : ∀ k k', lev k < lev k' → rank k < rank k'
  rank_bfs : ∀ k₁ k₂ k₁' k₂' f₁ f₂, par k₁ = some (k₁', f₁) → par k₂ = some (k₂', f₂) →
    (rank k₁' < rank k₂' ∨ (k₁' = k₂' ∧ faceLt' (tlt (C k₁').aug.H) f₁.1 f₂.1)) → rank k₁ < rank k₂

namespace GTower
variable (T : GTower)

/-- Vertices of the tower: a component and an end in its frame. -/
abbrev Vtx := T.K × E3

/-- The global order: by component rank, then the track order of the component. -/
def lt (x y : T.Vtx) : Prop := T.rank x.1 < T.rank y.1 ∨ (x.1 = y.1 ∧ tlt (T.C x.1).aug.H x.2 y.2)

/-- **The binding queues.** For a role `r`, two binding edges from the role-`r`
corners of the parent owners never nest. -/
theorem bind_queue (r : Fin 3) {k₁ k₂ k₁' k₂' : T.K} {f₁ f₂ : (E3 × E3 × E3) × Bool}
    (p₁ : T.par k₁ = some (k₁', f₁)) (p₂ : T.par k₂ = some (k₂', f₂)) (x₁ x₂ : E3)
    (gen : r ≠ 0 → f₁.2 = true ∧ f₂.2 = true) :
    ¬ (T.lt (k₁', corner3 f₁.1 r) (k₂', corner3 f₂.1 r) ∧ T.lt (k₂', corner3 f₂.1 r) (k₂, x₂) ∧
      T.lt (k₂, x₂) (k₁, x₁)) := by
  rintro ⟨h1, -, h3⟩
  have r21 : T.rank k₂ < T.rank k₁ ∨ k₂ = k₁ := by
    rcases h3 with h|⟨h, -⟩
    · exact .inl h
    · exact .inr h
  rcases r21 with r21|rfl
  · have key : ¬ (T.rank k₁' < T.rank k₂' ∨ (k₁' = k₂' ∧ faceLt' (tlt (T.C k₁').aug.H) f₁.1 f₂.1)) :=
      fun h => absurd (T.rank_bfs k₁ k₂ k₁' k₂' f₁ f₂ p₁ p₂ h) (by omega)
    push_neg at key
    rcases h1 with h|⟨rfl, h⟩
    · change T.rank k₁' < T.rank k₂' at h
      exact absurd h (by have := key.1; omega)
    · simp only at h
      by_cases e : f₁.1 = f₂.1
      · rw [e] at h; exact tlt_irrefl _ _ h
      · have nlt := key.2 rfl
        set H := (T.C k₁').aug.H
        -- totality of the lexicographic order
        have tot : faceLt' (tlt H) f₂.1 f₁.1 := by
          unfold faceLt' at nlt ⊢
          push_neg at nlt
          obtain ⟨n1, n2, n3⟩ := nlt
          by_cases e1 : f₁.1.1 = f₂.1.1
          · by_cases e2 : f₁.1.2.1 = f₂.1.2.1
            · have e3 : f₁.1.2.2 ≠ f₂.1.2.2 := fun h3 => e (Prod.ext e1 (Prod.ext e2 h3))
              rcases tlt_total H e3 with q|q
              · exact absurd q (n3 e1 e2)
              · exact .inr (.inr ⟨e1.symm, e2.symm, q⟩)
            · rcases tlt_total H e2 with q|q
              · exact absurd q (n2 e1)
              · exact .inr (.inl ⟨e1.symm, q⟩)
          · rcases tlt_total H e1 with q|q
            · exact absurd q n1
            · exact .inl q
        have mono : corner3 f₂.1 r = corner3 f₁.1 r ∨ tlt H (corner3 f₂.1 r) (corner3 f₁.1 r) := by
          by_cases r0 : r = 0
          · subst r0
            rcases tot with q|⟨q, -⟩|⟨q, -⟩
            · exact .inr q
            · exact .inl q
            · exact .inl q
          · obtain ⟨g1, g2⟩ := gen r0
            obtain ⟨m1, m2, m3⟩ := faces_mono' (T.C k₁').aug.planar (T.par_face _ _ _ p₂ g2)
              (T.par_face _ _ _ p₁ g1) tot
            fin_cases r
            · exact absurd rfl r0
            · exact m2
            · exact m3
        rcases mono with q|q
        · rw [q] at h; exact tlt_irrefl _ _ h
        · exact tlt_asymm _ q h
  · rw [p₁] at p₂
    cases p₂
    rcases h1 with h|⟨-, h⟩
    · exact lt_irrefl _ h
    · exact tlt_irrefl _ _ h

end GTower
end Q33.P3T

namespace Q33.P3T

/-- Codes of components along their parent chains. -/
def codeF {K F : Type} (par : K → Option (K × F)) (tie : K → ℕ) (fpos : K → F → ℕ) (M B : ℕ) :
    ℕ → K → ℕ
  | 0, k => tie k
  | n + 1, k => match par k with
    | none => tie k
    | some (k', f) => codeF par tie fpos M B n k' * B + (fpos k' f * M + tie k)

theorem mul_add_inj {a c x y B : ℕ} (hx : x < B) (hy : y < B) (h : a * B + x = c * B + y) :
    a = c ∧ x = y := by
  have hB : 0 < B := by omega
  have h1 : (x + a * B) / B = a := by rw [Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hx, zero_add]
  have h2 : (y + c * B) / B = c := by rw [Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hy, zero_add]
  have h3 : (x + a * B) % B = x := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
  have h4 : (y + c * B) % B = y := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]
  rw [Nat.add_comm (a * B), Nat.add_comm (c * B)] at h
  rw [h] at h1 h3
  exact ⟨h1.symm.trans h2, h3.symm.trans h4⟩

/-- **Breadth-first ranks.** For a finite tower in which exactly the components
on level `0` have no parent, there are injective ranks, increasing with the
level, and ordered by the rank of the parent, then by a position of the
parent face. For equal face positions we use the specified tie order,
as required by the common child order in `sec:new-assignment`. -/
theorem exists_rank {K F : Type} [Fintype K] (lev : K → ℕ) (par : K → Option (K × F))
    (hpl : ∀ k k' f, par k = some (k', f) → lev k = lev k' + 1)
    (hnone : ∀ k, par k = none ↔ lev k = 0)
    (flt : K → F → F → Prop) (fpos : K → F → ℕ) (FB : ℕ) (hFB : ∀ k f, fpos k f < FB)
    (tie : K → ℕ) (tie_inj : ∀ k k', tie k = tie k' → k = k')
    (hfpos : ∀ k' f₁ f₂, flt k' f₁ f₂ → fpos k' f₁ < fpos k' f₂) :
    ∃ rank : K → ℕ, (∀ k k', rank k = rank k' → k = k') ∧ (∀ k k', lev k < lev k' → rank k < rank k') ∧
      (∀ k₁ k₂ k₁' k₂' f₁ f₂, par k₁ = some (k₁', f₁) → par k₂ = some (k₂', f₂) →
        (rank k₁' < rank k₂' ∨ (k₁' = k₂' ∧ flt k₁' f₁ f₂)) → rank k₁ < rank k₂) ∧
      ∀ k₁ k₂ p f₁ f₂, par k₁ = some (p, f₁) → par k₂ = some (p, f₂) →
        fpos p f₁ = fpos p f₂ → tie k₁ < tie k₂ → rank k₁ < rank k₂ := by
  classical
  set M := Finset.univ.sup tie + 1
  have tieM : ∀ k, tie k < M := fun k =>
    Nat.lt_succ_of_le (Finset.le_sup (f := tie) (Finset.mem_univ k))
  set B := FB * M + M
  have digB : ∀ k' f k, fpos k' f * M + tie k < B := by
    intro k' f k
    have h1 := hFB k' f; have h2 := tieM k
    calc fpos k' f * M + tie k < fpos k' f * M + M := by omega
      _ = (fpos k' f + 1) * M := by ring
      _ ≤ FB * M := Nat.mul_le_mul_right _ h1
      _ ≤ B := by omega
  let code : K → ℕ := fun k => codeF par tie fpos M B (lev k) k
  have code_par : ∀ k k' f, par k = some (k', f) → code k = code k' * B + (fpos k' f * M + tie k) := by
    intro k k' f hk
    have hl := hpl k k' f hk
    show codeF par tie fpos M B (lev k) k = codeF par tie fpos M B (lev k') k' * B + _
    rw [hl]; simp only [codeF, hk]
  have code_zero : ∀ k, lev k = 0 → code k = tie k := by
    intro k hk; show codeF par tie fpos M B (lev k) k = _; rw [hk]; rfl
  -- comparison of codes on one level
  have code_lt : ∀ k₁ k₂ k₁' k₂' f₁ f₂, par k₁ = some (k₁', f₁) → par k₂ = some (k₂', f₂) →
      (code k₁' < code k₂' ∨ (k₁' = k₂' ∧ fpos k₁' f₁ < fpos k₁' f₂)) → code k₁ < code k₂ := by
    intro k₁ k₂ k₁' k₂' f₁ f₂ h₁ h₂ h
    rw [code_par _ _ _ h₁, code_par _ _ _ h₂]
    have d₁ := digB k₁' f₁ k₁; have d₂ := digB k₂' f₂ k₂
    rcases h with h|⟨rfl, h⟩
    · have : (code k₁' + 1) * B ≤ code k₂' * B := Nat.mul_le_mul_right _ h
      nlinarith
    · have t₁ := tieM k₁
      have : fpos k₁' f₁ * M + tie k₁ < fpos k₁' f₂ * M + tie k₂ := by
        have : (fpos k₁' f₁ + 1) * M ≤ fpos k₁' f₂ * M := Nat.mul_le_mul_right _ h
        nlinarith
      omega
  -- injectivity of levels and codes
  have key_inj : ∀ k k', lev k = lev k' → code k = code k' → k = k' := by
    intro k k'
    induction h : lev k generalizing k k' with
    | zero =>
      intro hl hc
      rw [code_zero k h, code_zero k' hl.symm] at hc
      exact tie_inj k k' hc
    | succ n ih =>
      intro hl hc
      obtain ⟨⟨k₁, f₁⟩, h₁⟩ : ∃ x, par k = some x := by
        cases e : par k with
        | none => exact absurd ((hnone k).mp e) (by omega)
        | some x => exact ⟨x, rfl⟩
      obtain ⟨⟨k₂, f₂⟩, h₂⟩ : ∃ x, par k' = some x := by
        cases e : par k' with
        | none => exact absurd ((hnone k').mp e) (by omega)
        | some x => exact ⟨x, rfl⟩
      rw [code_par _ _ _ h₁, code_par _ _ _ h₂] at hc
      have d₁ := digB k₁ f₁ k; have d₂ := digB k₂ f₂ k'
      obtain ⟨e1, e2⟩ := mul_add_inj d₁ d₂ hc
      have t1 := tieM k; have t2 := tieM k'
      have et : tie k = tie k' := (mul_add_inj t1 t2 e2).2
      exact tie_inj k k' et
  -- ranks
  let key : K → ℕ ×ₗ ℕ := fun k => toLex (lev k, code k)
  have key_inj' : ∀ k k', key k = key k' → k = k' := by
    intro k k' h
    simp only [key, toLex_inj, Prod.mk.injEq] at h
    exact key_inj k k' h.1 h.2
  let rank : K → ℕ := fun k => (Finset.univ.filter fun k' => key k' < key k).card
  have rank_lt : ∀ k k', key k < key k' → rank k < rank k' := by
    intro k k' h
    apply Finset.card_lt_card
    refine ⟨fun x hx => ?_, fun hs => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact lt_trans hx h
    · have : k ∈ Finset.univ.filter fun k'' => key k'' < key k' := by simp [h]
      have := hs this
      simp at this
  have rank_iff : ∀ k k', rank k < rank k' → key k < key k' := by
    intro k k' h
    rcases lt_trichotomy (key k) (key k') with q|q|q
    · exact q
    · rw [key_inj' k k' q] at h; exact absurd h (lt_irrefl _)
    · exact absurd (rank_lt k' k q) (by omega)
  refine ⟨rank, fun k k' h => ?_, fun k k' h => rank_lt _ _ ?_, ?_, ?_⟩
  · rcases lt_trichotomy (key k) (key k') with q|q|q
    · exact absurd (rank_lt _ _ q) (by omega)
    · exact key_inj' _ _ q
    · exact absurd (rank_lt _ _ q) (by omega)
  · exact Prod.Lex.left _ _ h
  · intro k₁ k₂ k₁' k₂' f₁ f₂ h₁ h₂ h
    have l₁ := hpl _ _ _ h₁; have l₂ := hpl _ _ _ h₂
    apply rank_lt
    rcases h with h|⟨rfl, h⟩
    · have hk := rank_iff _ _ h
      simp only [key, Prod.Lex.lt_iff, ofLex_toLex] at hk
      rcases hk with hk|⟨hl, hc⟩
      · exact Prod.Lex.left _ _ (by omega)
      · have : lev k₁ = lev k₂ := by omega
        simp only [key]; rw [Prod.Lex.lt_iff]
        exact .inr ⟨this, code_lt _ _ _ _ _ _ h₁ h₂ (.inl hc)⟩
    · have : lev k₁ = lev k₂ := by omega
      simp only [key]; rw [Prod.Lex.lt_iff]
      exact .inr ⟨this, code_lt _ _ _ _ _ _ h₁ h₂ (.inr ⟨rfl, hfpos _ _ _ h⟩)⟩
  · intro x y p f g hx hy e lt
    apply rank_lt
    simp only [key, Prod.Lex.lt_iff, ofLex_toLex]
    right
    refine ⟨(hpl _ _ _ hx).trans (hpl _ _ _ hy).symm, ?_⟩
    rw [code_par _ _ _ hx, code_par _ _ _ hy, e]
    omega

end Q33.P3T
