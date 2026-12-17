import Mathlib.Data.List.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto

/-!
# Track layouts and ordered triangle corners (`thm:outerplane-drawing`)

The slot tree uses the height rule of DPW04, Lemma 22. A span-one base
places its apex above the higher end. A span-two base places it on the
middle track. Within a track, the order of addresses is left child,
apex, top child, right child. This file collects the order and planarity
facts used in the recursive construction in `GT`.
-/
namespace Q33.P3T

/-- Spans one or two. -/
def Sp (a b : ℕ) : Prop := a + 1 = b ∨ b + 1 = a ∨ a + 2 = b ∨ b + 2 = a

/-- Height of the apex over a base with ends at heights `a` and `b`
(span one or two). -/
def apex (a b : ℕ) : ℕ := if a + 2 = b then a + 1 else if b + 2 = a then b + 1 else max a b + 1

theorem apex_span {a b : ℕ} (h : Sp a b) :
    Sp a (apex a b) ∧ Sp (apex a b) b ∧ min a b < apex a b := by
  unfold Sp at *
  unfold apex; split_ifs <;> omega

/-- No two edges between the same two tracks cross. Edges are unordered. -/
def Planar {α : Type} (H : α → ℕ) (bef : α → α → Prop) (E : List (α × α)) : Prop :=
  ∀ e ∈ E, ∀ f ∈ E, ∀ x₁ y₁ x₂ y₂ : α, ((x₁, y₁) = e ∨ (y₁, x₁) = e) → ((x₂, y₂) = f ∨ (y₂, x₂) = f) →
    H x₁ = H x₂ → H y₁ = H y₂ → bef x₁ x₂ → bef y₂ y₁ → False

private theorem ends {α : Type} {e : α × α} {x y : α}
    (h : (x, y) = e ∨ (y, x) = e) : (x = e.1 ∨ x = e.2) ∧ (y = e.1 ∨ y = e.2) := by
  rcases h with rfl | rfl <;> simp

theorem planar_union {α : Type} {H : α → ℕ} {bef : α → α → Prop}
    (irr : ∀ x, ¬ bef x x) (asymm : ∀ x y, bef x y → ¬ bef y x)
    {E₁ E₂ : List (α × α)} (h₁ : Planar H bef E₁) (h₂ : Planar H bef E₂)
    (sep : ∀ e ∈ E₁, ∀ f ∈ E₂, ∀ v w : α, (v = e.1 ∨ v = e.2) → (w = f.1 ∨ w = f.2) →
      H v = H w → v = w ∨ bef v w) :
    Planar H bef (E₁ ++ E₂) := by
  intro e he f hf x₁ y₁ x₂ y₂ oe of hx hy b1 b2
  rcases List.mem_append.mp he with he|he <;> rcases List.mem_append.mp hf with hf|hf
  · exact h₁ e he f hf x₁ y₁ x₂ y₂ oe of hx hy b1 b2
  · rcases sep e he f hf y₁ y₂ (ends oe).2 (ends of).2 hy with q|q
    · subst q; exact irr _ b2
    · exact asymm _ _ q b2
  · rcases sep f hf e he x₂ x₁ (ends of).1 (ends oe).1 hx.symm with q|q
    · subst q; exact irr _ b1
    · exact asymm _ _ q b1
  · exact h₂ e he f hf x₁ y₁ x₂ y₂ oe of hx hy b1 b2

theorem planar_map {α β : Type} (g : α → β) {Hα : α → ℕ} {Hβ : β → ℕ}
    {befα : α → α → Prop} {befβ : β → β → Prop} (hH : ∀ x, Hβ (g x) = Hα x)
    {E : List (α × α)}
    (hb : ∀ e ∈ E, ∀ f ∈ E, ∀ x y, (x = e.1 ∨ x = e.2) → (y = f.1 ∨ y = f.2) → Hα x = Hα y →
      befβ (g x) (g y) → befα x y)
    (h : Planar Hα befα E) :
    Planar Hβ befβ (E.map fun e => (g e.1, g e.2)) := by
  intro e he f hf x₁ y₁ x₂ y₂ oe of hx hy b1 b2
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
  obtain ⟨f', hf', rfl⟩ := List.mem_map.mp hf
  -- pull the four ends back
  have pull : ∀ {e : α × α} {x y : β}, ((x, y) = (g e.1, g e.2) ∨ (y, x) = (g e.1, g e.2)) →
      ∃ x' y', x = g x' ∧ y = g y' ∧ ((x', y') = e ∨ (y', x') = e) := by
    rintro ⟨a, b⟩ x y (h|h) <;> simp only [Prod.mk.injEq] at h
    · exact ⟨a, b, h.1, h.2, .inl rfl⟩
    · exact ⟨b, a, h.2, h.1, .inr rfl⟩
  obtain ⟨x₁', y₁', rfl, rfl, oe'⟩ := pull oe
  obtain ⟨x₂', y₂', rfl, rfl, of'⟩ := pull of
  rw [hH, hH] at hx hy
  exact h e' he' f' hf' x₁' y₁' x₂' y₂' oe' of' hx hy
    (hb e' he' f' hf' _ _ (ends oe').1 (ends of').1 hx b1)
    (hb f' hf' e' he' _ _ (ends of').2 (ends oe').2 hy.symm b2)

theorem planar_mono {α : Type} {H : α → ℕ} {bef : α → α → Prop} {E E' : List (α × α)}
    (h : ∀ e ∈ E', e ∈ E ∨ e.swap ∈ E) (hE : Planar H bef E) : Planar H bef E' := by
  have conv : ∀ {e : α × α}, e ∈ E' → ∃ e₀ ∈ E, ∀ x y : α, ((x, y) = e ∨ (y, x) = e) →
      ((x, y) = e₀ ∨ (y, x) = e₀) := by
    intro e he
    rcases h e he with q|q
    · exact ⟨e, q, fun x y h => h⟩
    · refine ⟨e.swap, q, fun x y h => ?_⟩
      rcases h with rfl|rfl
      · right; rfl
      · left; rfl
  intro e he f hf x₁ y₁ x₂ y₂ oe of hx hy b1 b2
  obtain ⟨e₀, he₀, ce⟩ := conv he
  obtain ⟨f₀, hf₀, cf⟩ := conv hf
  exact hE e₀ he₀ f₀ hf₀ x₁ y₁ x₂ y₂ (ce _ _ oe) (cf _ _ of) hx hy b1 b2

/-- Uniform in-order of addresses. -/
def in3 : List (Fin 3) → List (Fin 3) → Prop
  | a :: p, b :: q => if a = b then in3 p q else a < b
  | a :: _, [] => a = 0
  | [], b :: _ => b ≠ 0
  | [], [] => False

theorem in3_irrefl : ∀ p, ¬ in3 p p
  | [] => by simp [in3]
  | a :: p => by simp only [in3, if_true]; exact in3_irrefl p

theorem in3_asymm : ∀ p q, in3 p q → ¬ in3 q p
  | [], [] => by simp [in3]
  | [], b :: _ => by simp only [in3]; intro h h'; exact h h'
  | a :: _, [] => by simp only [in3]; intro h h'; exact h' h
  | a :: p, b :: q => by
    simp only [in3]
    by_cases hab : a = b
    · subst hab; simp only [if_true]; exact in3_asymm p q
    · rw [if_neg hab, if_neg (Ne.symm hab)]; intro h h'; exact absurd (lt_trans h h') (lt_irrefl _)

/-- Ends: outer vertex `P` (`.inl false`), a second outer vertex `Q`
(`.inl true`), or an address. -/
abbrev E3 := Bool ⊕ List (Fin 3)

def bef3 : E3 → E3 → Prop
  | .inl false, .inl true => True
  | .inl false, .inr _ => True
  | .inr _, .inl true => True
  | .inr p, .inr q => in3 p q
  | _, _ => False

theorem bef3_irrefl : ∀ x, ¬ bef3 x x
  | .inl false => by simp [bef3]
  | .inl true => by simp [bef3]
  | .inr p => by simp only [bef3]; exact in3_irrefl p

theorem bef3_asymm : ∀ x y, bef3 x y → ¬ bef3 y x
  | .inl false, .inl false => by simp [bef3]
  | .inl false, .inl true => by simp [bef3]
  | .inl true, .inl false => by simp [bef3]
  | .inl true, .inl true => by simp [bef3]
  | .inl false, .inr _ => by simp [bef3]
  | .inl true, .inr _ => by simp [bef3]
  | .inr _, .inl false => by simp [bef3]
  | .inr _, .inl true => by simp [bef3]
  | .inr p, .inr q => by simp only [bef3]; exact in3_asymm p q

theorem in3_total : ∀ p q : List (Fin 3), p ≠ q → in3 p q ∨ in3 q p
  | [], [] => fun h => absurd rfl h
  | [], b :: _ => fun _ => by
    by_cases hb : b = 0
    · right; simp [in3, hb]
    · left; simp [in3, hb]
  | a :: _, [] => fun _ => by
    by_cases ha : a = 0
    · left; simp [in3, ha]
    · right; simp [in3, ha]
  | a :: p, b :: q => fun h => by
    simp only [in3]
    by_cases hab : a = b
    · subst hab; simp only [if_true]
      exact in3_total p q (fun e => h (by rw [e]))
    · rw [if_neg hab, if_neg (Ne.symm hab)]
      rcases lt_or_gt_of_ne hab with h'|h'
      · exact .inl h'
      · exact .inr h'

theorem bef3_total : ∀ x y : E3, x ≠ y → bef3 x y ∨ bef3 y x
  | .inl false, .inl false => fun h => absurd rfl h
  | .inl false, .inl true => fun _ => .inl trivial
  | .inl true, .inl false => fun _ => .inr trivial
  | .inl true, .inl true => fun h => absurd rfl h
  | .inl false, .inr _ => fun _ => .inl trivial
  | .inl true, .inr _ => fun _ => .inr trivial
  | .inr _, .inl false => fun _ => .inr trivial
  | .inr _, .inl true => fun _ => .inl trivial
  | .inr p, .inr q => fun h => in3_total p q (fun e => h (by rw [e]))

/-- A triangle on three consecutive tracks, listed bottom, middle, top. -/
def Tri3 {α : Type} (H : α → ℕ) (f : α × α × α) : Prop :=
  H f.1 + 1 = H f.2.1 ∧ H f.2.1 + 1 = H f.2.2

/-- Sorting the corners of a stack face by height. -/
def sortFace (a b : ℕ) {α : Type} (P Q T : α) : α × α × α :=
  if a + 1 = b then (P, Q, T) else if b + 1 = a then (Q, P, T)
  else if a + 2 = b then (P, T, Q) else (Q, T, P)

theorem sortFace_tri {α : Type} (H : α → ℕ) {a b : ℕ} (hab : Sp a b) {P Q T : α}
    (hP : H P = a) (hQ : H Q = b) (hT : H T = apex a b) :
    Tri3 H (sortFace a b P Q T) ∧ ({(sortFace a b P Q T).1, (sortFace a b P Q T).2.1,
      (sortFace a b P Q T).2.2} : Set α) = {P, Q, T} := by
  unfold sortFace Tri3
  unfold Sp at hab
  unfold apex at hT
  split_ifs at hT ⊢ <;> refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp_all <;> first | omega | (ext; simp; tauto)

/-- **Monotone roles.** If no two edges between two tracks cross and the order
on each track is total, then for two triangles on the same three tracks with
bottom, middle and top vertices, the lexicographically smaller one has each
role weakly smaller. -/
theorem roles_mono {α : Type} {H : α → ℕ} {bef : α → α → Prop} {E : List (α × α)}
    (hE : Planar H bef E) (total : ∀ x y, H x = H y → x ≠ y → bef x y ∨ bef y x)
    {b m t b' m' t' : α}
    (e1 : (b, m) ∈ E) (e2 : (b, t) ∈ E) (e3 : (m, t) ∈ E)
    (f1 : (b', m') ∈ E) (f2 : (b', t') ∈ E) (f3 : (m', t') ∈ E)
    (hb : H b = H b') (hm : H m = H m') (ht : H t = H t')
    (lex : bef b b' ∨ (b = b' ∧ bef m m') ∨ (b = b' ∧ m = m' ∧ bef t t')) :
    (b = b' ∨ bef b b') ∧ (m = m' ∨ bef m m') ∧ (t = t' ∨ bef t t') := by
  have le : ∀ {x y x' y' : α}, (x, y) ∈ E → (x', y') ∈ E → H x = H x' → H y = H y' →
      bef x x' → y = y' ∨ bef y y' := by
    intro x y x' y' h h' hx hy bx
    by_cases e : y = y'
    · exact .inl e
    · rcases total y y' hy e with q|q
      · exact .inr q
      · exact absurd (hE _ h _ h' x y x' y' (.inl rfl) (.inl rfl) hx hy bx q) id
  rcases lex with h|⟨rfl, h⟩|⟨rfl, rfl, h⟩
  · exact ⟨.inr h, le e1 f1 hb hm h, le e2 f2 hb ht h⟩
  · exact ⟨.inl rfl, .inr h, le e3 f3 hm ht h⟩
  · exact ⟨.inl rfl, .inl rfl, .inr h⟩

end Q33.P3T
