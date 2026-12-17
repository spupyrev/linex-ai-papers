import Q33.P3T.Tracks

/-!
# General slot trees for level components (`thm:outerplane-drawing`)

The regions of a level component, read off the decomposition tree, form a
ternary tree of *slots*. A slot has two outer ends `L` (`.inl false`) and `R`
(`.inl true`), possibly the same vertex (a *pendant* slot, heights `a = b`).

* `leaf`: no vertex in the slot.
* `split two l r`: an empty tripod; the children are pendant slots on `L`
  (left) and on `R` (right).
* `node two lτ rτ l t r`: a vertex `τ` (address `[]`) at height `apex a b`,
  joined to `L` and `R`. The left child has ends `(L, τ)` if `lτ`, else
  `(L, L)`; the top child `(τ, τ)`; the right child `(τ, R)` if `rτ`, else
  `(R, R)`.

The flag `two` records whether the middle of the slot is a face of the
component (two component runs) rather than the top slot. Vertices are ordered
by height, then by the uniform in-order `in3` of addresses (left child, `τ`,
top child, right child). `GT.planar`: no two edges between two tracks cross.
The construction includes empty tripods, repeated labels and empty chords.
-/
namespace Q33.P3T

/-- General slot trees. -/
inductive GT
  | leaf
  | split (two : Bool) (l r : GT)
  | node (two lτ rτ : Bool) (l t r : GT)

/-- Ends of a child slot `k` with outer ends `pe`, `qe`. -/
def mE (k : Fin 3) (pe qe : E3) : E3 → E3
  | .inl false => pe
  | .inl true => qe
  | .inr p => .inr (k :: p)

/-- Map both ends of an edge. -/
def mP (g : E3 → E3) (e : E3 × E3) : E3 × E3 := (g e.1, g e.2)

/-- Outer ends of a slot: equal heights (one vertex) or span one or two. -/
def Bs (a b : ℕ) : Prop := a = b ∨ Sp a b

theorem apex_bs {a b : ℕ} (h : Bs a b) :
    Sp a (apex a b) ∧ Sp (apex a b) b ∧ min a b < apex a b ∧ apex a b ≠ a ∧ apex a b ≠ b := by
  rcases h with rfl|h
  · unfold apex Sp; split_ifs <;> omega
  · obtain ⟨s1, s2, hm⟩ := apex_span h
    unfold Sp at *
    refine ⟨s1, s2, hm, ?_, ?_⟩ <;> omega

namespace GT

/-- Heights of the vertices of a slot with outer ends at heights `a`, `b`. -/
def hgt : GT → ℕ → ℕ → List (Fin 3) → ℕ
  | leaf, _, _, _ => 0
  | split _ _ _, _, _, [] => 0
  | split _ l _, a, _, 0 :: p => l.hgt a a p
  | split _ _ _, _, _, 1 :: _ => 0
  | split _ _ r, _, b, 2 :: p => r.hgt b b p
  | node _ _ _ _ _ _, a, b, [] => apex a b
  | node _ lτ _ l _ _, a, b, 0 :: p => l.hgt a (if lτ then apex a b else a) p
  | node _ _ _ _ t _, a, b, 1 :: p => t.hgt (apex a b) (apex a b) p
  | node _ _ rτ _ _ r, a, b, 2 :: p => r.hgt (if rτ then apex a b else b) b p

/-- Heights of ends. -/
def H (t : GT) (a b : ℕ) : E3 → ℕ
  | .inl false => a
  | .inl true => b
  | .inr p => t.hgt a b p

/-- Edges of a slot. -/
def edges : GT → List (E3 × E3)
  | leaf => []
  | split _ l r => l.edges.map (mP (mE 0 (.inl false) (.inl false))) ++
      r.edges.map (mP (mE 2 (.inl true) (.inl true)))
  | node _ lτ rτ l t r => [(.inr [], .inl false), (.inr [], .inl true)] ++
      l.edges.map (mP (mE 0 (.inl false) (if lτ then .inr [] else .inl false))) ++
      t.edges.map (mP (mE 1 (.inr []) (.inr []))) ++
      r.edges.map (mP (mE 2 (if rτ then .inr [] else .inl true) (.inl true)))

/-- Edges with the base edge, when the outer ends are distinct vertices. -/
def full (t : GT) (a b : ℕ) : List (E3 × E3) :=
  t.edges ++ (if a = b then [] else [((.inl false : E3), (.inl true : E3))])

theorem mE_inr {k : Fin 3} {pe qe x : E3} {p : List (Fin 3)} (h : Sum.inr p = mE k pe qe x) :
    (x = .inl false ∧ pe = .inr p) ∨ (x = .inl true ∧ qe = .inr p) ∨
      ∃ q, x = .inr q ∧ p = k :: q := by
  rcases x with (_|_)|q
  · exact .inl ⟨rfl, h.symm⟩
  · exact .inr (.inl ⟨rfl, h.symm⟩)
  · simp only [mE, Sum.inr.injEq] at h; exact .inr (.inr ⟨q, rfl, h⟩)

/-- Inner ends of edges are above the lower outer end. -/
theorem inner_high : ∀ (t : GT) (a b : ℕ), Bs a b → ∀ e ∈ t.edges, ∀ p,
    (Sum.inr p = e.1 ∨ Sum.inr p = e.2) → min a b < t.hgt a b p
  | leaf, _, _, _, e, he, _, _ => by simp [edges] at he
  | split two l r, a, b, hab, e, he, p, hp => by
    simp only [edges, List.mem_append, List.mem_map] at he
    rcases he with ⟨e', he', rfl⟩|⟨e', he', rfl⟩
    · have go : ∀ x : E3, (x = e'.1 ∨ x = e'.2) → Sum.inr p = mE 0 (.inl false) (.inl false) x →
          min a b < (split two l r).hgt a b p := by
        intro x hx h
        rcases mE_inr h with ⟨-, h⟩|⟨-, h⟩|⟨q, rfl, rfl⟩
        · cases h
        · cases h
        · have := inner_high l a a (.inl rfl) e' he' q (by rcases hx with h|h <;> simp [h])
          show min a b < l.hgt a a q
          omega
      rcases hp with h|h
      · exact go _ (.inl rfl) h
      · exact go _ (.inr rfl) h
    · have go : ∀ x : E3, (x = e'.1 ∨ x = e'.2) → Sum.inr p = mE 2 (.inl true) (.inl true) x →
          min a b < (split two l r).hgt a b p := by
        intro x hx h
        rcases mE_inr h with ⟨-, h⟩|⟨-, h⟩|⟨q, rfl, rfl⟩
        · cases h
        · cases h
        · have := inner_high r b b (.inl rfl) e' he' q (by rcases hx with h|h <;> simp [h])
          show min a b < r.hgt b b q
          omega
      rcases hp with h|h
      · exact go _ (.inl rfl) h
      · exact go _ (.inr rfl) h
  | node two lτ rτ l t r, a, b, hab, e, he, p, hp => by
    obtain ⟨s1, s2, hm, n1, n2⟩ := apex_bs hab
    have bl : Bs a (if lτ then apex a b else a) := by
      split_ifs; exact .inr s1; exact .inl rfl
    have br : Bs (if rτ then apex a b else b) b := by
      split_ifs; exact .inr s2; exact .inl rfl
    have ml : min a b ≤ min a (if lτ then apex a b else a) := by split_ifs <;> omega
    have mr : min a b ≤ min (if rτ then apex a b else b) b := by split_ifs <;> omega
    simp only [edges, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at he
    rcases he with (((rfl|rfl)|⟨e', he', rfl⟩)|⟨e', he', rfl⟩)|⟨e', he', rfl⟩
    · rcases hp with h|h <;> simp only [Sum.inr.injEq, reduceCtorEq] at h; subst h; exact hm
    · rcases hp with h|h <;> simp only [Sum.inr.injEq, reduceCtorEq] at h; subst h; exact hm
    · have go : ∀ x : E3, (x = e'.1 ∨ x = e'.2) →
          Sum.inr p = mE 0 (.inl false) (if lτ then .inr [] else .inl false) x →
          min a b < (node two lτ rτ l t r).hgt a b p := by
        intro x hx h
        rcases mE_inr h with ⟨-, h⟩|⟨-, h⟩|⟨q, rfl, rfl⟩
        · cases h
        · split_ifs at h
          cases h; exact hm
        · have := inner_high l a _ bl e' he' q (by rcases hx with h|h <;> simp [h])
          show min a b < l.hgt a (if lτ then apex a b else a) q
          omega
      rcases hp with h|h
      · exact go _ (.inl rfl) h
      · exact go _ (.inr rfl) h
    · have go : ∀ x : E3, (x = e'.1 ∨ x = e'.2) → Sum.inr p = mE 1 (.inr []) (.inr []) x →
          min a b < (node two lτ rτ l t r).hgt a b p := by
        intro x hx h
        rcases mE_inr h with ⟨-, h⟩|⟨-, h⟩|⟨q, rfl, rfl⟩
        · cases h; exact hm
        · cases h; exact hm
        · have := inner_high t (apex a b) (apex a b) (.inl rfl) e' he' q (by rcases hx with h|h <;> simp [h])
          show min a b < t.hgt (apex a b) (apex a b) q
          omega
      rcases hp with h|h
      · exact go _ (.inl rfl) h
      · exact go _ (.inr rfl) h
    · have go : ∀ x : E3, (x = e'.1 ∨ x = e'.2) →
          Sum.inr p = mE 2 (if rτ then .inr [] else .inl true) (.inl true) x →
          min a b < (node two lτ rτ l t r).hgt a b p := by
        intro x hx h
        rcases mE_inr h with ⟨-, h⟩|⟨-, h⟩|⟨q, rfl, rfl⟩
        · split_ifs at h
          cases h; exact hm
        · cases h
        · have := inner_high r _ b br e' he' q (by rcases hx with h|h <;> simp [h])
          show min a b < r.hgt (if rτ then apex a b else b) b q
          omega
      rcases hp with h|h
      · exact go _ (.inl rfl) h
      · exact go _ (.inr rfl) h

theorem mE_cases (k : Fin 3) (pe qe : E3) : ∀ x, mE k pe qe x = pe ∨ mE k pe qe x = qe ∨
    ∃ q, x = .inr q ∧ mE k pe qe x = .inr (k :: q)
  | .inl false => .inl rfl
  | .inl true => .inr (.inl rfl)
  | .inr q => .inr (.inr ⟨q, rfl, rfl⟩)

/-- Inner ends of the full edge list come from edges. -/
theorem full_inner {t : GT} {a b : ℕ} (hab : Bs a b) {e : E3 × E3} (he : e ∈ t.full a b) {q : List (Fin 3)}
    (hq : Sum.inr q = e.1 ∨ Sum.inr q = e.2) : min a b < t.hgt a b q := by
  unfold full at he
  rcases List.mem_append.mp he with h|h
  · exact inner_high t a b hab e h q hq
  · split_ifs at h
    · simp at h
    · rw [List.mem_singleton] at h; subst h; rcases hq with h|h <;> cases h

/-- Ends of a transported child edge. -/
theorem ends_cls {t' : GT} {a' b' : ℕ} (hb : Bs a' b') {k : Fin 3} {pe qe : E3} {H : E3 → ℕ}
    (hH : ∀ q, H (.inr (k :: q)) = t'.hgt a' b' q) {f : E3 × E3}
    (hf : f ∈ (t'.full a' b').map (mP (mE k pe qe))) {x : E3} (hx : x = f.1 ∨ x = f.2) :
    x = pe ∨ x = qe ∨ ∃ q, x = .inr (k :: q) ∧ min a' b' < H x := by
  obtain ⟨f', hf', rfl⟩ := List.mem_map.mp hf
  have go : ∀ y, (y = f'.1 ∨ y = f'.2) → mE k pe qe y = pe ∨ mE k pe qe y = qe ∨
      ∃ q, mE k pe qe y = .inr (k :: q) ∧ min a' b' < H (mE k pe qe y) := by
    intro y hy
    rcases mE_cases k pe qe y with h|h|⟨q, rfl, h⟩
    · exact .inl h
    · exact .inr (.inl h)
    · refine .inr (.inr ⟨q, h, ?_⟩)
      rw [h, hH]; exact full_inner hb hf' (by rcases hy with h'|h' <;> simp [h'])
  rcases hx with rfl|rfl
  · exact go _ (.inl rfl)
  · exact go _ (.inr rfl)

end GT

theorem planar_nil {α : Type} (H : α → ℕ) (bef : α → α → Prop) : Planar H bef [] := by
  intro e he; simp at he

/-- Transport of a child's planarity into a slot. -/
theorem planar_mE {E' : List (E3 × E3)} {H' : E3 → ℕ} (hE : Planar H' bef3 E') (k : Fin 3)
    (pe qe : E3) (H : E3 → ℕ) (hH : ∀ x, H (mE k pe qe x) = H' x)
    (cA : H' (.inl false) = H' (.inl true) → ¬ bef3 qe pe)
    (cB : ∀ e ∈ E', ∀ q, (Sum.inr q = e.1 ∨ Sum.inr q = e.2) → H' (.inl true) = H' (.inr q) →
      ¬ bef3 qe (.inr (k :: q)))
    (cC : ∀ e ∈ E', ∀ q, (Sum.inr q = e.1 ∨ Sum.inr q = e.2) → H' (.inr q) = H' (.inl false) →
      ¬ bef3 (.inr (k :: q)) pe) :
    Planar H bef3 (E'.map (mP (mE k pe qe))) := by
  apply planar_map (mE k pe qe) (Hα := H') hH _ hE
  intro e he f hf x y hx hy hxy hb
  rcases x with (_|_)|p <;> rcases y with (_|_)|q
  · exact absurd hb (bef3_irrefl _)
  · simp [bef3]
  · simp [bef3]
  · exact absurd hb (cA hxy.symm)
  · exact absurd hb (bef3_irrefl _)
  · exact absurd hb (cB f hf q hy hxy)
  · exact absurd hb (cC e he p hx hxy)
  · simp [bef3]
  · simp only [mE, bef3, in3, if_true] at hb; exact hb

/-- Adding one edge to a planar set. -/
theorem planar_add {α : Type} {H : α → ℕ} {bef : α → α → Prop} (irr : ∀ x, ¬ bef x x)
    {E : List (α × α)} (hE : Planar H bef E) (u v : α) (huv : H u ≠ H v)
    (nc : ∀ f ∈ E, ∀ x y, (x = f.1 ∨ x = f.2) → (y = f.1 ∨ y = f.2) →
      ¬ (H x = H u ∧ H y = H v ∧ bef u x ∧ bef y v) ∧ ¬ (H x = H v ∧ H y = H u ∧ bef v x ∧ bef y u) ∧
      ¬ (H x = H u ∧ H y = H v ∧ bef x u ∧ bef v y) ∧ ¬ (H x = H v ∧ H y = H u ∧ bef x v ∧ bef u y)) :
    Planar H bef (E ++ [(u, v)]) := by
  have en : ∀ {e : α × α} {x y : α}, ((x, y) = e ∨ (y, x) = e) → (x = e.1 ∨ x = e.2) ∧
      (y = e.1 ∨ y = e.2) := by
    rintro e x y (rfl|rfl) <;> simp
  intro e he f hf x₁ y₁ x₂ y₂ oe of hx hy b1 b2
  rcases List.mem_append.mp he with he|he <;> rcases List.mem_append.mp hf with hf|hf
  · exact hE e he f hf x₁ y₁ x₂ y₂ oe of hx hy b1 b2
  · rw [List.mem_singleton] at hf; subst hf
    obtain ⟨n1, n2, n3, n4⟩ := nc e he x₁ y₁ (en oe).1 (en oe).2
    rcases of with h|h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
    · exact n3 ⟨hx, hy, b1, b2⟩
    · exact n4 ⟨hx, hy, b1, b2⟩
  · rw [List.mem_singleton] at he; subst he
    obtain ⟨n1, n2, n3, n4⟩ := nc f hf x₂ y₂ (en of).1 (en of).2
    rcases oe with h|h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
    · exact n1 ⟨hx.symm, hy.symm, b1, b2⟩
    · exact n2 ⟨hx.symm, hy.symm, b1, b2⟩
  · rw [List.mem_singleton] at he hf; subst he hf
    rcases oe with h|h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
      rcases of with h|h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
    · exact irr _ b1
    · exact huv hx
    · exact huv hx.symm
    · exact irr _ b1

/-- Adding the base edge: all ends are outer or strictly above the lower outer end. -/
theorem planar_base3 {H : E3 → ℕ} {E : List (E3 × E3)} (hE : Planar H bef3 E)
    (hab : H (.inl false) ≠ H (.inl true))
    (hi : ∀ f ∈ E, ∀ x, (x = f.1 ∨ x = f.2) → x = .inl false ∨ x = .inl true ∨
      ∃ q, x = .inr q ∧ min (H (.inl false)) (H (.inl true)) < H x) :
    Planar H bef3 (E ++ [(.inl false, .inl true)]) := by
  apply planar_add bef3_irrefl hE _ _ hab
  intro f hf x y hx hy
  rcases hi f hf x hx with rfl|rfl|⟨q, rfl, hq⟩ <;> rcases hi f hf y hy with rfl|rfl|⟨q', rfl, hq'⟩ <;>
    simp only [bef3, and_false, false_and, and_true, not_false_eq_true, true_and, not_and,
      and_self, imp_false] <;> omega

namespace GT

/-- **Track planarity of slots.** No two edges of a slot, with its base edge,
cross between two tracks. -/
theorem planar : ∀ (t : GT) (a b : ℕ), Bs a b → Planar (t.H a b) bef3 (t.full a b)
  | leaf, a, b, hab => by
    unfold full edges
    by_cases h : a = b
    · rw [if_pos h]; exact planar_nil _ _
    · rw [if_neg h]
      exact planar_base3 (planar_nil _ _) (by exact h) (fun f hf => by simp at hf)
  | split two l r, a, b, hab => by
    have hl := planar l a a (.inl rfl)
    have hr := planar r b b (.inl rfl)
    have Pl := planar_mE hl 0 (.inl false) (.inl false) ((split two l r).H a b)
      (fun x => by rcases x with (_|_)|_ <;> rfl)
      (fun _ => bef3_irrefl _)
      (fun e he q hq h => by
        have := full_inner (.inl rfl) he hq
        simp only [H] at h; simp [bef3]; omega)
      (fun e he q hq h => by simp [bef3])
    have Pr := planar_mE hr 2 (.inl true) (.inl true) ((split two l r).H a b)
      (fun x => by rcases x with (_|_)|_ <;> rfl)
      (fun _ => bef3_irrefl _)
      (fun e he q hq h => by simp [bef3])
      (fun e he q hq h => by
        have := full_inner (.inl rfl) he hq
        simp only [H] at h; simp [bef3]; omega)
    have U := planar_union bef3_irrefl bef3_asymm Pl Pr (by
      intro e he f hf v w hv hw _
      rcases ends_cls (.inl rfl) (H := (split two l r).H a b) (fun q => rfl) he hv with
        rfl|rfl|⟨q, rfl, -⟩ <;>
      rcases ends_cls (.inl rfl) (H := (split two l r).H a b) (fun q => rfl) hf hw with
        rfl|rfl|⟨q', rfl, -⟩ <;> right <;> simp [bef3, in3])
    have sub : ∀ e ∈ (split two l r).edges, e ∈ (l.full a a).map (mP (mE 0 (.inl false) (.inl false))) ++
        (r.full b b).map (mP (mE 2 (.inl true) (.inl true))) := by
      intro e he
      simp only [edges, List.mem_append, List.mem_map] at he
      rcases he with ⟨e', he', rfl⟩|⟨e', he', rfl⟩
      · exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_left _ he'))
      · exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_append_left _ he'))
    by_cases h : a = b
    · apply planar_mono _ U
      intro e he; left; unfold full at he; rw [if_pos h, List.append_nil] at he; exact sub e he
    · have B := planar_base3 U (by exact h) (by
        intro f hf x hx
        rcases List.mem_append.mp hf with hf|hf
        · rcases ends_cls (.inl rfl) (H := (split two l r).H a b) (fun q => rfl) hf hx with
            h1|h1|⟨q, h1, h2⟩
          · exact .inl h1
          · exact .inl h1
          · exact .inr (.inr ⟨_, h1, by change min a b < _; omega⟩)
        · rcases ends_cls (.inl rfl) (H := (split two l r).H a b) (fun q => rfl) hf hx with
            h1|h1|⟨q, h1, h2⟩
          · exact .inr (.inl h1)
          · exact .inr (.inl h1)
          · exact .inr (.inr ⟨_, h1, by change min a b < _; omega⟩))
      apply planar_mono _ B
      intro e he; left; unfold full at he; rw [if_neg h] at he
      rcases List.mem_append.mp he with he|he
      · exact List.mem_append_left _ (sub e he)
      · exact List.mem_append_right _ he
  | node two lτ rτ l t r, a, b, hab => by
    obtain ⟨s1, s2, hm, n1, n2⟩ := apex_bs hab
    have bl : Bs a (if lτ then apex a b else a) := by split_ifs; exact .inr s1; exact .inl rfl
    have br : Bs (if rτ then apex a b else b) b := by split_ifs; exact .inr s2; exact .inl rfl
    have hl := planar l a _ bl
    have ht := planar t (apex a b) (apex a b) (.inl rfl)
    have hr := planar r _ b br
    have Pl := planar_mE hl 0 (.inl false) (if lτ then .inr [] else .inl false)
      ((node two lτ rτ l t r).H a b)
      (fun x => by rcases x with (_|_)|_ <;> (try cases lτ) <;> rfl)
      (fun _ => by cases lτ <;> simp [bef3])
      (fun e he q hq h => by
        have := full_inner bl he hq
        cases lτ
        · simp only [H, Bool.false_eq_true, if_false] at h this; simp [bef3]; omega
        · simp [bef3, in3])
      (fun e he q hq h => by simp [bef3])
    have Pt := planar_mE ht 1 (.inr []) (.inr []) ((node two lτ rτ l t r).H a b)
      (fun x => by rcases x with (_|_)|_ <;> rfl)
      (fun _ => bef3_irrefl _)
      (fun e he q hq h => by
        have := full_inner (.inl rfl) he hq
        simp only [H] at h; simp [bef3, in3]; omega)
      (fun e he q hq h => by simp [bef3, in3])
    have Pr := planar_mE hr 2 (if rτ then .inr [] else .inl true) (.inl true)
      ((node two lτ rτ l t r).H a b)
      (fun x => by rcases x with (_|_)|_ <;> (try cases rτ) <;> rfl)
      (fun _ => by cases rτ <;> simp [bef3])
      (fun e he q hq h => by simp [bef3])
      (fun e he q hq h => by
        have := full_inner br he hq
        cases rτ
        · simp only [H, Bool.false_eq_true, if_false] at h this; simp [bef3]; omega
        · simp [bef3, in3])
    have U1 := planar_union bef3_irrefl bef3_asymm Pl Pt (by
      intro e he f hf v w hv hw _
      rcases ends_cls bl (H := (node two lτ rτ l t r).H a b) (fun q => rfl) he hv with
        rfl|rfl|⟨q, rfl, -⟩ <;>
      rcases ends_cls (.inl rfl) (H := (node two lτ rτ l t r).H a b) (fun q => rfl) hf hw with
        rfl|rfl|⟨q', rfl, -⟩ <;> (try cases lτ) <;> simp [bef3, in3])
    have U := planar_union bef3_irrefl bef3_asymm U1 Pr (by
      intro e he f hf v w hv hw hvw
      have cw := ends_cls br (H := (node two lτ rτ l t r).H a b) (fun q => rfl) hf hw
      rcases List.mem_append.mp he with he|he
      · rcases ends_cls bl (H := (node two lτ rτ l t r).H a b) (fun q => rfl) he hv with
          rfl|rfl|⟨q, rfl, -⟩ <;>
        rcases cw with rfl|rfl|⟨q', rfl, -⟩ <;> (try cases lτ) <;> (try cases rτ) <;> simp [bef3, in3]
      · rcases ends_cls (.inl rfl) (H := (node two lτ rτ l t r).H a b) (fun q => rfl) he hv with
          rfl|rfl|⟨q, rfl, hq⟩ <;>
        rcases cw with rfl|rfl|⟨q', rfl, -⟩ <;> (try cases rτ) <;> simp [bef3, in3]
        all_goals (simp [H, hgt] at hvw hq; omega))
    unfold Sp at s1 s2
    -- the two edges at `τ`
    have A1 := planar_add bef3_irrefl U (.inr []) (.inl false) (by show apex a b ≠ a; exact n1) (by
      intro f hf x y hx hy
      rcases List.mem_append.mp hf with hf|hf
      · rcases List.mem_append.mp hf with hf|hf
        · rcases ends_cls bl (H := (node two lτ rτ l t r).H a b) (fun q => rfl) hf hx with
            rfl|rfl|⟨q, rfl, hq⟩ <;>
          rcases ends_cls bl (H := (node two lτ rτ l t r).H a b) (fun q => rfl) hf hy with
            rfl|rfl|⟨q', rfl, hq'⟩ <;> (try cases lτ) <;> (try simp [H, hgt] at hq) <;> (try simp [H, hgt] at hq') <;> simp [bef3, in3, H, hgt] <;> omega
        · rcases ends_cls (.inl rfl) (H := (node two lτ rτ l t r).H a b) (fun q => rfl) hf hx with
            rfl|rfl|⟨q, rfl, hq⟩ <;>
          rcases ends_cls (.inl rfl) (H := (node two lτ rτ l t r).H a b) (fun q => rfl) hf hy with
            rfl|rfl|⟨q', rfl, hq'⟩ <;> (try simp [H, hgt] at hq) <;> (try simp [H, hgt] at hq') <;> simp [bef3, in3, H, hgt] <;> omega
      · rcases ends_cls br (H := (node two lτ rτ l t r).H a b) (fun q => rfl) hf hx with
          rfl|rfl|⟨q, rfl, hq⟩ <;>
        rcases ends_cls br (H := (node two lτ rτ l t r).H a b) (fun q => rfl) hf hy with
          rfl|rfl|⟨q', rfl, hq'⟩ <;> (try cases rτ) <;> (try simp [H, hgt] at hq) <;> (try simp [H, hgt] at hq') <;> simp [bef3, in3, H, hgt] <;> omega)
    have A2 := planar_add bef3_irrefl A1 (.inr []) (.inl true) (by show apex a b ≠ b; exact n2) (by
      intro f hf x y hx hy
      rcases List.mem_append.mp hf with hf|hf
      · rcases List.mem_append.mp hf with hf|hf
        · rcases List.mem_append.mp hf with hf|hf
          · rcases ends_cls bl (H := (node two lτ rτ l t r).H a b) (fun q => rfl) hf hx with
              rfl|rfl|⟨q, rfl, hq⟩ <;>
            rcases ends_cls bl (H := (node two lτ rτ l t r).H a b) (fun q => rfl) hf hy with
              rfl|rfl|⟨q', rfl, hq'⟩ <;> (try cases lτ) <;> (try simp [H, hgt] at hq) <;> (try simp [H, hgt] at hq') <;> simp [bef3, in3, H, hgt] <;>
              omega
          · rcases ends_cls (.inl rfl) (H := (node two lτ rτ l t r).H a b) (fun q => rfl) hf hx with
              rfl|rfl|⟨q, rfl, hq⟩ <;>
            rcases ends_cls (.inl rfl) (H := (node two lτ rτ l t r).H a b) (fun q => rfl) hf hy with
              rfl|rfl|⟨q', rfl, hq'⟩ <;> (try simp [H, hgt] at hq) <;> (try simp [H, hgt] at hq') <;> simp [bef3, in3, H, hgt] <;> omega
        · rcases ends_cls br (H := (node two lτ rτ l t r).H a b) (fun q => rfl) hf hx with
            rfl|rfl|⟨q, rfl, hq⟩ <;>
          rcases ends_cls br (H := (node two lτ rτ l t r).H a b) (fun q => rfl) hf hy with
            rfl|rfl|⟨q', rfl, hq'⟩ <;> (try cases rτ) <;> (try simp [H, hgt] at hq) <;> (try simp [H, hgt] at hq') <;> simp [bef3, in3, H, hgt] <;>
            omega
      · rw [List.mem_singleton] at hf; subst hf
        rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp [bef3, in3, H, hgt] <;> omega)
    -- all ends are outer or above the lower outer end
    have hi : ∀ f ∈ ((((l.full a (if lτ then apex a b else a)).map
        (mP (mE 0 (.inl false) (if lτ then .inr [] else .inl false))) ++
        (t.full (apex a b) (apex a b)).map (mP (mE 1 (.inr []) (.inr []))) ++
        (r.full (if rτ then apex a b else b) b).map (mP (mE 2 (if rτ then .inr [] else .inl true) (.inl true)))) ++
        [((.inr [] : E3), (.inl false : E3))]) ++ [((.inr [] : E3), (.inl true : E3))]), ∀ x, (x = f.1 ∨ x = f.2) →
        x = .inl false ∨ x = .inl true ∨ ∃ q, x = .inr q ∧
          min ((node two lτ rτ l t r).H a b (.inl false)) ((node two lτ rτ l t r).H a b (.inl true)) <
            (node two lτ rτ l t r).H a b x := by
      intro f hf x hx
      have hτ : ∀ x : E3, x = .inr [] → x = .inl false ∨ x = .inl true ∨ ∃ q, x = .inr q ∧
          min ((node two lτ rτ l t r).H a b (.inl false)) ((node two lτ rτ l t r).H a b (.inl true)) <
            (node two lτ rτ l t r).H a b x := by
        rintro x rfl; exact .inr (.inr ⟨[], rfl, hm⟩)
      simp only [List.mem_append, List.mem_singleton] at hf
      rcases hf with ((((hf|hf)|hf)|rfl)|rfl)
      · rcases ends_cls bl (H := (node two lτ rτ l t r).H a b) (fun q => rfl) hf hx with
          h1|h1|⟨q, h1, h2⟩
        · exact .inl h1
        · cases lτ
          · exact .inl h1
          · exact hτ x h1
        · refine .inr (.inr ⟨_, h1, ?_⟩)
          show min a b < _; cases lτ <;> simp only [Bool.false_eq_true, if_false, if_true] at h2 <;> omega
      · rcases ends_cls (.inl rfl) (H := (node two lτ rτ l t r).H a b) (fun q => rfl) hf hx with
          h1|h1|⟨q, h1, h2⟩
        · exact hτ x h1
        · exact hτ x h1
        · refine .inr (.inr ⟨_, h1, ?_⟩)
          show min a b < _; omega
      · rcases ends_cls br (H := (node two lτ rτ l t r).H a b) (fun q => rfl) hf hx with
          h1|h1|⟨q, h1, h2⟩
        · cases rτ
          · exact .inr (.inl h1)
          · exact hτ x h1
        · exact .inr (.inl h1)
        · refine .inr (.inr ⟨_, h1, ?_⟩)
          show min a b < _; cases rτ <;> simp only [Bool.false_eq_true, if_false, if_true] at h2 <;> omega
      · rcases hx with rfl|rfl
        · exact hτ _ rfl
        · exact .inl rfl
      · rcases hx with rfl|rfl
        · exact hτ _ rfl
        · exact .inr (.inl rfl)
    have sub : ∀ e ∈ (node two lτ rτ l t r).edges, e ∈ ((((l.full a (if lτ then apex a b else a)).map
        (mP (mE 0 (.inl false) (if lτ then .inr [] else .inl false))) ++
        (t.full (apex a b) (apex a b)).map (mP (mE 1 (.inr []) (.inr []))) ++
        (r.full (if rτ then apex a b else b) b).map (mP (mE 2 (if rτ then .inr [] else .inl true) (.inl true)))) ++
        [((.inr [] : E3), (.inl false : E3))]) ++ [((.inr [] : E3), (.inl true : E3))]) := by
      intro e he
      simp only [edges, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at he
      simp only [List.mem_append, List.mem_map, List.mem_singleton, full]
      rcases he with (((rfl|rfl)|⟨e', he', rfl⟩)|⟨e', he', rfl⟩)|⟨e', he', rfl⟩
      · exact .inl (.inr rfl)
      · exact .inr rfl
      · exact .inl (.inl (.inl (.inl ⟨e', .inl he', rfl⟩)))
      · exact .inl (.inl (.inl (.inr ⟨e', .inl he', rfl⟩)))
      · exact .inl (.inl (.inr ⟨e', .inl he', rfl⟩))
    by_cases h : a = b
    · apply planar_mono _ A2
      intro e he; left; unfold full at he; rw [if_pos h, List.append_nil] at he; exact sub e he
    · have B := planar_base3 A2 (by exact h) hi
      apply planar_mono _ B
      intro e he; left; unfold full at he; rw [if_neg h] at he
      rcases List.mem_append.mp he with he|he
      · exact List.mem_append_left _ (sub e he)
      · exact List.mem_append_right _ he

end GT
end Q33.P3T

namespace Q33.P3T

/-- A level component in the general model: a root (`.inr []`) with three
pendant slots. -/
structure GC where
  c : Fin 3 → GT

namespace GC

/-- Heights: the root is on track `0`. -/
def H (C : GC) : E3 → ℕ
  | .inl _ => 0
  | .inr [] => 0
  | .inr (k :: p) => (C.c k).hgt 0 0 p

/-- Edges of a component. -/
def edges (C : GC) : List (E3 × E3) :=
  (C.c 0).edges.map (mP (mE 0 (.inr []) (.inr []))) ++
  (C.c 1).edges.map (mP (mE 1 (.inr []) (.inr []))) ++
  (C.c 2).edges.map (mP (mE 2 (.inr []) (.inr [])))

theorem slot_planar (C : GC) (k : Fin 3) :
    Planar C.H bef3 ((C.c k).edges.map (mP (mE k (.inr []) (.inr [])))) := by
  have h := planar_mE (GT.planar (C.c k) 0 0 (.inl rfl)) k (.inr []) (.inr []) C.H
    (fun x => by rcases x with (_|_)|_ <;> rfl)
    (fun _ => bef3_irrefl _)
    (fun e he q hq h => absurd h (by
      have := GT.full_inner (.inl rfl) he hq; simp only [GT.H]; omega))
    (fun e he q hq h => absurd h (by
      have := GT.full_inner (.inl rfl) he hq; simp only [GT.H]; omega))
  unfold GT.full at h; simp only [if_true, List.append_nil] at h
  exact h

theorem ends_slot (C : GC) {k : Fin 3} {f : E3 × E3}
    (hf : f ∈ (C.c k).edges.map (mP (mE k (.inr []) (.inr [])))) {x : E3} (hx : x = f.1 ∨ x = f.2) :
    x = .inr [] ∨ ∃ q, x = .inr (k :: q) ∧ 0 < C.H x := by
  have hf' : f ∈ ((C.c k).full 0 0).map (mP (mE k (.inr []) (.inr []))) := by
    unfold GT.full; simp only [if_true, List.append_nil]; exact hf
  rcases GT.ends_cls (.inl rfl) (H := C.H) (fun q => rfl) hf' hx with h|h|⟨q, h, h'⟩
  · exact .inl h
  · exact .inl h
  · exact .inr ⟨q, h, by simpa using h'⟩

/-- **Track planarity of a component.** -/
theorem planar (C : GC) : Planar C.H bef3 C.edges := by
  have sep : ∀ {k k' : Fin 3}, k < k' → ∀ e ∈ (C.c k).edges.map (mP (mE k (.inr []) (.inr []))),
      ∀ f ∈ (C.c k').edges.map (mP (mE k' (.inr []) (.inr []))), ∀ v w : E3, (v = e.1 ∨ v = e.2) →
      (w = f.1 ∨ w = f.2) → C.H v = C.H w → v = w ∨ bef3 v w := by
    intro k k' hk e he f hf v w hv hw hvw
    rcases C.ends_slot he hv with rfl|⟨q, rfl, hq⟩ <;> rcases C.ends_slot hf hw with rfl|⟨q', rfl, hq'⟩
    · exact .inl rfl
    · right; simp only [bef3, in3]; exact Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hk)
    · exfalso; change _ = 0 at hvw; omega
    · right; simp only [bef3, in3, if_neg (Fin.ne_of_lt hk)]; exact hk
  have U1 := planar_union bef3_irrefl bef3_asymm (C.slot_planar 0) (C.slot_planar 1)
    (sep (by decide))
  have U := planar_union bef3_irrefl bef3_asymm U1 (C.slot_planar 2) (by
    intro e he f hf v w hv hw hvw
    rcases List.mem_append.mp he with he|he
    · exact sep (by decide) e he f hf v w hv hw hvw
    · exact sep (by decide) e he f hf v w hv hw hvw)
  exact U

/-- The vertex order of a component: by track, then in-order. -/
def lt (C : GC) (x y : E3) : Prop := C.H x < C.H y ∨ (C.H x = C.H y ∧ bef3 x y)

/-- **The two level queues** of a component. -/
theorem queue (C : GC) {s : ℕ} {e f : E3 × E3} (he : e ∈ C.edges) (hf : f ∈ C.edges)
    {u v x y : E3} (oe : (u, v) = e ∨ (v, u) = e) (of : (x, y) = f ∨ (y, x) = f)
    (se : C.H u + s = C.H v) (sf : C.H x + s = C.H y) :
    ¬ (C.lt u x ∧ C.lt x y ∧ C.lt y v) := by
  rintro ⟨h1, h2, h3⟩
  have l1 : C.H u ≤ C.H x := by rcases h1 with h|h; omega; omega
  have l3 : C.H y ≤ C.H v := by rcases h3 with h|h; omega; omega
  have eu : C.H u = C.H x := by omega
  have ev : C.H v = C.H y := by omega
  have b1 : bef3 u x := by rcases h1 with h|h; omega; exact h.2
  have b3 : bef3 y v := by rcases h3 with h|h; omega; exact h.2
  exact C.planar e he f hf u v x y oe of eu ev b1 b3

end GC
end Q33.P3T

namespace Q33.P3T
namespace GT

/-- The augmentation: every slot receives an apex, virtual for leaves and
splits. Owners of degenerate faces are triangles of the augmented slot. -/
def aug : GT → GT
  | leaf => node false false false leaf leaf leaf
  | split two l r => node two false false (aug l) leaf (aug r)
  | node two lτ rτ l t r => node two lτ rτ (aug l) (aug t) (aug r)

/-- Edges survive the augmentation, with the same heights at their ends. -/
theorem edges_aug : ∀ (t : GT) (a b : ℕ), ∀ e ∈ t.edges, e ∈ (aug t).edges ∧
    ∀ p, (Sum.inr p = e.1 ∨ Sum.inr p = e.2) → (aug t).hgt a b p = t.hgt a b p
  | leaf, _, _, e, he => by simp [edges] at he
  | split two l r, a, b, e, he => by
    simp only [edges, List.mem_append, List.mem_map] at he
    rcases he with ⟨e', he', rfl⟩|⟨e', he', rfl⟩
    · obtain ⟨m, h⟩ := edges_aug l a a e' he'
      refine ⟨by simp only [aug, edges, List.mem_append, List.mem_map]; exact .inl (.inl (.inr ⟨e', m, rfl⟩)), ?_⟩
      intro p hp
      have go : ∀ x : E3, (x = e'.1 ∨ x = e'.2) → Sum.inr p = mE 0 (.inl false) (.inl false) x →
          (aug (split two l r)).hgt a b p = (split two l r).hgt a b p := by
        intro x hx hpx
        rcases mE_inr hpx with ⟨-, h'⟩|⟨-, h'⟩|⟨q, rfl, rfl⟩
        · cases h'
        · cases h'
        · exact h q (by rcases hx with h'|h' <;> simp [h'])
      rcases hp with h'|h'
      · exact go _ (.inl rfl) h'
      · exact go _ (.inr rfl) h'
    · obtain ⟨m, h⟩ := edges_aug r b b e' he'
      refine ⟨by simp only [aug, edges, List.mem_append, List.mem_map]; exact .inr ⟨e', m, rfl⟩, ?_⟩
      intro p hp
      have go : ∀ x : E3, (x = e'.1 ∨ x = e'.2) → Sum.inr p = mE 2 (.inl true) (.inl true) x →
          (aug (split two l r)).hgt a b p = (split two l r).hgt a b p := by
        intro x hx hpx
        rcases mE_inr hpx with ⟨-, h'⟩|⟨-, h'⟩|⟨q, rfl, rfl⟩
        · cases h'
        · cases h'
        · exact h q (by rcases hx with h'|h' <;> simp [h'])
      rcases hp with h'|h'
      · exact go _ (.inl rfl) h'
      · exact go _ (.inr rfl) h'
  | node two lτ rτ l t r, a, b, e, he => by
    simp only [edges, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at he
    rcases he with (((rfl|rfl)|⟨e', he', rfl⟩)|⟨e', he', rfl⟩)|⟨e', he', rfl⟩
    · refine ⟨by simp [aug, edges], ?_⟩
      intro p hp; rcases hp with h|h <;> simp only [Sum.inr.injEq, reduceCtorEq] at h; subst h; rfl
    · refine ⟨by simp [aug, edges], ?_⟩
      intro p hp; rcases hp with h|h <;> simp only [Sum.inr.injEq, reduceCtorEq] at h; subst h; rfl
    · obtain ⟨m, h⟩ := edges_aug l a (if lτ then apex a b else a) e' he'
      refine ⟨by
        simp only [aug, edges, List.mem_append, List.mem_map]; exact .inl (.inl (.inr ⟨e', m, rfl⟩)), ?_⟩
      intro p hp
      have go : ∀ x : E3, (x = e'.1 ∨ x = e'.2) →
          Sum.inr p = mE 0 (.inl false) (if lτ then .inr [] else .inl false) x →
          (aug (node two lτ rτ l t r)).hgt a b p = (node two lτ rτ l t r).hgt a b p := by
        intro x hx hpx
        rcases mE_inr hpx with ⟨-, h'⟩|⟨-, h'⟩|⟨q, rfl, rfl⟩
        · cases h'
        · split_ifs at h'; cases h'; rfl
        · exact h q (by rcases hx with h'|h' <;> simp [h'])
      rcases hp with h'|h'
      · exact go _ (.inl rfl) h'
      · exact go _ (.inr rfl) h'
    · obtain ⟨m, h⟩ := edges_aug t (apex a b) (apex a b) e' he'
      refine ⟨by simp only [aug, edges, List.mem_append, List.mem_map]; exact .inl (.inr ⟨e', m, rfl⟩), ?_⟩
      intro p hp
      have go : ∀ x : E3, (x = e'.1 ∨ x = e'.2) → Sum.inr p = mE 1 (.inr []) (.inr []) x →
          (aug (node two lτ rτ l t r)).hgt a b p = (node two lτ rτ l t r).hgt a b p := by
        intro x hx hpx
        rcases mE_inr hpx with ⟨-, h'⟩|⟨-, h'⟩|⟨q, rfl, rfl⟩
        · cases h'; rfl
        · cases h'; rfl
        · exact h q (by rcases hx with h'|h' <;> simp [h'])
      rcases hp with h'|h'
      · exact go _ (.inl rfl) h'
      · exact go _ (.inr rfl) h'
    · obtain ⟨m, h⟩ := edges_aug r (if rτ then apex a b else b) b e' he'
      refine ⟨by simp only [aug, edges, List.mem_append, List.mem_map]; exact .inr ⟨e', m, rfl⟩, ?_⟩
      intro p hp
      have go : ∀ x : E3, (x = e'.1 ∨ x = e'.2) →
          Sum.inr p = mE 2 (if rτ then .inr [] else .inl true) (.inl true) x →
          (aug (node two lτ rτ l t r)).hgt a b p = (node two lτ rτ l t r).hgt a b p := by
        intro x hx hpx
        rcases mE_inr hpx with ⟨-, h'⟩|⟨-, h'⟩|⟨q, rfl, rfl⟩
        · split_ifs at h'; cases h'; rfl
        · cases h'
        · exact h q (by rcases hx with h'|h' <;> simp [h'])
      rcases hp with h'|h'
      · exact go _ (.inl rfl) h'
      · exact go _ (.inr rfl) h'

end GT
end Q33.P3T

namespace Q33.P3T

/-- Map the three corners of a face. -/
def mF (g : E3 → E3) (f : E3 × E3 × E3) : E3 × E3 × E3 := (g f.1, g f.2.1, g f.2.2)

/-- Sides of a face are edges of `E`, in either orientation. -/
def Sides (E : List (E3 × E3)) (f : E3 × E3 × E3) : Prop :=
  ((f.1, f.2.1) ∈ E ∨ (f.2.1, f.1) ∈ E) ∧ ((f.1, f.2.2) ∈ E ∨ (f.2.2, f.1) ∈ E) ∧
    ((f.2.1, f.2.2) ∈ E ∨ (f.2.2, f.2.1) ∈ E)

namespace GT

/-- Owner faces of the slots whose middle is a face (`two`), bottom, middle,
top, with a flag for genuine triangles of the augmented slot. A middle face of
a pendant slot is owned by the triangle over the left or right edge to `τ`. -/
def ofaces : GT → ℕ → ℕ → List ((E3 × E3 × E3) × Bool)
  | leaf, _, _ => []
  | split two l r, a, b =>
      (if two then [if a = b then (((.inl false : E3), (.inr [] : E3), (.inr [1] : E3)), false)
        else (sortFace a b (.inl false : E3) (.inl true) (.inr []), true)] else []) ++
      (l.ofaces a a).map (fun f => (mF (mE 0 (.inl false) (.inl false)) f.1, f.2)) ++
      (r.ofaces b b).map (fun f => (mF (mE 2 (.inl true) (.inl true)) f.1, f.2))
  | node two lτ rτ l t r, a, b =>
      (if two then [if a = b then
          (if lτ then (((.inl false : E3), (.inr [] : E3), (.inr [0] : E3)), true)
            else (((.inl true : E3), (.inr [] : E3), (.inr [2] : E3)), rτ))
        else (sortFace a b (.inl false : E3) (.inl true) (.inr []), true)] else []) ++
      (l.ofaces a (if lτ then apex a b else a)).map
        (fun f => (mF (mE 0 (.inl false) (if lτ then .inr [] else .inl false)) f.1, f.2)) ++
      (t.ofaces (apex a b) (apex a b)).map (fun f => (mF (mE 1 (.inr []) (.inr [])) f.1, f.2)) ++
      (r.ofaces (if rτ then apex a b else b) b).map
        (fun f => (mF (mE 2 (if rτ then .inr [] else .inl true) (.inl true)) f.1, f.2))

theorem sides_map {E E' : List (E3 × E3)} (g : E3 → E3) {f : E3 × E3 × E3}
    (h : ∀ e ∈ E', mP g e ∈ E) (hf : Sides E' f) : Sides E (mF g f) := by
  obtain ⟨a, b, c⟩ := hf
  refine ⟨?_, ?_, ?_⟩
  · rcases a with a|a
    · exact .inl (h _ a)
    · exact .inr (h _ a)
  · rcases b with b|b
    · exact .inl (h _ b)
    · exact .inr (h _ b)
  · rcases c with c|c
    · exact .inl (h _ c)
    · exact .inr (h _ c)

theorem sides_map' {E E' : List (E3 × E3)} (g : E3 → E3) {f : E3 × E3 × E3}
    (h : ∀ e ∈ E', mP g e ∈ E ∨ (mP g e).swap ∈ E) (hf : Sides E' f) : Sides E (mF g f) := by
  obtain ⟨a, b, c⟩ := hf
  have k : ∀ {x y : E3}, ((x, y) ∈ E' ∨ (y, x) ∈ E') → ((g x, g y) ∈ E ∨ (g y, g x) ∈ E) := by
    intro x y hxy
    rcases hxy with q|q
    · rcases h _ q with q'|q'
      · exact .inl q'
      · exact .inr q'
    · rcases h _ q with q'|q'
      · exact .inr q'
      · exact .inl q'
  exact ⟨k a, k b, k c⟩

theorem aug_own : ∀ (t : GT) (a b : ℕ), ((.inr [], .inl false) : E3 × E3) ∈ (aug t).edges ∧
    ((.inr [], .inl true) : E3 × E3) ∈ (aug t).edges ∧ (aug t).hgt a b [] = apex a b
  | leaf, _, _ => by simp [aug, edges, hgt]
  | split _ _ _, _, _ => by simp [aug, edges, hgt]
  | node _ _ _ _ _ _, _, _ => by simp [aug, edges, hgt]

theorem tri3_map {H H' : E3 → ℕ} (g : E3 → E3) (hH : ∀ x, H (g x) = H' x) {f : E3 × E3 × E3}
    (h : Tri3 H' f) : Tri3 H (mF g f) := by
  unfold Tri3 mF at *; rw [hH, hH, hH]; exact h

theorem sortFace_sides {E : List (E3 × E3)} {a b : ℕ} {P Q T : E3}
    (h1 : (P, Q) ∈ E) (h2 : (T, P) ∈ E) (h3 : (T, Q) ∈ E) : Sides E (sortFace a b P Q T) := by
  unfold sortFace Sides
  split_ifs <;> simp only <;> tauto

/-- **Genuine owner faces** are triangles on three consecutive tracks of the
augmented slot. -/
theorem ofaces_ok : ∀ (t : GT) (a b : ℕ), Bs a b → ∀ f ∈ t.ofaces a b, f.2 = true →
    Tri3 ((aug t).H a b) f.1 ∧ Sides ((aug t).full a b) f.1
  | leaf, _, _, _, f, hf, _ => by simp [ofaces] at hf
  | split two l r, a, b, hab, f, hf, hg => by
    obtain ⟨s1, s2, hm, n1, n2⟩ := apex_bs hab
    have fl : ∀ e ∈ (aug l).full a a, mP (mE 0 (.inl false) (.inl false)) e ∈ (aug (split two l r)).full a b := by
      intro e he
      unfold full at he; simp only [if_true, List.append_nil] at he
      apply List.mem_append_left
      simp only [aug, edges, List.mem_append, List.mem_map]; exact .inl (.inl (.inr ⟨e, he, rfl⟩))
    have fr : ∀ e ∈ (aug r).full b b, mP (mE 2 (.inl true) (.inl true)) e ∈ (aug (split two l r)).full a b := by
      intro e he
      unfold full at he; simp only [if_true, List.append_nil] at he
      apply List.mem_append_left
      simp only [aug, edges, List.mem_append, List.mem_map]; exact .inr ⟨e, he, rfl⟩
    simp only [ofaces, List.mem_append, List.mem_map] at hf
    rcases hf with (hf|⟨f', hf', rfl⟩)|⟨f', hf', rfl⟩
    · split_ifs at hf with h2 h3
      · simp only [List.mem_singleton] at hf; subst hf; simp at hg
      · simp only [List.mem_singleton] at hf; subst hf
        have hab' : Sp a b := (show a = b ∨ Sp a b from hab).resolve_left h3
        refine ⟨(sortFace_tri ((aug (split two l r)).H a b) hab' (P := (.inl false : E3)) (Q := .inl true)
          (T := .inr []) rfl rfl rfl).1, sortFace_sides ?_ ?_ ?_⟩
        · unfold full; rw [if_neg h3]; simp
        · simp [full, aug, edges]
        · simp [full, aug, edges]
      · simp at hf
    · obtain ⟨t1, sd⟩ := ofaces_ok l a a (.inl rfl) f' hf' hg
      exact ⟨tri3_map _ (fun x => by rcases x with (_|_)|_ <;> rfl) t1, sides_map _ fl sd⟩
    · obtain ⟨t1, sd⟩ := ofaces_ok r b b (.inl rfl) f' hf' hg
      exact ⟨tri3_map _ (fun x => by rcases x with (_|_)|_ <;> rfl) t1, sides_map _ fr sd⟩
  | node two lτ rτ l t r, a, b, hab, f, hf, hg => by
    obtain ⟨s1, s2, hm, n1, n2⟩ := apex_bs hab
    have bl : Bs a (if lτ then apex a b else a) := by split_ifs; exact .inr s1; exact .inl rfl
    have br : Bs (if rτ then apex a b else b) b := by split_ifs; exact .inr s2; exact .inl rfl
    have own1 : ((.inr [], .inl false) : E3 × E3) ∈ (aug (node two lτ rτ l t r)).full a b := by
      simp [full, aug, edges]
    have own2 : ((.inr [], .inl true) : E3 × E3) ∈ (aug (node two lτ rτ l t r)).full a b := by
      simp [full, aug, edges]
    have fl : ∀ e ∈ (aug l).full a (if lτ then apex a b else a),
        mP (mE 0 (.inl false) (if lτ then .inr [] else .inl false)) e ∈ (aug (node two lτ rτ l t r)).full a b ∨
        (mP (mE 0 (.inl false) (if lτ then .inr [] else .inl false)) e).swap ∈
          (aug (node two lτ rτ l t r)).full a b := by
      intro e he
      unfold full at he
      rcases List.mem_append.mp he with he|he
      · left; apply List.mem_append_left
        simp only [aug, edges, List.mem_append, List.mem_map]; exact .inl (.inl (.inr ⟨e, he, rfl⟩))
      · cases lτ
        · simp at he
        · simp only [if_true] at he
          rw [if_neg (Ne.symm n1), List.mem_singleton] at he; subst he
          right; simpa [mP, mE] using own1
    have ft : ∀ e ∈ (aug t).full (apex a b) (apex a b),
        mP (mE 1 (.inr []) (.inr [])) e ∈ (aug (node two lτ rτ l t r)).full a b := by
      intro e he
      unfold full at he; simp only [if_true, List.append_nil] at he
      apply List.mem_append_left
      simp only [aug, edges, List.mem_append, List.mem_map]; exact .inl (.inr ⟨e, he, rfl⟩)
    have fr : ∀ e ∈ (aug r).full (if rτ then apex a b else b) b,
        mP (mE 2 (if rτ then .inr [] else .inl true) (.inl true)) e ∈ (aug (node two lτ rτ l t r)).full a b := by
      intro e he
      unfold full at he
      rcases List.mem_append.mp he with he|he
      · apply List.mem_append_left
        simp only [aug, edges, List.mem_append, List.mem_map]; exact .inr ⟨e, he, rfl⟩
      · cases rτ
        · simp at he
        · simp only [if_true] at he
          rw [if_neg n2, List.mem_singleton] at he; subst he
          simpa [mP, mE] using own2
    simp only [ofaces, List.mem_append, List.mem_map] at hf
    rcases hf with ((hf|⟨f', hf', rfl⟩)|⟨f', hf', rfl⟩)|⟨f', hf', rfl⟩
    · split_ifs at hf with h2 h3 h4
      · simp only [List.mem_singleton] at hf; subst hf; subst h3; subst h4
        obtain ⟨-, k2, k3⟩ := aug_own l a (apex a a)
        obtain ⟨k1, -⟩ := aug_own l a (apex a a)
        refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
        · show a + 1 = apex a a; unfold apex; split_ifs <;> omega
        · show apex a a + 1 = (aug l).hgt a (apex a a) []
          rw [k3]; unfold apex; split_ifs <;> omega
        · right; exact own1
        · right; apply List.mem_append_left
          simp only [aug, edges, List.mem_append, List.mem_map]
          exact .inl (.inl (.inr ⟨_, k1, by simp [mP, mE]⟩))
        · right; apply List.mem_append_left
          simp only [aug, edges, List.mem_append, List.mem_map]
          exact .inl (.inl (.inr ⟨_, k2, by simp [mP, mE]⟩))
      · simp only [List.mem_singleton] at hf; subst hf; subst h3
        simp only at hg; subst hg
        obtain ⟨k1, k2, k3⟩ := aug_own r (apex a a) a
        refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
        · show a + 1 = apex a a; unfold apex; split_ifs <;> omega
        · show apex a a + 1 = (aug r).hgt (apex a a) a []
          rw [k3]; unfold apex; split_ifs <;> omega
        · right; exact own2
        · right; apply List.mem_append_left
          simp only [aug, edges, List.mem_append, List.mem_map]
          exact .inr ⟨_, k2, by simp [mP, mE]⟩
        · right; apply List.mem_append_left
          simp only [aug, edges, List.mem_append, List.mem_map]
          exact .inr ⟨_, k1, by simp [mP, mE]⟩
      · simp only [List.mem_singleton] at hf; subst hf
        have hab' : Sp a b := (show a = b ∨ Sp a b from hab).resolve_left h3
        refine ⟨(sortFace_tri ((aug (node two lτ rτ l t r)).H a b) hab' (P := (.inl false : E3))
          (Q := .inl true) (T := .inr []) rfl rfl rfl).1, sortFace_sides ?_ own1 own2⟩
        unfold full; rw [if_neg h3]; simp
      · simp at hf
    · obtain ⟨t1, sd⟩ := ofaces_ok l a _ bl f' hf' hg
      exact ⟨tri3_map _ (fun x => by rcases x with (_|_)|_ <;> (try cases lτ) <;> rfl) t1,
        sides_map' _ fl sd⟩
    · obtain ⟨t1, sd⟩ := ofaces_ok t (apex a b) (apex a b) (.inl rfl) f' hf' hg
      exact ⟨tri3_map _ (fun x => by rcases x with (_|_)|_ <;> rfl) t1, sides_map _ ft sd⟩
    · obtain ⟨t1, sd⟩ := ofaces_ok r _ b br f' hf' hg
      exact ⟨tri3_map _ (fun x => by rcases x with (_|_)|_ <;> (try cases rτ) <;> rfl) t1,
        sides_map _ fr sd⟩

end GT
end Q33.P3T

namespace Q33.P3T

/-- Lexicographic order of faces for a vertex order `lt`. -/
def faceLt' (lt : E3 → E3 → Prop) (f g : E3 × E3 × E3) : Prop :=
  lt f.1 g.1 ∨ (f.1 = g.1 ∧ lt f.2.1 g.2.1) ∨ (f.1 = g.1 ∧ f.2.1 = g.2.1 ∧ lt f.2.2 g.2.2)

/-- The track order for heights `H`. -/
def tlt (H : E3 → ℕ) (x y : E3) : Prop := H x < H y ∨ (H x = H y ∧ bef3 x y)

/-- **Monotone roles**, for genuine triangles of a planar track layout. -/
theorem faces_mono' {H : E3 → ℕ} {E : List (E3 × E3)} (hE : Planar H bef3 E)
    {f g : E3 × E3 × E3} (hf : Tri3 H f ∧ Sides E f) (hg : Tri3 H g ∧ Sides E g)
    (lex : faceLt' (tlt H) f g) :
    (f.1 = g.1 ∨ tlt H f.1 g.1) ∧ (f.2.1 = g.2.1 ∨ tlt H f.2.1 g.2.1) ∧
      (f.2.2 = g.2.2 ∨ tlt H f.2.2 g.2.2) := by
  obtain ⟨⟨f1, f2⟩, fa, fb, fc⟩ := hf
  obtain ⟨⟨g1, g2⟩, ga, gb, gc⟩ := hg
  set E' := E ++ E.map Prod.swap
  have hE' : Planar H bef3 E' := by
    apply planar_mono _ hE
    intro e he
    rcases List.mem_append.mp he with h|h
    · exact .inl h
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp h; exact .inr (by simpa using he')
  have inE : ∀ {x y : E3}, ((x, y) ∈ E ∨ (y, x) ∈ E) → (x, y) ∈ E' := by
    intro x y h
    rcases h with h|h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, h, rfl⟩)
  have same : H f.1 = H g.1 → (f.1 = g.1 ∨ tlt H f.1 g.1) ∧ (f.2.1 = g.2.1 ∨ tlt H f.2.1 g.2.1) ∧
      (f.2.2 = g.2.2 ∨ tlt H f.2.2 g.2.2) := by
    intro h
    have hm : H f.2.1 = H g.2.1 := by omega
    have ht : H f.2.2 = H g.2.2 := by omega
    have lex' : bef3 f.1 g.1 ∨ (f.1 = g.1 ∧ bef3 f.2.1 g.2.1) ∨
        (f.1 = g.1 ∧ f.2.1 = g.2.1 ∧ bef3 f.2.2 g.2.2) := by
      rcases lex with q|⟨q1, q|q⟩|⟨q1, q2, q|q⟩
      · rcases q with q|q; omega; exact .inl q.2
      · omega
      · exact .inr (.inl ⟨q1, q.2⟩)
      · omega
      · exact .inr (.inr ⟨q1, q2, q.2⟩)
    obtain ⟨r1, r2, r3⟩ := roles_mono hE' (fun x y _ hxy => bef3_total x y hxy) (inE fa) (inE fb)
      (inE fc) (inE ga) (inE gb) (inE gc) h hm ht lex'
    exact ⟨r1.imp id (fun q => .inr ⟨h, q⟩), r2.imp id (fun q => .inr ⟨hm, q⟩),
      r3.imp id (fun q => .inr ⟨ht, q⟩)⟩
  by_cases h : H f.1 = H g.1
  · exact same h
  · have hlt : H f.1 < H g.1 := by
      rcases lex with q|⟨q, -⟩|⟨q, -⟩
      · rcases q with q|q
        · exact q
        · exact absurd q.1 h
      · exact absurd (congrArg H q) h
      · exact absurd (congrArg H q) h
    exact ⟨.inr (.inl hlt), .inr (.inl (by omega)), .inr (.inl (by omega))⟩

namespace GC

/-- The augmented component. -/
def aug (C : GC) : GC := ⟨fun k => (C.c k).aug⟩

/-- Owner faces of a component. -/
def ofaces (C : GC) : List ((E3 × E3 × E3) × Bool) :=
  ((C.c 0).ofaces 0 0).map (fun f => (mF (mE 0 (.inr []) (.inr [])) f.1, f.2)) ++
  ((C.c 1).ofaces 0 0).map (fun f => (mF (mE 1 (.inr []) (.inr [])) f.1, f.2)) ++
  ((C.c 2).ofaces 0 0).map (fun f => (mF (mE 2 (.inr []) (.inr [])) f.1, f.2))

theorem ofaces_ok (C : GC) : ∀ f ∈ C.ofaces, f.2 = true → Tri3 C.aug.H f.1 ∧ Sides C.aug.edges f.1 := by
  have slot : ∀ k : Fin 3, ∀ f ∈ (C.c k).ofaces 0 0, f.2 = true →
      Tri3 C.aug.H (mF (mE k (.inr []) (.inr [])) f.1) ∧ Sides C.aug.edges (mF (mE k (.inr []) (.inr [])) f.1) := by
    intro k f hf hg
    obtain ⟨t1, sd⟩ := GT.ofaces_ok (C.c k) 0 0 (.inl rfl) f hf hg
    refine ⟨GT.tri3_map _ (fun x => by rcases x with (_|_)|_ <;> rfl) t1, GT.sides_map _ ?_ sd⟩
    intro e he
    unfold GT.full at he; simp only [if_true, List.append_nil] at he
    simp only [edges, aug, List.mem_append, List.mem_map]
    fin_cases k
    · exact .inl (.inl ⟨e, he, rfl⟩)
    · exact .inl (.inr ⟨e, he, rfl⟩)
    · exact .inr ⟨e, he, rfl⟩
  intro f hf hg
  simp only [ofaces, List.mem_append, List.mem_map] at hf
  rcases hf with (⟨f', hf', rfl⟩|⟨f', hf', rfl⟩)|⟨f', hf', rfl⟩
  · exact slot 0 f' hf' hg
  · exact slot 1 f' hf' hg
  · exact slot 2 f' hf' hg

/-- **Monotone roles of genuine owner faces** along the lexicographic face order. -/
theorem faces_mono (C : GC) {f g : (E3 × E3 × E3) × Bool} (hf : f ∈ C.ofaces) (hg : g ∈ C.ofaces)
    (gf : f.2 = true) (gg : g.2 = true) (lex : faceLt' (tlt C.aug.H) f.1 g.1) :
    (f.1.1 = g.1.1 ∨ tlt C.aug.H f.1.1 g.1.1) ∧ (f.1.2.1 = g.1.2.1 ∨ tlt C.aug.H f.1.2.1 g.1.2.1) ∧
      (f.1.2.2 = g.1.2.2 ∨ tlt C.aug.H f.1.2.2 g.1.2.2) :=
  faces_mono' C.aug.planar (C.ofaces_ok f hf gf) (C.ofaces_ok g hg gg) lex

end GC
end Q33.P3T
