import Q33.PhaseC.TripodStep

/-!
# Sperner's condition from the boundary list

For a region `s` bounded by `B` (`D₂ s = listChain B.L`), the number (mod 2)
of boundary darts of `s` whose ends have different colours equals the number
of such darts along the list `B.L` (`sperner_count`). A boundary list made of
three nonempty runs of distinct constant colours has exactly three such
darts, which is the hypothesis of `tripod_split`.
-/
namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G)

omit [Fintype V] in
theorem ind_cons {b x : G.Dart} {t : List G.Dart} (hb : b ∉ t) :
    (if x ∈ b :: t then (1 : F2) else 0) = (if x = b then 1 else 0) + (if x ∈ t then 1 else 0) := by
  by_cases h1 : x = b
  · subst h1; simp [hb]
  · simp [h1]

omit [Fintype V] in
theorem listChain_apply_nodup {L : List G.Dart} (nd : L.Nodup) (d : G.Dart) :
    listChain L d = (if d ∈ L then 1 else 0) + (if d.symm ∈ L then 1 else 0) := by
  induction L with
  | nil => simp [listChain]
  | cons b t ih =>
    rw [List.nodup_cons] at nd
    have step : listChain (b :: t) d = pairf b d + listChain t d := by
      simp [listChain]
    rw [step, ih nd.2, ind_cons nd.1, ind_cons nd.1]
    have e1 : pairf b d = (if d = b then 1 else 0) + (if d.symm = b then 1 else 0) := by
      simp only [pairf, Pi.add_apply, Pi.single_apply]
      congr 1
      by_cases h : d = b.symm
      · subst h; simp [Dart.symm_symm]
      · have : d.symm ≠ b := fun e => h (by rw [← e, Dart.symm_symm])
        simp [h, this]
    rw [e1]; ring

/-- **Sperner's count on the boundary list.** -/
theorem sperner_count {s : G.Dart → F2} {L : List G.Dart} (hsL : D2 s = listChain L)
    (nd : L.Nodup) (arc : V → Fin 3) :
    (∑ d : G.Dart, if s d = 1 ∧ s d.symm = 0 ∧ arc d.fst ≠ arc d.snd then (1 : F2) else 0) =
      (L.map fun d => if arc d.fst ≠ arc d.snd then (1 : F2) else 0).sum := by
  let bich : G.Dart → F2 := fun d => if arc d.fst ≠ arc d.snd then 1 else 0
  have bs : ∀ d, bich d.symm = bich d := fun d => by
    simp only [bich, Dart.symm_toProd, Prod.fst_swap, Prod.snd_swap, ne_comm]
  let w : G.Dart → F2 := fun d => if s d = 1 ∧ s d.symm = 0 then 1 else 0
  let u : G.Dart → F2 := fun d => if d ∈ L then 1 else 0
  have hw : ∀ d, w d + w d.symm = D2 s d := by
    intro d
    change _ = s d + s d.symm
    simp only [w, Dart.symm_symm]
    rcases F2_cases (s d) with a|a <;> rcases F2_cases (s d.symm) with b|b <;> simp [a, b] <;> decide
  have hu : ∀ d, u d + u d.symm = D2 s d := by
    intro d; rw [hsL, listChain_apply_nodup nd]
  have lhs : (∑ d : G.Dart, if s d = 1 ∧ s d.symm = 0 ∧ arc d.fst ≠ arc d.snd then (1 : F2) else 0) =
      ∑ d, w d * bich d := by
    refine Finset.sum_congr rfl (fun d _ => ?_)
    simp only [w, bich]
    by_cases h1 : s d = 1 ∧ s d.symm = 0 <;> by_cases h2 : arc d.fst ≠ arc d.snd <;>
      simp [h1, h2, and_assoc] <;> tauto
  have rhs : (L.map fun d => if arc d.fst ≠ arc d.snd then (1 : F2) else 0).sum =
      ∑ d, u d * bich d := by
    simp only [u, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    have : (Finset.univ.filter fun x => x ∈ L) = L.toFinset := by ext; simp
    rw [this, List.sum_toFinset _ nd]
  rw [lhs, rhs]
  have zero : (∑ d : G.Dart, (w d + u d) * bich d) = 0 := by
    apply Finset.sum_ninvolution Dart.symm
    · intro d
      rw [bs, ← add_mul]
      have : w d + u d + (w d.symm + u d.symm) = 0 := by
        have a := hw d; have b := hu d
        have t : ∀ x y z : F2, x + y + z + (x + z + y) = 0 := by decide
        calc w d + u d + (w d.symm + u d.symm) = (w d + w d.symm) + (u d + u d.symm) := by ring
          _ = D2 s d + D2 s d := by rw [a, b]
          _ = 0 := (by decide : ∀ t : F2, t + t = 0) _
      rw [this, zero_mul]
    · intro d _; exact d.symm_ne
    · intro d; exact Finset.mem_univ _
    · intro d; exact Dart.symm_symm d
  simp only [add_mul, Finset.sum_add_distrib] at zero
  exact (by decide : ∀ a b : F2, a + b = 0 → a = b) _ _ zero

omit [Fintype V] in
/-- A run of constant colour `k` ending at a vertex of colour `k'`. -/
theorem run_sum (arc : V → Fin 3) {P : List G.Dart} (hne : P ≠ [])
    (ch : P.Chain' fun d e : G.Dart => d.snd = e.fst) {k k' : Fin 3}
    (hk : ∀ x ∈ P, arc x.fst = k) (hl : arc (P.getLast hne).snd = k') :
    (P.map fun d => if arc d.fst ≠ arc d.snd then (1 : F2) else 0).sum =
      if k ≠ k' then 1 else 0 := by
  induction P with
  | nil => exact absurd rfl hne
  | cons x t ih =>
    cases t with
    | nil =>
      simp only [List.getLast_singleton] at hl
      simp [hk x (List.mem_singleton_self _), hl]
    | cons y t' =>
      rw [List.chain'_cons] at ch
      have hx := hk x List.mem_cons_self
      have hy := hk y (List.mem_cons_of_mem _ List.mem_cons_self)
      have e : arc x.snd = k := by rw [ch.1]; exact hy
      rw [List.map_cons, List.sum_cons, ih (List.cons_ne_nil _ _) ch.2
        (fun z hz => hk z (List.mem_cons_of_mem _ hz)) (by rwa [List.getLast_cons] at hl)]
      simp [hx, e]

omit [Fintype V] in
/-- **Three coloured arcs.** -/
theorem three_runs (arc : V → Fin 3) {A B C : List G.Dart} (hA : A ≠ []) (hB : B ≠ [])
    (hC : C ≠ []) (ch : (A ++ B ++ C).Chain' fun d e : G.Dart => d.snd = e.fst)
    (wrap : (C.getLast hC).snd = (A.head hA).fst) {a b c : Fin 3}
    (ha : ∀ x ∈ A, arc x.fst = a) (hb : ∀ x ∈ B, arc x.fst = b) (hc : ∀ x ∈ C, arc x.fst = c)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    ((A ++ B ++ C).map fun d => if arc d.fst ≠ arc d.snd then (1 : F2) else 0).sum = 1 := by
  rw [List.append_assoc, List.chain'_append] at ch
  obtain ⟨cA, cBC, jA⟩ := ch
  rw [List.chain'_append] at cBC
  obtain ⟨cB, cC, jB⟩ := cBC
  have lA : arc (A.getLast hA).snd = b := by
    rw [jA (A.getLast hA) (by rw [List.getLast?_eq_getLast hA]; rfl) (B.head hB)
      (by rw [List.head?_append, List.head?_eq_head hB]; rfl)]
    exact hb _ (List.head_mem hB)
  have lB : arc (B.getLast hB).snd = c := by
    rw [jB (B.getLast hB) (by rw [List.getLast?_eq_getLast hB]; rfl) (C.head hC)
      (by rw [List.head?_eq_head hC]; rfl)]
    exact hc _ (List.head_mem hC)
  have lC : arc (C.getLast hC).snd = a := by rw [wrap]; exact ha _ (List.head_mem hA)
  rw [List.map_append, List.map_append, List.sum_append, List.sum_append,
    run_sum arc hA cA ha lA, run_sum arc hB cB hb lB, run_sum arc hC cC hc lC]
  simp [hab, hbc, hca]
  decide

end Q33.PhaseC
