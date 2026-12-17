import Q33.PhaseB.Pattern

/-!
# Phase B.2: `lem:new-admissible-ports` and the Phase A data

The port order `Ports.rank` is the rule of `sec:new-path-reordering`.
This file proves

* `Ports.levelPorts`: `lem:new-admissible-ports`(i);
* `Ports.bindingPorts`: `lem:new-admissible-ports`(ii), including the
  argument that the binding edges of one child cannot span an entire
  intervening port (`Ports.noSpan`, which uses the full rotation);
* `Ports.toData`: the Phase A data with `port v = rank (tri v) (path v)`.
-/
namespace Q33.PhaseB.Ports
open Classical

variable {V : Type} {G : SimpleGraph V} (P : Ports G)

theorem cover3 {a b c : Fin 3} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (p : Fin 3) :
    p = a ∨ p = b ∨ p = c := by
  have := Fin.val_ne_of_ne ab; have := Fin.val_ne_of_ne ac; have := Fin.val_ne_of_ne bc
  have := a.isLt; have := b.isLt; have := c.isLt; have := p.isLt
  rcases (by omega : p.val = a.val ∨ p.val = b.val ∨ p.val = c.val) with h|h|h
  · exact .inl (Fin.ext h)
  · exact .inr (.inl (Fin.ext h))
  · exact .inr (.inr (Fin.ext h))

theorem rank_full {u : P.T} {X : Side} (h : P.Full u X) : P.rank u = P.rankIn u X := by
  funext p
  unfold rank
  cases X with
  | t => rw [if_pos h]
  | mb =>
    rw [if_neg (fun ht => P.atMostOne u ht h), if_pos h]

theorem rankIn_zero {u : P.T} {X : Side} {p : Fin 3} (h : P.rankIn u X p = 0) :
    p = P.beta u X := by
  unfold rankIn at h
  split_ifs at h with h1 h2
  · exact h1
  · exact absurd h (by decide)
  · exact absurd h (by decide)

theorem rankIn_one {u : P.T} {X : Side} {p : Fin 3} (h : P.rankIn u X p = 1) :
    p = P.alpha u X := by
  unfold rankIn at h
  split_ifs at h with h1 h2
  · exact absurd h (by decide)
  · exact h2
  · exact absurd h (by decide)

theorem rankIn_two {u : P.T} {X : Side} {p : Fin 3} (h : P.rankIn u X p = 2) :
    p ≠ P.alpha u X ∧ p ≠ P.beta u X := by
  unfold rankIn at h
  split_ifs at h with h1 h2
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact ⟨h2, h1⟩

theorem rankIn_inj {u : P.T} {X : Side} (hF : P.Full u X) : Function.Injective (P.rankIn u X) := by
  have ne := (P.beta_spec hF).2.1
  intro p q h
  have cases : ∀ v : Fin 3, v = 0 ∨ v = 1 ∨ v = 2 := by decide
  rcases cases (P.rankIn u X p) with hp|hp|hp
  · exact (P.rankIn_zero hp).trans (P.rankIn_zero (h ▸ hp)).symm
  · exact (P.rankIn_one hp).trans (P.rankIn_one (h ▸ hp)).symm
  · obtain ⟨pa, pb⟩ := P.rankIn_two hp
    obtain ⟨qa, qb⟩ := P.rankIn_two (h ▸ hp)
    rcases cover3 (Ne.symm ne) (Ne.symm pa) (Ne.symm pb) q with e|e|e
    · exact absurd e qa
    · exact absurd e qb
    · exact e.symm

theorem rank_inj (u : P.T) : Function.Injective (P.rank u) := by
  by_cases ht : P.Full u Side.t
  · rw [P.rank_full ht]; exact P.rankIn_inj ht
  · by_cases hm : P.Full u Side.mb
    · rw [P.rank_full hm]; exact P.rankIn_inj hm
    · intro p q h
      simp only [rank, if_neg ht, if_neg hm] at h
      exact h

/-- Three incidences with pairwise distinct ports make an interval full. -/
theorem full_of_three {u : P.T} {X : Side} {a₁ b₁ a₂ b₂ a₃ b₃ : V}
    (h₁ : P.InI u X a₁ b₁) (h₂ : P.InI u X a₂ b₂) (h₃ : P.InI u X a₃ b₃)
    (n₁₂ : P.path a₁ ≠ P.path a₂) (n₁₃ : P.path a₁ ≠ P.path a₃) (n₂₃ : P.path a₂ ≠ P.path a₃) :
    P.Full u X := by
  intro p
  rcases cover3 n₁₂ n₁₃ n₂₃ p with h|h|h
  · exact ⟨a₁, b₁, h₁, h.symm⟩
  · exact ⟨a₂, b₂, h₂, h.symm⟩
  · exact ⟨a₃, b₃, h₃, h.symm⟩

/-- The incidence leaves its tripod. -/
theorem inRot_of {a b : V} (e : G.Adj a b) (n : P.tri b ≠ P.tri a) : P.InRot a b :=
  ⟨e, .inl (Ne.symm n)⟩

/-- Distinct ports in the order of `rank`. -/
theorem paths_of_ranks {u : P.T} {a₁ a₂ a₃ : V} (h₁ : P.rank u (P.path a₁) = 0)
    (h₂ : P.rank u (P.path a₂) = 1) (h₃ : P.rank u (P.path a₃) = 2) :
    P.path a₁ ≠ P.path a₂ ∧ P.path a₁ ≠ P.path a₃ ∧ P.path a₂ ≠ P.path a₃ := by
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · rw [e, h₂] at h₁; exact absurd h₁ (by decide)
  · rw [e, h₃] at h₁; exact absurd h₁ (by decide)
  · rw [e, h₃] at h₂; exact absurd h₂ (by decide)

/-! ### `lem:new-admissible-ports`(i) -/

/-- The first incidence of `I_X(u)` to a given tripod precedes every other. -/
theorem first_to {u : P.T} {X : Side} {a b : V} (h : P.InI u X a b) :
    ∃ c d, P.InI u X c d ∧ P.tri d = P.tri b ∧
      ∀ c' d', P.InI u X c' d' → P.tri d' = P.tri b → P.tpos u X c d ≤ P.tpos u X c' d' := by
  obtain ⟨⟨c, d, i, r, t⟩, m⟩ := P.minPos_spec (R := fun _ d => P.tri d = P.tri b) ⟨a, b, h, rfl⟩
  exact ⟨c, d, i, r, fun c' d' i' r' => t ▸ m c' d' i' r'⟩

/-- **`lem:new-admissible-ports`(i).** -/
theorem levelPorts {u : P.T} {X : Side} {xβ yβ xα yα xγ yγ : V}
    (eβ : G.Adj xβ yβ) (eγ : G.Adj xγ yγ)
    (iβ : P.InI u X xβ yβ) (iα : P.InI u X xα yα) (iγ : P.InI u X xγ yγ)
    (cγ : P.cls xγ yγ eγ = P.cls xβ yβ eβ) (hQ : (P.cls xβ yβ eβ).val < 2)
    (rβ : P.rank u (P.path xβ) = 0) (rα : P.rank u (P.path xα) = 1)
    (rγ : P.rank u (P.path xγ) = 2) (nβ : P.tri yβ ≠ u) (nγ : P.tri yγ ≠ u)
    (nβγ : P.tri yβ ≠ P.tri yγ) : P.pos (P.tri yβ) < P.pos (P.tri yγ) := by
  obtain ⟨d12, d13, d23⟩ := P.paths_of_ranks rβ rα rγ
  have hF := P.full_of_three iβ iα iγ d12 d13 d23
  rw [P.rank_full hF] at rβ rγ
  have pβ := P.rankIn_zero rβ
  obtain ⟨gα, gβ⟩ := P.rankIn_two rγ
  have lt := P.beta_lt_gamma hF iβ pβ iγ gα gβ
  have tu : P.tri xβ = u := iβ.2.1
  have lvβ : P.lev u = P.lev (P.tri yβ) := by
    rw [← tu]; exact P.level_lev _ _ eβ (by rw [tu]; exact Ne.symm nβ) hQ
  have lvγ : P.lev u = P.lev (P.tri yγ) := by
    rw [← tu, ← iγ.2.1.trans tu.symm]
    exact P.level_lev _ _ eγ (by rw [iγ.2.1]; exact Ne.symm nγ) (cγ ▸ hQ)
  obtain ⟨c₁, d₁, i₁, t₁, m₁⟩ := P.first_to iβ
  obtain ⟨c₂, d₂, i₂, t₂, m₂⟩ := P.first_to iγ
  have tc₁ : P.tri c₁ = u := i₁.2.1
  have tc₂ : P.tri c₂ = u := i₂.2.1
  have f1 := m₁ _ _ iβ rfl
  have lt12 : P.tpos u X c₁ d₁ < P.tpos u X c₂ d₂ := by
    by_contra h
    push_neg at h
    have ne : P.tpos u X c₂ d₂ ≠ P.tpos u X c₁ d₁ := by
      intro e
      have := P.same_dart i₂.1 i₁.1 tc₂ tc₁ e
      exact nβγ (by rw [← t₁, ← t₂, this.2])
    have := P.level_contig X c₂ d₂ c₁ d₁ xγ yγ i₂.1.1 i₁.1.1 eγ (tc₁.trans tc₂.symm)
      (iγ.2.1.trans tc₂.symm) (by rw [t₂, tc₂]; exact nγ) (by rw [t₁, tc₂]; exact nβ)
      (by rw [t₂, tc₂]; exact lvγ.symm) (by rw [t₁, tc₂]; exact lvβ.symm) t₂.symm
      (by rw [tc₂]; omega) (by rw [tc₂]; omega) (by rw [tc₂]; exact iγ.2.2.2)
    exact nβγ (by rw [← t₁, ← t₂, this])
  have par₁ := P.cls_par xβ yβ c₁ d₁ eβ i₁.1.1 (tc₁.trans tu.symm) t₁
    (by rw [tu]; exact Ne.symm nβ)
  have par₂ := P.cls_par xγ yγ c₂ d₂ eγ i₂.1.1 (tc₂.trans iγ.2.1.symm) t₂
    (by rw [iγ.2.1]; exact Ne.symm nγ)
  have key := P.level_first X c₁ d₁ c₂ d₂ i₁.1.1 i₂.1.1 (tc₂.trans tc₁.symm)
    (by rw [tc₁, t₁]; exact Ne.symm nβ) (by rw [tc₁, t₂]; exact Ne.symm nγ)
    (by rw [tc₁, t₁]; exact lvβ.symm) (by rw [tc₁, t₂]; exact lvγ.symm)
    (par₂.trans (cγ.trans par₁.symm)) (par₁ ▸ hQ) (by rw [t₁, t₂]; exact nβγ)
    (by rw [tc₁]; exact i₂.2.2.2)
    (fun c d e tc td lv tl => by
      rw [tc₁] at tc tl lv ⊢
      exact m₁ c d ⟨P.inRot_of e (by rw [td, t₁, tc]; exact nβ), tc, lv, tl⟩ (td.trans t₁))
    (fun c d e tc td lv tl => by
      rw [tc₁] at tc tl lv ⊢
      exact m₂ c d ⟨P.inRot_of e (by rw [td, t₂, tc]; exact nγ), tc, lv, tl⟩ (td.trans t₂))
    (by rw [tc₁]; exact lt12)
  rw [t₁, t₂] at key
  exact key

/-! ### `lem:new-admissible-ports`(ii) -/

/-- The first incidence of `I_X(u)` in the queue `Q` to a given child
component. -/
theorem first_comp {u : P.T} {X : Side} {Q : Fin 5} {a b : V} (h : P.InI u X a b)
    (e : G.Adj a b) (hl : P.lev (P.tri b) = P.lev u + 1) (hc : P.cls a b e = Q) :
    ∃ c d, ∃ f : G.Adj c d, P.InI u X c d ∧ P.lev (P.tri d) = P.lev u + 1 ∧
      P.comp (P.tri d) = P.comp (P.tri b) ∧ P.cls c d f = Q ∧
      ∀ c' d' (f' : G.Adj c' d'), P.InI u X c' d' → P.lev (P.tri d') = P.lev u + 1 →
        P.comp (P.tri d') = P.comp (P.tri b) → P.cls c' d' f' = Q →
        P.tpos u X c d ≤ P.tpos u X c' d' := by
  obtain ⟨⟨c, d, i, ⟨l, k, f, q⟩, t⟩, m⟩ := P.minPos_spec
    (R := fun c d => P.lev (P.tri d) = P.lev u + 1 ∧ P.comp (P.tri d) = P.comp (P.tri b) ∧
      ∃ f : G.Adj c d, P.cls c d f = Q) ⟨a, b, h, hl, rfl, e, hc⟩
  exact ⟨c, d, f, i, l, k, q, fun c' d' f' i' l' k' q' => t ▸ m c' d' i' ⟨l', k', f', q'⟩⟩

/-- **The binding edges of one child cannot span an entire port.** If two
incidences of one binding queue to one child component enclose an incidence
of a third port, the whole block of that port lies in the sector between
them. The port has an edge to a level at most that of `u`
(`Ports.port_low`, using the full rotation), contradicting `Ports.sector`. -/
theorem noSpan {u : P.T} {X : Side} {f₁ f₂ g₁ g₂ h₁ h₂ : V}
    (ef : G.Adj f₁ f₂) (eg : G.Adj g₁ g₂) (if_ : P.InI u X f₁ f₂) (ig : P.InI u X g₁ g₂)
    (lf : P.lev (P.tri f₂) = P.lev u + 1) (lg : P.lev (P.tri g₂) = P.lev u + 1)
    (cc : P.comp (P.tri g₂) = P.comp (P.tri f₂)) (qq : P.cls g₁ g₂ eg = P.cls f₁ f₂ ef)
    (ih : P.InI u X h₁ h₂) (pf : P.path h₁ ≠ P.path f₁) (pg : P.path h₁ ≠ P.path g₁)
    (lt1 : P.tpos u X f₁ f₂ < P.tpos u X h₁ h₂) (lt2 : P.tpos u X h₁ h₂ < P.tpos u X g₁ g₂) :
    False := by
  have tf : P.tri f₁ = u := if_.2.1
  have inside := (P.S_arc u X (P.path h₁)).inside (P.S_of_inI ih)
    (fun s => pf ((P.S_iff if_ _).mp s).symm) (fun s => pg ((P.S_iff ig _).mp s).symm)
    lt1 lt2 (P.tpos_lt' ig.1 ig.2.1)
  obtain ⟨a', b', e', ta, pa, nb, lb⟩ := P.port_low h₁
  have ta' : P.tri a' = u := ta.trans ih.2.1
  have r' : P.InRot a' b' := P.inRot_of e' (by rw [ta]; exact nb)
  have sk := P.S_of (X := X) r' ta'
  rw [pa] at sk
  obtain ⟨k1, k2⟩ := inside _ (P.tpos_lt' r' ta') sk
  have := P.sector X f₁ f₂ g₁ g₂ a' b' ef eg (ig.2.1.trans tf.symm) (by rw [tf]; exact lf)
    (by rw [tf]; exact lg) cc qq (by rw [tf]; exact ig.2.2.2) e' (ta'.trans tf.symm)
    (by rw [tf, ← ta', ta]; exact nb) (by rw [tf]; omega) (by rw [tf]; omega)
  rw [tf] at this
  rw [ih.2.1] at lb
  omega

/-- **`lem:new-admissible-ports`(ii).** With `β ≺_u α ≺_u γ`, the child
components `C_γ ⪯ C_α ⪯ C_β` cannot occur in this order. -/
theorem bindingPorts {u : P.T} {X : Side} {xβ yβ xα yα xγ yγ : V}
    (eβ : G.Adj xβ yβ) (eα : G.Adj xα yα) (eγ : G.Adj xγ yγ)
    (iβ : P.InI u X xβ yβ) (iα : P.InI u X xα yα) (iγ : P.InI u X xγ yγ)
    (cα : P.cls xα yα eα = P.cls xβ yβ eβ) (cγ : P.cls xγ yγ eγ = P.cls xβ yβ eβ)
    (lβ : P.lev (P.tri yβ) = P.lev u + 1) (lα : P.lev (P.tri yα) = P.lev u + 1)
    (lγ : P.lev (P.tri yγ) = P.lev u + 1)
    (rβ : P.rank u (P.path xβ) = 0) (rα : P.rank u (P.path xα) = 1)
    (rγ : P.rank u (P.path xγ) = 2) :
    ¬ (P.comp (P.tri yγ) ≤ P.comp (P.tri yα) ∧ P.comp (P.tri yα) ≤ P.comp (P.tri yβ)) := by
  obtain ⟨d12, d13, d23⟩ := P.paths_of_ranks rβ rα rγ
  have hF := P.full_of_three iβ iα iγ d12 d13 d23
  rw [P.rank_full hF] at rβ rα rγ
  have pβ := P.rankIn_zero rβ
  have pα := P.rankIn_one rα
  obtain ⟨gα, gβ⟩ := P.rankIn_two rγ
  obtain ⟨⟨a₁, b₁, i₁, t₁, pb₁⟩, ne, mβ⟩ := P.beta_spec hF
  have B0 : ∀ c d, P.InI u X c d → P.path c = P.beta u X →
      P.tpos u X a₁ b₁ ≤ P.tpos u X c d := fun c d i pc => by
    rw [t₁]; exact mβ c d i (by rw [pc]; exact ne)
  have tu : P.tri xβ = u := iβ.2.1
  -- the first incidences to the three child components
  obtain ⟨fβ₁, fβ₂, efβ, ifβ, lfβ, kfβ, qfβ, mfβ⟩ := P.first_comp iβ eβ lβ rfl
  obtain ⟨fα₁, fα₂, efα, ifα, lfα, kfα, qfα, mfα⟩ := P.first_comp iα eα lα cα
  obtain ⟨fγ₁, fγ₂, efγ, ifγ, lfγ, kfγ, qfγ, mfγ⟩ := P.first_comp iγ eγ lγ cγ
  have leβ := mfβ xβ yβ eβ iβ lβ rfl rfl
  have leα := mfα xα yα eα iα lα rfl cα
  have leγ := mfγ xγ yγ eγ iγ lγ rfl cγ
  have dist : ∀ {c d c' d'}, P.InI u X c d → P.InI u X c' d' → P.path c ≠ P.path c' →
      P.tpos u X c d ≠ P.tpos u X c' d' := fun i i' n e =>
    n (by rw [(P.same_dart i.1 i'.1 i.2.1 i'.2.1 e).1])
  -- (G1) the component of `γ` does not start among the initial `α` incidences
  have G1 : ¬ (P.path fγ₁ = P.alpha u X ∧ P.tpos u X fγ₁ fγ₂ < P.tpos u X a₁ b₁) := by
    rintro ⟨pf, lt⟩
    have := P.beta_lt_gamma hF i₁ pb₁ iγ gα gβ
    exact P.noSpan efγ eγ ifγ iγ lfγ lγ kfγ.symm (cγ.trans qfγ.symm) i₁
      (by rw [pb₁, pf]; exact ne) (by rw [pb₁]; exact Ne.symm gβ) lt this
  -- (G2) the component of `α` does not start at `β`
  have G2 : P.path fα₁ ≠ P.beta u X := by
    intro pf
    have lt : P.tpos u X fα₁ fα₂ < P.tpos u X xα yα :=
      lt_of_le_of_ne leα (dist ifα iα (by rw [pf, pα]; exact ne))
    have q1 := P.beta_lt_gamma hF ifα pf iγ gα gβ
    have q2 : P.tpos u X xγ yγ < P.tpos u X xα yα := by
      by_contra h
      push_neg at h
      have h' := lt_of_le_of_ne h (dist iα iγ (by rw [pα]; exact Ne.symm gα))
      have := P.alpha_split hF iα pα iγ gα gβ h'
      have := B0 _ _ ifα pf
      rw [← t₁] at *
      omega
    exact P.noSpan efα eα ifα iα lfα lα kfα.symm (cα.trans qfα.symm) iγ
      (by rw [pf]; exact gβ) (by rw [pα]; exact gα) q1 q2
  -- (G3) the component of `β` starts among the initial `α` incidences or at `β`
  have G3 : (P.path fβ₁ = P.alpha u X ∧ P.tpos u X fβ₁ fβ₂ < P.tpos u X a₁ b₁) ∨
      P.path fβ₁ = P.beta u X := by
    by_contra h
    push_neg at h
    obtain ⟨h1, h2⟩ := h
    by_cases pf : P.path fβ₁ = P.alpha u X
    · have le := h1 pf
      have lt : P.tpos u X a₁ b₁ < P.tpos u X fβ₁ fβ₂ :=
        lt_of_le_of_ne le (dist i₁ ifβ (by rw [pb₁, pf]; exact ne))
      have q : P.tpos u X xγ yγ < P.tpos u X fβ₁ fβ₂ := by
        by_contra h
        push_neg at h
        have h' := lt_of_le_of_ne h (dist ifβ iγ (by rw [pf]; exact Ne.symm gα))
        have := P.alpha_split hF ifβ pf iγ gα gβ h'
        rw [← t₁] at this
        omega
      have := P.beta_lt_gamma hF iβ pβ iγ gα gβ
      omega
    · have := P.beta_lt_gamma hF iβ pβ ifβ pf h2
      omega
  -- comparing first incidences of the components
  have order : ∀ {c₁ c₂ d₁ d₂} (e₁ : G.Adj c₁ d₁) (e₂ : G.Adj c₂ d₂), P.InI u X c₁ d₁ →
      P.InI u X c₂ d₂ → P.lev (P.tri d₁) = P.lev u + 1 → P.lev (P.tri d₂) = P.lev u + 1 →
      P.cls c₁ d₁ e₁ = P.cls xβ yβ eβ → P.cls c₂ d₂ e₂ = P.cls xβ yβ eβ →
      (∀ c' d' (f' : G.Adj c' d'), P.InI u X c' d' → P.lev (P.tri d') = P.lev u + 1 →
        P.comp (P.tri d') = P.comp (P.tri d₁) → P.cls c' d' f' = P.cls xβ yβ eβ →
        P.tpos u X c₁ d₁ ≤ P.tpos u X c' d') →
      (∀ c' d' (f' : G.Adj c' d'), P.InI u X c' d' → P.lev (P.tri d') = P.lev u + 1 →
        P.comp (P.tri d') = P.comp (P.tri d₂) → P.cls c' d' f' = P.cls xβ yβ eβ →
        P.tpos u X c₂ d₂ ≤ P.tpos u X c' d') →
      P.tpos u X c₁ d₁ < P.tpos u X c₂ d₂ → P.comp (P.tri d₁) < P.comp (P.tri d₂) := by
    intro c₁ c₂ d₁ d₂ e₁ e₂ i₁ i₂ l₁ l₂ q₁ q₂ m₁ m₂ lt
    have tc₁ : P.tri c₁ = u := i₁.2.1
    by_cases eq : P.comp (P.tri d₁) = P.comp (P.tri d₂)
    · have := m₂ c₁ d₁ e₁ i₁ l₁ eq q₁
      omega
    · have key := P.binding_first X c₁ d₁ c₂ d₂ e₁ e₂ (i₂.2.1.trans tc₁.symm)
        (by rw [tc₁]; exact l₁) (by rw [tc₁]; exact l₂) (q₂.trans q₁.symm) eq
        (by rw [tc₁]; exact i₂.2.2.2)
        (fun c d f tc ld cd qd tl => by
          rw [tc₁] at tc ld tl ⊢
          exact m₁ c d f ⟨P.inRot_of f (fun h => by rw [h, tc] at ld; omega), tc,
            by omega, tl⟩ ld cd (qd.trans q₁))
        (fun c d f tc ld cd qd tl => by
          rw [tc₁] at tc ld tl ⊢
          exact m₂ c d f ⟨P.inRot_of f (fun h => by rw [h, tc] at ld; omega), tc,
            by omega, tl⟩ ld cd (qd.trans q₁))
        (by rw [tc₁]; exact lt)
      exact key
  rintro ⟨h1, h2⟩
  by_cases A : P.path fα₁ = P.alpha u X ∧ P.tpos u X fα₁ fα₂ < P.tpos u X a₁ b₁
  · -- the component of `α` is in the first group, that of `γ` is later
    have lt : P.tpos u X fα₁ fα₂ < P.tpos u X fγ₁ fγ₂ := by
      by_cases pa : P.path fγ₁ = P.alpha u X
      · have : P.tpos u X a₁ b₁ ≤ P.tpos u X fγ₁ fγ₂ :=
          le_of_not_lt (fun h => G1 ⟨pa, h⟩)
        omega
      · by_cases pb : P.path fγ₁ = P.beta u X
        · have := B0 _ _ ifγ pb; omega
        · have := P.beta_lt_gamma hF i₁ pb₁ ifγ pa pb; omega
    have := order efα efγ ifα ifγ lfα lfγ qfα qfγ
      (fun c' d' f' i' l' k' q' => mfα c' d' f' i' l' (k'.trans kfα) q')
      (fun c' d' f' i' l' k' q' => mfγ c' d' f' i' l' (k'.trans kfγ) q')
      lt
    rw [kfα, kfγ] at this
    omega
  · -- the component of `α` is in the last group, that of `β` is earlier
    have lt : P.tpos u X fβ₁ fβ₂ < P.tpos u X fα₁ fα₂ := by
      by_cases pa : P.path fα₁ = P.alpha u X
      · have ge : P.tpos u X a₁ b₁ ≤ P.tpos u X fα₁ fα₂ :=
          le_of_not_lt (fun h => A ⟨pa, h⟩)
        have q : P.tpos u X xγ yγ < P.tpos u X fα₁ fα₂ := by
          by_contra h
          push_neg at h
          have h' := lt_of_le_of_ne h (dist ifα iγ (by rw [pa]; exact Ne.symm gα))
          have := P.alpha_split hF ifα pa iγ gα gβ h'
          rw [← t₁] at this
          omega
        rcases G3 with ⟨_, g⟩|g
        · omega
        · have := P.beta_lt_gamma hF ifβ g iγ gα gβ; omega
      · have hb := P.beta_lt_gamma hF i₁ pb₁ ifα pa G2
        rcases G3 with ⟨_, g⟩|g
        · omega
        · have := P.beta_lt_gamma hF ifβ g ifα pa G2; omega
    have := order efβ efα ifβ ifα lfβ lfα qfβ qfα
      (fun c' d' f' i' l' k' q' => mfβ c' d' f' i' l' (k'.trans kfβ) q')
      (fun c' d' f' i' l' k' q' => mfα c' d' f' i' l' (k'.trans kfα) q')
      lt
    rw [kfβ, kfα] at this
    omega

end Q33.PhaseB.Ports
