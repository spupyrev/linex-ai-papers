import Q33.PhaseB.Ports

/-!
# Phase B.2: the two intervals and the port pattern

* `Ports.atMostOne`: at most one of `I_t(u)` and `I_mb(u)` meets all three
  ports (`sec:new-path-reordering`, lines 1176–1180). Each port is a cyclic
  arc; a port meeting both intervals contains one of the two junctions
  between them, and a junction lies in at most one port.
* `Ports.beta_lt_gamma`, `Ports.alpha_split`: reading an interval that meets
  all three ports, the ports occur as `α…α β…β γ…γ α…α`
  (proof of `lem:new-admissible-ports`, lines 1252–1257).
-/
namespace Q33.PhaseB.Ports
open Classical

variable {V : Type} {G : SimpleGraph V} (P : Ports G)

/-- Positions of the port `p` along the traversal of `X` at `u`. -/
def S (u : P.T) (X : Side) (p : Fin 3) (k : ℕ) : Prop :=
  ∃ a b, G.Adj a b ∧ (P.tri a ≠ P.tri b ∨ P.path a ≠ P.path b) ∧
    P.tri a = u ∧ P.path a = p ∧ P.tpos u X a b = k

theorem S_arc (u : P.T) (X : Side) (p : Fin 3) : CycArc (P.S u X p) (P.rlen u) := P.arc u X p

theorem S_of {u : P.T} {X : Side} {a b : V} (r : P.InRot a b) (h : P.tri a = u) :
    P.S u X (P.path a) (P.tpos u X a b) := ⟨a, b, r.1, r.2, h, rfl, rfl⟩

theorem S_of_inI {u : P.T} {X : Side} {a b : V} (h : P.InI u X a b) :
    P.S u X (P.path a) (P.tpos u X a b) := P.S_of h.1 h.2.1

theorem same_dart {u : P.T} {X : Side} {a b a' b' : V} (r : P.InRot a b) (r' : P.InRot a' b')
    (h : P.tri a = u) (h' : P.tri a' = u) (t : P.tpos u X a b = P.tpos u X a' b') :
    a = a' ∧ b = b' := by
  subst h
  exact P.tpos_inj X a b a' b' r.1 r.2 r'.1 r'.2 h' t

/-- A position carries at most one port. -/
theorem S_uniq {u : P.T} {X : Side} {p q : Fin 3} {k : ℕ} (hp : P.S u X p k) (hq : P.S u X q k) :
    p = q := by
  obtain ⟨a, b, e, r, tu, pa, ta⟩ := hp
  obtain ⟨a', b', e', r', tu', pa', ta'⟩ := hq
  have := P.same_dart ⟨e, r⟩ ⟨e', r'⟩ tu tu' (ta.trans ta'.symm)
  rw [← pa, ← pa', this.1]

/-- The incidence at position `k` of `X` has port `p` exactly when `k`
belongs to the arc of `p`. -/
theorem S_iff {u : P.T} {X : Side} {a b : V} (h : P.InI u X a b) (p : Fin 3) :
    P.S u X p (P.tpos u X a b) ↔ P.path a = p :=
  ⟨fun s => (P.S_uniq (P.S_of_inI h) s), fun e => e ▸ P.S_of_inI h⟩

theorem tpos_lt' {u : P.T} {X : Side} {a b : V} (r : P.InRot a b) (h : P.tri a = u) :
    P.tpos u X a b < P.rlen u := by
  subst h; exact P.tpos_lt X a b r.1 r.2

/-- **At most one interval meets all three ports.** -/
theorem atMostOne (u : P.T) (ht : P.Full u Side.t) (hm : P.Full u Side.mb) : False := by
  have J : ∀ p : Fin 3, (P.S u Side.t p (P.ilen u Side.t - 1) ∧ P.S u Side.t p (P.ilen u Side.t)) ∨
      (P.S u Side.t p 0 ∧ P.S u Side.t p (P.rlen u - 1)) := by
    intro p
    obtain ⟨a, b, ⟨r, tu, lv, lt⟩, pa⟩ := ht p
    obtain ⟨a', b', ⟨r', tu', lv', lt'⟩, pa'⟩ := hm p
    have ge : P.ilen u Side.t ≤ P.tpos u Side.t a' b' := by
      by_contra h
      push_neg at h
      subst tu'
      exact P.disjoint a' b' r'.1 r'.2 lv' h lt'
    rw [← pa] at pa'
    have sx := P.S_of (X := Side.t) r tu
    have sy := P.S_of (X := Side.t) r' tu'
    rw [pa'] at sy
    rw [← pa]
    exact (P.S_arc u Side.t _).junction sx sy lt ge (P.tpos_lt' r' tu')
  rcases J 0 with h0|h0 <;> rcases J 1 with h1|h1 <;> rcases J 2 with h2|h2
  · exact absurd (P.S_uniq h0.2 h1.2) (by decide)
  · exact absurd (P.S_uniq h0.2 h1.2) (by decide)
  · exact absurd (P.S_uniq h0.2 h2.2) (by decide)
  · exact absurd (P.S_uniq h1.2 h2.2) (by decide)
  · exact absurd (P.S_uniq h1.2 h2.2) (by decide)
  · exact absurd (P.S_uniq h0.2 h2.2) (by decide)
  · exact absurd (P.S_uniq h0.2 h1.2) (by decide)
  · exact absurd (P.S_uniq h0.2 h1.2) (by decide)

section Pattern
variable {u : P.T} {X : Side} (hF : P.Full u X)
include hF

theorem alpha_spec :
    (∃ a b, P.InI u X a b ∧ P.tpos u X a b = P.minPos u X (fun _ _ => True) ∧
      P.path a = P.alpha u X) ∧
    ∀ a b, P.InI u X a b → P.minPos u X (fun _ _ => True) ≤ P.tpos u X a b := by
  obtain ⟨a, b, i, _⟩ := hF 0
  obtain ⟨⟨a', b', i', _, t'⟩, m⟩ := P.minPos_spec (R := fun _ _ => True) ⟨a, b, i, trivial⟩
  refine ⟨⟨a', b', i', t', ?_⟩, fun a b i => m a b i trivial⟩
  unfold alpha
  rw [← t', P.pathAt_eq i']

theorem beta_spec :
    (∃ a b, P.InI u X a b ∧ P.tpos u X a b = P.minPos u X (fun a _ => P.path a ≠ P.alpha u X) ∧
      P.path a = P.beta u X) ∧ P.beta u X ≠ P.alpha u X ∧
    ∀ a b, P.InI u X a b → P.path a ≠ P.alpha u X →
      P.minPos u X (fun a _ => P.path a ≠ P.alpha u X) ≤ P.tpos u X a b := by
  have ex : ∃ a b, P.InI u X a b ∧ P.path a ≠ P.alpha u X := by
    by_cases h : P.alpha u X = 0
    · obtain ⟨a, b, i, pa⟩ := hF 1
      exact ⟨a, b, i, by rw [pa, h]; decide⟩
    · obtain ⟨a, b, i, pa⟩ := hF 0
      exact ⟨a, b, i, by rw [pa]; exact Ne.symm h⟩
  obtain ⟨⟨a', b', i', n', t'⟩, m⟩ := P.minPos_spec ex
  have pb : P.path a' = P.beta u X := by
    unfold beta
    rw [← t', P.pathAt_eq i']
  exact ⟨⟨a', b', i', t', pb⟩, pb ▸ n', m⟩

/-- `a₀ < b₀`: the first `β` incidence comes after the first incidence. -/
theorem a0_lt_b0 :
    P.minPos u X (fun _ _ => True) < P.minPos u X (fun a _ => P.path a ≠ P.alpha u X) := by
  obtain ⟨⟨a, b, i, t, pa⟩, m⟩ := P.alpha_spec hF
  obtain ⟨⟨a', b', i', t', pb⟩, ne, _⟩ := P.beta_spec hF
  have le := m a' b' i'
  rcases le.lt_or_eq with l|l
  · rw [← t']; exact l
  · exfalso
    have := P.same_dart i.1 i'.1 i.2.1 i'.2.1 (t.trans l)
    apply ne
    rw [← pb, ← pa, this.1]

/-- Every `β` incidence of the interval precedes every `γ` incidence. -/
theorem beta_lt_gamma {a b c d : V} (hb : P.InI u X a b) (pb : P.path a = P.beta u X)
    (hg : P.InI u X c d) (ga : P.path c ≠ P.alpha u X) (gb : P.path c ≠ P.beta u X) :
    P.tpos u X a b < P.tpos u X c d := by
  obtain ⟨⟨a₀, b₀, i₀, t₀, pa₀⟩, _⟩ := P.alpha_spec hF
  obtain ⟨⟨a₁, b₁, i₁, t₁, pb₁⟩, ne, m⟩ := P.beta_spec hF
  have lt := P.a0_lt_b0 hF
  by_contra h
  push_neg at h
  have tg : P.minPos u X (fun a _ => P.path a ≠ P.alpha u X) ≤ P.tpos u X c d := m c d hg ga
  have ne1 : P.tpos u X c d ≠ P.minPos u X (fun a _ => P.path a ≠ P.alpha u X) := by
    intro e
    rw [← t₁] at e
    have := P.same_dart hg.1 i₁.1 hg.2.1 i₁.2.1 e
    exact gb (by rw [this.1, pb₁])
  have ne2 : P.tpos u X c d ≠ P.tpos u X a b := by
    intro e
    have := P.same_dart hg.1 hb.1 hg.2.1 hb.2.1 e
    exact gb (by rw [this.1, pb])
  have sa := (P.S_arc u X (P.beta u X)).wrap_left (a₀ := P.tpos u X a₀ b₀)
    (b₀ := P.tpos u X a₁ b₁) (g := P.tpos u X c d) (b := P.tpos u X a b)
    (by rw [← pb₁]; exact P.S_of_inI i₁) (by rw [← pb]; exact P.S_of_inI hb)
    (fun s => gb ((P.S_iff hg _).mp s)) (by rw [t₀, t₁]; exact lt) (by rw [t₁]; omega)
    (by omega) (P.tpos_lt' hb.1 hb.2.1)
  exact ne (((P.S_iff i₀ _).mp sa).symm.trans pa₀)

/-- An `α` incidence preceding a `γ` incidence precedes the first `β`
incidence. -/
theorem alpha_split {a b c d : V} (ha : P.InI u X a b) (pa : P.path a = P.alpha u X)
    (hg : P.InI u X c d) (ga : P.path c ≠ P.alpha u X) (_gb : P.path c ≠ P.beta u X)
    (ag : P.tpos u X a b < P.tpos u X c d) :
    P.tpos u X a b < P.minPos u X (fun a _ => P.path a ≠ P.alpha u X) := by
  obtain ⟨⟨a₀, b₀, i₀, t₀, pa₀⟩, _⟩ := P.alpha_spec hF
  obtain ⟨⟨a₁, b₁, i₁, t₁, pb₁⟩, ne, _⟩ := P.beta_spec hF
  have lt := P.a0_lt_b0 hF
  by_contra h
  push_neg at h
  have ne1 : P.tpos u X a b ≠ P.minPos u X (fun a _ => P.path a ≠ P.alpha u X) := by
    intro e
    rw [← t₁] at e
    have := P.same_dart ha.1 i₁.1 ha.2.1 i₁.2.1 e
    exact ne (by rw [← pb₁, ← this.1, pa])
  have sg := (P.S_arc u X (P.alpha u X)).wrap_right (a₀ := P.tpos u X a₀ b₀)
    (b₀ := P.tpos u X a₁ b₁) (x := P.tpos u X a b) (g := P.tpos u X c d)
    (by rw [← pa₀]; exact P.S_of_inI i₀) (by rw [← pa]; exact P.S_of_inI ha)
    (fun s => ne (((P.S_iff i₁ _).mp s).symm.trans pb₁).symm)
    (by rw [t₀, t₁]; exact lt) (by rw [t₁]; omega) ag (P.tpos_lt' hg.1 hg.2.1)
  exact ga ((P.S_iff hg _).mp sg)

end Pattern

end Q33.PhaseB.Ports
