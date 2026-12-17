import Q33.PhaseB.Ports
import Q33.PhaseB.ArcRep

/-!
# Rotation data from walk keys

`Ports` asks for positions `tpos u X a b` along the two traversals of the
rotation at a tripod, and the lengths of the intervals `I_t(u)`, `I_mb(u)`.
Here they are built from a *walk key*: an injective key of the incidences at
`u` in a linear order, already rotated so that `I_t(u)` is the set of keys
below `endK u`; `I_mb(u)` is the rest, read backwards.

* `PortsBase G`: the fields of `Ports` that do not mention the rotation.
* `WalkData B κ`: a walk key with the order facts of `lem:new-structure` and
  `lem:multi-p3t`, stated with key comparisons (`kl`, `kle`) and interval
  membership (`inI`) instead of positions.
* `Ports.ofWalk`: the `Ports` structure; positions are ranks of keys
  (`PhaseB.rk`), in the dual order for `I_mb`.
-/
namespace Q33.PhaseB
open Classical

/-- The fields of `Ports` that do not mention the rotation. -/
structure PortsBase {V : Type} (G : SimpleGraph V) where
  T : Type
  tri : V → T
  pos : T → ℕ
  pos_inj : Function.Injective pos
  path : V → Fin 3
  layer : V → ℕ
  sep : ∀ u v, tri u = tri v → path u = path v → layer u = layer v → u = v
  layer_adj : ∀ u v, G.Adj u v → layer u ≤ layer v + 1
  cls : ∀ u v, G.Adj u v → Fin 5
  cls_symm : ∀ u v (e : G.Adj u v), cls v u e.symm = cls u v e
  lev : T → ℕ
  lev_mono : ∀ s t, pos s < pos t → lev s ≤ lev t
  comp : T → ℕ
  comp_mono : ∀ s t, pos s < pos t → comp s ≤ comp t
  binding_lev : ∀ u v (e : G.Adj u v), tri u ≠ tri v → 2 ≤ (cls u v e).val →
    lev (tri u) + 1 = lev (tri v) ∨ lev (tri v) + 1 = lev (tri u)
  level_lev : ∀ u v (e : G.Adj u v), tri u ≠ tri v → (cls u v e).val < 2 →
    lev (tri u) = lev (tri v)
  queue : ∀ a b c d (e : G.Adj a b) (f : G.Adj c d), tri a ≠ tri b → tri c ≠ tri d →
    cls a b e = cls c d f →
    ¬ (pos (tri a) < pos (tri c) ∧ pos (tri c) < pos (tri d) ∧ pos (tri d) < pos (tri b))
  binding_parent : ∀ a b c d (e : G.Adj a b) (f : G.Adj c d), cls a b e = cls c d f →
    2 ≤ (cls a b e).val → lev (tri a) + 1 = lev (tri b) → lev (tri c) + 1 = lev (tri d) →
    comp (tri b) = comp (tri d) → tri a = tri c
  miss : ∀ s t, s ≠ t → ∃ p : Fin 3,
    (∀ a b, G.Adj a b → tri a = s → tri b = t → path a ≠ p) ∨
    (∀ a b, G.Adj a b → tri a = t → tri b = s → path a ≠ p)
  noncross : ∀ a b c d, G.Adj a b → G.Adj c d → tri b = tri a → tri c = tri a →
    tri d = tri a → layer c = layer a → layer b = layer a + 1 → layer d = layer a + 1 →
    path d = path a → path c = path b → path a ≠ path b → False
  cls_par : ∀ a b a' b' (e : G.Adj a b) (e' : G.Adj a' b'), tri a' = tri a → tri b' = tri b →
    tri a ≠ tri b → cls a' b' e' = cls a b e
  port_low : ∀ a, ∃ a' b', G.Adj a' b' ∧ tri a' = tri a ∧ path a' = path a ∧
    tri b' ≠ tri a ∧ lev (tri b') ≤ lev (tri a)

namespace PortsBase
variable {V : Type} {G : SimpleGraph V} (B : PortsBase G)

/-- An incidence of the rotation. -/
def InR (a b : V) : Prop := G.Adj a b ∧ (B.tri a ≠ B.tri b ∨ B.path a ≠ B.path b)

end PortsBase

/-- the traversal order of side `X` -/
def kl {T V κ : Type} [LinearOrder κ] (key : T → V → V → κ) (X : Side) (u : T) (a b a' b' : V) : Prop :=
  match X with
  | .t => key u a b < key u a' b'
  | .mb => key u a' b' < key u a b
/-- the reflexive traversal order of side `X` -/
def kle {T V κ : Type} [LinearOrder κ] (key : T → V → V → κ) (X : Side) (u : T) (a b a' b' : V) : Prop :=
  match X with
  | .t => key u a b ≤ key u a' b'
  | .mb => key u a' b' ≤ key u a b
/-- membership in `I_X(u)` -/
def inI {T V κ : Type} [LinearOrder κ] (key : T → V → V → κ) (endK : T → κ) (X : Side) (u : T)
  (a b : V) : Prop :=
  match X with
  | .t => key u a b < endK u
  | .mb => endK u ≤ key u a b


/-- **Walk data**: a rotated walk key at every tripod and the order facts of
the rotation, with `kl X` the traversal order of side `X` and `inI X` the
membership in `I_X`. -/
structure WalkData {V : Type} {G : SimpleGraph V} (B : PortsBase G) (κ : Type) [LinearOrder κ] where
  key : B.T → V → V → κ
  endK : B.T → κ
  inj : ∀ u a b a' b', B.InR a b → B.InR a' b' → B.tri a = u → B.tri a' = u →
    key u a b = key u a' b' → a = a' ∧ b = b'
  /-- each port is convex or co-convex in the key order -/
  arc : ∀ u (p : Fin 3),
    (∀ a b a' b' a'' b'', B.InR a b → B.InR a' b' → B.InR a'' b'' → B.tri a = u → B.tri a' = u →
      B.tri a'' = u → key u a b < key u a' b' → key u a' b' < key u a'' b'' →
      B.path a = p → B.path a'' = p → B.path a' = p) ∨
    (∀ a b a' b' a'' b'', B.InR a b → B.InR a' b' → B.InR a'' b'' → B.tri a = u → B.tri a' = u →
      B.tri a'' = u → key u a b < key u a' b' → key u a' b' < key u a'' b'' →
      B.path a ≠ p → B.path a'' ≠ p → B.path a' ≠ p)
  level_t : ∀ a b (e : G.Adj a b), B.tri a ≠ B.tri b → (B.cls a b e).val < 2 →
    B.pos (B.tri a) < B.pos (B.tri b) → key (B.tri a) a b < endK (B.tri a)
  level_mb : ∀ a b (e : G.Adj a b), B.tri a ≠ B.tri b → (B.cls a b e).val < 2 →
    B.pos (B.tri b) < B.pos (B.tri a) → endK (B.tri a) ≤ key (B.tri a) a b
  binding_t : ∀ a b (e : G.Adj a b), B.lev (B.tri b) = B.lev (B.tri a) + 1 →
    (B.cls a b e).val = 2 → key (B.tri a) a b < endK (B.tri a)
  binding_mb : ∀ a b (e : G.Adj a b), B.lev (B.tri b) = B.lev (B.tri a) + 1 →
    3 ≤ (B.cls a b e).val → endK (B.tri a) ≤ key (B.tri a) a b
  level_contig : ∀ X a₁ b₁ a₂ b₂ a₃ b₃, G.Adj a₁ b₁ → G.Adj a₂ b₂ → G.Adj a₃ b₃ →
    B.tri a₂ = B.tri a₁ → B.tri a₃ = B.tri a₁ → B.tri b₁ ≠ B.tri a₁ → B.tri b₂ ≠ B.tri a₁ →
    B.lev (B.tri b₁) = B.lev (B.tri a₁) → B.lev (B.tri b₂) = B.lev (B.tri a₁) → B.tri b₃ = B.tri b₁ →
    kl key X (B.tri a₁) a₁ b₁ a₂ b₂ → kl key X (B.tri a₁) a₂ b₂ a₃ b₃ →
    inI key endK X (B.tri a₁) a₃ b₃ → B.tri b₂ = B.tri b₁
  level_first : ∀ X a b a' b' (e : G.Adj a b) (e' : G.Adj a' b'), B.tri a' = B.tri a →
    B.tri a ≠ B.tri b → B.tri a ≠ B.tri b' → B.lev (B.tri b) = B.lev (B.tri a) →
    B.lev (B.tri b') = B.lev (B.tri a) →
    B.cls a' b' e' = B.cls a b e → (B.cls a b e).val < 2 → B.tri b ≠ B.tri b' →
    inI key endK X (B.tri a) a' b' →
    (∀ c d, G.Adj c d → B.tri c = B.tri a → B.tri d = B.tri b → B.lev (B.tri a) ≤ B.lev (B.tri d) →
      inI key endK X (B.tri a) c d → kle key X (B.tri a) a b c d) →
    (∀ c d, G.Adj c d → B.tri c = B.tri a → B.tri d = B.tri b' → B.lev (B.tri a) ≤ B.lev (B.tri d) →
      inI key endK X (B.tri a) c d → kle key X (B.tri a) a' b' c d) →
    kl key X (B.tri a) a b a' b' → B.pos (B.tri b) < B.pos (B.tri b')
  binding_first : ∀ X a b a' b' (e : G.Adj a b) (e' : G.Adj a' b'), B.tri a' = B.tri a →
    B.lev (B.tri b) = B.lev (B.tri a) + 1 → B.lev (B.tri b') = B.lev (B.tri a) + 1 →
    B.cls a' b' e' = B.cls a b e → B.comp (B.tri b) ≠ B.comp (B.tri b') →
    inI key endK X (B.tri a) a' b' →
    (∀ c d (f : G.Adj c d), B.tri c = B.tri a → B.lev (B.tri d) = B.lev (B.tri a) + 1 →
      B.comp (B.tri d) = B.comp (B.tri b) → B.cls c d f = B.cls a b e →
      inI key endK X (B.tri a) c d → kle key X (B.tri a) a b c d) →
    (∀ c d (f : G.Adj c d), B.tri c = B.tri a → B.lev (B.tri d) = B.lev (B.tri a) + 1 →
      B.comp (B.tri d) = B.comp (B.tri b') → B.cls c d f = B.cls a b e →
      inI key endK X (B.tri a) c d → kle key X (B.tri a) a' b' c d) →
    kl key X (B.tri a) a b a' b' → B.comp (B.tri b) < B.comp (B.tri b')
  sector : ∀ X a b a' b' c d (e : G.Adj a b) (e' : G.Adj a' b'), B.tri a' = B.tri a →
    B.lev (B.tri b) = B.lev (B.tri a) + 1 → B.lev (B.tri b') = B.lev (B.tri a) + 1 →
    B.comp (B.tri b') = B.comp (B.tri b) → B.cls a' b' e' = B.cls a b e →
    inI key endK X (B.tri a) a' b' →
    G.Adj c d → B.tri c = B.tri a → B.tri d ≠ B.tri a →
    kle key X (B.tri a) a b c d → kle key X (B.tri a) c d a' b' →
    B.lev (B.tri a) + 1 ≤ B.lev (B.tri d)

section Rank
variable {β : Type} [LinearOrder β]

theorem rk_lt_iff {s : Finset β} {x y : β} (hx : x ∈ s) (hy : y ∈ s) : rk s x < rk s y ↔ x < y := by
  constructor
  · intro h
    rcases lt_trichotomy x y with l|l|l
    · exact l
    · rw [l] at h; exact absurd h (lt_irrefl _)
    · exact absurd (rk_strict hy l) (not_lt.mpr h.le)
  · exact rk_strict hx

theorem rk_le_iff {s : Finset β} {x y : β} (hx : x ∈ s) (hy : y ∈ s) : rk s x ≤ rk s y ↔ x ≤ y := by
  rw [← not_lt, ← not_lt, rk_lt_iff hy hx]

theorem rk_lt_filter {s : Finset β} {x : β} (hx : x ∈ s) (e : β) :
    rk s x < (s.filter (· < e)).card ↔ x < e := by
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    have : (s.filter (· < e)) ⊆ (s.filter (· < x)) := by
      intro z hz
      simp only [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, lt_of_lt_of_le hz.2 hc⟩
    have := Finset.card_le_card this
    unfold rk at h
    omega
  · intro h
    apply Finset.card_lt_card
    refine ⟨fun z hz => ?_, fun h' => ?_⟩
    · simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, lt_trans hz.2 h⟩
    · have := h' (show x ∈ s.filter (· < e) by simp [hx, h])
      simp at this

theorem rk_lt_filter_le {s : Finset β} {x : β} (hx : x ∈ s) (e : β) :
    rk s x < (s.filter (· ≤ e)).card ↔ x ≤ e := by
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    have : (s.filter (· ≤ e)) ⊆ (s.filter (· < x)) := by
      intro z hz
      simp only [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, lt_of_le_of_lt hz.2 hc⟩
    have := Finset.card_le_card this
    unfold rk at h
    omega
  · intro h
    apply Finset.card_lt_card
    refine ⟨fun z hz => ?_, fun h' => ?_⟩
    · simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, le_of_lt (lt_of_lt_of_le hz.2 h)⟩
    · have := h' (show x ∈ s.filter (· ≤ e) by simp [hx, h])
      simp at this

end Rank

namespace WalkData
variable {V : Type} [Fintype V] {G : SimpleGraph V} {B : PortsBase G} {κ : Type} [LinearOrder κ]
  (W : WalkData B κ)

/-- Keys of the incidences at `u`. -/
noncomputable def ks (u : B.T) : Finset κ :=
  ((Finset.univ : Finset (V × V)).filter (fun x => B.InR x.1 x.2 ∧ B.tri x.1 = u)).image
    (fun x => W.key u x.1 x.2)

theorem mem_ks {u : B.T} {a b : V} (h : B.InR a b) (hu : B.tri a = u) : W.key u a b ∈ W.ks u :=
  Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hu⟩, rfl⟩

theorem ks_mem {u : B.T} {x : κ} (h : x ∈ W.ks u) : ∃ a b, B.InR a b ∧ B.tri a = u ∧ W.key u a b = x := by
  obtain ⟨⟨a, b⟩, hm, rfl⟩ := Finset.mem_image.mp h
  exact ⟨a, b, (Finset.mem_filter.mp hm).2.1, (Finset.mem_filter.mp hm).2.2, rfl⟩

/-- Dual keys. -/
noncomputable def ksD (u : B.T) : Finset κᵒᵈ := (W.ks u).image OrderDual.toDual

theorem mem_ksD {u : B.T} {a b : V} (h : B.InR a b) (hu : B.tri a = u) :
    OrderDual.toDual (W.key u a b) ∈ W.ksD u :=
  Finset.mem_image_of_mem _ (W.mem_ks h hu)

theorem card_ksD (u : B.T) : (W.ksD u).card = (W.ks u).card :=
  Finset.card_image_of_injective _ OrderDual.toDual.injective

/-- Positions along the two traversals. -/
noncomputable def tpos (u : B.T) : Side → V → V → ℕ
  | .t, a, b => rk (W.ks u) (W.key u a b)
  | .mb, a, b => rk (W.ksD u) (OrderDual.toDual (W.key u a b))

/-- Lengths of the intervals. -/
noncomputable def ilen (u : B.T) : Side → ℕ
  | .t => ((W.ks u).filter (· < W.endK u)).card
  | .mb => ((W.ksD u).filter (· ≤ OrderDual.toDual (W.endK u))).card

variable {W}

theorem tpos_lt_iff {u : B.T} (X : Side) {a b a' b' : V} (h : B.InR a b) (hu : B.tri a = u)
    (h' : B.InR a' b') (hu' : B.tri a' = u) :
    W.tpos u X a b < W.tpos u X a' b' ↔ kl W.key X u a b a' b' := by
  cases X with
  | t => exact rk_lt_iff (W.mem_ks h hu) (W.mem_ks h' hu')
  | mb =>
    show rk _ _ < rk _ _ ↔ _
    rw [rk_lt_iff (W.mem_ksD h hu) (W.mem_ksD h' hu')]
    rfl

theorem tpos_le_iff {u : B.T} (X : Side) {a b a' b' : V} (h : B.InR a b) (hu : B.tri a = u)
    (h' : B.InR a' b') (hu' : B.tri a' = u) :
    W.tpos u X a b ≤ W.tpos u X a' b' ↔ kle W.key X u a b a' b' := by
  cases X with
  | t => exact rk_le_iff (W.mem_ks h hu) (W.mem_ks h' hu')
  | mb =>
    show rk _ _ ≤ rk _ _ ↔ _
    rw [rk_le_iff (W.mem_ksD h hu) (W.mem_ksD h' hu')]
    rfl

theorem tpos_lt_ilen {u : B.T} (X : Side) {a b : V} (h : B.InR a b) (hu : B.tri a = u) :
    W.tpos u X a b < W.ilen u X ↔ inI W.key W.endK X u a b := by
  cases X with
  | t => exact rk_lt_filter (W.mem_ks h hu) _
  | mb =>
    show rk _ _ < ((W.ksD u).filter (· ≤ OrderDual.toDual (W.endK u))).card ↔ _
    rw [rk_lt_filter_le (W.mem_ksD h hu)]
    rfl

theorem tpos_lt_card {u : B.T} (X : Side) {a b : V} (h : B.InR a b) (hu : B.tri a = u) :
    W.tpos u X a b < (W.ks u).card := by
  cases X with
  | t => exact rk_lt (W.mem_ks h hu)
  | mb => rw [← W.card_ksD]; exact rk_lt (W.mem_ksD h hu)

theorem tpos_inj {u : B.T} (X : Side) {a b a' b' : V} (h : B.InR a b) (hu : B.tri a = u)
    (h' : B.InR a' b') (hu' : B.tri a' = u) (e : W.tpos u X a b = W.tpos u X a' b') :
    a = a' ∧ b = b' := by
  apply W.inj u a b a' b' h h' hu hu'
  cases X with
  | t => exact rk_inj (W.mem_ks h hu) (W.mem_ks h' hu') e
  | mb => exact OrderDual.toDual.injective (rk_inj (W.mem_ksD h hu) (W.mem_ksD h' hu') e)

end WalkData

namespace WalkData
variable {V : Type} [Fintype V] {G : SimpleGraph V} {B : PortsBase G} {κ : Type} [LinearOrder κ]
  (W : WalkData B κ)

omit [Fintype V] in
theorem inR_of {a b : V} (e : G.Adj a b) (h : B.tri b ≠ B.tri a) : B.InR a b := ⟨e, .inl (Ne.symm h)⟩

omit [Fintype V] in
theorem inR_lev {a b : V} (e : G.Adj a b) (h : B.lev (B.tri b) = B.lev (B.tri a) + 1) : B.InR a b :=
  ⟨e, .inl (fun t => by rw [t] at h; omega)⟩

theorem arc_t (u : B.T) (p : Fin 3) :
    CycArc (fun k => ∃ a b, G.Adj a b ∧ (B.tri a ≠ B.tri b ∨ B.path a ≠ B.path b) ∧
      B.tri a = u ∧ B.path a = p ∧ W.tpos u .t a b = k) (W.ks u).card := by
  by_cases hn : (W.ks u).card = 0
  · rw [hn]; exact ⟨0, 0, .inl (fun k hk => absurd hk (Nat.not_lt_zero _))⟩
  have hQ : (∀ x ∈ W.ks u, ∀ y ∈ W.ks u, ∀ z ∈ W.ks u,
      (fun x => ∃ a b, B.InR a b ∧ B.tri a = u ∧ B.path a = p ∧ W.key u a b = x) x →
      (fun x => ∃ a b, B.InR a b ∧ B.tri a = u ∧ B.path a = p ∧ W.key u a b = x) z → x < y → y < z →
      (fun x => ∃ a b, B.InR a b ∧ B.tri a = u ∧ B.path a = p ∧ W.key u a b = x) y) ∨
    (∀ x ∈ W.ks u, ∀ y ∈ W.ks u, ∀ z ∈ W.ks u,
      ¬ (fun x => ∃ a b, B.InR a b ∧ B.tri a = u ∧ B.path a = p ∧ W.key u a b = x) x →
      ¬ (fun x => ∃ a b, B.InR a b ∧ B.tri a = u ∧ B.path a = p ∧ W.key u a b = x) z → x < y → y < z →
      ¬ (fun x => ∃ a b, B.InR a b ∧ B.tri a = u ∧ B.path a = p ∧ W.key u a b = x) y) := by
    rcases W.arc u p with A|A
    · left
      rintro x - y hy z - ⟨a, b, r, t, pa, rfl⟩ ⟨a'', b'', r'', t'', pa'', rfl⟩ l1 l2
      obtain ⟨a', b', r', t', rfl⟩ := W.ks_mem hy
      exact ⟨a', b', r', t', A a b a' b' a'' b'' r r' r'' t t' t'' l1 l2 pa pa'', rfl⟩
    · right
      rintro x hx y hy z hz nx nz l1 l2 ⟨c, d, rc, tc, pc, ec⟩
      obtain ⟨a, b, r, t, rfl⟩ := W.ks_mem hx
      obtain ⟨a', b', r', t', rfl⟩ := W.ks_mem hy
      obtain ⟨a'', b'', r'', t'', rfl⟩ := W.ks_mem hz
      have e := W.inj u c d a' b' rc r' tc t' ec
      rw [e.1] at pc
      exact A a b a' b' a'' b'' r r' r'' t t' t'' l1 l2 (fun h => nx ⟨a, b, r, t, h, rfl⟩)
        (fun h => nz ⟨a'', b'', r'', t'', h, rfl⟩) pc
  have := arc_of_conv (W.ks u) _ hQ (st := 0) (by omega)
  convert this using 2 with k
  constructor
  · rintro ⟨a, b, e, h, t, pa, rfl⟩
    refine ⟨_, W.mem_ks ⟨e, h⟩ t, ⟨a, b, ⟨e, h⟩, t, pa, rfl⟩, ?_⟩
    rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt (rk_lt (W.mem_ks ⟨e, h⟩ t))]; rfl
  · rintro ⟨x, -, ⟨a, b, r, t, pa, rfl⟩, rfl⟩
    refine ⟨a, b, r.1, r.2, t, pa, ?_⟩
    rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt (rk_lt (W.mem_ks r t))]; rfl

theorem arc_mb (u : B.T) (p : Fin 3) :
    CycArc (fun k => ∃ a b, G.Adj a b ∧ (B.tri a ≠ B.tri b ∨ B.path a ≠ B.path b) ∧
      B.tri a = u ∧ B.path a = p ∧ W.tpos u .mb a b = k) (W.ks u).card := by
  rw [← W.card_ksD]
  by_cases hn : (W.ksD u).card = 0
  · rw [hn]; exact ⟨0, 0, .inl (fun k hk => absurd hk (Nat.not_lt_zero _))⟩
  have hD : ∀ y ∈ W.ksD u, ∃ a b, B.InR a b ∧ B.tri a = u ∧ OrderDual.toDual (W.key u a b) = y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨a, b, r, t, rfl⟩ := W.ks_mem hx
    exact ⟨a, b, r, t, rfl⟩
  have hQ : (∀ x ∈ W.ksD u, ∀ y ∈ W.ksD u, ∀ z ∈ W.ksD u,
      (fun x => ∃ a b, B.InR a b ∧ B.tri a = u ∧ B.path a = p ∧ OrderDual.toDual (W.key u a b) = x) x →
      (fun x => ∃ a b, B.InR a b ∧ B.tri a = u ∧ B.path a = p ∧ OrderDual.toDual (W.key u a b) = x) z →
      x < y → y < z →
      (fun x => ∃ a b, B.InR a b ∧ B.tri a = u ∧ B.path a = p ∧ OrderDual.toDual (W.key u a b) = x) y) ∨
    (∀ x ∈ W.ksD u, ∀ y ∈ W.ksD u, ∀ z ∈ W.ksD u,
      ¬ (fun x => ∃ a b, B.InR a b ∧ B.tri a = u ∧ B.path a = p ∧ OrderDual.toDual (W.key u a b) = x) x →
      ¬ (fun x => ∃ a b, B.InR a b ∧ B.tri a = u ∧ B.path a = p ∧ OrderDual.toDual (W.key u a b) = x) z →
      x < y → y < z →
      ¬ (fun x => ∃ a b, B.InR a b ∧ B.tri a = u ∧ B.path a = p ∧ OrderDual.toDual (W.key u a b) = x) y) := by
    rcases W.arc u p with A|A
    · left
      rintro x - y hy z - ⟨a, b, r, t, pa, rfl⟩ ⟨a'', b'', r'', t'', pa'', rfl⟩ l1 l2
      obtain ⟨a', b', r', t', rfl⟩ := hD y hy
      exact ⟨a', b', r', t', A a'' b'' a' b' a b r'' r' r t'' t' t l2 l1 pa'' pa, rfl⟩
    · right
      rintro x hx y hy z hz nx nz l1 l2 ⟨c, d, rc, tc, pc, ec⟩
      obtain ⟨a, b, r, t, rfl⟩ := hD x hx
      obtain ⟨a', b', r', t', rfl⟩ := hD y hy
      obtain ⟨a'', b'', r'', t'', rfl⟩ := hD z hz
      have e := W.inj u c d a' b' rc r' tc t' (OrderDual.toDual.injective ec)
      rw [e.1] at pc
      exact A a'' b'' a' b' a b r'' r' r t'' t' t l2 l1 (fun h => nz ⟨a'', b'', r'', t'', h, rfl⟩)
        (fun h => nx ⟨a, b, r, t, h, rfl⟩) pc
  have := arc_of_conv (W.ksD u) _ hQ (st := 0) (by omega)
  convert this using 2 with k
  constructor
  · rintro ⟨a, b, e, h, t, pa, rfl⟩
    refine ⟨_, W.mem_ksD ⟨e, h⟩ t, ⟨a, b, ⟨e, h⟩, t, pa, rfl⟩, ?_⟩
    rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt (rk_lt (W.mem_ksD ⟨e, h⟩ t))]; rfl
  · rintro ⟨x, -, ⟨a, b, r, t, pa, rfl⟩, rfl⟩
    refine ⟨a, b, r.1, r.2, t, pa, ?_⟩
    rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt (rk_lt (W.mem_ksD r t))]; rfl

/-- **`Ports` from walk data.** -/
noncomputable def toPorts : Ports G where
  T := B.T
  tri := B.tri
  pos := B.pos
  pos_inj := B.pos_inj
  path := B.path
  layer := B.layer
  sep := B.sep
  layer_adj := B.layer_adj
  cls := B.cls
  cls_symm := B.cls_symm
  lev := B.lev
  lev_mono := B.lev_mono
  comp := B.comp
  comp_mono := B.comp_mono
  binding_lev := B.binding_lev
  level_lev := B.level_lev
  queue := B.queue
  binding_parent := B.binding_parent
  miss := B.miss
  noncross := B.noncross
  rlen u := (W.ks u).card
  tpos := W.tpos
  ilen := W.ilen
  tpos_lt X a b e h := W.tpos_lt_card X ⟨e, h⟩ rfl
  tpos_inj X a b a' b' e h e' h' ht pe := W.tpos_inj X ⟨e, h⟩ rfl ⟨e', h'⟩ ht pe
  arc u X p := by
    cases X with
    | t => exact W.arc_t u p
    | mb => exact W.arc_mb u p
  disjoint a b e h _ it im := by
    have h1 := (W.tpos_lt_ilen .t ⟨e, h⟩ rfl).mp it
    have h2 := (W.tpos_lt_ilen .mb ⟨e, h⟩ rfl).mp im
    exact absurd h1 (not_lt.mpr h2)
  cls_par := B.cls_par
  level_side a b e hne hc :=
    ⟨fun lt => (W.tpos_lt_ilen .t ⟨e, .inl hne⟩ rfl).mpr (W.level_t a b e hne hc lt),
      fun lt => (W.tpos_lt_ilen .mb ⟨e, .inl hne⟩ rfl).mpr (W.level_mb a b e hne hc lt)⟩
  level_contig X a₁ b₁ a₂ b₂ a₃ b₃ e₁ e₂ e₃ t₂ t₃ n₁ n₂ l₁ l₂ t₃₁ lt₁ lt₂ lt₃ := by
    have r₁ : B.InR a₁ b₁ := inR_of e₁ n₁
    have r₂ : B.InR a₂ b₂ := inR_of e₂ (by rw [t₂]; exact n₂)
    have r₃ : B.InR a₃ b₃ := inR_of e₃ (by rw [t₃, t₃₁]; exact n₁)
    exact W.level_contig X a₁ b₁ a₂ b₂ a₃ b₃ e₁ e₂ e₃ t₂ t₃ n₁ n₂ l₁ l₂ t₃₁
      ((W.tpos_lt_iff X r₁ rfl r₂ t₂).mp lt₁) ((W.tpos_lt_iff X r₂ t₂ r₃ t₃).mp lt₂)
      ((W.tpos_lt_ilen X r₃ t₃).mp lt₃)
  level_first X a b a' b' e e' ta n n' l l' c hc nb it m m' lt := by
    have r : B.InR a b := inR_of e (Ne.symm n)
    have r' : B.InR a' b' := inR_of e' (by rw [ta]; exact Ne.symm n')
    refine W.level_first X a b a' b' e e' ta n n' l l' c hc nb ((W.tpos_lt_ilen X r' ta).mp it)
      (fun c d f tc td lv ic => ?_) (fun c d f tc td lv ic => ?_) ((W.tpos_lt_iff X r rfl r' ta).mp lt)
    · have rc : B.InR c d := inR_of f (by rw [td, tc]; exact Ne.symm n)
      exact (W.tpos_le_iff X r rfl rc tc).mp (m c d f tc td lv ((W.tpos_lt_ilen X rc tc).mpr ic))
    · have rc : B.InR c d := inR_of f (by rw [td, tc]; exact Ne.symm n')
      exact (W.tpos_le_iff X r' ta rc tc).mp (m' c d f tc td lv ((W.tpos_lt_ilen X rc tc).mpr ic))
  binding_side a b e hl :=
    ⟨fun c => (W.tpos_lt_ilen .t (inR_lev e hl) rfl).mpr (W.binding_t a b e hl c),
      fun c => (W.tpos_lt_ilen .mb (inR_lev e hl) rfl).mpr (W.binding_mb a b e hl c)⟩
  binding_first X a b a' b' e e' ta l l' c nc it m m' lt := by
    have r : B.InR a b := inR_lev e l
    have r' : B.InR a' b' := inR_lev e' (by rw [ta]; exact l')
    refine W.binding_first X a b a' b' e e' ta l l' c nc ((W.tpos_lt_ilen X r' ta).mp it)
      (fun c d f tc ld cd qd ic => ?_) (fun c d f tc ld cd qd ic => ?_) ((W.tpos_lt_iff X r rfl r' ta).mp lt)
    · have rc : B.InR c d := inR_lev f (by rw [tc]; exact ld)
      exact (W.tpos_le_iff X r rfl rc tc).mp (m c d f tc ld cd qd ((W.tpos_lt_ilen X rc tc).mpr ic))
    · have rc : B.InR c d := inR_lev f (by rw [tc]; exact ld)
      exact (W.tpos_le_iff X r' ta rc tc).mp (m' c d f tc ld cd qd ((W.tpos_lt_ilen X rc tc).mpr ic))
  sector X a b a' b' c d e e' ta l l' cc qq it f tc nd le₁ le₂ := by
    have r : B.InR a b := inR_lev e l
    have r' : B.InR a' b' := inR_lev e' (by rw [ta]; exact l')
    have rc : B.InR c d := inR_of f (by rw [tc]; exact nd)
    exact W.sector X a b a' b' c d e e' ta l l' cc qq ((W.tpos_lt_ilen X r' ta).mp it) f tc nd
      ((W.tpos_le_iff X r rfl rc tc).mp le₁) ((W.tpos_le_iff X rc tc r' ta).mp le₂)
  port_low := B.port_low

end WalkData

end Q33.PhaseB
