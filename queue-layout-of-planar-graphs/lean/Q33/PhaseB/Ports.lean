import Q33.PhaseA.Data
import Q33.PhaseB.Arcs

/-!
# Phase B.2: rotation data and the port order (`sec:p3t-properties`,
`sec:new-path-reordering`)

`Q33.PhaseB.Ports G` carries the same graph data as `Q33.PhaseA.Data G`,
except that

* vertices record their *vertical path* `path v : Fin 3` (the port of
  `Ĥ`), not its position in a chosen port order, and
* instead of the conclusions of `lem:new-admissible-ports` it carries the
  rotation at every tripod, its two intervals `I_t(u)` and `I_mb(u)`, and
  the conclusions of `lem:new-structure` and `lem:multi-p3t` about them.

**Rotation positions.** An incidence (dart) at the tripod `u` is an ordered
adjacent pair `(a,b)` with `tri a = u` that is not an edge of a vertical
path (`InRot`). Loops of `Ĥ` contribute both of their darts. For each side
`X ∈ {t, mb}`, `tpos u X a b` numbers the full rotation at `u` along the
traversal of `X` (clockwise for `I_t`, counterclockwise for `I_mb`),
starting at the first incidence of `I_X(u)`. The interval `I_X(u)` consists
of the restricted incidences (level edges, loops and binding edges to the
next level) at positions below `ilen u X`.

The port order is then *defined* by the rule of `sec:new-path-reordering`
(`Ports.rank`), and Phase A's `port` is the position of `path v` in it.
-/
namespace Q33.PhaseB
open Classical

/-- The two rotation intervals of `sec:p3t-properties`. -/
inductive Side
  | t
  | mb
  deriving DecidableEq

/-- Phase B.2 input. Fields shared with `PhaseA.Data` have the same meaning;
see the module docstring for the rotation fields. -/
structure Ports {V : Type} (G : SimpleGraph V) where
  T : Type
  tri : V → T
  pos : T → ℕ
  pos_inj : Function.Injective pos
  /-- the vertical path (port of `Ĥ`) of a vertex -/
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
  /-- Level queues join tripods of one level. -/
  level_lev : ∀ u v (e : G.Adj u v), tri u ≠ tri v → (cls u v e).val < 2 →
    lev (tri u) = lev (tri v)
  queue : ∀ a b c d (e : G.Adj a b) (f : G.Adj c d), tri a ≠ tri b → tri c ≠ tri d →
    cls a b e = cls c d f →
    ¬ (pos (tri a) < pos (tri c) ∧ pos (tri c) < pos (tri d) ∧ pos (tri d) < pos (tri b))
  binding_parent : ∀ a b c d (e : G.Adj a b) (f : G.Adj c d), cls a b e = cls c d f →
    2 ≤ (cls a b e).val → lev (tri a) + 1 = lev (tri b) → lev (tri c) + 1 = lev (tri d) →
    comp (tri b) = comp (tri d) → tri a = tri c
  /-- `lem:new-structure`(iii), for vertical paths. -/
  miss : ∀ s t, s ≠ t → ∃ p : Fin 3,
    (∀ a b, G.Adj a b → tri a = s → tri b = t → path a ≠ p) ∨
    (∀ a b, G.Adj a b → tri a = t → tri b = s → path a ≠ p)
  /-- Intra-tripod noncrossing for every pair of distinct vertical paths. -/
  noncross : ∀ a b c d, G.Adj a b → G.Adj c d → tri b = tri a → tri c = tri a →
    tri d = tri a → layer c = layer a → layer b = layer a + 1 → layer d = layer a + 1 →
    path d = path a → path c = path b → path a ≠ path b → False
  -- rotation data
  /-- number of incidences at a tripod -/
  rlen : T → ℕ
  /-- position of the incidence `(a,b)` along the traversal of side `X` -/
  tpos : T → Side → V → V → ℕ
  /-- number of positions covered by the interval `I_X` -/
  ilen : T → Side → ℕ
  tpos_lt : ∀ X a b, G.Adj a b → (tri a ≠ tri b ∨ path a ≠ path b) → tpos (tri a) X a b < rlen (tri a)
  tpos_inj : ∀ X a b a' b', G.Adj a b → (tri a ≠ tri b ∨ path a ≠ path b) →
    G.Adj a' b' → (tri a' ≠ tri b' ∨ path a' ≠ path b') → tri a' = tri a →
    tpos (tri a) X a b = tpos (tri a) X a' b' → a = a' ∧ b = b'
  /-- `lem:new-structure`(ii): each port is a cyclic arc of the rotation. -/
  arc : ∀ u X p, CycArc (fun k => ∃ a b, G.Adj a b ∧ (tri a ≠ tri b ∨ path a ≠ path b) ∧
    tri a = u ∧ path a = p ∧ tpos u X a b = k) (rlen u)
  /-- The two intervals are disjoint. -/
  disjoint : ∀ a b, G.Adj a b → (tri a ≠ tri b ∨ path a ≠ path b) → lev (tri a) ≤ lev (tri b) →
    tpos (tri a) Side.t a b < ilen (tri a) Side.t → tpos (tri a) Side.mb a b < ilen (tri a) Side.mb →
    False
  /-- All parallel copies of an edge of `Ĥ` share their queue. -/
  cls_par : ∀ a b a' b' (e : G.Adj a b) (e' : G.Adj a' b'), tri a' = tri a → tri b' = tri b →
    tri a ≠ tri b → cls a' b' e' = cls a b e
  /-- `lem:multi-p3t`(iii), interval part: level edges of one span to later
  tripods lie in `I_t`, to earlier tripods in `I_mb`. -/
  level_side : ∀ a b (e : G.Adj a b), tri a ≠ tri b → (cls a b e).val < 2 →
    (pos (tri a) < pos (tri b) → tpos (tri a) Side.t a b < ilen (tri a) Side.t) ∧
    (pos (tri b) < pos (tri a) → tpos (tri a) Side.mb a b < ilen (tri a) Side.mb)
  /-- `lem:new-structure`(i) within an interval: groups of level edges to
  distinct neighbours are not interleaved and not split by the interval. -/
  level_contig : ∀ X a₁ b₁ a₂ b₂ a₃ b₃, G.Adj a₁ b₁ → G.Adj a₂ b₂ → G.Adj a₃ b₃ →
    tri a₂ = tri a₁ → tri a₃ = tri a₁ → tri b₁ ≠ tri a₁ → tri b₂ ≠ tri a₁ →
    lev (tri b₁) = lev (tri a₁) → lev (tri b₂) = lev (tri a₁) → tri b₃ = tri b₁ →
    tpos (tri a₁) X a₁ b₁ < tpos (tri a₁) X a₂ b₂ → tpos (tri a₁) X a₂ b₂ < tpos (tri a₁) X a₃ b₃ →
    tpos (tri a₁) X a₃ b₃ < ilen (tri a₁) X → tri b₂ = tri b₁
  /-- `lem:multi-p3t`(iii): the first-edge sequence of a level queue in an
  interval is compatible with `≺_Ĥ`. -/
  level_first : ∀ X a b a' b' (e : G.Adj a b) (e' : G.Adj a' b'), tri a' = tri a →
    tri a ≠ tri b → tri a ≠ tri b' → lev (tri b) = lev (tri a) → lev (tri b') = lev (tri a) →
    cls a' b' e' = cls a b e → (cls a b e).val < 2 → tri b ≠ tri b' →
    tpos (tri a) X a' b' < ilen (tri a) X →
    (∀ c d, G.Adj c d → tri c = tri a → tri d = tri b → lev (tri a) ≤ lev (tri d) →
      tpos (tri a) X c d < ilen (tri a) X → tpos (tri a) X a b ≤ tpos (tri a) X c d) →
    (∀ c d, G.Adj c d → tri c = tri a → tri d = tri b' → lev (tri a) ≤ lev (tri d) →
      tpos (tri a) X c d < ilen (tri a) X → tpos (tri a) X a' b' ≤ tpos (tri a) X c d) →
    tpos (tri a) X a b < tpos (tri a) X a' b' → pos (tri b) < pos (tri b')
  /-- `lem:multi-p3t`(ii), interval part: `Q_t` edges to the next level lie
  in `I_t`, `Q_m` and `Q_b` edges in `I_mb`. -/
  binding_side : ∀ a b (e : G.Adj a b), lev (tri b) = lev (tri a) + 1 →
    ((cls a b e).val = 2 → tpos (tri a) Side.t a b < ilen (tri a) Side.t) ∧
    (3 ≤ (cls a b e).val → tpos (tri a) Side.mb a b < ilen (tri a) Side.mb)
  /-- `lem:multi-p3t`(ii): the first-edge sequence of a binding queue in an
  interval is compatible with the child order. -/
  binding_first : ∀ X a b a' b' (e : G.Adj a b) (e' : G.Adj a' b'), tri a' = tri a →
    lev (tri b) = lev (tri a) + 1 → lev (tri b') = lev (tri a) + 1 →
    cls a' b' e' = cls a b e → comp (tri b) ≠ comp (tri b') →
    tpos (tri a) X a' b' < ilen (tri a) X →
    (∀ c d (f : G.Adj c d), tri c = tri a → lev (tri d) = lev (tri a) + 1 →
      comp (tri d) = comp (tri b) → cls c d f = cls a b e →
      tpos (tri a) X c d < ilen (tri a) X → tpos (tri a) X a b ≤ tpos (tri a) X c d) →
    (∀ c d (f : G.Adj c d), tri c = tri a → lev (tri d) = lev (tri a) + 1 →
      comp (tri d) = comp (tri b') → cls c d f = cls a b e →
      tpos (tri a) X c d < ilen (tri a) X → tpos (tri a) X a' b' ≤ tpos (tri a) X c d) →
    tpos (tri a) X a b < tpos (tri a) X a' b' → comp (tri b) < comp (tri b')
  /-- Proof of `lem:new-admissible-ports`(ii), first step: the sector between
  two binding edges of one queue to one child component contains no
  nonloop incidence to a level at most that of `u`. -/
  sector : ∀ X a b a' b' c d (e : G.Adj a b) (e' : G.Adj a' b'), tri a' = tri a →
    lev (tri b) = lev (tri a) + 1 → lev (tri b') = lev (tri a) + 1 →
    comp (tri b') = comp (tri b) → cls a' b' e' = cls a b e →
    tpos (tri a) X a' b' < ilen (tri a) X →
    G.Adj c d → tri c = tri a → tri d ≠ tri a →
    tpos (tri a) X a b ≤ tpos (tri a) X c d → tpos (tri a) X c d ≤ tpos (tri a) X a' b' →
    lev (tri a) + 1 ≤ lev (tri d)
  /-- Every port has an edge to a tripod of level at most its own
  (a tree edge to a boundary tripod, `sec:tripod-decomposition`). -/
  port_low : ∀ a, ∃ a' b', G.Adj a' b' ∧ tri a' = tri a ∧ path a' = path a ∧
    tri b' ≠ tri a ∧ lev (tri b') ≤ lev (tri a)

namespace Ports
variable {V : Type} {G : SimpleGraph V} (P : Ports G)

/-- An incidence of the rotation at its tripod. -/
def InRot (a b : V) : Prop := G.Adj a b ∧ (P.tri a ≠ P.tri b ∨ P.path a ≠ P.path b)

/-- The incidence `(a,b)` belongs to the interval `I_X(u)`. -/
def InI (u : P.T) (X : Side) (a b : V) : Prop :=
  P.InRot a b ∧ P.tri a = u ∧ P.lev u ≤ P.lev (P.tri b) ∧ P.tpos u X a b < P.ilen u X

/-- The interval `I_X(u)` meets the vertical path `p`. -/
def Meets (u : P.T) (X : Side) (p : Fin 3) : Prop := ∃ a b, P.InI u X a b ∧ P.path a = p

/-- The interval meets all three ports. -/
def Full (u : P.T) (X : Side) : Prop := ∀ p, P.Meets u X p

/-- The least position in `I_X(u)` of an incidence satisfying `R`. -/
noncomputable def minPos (u : P.T) (X : Side) (R : V → V → Prop) : ℕ :=
  if h : ∃ k a b, P.InI u X a b ∧ R a b ∧ P.tpos u X a b = k then Nat.find h else 0

theorem minPos_spec {u : P.T} {X : Side} {R : V → V → Prop}
    (h : ∃ a b, P.InI u X a b ∧ R a b) :
    (∃ a b, P.InI u X a b ∧ R a b ∧ P.tpos u X a b = P.minPos u X R) ∧
    ∀ a b, P.InI u X a b → R a b → P.minPos u X R ≤ P.tpos u X a b := by
  have h' : ∃ k a b, P.InI u X a b ∧ R a b ∧ P.tpos u X a b = k := by
    obtain ⟨a, b, i, q⟩ := h
    exact ⟨_, a, b, i, q, rfl⟩
  unfold minPos
  rw [dif_pos h']
  exact ⟨Nat.find_spec h', fun a b i q => Nat.find_min' h' ⟨a, b, i, q, rfl⟩⟩

/-- The port of the incidence at position `k` of `I_X(u)`. -/
noncomputable def pathAt (u : P.T) (X : Side) (k : ℕ) : Fin 3 :=
  if h : ∃ a b, P.InI u X a b ∧ P.tpos u X a b = k then P.path (Classical.choose h) else 0

theorem pathAt_eq {u : P.T} {X : Side} {a b : V} (h : P.InI u X a b) :
    P.pathAt u X (P.tpos u X a b) = P.path a := by
  have h' : ∃ a' b', P.InI u X a' b' ∧ P.tpos u X a' b' = P.tpos u X a b := ⟨a, b, h, rfl⟩
  unfold pathAt
  rw [dif_pos h']
  obtain ⟨b', i', t'⟩ := Classical.choose_spec h'
  obtain ⟨r, tu, -, -⟩ := h
  obtain ⟨r', tu', -, -⟩ := i'
  subst tu
  have := P.tpos_inj X a b _ b' r.1 r.2 r'.1 r'.2 tu' t'.symm
  rw [← this.1]

/-- The port `α` met first by the traversal of `I_X(u)`. -/
noncomputable def alpha (u : P.T) (X : Side) : Fin 3 :=
  P.pathAt u X (P.minPos u X fun _ _ => True)

/-- The next distinct port `β`. -/
noncomputable def beta (u : P.T) (X : Side) : Fin 3 :=
  P.pathAt u X (P.minPos u X fun a _ => P.path a ≠ P.alpha u X)

/-- Position of a port in the order `β ≺ α ≺ γ` read from `I_X(u)`. -/
noncomputable def rankIn (u : P.T) (X : Side) (p : Fin 3) : Fin 3 :=
  if p = P.beta u X then 0 else if p = P.alpha u X then 1 else 2

/-- **The port order** (`sec:new-path-reordering`): read `I_t(u)` if it
meets all three ports, otherwise `I_mb(u)` if it does, otherwise keep the
given numbering. -/
noncomputable def rank (u : P.T) (p : Fin 3) : Fin 3 :=
  if P.Full u Side.t then P.rankIn u Side.t p
  else if P.Full u Side.mb then P.rankIn u Side.mb p else p

end Ports
end Q33.PhaseB
