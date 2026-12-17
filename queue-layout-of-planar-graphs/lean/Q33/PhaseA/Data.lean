import Q33.TwoQueue

/-!
# Phase A data: an ordered tripod partition with five edge classes

The structure `Q33.PhaseA.Data G` packages everything Phase A consumes.
It describes the (preprocessed) graph `G` together with

* its tripod partition (`tri`, the vertices of the quotient `Ĥ`),
* the quotient order `≺_Ĥ` as injective ranks `pos`,
* the port order `≺_u` inside each tripod, recorded directly as the
  position `port v : Fin 3` of the vertical path of `v`,
* the BFS **layers** `layer` of `G` and the **levels** `lev` of `Ĥ`,
* the child order of level components as monotone ranks `comp`,
* the five queues of `Ĥ` (`cls`, values `0,1` = `Q₁,Q₂`, values
  `2,3,4` = binding queues) on edges between distinct tripods.

Edges of `Ĥ` between distinct tripods are the edges of `G` between distinct
tripods, so every edge keeps its identity and its ports at both ends.
Intra-tripod edges of `G` are loops or vertical path edges of `Ĥ`; they are
treated separately in the final count.

Each hypothesis records the arXiv claim (labels of `queues33.tex`) that
justifies it and the later lemma that discharges it.

| field | paper claim | discharged by |
|---|---|---|
| `sep` | vertical paths meet each layer at most once (`sec:tripod-decomposition`) | Phase C |
| `layer_adj` | BFS layers: edges join equal or consecutive layers | Phase C |
| `lev_mono`, `comp_mono` | `≺_Ĥ` lists levels, then components, consecutively (`sec:new-assignment`) | Phase B |
| `binding_lev` | binding edges join consecutive levels (`sec:p3t`) | Phase B |
| `queue` | `lem:multi-p3t`: the five classes are queues of `Ĥ` | Phase B |
| `binding_parent` | `lem:multi-p3t`(i) | Phase B |
| `level_ports` | `lem:new-admissible-ports`(i) | Phase B |
| `binding_ports` | `lem:new-admissible-ports`(ii) | Phase B |
| `miss` | `lem:new-structure`(iii) (an initial tripod uses one port) | Phase C |
| `noncross` | intra-tripod noncrossing (proof of `thm:main`, lines 1452–1457) | Phase C |

The port names of `sec:new-path-reordering` satisfy `β ≺_u α ≺_u γ`, so
`β`, `α`, `γ` are the ports at positions `0`, `1`, `2`.
-/
namespace Q33.PhaseA

/-- The data consumed by Phase A. See the module docstring for the source
of every hypothesis. -/
structure Data {V : Type} (G : SimpleGraph V) where
  /-- tripods, i.e. vertices of the quotient `Ĥ` -/
  T : Type
  tri : V → T
  /-- ranks of the quotient order `≺_Ĥ` -/
  pos : T → ℕ
  pos_inj : Function.Injective pos
  /-- position of the vertical path of `v` in the chosen port order `≺_u` -/
  port : V → Fin 3
  /-- BFS layer of `v` in `G` -/
  layer : V → ℕ
  /-- A vertical path meets each layer at most once. -/
  sep : ∀ u v, tri u = tri v → port u = port v → layer u = layer v → u = v
  /-- BFS layering: adjacent vertices have layers differing by at most one. -/
  layer_adj : ∀ u v, G.Adj u v → layer u ≤ layer v + 1
  /-- the queue of `Ĥ` of an edge between distinct tripods -/
  cls : ∀ u v, G.Adj u v → Fin 5
  cls_symm : ∀ u v (e : G.Adj u v), cls v u e.symm = cls u v e
  /-- level of a tripod in `Ĥ` -/
  lev : T → ℕ
  lev_mono : ∀ s t, pos s < pos t → lev s ≤ lev t
  /-- rank of the level component in the child order -/
  comp : T → ℕ
  comp_mono : ∀ s t, pos s < pos t → comp s ≤ comp t
  /-- Binding queues join consecutive levels. -/
  binding_lev : ∀ u v (e : G.Adj u v), tri u ≠ tri v → 2 ≤ (cls u v e).val →
    lev (tri u) + 1 = lev (tri v) ∨ lev (tri v) + 1 = lev (tri u)
  /-- `lem:multi-p3t`: each class is a queue of `Ĥ` in `≺_Ĥ`. -/
  queue : ∀ a b c d (e : G.Adj a b) (f : G.Adj c d), tri a ≠ tri b → tri c ≠ tri d →
    cls a b e = cls c d f →
    ¬ (pos (tri a) < pos (tri c) ∧ pos (tri c) < pos (tri d) ∧ pos (tri d) < pos (tri b))
  /-- `lem:multi-p3t`(i): in a binding queue, all edges from one child
  component to the preceding level share their parent endpoint. -/
  binding_parent : ∀ a b c d (e : G.Adj a b) (f : G.Adj c d), cls a b e = cls c d f →
    2 ≤ (cls a b e).val → lev (tri a) + 1 = lev (tri b) → lev (tri c) + 1 = lev (tri d) →
    comp (tri b) = comp (tri d) → tri a = tri c
  /-- `lem:new-admissible-ports`(i), with `β,α,γ` at positions `0,1,2`. -/
  level_ports : ∀ xβ yβ xα yα xγ yγ (eβ : G.Adj xβ yβ) (eα : G.Adj xα yα) (eγ : G.Adj xγ yγ),
    cls xα yα eα = cls xβ yβ eβ → cls xγ yγ eγ = cls xβ yβ eβ → (cls xβ yβ eβ).val < 2 →
    tri xα = tri xβ → tri xγ = tri xβ → port xβ = 0 → port xα = 1 → port xγ = 2 →
    tri yβ ≠ tri xβ → tri yα ≠ tri xβ → tri yγ ≠ tri xβ →
    ((pos (tri xβ) < pos (tri yβ) ∧ pos (tri xβ) < pos (tri yα) ∧ pos (tri xβ) < pos (tri yγ)) ∨
      (pos (tri yβ) < pos (tri xβ) ∧ pos (tri yα) < pos (tri xβ) ∧ pos (tri yγ) < pos (tri xβ))) →
    tri yβ ≠ tri yγ → pos (tri yβ) < pos (tri yγ)
  /-- `lem:new-admissible-ports`(ii), with `β,α,γ` at positions `0,1,2`:
  `C_γ ⪯ C_α ⪯ C_β` is impossible in the child order. -/
  binding_ports : ∀ xβ yβ xα yα xγ yγ (eβ : G.Adj xβ yβ) (eα : G.Adj xα yα) (eγ : G.Adj xγ yγ),
    cls xα yα eα = cls xβ yβ eβ → cls xγ yγ eγ = cls xβ yβ eβ → 2 ≤ (cls xβ yβ eβ).val →
    tri xα = tri xβ → tri xγ = tri xβ → port xβ = 0 → port xα = 1 → port xγ = 2 →
    lev (tri yβ) = lev (tri xβ) + 1 → lev (tri yα) = lev (tri xβ) + 1 →
    lev (tri yγ) = lev (tri xβ) + 1 →
    ¬ (comp (tri yγ) ≤ comp (tri yα) ∧ comp (tri yα) ≤ comp (tri yβ))
  /-- `lem:new-structure`(iii): of two distinct tripods, one has a port that
  no edge joins to the other. -/
  miss : ∀ s t, s ≠ t → ∃ p : Fin 3,
    (∀ a b, G.Adj a b → tri a = s → tri b = t → port a ≠ p) ∨
    (∀ a b, G.Adj a b → tri a = t → tri b = s → port a ≠ p)
  /-- Intra-tripod noncrossing: no two edges join the first and third
  vertical paths across two consecutive layers in opposite directions. -/
  noncross : ∀ a b c d, G.Adj a b → G.Adj c d → tri b = tri a → tri c = tri a →
    tri d = tri a → layer c = layer a → layer b = layer a + 1 → layer d = layer a + 1 →
    port a = 0 → port b = 2 → port c = 2 → port d = 0 → False

variable {V : Type} {G : SimpleGraph V} (D : Data G)

/-- Position in the port order `≺_{Ĥ^△}`: tripods by `≺_Ĥ`, then ports. -/
def Data.xpos (v : V) : ℕ := 3 * D.pos (D.tri v) + (D.port v).val

theorem Data.port_lt (v : V) : (D.port v).val < 3 := (D.port v).isLt

theorem Data.tri_of_pos {u v : V} (h : D.pos (D.tri u) = D.pos (D.tri v)) :
    D.tri u = D.tri v := D.pos_inj h

theorem Data.pos_ne {u v : V} (h : D.tri u ≠ D.tri v) :
    D.pos (D.tri u) ≠ D.pos (D.tri v) := fun e => h (D.pos_inj e)

theorem Data.xpos_ne {u v : V} (h : D.tri u ≠ D.tri v) : D.xpos u ≠ D.xpos v := by
  intro eq
  apply D.pos_ne h
  unfold Data.xpos at eq
  have := D.port_lt u
  have := D.port_lt v
  omega

theorem Data.comp_le {s t : D.T} (h : D.pos s ≤ D.pos t) : D.comp s ≤ D.comp t := by
  rcases h.lt_or_eq with l|l
  · exact D.comp_mono s t l
  · rw [D.pos_inj l]

theorem Data.lev_le {s t : D.T} (h : D.pos s ≤ D.pos t) : D.lev s ≤ D.lev t := by
  rcases h.lt_or_eq with l|l
  · exact D.lev_mono s t l
  · rw [D.pos_inj l]

theorem Data.cls_eq_symm {u v : V} (e : G.Adj u v) {Q : Fin 5} (h : D.cls u v e = Q) :
    D.cls v u e.symm = Q := (D.cls_symm u v e).trans h

end Q33.PhaseA
