import Planar.Tripod

/-!
# Local facts about regions

A region is a face chain `s ∈ Inv R`; its boundary is the edge chain
`D₂ s`. A vertex is *off the boundary* if no boundary edge is incident to it.

* `interior_or_exterior`: a vertex off the boundary is interior (all its
  darts in the region) or exterior (none).
* `nbr_closure`: a neighbour of an interior vertex is interior or on the
  boundary.
-/
namespace Planar
open SimpleGraph Classical

variable {V : Type} {G : SimpleGraph V} (R : Rotation G)

/-- No boundary edge of the region is incident to `v`. -/
def OffBoundary (s : G.Dart → F2) (v : V) : Prop := ∀ d : G.Dart, d.fst = v → D2 s d = 0

theorem interior_or_exterior {s : G.Dart → F2} (hs : s ∈ Inv R) {v : V} (hv : OffBoundary s v) :
    Interior s v ∨ ∀ d : G.Dart, d.fst = v → s d = 0 := by
  have const := side_vertex R hs (fun d => rfl) hv
  by_cases h : ∃ d : G.Dart, d.fst = v ∧ s d = 1
  · obtain ⟨d₀, h₀, e₀⟩ := h
    left
    intro d hd
    rw [const d d₀ hd h₀, e₀]
  · right
    intro d hd
    push_neg at h
    rcases F2_cases (s d) with e|e
    · exact e
    · exact absurd e (h d hd)

/-- A neighbour of an interior vertex is interior or on the boundary. -/
theorem nbr_closure {s : G.Dart → F2} (hs : s ∈ Inv R) {v w : V} (hv : Interior s v)
    (e : G.Adj w v) : Interior s w ∨ ¬ OffBoundary s w := by
  by_cases hw : OffBoundary s w
  · rcases interior_or_exterior R hs hw with h|h
    · exact .inl h
    · exfalso
      have := h ⟨(w, v), e⟩ rfl
      rw [interior_nbr R hs hv e] at this
      exact absurd this (by decide)
  · exact .inr hw

end Planar

namespace Planar
open SimpleGraph Classical
variable {V : Type} {G : SimpleGraph V} (R : Rotation G)

/-- A vertex with darts inside and outside a region is incident to its
boundary. -/
theorem mixed_on_boundary {s : G.Dart → F2} (hs : s ∈ Inv R) {v : V}
    {d₁ d₀ : G.Dart} (h₁ : d₁.fst = v) (e₁ : s d₁ = 1) (h₀ : d₀.fst = v) (e₀ : s d₀ = 0) :
    ¬ OffBoundary s v := by
  intro hv
  rcases interior_or_exterior R hs hv with h|h
  · rw [h d₀ h₀] at e₀; exact absurd e₀ (by decide)
  · rw [h d₁ h₁] at e₁; exact absurd e₁ (by decide)

/-- A non-interior vertex adjacent to an interior vertex is incident to the
boundary. -/
theorem hit_on_boundary {s : G.Dart → F2} (hs : s ∈ Inv R) {v w : V} (hv : Interior s v)
    (e : G.Adj w v) (hw : ¬ Interior s w) : ¬ OffBoundary s w := by
  have e1 := interior_nbr R hs hv e
  have : ∃ d : G.Dart, d.fst = w ∧ s d = 0 := by
    by_contra hn
    push_neg at hn
    apply hw
    intro d hd
    rcases F2_cases (s d) with x|x
    · exact absurd x (hn d hd)
    · exact x
  obtain ⟨d₀, h₀, e₀⟩ := this
  exact mixed_on_boundary R hs rfl e1 h₀ e₀

end Planar
