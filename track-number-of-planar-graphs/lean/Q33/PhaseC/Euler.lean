import Q33.PhaseC.Homology

/-!
# Euler's formula for a connected planar graph

For a connected planar graph with an edge, `Planar` provides a rotation
system with `|V| + |F| = |E| + 2`, in the counts of `Q33.PhaseC.Homology`.
-/
namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V}

theorem euler_connected (hP : Planar G) (hG : G.Connected) (hE : ∃ u v, G.Adj u v) :
    ∃ R : Rotation G, Fintype.card V + faceCount R = G.edgeFinset.card + 2 := by
  obtain ⟨R, hR⟩ := hP
  obtain ⟨u, v, e⟩ := hE
  have h := hR (G.connectedComponentMk u) ⟨u, v, e, rfl⟩
  have all : ∀ w, G.connectedComponentMk w = G.connectedComponentMk u := fun w =>
    ConnectedComponent.sound (hG.preconnected w u)
  refine ⟨R, ?_⟩
  have hv : compVerts (G.connectedComponentMk u) = Fintype.card V := by
    unfold compVerts
    have key : ∀ w ∈ (Finset.univ : Finset V), G.connectedComponentMk w = G.connectedComponentMk u :=
      fun w _ => all w
    rw [← Finset.card_univ]
    convert congrArg Finset.card (Finset.filter_true_of_mem key)
  have he : compEdges (G.connectedComponentMk u) = G.edgeFinset.card := by
    unfold compEdges
    have key : ∀ x ∈ G.edgeFinset, ∀ w ∈ x, G.connectedComponentMk w = G.connectedComponentMk u :=
      fun _ _ w _ => all w
    convert congrArg Finset.card (Finset.filter_true_of_mem key)
  have hf : R.compFaces (G.connectedComponentMk u) = faceCount R := by
    unfold Rotation.compFaces faceCount faces orbit
    have key : ∀ d ∈ (Finset.univ : Finset G.Dart),
        G.connectedComponentMk d.fst = G.connectedComponentMk u := fun d _ => all d.fst
    convert congrArg (fun s => (Finset.image (fun d => Finset.univ.filter (R.SameFace d)) s).card)
      (Finset.filter_true_of_mem key)
  rw [hv, he, hf] at h
  exact h

end Q33.PhaseC
