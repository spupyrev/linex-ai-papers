import Mathlib.Combinatorics.SimpleGraph.Dart
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Path
import Mathlib.Algebra.Group.End

/-!
# Planarity: the definition a reader must trust

A *rotation system* of a simple graph `G` chooses, at every vertex, a cyclic
order of the darts leaving it. It is a permutation `next` of the darts that
fixes the origin of every dart and acts as a single cycle on the darts of
each vertex. Both orientations of every edge are darts (`SimpleGraph.Dart`).

The *face permutation* reverses a dart and then takes the next dart at its
new origin: `face d = next d.symm`. Faces are its cycles (orbits).

`IsPlanar G` asks for one rotation system such that every connected
component `C` containing an edge satisfies Euler's formula
`|V(C)| + |F(C)| = |E(C)| + 2`. Components without edges, that is
isolated vertices, impose no condition.

This is the combinatorial (Heffter–Edmonds–Ringel) description of an
embedding in the sphere: a connected graph with a rotation system of Euler
genus `0` is exactly a connected graph with a cellular embedding in the
sphere. The equivalence with drawings in the plane is classical and is not
formalized here.
-/
namespace Planar

variable {V : Type} (G : SimpleGraph V)

/-- A rotation system: a cyclic order of the darts at every vertex. -/
structure Rotation where
  next : Equiv.Perm G.Dart
  fst_next : ∀ d, (next d).fst = d.fst
  cyclic : ∀ d d' : G.Dart, d.fst = d'.fst → ∃ n : ℕ, (next ^ n) d = d'

variable {G}

/-- Reversal of darts as a permutation. -/
def dartReverse : Equiv.Perm G.Dart :=
  Function.Involutive.toPerm _ SimpleGraph.Dart.symm_involutive

/-- The face permutation: reverse a dart, then take the next dart at its
new origin. -/
def Rotation.face (R : Rotation G) : Equiv.Perm G.Dart := dartReverse.trans R.next

theorem Rotation.face_apply (R : Rotation G) (d : G.Dart) : R.face d = R.next d.symm := rfl

/-- Two darts lie on the same face. -/
def Rotation.SameFace (R : Rotation G) (d d' : G.Dart) : Prop := ∃ n : ℕ, (R.face ^ n) d = d'

open Classical in
/-- Number of vertices of a component. -/
noncomputable def compVerts [Fintype V] (C : G.ConnectedComponent) : ℕ :=
  (Finset.univ.filter fun v => G.connectedComponentMk v = C).card

open Classical in
/-- Number of edges of a component. -/
noncomputable def compEdges [Fintype V] (C : G.ConnectedComponent) : ℕ :=
  (G.edgeFinset.filter fun e => ∀ v ∈ e, G.connectedComponentMk v = C).card

open Classical in
/-- Number of faces of a component: the number of distinct orbits of the
face permutation among the darts of the component. -/
noncomputable def Rotation.compFaces [Fintype V] (R : Rotation G) (C : G.ConnectedComponent) : ℕ :=
  ((Finset.univ.filter fun d : G.Dart => G.connectedComponentMk d.fst = C).image
    fun d => Finset.univ.filter (R.SameFace d)).card

/-- **Planarity.** Some rotation system satisfies Euler's formula
`|V| + |F| = |E| + 2` in every connected component with an edge. -/
def IsPlanar [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ R : Rotation G, ∀ C : G.ConnectedComponent,
    (∃ v w, G.Adj v w ∧ G.connectedComponentMk v = C) →
      compVerts C + R.compFaces C = compEdges C + 2

end Planar
