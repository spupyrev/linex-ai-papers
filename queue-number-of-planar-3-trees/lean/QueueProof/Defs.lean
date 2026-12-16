import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Queue layouts: the definitions a reader must trust

* `QueueLayout G k`: a linear order on the vertices together with a queue
  (an element of `Fin k`) for every edge, such that no two nested edges share
  a queue.
* Two edges `ab` and `cd` with `a ≺ b`, `c ≺ d` are nested when
  `a ≺ c ≺ d ≺ b` (or the symmetric condition). We record this as
  `Nests ord a b c d`: "edge `ab` strictly contains edge `cd`".

These definitions apply to any simple graph and any number of queues.
-/

namespace QueueProof

variable {V : Type*}

/-- `Nests lt a b c d`: in the strict order `lt`, `a ≺ c ≺ d ≺ b`, i.e. the
pair `(a,b)` strictly contains the pair `(c,d)`. -/
def Nests (lt : V → V → Prop) (a b c d : V) : Prop :=
  lt a c ∧ lt c d ∧ lt d b

/-- A `k`-queue layout of `G`. The queue of an edge is given on ordered pairs
of adjacent vertices and must not depend on the orientation. -/
structure QueueLayout (G : SimpleGraph V) (k : ℕ) where
  /-- the linear order `≺` on the vertices -/
  ord : LinearOrder V
  /-- the queue of the edge `uv` -/
  queue : ∀ u v : V, G.Adj u v → Fin k
  queue_symm : ∀ u v (h : G.Adj u v), queue v u h.symm = queue u v h
  /-- no queue contains two nested edges -/
  no_nest : ∀ a b c d (hab : G.Adj a b) (hcd : G.Adj c d),
    Nests ord.lt a b c d → queue a b hab ≠ queue c d hcd

/-- A rainbow is a family of edges with ordered ends. Each pair nests in
one of the two directions. Strict inequalities imply all ends are distinct. -/
def Rainbow (G : SimpleGraph V) (lt : V → V → Prop) {r : ℕ} (a b : Fin r → V) : Prop :=
  (∀ i, G.Adj (a i) (b i) ∧ lt (a i) (b i)) ∧
  ∀ i j, i ≠ j → Nests lt (a i) (b i) (a j) (b j) ∨ Nests lt (a j) (b j) (a i) (b i)

end QueueProof
