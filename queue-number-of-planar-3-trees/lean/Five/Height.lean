import QueueProof.Obstruction
import Mathlib.Data.Nat.Lattice

/-! ## Rainbows in a fixed order (paper lines 91–103)

An edge set is a simple graph on the original vertex type. The order is
explicit here because we compare two orders on the very same vertices.
A natural-number supremum is used only with a bound on all witnesses.
-/
namespace Five
open QueueProof
variable {V : Type} {G : SimpleGraph V} {lt : V → V → Prop} {r k : ℕ}

/-- Lines 98–99. A witness uses `QueueProof.Rainbow`. -/
def Has (G : SimpleGraph V) (lt : V → V → Prop) (r : ℕ) : Prop :=
  ∃ a b : Fin r → V, Rainbow G lt a b

/-- Lines 99–100. Quantify over all finite witnesses, even on an infinite graph. -/
def Bounded (G : SimpleGraph V) (lt : V → V → Prop) (k : ℕ) : Prop :=
  ∀ ⦃r⦄, Has G lt r → r ≤ k

/-- Lines 99–100. The largest attained size when bounded. -/
noncomputable def height (G : SimpleGraph V) (lt : V → V → Prop) : ℕ :=
  sSup {r | Has G lt r}

theorem emptyBow (G : SimpleGraph V) (lt : V → V → Prop) : Has G lt 0 :=
  ⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

theorem Bounded.attained (h : Bounded G lt k) : Has G lt (height G lt) :=
  Nat.sSup_mem (s := {r | Has G lt r}) ⟨0,emptyBow G lt⟩ ⟨k,fun _ e => h e⟩

theorem Bounded.le (h : Bounded G lt k) : height G lt ≤ k := h h.attained

theorem Has.le_height (e : Has G lt r) (h : Bounded G lt k) : r ≤ height G lt :=
  le_csSup (s := {r | Has G lt r}) ⟨k,fun _ p => h p⟩ e

/-- Lines 98–103. Keep any initial subfamily of the indexed edges. -/
theorem Has.take (h : Has G lt r) (m : k ≤ r) : Has G lt k := by
  obtain ⟨a,b,e,p⟩ := h
  let f := Fin.castLE m
  have inj : Function.Injective f := fun _ _ eq => Fin.ext (congrArg (@Fin.val r) eq)
  exact ⟨a ∘ f,b ∘ f,fun i => e _,fun i j n => p _ _ (inj.ne n)⟩

/-- Lines 99–103. A layout bounds all finite rainbow witnesses. -/
theorem layoutBound (L : QueueLayout G k) : Bounded G L.ord.lt k := by
  intro r h
  by_contra! bad
  obtain ⟨_,_,e⟩ := h.take bad
  exact L.noRainbow e

theorem oneBow {a b : V} (e : G.Adj a b) (l : lt a b) : Has G lt 1 := by
  refine ⟨fun _ => a,fun _ => b,fun _ => ⟨e,l⟩,?_⟩
  exact fun i j n => (n (Subsingleton.elim i j)).elim

/-- Lines 98–101. Add the outer edge x,y to the rainbow a,b. -/
theorem prepend {a b : Fin r → V} {x y : V}
    (h : Rainbow G lt a b) (e : G.Adj x y) (xy : lt x y)
    (outer : ∀ i, Nests lt x y (a i) (b i)) :
    Rainbow G lt (Fin.cons x a) (Fin.cons y b) := by
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => simpa using And.intro e xy
    | succ j => simpa using h.1 j
  intro i j n
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact (n rfl).elim
  · left; simpa using outer _
  · right; simpa using outer _
  · simp only [Fin.cons_succ]
    exact h.2 _ _ (fun eq => n (congrArg Fin.succ eq))

/-- Lines 100–101. The oriented edge x,y is required to be outermost. -/
def Starts (G : SimpleGraph V) (lt : V → V → Prop) (x y : V) : ℕ → Prop
  | 0 => True
  | r+1 => ∃ a b : Fin r → V, G.Adj x y ∧ lt x y ∧ Rainbow G lt a b ∧
      ∀ i, Nests lt x y (a i) (b i)

/-- Lines 100–101. Edges are named in increasing order. -/
noncomputable def rank (G : SimpleGraph V) (lt : V → V → Prop) (x y : V) : ℕ :=
  sSup {r | Starts G lt x y r}

variable {x y : V}
theorem Starts.has (z : Starts G lt x y r) : Has G lt r := by
  cases r with
  | zero => exact emptyBow G lt
  | succ n =>
    obtain ⟨a,b,e,l,h,p⟩ := z
    exact ⟨_,_,prepend h e l p⟩

theorem rank_attained (h : Bounded G lt k) (x y : V) :
    Starts G lt x y (rank G lt x y) :=
  Nat.sSup_mem (s := {r | Starts G lt x y r}) ⟨0,trivial⟩ ⟨k,fun _ e => h (Starts.has e)⟩

theorem rank_le (h : Bounded G lt k) (x y : V) : rank G lt x y ≤ height G lt :=
  (rank_attained h x y).has.le_height h

theorem Starts.le_rank (z : Starts G lt x y r) (h : Bounded G lt k) : r ≤ rank G lt x y :=
  le_csSup (s := {r | Starts G lt x y r}) ⟨k,fun _ e => h (Starts.has e)⟩ z

variable [LinearOrder V]

/-- Lines 99–100. In the absence of edges the only possible size is zero. -/
theorem height_empty (empty : ∀ x y, ¬ G.Adj x y) : height G (· < ·) = 0 := by
  have b : Bounded G (· < ·) 0 := by
    rintro r ⟨a,c,h⟩
    by_contra! pos
    exact empty _ _ (h.1 ⟨0,pos⟩).1
  exact Nat.eq_zero_of_le_zero b.le

/-- Lines 100–101. An edge is itself a rainbow with that edge outermost. -/
theorem rank_pos (h : Bounded G (· < ·) k) (e : G.Adj x y) (xy : x < y) :
    0 < rank G (· < ·) x y := by
  obtain ⟨a,b,p⟩ := emptyBow G (· < ·)
  have z : Starts G (· < ·) x y 1 := ⟨a,b,e,xy,p,fun i => Fin.elim0 i⟩
  exact z.le_rank h

/-- Lines 101–102. Strict nesting forces strictly different ranks. -/
theorem rank_strict {u v : V} (h : Bounded G (· < ·) k)
    (e : G.Adj x y) (n : Nests (· < ·) x y u v) :
    rank G (· < ·) u v < rank G (· < ·) x y := by
  have xy := lt_trans n.1 (lt_trans n.2.1 n.2.2)
  apply Starts.le_rank _ h
  have inner := rank_attained h u v
  generalize rank G (· < ·) u v = m at inner ⊢
  cases m with
  | zero =>
    obtain ⟨a,b,p⟩ := emptyBow G (· < ·)
    exact ⟨a,b,e,xy,p,fun i => Fin.elim0 i⟩
  | succ m =>
    obtain ⟨a,b,uv,l,p,f⟩ := inner
    refine ⟨_,_,e,xy,prepend p uv l f,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => simpa using n
    | succ j =>
      simp only [Fin.cons_succ]
      exact ⟨lt_trans n.1 (f j).1,(f j).2.1,lt_trans (f j).2.2 n.2.2⟩

end Five
