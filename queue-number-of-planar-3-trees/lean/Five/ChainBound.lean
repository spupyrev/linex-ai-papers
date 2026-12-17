import Five.Ramsey
import Five.Chains

/-! ## The homogeneous copies (lem:chain-bound, lines 556–581)

Copies are edge-preserving maps into an ordered ambient graph. Extra
ambient edges cause no difficulty. Connectivity is used in the form of
induction along edges with both ends in the indicated set.
-/
namespace Five
open QueueProof
variable {W V : Type} {H : SimpleGraph W} {G : SimpleGraph V} {S : Set W} {m k : ℕ}

/-- Lines 557–558. A property propagated along edges holds on the whole
set once it holds at one vertex. This is also meaningful for an empty set. -/
def ConnectedOn (H : SimpleGraph W) (D : Set W) :=
  ∀ P : W → Prop, (∀ x ∈ D, ∀ y ∈ D, H.Adj x y → P x → P y) →
    ∀ x ∈ D, P x → ∀ y ∈ D, P y

/-- Lines 559–561. Equality between images can occur only at corresponding
vertices, and distinct copies identify exactly the shared vertices. -/
structure Copies (H : SimpleGraph W) (G : SimpleGraph V) (S : Set W) (m : ℕ) where
  atC : Fin m → W → V
  eq : ∀ i j x y, atC i x = atC j y ↔ x = y ∧ (i = j ∨ x ∈ S)
  edge : ∀ i, ∀ {x y}, H.Adj x y → G.Adj (atC i x) (atC i y)

namespace Copies
variable (F : Copies H G S m)

theorem inj (i) : Function.Injective (F.atC i) := fun x y e => ((F.eq i i x y).mp e).1

def select {n} (f : Fin n → Fin m) (inj : Function.Injective f) : Copies H G S n where
  atC i := F.atC (f i)
  eq i j x y := by rw [F.eq,inj.eq_iff]
  edge i := F.edge (f i)

end Copies

/-- Lines 570–574. Only comparisons within one copy and across an increasing
pair are needed from the order record. -/
structure Uniform [LinearOrder V] (H : SimpleGraph W) (G : SimpleGraph V)
    (S : Set W) (k : ℕ) extends Copies H G S (k+1) where
  same : ∀ i j x y, atC i x < atC i y ↔ atC j x < atC j y
  mixed : ∀ ⦃i j p q⦄, i < j → p < q → ∀ x y, atC i x < atC j y ↔ atC p x < atC q y

variable [LinearOrder V]

namespace Copies

abbrev Record (W : Type) := Bool → Bool → W → W → Bool

/-- Lines 567–574. A sufficient number of copies depends only on H's
vertex type and the desired height bound. -/
def needed (W : Type) [Fintype W] [DecidableEq W] (k : ℕ) :=
  Ramsey.rows (Fintype.card (Record W)) (Fintype.card (Record W) * (k+1))

theorem uniform [Fintype W] [DecidableEq W] (hk : 2 ≤ k) (F : Copies H G S (needed W k)) :
    ∃ R : Uniform H G S k, ∀ i, ∃ j, R.atC i = F.atC j := by
  let record (i j : Fin (needed W k)) : Record W :=
    fun a b x y => decide (F.atC (if a then j else i) x < F.atC (if b then j else i) y)
  obtain ⟨f,z,mono,_,eq⟩ := Ramsey.pairs record (k+1) Finset.univ (by
    rw [Finset.card_univ,Fintype.card_fin]; exact le_rfl)
  let R := F.select f mono.injective
  have read (a b : Bool) {i j : Fin (k+1)} (l : i < j) (x y : W) :
      (R.atC (if a then j else i) x < R.atC (if b then j else i) y) ↔ z a b x y = true := by
    rw [← eq i j l]
    cases a <;> cases b <;> simp [record,R,select]
  let mid : Fin (k+1) := ⟨1,by omega⟩
  have first : (0 : Fin (k+1)) < mid := by change 0 < (1 : ℕ); decide
  have last : mid < Fin.last k := by change 1 < k; exact hk
  have carry (i : Fin (k+1)) (x y) :
      R.atC i x < R.atC i y ↔ R.atC mid x < R.atC mid y := by
    rcases lt_or_ge i (Fin.last k) with l|l
    · exact (read false false l x y).trans (read false false last x y).symm
    have t := first.trans_le (last.le.trans l)
    exact (read true true t x y).trans (read true true first x y).symm
  exact ⟨⟨R,fun i j x y => (carry i x y).trans (carry j x y).symm,
    fun _ _ _ _ l h x y => (read false true l x y).trans (read false true h x y).symm⟩,
    fun i => ⟨f i,rfl⟩⟩
end Copies

namespace Uniform
variable (R : Uniform H G S k)

def Increasing (x : W) := StrictMono (fun i => R.atC i x)
def Decreasing (x : W) := StrictAnti (fun i => R.atC i x)

theorem directions (x : W) (p : x ∉ S) : R.Increasing x ∨ R.Decreasing x := by
  by_cases inc : R.Increasing x
  · exact .inl inc
  right
  intro i j l
  have ne : R.atC i x ≠ R.atC j x := fun e =>
    ((R.eq _ _ _ _).mp e).2.elim l.ne p
  rcases lt_or_gt_of_ne ne with t|t
  · exact (inc (fun _ _ h => (R.mixed l h x x).mp t)).elim
  exact t

/-- Lines 576–581. Opposite directions on an edge give a rainbow, with
the outermost copy determined by the order of x and y. -/
theorem agree (b : Bounded G (· < ·) k) {x y} (e : H.Adj x y)
    (hx : R.Increasing x) (hy : R.Decreasing y) : False := by
  have bad : Has G (· < ·) (k+1) := by
    rcases lt_or_gt_of_ne (R.edge 0 e).ne with l|l
    · have lt (i) := (R.same 0 i x y).mp l
      refine ⟨fun i => R.atC i x,fun i => R.atC i y,fun i => ⟨R.edge i e,lt i⟩,?_⟩
      intro i j ne
      rcases lt_or_gt_of_ne ne with t|t
      · exact .inl ⟨hx t,lt j,hy t⟩
      · exact .inr ⟨hx t,lt i,hy t⟩
    · have lt (i) := (R.same 0 i y x).mp l
      refine ⟨fun i => R.atC i y,fun i => R.atC i x,fun i => ⟨R.edge i e.symm,lt i⟩,?_⟩
      intro i j ne
      rcases lt_or_gt_of_ne ne with t|t
      · exact .inr ⟨hy t,lt i,hx t⟩
      · exact .inl ⟨hy t,lt j,hx t⟩
  exact (Nat.not_succ_le_self _) (b bad)

def backward : Uniform H G S k where
  toCopies := R.toCopies.select Fin.rev Fin.rev_injective
  same i j := R.same i.rev j.rev
  mixed := by
    intro i j p q l h x y
    change (R.atC i.rev x < R.atC j.rev y) ↔ (R.atC p.rev x < R.atC q.rev y)
    rw [← not_le,← not_le,le_iff_eq_or_lt,le_iff_eq_or_lt,
      R.mixed (Fin.rev_lt_rev.mpr l) (Fin.rev_lt_rev.mpr h) y x,R.eq,R.eq]
    simp [Fin.rev_inj,l.ne.symm,h.ne.symm]

/-- Lines 581–582. Renumber once, preserving the homogeneous record. -/
theorem normalize (b : Bounded G (· < ·) k) (conn : ConnectedOn H Sᶜ) :
    ∃ T : Uniform H G S k, (∀ i, ∃ j, T.atC i = R.atC j) ∧
      ∀ x ∉ S, T.Increasing x := by
  by_cases h : ∃ x ∉ S, R.Increasing x
  · obtain ⟨x,p,u⟩ := h
    refine ⟨R,fun i => ⟨i,rfl⟩,conn R.Increasing ?_ x p u⟩
    intro a _ c hc e ha
    exact (R.directions c hc).resolve_right (R.agree b e ha)
  refine ⟨R.backward,fun i => ⟨i.rev,rfl⟩,?_⟩
  intro x p
  have d := (R.directions x p).resolve_left (fun l => h ⟨x,p,l⟩)
  exact fun _ _ l => d (Fin.rev_lt_rev.mpr l)
end Uniform
end Five

/-! ## Consecutive groups from a common record (lines 583–598)

The key of x is the set of vertices whose copies all precede all copies
of x. Equality of keys expresses the paper's equivalence relation. The
proof uses copies 1, 2, 3 to establish the transitivity needed for this.
-/
namespace Five
variable {W V : Type} {H : SimpleGraph W} {G : SimpleGraph V} {S : Set W} {k : ℕ}
  [LinearOrder V]

/-- Lines 581–585. The private vertices have been made increasing. -/
structure Aligned (H : SimpleGraph W) (G : SimpleGraph V) (S : Set W) (k : ℕ)
    extends Uniform H G S k where
  size : 2 ≤ k
  inc : ∀ x ∉ S, toUniform.Increasing x

namespace Aligned
variable (R : Aligned H G S k) {x y z : W}

def before (x y : W) := ∀ i j, R.atC i x < R.atC j y

theorem mono (x) : Monotone (fun i => R.atC i x) := by
  by_cases p : x ∈ S
  · exact fun i j _ => le_of_eq ((R.eq i j x x).mpr ⟨rfl,.inr p⟩)
  exact (R.inc x p).monotone

theorem before_iff : R.before x y ↔ R.atC (Fin.last k) x < R.atC 0 y :=
  ⟨fun t => t _ _,fun l i j => lt_of_le_of_lt (R.mono x (Fin.le_last i))
    (lt_of_lt_of_le l (R.mono y (Fin.zero_le j)))⟩

/-- Lines 583–585. Without strict separation, x in an earlier copy is at
most y in a later copy. Equality is possible only at a shared singleton. -/
theorem overlap (n : ¬ R.before y x) {i j} (l : i < j) : R.atC i x ≤ R.atC j y := by
  have a : R.atC 0 x ≤ R.atC (Fin.last k) y := le_of_not_gt (fun e => n (R.before_iff.mpr e))
  have f : (0 : Fin (k+1)) < Fin.last k := by change 0 < k; have := R.size; omega
  rcases a.eq_or_lt with e|t
  · obtain ⟨p,q⟩ := (R.eq _ _ _ _).mp e
    exact le_of_eq ((R.eq _ _ _ _).mpr ⟨p,.inr (q.resolve_left f.ne)⟩)
  exact ((R.mixed f l x y).mp t).le

/-- Lines 586–589. The three-copy argument rules out a gap from x to z. -/
theorem bridge (a : R.before x z) : R.before x y ∨ R.before y z := by
  by_contra! bad
  let m : Fin (k+1) := ⟨1,by have := R.size; omega⟩
  have l : (0 : Fin (k+1)) < m := by change 0 < (1 : ℕ); decide
  have r : m < Fin.last k := R.size
  exact (not_lt_of_ge ((R.overlap bad.2 l).trans (R.overlap bad.1 r))) (a _ _)

def key (x : W) : Set W := {z | R.before z x}

theorem sameKey : R.key x = R.key y ↔ ¬ R.before x y ∧ ¬ R.before y x := by
  constructor
  · intro e
    have no (a : W) : a ∉ R.key a := fun t => (t 0 0).false
    exact ⟨fun p => no x (e.symm ▸ (show x ∈ R.key y from p)),
      fun p => no y (e ▸ (show y ∈ R.key x from p))⟩
  · rintro ⟨a,b⟩
    ext z
    exact ⟨fun t => (R.bridge (y := y) t).resolve_right b,
      fun t => (R.bridge (y := x) t).resolve_right a⟩

theorem shared (s : x ∈ S) (e : R.key x = R.key y) : x = y := by
  have f : (0 : Fin (k+1)) < Fin.last k := by change 0 < k; have := R.size; omega
  obtain ⟨a,b⟩ := R.sameKey.mp e
  have h := R.overlap b f
  have l := R.overlap a f
  rw [(R.eq _ 0 x x).mpr ⟨rfl,.inr s⟩] at l
  have t := (R.mono y (Fin.zero_le (Fin.last k)))
  have sep : R.atC 0 x ≤ R.atC 0 y := by
    by_contra! bad
    have m := (R.same 0 (Fin.last k) y x).mp bad
    rw [(R.eq _ 0 x x).mpr ⟨rfl,.inr s⟩] at m
    exact (not_lt_of_ge h) m
  exact R.toCopies.inj 0 (le_antisymm sep l)

/-- Lines 593–598. Group names are the keys that actually occur. -/
def Index : Type := ↥(Set.range R.key)

def name (x : W) : R.Index := ⟨R.key x,x,rfl⟩

noncomputable def rep (i : R.Index) := Classical.choose (Subtype.property (i : ↥(Set.range R.key)))

theorem name_rep (i : R.Index) : R.name (R.rep i) = i :=
  Subtype.ext (Classical.choose_spec (Subtype.property (i : ↥(Set.range R.key))))

theorem name_eq : R.name x = R.name y ↔ R.key x = R.key y :=
  Subtype.ext_iff

noncomputable def groupOrder : LinearOrder R.Index :=
  LinearOrder.lift' (fun i => R.atC 0 (R.rep i)) (by
    intro i j e
    have p := R.toCopies.inj 0 e
    exact (R.name_rep i).symm.trans ((congrArg R.name p).trans (R.name_rep j)))

theorem ordered {A B : R.Index} (l : R.groupOrder.lt A B) :
    R.before (R.rep A) (R.rep B) := by
  change R.atC 0 (R.rep A) < R.atC 0 (R.rep B) at l
  by_contra h
  have p := R.name_eq.mpr (R.sameKey.mpr ⟨h,fun t => lt_asymm l (t 0 0)⟩)
  rw [R.name_rep,R.name_rep] at p
  exact l.ne (congrArg (fun i => R.atC 0 (R.rep i)) p)

theorem across (l : R.groupOrder.lt (R.name x) (R.name y)) : R.before x y := by
  have a := R.ordered l
  have left := (R.sameKey.mp (R.name_eq.mp (R.name_rep (R.name x)))).1
  have right := (R.sameKey.mp (R.name_eq.mp (R.name_rep (R.name y)))).2
  exact (R.bridge (y := y) ((R.bridge (y := x) a).resolve_left left)).resolve_right right

noncomputable def groups : Groups W R.Index where
  group := R.name
  onto i := ⟨R.rep i,R.name_rep i⟩
  priv i := R.rep i ∉ S
  singleton := by
    intro u v e s
    have p : R.rep (R.name u) ∈ S := not_not.mp s
    have a := R.shared p (R.name_eq.mp (R.name_rep _))
    have b := R.shared p (R.name_eq.mp ((R.name_rep _).trans e))
    exact a.symm.trans b

theorem private_iff : R.groups.priv (R.name x) ↔ x ∉ S := by
  change R.rep (R.name x) ∉ S ↔ _
  constructor
  · intro a b
    exact a ((R.shared b (R.name_eq.mp (R.name_rep _).symm)) ▸ b)
  · intro a b
    exact a ((R.shared b (R.name_eq.mp (R.name_rep _))) ▸ b)

/-- Lines 596–598. Earlier copies precede later ones throughout a private group. -/
theorem inside (e : R.name x = R.name y) (p : R.groups.priv (R.name x))
    {i j} (l : i < j) : R.atC i x < R.atC j y := by
  apply lt_of_le_of_ne (R.overlap (R.sameKey.mp (R.name_eq.mp e)).2 l)
  exact fun t => ((R.eq _ _ _ _).mp t).2.elim l.ne (R.private_iff.mp p)

def vertexOrder := LinearOrder.lift' (R.atC 0) (R.toCopies.inj 0)
theorem consecutive : R.groups.Consecutive R.vertexOrder.lt R.groupOrder.lt :=
  fun _ _ l => R.across l 0 0

end Aligned
end Five

/-! ## Combining the rainbows (lem:chain-bound, lines 600–609)

Give the outer class the first available copy if the left boundary
is shared, and the last otherwise. The remaining copies are consecutive.
The rank of the outermost edge certifies the resulting length.
-/
namespace Five
open QueueProof
variable {W V : Type} {H : SimpleGraph W} {G : SimpleGraph V} {S : Set W} {k : ℕ}
    [LinearOrder V]

theorem mappedRainbow {r} {a b : Fin r → W} {lt : W → W → Prop}
    (z : Rainbow H lt a b) (f : W → V)
    (edge : ∀ {x y}, H.Adj x y → G.Adj (f x) (f y))
    (mono : ∀ {x y}, lt x y → f x < f y) : Rainbow G (· < ·) (f ∘ a) (f ∘ b) := by
  have nest {x y u v} (l : Nests lt x y u v) :
      Nests (· < ·) (f x) (f y) (f u) (f v) := ⟨mono l.1,mono l.2.1,mono l.2.2⟩
  exact ⟨fun i => ⟨edge (z.1 i).1,mono (z.1 i).2⟩,fun i j n => (z.2 i j n).imp nest nest⟩

/-- Lines 605–609. If all edges of an r-rainbow have rank above n, one
has rank at least n+r. This counts the edges in the union without concatenating arrays. -/
theorem rank_gain {n r} {a b : Fin r → V} (bound : Bounded G (· < ·) k)
    (z : Rainbow G (· < ·) a b) (pos : 0 < r)
    (high : ∀ i, n < rank G (· < ·) (a i) (b i)) :
    ∃ i, r + n ≤ rank G (· < ·) (a i) (b i) := by
  by_contra! small
  let f (i : Fin r) : Fin (r-1) := ⟨rank G (· < ·) (a i) (b i) - (n+1),by
    have := small i; have := high i; omega⟩
  have inj : Function.Injective f := by
    intro i j e
    have q := congrArg Fin.val e
    dsimp [f] at q
    have := high i
    have := high j
    by_contra ne
    rcases z.2 i j ne with l|l
    · have := rank_strict bound (z.1 i).1 l; omega
    · have := rank_strict bound (z.1 j).1 l; omega
  have := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fin] at this
  omega

namespace Aligned
variable (R : Aligned H G S k)
abbrev Class := R.Index × R.Index
abbrev block (C : R.Class) := R.groups.block H C.1 C.2
noncomputable abbrev ht := R.groups.h H R.vertexOrder.lt
abbrev chain := R.groups.Chain H R.groupOrder.lt
noncomputable def lo (C : R.Class) := R.groupOrder.min C.1 C.2
noncomputable def hi (C : R.Class) := R.groupOrder.max C.1 C.2
def Located (C : R.Class) (x y : W) := (R.block C).Adj x y ∧ R.vertexOrder.lt x y

theorem monoCopy (i) {x y} (h : R.vertexOrder.lt x y) : R.atC i x < R.atC i y :=
  (R.same 0 i x y).mp h

theorem classBound (b : Bounded G (· < ·) k) (C) : Bounded (R.block C) R.vertexOrder.lt k := by
  rintro r ⟨a,d,z⟩
  exact b ⟨_,_,mappedRainbow z (R.atC 0) (fun e => R.edge 0 e.1) (R.monoCopy 0)⟩

theorem endpoints {C a b} (e : R.Located C a b) :
    R.name a = R.lo C ∧ R.name b = R.hi C := by
  letI := R.groupOrder
  have ab : R.name a ≤ R.name b :=
    le_of_not_gt (fun l => lt_asymm (R.monoCopy 0 e.2) (R.across l 0 0))
  change R.name a = min C.1 C.2 ∧ R.name b = max C.1 C.2
  rcases e.1.2 with ⟨x,y⟩|⟨x,y⟩
  · change R.name a = _ at x
    change R.name b = _ at y
    rw [← x,← y,min_eq_left ab,max_eq_right ab]
    exact ⟨rfl,rfl⟩
  · change R.name a = _ at x
    change R.name b = _ at y
    rw [← x,← y,min_eq_right ab,max_eq_left ab]
    exact ⟨rfl,rfl⟩

theorem interval (C : R.Class) :
    Groups.interval R.groupOrder.lt C =
      {M | R.groupOrder.le (R.lo C) M ∧ R.groupOrder.le M (R.hi C)} := by
  letI := R.groupOrder
  obtain ⟨A,B⟩ := C
  change Groups.interval (· < ·) (A,B) = Set.Icc (min A B) (max A B)
  rcases le_total A B with l|l
  · rw [Groups.interval_eq l,min_eq_left l,max_eq_right l]
  rw [Groups.interval_swap,Groups.interval_eq l,min_eq_right l,max_eq_left l]

theorem bounds (C : R.Class) :
    R.groupOrder.le (R.lo C) (R.hi C) ∧
    (R.lo C = C.1 ∨ R.lo C = C.2) ∧ (R.hi C = C.1 ∨ R.hi C = C.2) := by
  letI := R.groupOrder
  exact ⟨min_le_max,min_choice _ _,max_choice _ _⟩

/-- Lines 602–609. Shared boundaries determine which of the two copies
must come first. Positivity is independent of this comparison. -/
theorem placed {C D : R.Class} (above : R.groups.Above H R.groupOrder.lt C D)
    {i j : Fin (k+1)} (assign : (R.lo C = R.lo D → i < j) ∧ (R.lo C ≠ R.lo D → j < i))
    {a b x y} (ab : R.Located C a b) (xy : R.Located D x y) :
    Nests (· < ·) (R.atC i a) (R.atC i b) (R.atC j x) (R.atC j y) := by
  letI := R.groupOrder
  have sub := above.2.2.1
  rw [R.interval,R.interval] at sub
  have left : R.lo C ≤ R.lo D := (sub.1 (show R.lo D ∈ _ from ⟨le_rfl,(R.bounds D).1⟩)).1
  have right : R.hi D ≤ R.hi C := (sub.1 (show R.hi D ∈ _ from ⟨(R.bounds D).1,le_rfl⟩)).2
  obtain ⟨aC,bC⟩ := R.endpoints ab
  obtain ⟨xD,yD⟩ := R.endpoints xy
  refine ⟨?_,R.monoCopy j xy.2,?_⟩
  · rcases left.eq_or_lt with e|l
    · have p := above.2.2.2 (R.lo C) (R.bounds C).2.1 (e.symm ▸ (R.bounds D).2.1)
      exact R.inside (aC.trans (e.trans xD.symm)) (aC.symm ▸ p) (assign.1 e)
    exact R.across (by rwa [aC,xD]) i j
  · rcases right.eq_or_lt with e|l
    · have ne : R.lo C ≠ R.lo D := by
        intro h
        exact sub.2 (by rw [h,e])
      have p := above.2.2.2 (R.hi D) (e.symm ▸ (R.bounds C).2.2) (R.bounds D).2.2
      exact R.inside (yD.trans (e.trans bC.symm)) (yD.symm ▸ p) (assign.2 ne)
    exact R.across (by rwa [yD,bC]) j i

variable (bound : Bounded G (· < ·) k)
include bound

theorem ht_pos {C} (p : R.groups.Positive H C) : 0 < R.ht C := by
  letI := R.vertexOrder
  exact (R.groups.positive_iff H (R.classBound bound C)).mp p

theorem liftRank {C} (p : R.groups.Positive H C) (i : Fin (k+1)) (n : ℕ)
    (high : ∀ x y, R.Located C x y → n < rank G (· < ·) (R.atC i x) (R.atC i y)) :
    ∃ x y, R.Located C x y ∧ R.ht C + n ≤ rank G (· < ·) (R.atC i x) (R.atC i y) := by
  obtain ⟨a,b,z⟩ := (R.classBound bound C).attained
  have m := mappedRainbow z (R.atC i) (G := G) (fun e => R.edge i e.1) (R.monoCopy i)
  obtain ⟨j,h⟩ := rank_gain (n := n) bound m (R.ht_pos bound p) (fun j => high _ _ (z.1 j))
  exact ⟨a j,b j,z.1 j,h⟩

def Realize (C : R.Class) (L : List R.Class) :=
  ∀ s : Finset (Fin (k+1)), L.length < s.card →
    ∃ i ∈ s, ∃ x y, R.Located C x y ∧
      ((C::L).map R.ht).sum ≤ rank G (· < ·) (R.atC i x) (R.atC i y)

/-- Lines 602–605. Choose an extreme copy according to the shared boundary.
Erasing that copy reserves distinct indices throughout the recursive choice. -/
theorem realize {C L} (c : R.chain (C :: L)) : R.Realize C L := by
  induction L generalizing C with
  | nil =>
    intro s size
    obtain ⟨i,u⟩ := Finset.card_pos.mp size
    refine ⟨i,u,?_⟩
    simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] using
      R.liftRank bound (c.1 C (by simp)) i 0
        (fun x y e => rank_pos bound (R.edge i e.1.1) (R.monoCopy i e.2))
  | cons D L ih =>
    obtain ⟨above,rest⟩ := List.chain'_cons.mp c.2
    have d : R.chain (D::L) := ⟨(List.forall_mem_cons.mp c.1).2,rest⟩
    intro s size
    have ne : s.Nonempty := Finset.card_pos.mp (Nat.zero_lt_of_lt size)
    have pick : ∃ i ∈ s, ∀ j ∈ s.erase i,
        (R.lo C = R.lo D → i < j) ∧ (R.lo C ≠ R.lo D → j < i) := by
      by_cases l : R.lo C = R.lo D
      · refine ⟨s.min' ne,s.min'_mem ne,?_⟩
        intro j h
        obtain ⟨n,m⟩ := Finset.mem_erase.mp h
        exact ⟨fun _ => lt_of_le_of_ne (s.min'_le _ m) n.symm,fun t => (t l).elim⟩
      refine ⟨s.max' ne,s.max'_mem ne,?_⟩
      intro j h
      obtain ⟨n,m⟩ := Finset.mem_erase.mp h
      exact ⟨fun t => (l t).elim,fun _ => lt_of_le_of_ne (s.le_max' _ m) n⟩
    obtain ⟨i,u,best⟩ := pick
    have len : L.length < (s.erase i).card := by
      rw [Finset.card_erase_of_mem u]
      simp only [List.length_cons] at size
      omega
    obtain ⟨j,v,x,y,xy,r⟩ := ih d _ len
    refine ⟨i,u,?_⟩
    rw [List.map_cons,List.sum_cons]
    apply R.liftRank bound above.1 i
    intro a b ab
    exact r.trans_lt (rank_strict bound (R.edge i ab.1.1) (R.placed above (best j v) ab xy))

/-- Lines 600–601. A longer chain would already violate the bound on a
prefix of length k+1. Induct from the tail to avoid assuming a length bound. -/
theorem sumBound {L} (c : R.chain L) :
    L.length ≤ (L.map R.ht).sum ∧ (L.map R.ht).sum ≤ k := by
  induction L with
  | nil => simp
  | cons C L ih =>
    have d : R.chain L := by
      refine ⟨(List.forall_mem_cons.mp c.1).2,?_⟩
      cases L with
      | nil => simp
      | cons => exact (List.chain'_cons.mp c.2).2
    obtain ⟨l,m⟩ := ih d
    have size : L.length < (Finset.univ : Finset (Fin (k+1))).card := by
      rw [Finset.card_univ,Fintype.card_fin]
      omega
    obtain ⟨i,_,x,y,_,r⟩ := R.realize bound c _ size
    refine ⟨?_,r.trans ((rank_le bound _ _).trans bound.le)⟩
    have := R.ht_pos bound (c.1 C (by simp))
    rw [List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem chains : R.groups.ChainBound H R.vertexOrder.lt R.groupOrder.lt k := by
  intro L c w hw
  refine le_trans ?_ (R.sumBound bound c).2
  have le (C) (p : C ∈ L) : w C ≤ R.ht C := (hw C p).le_height (R.classBound bound C)
  clear hw c
  induction L with
  | nil => simp
  | cons C L ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (le C (by simp)) (ih (fun D p => le D (List.mem_cons_of_mem C p)))

end Aligned
end Five

/-! ## Finite chain lemma (lem:chain-bound, lines 556–614)

The partition on a single copy keeps the shared vertices as singleton
groups. It supplies the chain bound at k=3 for F_N and k=4 for H_d.
-/
namespace Five
variable {W V : Type} {H : SimpleGraph W} {G : SimpleGraph V} {S : Set W} {k : ℕ}

/-- Lines 560–564. All the finite conclusions on the selected copy. -/
structure Grouped (H : SimpleGraph W) (S : Set W) (k : ℕ) where
  I : Type
  order : LinearOrder W
  groupOrder : LinearOrder I
  groups : Groups W I
  consecutive : groups.Consecutive order.lt groupOrder.lt
  private_iff : ∀ x, groups.priv (groups.group x) ↔ x ∉ S
  chains : groups.ChainBound H order.lt groupOrder.lt k
  internal : ∀ U, groups.priv U → Bounded (groups.block H U U) order.lt (k-1)

/-- lem:chain-bound, lines 611–613. Only one exiting edge is used
in the numerical part of the private internal bound. -/
theorem privateFromExit {I : Type} [LinearOrder W] [LinearOrder I] (P : Groups W I)
    (chains : P.ChainBound H (· < ·) (· < ·) k) (U : I) (pr : P.priv U)
    (exit : ∃ x y, P.group x = U ∧ P.group y ≠ U ∧ H.Adj x y) :
    Bounded (P.block H U U) (· < ·) (k-1) := by
  obtain ⟨x,y,hx,hy,e⟩ := exit
  let B := P.group y
  have pos : P.Positive H (U,B) := ⟨x,y,e,.inl ⟨hx,rfl⟩⟩
  have b := P.classBound H _ _ chains U U
  intro n z
  by_cases zero : n = 0
  · omega
  have inside : P.Positive H (U,U) :=
    (P.positive_iff H b).mpr (lt_of_lt_of_le (Nat.pos_of_ne_zero zero) (z.le_height b))
  have above : P.Above H (· < ·) (U,B) (U,U) := by
    refine ⟨pos,inside,?_,?_⟩
    · rw [Groups.interval_eq (le_refl U)]
      rcases lt_or_gt_of_ne hy with l|l
      · rw [Groups.interval_swap,Groups.interval_eq l.le]
        exact Set.Icc_ssubset_Icc_left l.le l le_rfl
      · rw [Groups.interval_eq l.le]
        exact Set.Icc_ssubset_Icc_right l.le le_rfl l
    · rintro M _ (rfl|rfl) <;> exact pr
  have t := P.sum_heights H _ _ chains (inside.single.cons above)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at t
  have j := (P.positive_iff H (P.classBound H _ _ chains U B)).mp pos
  have l : n ≤ P.h H (· < ·) (U,U) := z.le_height b
  omega

variable [LinearOrder V]

/-- lem:chain-bound, lines 556–614. Even isolated shared vertices
are allowed. One edge from the connected private part into S suffices
whenever that private part is nonempty. -/
theorem Shortcuts.chainBound [Fintype W] [DecidableEq W] (hk : 2 ≤ k)
    (touch : ∀ x, x ∉ S → ∃ u ∉ S, ∃ v ∈ S, H.Adj u v)
    (del : ConnectedOn H Sᶜ)
    (F : Copies H G S (Copies.needed W k)) (b : Bounded G (· < ·) k) :
    ∃ (i : Fin (Copies.needed W k)) (D : Grouped H S k),
      ∀ x y, D.order.lt x y ↔ F.atC i x < F.atC i y := by
  obtain ⟨R,r⟩ := F.uniform hk
  obtain ⟨T,t,inc⟩ := R.normalize b del
  let A : Aligned H G S k := ⟨T,hk,inc⟩
  letI := A.vertexOrder
  letI := A.groupOrder
  have priv : ∀ x, A.groups.priv (A.groups.group x) ↔ x ∉ S := fun _ => A.private_iff
  have exit (U) (pr : A.groups.priv U) :
      ∃ x y, A.groups.group x = U ∧ A.groups.group y ≠ U ∧ H.Adj x y := by
    by_contra! no
    obtain ⟨x,hx⟩ := A.groups.onto U
    have nx := (priv x).mp (hx.symm ▸ pr)
    obtain ⟨u,nu,v,hv,e⟩ := touch x nx
    have hu := del (fun z => A.groups.group z = U)
      (fun a _ c _ edge ha => Classical.byContradiction (fun n => no a c ha n edge))
      x nx hx u nu
    exact no u v hu (fun eq => (priv v).mp (eq.symm ▸ pr) hv) e
  let D : Grouped H S k :=
    ⟨A.Index,A.vertexOrder,A.groupOrder,A.groups,A.consecutive,priv,A.chains b,
      fun U p => privateFromExit A.groups (A.chains b) U p (exit U p)⟩
  obtain ⟨j,p⟩ := t 0
  obtain ⟨i,q⟩ := r j
  refine ⟨i,D,?_⟩
  intro x y
  change T.atC 0 x < T.atC 0 y ↔ _
  rw [p,q]

/-- lem:chain-bound, lines 556–614. When the whole graph is connected,
any private vertex can reach the nonempty shared set. The first edge
entering that set supplies the hypothesis of `Shortcuts.chainBound`. -/
theorem chainBound [Fintype W] [DecidableEq W] (hk : 2 ≤ k)
    (conn : ConnectedOn H Set.univ) (non : S.Nonempty) (del : ConnectedOn H Sᶜ)
    (F : Copies H G S (Copies.needed W k)) (b : Bounded G (· < ·) k) :
    ∃ (i : Fin (Copies.needed W k)) (D : Grouped H S k),
      ∀ x y, D.order.lt x y ↔ F.atC i x < F.atC i y := by
  apply Shortcuts.chainBound hk _ del F b
  intro x hx
  by_contra! no
  obtain ⟨z,hz⟩ := non
  exact conn (fun v => v ∉ S) (fun u _ v _ e a w => no u a v w e)
    x (Set.mem_univ _) hx z (Set.mem_univ _) hz
end Five
