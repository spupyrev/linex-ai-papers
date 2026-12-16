import Five.Height

/-! ## Groups and chains (Section 2.1, lines 402–425)

We use the same group names when the order is reflected. In particular
the pair (B,A) and the pair (A,B) name the same edge set. No endpoint
order is implicit in a chain certificate.
-/
namespace Five

variable {V I : Type}

/-- Lines 404–408. The fibres of `group` form a partition. Shared groups are
singletons. The order condition is separate to allow order changes. -/
structure Groups (V I : Type) where
  group : V → I
  onto : Function.Surjective group
  priv : I → Prop
  singleton : ∀ {x y}, group x = group y → ¬ priv (group x) → x = y

namespace Groups
variable (P : Groups V I) (G : SimpleGraph V) (lt : V → V → Prop) (before : I → I → Prop)

/-- Lines 404–406. All members of an earlier group precede all members of a later one. -/
def Consecutive : Prop := ∀ ⦃x y⦄, before (P.group x) (P.group y) → lt x y

/-- Lines 406–408. Private vertices are exactly those in private groups. -/
def Shared (x : V) := ¬ P.priv (P.group x)

/-- Lines 410–411. The edge set of UV, in either orientation. -/
def block (U W : I) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ((P.group x = U ∧ P.group y = W) ∨ (P.group x = W ∧ P.group y = U))
  symm := by
    rintro x y ⟨e,⟨a,b⟩|⟨a,b⟩⟩
    · exact ⟨e.symm,.inr ⟨b,a⟩⟩
    · exact ⟨e.symm,.inl ⟨b,a⟩⟩
  loopless x h := h.1.ne rfl

theorem block_comm (U W : I) : P.block G U W = P.block G W U := by
  ext x y
  exact and_congr_right (fun _ => or_comm)

/-- Lines 411–413. A positive class is witnessed by one edge. -/
def Positive (C : I × I) := ∃ x y, (P.block G C.1 C.2).Adj x y

/-- Lines 411–412. Class height in the order under consideration. -/
noncomputable def h (C : I × I) := height (P.block G C.1 C.2) lt

/-- Lines 411–413. A unit class has an edge and no nested pair. -/
def UnitClass (U W : I) := P.Positive G (U,W) ∧ Bounded (P.block G U W) lt 1

/-- Line 413. An independent group contains no edge. -/
def Independent (U : I) := ¬ P.Positive G (U,U)

/-- Lines 410–411. Both endpoints in one group. -/
def Internal (C : I × I) := C.1 = C.2

/-- Lines 410–411. Endpoints in different groups. -/
def Cross (C : I × I) := C.1 ≠ C.2

/-- Lines 413–415. Open interval, independent of the names of its ends. -/
def Between (C : I × I) (M : I) :=
  (before C.1 M ∧ before M C.2) ∨ (before C.2 M ∧ before M C.1)

/-- Lines 413–415. Closed group interval. -/
def interval (C : I × I) : Set I :=
  {M | M = C.1 ∨ M = C.2 ∨ Between before C M}

/-- Lines 416–417. At a shared boundary only a private group is allowed.
Under proper containment any coinciding endpoints are common boundaries. -/
def Above (C D : I × I) :=
  P.Positive G C ∧ P.Positive G D ∧ interval before D ⊂ interval before C ∧
  ∀ M, (M = C.1 ∨ M = C.2) → (M = D.1 ∨ M = D.2) → P.priv M

/-- Lines 417–419. Finite chains suffice, since a violation has a finite prefix. -/
def Chain (L : List (I × I)) :=
  (∀ C ∈ L, P.Positive G C) ∧ L.Chain' (P.Above G before)

/-- Lines 418–419. Insertions keep the old classes in order. -/
def Extends (L M : List (I × I)) :=
  P.Chain G before L ∧ P.Chain G before M ∧ L.Sublist M ∧ L.length < M.length

/-- Lines 419–420. Only positive cross classes can be maximal. -/
def Maximal (C : I × I) := Cross C ∧ P.Positive G C ∧ ∀ D, ¬ P.Above G before D C

/-- Lines 422–424. The two adjacency witnesses use the same AB-edge. -/
def Intermediate (A B M : I) :=
  before A M ∧ before M B ∧ ∃ x y z, P.group x = A ∧ P.group y = B ∧ P.group z = M ∧
    G.Adj x y ∧ G.Adj x z ∧ G.Adj y z

/-- Lines 424–425. Either spoke may be named in either direction. -/
def Spoke (A B : I) (C : I × I) :=
  ∃ M, P.Intermediate G before A B M ∧
    (C = (A,M) ∨ C = (M,A) ∨ C = (B,M) ∨ C = (M,B))

/-- Lines 492–493. The distinguished neighbour is unique in its group. -/
def Frozen (x c : V) :=
  P.group x ≠ P.group c ∧ G.Adj x c ∧ ∀ y, P.group y = P.group c → G.Adj x y → y = c

/-- Lines 562–564, 664–670. Bound the sum for every choice of actual finite
rainbows. A singleton chain then bounds the size of every class witness. -/
def ChainBound (k : ℕ) :=
  ∀ L, P.Chain G before L → ∀ w : I × I → ℕ,
    (∀ C ∈ L, Has (P.block G C.1 C.2) lt (w C)) → (L.map w).sum ≤ k

/-- Lines 664–670. The singleton chain controls the size of every rainbow. -/
theorem classBound {k : ℕ} (h : P.ChainBound G lt before k) (U W : I) :
    Bounded (P.block G U W) lt k := by
  intro r bow
  by_cases z : r = 0
  · omega
  obtain ⟨a,b,e⟩ := bow
  have pos : P.Positive G (U,W) := ⟨_,_,(e.1 ⟨0,by omega⟩).1⟩
  have ch : P.Chain G before [(U,W)] := by simp [Chain,pos]
  simpa using h _ ch (fun _ => r) (by simp; exact ⟨a,b,e⟩)

/-- Lines 664–670. With the singleton bounds, every class has a maximum. -/
theorem sum_heights {k : ℕ} (h : P.ChainBound G lt before k)
    {L} (c : P.Chain G before L) : (L.map (P.h G lt)).sum ≤ k :=
  h L c _ (fun C _ => (P.classBound G lt before h C.1 C.2).attained)

section
variable [LinearOrder V] {U W : I} {k : ℕ}

/-- Lines 411–412. Under the witness bound an edge exists exactly at positive height. -/
theorem positive_iff (b : Bounded (P.block G U W) (· < ·) k) :
    P.Positive G (U,W) ↔ 0 < P.h G (· < ·) (U,W) := by
  constructor
  · rintro ⟨x,y,e⟩
    rcases lt_or_gt_of_ne e.ne with l|l
    · exact (oneBow e l).le_height b
    · exact (oneBow e.symm l).le_height b
  · intro pos
    obtain ⟨a,c,h⟩ := b.attained
    exact ⟨_,_,(h.1 ⟨0,pos⟩).1⟩

/-- Lines 412–413. The witness definition agrees with height one. -/
theorem unit_iff (b : Bounded (P.block G U W) (· < ·) k) :
    P.UnitClass G (· < ·) U W ↔ P.h G (· < ·) (U,W) = 1 := by
  unfold UnitClass
  rw [P.positive_iff G b]
  constructor
  · exact fun ⟨p,l⟩ => le_antisymm l.le p
  · intro e
    exact ⟨e.symm ▸ Nat.zero_lt_one,fun _ bow => (bow.le_height b).trans e.le⟩
end
end Groups
end Five
