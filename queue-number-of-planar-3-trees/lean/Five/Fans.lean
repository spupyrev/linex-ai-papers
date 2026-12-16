import Five.Groups

/-! ## Stacking and fans (Section 2.2, lines 427–445)

Each face keeps three labelled slots. In child k the new head replaces
corner k. A deleted corner (u or v, lines 650 and 694–695) has no vertex
in the expansion. Its slot is none and gives no adjacency.
-/
namespace Five
variable {V : Type} {G : SimpleGraph V}

/-- Lines 429–445, 691–704. The part of an infinite stacking used by the
proof. Birth times need only respect precedence, with ties allowed
for heads stacked in the same round. -/
structure Forest (G : SimpleGraph V) where
  Face : Type
  corner : Face → Fin 3 → Option V
  head : Face → V
  child : Face → Fin 3 → Face
  birth : V → ℕ
  head_inj : Function.Injective head
  child_inj : Function.Injective (fun p : Face × Fin 3 => child p.1 p.2)
  replace : ∀ f k j, corner (child f k) j = if j = k then some (head f) else corner f j
  older : ∀ {f i x}, corner f i = some x → birth x < birth (head f)
  touch : ∀ {f i x}, corner f i = some x → G.Adj x (head f)
  covers : ∀ {x y}, G.Adj x y → ∃ f i j, corner f i = some x ∧ corner f j = some y
  seed : ∃ x y, G.Adj x y

namespace Forest
variable (T : Forest G)

/-- Lines 429–431. One round replaces every current face by its three children. -/
def nextRound (S : Set T.Face) : Set T.Face :=
  {g | ∃ f ∈ S, ∃ k, g = T.child f k}

/-- Lines 430–433. A parent head is an older corner of every successor. -/
theorem step (f : T.Face) (k : Fin 3) :
    T.birth (T.head f) < T.birth (T.head (T.child f k)) :=
  T.older (i := k) (by simp [T.replace])

/-- Lines 431–433. Zero or more steps from a face to a successor face. -/
inductive Below (f : T.Face) : T.Face → Prop
  | refl : Below f f
  | step {g : T.Face} (h : Below f g) (k : Fin 3) : Below f (T.child g k)

/-- Lines 432–433. The head of f is included among its descendants. -/
def descendants (f : T.Face) : Set V := {x | ∃ g, T.Below f g ∧ T.head g = x}

variable {T} {f g d : T.Face}
theorem Below.trans (a : T.Below f g) (b : T.Below g d) : T.Below f d := by
  induction b with
  | refl => exact a
  | step _ k ih => exact .step ih k

theorem Below.le (a : T.Below f g) : T.birth (T.head f) ≤ T.birth (T.head g) := by
  induction a with
  | refl => exact le_rfl
  | step _ k ih => exact ih.trans (T.step _ k).le

/-- Lines 691–693. A face has at most one parent, so its ancestors are comparable. -/
theorem Below.compare (a : T.Below f d) (b : T.Below g d) : T.Below f g ∨ T.Below g f := by
  induction a with
  | refl => exact .inr b
  | @step p h k ih =>
    generalize eq : T.child p k = e at b
    cases b with
    | refl => exact .inl (eq ▸ h.step k)
    | @step q h' j =>
      have E : (p,k) = (q,j) := T.child_inj eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj E
      exact ih h'

/-- Lines 691–693. Incomparable faces cannot have a common descendant. -/
theorem disjoint (a : ¬ T.Below f g) (b : ¬ T.Below g f) :
    Disjoint (T.descendants f) (T.descendants g) := by
  rw [Set.disjoint_left]
  rintro x ⟨p,l,rfl⟩ ⟨q,m,e⟩
  obtain rfl := T.head_inj e
  exact (l.compare m).elim a b

/-- Lines 435–438. Keep slots i,j for the edge and replace k on every step. -/
structure Fan (T : Forest G) (x y : V) where
  start : T.Face
  edge : G.Adj x y
  i : Fin 3
  j : Fin 3
  k : Fin 3
  left : T.corner start i = some x
  right : T.corner start j = some y
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k

variable (T) {x y : V}

/-- Lines 435–438. Start in any face containing the edge. -/
theorem fanIn (e : G.Adj x y) {f : T.Face} {i j : Fin 3}
    (a : T.corner f i = some x) (b : T.corner f j = some y) :
    ∃ F : T.Fan x y, F.start = f := by
  have ij : i ≠ j := by
    rintro rfl
    exact e.ne (Option.some.inj (a.symm.trans b))
  have third : ∀ i j : Fin 3, i ≠ j → ∃ k, i ≠ k ∧ j ≠ k := by decide
  obtain ⟨k,ik,jk⟩ := third i j ij
  exact ⟨⟨f,e,i,j,k,a,b,ij,ik,jk⟩,rfl⟩

theorem hasFan (e : G.Adj x y) : Nonempty (T.Fan x y) := by
  obtain ⟨_,_,_,a,b⟩ := T.covers e
  exact ⟨(T.fanIn e a b).choose⟩

namespace Fan
variable {T} (F : T.Fan x y)

/-- Lines 435–438. Face zero is the initial face of the fan. -/
def face : ℕ → T.Face
  | 0 => F.start
  | n+1 => T.child (face n) F.k

/-- Lines 437–440. F.h n denotes the paper's h with index n+1. -/
def h (n : ℕ) := T.head (F.face n)

/-- Lines 440–441. Membership in the group specified by U. -/
def groupHeads {I : Type} (P : Groups V I) (U : I) : Set V :=
  {v | v ∈ Set.range F.h ∧ P.group v = U}

/-- Lines 441–443. Consecutive heads, and the disjoint subfamily starting at even indices. -/
def fanEdge (n : ℕ) := (F.h n,F.h (n+1))
def paired (n : ℕ) := F.fanEdge (2*n)

/-- Lines 443–445. The side containing x replaces y, and conversely.
At zero these are the two initial sides using the original third corner. -/
def sideX (n : ℕ) := T.child (F.face n) F.j
def sideY (n : ℕ) := T.child (F.face n) F.i

theorem base (n : ℕ) :
    T.corner (F.face n) F.i = some x ∧ T.corner (F.face n) F.j = some y := by
  induction n with
  | zero => exact ⟨F.left,F.right⟩
  | succ n ih => simpa only [face,T.replace,if_neg F.ik,if_neg F.jk] using ih

theorem common (n : ℕ) : G.Adj x (F.h n) ∧ G.Adj y (F.h n) :=
  ⟨T.touch (F.base n).1,T.touch (F.base n).2⟩

theorem consecutive (n : ℕ) : G.Adj (F.h n) (F.h (n+1)) :=
  T.touch (f := F.face (n+1)) (i := F.k) (by simp [face,T.replace,h])

theorem first {z} (e : T.corner F.start F.k = some z) : G.Adj z (F.h 0) := T.touch e

theorem increasing : StrictMono (fun n => T.birth (F.h n)) :=
  strictMono_nat_of_lt_succ fun n => T.step (F.face n) F.k

theorem round (n : ℕ) : n ≤ T.birth (F.h n) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact lt_of_le_of_lt ih (T.step (F.face n) F.k)

theorem injective : Function.Injective F.h :=
  fun _ _ e => F.increasing.injective (congrArg T.birth e)

theorem infinite : (Set.range F.h).Infinite := Set.infinite_range_of_injective F.injective

theorem paired_disjoint {m n : ℕ} (ne : m ≠ n) :
    (F.paired m).1 ≠ (F.paired n).1 ∧ (F.paired m).1 ≠ (F.paired n).2 ∧
    (F.paired m).2 ≠ (F.paired n).1 ∧ (F.paired m).2 ≠ (F.paired n).2 := by
  unfold paired fanEdge
  simp only [Ne,F.injective.eq_iff]
  omega

/-- Lines 443–445. The side at edge n contains x and the two consecutive heads. -/
theorem sideX_corners (n : ℕ) :
    T.corner (F.sideX (n+1)) F.i = some x ∧ T.corner (F.sideX (n+1)) F.k = some (F.h n) ∧
    T.corner (F.sideX (n+1)) F.j = some (F.h (n+1)) := by
  simp only [sideX,T.replace,if_neg F.ij,if_neg F.jk.symm,if_pos rfl,(F.base _).1]
  simp [face,T.replace,h]

theorem sideY_corners (n : ℕ) :
    T.corner (F.sideY (n+1)) F.j = some y ∧ T.corner (F.sideY (n+1)) F.k = some (F.h n) ∧
    T.corner (F.sideY (n+1)) F.i = some (F.h (n+1)) := by
  simp only [sideY,T.replace,if_neg F.ij.symm,if_neg F.ik.symm,if_pos rfl,(F.base _).2]
  simp [face,T.replace,h]

/-- Lines 435–438, 696. The tail is itself the fan at the later face. -/
def tail (n : ℕ) : T.Fan x y :=
  { F with start := F.face n, left := (F.base n).1, right := (F.base n).2 }

theorem tail_face (n m : ℕ) : (F.tail n).face m = F.face (n+m) := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg (fun f => T.child f F.k) ih

theorem tail_h (n m : ℕ) : (F.tail n).h m = F.h (n+m) :=
  congrArg T.head (F.tail_face n m)

/-- Lines 703–704. The tail avoids any fixed finite set of previously named vertices. -/
theorem fresh {S : Set V} (s : S.Finite) :
    ∃ n, ∀ m, (F.tail n).h m ∉ S := by
  obtain ⟨d,hd⟩ := (s.image T.birth).bddAbove
  refine ⟨d+1,?_⟩
  intro m hm
  rw [tail_h] at hm
  have l : T.birth (F.h (d+1+m)) ≤ d := hd (Set.mem_image_of_mem _ hm)
  have := (F.round _).trans l
  omega

end Fan
end Forest
end Five
