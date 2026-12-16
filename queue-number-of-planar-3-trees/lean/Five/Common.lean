import Five.Groups
import Mathlib.Data.Prod.Lex
import Five.Height

/-! ## Changes of order (Section 2.3, lines 449–452)

Reflection reverses every edge. Reversal inside groups preserves the
orientation of cross edges but exchanges the outer and inner edges of a
nested cross pair. It need not preserve nesting between different classes.
-/
namespace Five
open QueueProof
variable {V I : Type} {G : SimpleGraph V} {lt lt' : V → V → Prop}
    {before : I → I → Prop} {P : Groups V I}

/-- Line 449. Reverse a strict comparison. -/
def rev {α : Type} (l : α → α → Prop) (x y : α) := l y x

theorem reflect_has {r} : Has G (rev lt) r ↔ Has G lt r := by
  constructor <;> rintro ⟨a,b,h⟩ <;> exact ⟨_,_,h.reverse⟩

theorem reflect_height : height G (rev lt) = height G lt := by
  simp only [height,reflect_has]

namespace Groups

theorem Consecutive.reflect (ord : P.Consecutive lt before) :
    P.Consecutive (rev lt) (rev before) := fun _ _ l => ord l

theorem reflect_interval (C : I × I) : interval (rev before) C = interval before C := by
  ext i
  simp only [interval,Set.mem_setOf_eq,Between,rev]
  apply or_congr_right
  apply or_congr_right
  rw [or_comm]
  exact or_congr and_comm and_comm

theorem reflect_above {C D} :
    P.Above G (rev before) C D ↔ P.Above G before C D := by
  simp only [Above,reflect_interval]

theorem reflect_chain {L} :
    P.Chain G (rev before) L ↔ P.Chain G before L := by
  unfold Chain
  rw [show P.Above G (rev before) = P.Above G before from
    funext fun _ => funext fun _ => propext reflect_above]

theorem reflect_chainBound {k} (h : P.ChainBound G lt before k) :
    P.ChainBound G (rev lt) (rev before) k :=
  fun L c w b => h L (reflect_chain.mp c) w (fun i e => reflect_has.mp (b i e))

/-- Lines 450–452. The strict order is reversed on each fibre. -/
def Within (P : Groups V I) (lt lt' : V → V → Prop) :=
  ∀ ⦃x y⦄, P.group x = P.group y → (lt' x y ↔ lt y x)

theorem Within.symm (h : P.Within lt lt') : P.Within lt' lt :=
  fun _ _ e => (h e.symm).symm

section
variable [LinearOrder V] [LinearOrder I] (P : Groups V I)

/-- Lines 450–452. Lexicographically compare the group and the reversed vertex. -/
def withinOrder : LinearOrder V :=
  LinearOrder.lift' (fun x => toLex (P.group x,OrderDual.toDual x))
    (fun _ _ e => congrArg (fun p : I ×ₗ Vᵒᵈ => OrderDual.ofDual (ofLex p).2) e)

theorem within_lt {x y : V} :
    P.withinOrder.lt x y ↔ P.group x < P.group y ∨ P.group x = P.group y ∧ y < x :=
  Prod.Lex.toLex_lt_toLex

theorem within_consecutive : P.Consecutive P.withinOrder.lt (· < ·) :=
  fun _ _ l => P.within_lt.mpr (.inl l)

theorem within_reverse : P.Within (· < ·) P.withinOrder.lt := by
  intro x y e
  simp [within_lt,e]

end

/-- Line 452. In an internal class swap the two ends of every edge. -/
theorem internal_reverse {U : I} {r} {a b : Fin r → V}
    (same : P.Within lt lt') (h : Rainbow (P.block G U U) lt a b) :
    Rainbow (P.block G U U) lt' b a := by
  have ends (i) : P.group (a i) = U ∧ P.group (b i) = U :=
    (h.1 i).1.2.elim id id
  have f (i j) (n : Nests lt (a i) (b i) (a j) (b j)) :
      Nests lt' (b i) (a i) (b j) (a j) :=
    ⟨(same ((ends i).2.trans (ends j).2.symm)).mpr n.2.2,
     (same ((ends j).2.trans (ends j).1.symm)).mpr n.2.1,
     (same ((ends j).1.trans (ends i).1.symm)).mpr n.1⟩
  exact ⟨fun i => ⟨(h.1 i).1.symm,(same ((ends i).2.trans (ends i).1.symm)).mpr (h.1 i).2⟩,
    fun i j e => (h.2 i j e).imp (f i j) (f j i)⟩

/-- Lines 451–452. In a cross class keep orientations and reverse containment. -/
theorem cross_reverse {U W : I} {r} {a b : Fin r → V}
    (ord : P.Consecutive lt before) (new : P.Consecutive lt' before)
    (asym : ∀ ⦃x y⦄, lt x y → ¬ lt y x) (same : P.Within lt lt') (uw : before U W)
    (h : Rainbow (P.block G U W) lt a b) : Rainbow (P.block G U W) lt' a b := by
  have ends (i) : P.group (a i) = U ∧ P.group (b i) = W := by
    rcases (h.1 i).1.2 with l|⟨l,m⟩
    · exact l
    exact (asym (h.1 i).2 (ord (by rwa [m,l]))).elim
  have mid (i) : lt' (a i) (b i) := new (by rwa [(ends i).1,(ends i).2])
  have f (i j) (n : Nests lt (a i) (b i) (a j) (b j)) :
      Nests lt' (a j) (b j) (a i) (b i) :=
    ⟨(same ((ends j).1.trans (ends i).1.symm)).mpr n.1,mid i,
     (same ((ends i).2.trans (ends j).2.symm)).mpr n.2.2⟩
  exact ⟨fun i => ⟨(h.1 i).1,mid i⟩,fun i j e => ((h.2 i j e).imp (f i j) (f j i)).symm⟩

section
variable [LinearOrder V] [LinearOrder I]

theorem within_has (ord : P.Consecutive (· < ·) (· < ·)) (U W : I) (r : ℕ) :
    Has (P.block G U W) P.withinOrder.lt r ↔ Has (P.block G U W) (· < ·) r := by
  have cross (X Y : I) (l : X < Y) :
      Has (P.block G X Y) P.withinOrder.lt r ↔ Has (P.block G X Y) (· < ·) r := by
    constructor
    · rintro ⟨a,b,h⟩
      have asy : ∀ ⦃x y⦄, P.withinOrder.lt x y → ¬ P.withinOrder.lt y x := by
        letI := P.withinOrder
        exact fun _ _ => lt_asymm
      exact ⟨a,b,cross_reverse P.within_consecutive ord asy P.within_reverse.symm l h⟩
    · rintro ⟨a,b,h⟩
      exact ⟨a,b,cross_reverse ord P.within_consecutive (fun _ _ => lt_asymm) P.within_reverse l h⟩
  rcases lt_trichotomy U W with l|rfl|l
  · exact cross U W l
  · constructor
    · rintro ⟨a,b,h⟩
      exact ⟨b,a,internal_reverse P.within_reverse.symm h⟩
    · rintro ⟨a,b,h⟩
      exact ⟨b,a,internal_reverse P.within_reverse h⟩
  · rw [P.block_comm G U W]
    exact cross W U l

theorem within_height (ord : P.Consecutive (· < ·) (· < ·)) (U W : I) :
    height (P.block G U W) P.withinOrder.lt = height (P.block G U W) (· < ·) := by
  simp only [height,within_has ord]

/-- Lines 450–452. Group order and class membership are unchanged, hence
the chain predicate itself is definitionally identical. -/
theorem within_chainBound {k} (ord : P.Consecutive (· < ·) (· < ·))
    (h : P.ChainBound G (· < ·) (· < ·) k) :
    P.ChainBound G P.withinOrder.lt (· < ·) k :=
  fun L c w b => h L c w (fun i e => (within_has ord _ _ _).mp (b i e))
end
end Groups
end Five

/-! ## The nesting lemma (Section 2.3, lines 454–474)

Index an r-rainbow from outside to inside. A cut records how many left
ends lie before y, on the side of the argument where all right ends
follow y. The reflected half of the proof uses the very same operation.
-/
namespace Five
open QueueProof
variable {V : Type} {G : SimpleGraph V} {r : ℕ} {lt : V → V → Prop}

/-- Lines 463–465. An outside-to-inside enumeration of the edges. -/
structure Bow (G : SimpleGraph V) (lt : V → V → Prop) (r : ℕ) where
  a : Fin r → V
  b : Fin r → V
  edge : ∀ i, G.Adj (a i) (b i)
  lr : ∀ i, lt (a i) (b i)
  nest : ∀ ⦃i j⦄, i < j → Nests lt (a i) (b i) (a j) (b j)

namespace Bow
variable (R S : Bow G lt r)

theorem rainbow : Rainbow G lt R.a R.b := by
  refine ⟨fun i => ⟨R.edge i,R.lr i⟩,?_⟩
  intro i j n
  exact (lt_or_gt_of_ne n).imp (fun l => R.nest l) (fun l => R.nest l)

/-- Lines 449, 463. Reflect the order and orient all edges anew. -/
def flip : Bow G (fun x y => lt y x) r where
  a := R.b
  b := R.a
  edge i := (R.edge i).symm
  lr := R.lr
  nest _ _ l := ⟨(R.nest l).2.2,(R.nest l).2.1,(R.nest l).1⟩

/-- Lines 455–456. All ends are adjacent to the distinguished vertex. -/
def Joined (y : V) := ∀ i, G.Adj y (R.a i) ∧ G.Adj y (R.b i)

/-- Lines 455–456. A stronger disjointness hypothesis in the paper implies this test. -/
def Separate := ∀ i, R.a i ≠ S.a i ∧ R.b i ≠ S.b i

/-- Lines 456–459. A witness uses exactly one edge at y and, at each
remaining index, an original edge of R or S. -/
def Splice (y : V) := ∃ (u v : V) (a b : Fin r → V), (u = y ∨ v = y) ∧
  Rainbow G lt (Fin.cons u a) (Fin.cons v b) ∧
  ∀ i, (a i = R.a i ∧ b i = R.b i) ∨ (a i = S.a i ∧ b i = S.b i)

theorem Splice.symm {R S : Bow G lt r} {y} (h : R.Splice S y) : S.Splice R y := by
  obtain ⟨u,v,a,b,e,z,p⟩ := h
  exact ⟨u,v,a,b,e,z,fun i => (p i).symm⟩

theorem Splice.has {R S : Bow G lt r} {y} (h : R.Splice S y) : Has G lt (r+1) := by
  obtain ⟨_,_,_,_,_,z,_⟩ := h
  exact ⟨_,_,z⟩

theorem unflip {y} (h : R.flip.Splice S.flip y) : R.Splice S y := by
  obtain ⟨u,v,a,b,e,z,p⟩ := h
  exact ⟨v,u,b,a,e.symm,z.reverse,fun i => (p i).imp And.symm And.symm⟩

section Ordered
variable [LinearOrder V] (B C : Bow G (· < ·) r)

/-- Lines 463–465. Sorting by left ends always gives the required enumeration. -/
theorem sort {a b : Fin r → V} (h : Rainbow G (· < ·) a b) :
    ∃ R : Bow G (· < ·) r, ∀ i, ∃ j, R.a i = a j ∧ R.b i = b j := by
  have ai : Function.Injective a := by
    intro i j e
    by_contra n
    rcases h.2 i j n with l|l
    · exact l.1.ne e
    · exact l.1.ne e.symm
  let s := Finset.univ.image a
  have card : r ≤ s.card := by simp [s,Finset.card_image_of_injective _ ai]
  choose f _ eq using fun i => Finset.mem_image.mp (Finset.orderEmbOfCardLe_mem s card i)
  have m : StrictMono (a ∘ f) := by
    intro i j l
    simp only [Function.comp_apply,eq]
    exact (s.orderEmbOfCardLe card).strictMono l
  refine ⟨⟨a ∘ f,b ∘ f,fun i => (h.1 _).1,fun i => (h.1 _).2,?_⟩,fun i => ⟨f i,rfl,rfl⟩⟩
  intro i j l
  exact (h.2 _ _ (show f i ≠ f j from fun e => (m l).ne (congrArg a e))).resolve_right
    (fun bad => lt_asymm (m l) bad.1)

theorem mono : StrictMono B.a := fun _ _ l => (B.nest l).1

theorem across (i j : Fin r) : B.a i < B.b j := by
  rcases le_or_gt i j with l|l
  · exact lt_of_le_of_lt (B.mono.monotone l) (B.lr j)
  exact (B.lr i).trans (B.nest l).2.2

/-- Lines 462–466. Strictly increasing starts before y form an initial segment. -/
theorem cut (y : V) : ∃ j : ℕ, j ≤ r ∧ ∀ i : Fin r, B.a i < y ↔ i.val < j := by
  classical
  let P (n : ℕ) := n = 0 ∨ ∃ i, n = i.val+1 ∧ B.a i < y
  let j := Nat.findGreatest P r
  refine ⟨j,Nat.findGreatest_le _,?_⟩
  intro i
  constructor
  · intro h
    exact Nat.le_findGreatest (P := P) i.isLt (.inr ⟨i,rfl,h⟩)
  · intro h
    have p : P j := Nat.findGreatest_spec (Nat.zero_le r) (Or.inl rfl)
    rcases p with z|⟨k,e,l⟩
    · omega
    exact lt_of_le_of_lt (B.mono.monotone (show i ≤ k by omega)) l

/-- Lines 462–465. The second half encodes the number of ends before y
as 2r minus the number after y, so the middle slot is counted only once. -/
def Slot (y : V) (j : ℕ) :=
  ((∀ i, y < B.b i) ∧ ∀ i, B.a i < y ↔ i.val < j) ∧ j ≤ r

theorem slot_exists (y : V) :
    ∃ k : Fin (2*r+1), (k.val ≤ r ∧ B.Slot y k.val) ∨
      (r < k.val ∧ @Slot V G r (LinearOrder.swap V inferInstance) B.flip y (2*r-k.val)) := by
  by_cases right : ∀ i, y < B.b i
  · obtain ⟨j,l,e⟩ := B.cut y
    exact ⟨⟨j,by omega⟩,.inl ⟨l,⟨right,e⟩,l⟩⟩
  push_neg at right
  obtain ⟨i,z⟩ := right
  obtain ⟨j,l,e⟩ := @cut V G r (LinearOrder.swap V inferInstance) B.flip y
  change ∀ k : Fin r, y < B.b k ↔ k.val < j at e
  have small : j ≤ i.val := le_of_not_gt fun w => (not_lt_of_ge z) ((e i).mpr w)
  refine ⟨⟨2*r-j,by omega⟩,.inr ?_⟩
  simp only
  rw [show 2*r-(2*r-j) = j by omega]
  exact ⟨by omega,⟨fun k => lt_of_lt_of_le (B.across k i) z,e⟩,l⟩

/-- Lines 467–473. Take C's prefix, the edge yv, and B's suffix.
The extra edge is numbered zero in the output, wherever it nests. -/
theorem mix {y v : V} {j : ℕ} (edge : G.Adj y v) (yv : y < v)
    (outer : ∀ i : Fin r, i.val < j → C.a i < y ∧ v < C.b i)
    (inner : ∀ i : Fin r, j ≤ i.val → y < B.a i ∧ B.b i < v) :
    B.Splice C y := by
  let a (i : Fin r) := if i.val < j then C.a i else B.a i
  let b (i : Fin r) := if i.val < j then C.b i else B.b i
  have p (i : Fin r) : G.Adj (a i) (b i) ∧ a i < b i := by
    dsimp [a,b]
    split
    · exact C.rainbow.1 i
    · exact B.rainbow.1 i
  have step {i k : Fin r} (l : i < k) : Nests (· < ·) (a i) (b i) (a k) (b k) := by
    by_cases hk : k.val < j
    · have hi := lt_trans (Fin.lt_def.mp l) hk
      simpa only [a,b,if_pos hi,if_pos hk] using
        (show Nests (· < ·) (C.a i) (C.b i) (C.a k) (C.b k) from C.nest l)
    by_cases hi : i.val < j
    · simp only [a,b,if_pos hi,if_neg hk]
      obtain ⟨m,n⟩ := outer i hi
      obtain ⟨s,t⟩ := inner k (le_of_not_gt hk)
      exact ⟨m.trans s,B.lr k,t.trans n⟩
    simp only [a,b,if_neg hi,if_neg hk]
    exact B.nest l
  have splitAt (i : Fin r) : Nests (· < ·) y v (a i) (b i) ∨ Nests (· < ·) (a i) (b i) y v := by
    dsimp [a,b]
    split
    · rename_i l
      exact .inr ⟨(outer i l).1,yv,(outer i l).2⟩
    · rename_i l
      exact .inl ⟨(inner i (le_of_not_gt l)).1,B.lr i,(inner i (le_of_not_gt l)).2⟩
  refine ⟨y,v,a,b,.inl rfl,⟨?_,?_⟩,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => simpa using And.intro edge yv
    | succ i => simpa using p i
  · intro i k ne
    cases i using Fin.cases <;> cases k using Fin.cases <;>
      simp only [Fin.cons_zero, Fin.cons_succ]
    · exact (ne rfl).elim
    · exact splitAt _
    · exact (splitAt _).symm
    · exact (lt_or_gt_of_ne (fun h => ne (congrArg Fin.succ h))).imp
        (fun l => step l) (fun l => step l)
  · intro i
    dsimp [a,b]
    split <;> simp

/-- Lines 466–473. The pivot is b₁ for the empty prefix and bⱼ otherwise. -/
theorem splice_lt {y : V} {j : ℕ} (avoid : ∀ i, y ≠ B.a i)
    (cutB : B.Slot y j) (cutC : C.Slot y j) (k : Fin r) (pivot : k.val = j-1)
    (h : G.Adj y (B.b k)) (g : G.Adj y (C.b k)) (l : B.b k < C.b k) : B.Splice C y := by
  have later (i : Fin r) (hi : j ≤ i.val) : y < B.a i :=
    lt_of_le_of_ne (le_of_not_gt fun t => (Nat.not_lt_of_ge hi) ((cutB.1.2 i).mp t)) (avoid i)
  by_cases z : j = 0
  · apply mix B C (j := 0) g (cutC.1.1 k) (by intro i hi; omega)
    intro i _
    refine ⟨later i (by omega),lt_of_le_of_lt ?_ l⟩
    rcases (show k ≤ i by omega).eq_or_lt with e|lt
    · exact le_of_eq (congrArg B.b e.symm)
    exact (B.nest lt).2.2.le
  apply mix B C (j := j) h (cutB.1.1 k)
  · intro i hi
    refine ⟨(cutC.1.2 i).mpr hi,lt_of_lt_of_le l ?_⟩
    rcases (show i ≤ k by omega).eq_or_lt with e|lt
    · exact le_of_eq (congrArg C.b e.symm)
    exact (C.nest lt).2.2.le
  · intro i hi
    exact ⟨later i hi,(B.nest (show k < i by omega)).2.2⟩

theorem splice {y : V} {j : ℕ} (hr : 0 < r) (h : B.Joined y) (g : C.Joined y)
    (sep : B.Separate C) (cutB : B.Slot y j) (cutC : C.Slot y j) : B.Splice C y := by
  let k : Fin r := ⟨j-1,by have := cutB.2; omega⟩
  rcases lt_or_gt_of_ne (sep k).2 with l|l
  · exact splice_lt B C (fun i => (h i).1.ne) cutB cutC k rfl (h k).2 (g k).2 l
  · exact (splice_lt C B (fun i => (g i).1.ne) cutC cutB k rfl (g k).2 (h k).2 l).symm

/-- lem:nesting, lines 454–474. The proof needs only separation of
corresponding ends and adjacency to y. Applied to an internal class graph,
it gives the within-group conclusion as well. -/
theorem lemNesting (hr : 0 < r) (R : Fin (2*r+2) → Bow G (· < ·) r) (y : V)
    (joined : ∀ i, (R i).Joined y) (disjoint : ∀ i j, i ≠ j → (R i).Separate (R j)) :
    ∃ i j, i ≠ j ∧ (R i).Splice (R j) y := by
  choose f hf using fun i => (R i).slot_exists y
  have n : ¬ Function.Injective f := by
    intro inj
    have := Fintype.card_le_of_injective f inj
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨i,j,e,ne⟩ := Function.not_injective_iff.mp n
  refine ⟨i,j,ne,?_⟩
  have s := disjoint i j ne
  have left := hf i
  rw [e] at left
  rcases left with ⟨l,h⟩|⟨l,h⟩ <;> rcases hf j with ⟨m,g⟩|⟨m,g⟩
  · exact splice _ _ hr (joined i) (joined j) s h g
  · omega
  · omega
  · apply unflip
    exact @splice V G r (LinearOrder.swap V inferInstance) (R i).flip (R j).flip y _ hr
      (fun k => (joined i k).symm) (fun k => (joined j k).symm) (fun k => (s k).symm) h g

end Ordered
end Bow
variable [LinearOrder V]

/-- Lines 455–456. Membership in a rainbow's endpoint set. -/
def Ends (a b : Fin r → V) : Set V := Set.range a ∪ Set.range b

/-- lem:nesting, lines 454–474, for arbitrary enumerations of the original
rainbows. The first output edge meets y. Every other edge is taken from
one of the two selected rainbows. -/
theorem lemNesting (hr : 0 < r) (a b : Fin (2*r+2) → Fin r → V) (y : V)
    (bows : ∀ i, Rainbow G (· < ·) (a i) (b i))
    (adj : ∀ i, ∀ x ∈ Ends (a i) (b i), G.Adj y x)
    (apart : ∀ i j, i ≠ j → Disjoint (Ends (a i) (b i)) (Ends (a j) (b j))) :
    ∃ i j, i ≠ j ∧ ∃ (u v : V) (p q : Fin r → V), (u = y ∨ v = y) ∧
      Rainbow G (· < ·) (Fin.cons u p) (Fin.cons v q) ∧
      ∀ k, (∃ m, p k = a i m ∧ q k = b i m) ∨ (∃ m, p k = a j m ∧ q k = b j m) := by
  choose R mem using fun i => Bow.sort (bows i)
  have ends (i k) : (R i).a k ∈ Ends (a i) (b i) ∧ (R i).b k ∈ Ends (a i) (b i) := by
    obtain ⟨m,x,z⟩ := mem i k
    exact ⟨.inl ⟨m,x.symm⟩,.inr ⟨m,z.symm⟩⟩
  have joined (i) : (R i).Joined y :=
    fun k => ⟨adj i _ (ends i k).1,adj i _ (ends i k).2⟩
  have sep (i j) (ne : i ≠ j) : (R i).Separate (R j) := by
    intro k
    have d := Set.disjoint_left.mp (apart i j ne)
    exact ⟨fun eq => d (ends i k).1 (eq.symm ▸ (ends j k).1),
           fun eq => d (ends i k).2 (eq.symm ▸ (ends j k).2)⟩
  obtain ⟨i,j,ne,u,v,p,q,t,z,w⟩ := Bow.lemNesting hr R y joined sep
  refine ⟨i,j,ne,u,v,p,q,t,z,?_⟩
  intro k
  rcases w k with ⟨l,m⟩|⟨l,m⟩
  · left; rw [l,m]; exact mem i k
  · right; rw [l,m]; exact mem j k

end Five

/-! ## Common neighbours (Section 2.3, lines 492–549)

The two short proofs use the same observation. Strictly increasing ends
in one group and strictly decreasing ends in another yield a rainbow.
When the second group comes first, read the list backwards and swap ends.
-/
namespace Five
open QueueProof
variable {V I : Type} [LinearOrder V] [LinearOrder I] {G : SimpleGraph V}

/-- Lines 501–504. Two explicit nested edges. -/
theorem twoBow {a b c d : V} (ab : G.Adj a b) (cd : G.Adj c d)
    (ac : a < c) (ce : c < d) (db : d < b) : Has G (· < ·) 2 := by
  have h : Rainbow G (· < ·) (fun _ : Fin 1 => c) (fun _ => d) :=
    ⟨fun _ => ⟨cd,ce⟩,fun i j n => (n (Subsingleton.elim i j)).elim⟩
  exact ⟨_,_,prepend h ab (ac.trans (ce.trans db)) (fun _ => ⟨ac,ce,db⟩)⟩

/-- Lines 529–531. Three explicit nested edges. -/
theorem threeBow {a b c d e f : V} (ab : G.Adj a b) (cd : G.Adj c d) (ef : G.Adj e f)
    (ac : a < c) (ce : c < e) (mid : e < f) (fd : f < d) (db : d < b) :
    Has G (· < ·) 3 := by
  have h : Rainbow G (· < ·) (fun _ : Fin 1 => e) (fun _ => f) :=
    ⟨fun _ => ⟨ef,mid⟩,fun i j n => (n (Subsingleton.elim i j)).elim⟩
  have l := ce.trans (mid.trans fd)
  refine ⟨_,_,prepend (prepend h cd l (fun _ => ⟨ce,mid,fd⟩)) ab
    (ac.trans (l.trans db)) ?_⟩
  intro i
  cases i using Fin.cases <;> simp only [Fin.cons_zero,Fin.cons_succ]
  · exact ⟨ac,l,db⟩
  · exact ⟨ac.trans ce,mid,fd.trans db⟩

namespace Groups
variable {P : Groups V I} {U W : I}
variable (ord : P.Consecutive (· < ·) (· < ·)) (uw : U ≠ W)
include ord uw

theorem inversion₂ {a b c d : V} (ha : P.group a = U) (hb : P.group b = W)
    (hc : P.group c = U) (hd : P.group d = W)
    (ab : G.Adj a b) (cd : G.Adj c d) (ac : a < c) (db : d < b) :
    Has (P.block G U W) (· < ·) 2 := by
  have x : (P.block G U W).Adj a b := ⟨ab,.inl ⟨ha,hb⟩⟩
  have y : (P.block G U W).Adj c d := ⟨cd,.inl ⟨hc,hd⟩⟩
  rcases lt_or_gt_of_ne uw with l|l
  · exact twoBow x y ac (ord (by rwa [hc,hd])) db
  · exact twoBow y.symm x.symm db (ord (by rwa [hb,ha])) ac

theorem inversion₃ {a b c d e f : V} (ha : P.group a = U) (hb : P.group b = W)
    (hc : P.group c = U) (hd : P.group d = W) (he : P.group e = U) (hf : P.group f = W)
    (ab : G.Adj a b) (cd : G.Adj c d) (ef : G.Adj e f)
    (ac : a < c) (ce : c < e) (fd : f < d) (db : d < b) :
    Has (P.block G U W) (· < ·) 3 := by
  have x : (P.block G U W).Adj a b := ⟨ab,.inl ⟨ha,hb⟩⟩
  have y : (P.block G U W).Adj c d := ⟨cd,.inl ⟨hc,hd⟩⟩
  have z : (P.block G U W).Adj e f := ⟨ef,.inl ⟨he,hf⟩⟩
  rcases lt_or_gt_of_ne uw with l|l
  · exact threeBow x y z ac ce (ord (by rwa [he,hf])) fd db
  · exact threeBow z.symm y.symm x.symm fd db (ord (by rwa [hb,ha])) ac ce

/-- lem:sandwich, lines 495–505. Instantiate the two witnesses of strict
betweenness from Z. No conditions on the remaining vertices of Z are needed. -/
theorem medianRule {a x b c : V} (unit : P.UnitClass G (· < ·) U W)
    (ha : P.group a = U) (hx : P.group x = U) (hb : P.group b = U) (hc : P.group c = W)
    (ac : G.Adj a c) (xc : G.Adj x c) (bc : G.Adj b c) (ax : a < x) (xb : x < b) :
    P.Frozen G x c := by
  refine ⟨by rwa [hx,hc],xc,?_⟩
  intro d hd xd
  rw [hc] at hd
  by_contra ne
  have two : Has (P.block G U W) (· < ·) 2 := by
    rcases lt_or_gt_of_ne ne with l|l
    · exact inversion₂ ord uw ha hc hx hd ac xd ax l
    · exact inversion₂ ord uw hx hd hb hc xd bc xb l
  exact (by decide : ¬ 2 ≤ 1) (unit.2 two)

/-- lem:two-spoke, lines 522–533. The map encodes left of g, g itself,
and right of g. Injectivity on the common neighbours means at most three. -/
theorem twoSpoke {g a p q b : V} (bound : Bounded (P.block G U W) (· < ·) 2)
    (hg : P.group g = U) (ha : P.group a = W) (hp : P.group p = W)
    (hq : P.group q = W) (hb : P.group b = W) (ga : G.Adj g a) (gb : G.Adj g b)
    (ap : a < p) (pq : p < q) (qb : q < b) :
    Set.InjOn (fun t => if t < g then (0 : Fin 3) else if t = g then 1 else 2)
      {t | P.group t = U ∧ G.Adj t p ∧ G.Adj t q} := by
  let code (t : V) : Fin 3 := if t < g then 0 else if t = g then 1 else 2
  have sep {x y : V} (hx : P.group x = U) (hy : P.group y = U)
      (xq : G.Adj x q) (yp : G.Adj y p) (xy : x < y) : code x ≠ code y := by
    rcases lt_trichotomy y g with l|rfl|l
    · exact fun _ => (by decide : ¬ 3 ≤ 2)
        (bound (inversion₃ ord uw hx hq hy hp hg ha xq yp ga xy l ap pq))
    · simp [code,xy]
    rcases lt_trichotomy x g with m|rfl|m
    · simp [code,m,not_lt_of_ge l.le,l.ne']
    · simp [code,not_lt_of_ge xy.le,xy.ne']
    · exact fun _ => (by decide : ¬ 3 ≤ 2)
        (bound (inversion₃ ord uw hg hb hx hq hy hp gb xq yp m xy pq qb))
  rintro x ⟨hx,xp,xq⟩ y ⟨hy,yp,yq⟩ eq
  rcases lt_trichotomy x y with l|e|l
  · exact (sep hx hy xq yp l eq).elim
  · exact e
  · exact (sep hy hx yq xp l eq.symm).elim
end Groups
end Five
