import Five.ChainBound
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite
import Five.Realization

/-! ## Transferring the two bounds (lines 654–657, 664–670)

Both compactness proofs need the same finite-witness argument.
A filter specifies the levels on which each comparison holds. Finite
intersections suffice, and levels.NeBot ensures there is a level in each.
For a restriction the target and maps are constant in n.
-/
namespace Five
open Filter QueueProof
variable {V I : Type} [LinearOrder V] [LinearOrder I] {G : SimpleGraph V} {P : Groups V I}
    {W : ℕ → Type} {H : ∀ n, SimpleGraph (W n)} {S : ∀ n, Set (W n)}
    {D : ∀ n, Grouped (H n) (S n) 4}

/-- Lines 654–657, 668–670. A finite witness can be moved once its
finitely many edges, groups and strict comparisons are preserved. -/
structure Approx (G : SimpleGraph V) (P : Groups V I)
    (D : ∀ n, Grouped (H n) (S n) 4) (levels : Filter ℕ) where
  f : ∀ n, V → W n
  g : ∀ n, I → (D n).I
  priv : ∀ i, ∀ᶠ n in levels, (D n).groups.priv (g n i)
  vert : ∀ x y, x < y → ∀ᶠ n in levels, (D n).order.lt (f n x) (f n y)
  index : ∀ i j, i < j → ∀ᶠ n in levels, (D n).groupOrder.lt (g n i) (g n j)
  mem : ∀ x, ∀ᶠ n in levels, (D n).groups.group (f n x) = g n (P.group x)
  edge : ∀ x y, G.Adj x y → ∀ᶠ n in levels, (H n).Adj (f n x) (f n y)

namespace Approx
variable {levels : Filter ℕ} (R : Approx G P D levels) {A B : I} {C U : I × I} {x y : V}

def pair (n : ℕ) (C : I × I) := (R.g n C.1,R.g n C.2)

theorem adj (e : (P.block G A B).Adj x y) :
    ∀ᶠ n in levels, ((D n).groups.block (H n) (R.g n A) (R.g n B)).Adj (R.f n x) (R.f n y) := by
  filter_upwards [R.edge _ _ e.1,R.mem x,R.mem y] with n h p q
  exact ⟨h,e.2.imp (fun t => ⟨p.trans (congrArg _ t.1),q.trans (congrArg _ t.2)⟩)
    (fun t => ⟨p.trans (congrArg _ t.1),q.trans (congrArg _ t.2)⟩)⟩

theorem positive (p : P.Positive G C) :
    ∀ᶠ n in levels, (D n).groups.Positive (H n) (R.pair n C) := by
  obtain ⟨x,y,e⟩ := p
  exact (R.adj e).mono fun _ h => ⟨_,_,h⟩

theorem compare (i j : I) :
    ∀ᶠ n in levels, (D n).groupOrder.le (R.g n i) (R.g n j) ↔ i ≤ j := by
  rcases lt_trichotomy i j with l|e|l
  · filter_upwards [R.index _ _ l] with n p
    letI := (D n).groupOrder
    exact iff_of_true (le_of_lt p) l.le
  · subst j
    exact Eventually.of_forall (fun n => iff_of_true ((D n).groupOrder.le_refl _) le_rfl)
  filter_upwards [R.index _ _ l] with n p
  letI := (D n).groupOrder
  exact iff_of_false (not_le_of_gt p) (not_le_of_gt l)

theorem endpoints (C : I × I) : Groups.interval (· < ·) C =
    Set.Icc (min C.1 C.2) (max C.1 C.2) := by
  obtain ⟨a,b⟩ := C
  dsimp
  rcases le_total a b with l|l
  · rw [Groups.interval_eq l,min_eq_left l,max_eq_right l]
  rw [Groups.interval_swap,Groups.interval_eq l,min_eq_right l,max_eq_left l]

theorem interval (C : I × I) : ∀ᶠ n in levels,
    Groups.interval (D n).groupOrder.lt (R.pair n C) =
    {i | (D n).groupOrder.le (R.g n (min C.1 C.2)) i ∧
      (D n).groupOrder.le i (R.g n (max C.1 C.2))} := by
  filter_upwards [R.compare C.1 C.2,R.compare C.2 C.1] with n h k
  letI := (D n).groupOrder
  rcases le_total C.1 C.2 with l|l
  · rw [min_eq_left l,max_eq_right l]
    exact Groups.interval_eq (h.mpr l)
  rw [min_eq_right l,max_eq_left l,Groups.interval_swap]
  exact Groups.interval_eq (k.mpr l)

/-- Lines 655–657. Closed interval inclusion is preserved in both
directions, even though the target can have more intermediate groups. -/
theorem subset (C U : I × I) : ∀ᶠ n in levels,
    Groups.interval (D n).groupOrder.lt (R.pair n C) ⊆
      Groups.interval (D n).groupOrder.lt (R.pair n U) ↔
    Groups.interval (· < ·) C ⊆ Groups.interval (· < ·) U := by
  filter_upwards [R.interval C,R.interval U,R.compare (min C.1 C.2) (max C.1 C.2),
    R.compare (min U.1 U.2) (min C.1 C.2),R.compare (max C.1 C.2) (max U.1 U.2)]
    with n a b c l r
  letI := (D n).groupOrder
  rw [a,b,endpoints C,endpoints U]
  have m : min C.1 C.2 ≤ max C.1 C.2 := min_le_max
  rw [Set.Icc_subset_Icc_iff m]
  exact (Set.Icc_subset_Icc_iff (c.mpr m)).trans (and_congr l r)

theorem above (h : P.Above G (· < ·) C U) :
    ∀ᶠ n in levels, (D n).groups.Above (H n) (D n).groupOrder.lt (R.pair n C) (R.pair n U) := by
  filter_upwards [R.positive h.1,R.positive h.2.1,R.subset C U,R.subset U C,R.priv C.1,R.priv C.2]
    with n p q a b x y
  exact ⟨p,q,⟨b.mpr h.2.2.1.1,fun l => h.2.2.1.2 (a.mp l)⟩,
    fun _ i _ => i.elim (fun e => e.symm ▸ x) (fun e => e.symm ▸ y)⟩

end Approx
end Five

/-! ## Finite witnesses of violations (lem:expansion-chain-bound, lines 664–670) -/
namespace Five.Approx
open Filter QueueProof
variable {V I : Type} [LinearOrder V] [LinearOrder I] {G : SimpleGraph V} {P : Groups V I}
    {W : ℕ → Type} {H : ∀ n, SimpleGraph (W n)} {S : ∀ n, Set (W n)}
    {D : ∀ n, Grouped (H n) (S n) 4} {levels : Filter ℕ} (R : Approx G P D levels)
    {x y u v : V} {A B : I} {r : ℕ}

theorem nest (h : Nests (· < ·) x y u v) : ∀ᶠ n in levels,
    Nests (D n).order.lt (R.f n x) (R.f n y) (R.f n u) (R.f n v) := by
  filter_upwards [R.vert _ _ h.1,R.vert _ _ h.2.1,R.vert _ _ h.2.2] with n a b c
  exact ⟨a,b,c⟩

/-- Lines 668–670. All comparisons in a given finite rainbow hold
simultaneously on a set of levels in the filter. -/
theorem rainbow (h : Has (P.block G A B) (· < ·) r) : ∀ᶠ n in levels,
    Has ((D n).groups.block (H n) (R.g n A) (R.g n B)) (D n).order.lt r := by
  obtain ⟨a,b,e,m⟩ := h
  have edges := eventually_all.mpr (fun i => (R.adj (e i).1).and (R.vert _ _ (e i).2))
  have pairs : ∀ᶠ n in levels, ∀ i j, i ≠ j →
      Nests (D n).order.lt (R.f n (a i)) (R.f n (b i)) (R.f n (a j)) (R.f n (b j)) ∨
      Nests (D n).order.lt (R.f n (a j)) (R.f n (b j)) (R.f n (a i)) (R.f n (b i)) := by
    refine eventually_all.mpr (fun i => eventually_all.mpr (fun j => ?_))
    by_cases ne : i = j
    · exact Eventually.of_forall (fun _ h => (h ne).elim)
    rcases m i j ne with l|l
    · exact (R.nest l).mono (fun _ u _ => .inl u)
    exact (R.nest l).mono (fun _ u _ => .inr u)
  filter_upwards [edges,pairs] with n p q
  exact ⟨R.f n ∘ a,R.f n ∘ b,p,q⟩

theorem steps {L : List (I × I)} (l : L.Chain' (P.Above G (· < ·))) :
    ∀ᶠ n in levels, (L.map (R.pair n)).Chain' ((D n).groups.Above (H n) (D n).groupOrder.lt) := by
  induction L with
  | nil => simp
  | cons c t ih =>
    cases t with
    | nil => simp
    | cons d t =>
      obtain ⟨a,b⟩ := List.chain'_cons.mp l
      filter_upwards [R.above a,ih b] with n p q
      exact List.chain'_cons.mpr ⟨p,q⟩

theorem chain {L : List (I × I)} (h : P.Chain G (· < ·) L) :
    ∀ᶠ n in levels, (D n).groups.Chain (H n) (D n).groupOrder.lt (L.map (R.pair n)) := by
  have ok : ∀ᶠ n in levels, ∀ c ∈ L, (D n).groups.Positive (H n) (R.pair n c) :=
    (eventually_all_finite (show {c | c ∈ L}.Finite from L.finite_toSet)).mpr (fun c m =>
      R.positive (h.1 c m))
  filter_upwards [ok,R.steps h.2] with n p q
  refine ⟨?_,q⟩
  intro c m
  obtain ⟨d,t,rfl⟩ := List.mem_map.mp m
  exact p d t

variable [levels.NeBot]
include R
/-- lem:expansion-chain-bound, lines 664–670. Simultaneously transport
the chain and its finitely many witnesses. Their sizes are bounded by
the corresponding actual heights in that one finite model. -/
theorem chains : P.ChainBound G (· < ·) (· < ·) 4 := by
  intro L h w bows
  have all : ∀ᶠ n in levels, ∀ c ∈ L, w c ≤
      (D n).groups.h (H n) (D n).order.lt (R.pair n c) := by
    apply (eventually_all_finite (show {c | c ∈ L}.Finite from L.finite_toSet)).mpr
    intro c m
    exact (R.rainbow (bows c m)).mono (fun n b => b.le_height
      ((D n).groups.classBound _ _ _ (D n).chains _ _))
  obtain ⟨n,p,q⟩ := ((R.chain h).and all).exists
  have s := (D n).groups.sum_heights _ _ _ (D n).chains p
  rw [List.map_map] at s
  exact (List.sum_le_sum q).trans s

theorem internal (A : I) : Bounded (P.block G A A) (· < ·) 3 := by
  intro r h
  obtain ⟨n,p,q⟩ := ((R.priv A).and (R.rainbow h)).exists
  exact (D n).internal _ p q

end Five.Approx

/-! ## Restriction of a grouped order (lines 650–657) -/
namespace Five
open Filter
variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {S : Set W}

/-- Lines 650–657. Encode the order and the weak group order on vertices.
This identifies partitions that differ only in names. -/
abbrev Record (V : Type) := (V → V → Prop) × (V → V → Prop)

namespace Grouped
variable (D : Grouped H S 4)

def record : Record W := (D.order.le,fun x y => D.groupOrder.le (D.groups.group x) (D.groups.group y))

/-- Lines 654–657. The target group type is just the nonempty
intersections with the retained vertices. All of them are private. -/
def restrictGroups (f : V → W) : Groups V (Set.range (D.groups.group ∘ f)) where
  group x := ⟨_,x,rfl⟩
  onto := by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  priv := fun _ => True
  singleton := fun _ n => (n trivial).elim

noncomputable def restrict (f : V → W) (inj : Function.Injective f)
    (edge : ∀ x y, G.Adj x y → H.Adj (f x) (f y)) (priv : ∀ x, f x ∉ S) :
    Grouped G ∅ 4 := by
  letI := D.order
  letI := D.groupOrder
  letI := LinearOrder.lift' f inj
  let P := D.restrictGroups f
  have R : Approx G P (W := fun _ => W) (H := fun _ => H) (S := fun _ => S) (fun _ => D) atTop :=
    { f := fun _ => f
      g := fun _ => Subtype.val
      priv := by
        rintro ⟨_,x,rfl⟩
        exact Eventually.of_forall (fun _ => (D.private_iff _).mpr (priv x))
      vert := fun _ _ h => Eventually.of_forall (fun _ => h)
      index := fun _ _ h => Eventually.of_forall (fun _ => h)
      mem := fun _ => Eventually.of_forall (fun _ => rfl)
      edge := fun x y h => Eventually.of_forall (fun _ => edge x y h) }
  exact ⟨_,inferInstance,inferInstance,P,fun _ _ h => D.consecutive h,
    fun _ => iff_of_true trivial (fun h => h),R.chains,fun i _ => R.internal i⟩

theorem restrict_record (f : V → W) (inj : Function.Injective f)
    (edge : ∀ x y, G.Adj x y → H.Adj (f x) (f y)) (priv : ∀ x, f x ∉ S) :
    (D.restrict f inj edge priv).record =
      (fun x y => D.record.1 (f x) (f y),fun x y => D.record.2 (f x) (f y)) := rfl

end Grouped
end Five

namespace Five.Tree

/-- Lines 650–655. Both constructions delete the poles once at each
depth. This needs no compatibility between different depths. -/
theorem privateLevel (all : AllFour) (d : ℕ) : Nonempty (Grouped (J d) ∅ 4) := by
  obtain ⟨D⟩ := grouped all d
  exact ⟨D.restrict (G := J d) Sum.inr Sum.inr_injective (fun _ _ h => h) priv⟩

end Five.Tree
