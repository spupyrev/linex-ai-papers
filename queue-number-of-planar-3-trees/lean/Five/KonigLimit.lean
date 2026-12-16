import Five.Limit
import Five.Konig

/-! ## The finite state spaces Ω_d and their compatible sequence (lines 650–659) -/
namespace Five.Tree

/-- Lines 650–653. Record the two relations, with existence of a
valid grouped order as a property. The choice of group names is invisible. -/
def Omega (d : ℕ) := {r : Record (V d) // ∃ D : Grouped (J d) ∅ 4, D.record = r}

instance (d) : Finite (Omega d) := by
  unfold Omega Record
  infer_instance

theorem inhabitedOmega (all : AllFour) (d) : Nonempty (Omega d) := by
  obtain ⟨C⟩ := privateLevel all d
  exact ⟨⟨C.record,C,rfl⟩⟩

variable {i j k : ℕ}
def inc (h : i ≤ j) (v : V i) : V j := ⟨v.val,v.property.trans h⟩
theorem inc_inj (h : i ≤ j) : Function.Injective (inc h) :=
  fun _ _ e => Subtype.ext (congrArg (fun t : V j => t.val) e)

/-- Lines 654–657. Restrict either comparison to the smaller depth. -/
def project (h : i ≤ j) (x : Omega j) : Omega i := by
  refine ⟨(fun a b => x.val.1 (inc h a) (inc h b),fun a b => x.val.2 (inc h a) (inc h b)),?_⟩
  obtain ⟨D,e⟩ := x.property
  refine ⟨D.restrict (G := J i) (inc h) (inc_inj h) (fun _ _ e => e) (fun _ g => g),?_⟩
  rw [Grouped.restrict_record,e]

theorem project_comp (h : i ≤ j) (l : j ≤ k) (x : Omega k) :
    project h (project l x) = project (h.trans l) x := rfl

/-- Lines 657–659. Compatible at all pairs of depths. -/
theorem compatible (all : AllFour) :
    ∃ w : ∀ n, Omega n, ∀ i j (h : i ≤ j), project h (w j) = w i := by
  obtain ⟨w,p⟩ := konig (fun n => (inhabitedOmega all n).some) project project_comp
  refine ⟨w,fun i j h => ?_⟩
  induction h with
  | refl => rfl
  | @step j h ih =>
    rw [← project_comp h (Nat.le_succ j),p,ih]

/-- Lines 657–660. Separate orders at different depths may use
different names for groups. Only the comparisons must agree. -/
structure Sequence where
  D : ∀ d, Grouped (J d) ∅ 4
  vert : ∀ {i j} (h : i ≤ j) (x y : V i),
    (D j).order.le (inc h x) (inc h y) ↔ (D i).order.le x y
  grp : ∀ {i j} (h : i ≤ j) (x y : V i),
    (D j).record.2 (inc h x) (inc h y) ↔ (D i).record.2 x y

theorem sequence (all : AllFour) : Nonempty Sequence := by
  obtain ⟨w,h⟩ := compatible all
  choose D p using fun i => (w i).property
  refine ⟨⟨D,?_,?_⟩⟩
  · intro i j l x y
    change (D j).record.1 _ _ ↔ (D i).record.1 _ _
    rw [p,p,← h i j l]
    rfl
  intro i j l x y
  rw [p,p,← h i j l]
  rfl
end Five.Tree

namespace Five.Tree
open Filter

theorem view_inc {i j} (h : i ≤ j) {x} (l : birth x ≤ i) :
    view j x = inc h (view i x) := by simp [view,l,l.trans h,inc]

theorem stable (r : ∀ n, V n → V n → Prop)
    (comp : ∀ {i j} (h : i ≤ j) (x y), r j (inc h x) (inc h y) ↔ r i x y) (x y : Vertex) :
    ∀ᶠ n in atTop, r n (view n x) (view n y) ↔
      ∀ᶠ k in atTop, r k (view k x) (view k y) := by
  let d := max (birth x) (birth y)
  have p : ∀ᶠ n in atTop, r n (view n x) (view n y) ↔ r d (view d x) (view d y) := by
    filter_upwards [eventually_ge_atTop d] with n h
    rw [view_inc h (le_max_left _ _),view_inc h (le_max_right _ _),comp]
  exact p.mono fun _ l => l.trans ((eventually_congr p).trans eventually_const).symm

/-- lem:expansion-chain-bound, lines 657–670. Compatibility implies
agreement at every depth after both vertices have appeared. -/
theorem Sequence.expansionChainBound (R : Sequence) : Nonempty OrderedExpansion :=
  StableLevels.expansionChainBound (L := atTop)
    ⟨le_rfl, R.D, stable (fun n => (R.D n).order.le) R.vert,
      stable (fun n => (R.D n).record.2) R.grp⟩

end Five.Tree

namespace Five
/-- Lines 553–554, 616–670. Discharge every field of the interface
under the assumption that every finite stacked graph has four queues. -/
theorem expansion (all : AllFour) : Nonempty OrderedExpansion := by
  obtain ⟨R⟩ := Tree.sequence all
  exact R.expansionChainBound
end Five
