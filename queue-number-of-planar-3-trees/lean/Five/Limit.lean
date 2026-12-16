import Five.Transfer

/-! ## Orders on the union of all levels (lines 657–662) -/
namespace Five.Tree
open Filter

/-- Lines 658–660. Before birth this is a dummy value. After birth
the inclusion maps preserve the vertex exactly. -/
def view (n : ℕ) (x : Vertex) : V n :=
  if h : birth x ≤ n then ⟨x,h⟩ else base n false

theorem view_eq (x) : ∀ᶠ n in atTop, (view n x).val = x := by
  filter_upwards [eventually_ge_atTop (birth x)] with n h
  simp [view,h]

/-- Lines 657–662. Common input for the two limits. Each comparison
agrees with its limit on a set of levels in the filter. -/
structure StableLevels (L : Filter ℕ) where
  cofinal : L ≤ atTop
  D : ∀ n, Grouped (J n) ∅ 4
  vert : ∀ x y, ∀ᶠ n in L, (D n).order.le (view n x) (view n y) ↔
    ∀ᶠ k in L, (D k).order.le (view k x) (view k y)
  grp : ∀ x y, ∀ᶠ n in L, (D n).record.2 (view n x) (view n y) ↔
    ∀ᶠ k in L, (D k).record.2 (view k x) (view k y)

namespace StableLevels
variable {L : Filter ℕ} (R : StableLevels L)

def vLE (x y) := ∀ᶠ n in L, (R.D n).order.le (view n x) (view n y)
def gLE (x y) := ∀ᶠ n in L, (R.D n).record.2 (view n x) (view n y)

include R in
theorem present (x) : ∀ᶠ n in L, (view n x).val = x :=
  (view_eq x).filter_mono R.cofinal

variable [L.NeBot]
/-- Lines 658–660. Two distinct vertices are eventually distinct in
every common finite level. Antisymmetry holds on the whole union. -/
noncomputable def order : LinearOrder Vertex where
  le := R.vLE
  le_refl x := Eventually.of_forall (fun n => (R.D n).order.le_refl _)
  le_trans x y z a b := (a.and b).mono (fun n h => (R.D n).order.le_trans _ _ _ h.1 h.2)
  le_antisymm x y a b := by
    obtain ⟨n,⟨p,q⟩,u,v⟩ := ((a.and b).and ((R.present x).and (R.present y))).exists
    exact u.symm.trans ((congrArg Subtype.val
      ((R.D n).order.le_antisymm _ _ p q)).trans v)
  le_total x y := by
    obtain ⟨n,u,v⟩ := ((R.vert x y).and (R.vert y x)).exists
    exact ((R.D n).order.le_total _ _).imp u.mp v.mp
  toDecidableLE := fun _ _ => Classical.propDecidable _

/-- Lines 658–660. Vertices in the same group are tied by the weak
group order. The quotient by these ties gives the group indices. -/
def pre : Preorder Vertex where
  le := R.gLE
  le_refl x := Eventually.of_forall (fun n => (R.D n).groupOrder.le_refl _)
  le_trans x y z a b := (a.and b).mono (fun n h => (R.D n).groupOrder.le_trans _ _ _ h.1 h.2)

theorem names : ∃ (I : Type) (O : LinearOrder I) (P : Groups Vertex I),
    (∀ i, P.priv i) ∧ ∀ x y, O.le (P.group x) (P.group y) ↔ R.gLE x y := by
  classical
  letI := R.pre
  letI : IsTotal Vertex (· ≤ ·) := ⟨by
    intro x y
    obtain ⟨n,u,v⟩ := ((R.grp x y).and (R.grp y x)).exists
    exact ((R.D n).groupOrder.le_total _ _).imp u.mp v.mp⟩
  let I := Antisymmetrization Vertex (· ≤ ·)
  let P : Groups Vertex I :=
    { group := toAntisymmetrization (· ≤ ·)
      onto := fun i => ⟨_,toAntisymmetrization_ofAntisymmetrization _ i⟩
      priv := fun _ => True
      singleton := fun _ n => (n trivial).elim }
  exact ⟨I,inferInstance,P,fun _ => trivial,fun _ _ => Iff.rfl⟩

theorem vertStrict (x y) : ∀ᶠ n in L,
    (R.D n).order.lt (view n x) (view n y) ↔ R.order.lt x y := by
  filter_upwards [R.vert x y,R.vert y x] with n u v
  rw [(R.D n).order.lt_iff_le_not_le,R.order.lt_iff_le_not_le]
  exact and_congr u (not_congr v)

omit [L.NeBot] in
theorem groupStrict {I : Type} [LinearOrder I] (P : Groups Vertex I)
    (code : ∀ x y, P.group x ≤ P.group y ↔ R.gLE x y) (x y) : ∀ᶠ n in L,
    (R.D n).groupOrder.lt ((R.D n).groups.group (view n x)) ((R.D n).groups.group (view n y))
      ↔ P.group x < P.group y := by
  filter_upwards [R.grp x y,R.grp y x] with n u v
  rw [(R.D n).groupOrder.lt_iff_le_not_le,lt_iff_le_not_le,code,code]
  exact and_congr u (not_congr v)
end StableLevels
end Five.Tree

/-! ## Assembly of the ordered expansion (lines 658–670) -/
namespace Five.Tree.StableLevels
open Filter
variable {L : Filter ℕ} [L.NeBot] (R : StableLevels L) {I : Type} [LinearOrder I] (P : Groups Vertex I)
    (code : ∀ x y, P.group x ≤ P.group y ↔ R.gLE x y)
include code

/-- Lines 659–660. Order between groups passes to the limit as order
between every pair of their representatives. -/
theorem consecutive : P.Consecutive R.order.lt (· < ·) := by
  intro x y l
  obtain ⟨n,h,t⟩ := ((R.groupStrict P code x y).and (R.vertStrict x y)).exists
  exact t.mp ((R.D n).consecutive (h.mpr l))

/-- Lines 659–670. Use one representative of each limit group for
its finite names. Every vertex eventually has the same name as its
representative. All surviving edges are present by the later birth. -/
theorem approx : letI := R.order
    Nonempty (Approx graph P R.D L) := by
  letI := R.order
  choose rep eq using P.onto
  let g (n) (i) := (R.D n).groups.group (view n (rep i))
  refine ⟨⟨view,g,?_,?_,?_,?_,?_⟩⟩
  · exact fun i => Eventually.of_forall (fun n =>
      ((R.D n).private_iff (view n (rep i))).mpr (fun h => h))
  · exact fun x y l => (R.vertStrict x y).mono (fun _ h => h.mpr l)
  · intro i j l
    filter_upwards [R.groupStrict P code (rep i) (rep j)] with n h
    exact h.mpr (by rw [eq,eq]; exact l)
  · intro x
    let y := rep (P.group x)
    have q : P.group y = P.group x := eq _
    filter_upwards [R.grp x y,R.grp y x] with n u v
    exact (R.D n).groupOrder.le_antisymm _ _ (u.mpr ((code _ _).mp q.ge))
      (v.mpr ((code _ _).mp q.le))
  intro x y h
  filter_upwards [R.present x,R.present y] with n hx hy
  change graph.Adj (view n x).val (view n y).val
  rwa [hx,hy]

omit code
include R
/-- lem:expansion-chain-bound, lines 664–670. Both bounds are
consequences of simultaneous agreement on finite witnesses. -/
theorem expansionChainBound : Nonempty OrderedExpansion := by
  obtain ⟨J,O,Q,priv,c⟩ := R.names
  letI := O
  letI := R.order
  obtain ⟨T⟩ := R.approx Q c
  exact ⟨⟨Vertex,J,graph,forest,⟨R.order,O,Q,R.consecutive Q c,priv⟩,⟨T.chains,T.internal⟩⟩⟩

end Five.Tree.StableLevels

