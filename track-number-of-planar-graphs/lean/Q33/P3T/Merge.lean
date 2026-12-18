import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Prod.Lex

/-!
# Merging the three first-edge sequences of an owner (`sec:new-assignment`)

Each list is represented by its support and the positions of its entries.
Insert the second list's new entries immediately after the latest common
predecessor in the first list, in second-list order. The same operation
can then insert the third list because a face common to the middle and
top lists is also in the bottom list. The resulting rank strictly
increases along every prescribed comparison, certifying acyclicity.
-/

namespace Q33.P3T

variable {K : Type}

/-- Strict comparisons in a local list are respected by a global rank. -/
def Respects (A : K → Prop) (a r : K → ℕ) : Prop :=
  ∀ ⦃x y⦄, A x → A y → a x < a y → r x < r y

/-- The second list only prescribes comparisons that the first list already
satisfies on their common entries. -/
def Agrees (A B : K → Prop) (a b : K → ℕ) : Prop :=
  ∀ ⦃x y⦄, A x → A y → B x → B y → b x < b y → a x < a y

variable [Fintype K]

theorem merge_pair (A B : K → Prop) (a b : K → ℕ) (h : Agrees A B a b) :
    ∃ r, Respects A a r ∧ Respects B b r := by
  classical
  let prev (x : K) := Finset.univ.filter fun z => A z ∧ B z ∧ b z < b x
  let start (x : K) := (prev x).sup fun z => a z + 1
  let slot (x : K) := if A x then a x else start x
  have lower (x : K) (bx : B x) : start x ≤ slot x := by
    unfold slot
    split_ifs with ax
    · apply Finset.sup_le
      intro z hz
      obtain ⟨_, az, bz, lt⟩ := Finset.mem_filter.mp hz
      exact h az ax bz bx lt
    · exact le_rfl
  have mono {x y : K} (bx : B x) (by' : B y) (lt : b x < b y) : slot x ≤ slot y := by
    apply le_trans _ (lower y by')
    unfold slot
    split_ifs with ax
    · exact le_trans (Nat.le_succ _) (Finset.le_sup (f := fun z => a z + 1)
        (show x ∈ prev y from Finset.mem_filter.mpr ⟨Finset.mem_univ _, ax, bx, lt⟩))
    · apply Finset.sup_le
      intro z hz
      obtain ⟨m, az, bz, l⟩ := Finset.mem_filter.mp hz
      exact Finset.le_sup (f := fun z => a z + 1)
        (show z ∈ prev y from Finset.mem_filter.mpr ⟨m, az, bz, lt_trans l lt⟩)
  let key (x : K) : ℕ ×ₗ ℕ := toLex (slot x, b x)
  let r (x : K) := (Finset.univ.filter fun y => key y < key x).card
  have step {x y : K} (lt : key x < key y) : r x < r y := by
    apply Finset.card_lt_card
    refine ⟨fun z hz => ?_, fun back => ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hz).2 lt⟩
    · have hx := back (Finset.mem_filter.mpr ⟨Finset.mem_univ x, lt⟩)
      exact lt_irrefl _ (Finset.mem_filter.mp hx).2
  refine ⟨r, ?_, ?_⟩
  · intro x y ax ay lt
    apply step
    exact Prod.Lex.left _ _ (show slot x < slot y by simpa [slot, ax, ay])
  · intro x y bx by' lt
    apply step
    rw [Prod.Lex.lt_iff]
    exact (mono bx by' lt).lt_or_eq.imp_right fun e => ⟨e, lt⟩

/-- Common linear order for the three lists of an owner, `sec:new-assignment`.
Faces on none of the lists may be placed arbitrarily. Equal ranks may be
refined independently, as done by `Setup.tieKey`. -/
theorem merge_three (B M T : K → Prop) (b m t : K → ℕ)
    (bm : Agrees B M b m) (bt : Agrees B T b t) (mt : ∀ x, M x → T x → B x) :
    ∃ r, Respects B b r ∧ Respects M m r ∧ Respects T t r := by
  obtain ⟨u, ub, um⟩ := merge_pair B M b m bm
  have both {x : K} (hx : B x ∨ M x) (tx : T x) : B x := hx.elim id fun h => mt x h tx
  have h : Agrees (fun x => B x ∨ M x) T u t := by
    intro x y hx hy tx ty lt
    have bx := both hx tx
    have by' := both hy ty
    exact ub bx by' (bt bx by' tx ty lt)
  obtain ⟨r, ru, rt⟩ := merge_pair _ _ _ _ h
  exact ⟨r, fun _ _ x y l => ru (.inl x) (.inl y) (ub x y l),
    fun _ _ x y l => ru (.inr x) (.inr y) (um x y l), rt⟩

end Q33.P3T
