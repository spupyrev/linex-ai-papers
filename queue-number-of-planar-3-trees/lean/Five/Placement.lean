import Five.Fans

/-! ## Placement of fans (Section 4.1, lines 689–704) -/
namespace Five.Forest
variable {V : Type} {G : SimpleGraph V} {T : Forest G} {f g : T.Face} {x y : V}

theorem Below.subset (l : T.Below f g) : T.descendants g ⊆ T.descendants f := by
  rintro _ ⟨p,h,rfl⟩
  exact ⟨p,l.trans h,rfl⟩

theorem born {z} (h : z ∈ T.descendants f) : T.birth (T.head f) ≤ T.birth z := by
  obtain ⟨_,l,rfl⟩ := h
  exact l.le

theorem noSibling {i j} (ne : i ≠ j) : ¬ T.Below (T.child f i) (T.child f j) := by
  intro l
  generalize eq : T.child f j = d at l
  cases l with
  | refl => exact ne (congrArg Prod.snd (show (f,i) = (f,j) from T.child_inj eq.symm))
  | @step p h k =>
    have e : (f,j) = (p,k) := T.child_inj eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact (not_lt_of_ge h.le) (T.step _ _)

/-- Lines 691–693. Distinct successors have disjoint descendants. -/
theorem siblings {i j} (ne : i ≠ j) :
    Disjoint (T.descendants (T.child f i)) (T.descendants (T.child f j)) :=
  disjoint (noSibling ne) (noSibling ne.symm)

namespace Fan
variable (F : T.Fan x y) {m n : ℕ} {i j : Fin 3}

theorem below (le : m ≤ n) : T.Below (F.face m) (F.face n) := by
  induction le with
  | refl => exact .refl
  | step _ ih => exact .step ih F.k

theorem mem (n : ℕ) : F.h n ∈ T.descendants F.start := ⟨_,F.below (Nat.zero_le n),rfl⟩

/-- Lines 699–702. A side branch misses all descendants of the continuing fan. -/
theorem side_tail (h : i ≠ F.k) (l : m < n) :
    Disjoint (T.descendants (T.child (F.face m) i)) (T.descendants (F.face n)) :=
  (siblings (T := T) (f := F.face m) h).mono_right (F.below (show m+1 ≤ n from l)).subset

/-- Lines 699–702. Includes the two sides at the original face, when n=0. -/
theorem side_disjoint (hi : i ≠ F.k) (hj : j ≠ F.k) (ne : (m,i) ≠ (n,j)) :
    Disjoint (T.descendants (T.child (F.face m) i))
      (T.descendants (T.child (F.face n) j)) := by
  rcases lt_trichotomy m n with l|rfl|l
  · exact (F.side_tail hi l).mono_right (Below.step .refl j).subset
  · exact siblings (fun e => ne (congrArg (Prod.mk _) e))
  · exact ((F.side_tail hj l).mono_right (Below.step .refl i).subset).symm

/-- Lines 699–704. A side descendant is distinct from every fan head.
Earlier heads are too old. Later heads are in a disjoint subtree. -/
theorem side_avoids (hi : i ≠ F.k) (m n : ℕ) :
    F.h n ∉ T.descendants (T.child (F.face m) i) := by
  intro h
  rcases lt_or_ge m n with l|l
  · exact Set.disjoint_left.mp (F.side_tail hi l) h ⟨_,.refl,rfl⟩
  have e := (T.step _ _).trans_le (born h)
  exact (not_lt_of_ge (F.below l).le) e

theorem old_left (n : ℕ) : T.birth x < T.birth (F.h n) := T.older (F.base n).1
theorem old_right (n : ℕ) : T.birth y < T.birth (F.h n) := T.older (F.base n).2

/-- Lines 696–699. Swapping the two names of the fan edge changes no head. -/
def swap : T.Fan y x :=
  ⟨F.start,F.edge.symm,F.j,F.i,F.k,F.right,F.left,F.ij.symm,F.jk,F.ik⟩

theorem swap_face (n : ℕ) : F.swap.face n = F.face n := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg (fun a => T.child a F.k) ih

theorem swap_h (n : ℕ) : F.swap.h n = F.h n := congrArg T.head (F.swap_face n)

end Fan
end Five.Forest
