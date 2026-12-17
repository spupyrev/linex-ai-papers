import QueueProof.Basic
import Mathlib.Data.Prod.Lex
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Combining layouts of the parts of a partition

If every edge of `G` lies inside one part of a partition `f : V → ι` and
every part has a `k`-queue layout, then `G` has one. The parts are listed
consecutively in the order of an injective rank `r : ι → ℕ`. Two edges in
different parts cannot nest, since a part occupies a block of the order.
This handles disconnected inputs one component at a time (Phase C, step 1).
-/
namespace Q33
open QueueProof

variable {V : Type} [Fintype V] {G : SimpleGraph V} {ι : Type} {k : ℕ}

/-- The part of the partition with index `i`. -/
abbrev part (G : SimpleGraph V) (f : V → ι) (i : ι) : SimpleGraph {v // f v = i} :=
  G.induce {v | f v = i}

section
variable (f : V → ι) (hf : ∀ {u v}, G.Adj u v → f u = f v) (r : ι → ℕ)
  (hr : Function.Injective r) (L : ∀ i, PosLayout (part G f i) k)

/-- Position of a vertex: its part, then its position in the part. -/
def combineKey (v : V) : ℕ ×ₗ ℤ := toLex (r (f v), (L (f v)).pos ⟨v, rfl⟩)

theorem pos_transport (v : V) (i : ι) (h : f v = i) :
    (L (f v)).pos ⟨v, rfl⟩ = (L i).pos ⟨v, h⟩ := by
  subst h; rfl

include hr in
theorem combineKey_inj : Function.Injective (combineKey f r L) := by
  intro u v h
  simp only [combineKey, toLex_inj, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have e : f u = f v := hr h1
  rw [pos_transport f L v (f u) e.symm] at h2
  exact congrArg Subtype.val ((L (f u)).inj h2)

open Classical in
/-- Queue of an edge, computed inside its part. -/
noncomputable def combineCol (u v : V) : ℕ :=
  if h : G.Adj u v then ((L (f u)).color (a := ⟨u, rfl⟩) (b := ⟨v, (hf h).symm⟩) h).val else 0

theorem combineCol_eq {u v : V} (h : G.Adj u v) (i : ι) (hu : f u = i) (hv : f v = i) :
    combineCol f hf L u v = ((L i).color (a := ⟨u, hu⟩) (b := ⟨v, hv⟩) h).val := by
  subst hu
  unfold combineCol
  rw [dif_pos h]

theorem combineCol_symm (u v : V) : combineCol f hf L v u = combineCol f hf L u v := by
  by_cases h : G.Adj u v
  · rw [combineCol_eq f hf L h.symm (f u) (hf h).symm rfl, combineCol_eq f hf L h (f u) rfl (hf h).symm]
    exact congrArg Fin.val ((L (f u)).symm (a := ⟨u, rfl⟩) (b := ⟨v, (hf h).symm⟩) h).symm
  · unfold combineCol
    rw [dif_neg h, dif_neg (fun h' => h h'.symm)]

theorem combineCol_lt {u v : V} (h : G.Adj u v) : combineCol f hf L u v < k := by
  rw [combineCol_eq f hf L h (f u) rfl (hf h).symm]
  exact Fin.isLt _

/-- The combined order. -/
def combineOrd : LinearOrder V := LinearOrder.lift' (combineKey f r L) (combineKey_inj f r hr L)

/-- Combine the layouts of all parts into a layout of `G`. -/
noncomputable def combine : QueueLayout G k where
  ord := combineOrd f r hr L
  queue u v e := ⟨combineCol f hf L u v, combineCol_lt f hf L e⟩
  queue_symm u v e := Fin.ext (combineCol_symm f hf L u v)
  no_nest a b c d e g n eq := by
    obtain ⟨n1, n2, n3⟩ := n
    change combineKey f r L a < combineKey f r L c at n1
    change combineKey f r L c < combineKey f r L d at n2
    change combineKey f r L d < combineKey f r L b at n3
    simp only [combineKey, Prod.Lex.lt_iff] at n1 n2 n3
    have fab := hf e
    have fcd := hf g
    simp only [ofLex_toLex] at n1 n2 n3
    have ac : f a = f c := by
      apply hr
      have := congrArg r fab; have := congrArg r fcd
      rcases n1 with h|⟨h,_⟩ <;> rcases n2 with h'|⟨h',_⟩ <;> rcases n3 with h''|⟨h'',_⟩ <;> omega
    have eq' := congrArg Fin.val eq
    simp only at eq'
    rw [combineCol_eq f hf L e (f a) rfl fab.symm,
      combineCol_eq f hf L g (f a) ac.symm (fcd.symm.trans ac.symm)] at eq'
    apply (L (f a)).valid (a := ⟨a, rfl⟩) (b := ⟨b, fab.symm⟩) (c := ⟨c, ac.symm⟩)
      (d := ⟨d, fcd.symm.trans ac.symm⟩) e g _ (Fin.ext eq')
    left
    have tb := pos_transport f L b (f a) fab.symm
    have tc := pos_transport f L c (f a) ac.symm
    have td := pos_transport f L d (f a) (fcd.symm.trans ac.symm)
    rw [tc] at n1 n2; rw [td] at n2 n3; rw [tb] at n3
    refine ⟨?_, ?_, ?_⟩
    · rcases n1 with h|⟨_,h⟩
      · rw [ac] at h; omega
      · exact h
    · rcases n2 with h|⟨_,h⟩
      · rw [fcd] at h; omega
      · exact h
    · rcases n3 with h|⟨_,h⟩
      · rw [← fcd, ← ac, fab] at h; omega
      · exact h

end

end Q33
