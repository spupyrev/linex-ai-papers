import Q33.PhaseC.Contacts

/-!
# Ordering child components by first edges (`sec:new-assignment`)

Take the least key at the bottom and the greatest key at the other two
corners, using the cut walk at the parent endpoint of each edge. Comparisons
of these actual first edges determine a single breadth-first order.
-/

namespace Q33.PhaseC.Setup
open SimpleGraph Classical P3T PhaseB
variable {V : Type} [Fintype V] {G : SimpleGraph V} (S : Setup V G)

/-- Binding incidences of a child at one corner. -/
def Contact (i : Fin 3) (k : S.K) (a b : V) : Prop :=
  G.Adj a b ∧ 0 < S.L a ∧ S.L b = S.L a + 1 ∧ (S.vtx b).1 = k ∧
    (S.tcls (S.tri a) (S.tri b)).val = 2 + i.val

theorem contact_corner {i : Fin 3} {k : S.K} {a b : V} (h : S.Contact i k a b) :
    ∃ f, S.cpar k = some ((S.vtx a).1, f) ∧ (S.vtx a).2 = corner3 f.1 i := by
  obtain ⟨e, -, l, rfl, hi⟩ := h
  have ne := S.bind_ne l
  obtain ⟨p, f, hp, hr⟩ := S.bind_model e ne l
  obtain ⟨ha, -⟩ := S.role_spec hp hr
  rw [S.tcls_bind ne l] at hi
  have eq : S.role (S.vtx a) (S.vtx b).1 = i := Fin.ext (Nat.add_left_cancel hi)
  rw [eq] at ha
  exact ⟨f, by rw [ha, hp], congrArg Prod.snd ha⟩

theorem contact_tri {i : Fin 3} {k : S.K} {a b c d : V}
    (h : S.Contact i k a b) (h' : S.Contact i k c d) : S.tri c = S.tri a := by
  obtain ⟨f, hp, ea⟩ := S.contact_corner h
  obtain ⟨g, hq, ec⟩ := S.contact_corner h'
  rw [hp] at hq
  simp only [Option.some.injEq, Prod.mk.injEq] at hq
  rw [← hq.2] at ec
  exact Subtype.ext (S.vtx_inj (Prod.ext hq.1.symm (ec.trans ea.symm)))

variable {κ : Type} [LinearOrder κ] (key : V → V → κ)

/-- Traverse clockwise at the bottom, counterclockwise elsewhere. -/
noncomputable def stepIndex (i : Fin 3) (a b : V) : ℕ :=
  if i = 0 then rk (Finset.univ.image fun x : V × V => key x.1 x.2) (key a b)
  else rk (Finset.univ.image fun x : V × V => OrderDual.toDual (key x.1 x.2))
    (OrderDual.toDual (key a b))

theorem stepIndex_lt {i : Fin 3} {a b c d : V} :
    stepIndex key i a b < stepIndex key i c d ↔
      if i = 0 then key a b < key c d else key c d < key a b := by
  unfold stepIndex
  split_ifs
  · exact rk_lt_iff (Finset.mem_image.mpr ⟨(a,b), Finset.mem_univ _, rfl⟩)
      (Finset.mem_image.mpr ⟨(c,d), Finset.mem_univ _, rfl⟩)
  · exact rk_lt_iff (Finset.mem_image.mpr ⟨(a,b), Finset.mem_univ _, rfl⟩)
      (Finset.mem_image.mpr ⟨(c,d), Finset.mem_univ _, rfl⟩)

/-- The first edge of a child at a corner. -/
def First (i : Fin 3) (k : S.K) (a b : V) : Prop :=
  S.Contact i k a b ∧ ∀ c d, S.Contact i k c d → stepIndex key i a b ≤ stepIndex key i c d

def Before (i : Fin 3) (x y : S.K) : Prop :=
  ∃ a b c d, S.First key i x a b ∧ S.First key i y c d ∧ stepIndex key i a b < stepIndex key i c d

theorem exists_first {i : Fin 3} {k : S.K} (h : S.Hit i k) : ∃ a b, S.First key i k a b := by
  have ex : ∃ n, ∃ a b, S.Contact i k a b ∧ stepIndex key i a b = n := by
    obtain ⟨a, b, e⟩ := h
    exact ⟨_, a, b, e, rfl⟩
  obtain ⟨a, b, e, eq⟩ := Nat.find_spec ex
  exact ⟨a, b, e, fun c d hcd => eq ▸ Nat.find_min' ex ⟨c, d, hcd, rfl⟩⟩

noncomputable def firstIndex (i : Fin 3) (k : S.K) : ℕ :=
  if h : ∃ a b, S.First key i k a b then
    stepIndex key i (Classical.choose h) (Classical.choose (Classical.choose_spec h)) else 0

theorem firstIndex_eq {i : Fin 3} {k : S.K} {a b : V} (h : S.First key i k a b) :
    S.firstIndex key i k = stepIndex key i a b := by
  have hx : ∃ a b, S.First key i k a b := ⟨a, b, h⟩
  rw [firstIndex, dif_pos hx]
  have h' := Classical.choose_spec (Classical.choose_spec hx)
  exact le_antisymm (h'.2 _ _ h.1) (h.2 _ _ h'.1)

theorem before_iff {i : Fin 3} {x y : S.K} (hx : S.Hit i x) (hy : S.Hit i y) :
    S.Before key i x y ↔ S.firstIndex key i x < S.firstIndex key i y := by
  constructor
  · rintro ⟨a, b, c, d, h, g, lt⟩
    rwa [S.firstIndex_eq key h, S.firstIndex_eq key g]
  · obtain ⟨a, b, h⟩ := S.exists_first key hx
    obtain ⟨c, d, g⟩ := S.exists_first key hy
    rw [S.firstIndex_eq key h, S.firstIndex_eq key g]
    exact fun lt => ⟨a, b, c, d, h, g, lt⟩

/-- The two geometric comparisons at a single parent tripod. Distinct
owners must share the corner where the two edges are read. -/
structure Comparisons : Prop where
  common : ∀ i x y, S.ownerKey x = S.ownerKey y → S.Hit 0 x → S.Hit 0 y →
    S.Before key i x y → S.Before key 0 x y
  distinct : ∀ i x y p f g, S.cpar x = some (p, f) → S.cpar y = some (p, g) →
    corner3 f.1 i = corner3 g.1 i → f.1 ≠ g.1 → S.Before key i x y → faceLt' (tlt (S.compGC p).aug.H) f.1 g.1

theorem reorder_cpar (r : S.K → ℕ) (k : S.K) :
    (S.reorder r).cpar k = S.cpar k := by cases k <;> rfl

theorem reorder_gc (r : S.K → ℕ) (k : S.K) :
    (S.reorder r).compGC k = S.compGC k := by cases k <;> rfl

theorem outer_parent {k : S.K} (hk : S.clev k = 1) :
    S.cpar k = some (none, outerFace) := by
  cases k with
  | none => cases hk
  | some k =>
    simp only [cpar]
    split_ifs with pf
    · obtain ⟨-, -, -, hl⟩ := Classical.choose_spec pf
      simp only [clev] at hk
      omega
    · rfl

theorem contact_level {i : Fin 3} {k : S.K} {a b : V} (h : S.Contact i k a b) :
    1 < S.clev k := by
  obtain ⟨-, pos, l, rfl, -⟩ := h
  rw [← S.vtx_lev, l]
  omega

/-- First edges at a common parent tripod are in global component order.
The order is chosen only once for the entire decomposition. -/
theorem first_order (C : S.Comparisons key) : ∃ r : S.K → ℕ,
    (∀ x y, S.clev x = 1 → S.clev y = 1 → S.tower.rank x < S.tower.rank y →
      (S.reorder r).tower.rank x < (S.reorder r).tower.rank y) ∧
    ∀ i x y a b c d,
    S.First key i x a b → S.First key i y c d → S.tri c = S.tri a →
    stepIndex key i a b < stepIndex key i c d →
    (S.reorder r).tower.rank x < (S.reorder r).tower.rank y := by
  let L : S.Lists := {
    present := S.Hit
    idx := S.firstIndex key
    common := S.hit_common
    agree := fun i x y eq bx by' ix iy lt =>
      (S.before_iff key bx by').mp (C.common i x y eq bx by' ((S.before_iff key ix iy).mpr lt)) }
  obtain ⟨pri, hr⟩ := L.merge
  let r := fun k => if S.clev k = 1 then S.tower.rank k else pri k
  refine ⟨r, ?_, ?_⟩
  · intro x y lx ly lt
    apply S.rank_owner
    · unfold ownerKey
      rw [S.outer_parent lx, S.outer_parent ly]
    · simpa only [r, lx, ly, if_true] using lt
  intro i x y a b c d hx hy same lt
  obtain ⟨f, hp, ea⟩ := S.contact_corner hx.1
  obtain ⟨g, hq, ec⟩ := S.contact_corner hy.1
  rw [S.vtx_tri (S.tri_eq same)] at hq ec
  by_cases eq : f.1 = g.1
  · have sameOwner : S.ownerKey x = S.ownerKey y := by
      unfold ownerKey
      rw [hp, hq]
      exact congrArg (fun t => some ((S.vtx a).1, t)) eq
    apply S.rank_owner r sameOwner
    simp only [r, if_neg (S.contact_level hx.1).ne', if_neg (S.contact_level hy.1).ne']
    apply hr i x y sameOwner ⟨a, b, hx.1⟩ ⟨c, d, hy.1⟩
    change S.firstIndex key i x < S.firstIndex key i y
    rwa [S.firstIndex_eq key hx, S.firstIndex_eq key hy]
  · refine (S.reorder r).tower.rank_bfs x y (S.vtx a).1 (S.vtx a).1 f g
      ((S.reorder_cpar r x).trans hp) ((S.reorder_cpar r y).trans hq) (.inr ⟨rfl, ?_⟩)
    change faceLt' (tlt ((S.reorder r).compGC (S.vtx a).1).aug.H) f.1 g.1
    rw [S.reorder_gc]
    exact C.distinct i x y _ _ _ hp hq (ea.symm.trans ec) eq ⟨a, b, c, d, hx, hy, lt⟩

end Q33.PhaseC.Setup
