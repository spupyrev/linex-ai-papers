import Q33.PhaseC.SlotLevel

/-!
# Reducing interval separation to binding edges (`lem:multi-p3t`)

Within a single block the only remaining comparisons involve an edge
to the next level. A dart outside the child region cannot give an
inversion, even when a path at the centre is empty.
-/
namespace Q33.PhaseC.Setup.Creator
open SimpleGraph Classical P3T PhaseB
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Setup V G} {u : S.T} (N : S.Creator u)
    {c : DTree G} {p : List (Fin 3)} {l r : E3} {i k b j : Fin 3}

/-- The comparisons that involve at least one binding edge. -/
structure BindingOrder (c : DTree G) (l r : E3) : Prop where
  left : ∀ j, N.kind j = 0 → ∀ t m : G.Dart, S.tri t.fst = u → S.tri m.fst = u →
    (N.ch j).reg t = 1 → (N.ch j).reg m = 1 → S.IsT t.fst t.snd → S.IsM m.fst m.snd →
    (S.tlev u < S.L t.snd ∨ S.tlev u < S.L m.snd) → ¬ N.raw t < N.raw m
  right : ∀ j, N.kind j = 2 → ∀ t m : G.Dart, S.tri t.fst = u → S.tri m.fst = u →
    (N.ch j).reg t = 1 → (N.ch j).reg m = 1 → S.IsT t.fst t.snd → S.IsM m.fst m.snd →
    (S.tlev u < S.L t.snd ∨ S.tlev u < S.L m.snd) → ¬ N.raw m < N.raw t
  face : ∀ j, N.kind j = 3 → ∀ t : G.Dart, S.tri t.fst = u → (N.ch j).reg t = 1 →
    S.IsT t.fst t.snd → (S.tlev u < S.L t.snd → S.tracks c r + 2 = S.tracks c l ∨
      S.tracks c l + 2 = S.tracks c r) ∧
    ∀ m : G.Dart, S.tri m.fst = u → (N.ch j).reg m = 1 → S.IsM m.fst m.snd →
      (S.tlev u < S.L t.snd ∨ S.tlev u < S.L m.snd) →
      (S.tracks c r + 2 = S.tracks c l → ¬ N.raw t < N.raw m) ∧
      (S.tracks c l + 2 = S.tracks c r → ¬ N.raw m < N.raw t)

theorem active_cases {e : G.Dart} (a : Active S u e) :
    Neighbor S u e ∨ S.tlev u < S.L e.snd := by
  have le : S.tlev u = S.L e.fst := by rw [← a.1,S.tlev_tri]
  rcases a.2 with (⟨n,l,-⟩|⟨l,-⟩)|(⟨n,l,-⟩|⟨l,-⟩)
  · exact .inl ⟨a.1,n.symm.trans_eq a.1,l.trans le.symm⟩
  · right; omega
  · exact .inl ⟨a.1,n.symm.trans_eq a.1,l.trans le.symm⟩
  · right; omega

theorem active_ne {e : G.Dart} (a : Active S u e) : S.tri e.snd ≠ u := by
  rcases active_cases a with b|l
  · exact b.2.1
  · exact fun eq => l.ne (by rw [← S.tlev_tri,eq])

theorem before_mem {e f : G.Dart} (a : Active S u e) (tf : S.tri f.fst = u)
    (be : N.block e = j) (bf : N.block f = j) (mf : (N.ch j).reg f = 1) (lt : N.raw e < N.raw f) :
    (N.ch j).reg e = 1 :=
  (N.before_inside a.1 (active_ne a) be (S.onC_block N.sub N.hrs j mf ((N.vertices _).mpr tf))
    (N.block_order a.1 tf be bf lt)).2

theorem active_lt {t m : G.Dart} (tt : S.tri t.fst = u) (tm : S.tri m.fst = u)
    (ht : S.IsT t.fst t.snd) (hm : S.IsM m.fst m.snd) :
    N.raw t < N.raw m ∨ N.raw m < N.raw t := by
  apply lt_or_gt_of_ne
  intro eq
  have e := S.wkey_inj N.sub N.hrs ((N.vertices _).mpr tt) ((N.vertices _).mpr tm) eq
  subst m; exact S.not_TM ht hm

variable (h : SlotRel S.R S.hr0 S.hpar S.L S.t₀ c N.node p l r i k)
    (cy : N.Cycle b)
include h cy

theorem level_separated {t m : G.Dart} (at' : Neighbor S u t) (am : Neighbor S u m)
    (bt : N.block t = j) (_bm : N.block m = j)
    (mt : (N.ch j).reg t = 1) (mm : (N.ch j).reg m = 1)
    (ht : S.IsT t.fst t.snd) (hm : S.IsM m.fst m.snd) :
    (N.kind j = 0 → ¬ N.raw t < N.raw m) ∧ (N.kind j = 2 → ¬ N.raw m < N.raw t) := by
  have tx := N.slot_address h at'.1
  have mx := N.slot_address h am.1
  have hc := S.atE_root tx
  obtain ⟨_,pv⟩ := (N.vertices _).mpr at'.1
  have tA := (slot_neighbor at' tx).1
  have mA := (slot_neighbor am mx).1
  have he : S.tracks c (.inr p) = apex (S.tracks c l) (S.tracks c r) := S.slot_apex_hgt h rfl N.hrs
  have lo : S.tracks c (Addr S m) < S.tracks c (.inr p) := by rw [he]; exact N.nbr_side h am .mb hm
  have hi : S.tracks c (.inr p) < S.tracks c (Addr S t) := by rw [he]; exact N.nbr_side h at' .t ht
  have mx' := S.tri_eq (am.1.trans at'.1.symm)
  have nm := S.tri_ne (am.2.1.trans_eq at'.1.symm)
  have nt := S.tri_ne (at'.2.1.trans_eq at'.1.symm)
  have diff : S.own t.snd ≠ S.own m.snd := fun eq =>
    (lt_trans lo hi).ne ((congrArg (S.tracks c) ((S.atE_X mA tA).mpr eq)).symm)
  have lm : S.L m.snd = S.L t.fst := by rw [am.2.2,← at'.1,S.tlev_tri]
  have out := slot_ends_out S.R S.hr0 S.hpar h
  constructor
  · intro hj lt
    have rel := N.left_block h cy hj at'.1 bt
    have nl : l ≠ .inr p := by simpa using out.1 []
    exact lt_asymm hi (S.lower_first N.sub N.hrs pv hc tx j rel rfl nl mt mm rfl mx'
      (neighbor_level at') lm nt nm diff lt tA mA lo)
  · intro hj lt
    have rel := N.right_block h cy hj at'.1 bt
    have nr : r ≠ .inr p := by simpa using out.2 []
    exact lt_asymm hi (S.lower_last N.sub N.hrs pv hc tx j rel rfl nr.symm mm mt mx' rfl
      lm (neighbor_level at') nm nt diff.symm lt mA tA lo)

theorem left_separated (o : N.BindingOrder c l r) (hj : N.kind j = 0) : N.Pivot j := by
  intro m t tm tt bm bt hm ht
  apply (N.active_lt tt tm ht hm).resolve_left
  intro lt
  have a : Active S u t := ⟨tt,.inl ht⟩
  have d : Active S u m := ⟨tm,.inr hm⟩
  have mm : (N.ch j).reg m = 1 := by
    rcases active_cases d with am|high
    · exact N.neighbor_in am bm (.inl hj)
    · rw [← bm]; exact N.binding_mem tm high
  have mt := N.before_mem a tm bt bm mm lt
  by_cases high : S.tlev u < S.L t.snd ∨ S.tlev u < S.L m.snd
  · exact o.left _ hj _ _ tt tm mt mm ht hm high lt
  exact (N.level_separated h cy ((active_cases a).resolve_right (fun z => high (.inl z)))
    ((active_cases d).resolve_right (fun z => high (.inr z))) bt bm mt mm ht hm).1 hj lt

theorem right_separated (o : N.BindingOrder c l r) (hj : N.kind j = 2) {t m : G.Dart}
    (tt : S.tri t.fst = u) (tm : S.tri m.fst = u) (bt : N.block t = j) (bm : N.block m = j)
    (ht : S.IsT t.fst t.snd) (hm : S.IsM m.fst m.snd) : N.raw t < N.raw m := by
  apply (N.active_lt tt tm ht hm).resolve_right
  intro lt
  have a : Active S u t := ⟨tt,.inl ht⟩
  have d : Active S u m := ⟨tm,.inr hm⟩
  have mt : (N.ch j).reg t = 1 := by
    rcases active_cases a with at'|high
    · by_contra out
      have rel := N.right_block h cy hj tt bt
      have eq : Addr S t = r := (N.slot_exit rel at' bt (.inr (.inr rfl)) out).1
      have hi : apex (S.tracks c l) (S.tracks c r) < S.tracks c (Addr S t) := N.nbr_side h at' .t ht
      rw [eq] at hi
      exact N.right_upper h cy hj (by unfold apex at hi; split_ifs at hi <;> omega) tm bm hm
    · rw [← bt]; exact N.binding_mem tt high
  have mm := N.before_mem d tt bm bt mt lt
  by_cases high : S.tlev u < S.L t.snd ∨ S.tlev u < S.L m.snd
  · exact o.right _ hj _ _ tt tm mt mm ht hm high lt
  exact (N.level_separated h cy ((active_cases a).resolve_right (fun z => high (.inl z)))
    ((active_cases d).resolve_right (fun z => high (.inr z))) bt bm mt mm ht hm).2 hj lt

end Q33.PhaseC.Setup.Creator
