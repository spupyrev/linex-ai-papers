import Q33.PhaseC.SlotItems

/-!
# The higher end and the track order of a slot

Only the higher end needs to be on its designated side of the subtree
in the global in-order. The other end can come from a pendant slot.
-/
namespace Q33.PhaseC.Setup
open SimpleGraph Classical P3T PhaseB
variable {V : Type} [Fintype V] {G : SimpleGraph V} (S : Setup V G)

theorem higher_end {c B : DTree G} {p : List (Fin 3)} {l r : E3} {i k : Fin 3}
    (h : SlotRel S.R S.hr0 S.hpar S.L S.t₀ c B p l r i k) :
    (S.tracks c r < S.tracks c l → ∀ q, bef3 l (.inr (p ++ q))) ∧
    (S.tracks c l < S.tracks c r → ∀ q, bef3 (.inr (p ++ q)) r) := by
  induction h with
  | root => simp
  | @left c B p l r i k s P d ch h hb hrs ih =>
    have ht := S.slot_apex_hgt h hb hrs
    split_ifs
    all_goals first
      | exact ⟨fun h' => (lt_irrefl _ h').elim, fun h' => (lt_irrefl _ h').elim⟩
      | constructor
        · intro low q
          unfold tracks at low; rw [ht] at low
          rw [List.append_assoc]; exact ih.1 (apex_lt_left low) _
        · intro _ q
          rw [List.append_assoc]; exact in3_left _ _
  | @right c B p l r i k s P d ch h hb hrs ih =>
    have ht := S.slot_apex_hgt h hb hrs
    split_ifs
    all_goals first
      | exact ⟨fun h' => (lt_irrefl _ h').elim, fun h' => (lt_irrefl _ h').elim⟩
      | constructor
        · intro _ q
          rw [List.append_assoc]; exact in3_right _ _
        · intro low q
          unfold tracks at low; rw [ht] at low
          rw [List.append_assoc]; exact ih.2 (apex_lt_right low) _
  | top => simp

namespace Creator
variable {S} {u : S.T} (N : S.Creator u)

theorem neighbor_level {e : G.Dart} (a : Neighbor S u e) : S.L e.snd = S.L e.fst := by
  rw [a.2.2, ← a.1, S.tlev_tri]

theorem neighbor_track {e : G.Dart} (a : Neighbor S u e) :
    Sp (S.hx (S.tv u)) (S.hx (S.vtx e.snd)) := by
  have sp := S.level_span e.adj (a.1.trans_ne a.2.1.symm) (neighbor_level a)
  rwa [← S.tv_tri e.fst, a.1] at sp

theorem neighbor_sign {e : G.Dart} (a : Neighbor S u e) (X : Side) :
    Mark S X e ↔ (match X with
      | .t => S.hx (S.tv u) < S.hx (S.vtx e.snd)
      | .mb => S.hx (S.vtx e.snd) < S.hx (S.tv u)) := by
  have h := neighbor_level a
  have n := a.1.trans_ne a.2.1.symm
  have l := S.level_pos e.adj n h
  have r := S.level_pos e.adj.symm n.symm h.symm
  rw [← S.tv_tri e.fst, a.1] at l r
  cases X <;> simp only [Mark, IsT, IsM, a.1, ne_eq, Ne.symm a.2.1, not_false_eq_true, h, show ¬ S.L e.fst = S.L e.fst + 1 by omega, true_and, false_and,
    or_false, l, r]

theorem mark_first {e f : G.Dart} (p : N.Pattern j)
    (a : Neighbor S u e) (b : Neighbor S u f) {X : Side}
    (m : Mark S X f) (r : N.Reads j X e f) : Mark S X e := by
  have asymm : ∀ x y, N.Rotated j x y → ¬ N.Rotated j y x := by
    rintro x y (⟨nx,fy⟩|⟨eq,lt⟩) (⟨ny,fx⟩|⟨eq',gt⟩)
    · exact nx fx
    · exact nx (eq'.mp fy)
    · exact ny (eq.mp fx)
    · exact lt_asymm lt gt
  cases X with
  | t => exact (neighbor_active a).2.resolve_right fun l =>
      asymm _ _ r (N.rotated_TM p b.1 a.1 m l)
  | mb => exact (neighbor_active a).2.resolve_left fun t =>
      asymm _ _ r (N.rotated_TM p a.1 b.1 t m)

theorem equal_span {a b c d : V} {ab : G.Adj a b} {cd : G.Adj c d}
    (e : Neighbor S u ⟨(a,b),ab⟩) (f : Neighbor S u ⟨(c,d),cd⟩)
    (cl : S.tcls u (S.tri d) = S.tcls u (S.tri b))
    {X : Side} (me : Mark S X ⟨(a,b),ab⟩) (mf : Mark S X ⟨(c,d),cd⟩) :
    S.hx (S.vtx b) = S.hx (S.vtx d) := by
  have sp : Sp (S.hx (S.tv u)) (S.hx (S.vtx b)) := neighbor_track e
  have sq : Sp (S.hx (S.tv u)) (S.hx (S.vtx d)) := neighbor_track f
  have lb : S.tlev (S.tri b) = S.tlev u := (S.tlev_tri b).trans e.2.2
  have ld : S.tlev (S.tri d) = S.tlev u := (S.tlev_tri d).trans f.2.2
  rw [tcls, if_pos ld.symm, tcls, if_pos lb.symm, S.tv_tri, S.tv_tri] at cl
  have sign : (S.hx (S.tv u) < S.hx (S.vtx b) ∧ S.hx (S.tv u) < S.hx (S.vtx d)) ∨
      (S.hx (S.vtx b) < S.hx (S.tv u) ∧ S.hx (S.vtx d) < S.hx (S.tv u)) := by
    cases X
    · exact .inl ⟨(neighbor_sign e _).mp me, (neighbor_sign f _).mp mf⟩
    · exact .inr ⟨(neighbor_sign e _).mp me, (neighbor_sign f _).mp mf⟩
  unfold Sp at sp sq
  unfold lcls at cl
  split_ifs at cl <;> first | exact absurd cl (by decide) | omega

/-- A strict comparison of distinct neighbours in each directed interval
suffices. Only equal tracks need to agree with global in-order. -/
theorem level_of_compare {j : Fin 3} (p : N.Pattern j)
    (rel : Side → E3 → E3 → Prop)
    (asym : ∀ X a b, rel X a b → ¬ rel X b a)
    (cmp : ∀ X e f, Neighbor S u e → Neighbor S u f → Mark S X e → Mark S X f →
      S.tri e.snd ≠ S.tri f.snd → N.Reads j X e f →
      rel X (S.vtx e.snd).2 (S.vtx f.snd).2 ∧
      (S.hx (S.vtx e.snd) = S.hx (S.vtx f.snd) → bef3 (S.vtx e.snd).2 (S.vtx f.snd).2)) :
    N.LevelOrder j where
  contig X e f g a b c eq m r t := by
    have mf := N.mark_first p b c m t
    have me := N.mark_first p a b mf r
    by_contra ne
    have lt := (cmp X e f a b me mf (Ne.symm ne) r).1
    have gt := (cmp X f g b c mf m (fun h => ne (h.trans eq)) t).1
    rw [S.vtx_tri (S.tri_eq eq)] at gt
    exact asym _ _ _ lt gt
  sorted X a b c d ab cd e f cl ne m r := by
    have me := N.mark_first p e f m r
    have he := equal_span e f cl me m
    have bf : bef3 (S.vtx b).2 (S.vtx d).2 := (cmp X _ _ e f me m ne r).2 he
    have h₁ := S.comp_edge ab (e.1.trans_ne e.2.1.symm) (by rw [S.tlev_tri, S.tlev_tri]; exact neighbor_level e)
    have h₂ := S.comp_edge cd (f.1.trans_ne f.2.1.symm) (by rw [S.tlev_tri, S.tlev_tri]; exact neighbor_level f)
    have ta : S.tri a = u := e.1
    have tc : S.tri c = u := f.1
    rw [ta] at h₁; rw [tc] at h₂
    have eq := h₁.symm.trans h₂
    rw [← S.tv_tri, ← S.tv_tri] at he bf
    unfold hx at he
    rw [← eq] at he
    exact S.pos_lt (.inr ⟨eq, .inr ⟨he, bf⟩⟩)

end Creator
end Q33.PhaseC.Setup
