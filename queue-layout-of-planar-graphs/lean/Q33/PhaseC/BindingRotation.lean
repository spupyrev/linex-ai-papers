import Q33.PhaseC.SlotSeparation

/-!
# Rotation at a slot vertex given the binding comparisons

This completes the level-edge part of `lem:multi-p3t` and isolates the
remaining claims about edges to child components.
-/
namespace Q33.PhaseC
open SimpleGraph Classical P3T PhaseB
variable {V : Type} [Fintype V] {G : SimpleGraph V}
namespace Setup.Creator
variable {S : Setup V G} {u : S.T} (N : S.Creator u)
    {c : DTree G} {p : List (Fin 3)} {l r : E3} {i k j : Fin 3}
    (h : SlotRel S.R S.hr0 S.hpar S.L S.t₀ c N.node p l r i k) (face : N.kind j = 3)
include h face

theorem face_upper (o : N.BindingOrder c l r) {t : G.Dart}
    (tt : S.tri t.fst = u) (bt : N.block t = j) (ht : S.IsT t.fst t.snd) :
    S.tracks c r + 2 = S.tracks c l ∨ S.tracks c l + 2 = S.tracks c r := by
  rcases active_cases (e := t) ⟨tt,.inl ht⟩ with a|high
  · have hi : apex (S.tracks c l) (S.tracks c r) < S.tracks c (Addr S t) := N.nbr_side h a .t ht
    have ends : Addr S t = l ∨ Addr S t = r := N.face_neighbor h face a bt
    rcases ends with eq|eq <;> rw [eq] at hi <;> unfold apex at hi <;> split_ifs at hi <;> omega
  · exact (o.face j face t tt (by rw [← bt]; exact N.binding_mem tt high) ht).1 high

theorem face_exit {e : G.Dart} (a : Active S u e) (be : N.block e = j) (out : (N.ch j).reg e ≠ 1) :
    Neighbor S u e ∧ Addr S e = l := by
  have nb := (active_cases a).resolve_right (fun high => out (by rw [← be]; exact N.binding_mem a.1 high))
  refine ⟨nb,?_⟩
  by_cases eq : l = r
  · exact (N.face_neighbor h face nb be).elim id (fun g => g.trans eq.symm)
  obtain ⟨z,hz,ez,-⟩ := N.central_end a.1 nb.2.1 be out
  unfold Addr; rw [ez]; exact N.face_left h face eq z hz

theorem face_separated (o : N.BindingOrder c l r) {t m : G.Dart}
    (tt : S.tri t.fst = u) (tm : S.tri m.fst = u) (bt : N.block t = j) (bm : N.block m = j)
    (ht : S.IsT t.fst t.snd) (hm : S.IsM m.fst m.snd) :
    (S.tracks c r + 2 = S.tracks c l → N.raw m < N.raw t) ∧
    (S.tracks c l + 2 = S.tracks c r → N.raw t < N.raw m) := by
  have a : Active S u t := ⟨tt,.inl ht⟩
  have d : Active S u m := ⟨tm,.inr hm⟩
  have hi : Neighbor S u t → apex (S.tracks c l) (S.tracks c r) < S.tracks c (Addr S t) :=
    fun z => N.nbr_side h z .t ht
  have lo : Neighbor S u m → S.tracks c (Addr S m) < apex (S.tracks c l) (S.tracks c r) :=
    fun z => N.nbr_side h z .mb hm
  have diff (x : Neighbor S u t) (y : Neighbor S u m) : S.tri t.snd ≠ S.tri m.snd := by
    intro eq
    have q : Addr S t = Addr S m := congrArg Prod.snd (S.vtx_tri (S.tri_eq eq))
    exact (lt_trans (lo y) (hi x)).ne (congrArg (S.tracks c) q.symm)
  constructor
  · intro high
    apply (N.active_lt tt tm ht hm).resolve_left
    intro lt
    have low : S.tracks c (Addr S m) < S.tracks c l → Addr S m ≠ l :=
      fun g e => g.ne (congrArg _ e)
    have avoid (y : Neighbor S u m) : Addr S m ≠ l := by
      apply low; have g := lo y; unfold apex at g; split_ifs at g <;> omega
    have mm : (N.ch j).reg m = 1 := by
      by_contra out
      obtain ⟨y,eq⟩ := N.face_exit h face d bm out
      exact avoid y eq
    have mt := N.before_mem a tm bt bm mm lt
    by_cases later : S.tlev u < S.L t.snd ∨ S.tlev u < S.L m.snd
    · exact ((o.face j face t tt mt ht).2 m tm mm hm later).1 high lt
    have x := (active_cases a).resolve_right (fun g => later (.inl g))
    have y := (active_cases d).resolve_right (fun g => later (.inr g))
    exact avoid y (N.face_order h face x y bt bm (diff x y) lt).2
  · intro high
    apply (N.active_lt tt tm ht hm).resolve_right
    intro lt
    have avoid (x : Neighbor S u t) : Addr S t ≠ l := by
      intro eq
      have g := hi x; rw [eq] at g; have := apex_lt_left g; omega
    have mt : (N.ch j).reg t = 1 := by
      by_contra out
      obtain ⟨x,eq⟩ := N.face_exit h face a bt out
      exact avoid x eq
    have mm := N.before_mem d tt bm bt mt lt
    by_cases later : S.tlev u < S.L t.snd ∨ S.tlev u < S.L m.snd
    · exact ((o.face j face t tt mt ht).2 m tm mm hm later).2 high lt
    have x := (active_cases a).resolve_right (fun g => later (.inl g))
    have y := (active_cases d).resolve_right (fun g => later (.inr g))
    exact avoid x (N.face_order h face y x bm bt (diff x y).symm lt).2

omit face in
theorem pattern_of_binding (o : N.BindingOrder c l r) : N.Pattern (N.startBlock c l r) := by
  obtain ⟨b,cy,shape⟩ := N.cycle_cases h
  rw [N.start_eq cy shape]
  split
  next high =>
    obtain ⟨r1,f2⟩ := shape.resolve_right (by rintro ⟨rfl,-⟩; omega)
    refine ⟨fun m t tm tt bm bt hm ht => (N.face_separated h f2 o tt tm bt bm ht hm).1 high,
      ?_,.inl ?_⟩
    · intro t m tt tm nt bm ht hm
      rcases fin3_cases (N.block t) b with eq|eq|eq
      · exact (N.left_upper h cy cy.1 high tm (bm.trans eq) hm).elim
      · exact N.right_separated h cy o r1 tt tm eq (bm.trans eq) ht hm
      · exact (nt eq).elim
    · intro e te be
      rw [show b+2+1 = b from (by decide : ∀ a : Fin 3, a+2+1 = a) b] at be
      exact N.left_upper h cy cy.1 high te be
  next low =>
    refine ⟨N.left_separated h cy o cy.1,?_,?_⟩
    · intro t m tt tm nt bm ht hm
      rcases fin3_cases (N.block t) b with eq|eq|eq
      · exact (nt eq).elim
      · rcases shape with ⟨r1,-⟩|⟨-,t1,-⟩
        · exact N.right_separated h cy o r1 tt tm eq (bm.trans eq) ht hm
        · exact (N.top_upper h cy t1 tm (bm.trans eq) hm).elim
      · rcases shape with ⟨-,f2⟩|⟨-,-,r2⟩
        · exact (N.face_separated h f2 o tt tm eq (bm.trans eq) ht hm).2
            ((N.face_upper h f2 o tt eq ht).resolve_left low)
        · exact N.right_separated h cy o r2 tt tm eq (bm.trans eq) ht hm
    · rcases shape with ⟨r1,f2⟩|⟨-,t1,-⟩
      · by_cases high : S.tracks c l + 2 = S.tracks c r
        · exact .inl fun _ te be => N.right_upper h cy r1 high te be
        · exact .inr fun _ te be ht => high ((N.face_upper h f2 o te be ht).resolve_left low)
      · exact .inl fun _ te be => N.top_upper h cy t1 te be

end Setup.Creator
end Q33.PhaseC
