import Q33.PhaseC.ApexOrder

/-!
# Incidences at the higher end of a slot (`lem:multi-p3t`)

If the new apex is lower, every face contact is lower. Otherwise the
upper contacts are exactly those on the side shared with the apex.
-/
namespace Q33.PhaseC.Setup
open SimpleGraph Classical P3T
variable {V : Type} [Fintype V] {G : SimpleGraph V} (S : Setup V G)

def HighEnd (D : DTree G) (x : E3) (first : Bool) (l r : E3) : Prop :=
  (first = true ∧ x = l ∧ S.tracks D r < S.tracks D l) ∨
  (first = false ∧ x = r ∧ S.tracks D l < S.tracks D r)

def Live (D : DTree G) (x : E3) (e : G.Dart) : Prop :=
  S.AtAddr D x e.fst ∧ (S.IsT e.fst e.snd ∨ S.IsM e.fst e.snd)

abbrev Upper (e : G.Dart) := S.IsT e.fst e.snd

def OrderedAt (first : Bool) (e f : G.Dart) : Prop :=
  if first then S.Upper f → S.Upper e else S.Upper e → S.Upper f

variable {D : DTree G} {x y l r : E3} {first : Bool} {p : List (Fin 3)} {i k j : Fin 3}

theorem live_level {e : G.Dart} (a : S.Live D x e) (b : S.AtAddr D y e.snd) :
    S.Upper e ↔ S.tracks D x < S.tracks D y := by
  have le := (S.X_lev b rfl).trans (S.X_lev a.1 rfl).symm
  have n : S.tri e.fst ≠ S.tri e.snd := by
    rcases a.2 with (⟨n,-⟩|⟨u,-⟩)|(⟨n,-⟩|⟨u,-⟩) <;> first | exact n | omega
  have eq := S.level_pos e.adj n le
  obtain ⟨_,ea⟩ := S.vtx_atE a.1
  obtain ⟨_,eb⟩ := S.vtx_atE b
  rw [ea,eb] at eq
  unfold Upper IsT
  rw [or_iff_left (fun q => by have := q.1; omega),and_iff_right n,and_iff_right le]
  exact eq

variable {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (h : SlotRel S.R S.hr0 S.hpar S.L S.t₀ D (.node s P d ch) p l r i k)
    (hrs : ¬ Interior s S.o.fst) (face : ctype S.L (minLev S.L (.node s P d ch)) (ch j) = 3)
    (hi : S.HighEnd D x first l r)

include h hi in
theorem high_ne : l ≠ r ∧ x ≠ .inr p := by
  have out := slot_ends_out S.R S.hr0 S.hpar h
  have nl : l ≠ .inr p := by simpa using out.1 []
  have nr : r ≠ .inr p := by simpa using out.2 []
  rcases hi with ⟨_,rfl,a⟩|⟨_,rfl,a⟩ <;> constructor <;> first
    | assumption
    | rintro rfl; exact (lt_irrefl _ a)

include h hrs hi in
theorem end_owner {c : DTree G} (pf : InFace S.R S.hr0 S.hpar S.L S.t₀ D (.node s P d ch) p l r c) :
    (S.ownerOf c D (.node s P d ch) p l r).1.1 = x ↔
      S.tracks D x < S.tracks D (.inr p) ∧ S.Zone D (.node s P d ch) p l r x c := by
  have ne := S.high_ne h hi
  have ht : S.tracks D (.inr p) = apex (S.tracks D l) (S.tracks D r) := S.slot_apex_hgt h rfl hrs
  rw [S.owner_base pf,ht]
  rcases hi with ⟨_,rfl,a⟩|⟨_,rfl,a⟩
  · by_cases z : S.Zone D (.node s P d ch) p x r x c <;>
      simp [z, a, lt_asymm a, not_le.mpr a, ne.1.symm, ne.2.symm, apex]; split_ifs <;> (try simp [ne.2.symm]) <;> omega
  · by_cases z : S.Zone D (.node s P d ch) p l x x c <;>
      simp [z, a, lt_asymm a, a.le, ne.1, ne.2.symm, apex]; split_ifs <;> (try simp [ne.2.symm]) <;> omega

include h hrs face hi
theorem end_beside {e : G.Dart} (a : S.Live D x e) (me : (ch j).reg e = 1) :
    S.Upper e ↔ S.tracks D x < S.tracks D (.inr p) ∧
      Beside (ch j) (S.AtAddr D x) (S.AtAddr D (.inr p)) e := by
  have ne := (S.high_ne h hi).2
  have H := S.face_corners h hrs face ne
  have rel := FaceRel.mid h rfl hrs j face
  have lev := (S.face_root rel).2.2
  have ae := H.level _ (.inl a.1)
  by_cases up : S.L e.snd = S.L e.fst + 1
  · obtain ⟨c,hc,vb,pf,cls⟩ := S.face_binding rel a.1 me (ae.trans lev) up
    rw [← S.zone_iff h hrs face ne vb (by omega),← S.end_owner h hrs hi pf,← cls]
    exact ⟨fun z => (z.resolve_left (fun g => by have := g.2.1; omega)).2, fun z => .inr ⟨up,z⟩⟩
  have le : S.L e.snd = minLev S.L (ch j) := by
    rcases a.2 with (⟨-,q,-⟩|⟨q,-⟩)|(⟨-,q,-⟩|⟨q,-⟩) <;> omega
  have nx : ¬ S.AtAddr D x e.snd := by
    intro b
    have eq : S.tri e.snd = S.tri e.fst := Subtype.ext ((S.atE_X a.1 b).mp rfl)
    rcases a.2 with (⟨n,-⟩|⟨q,-⟩)|(⟨n,-⟩|⟨q,-⟩) <;> first | exact n eq.symm | exact up q
  have side : Beside (ch j) (S.AtAddr D x) (S.AtAddr D (.inr p)) e ↔ S.AtAddr D (.inr p) e.snd :=
    ⟨fun z => H.peer z nx le,Or.inl⟩
  rw [side]
  refine ⟨fun t => ?_, fun z => (S.live_level a z.2).mpr z.1⟩
  have g := good_sub S.R S.hr0 S.hpar S.o S.g H.sub
  have far := far_end S.R (good_inv S.R S.hr0 S.hpar S.o g) (good_D2 S.R S.hr0 S.hpar S.o g)
    (closed_of_good S.R S.hr0 S.hpar S.o g ⟨_,me⟩) me
  have bd := far.resolve_right (fun v => le.symm.not_lt (S.interior_above H.sub (H.lower .refl) v))
  have I := face_inv S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 rel
  rcases (I.2.2 _ bd).2 with b|b|b
  · have lt := (S.live_level a b).mp t
    rcases hi with ⟨_,rfl,_⟩|⟨_,rfl,_⟩ <;> omega
  · have lt := (S.live_level a b).mp t
    rcases hi with ⟨_,rfl,_⟩|⟨_,rfl,_⟩ <;> omega
  · exact ⟨(S.live_level a b).mp t,b⟩

end Q33.PhaseC.Setup
