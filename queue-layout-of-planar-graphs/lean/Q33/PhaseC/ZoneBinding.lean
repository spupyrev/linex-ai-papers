import Q33.PhaseC.DigonOrder

/-!
# Reading the owner rule on the boundary of a face

For a contact with the next level, membership in a digon on the upper
side agrees exactly with the test used in `ownerOf`. The boundary of the
digon may be separated from the component root by further subdivisions.
-/
namespace Q33.PhaseC.Setup
open SimpleGraph Classical P3T
variable {V : Type} [Fintype V] {G : SimpleGraph V} (S : Setup V G)

theorem addr_ne {D : DTree G} {x y : E3} (ne : x ≠ y) :
    ∀ v, S.AtAddr D x v → ¬ S.AtAddr D y v :=
  fun _ a b => ne (atE_unique S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 a b).2

omit [Fintype V] in
theorem beside_flip {F : DTree G} {X Y : V → Prop} {e : G.Dart}
    (nx : ¬ X e.snd) (ny : ¬ Y e.snd) : Beside F X Y e ↔ Beside F Y X e := by
  unfold Beside
  rw [or_iff_right nx,or_iff_right ny]
  constructor <;> rintro ⟨z,sub,pair,hz⟩ <;> exact ⟨z,sub,pair.flip,hz⟩

variable {D : DTree G} {p : List (Fin 3)} {l r : E3} {i k j : Fin 3}
    {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
    (h : SlotRel S.R S.hr0 S.hpar S.L S.t₀ D (.node s P d ch) p l r i k)
    (hrs : ¬ Interior s S.o.fst)
    (face : ctype S.L (minLev S.L (.node s P d ch)) (ch j) = 3)
include h hrs face

theorem face_corners {x y : E3} (ne : x ≠ y) :
    S.Corners (ch j) (S.AtAddr D x) (S.AtAddr D y) := by
  obtain ⟨hs,hr,lev⟩ := S.face_root (FaceRel.mid h rfl hrs j face)
  have mn : minLev S.L (.node s P d ch) = minLev S.L D :=
    slot_min S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 h
  refine ⟨hs,hr,S.addr_ne ne,?_⟩
  intro v a
  rw [lev,mn]
  exact a.elim (fun av => S.X_lev av rfl) (fun av => S.X_lev av rfl)

omit hrs face in
theorem kind_inj : Function.Injective (fun a => ctype S.L (minLev S.L (.node s P d ch)) (ch a)) := by
  obtain ⟨b,h0,hb⟩ := S.slot_blocks h rfl
  intro a z
  rcases fin3_cases a b with ha|ha|ha <;> rcases fin3_cases z b with hz|hz|hz <;>
    rw [ha,hz] <;> try exact fun _ => rfl
  all_goals rcases hb with ⟨x,y⟩|⟨x,y⟩ <;> simp only [h0,x,y] <;> intro bad <;> exact absurd bad (by decide)

omit hrs in
theorem face_contains {Z : DTree G} (hz : InFace S.R S.hr0 S.hpar S.L S.t₀ D (.node s P d ch) p l r Z) :
    (ch j).Sub Z := by
  obtain ⟨A,ha,sub,_⟩ := hz
  obtain ⟨_,_,s',P',d',ch',j',_,eq,_,kind,sa⟩ := S.face_top ha
  cases eq
  have jj : j = j' := S.kind_inj h (face.trans kind.symm)
  rw [jj]; exact sa.trans sub

theorem zone_iff {m : E3} (ne : m ≠ .inr p) {e : G.Dart} {c : DTree G} {hc : S.IsRoot c}
    (eq : (S.vtx e.snd).1 = some ⟨c,hc⟩) (gt : minLev S.L (.node s P d ch) + 1 < S.L e.snd) :
    S.Zone D (.node s P d ch) p l r m c ↔
      Beside (ch j) (S.AtAddr D m) (S.AtAddr D (.inr p)) e := by
  have rel := FaceRel.mid h rfl hrs j face
  have H := S.face_corners h hrs face ne
  have lev := (S.face_root rel).2.2
  have test (Z : DTree G) (sub : (ch j).Sub Z) (dig : Digon (S.AtAddr D m) (S.AtAddr D (.inr p)) Z) :
      RootT S.L Z ∧ minLev S.L Z = minLev S.L (.node s P d ch) + 1 ∧ (Z.reg e = 1 ↔ Z.Sub c) := by
    obtain ⟨root,level⟩ := H.digon_level sub dig
    have a := level.trans lev
    exact ⟨root,a,S.root_dart (H.sub.trans sub) root eq (a.trans_lt gt)⟩
  constructor
  · rintro ⟨Z,fz,_,zc,all',a,b⟩
    have sub := S.face_contains h face fz
    have dig : Digon (S.AtAddr D m) (S.AtAddr D (.inr p)) Z := ⟨all',a,b⟩
    exact .inr ⟨Z,sub,dig,(test Z sub dig).2.2.mpr zc⟩
  · rintro (y|⟨Z,sub,dig,ze⟩)
    · exact (gt.ne (lev.symm.trans (H.level _ (.inr y)).symm)).elim
    obtain ⟨hr,hl,mem⟩ := test Z sub dig
    exact ⟨Z,⟨_,rel,sub,hl⟩,hr,mem.mp ze,dig⟩

omit h hrs face in
theorem owner_base {N c : DTree G} (pf : InFace S.R S.hr0 S.hpar S.L S.t₀ D N p l r c) :
    (S.ownerOf c D N p l r).1.1 =
      if S.tracks D l < S.tracks D r ∧ S.Zone D N p l r r c then
        if S.tracks D l + 2 = S.tracks D r then .inr p else r
      else if S.tracks D r < S.tracks D l ∧ S.Zone D N p l r l c then
        if S.tracks D r + 2 = S.tracks D l then .inr p else l
      else if S.tracks D l ≤ S.tracks D r then l else r := by
  obtain ⟨_,hf,_⟩ := id pf
  obtain ⟨_,_,rel,_⟩ := faceRel_slot hf
  have span := (slot_ends S.R S.hr0 S.hpar rel).1
  unfold Bs Sp at span
  unfold ownerOf tracks
  split_ifs with a b g d' <;> first
    | (rw [S.slot_bottom pf]; split <;> first | rfl | omega)
    | (simp only [acrossR,acrossL,mF,sortFace,apex]; split_ifs <;>
        first | omega | simp [frame])

end Q33.PhaseC.Setup
