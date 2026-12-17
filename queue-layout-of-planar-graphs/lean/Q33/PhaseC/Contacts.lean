import Q33.PhaseC.BindingRoles
import Q33.PhaseC.ChildOrder

/-!
# Support of the three corner lists (`sec:new-assignment`)

In a non-outer component, a child appearing at both upper corners must
also appear at the bottom. We use actual incidences to define membership.
A boundary label of a component root gives a contact via `touch_labels`.
-/

namespace Q33.PhaseC.Setup
open SimpleGraph Classical P3T
variable {V : Type} [Fintype V] {G : SimpleGraph V} (S : Setup V G)

/-- A binding edge read at a specified corner of an internal owner. -/
def Hit (i : Fin 3) (k : S.K) : Prop :=
  ∃ a b, G.Adj a b ∧ 0 < S.L a ∧ S.L b = S.L a + 1 ∧ (S.vtx b).1 = k ∧
    (S.tcls (S.tri a) (S.tri b)).val = 2 + i.val

theorem bind_ne {a b : V} (h : S.L b = S.L a + 1) : S.tri a ≠ S.tri b := by
  intro e
  rw [← S.tlev_tri, ← S.tlev_tri, e] at h
  omega

/-- A binding contact is recorded on the boundary at the specified corner. -/
theorem hit_boundary {i : Fin 3} {c : DTree G} {hc : S.IsRoot c} {k : S.K}
    {f : (E3 × E3 × E3) × Bool} (hp : S.cpar (some ⟨c, hc⟩) = some (k, f))
    (h : S.Hit i (some ⟨c, hc⟩)) :
    0 < minLev S.L c ∧ (i ≠ 0 → f.2 = true) ∧
    ∃ a ∈ c.bdry.map (fun e => e.fst), S.vtx a = (k, corner3 f.1 i) := by
  obtain ⟨a, b, hab, hpos, l, eb, eq⟩ := h
  have ne := S.bind_ne l
  rw [S.tcls_bind ne l] at eq
  change 2 + (S.role (S.vtx a) (S.vtx b).1).val = 2 + i.val at eq
  obtain ⟨k', f', hp', hr⟩ := S.bind_model hab ne l
  obtain ⟨ea, gen⟩ := S.role_spec hp' hr
  have ei : S.role (S.vtx a) (S.vtx b).1 = i := Fin.ext (Nat.add_left_cancel eq)
  rw [ei] at ea gen
  rw [eb, hp] at hp'
  cases hp'
  have hb : Interior S.t₀.reg b := by
    by_contra no
    have := S.out_lev no
    omega
  obtain ⟨c', q, -, -, he, ha, la⟩ :=
    bind_edge S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 S.rootT hb hab (S.tri_ne ne) l
  obtain ⟨_, _, _, ev, -, ep⟩ := S.vtx_int hb
  rw [show place S.R S.hr0 S.hpar S.L S.t₀ none b = some (c', q) from he] at ep
  cases ep
  rw [ev] at eb
  simp only [Option.some.injEq, Subtype.mk.injEq] at eb
  subst c'
  exact ⟨hpos.trans_eq la, gen, a, ha, ea⟩

/-- Every label on the component boundary has an actual edge to its root. -/
theorem boundary_edge {c : DTree G} (hc : S.IsRoot c) {x : V}
    (hx : x ∈ c.bdry.map (fun e => e.fst)) :
    ∃ a b, G.Adj a b ∧ S.vtx a = S.vtx x ∧ (S.vtx b).1 = some ⟨c, hc⟩ := by
  obtain ⟨hs, hr, s, P, d, ch, hrs, ec, ht⟩ := id hc
  subst c
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  obtain ⟨j, hj⟩ : ∃ j, e ∈ P j := by
    simp only [DTree.bdry, DTree.seg, List.mem_append] at he
    rcases he with (he|he)|he
    · exact ⟨0, he⟩
    · exact ⟨1, he⟩
    · exact ⟨2, he⟩
  have gs := good_sub S.R S.hr0 S.hpar S.o S.g hs
  have ho := owned_sub S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g
    (segOwned_root S.R S.o _ S.hseg) hs
  obtain ⟨b, a, ⟨i, hi⟩, hba, ea⟩ :=
    touch_labels S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 gs ho hrs ht j hj
  have hat : AtE S.R S.hr0 S.hpar S.L S.t₀ (.node s P d ch) b (.inr []) :=
    .inl ⟨⟨s, P, d, ch, hrs, i, rfl, hi⟩, rfl, hs, fun _ hy => hr _ (List.mem_map_of_mem hy)⟩
  obtain ⟨_, eb⟩ := S.vtx_atE hat
  exact ⟨a, b, hba.symm, S.vtx_tri ea, congrArg Prod.fst eb⟩

theorem hit_bottom {c : DTree G} {hc : S.IsRoot c} {k : S.K} {f : (E3 × E3 × E3) × Bool}
    (hp : S.cpar (some ⟨c, hc⟩) = some (k, f)) (hpos : 0 < minLev S.L c)
    {x : V} (hx : x ∈ c.bdry.map (fun e => e.fst)) (ex : S.vtx x = (k, f.1.1)) :
    S.Hit 0 (some ⟨c, hc⟩) := by
  obtain ⟨a, b, hab, ea, eb⟩ := S.boundary_edge hc hx
  have la : S.L a = minLev S.L c := by rw [S.vtx_lev, ea, ← S.vtx_lev, hc.2.1 _ hx]
  have lb : S.L b = S.L a + 1 := by rw [S.vtx_lev, eb, la]; rfl
  refine ⟨a, b, hab, la.symm ▸ hpos, lb, eb, ?_⟩
  exact (S.bind_two_iff hab (S.bind_ne lb) lb).mpr ⟨k, f, by rw [eb, hp], ea.trans ex⟩

/-- In the original owner, the lower end of the slot is the bottom corner. -/
theorem slot_bottom {c D N : DTree G} {p : List (Fin 3)} {eL eR : E3}
    (h : InFace S.R S.hr0 S.hpar S.L S.t₀ D N p eL eR c) :
    (S.ownerAt D N p eL eR).1.1 =
      if (toGC S.R S.hr0 S.hpar S.L D).aug.H eL ≤ (toGC S.R S.hr0 S.hpar S.L D).aug.H eR
      then eL else eR := by
  obtain ⟨_, hF, -⟩ := h
  obtain ⟨_, _, hs, s, P, d, ch, hN, hrs, hj⟩ := faceRel_slot hF
  obtain ⟨bs, eq⟩ := slot_ends S.R S.hr0 S.hpar hs
  unfold Bs Sp at bs
  subst N
  unfold ownerAt
  by_cases real : ∃ i v, OnPath S.hr0 S.hpar hrs (corner S.R d i) v
  · rw [toGT, dif_pos hrs, if_pos real]
    simp only [GT.ofaces, decide_eq_true hj, if_true, List.singleton_append, List.cons_append]
    simp only [mF, sortFace]
    split_ifs <;> first | rfl | exact (eq (by omega)).symm | omega
  · rw [toGT, dif_pos hrs, if_neg real]
    simp only [GT.ofaces, decide_eq_true hj, if_true, List.singleton_append, List.cons_append,
      mF, sortFace]
    split_ifs <;> first | rfl | omega

/-- A component with two distinct boundary labels touches its owner's bottom
corner. In particular, an upper-side digon changes owners. -/
theorem owner_bottom {c D N : DTree G} {p : List (Fin 3)} {eL eR : E3}
    (h : InFace S.R S.hr0 S.hpar S.L S.t₀ D N p eL eR c) (hr : RootT S.L c)
    {y z : V} (hy : y ∈ c.bdry.map (fun e => e.fst)) (hz : z ∈ c.bdry.map (fun e => e.fst))
    (hne : S.vtx y ≠ S.vtx z) :
    ∃ x ∈ c.bdry.map (fun e => e.fst),
      AtE S.R S.hr0 S.hpar S.L S.t₀ D x (S.ownerOf c D N p eL eR).1.1 := by
  let A := AtE S.R S.hr0 S.hpar S.L S.t₀ D
  let B := c.bdry.map (fun e => e.fst)
  have both {u v : E3} (all : ∀ x ∈ B, A x u ∨ A x v) :
      (∃ x ∈ B, A x u) ∧ (∃ x ∈ B, A x v) := by
    have diff {e : E3} (a : A y e) (b : A z e) : False := by
      obtain ⟨_, ey⟩ := S.vtx_atE a
      obtain ⟨_, ez⟩ := S.vtx_atE b
      exact hne (ey.trans ez.symm)
    rcases all y hy with a|a <;> rcases all z hz with b|b
    · exact (diff a b).elim
    · exact ⟨⟨y, hy, a⟩, z, hz, b⟩
    · exact ⟨⟨z, hz, b⟩, y, hy, a⟩
    · exact (diff a b).elim
  obtain ⟨_, hf, _, hl⟩ := id h
  unfold ownerOf
  split_ifs with r l
  · obtain ⟨em, ep⟩ := both (S.zone_labels r.2 hl hr)
    simp only [acrossR, mF, sortFace]
    split_ifs <;> simp only [frame, List.append_nil] <;> assumption
  · obtain ⟨em, ep⟩ := both (S.zone_labels l.2 hl hr)
    simp only [acrossL, mF, sortFace]
    split_ifs <;> simp only [frame, List.append_nil] <;> assumption
  rw [S.slot_bottom h]
  have labels : ∀ x ∈ B, A x eL ∨ A x eR ∨ A x (.inr p) :=
    fun x hx => (inface_labels S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 h hr x hx).2
  obtain ⟨_, _, hs, -⟩ := faceRel_slot hf
  split_ifs with le
  · by_contra no
    have all : ∀ x ∈ B, A x eR ∨ A x (.inr p) :=
      fun x hx => (labels x hx).resolve_left (fun e => no ⟨x, hx, e⟩)
    obtain ⟨em, ep⟩ := both all
    rcases le.eq_or_lt with he|lt
    · rw [(slot_ends S.R S.hr0 S.hpar hs).2 he] at no
      exact no em
    exact r ⟨lt, c, h, hr, .refl, all, em, ep⟩
  · by_contra no
    have all : ∀ x ∈ B, A x eL ∨ A x (.inr p) := by
      intro x hx
      rcases labels x hx with a|a|a
      · exact .inl a
      · exact (no ⟨x, hx, a⟩).elim
      · exact .inr a
    obtain ⟨em, ep⟩ := both all
    exact l ⟨lt_of_not_ge le, c, h, hr, .refl, all, em, ep⟩

/-- **Common faces** (`sec:new-assignment`). A child in both upper lists
appears in the bottom list too. -/
theorem hit_common (k : S.K) (hm : S.Hit 1 k) (ht : S.Hit 2 k) : S.Hit 0 k := by
  cases k with
  | none =>
    obtain ⟨a, b, -, -, l, eb, -⟩ := hm
    rw [S.vtx_lev b, eb, clev] at l
    omega
  | some k =>
    obtain ⟨c, hc⟩ := k
    by_cases pf : ∃ x, S.PF c x
    · let x := Classical.choose pf
      have hx : S.PF c x := Classical.choose_spec pf
      let par : S.K := some ⟨x.1, S.pf_root hx⟩
      let f := S.ownerOf c x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
      have hp : S.cpar (some ⟨c, hc⟩) = some (par, f) := by
        simp only [cpar]; rw [dif_pos pf]
      obtain ⟨pos, gen, y, hy, ey⟩ := S.hit_boundary hp hm
      obtain ⟨-, -, z, hz, ez⟩ := S.hit_boundary hp ht
      have ne : S.vtx y ≠ S.vtx z := by
        rw [ey, ez]
        intro eq
        have e : f.1.2.1 = f.1.2.2 := congrArg Prod.snd eq
        have he := (S.owner_tri hp (gen (by decide))).2
        rw [e] at he
        omega
      obtain ⟨u, hu, ha⟩ := S.owner_bottom hx hc.2.1 hy hz ne
      obtain ⟨_, eu⟩ := S.vtx_atE ha
      exact S.hit_bottom hp pos hu eu
    · have hp : S.cpar (some ⟨c, hc⟩) = some (none, outerFace) := by
        simp only [cpar]; rw [dif_neg pf]
      have pos := (S.hit_boundary hp hm).1
      have lev := S.cpar_lev _ _ _ hp
      simp only [clev] at lev
      omega

end Q33.PhaseC.Setup
