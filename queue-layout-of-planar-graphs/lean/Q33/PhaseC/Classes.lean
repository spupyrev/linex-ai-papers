import Q33.PhaseC.Assembly

/-!
# Edge classes of the quotient

Level edges are classified by their span in the track layout of their
component (`1` or `2`), binding edges by the role of the parent tripod in the
owner face of the child component.
-/
namespace Q33.P3T

theorem sp_symm {a b : ℕ} (h : Sp a b) : Sp b a := by unfold Sp at *; omega

namespace GT

/-- Transport of spans along `mE`. -/
theorem sp_map {E : List (E3 × E3)} {H H' : E3 → ℕ} {k : Fin 3} {pe qe : E3}
    (hH : ∀ x, H (mE k pe qe x) = H' x) (h : ∀ e ∈ E, Sp (H' e.1) (H' e.2)) :
    ∀ e ∈ E.map (mP (mE k pe qe)), Sp (H e.1) (H e.2) := by
  intro e he
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
  simp only [mP, hH]; exact h e' he'

/-- **Edges of a slot span one or two tracks.** -/
theorem edges_sp : ∀ (t : GT) (a b : ℕ), Bs a b → ∀ e ∈ t.edges, Sp (t.H a b e.1) (t.H a b e.2)
  | leaf, _, _, _, e, he => by simp [edges] at he
  | split two l r, a, b, hab, e, he => by
    simp only [edges, List.mem_append] at he
    rcases he with he|he
    · refine sp_map (H' := l.H a a) (fun x => ?_) (edges_sp l a a (.inl rfl)) e he
      rcases x with (_|_)|q <;> rfl
    · refine sp_map (H' := r.H b b) (fun x => ?_) (edges_sp r b b (.inl rfl)) e he
      rcases x with (_|_)|q <;> rfl
  | node two lτ rτ l t r, a, b, hab, e, he => by
    obtain ⟨s1, s2, -⟩ := apex_bs hab
    simp only [edges, List.mem_append] at he
    rcases he with (((he|he)|he)|he)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl|rfl
      · exact sp_symm s1
      · exact s2
    · refine sp_map (H' := l.H a (if lτ then apex a b else a)) (fun x => ?_)
        (edges_sp l a _ (by split_ifs; exacts [.inr s1, .inl rfl])) e he
      rcases x with (_|_)|q
      · rfl
      · by_cases h : lτ <;> simp [h, mE, H, hgt]
      · rfl
    · refine sp_map (H' := t.H (apex a b) (apex a b)) (fun x => ?_) (edges_sp t _ _ (.inl rfl)) e he
      rcases x with (_|_)|q <;> rfl
    · refine sp_map (H' := r.H (if rτ then apex a b else b) b) (fun x => ?_)
        (edges_sp r _ b (by split_ifs; exacts [.inr s2, .inl rfl])) e he
      rcases x with (_|_)|q
      · by_cases h : rτ <;> simp [h, mE, H, hgt]
      · rfl
      · rfl

end GT

namespace GC

theorem edges_sp (C : GC) : ∀ e ∈ C.edges, Sp (C.H e.1) (C.H e.2) := by
  intro e he
  have slot : ∀ k : Fin 3, ∀ e ∈ (C.c k).edges.map (mP (mE k (.inr []) (.inr []))), Sp (C.H e.1) (C.H e.2) :=
    fun k => GT.sp_map (H' := (C.c k).H 0 0) (fun x => by rcases x with (_|_)|q <;> rfl)
      (GT.edges_sp _ 0 0 (.inl rfl))
  simp only [edges, List.mem_append] at he
  rcases he with (he|he)|he
  · exact slot 0 e he
  · exact slot 1 e he
  · exact slot 2 e he

theorem edges_aug_mem (C : GC) : ∀ e ∈ C.edges, e ∈ C.aug.edges := by
  intro e he
  simp only [edges, aug, List.mem_append, List.mem_map] at he ⊢
  rcases he with (⟨e', he', rfl⟩|⟨e', he', rfl⟩)|⟨e', he', rfl⟩
  · exact .inl (.inl ⟨e', (GT.edges_aug _ 0 0 e' he').1, rfl⟩)
  · exact .inl (.inr ⟨e', (GT.edges_aug _ 0 0 e' he').1, rfl⟩)
  · exact .inr ⟨e', (GT.edges_aug _ 0 0 e' he').1, rfl⟩

end GC

theorem sortFace_corner (a b : ℕ) (g : E3 → E3) (P Q T : E3) :
    (∃ r, corner3 (mF g (sortFace a b P Q T)) r = g P) ∧ (∃ r, corner3 (mF g (sortFace a b P Q T)) r = g Q) ∧
      (∃ r, corner3 (mF g (sortFace a b P Q T)) r = g T) := by
  unfold sortFace
  split_ifs
  · exact ⟨⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩⟩
  · exact ⟨⟨1, rfl⟩, ⟨0, rfl⟩, ⟨2, rfl⟩⟩
  · exact ⟨⟨0, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩⟩
  · exact ⟨⟨2, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩⟩

end Q33.P3T

namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V}

namespace Setup
variable (S : Setup V G)

/-- **Labels are corners of the owner face**, with a genuine face unless the
label is the base corner. -/
theorem owner_corner {D N F' : DTree G} {p : List (Fin 3)} {eL eR : E3}
    (h : InFace S.R S.hr0 S.hpar S.L S.t₀ D N p eL eR F') {x : V} {e : E3}
    (he : e = eL ∨ e = eR ∨ e = .inr p) (hx : AtE S.R S.hr0 S.hpar S.L S.t₀ D x e) :
    ∃ r : Fin 3, corner3 (S.ownerAt D N p eL eR).1 r = e ∧ (r ≠ 0 → (S.ownerAt D N p eL eR).2 = true) := by
  obtain ⟨F, hF, -, -⟩ := h
  obtain ⟨iL, iR, hrel, s, P, d, ch, hN, hrs, hj⟩ := faceRel_slot hF
  have ends := slot_ends S.R S.hr0 S.hpar hrel
  subst hN
  unfold ownerAt
  by_cases hreal : ∃ i v, OnPath S.hr0 S.hpar hrs (corner S.R d i) v
  · rw [toGT, dif_pos hrs, if_pos hreal]
    simp only [GT.ofaces, decide_eq_true hj, if_true, List.singleton_append, List.cons_append]
    by_cases hab : (toGC S.R S.hr0 S.hpar S.L D).aug.H eL = (toGC S.R S.hr0 S.hpar S.L D).aug.H eR
    · have eLR := ends.2 hab
      subst eLR
      rw [if_pos hab]
      simp only [if_true]
      rcases he with rfl|rfl|rfl
      · exact ⟨0, rfl, fun h => absurd rfl h⟩
      · exact ⟨0, rfl, fun h => absurd rfl h⟩
      · exact ⟨1, by simp [corner3, mF, frame], fun _ => trivial⟩
    · rw [if_neg hab]
      obtain ⟨c1, c2, c3⟩ := sortFace_corner ((toGC S.R S.hr0 S.hpar S.L D).aug.H eL)
        ((toGC S.R S.hr0 S.hpar S.L D).aug.H eR) (frame p eL eR) (.inl false) (.inl true) (.inr [])
      rcases he with rfl|rfl|rfl
      · obtain ⟨r, hr⟩ := c1; exact ⟨r, hr, fun _ => rfl⟩
      · obtain ⟨r, hr⟩ := c2; exact ⟨r, hr, fun _ => rfl⟩
      · obtain ⟨r, hr⟩ := c3; exact ⟨r, by rw [hr]; simp [frame], fun _ => rfl⟩
  · rw [toGT, dif_pos hrs, if_neg hreal]
    simp only [GT.ofaces, decide_eq_true hj, if_true, List.singleton_append, List.cons_append]
    have notP : e ≠ .inr p := by
      rintro rfl
      rcases hx with ⟨-, ep, -⟩|⟨N', p', eL', eR', iL', iR', hrel', ⟨s', P', d', ch', hrs', i, hN', hi⟩, ep⟩
      · cases ep; exact slot_len S.R S.hr0 S.hpar hrel rfl
      · cases ep
        obtain ⟨hNN, -⟩ := slot_det S.R S.hr0 S.hpar hrel hrel'
        rw [hN'] at hNN
        cases hNN
        exact hreal ⟨i, x, hi⟩
    by_cases hab : (toGC S.R S.hr0 S.hpar S.L D).aug.H eL = (toGC S.R S.hr0 S.hpar S.L D).aug.H eR
    · have eLR := ends.2 hab
      subst eLR
      rw [if_pos hab]
      rcases he with rfl|rfl|rfl
      · exact ⟨0, rfl, fun h => absurd rfl h⟩
      · exact ⟨0, rfl, fun h => absurd rfl h⟩
      · exact absurd rfl notP
    · rw [if_neg hab]
      obtain ⟨c1, c2, c3⟩ := sortFace_corner ((toGC S.R S.hr0 S.hpar S.L D).aug.H eL)
        ((toGC S.R S.hr0 S.hpar S.L D).aug.H eR) (frame p eL eR) (.inl false) (.inl true) (.inr [])
      rcases he with rfl|rfl|rfl
      · obtain ⟨r, hr⟩ := c1; exact ⟨r, hr, fun _ => rfl⟩
      · obtain ⟨r, hr⟩ := c2; exact ⟨r, hr, fun _ => rfl⟩
      · exact absurd rfl notP

/-! ## Component addresses and level edges -/

theorem atE_root {c : DTree G} {x : V} {e : E3} (h : AtE S.R S.hr0 S.hpar S.L S.t₀ c x e) : S.IsRoot c := by
  rcases h with ⟨⟨s, P, d, ch, hrs, i, rfl, hi⟩, -, hsub, hroot⟩|⟨N, p, eL, eR, iL, iR, hrel, -, -⟩
  · exact ⟨hsub, fun y hy => by obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy; exact hroot e he,
      s, P, d, ch, hrs, rfl, i, x, hi⟩
  · obtain ⟨hc, hcr, -⟩ := slot_root S.R S.hr0 S.hpar hrel
    obtain ⟨s, P, d, ch, hrs, ec, real⟩ := slot_root_real S.R S.hr0 S.hpar S.o S.tri3 S.g hrel
    exact ⟨hc, fun y hy => by obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy; exact hcr e he, s, P, d, ch, hrs, ec, real⟩

theorem vtx_atE {c : DTree G} {x : V} {e : E3} (h : AtE S.R S.hr0 S.hpar S.L S.t₀ c x e) :
    ∃ hc : S.IsRoot c, S.vtx x = (some ⟨c, hc⟩, e) := by
  have hc := S.atE_root h
  obtain ⟨q, rfl, hq⟩ := atE_place S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 h
  have hq' : place S.R S.hr0 S.hpar S.L S.t₀ none x = some (c, q) := hq
  refine ⟨hc, ?_⟩
  unfold vtx; rw [hq']; simp only; rw [dif_pos hc]

theorem int_lev {v : V} (hv : Interior S.t₀.reg v) : 1 ≤ S.L v := by
  obtain ⟨c, q, hc, h1, -⟩ := S.vtx_int hv
  rw [S.vtx_lev, h1]; simp [clev]

theorem out_lev {v : V} (hv : ¬ Interior S.t₀.reg v) : S.L v = 0 := by
  rw [S.vtx_lev, S.vtx_out hv]; rfl

theorem tlev_tri (v : V) : S.tlev (S.tri v) = S.L v := by
  rw [S.tlev_tv, S.tv_tri, ← S.vtx_lev]

theorem tri_ne {u v : V} (h : S.tri u ≠ S.tri v) : S.own u ≠ S.own v := fun e => h (Subtype.ext e)

/-- **Adjacent tripods have levels at distance at most one.** -/
theorem adj_lev {u v : V} (huv : G.Adj u v) (h : S.tri u ≠ S.tri v) : S.L u ≤ S.L v + 1 ∧ S.L v ≤ S.L u + 1 := by
  by_cases hu : Interior S.t₀.reg u
  · exact lev_edge S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g hu huv (S.tri_ne h)
  · by_cases hv : Interior S.t₀.reg v
    · exact (lev_edge S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g hv huv.symm (S.tri_ne h).symm).symm
    · rw [S.out_lev hu, S.out_lev hv]; omega

/-- The outer triangle is a level component. -/
theorem outer_edges {u v : V} (hu : ¬ Interior S.t₀.reg u) (hv : ¬ Interior S.t₀.reg v) (huv : u ≠ v) :
    (S.outerAddr u, S.outerAddr v) ∈ outerGC.aug.edges ∨ (S.outerAddr v, S.outerAddr u) ∈ outerGC.aug.edges := by
  obtain ⟨d1, d2, d3⟩ := S.outer_distinct
  unfold outerAddr
  rcases S.outer_of hu with rfl|rfl|rfl <;> rcases S.outer_of hv with rfl|rfl|rfl <;>
    simp_all [Ne.symm d1, Ne.symm d2, Ne.symm d3, outerGC, GC.aug, GC.edges, GT.aug, GT.edges, mP, mE]

/-- **Level edges are edges of a component.** -/
theorem level_model {u v : V} (huv : G.Adj u v) (h : S.tri u ≠ S.tri v) (hl : S.L u = S.L v) :
    (S.vtx u).1 = (S.vtx v).1 ∧ (((S.vtx u).2, (S.vtx v).2) ∈ (S.compGC (S.vtx u).1).aug.edges ∨
      ((S.vtx v).2, (S.vtx u).2) ∈ (S.compGC (S.vtx u).1).aug.edges) := by
  have go : ∀ {a b : V}, G.Adj a b → S.own a ≠ S.own b → S.L a = S.L b → Interior S.t₀.reg a →
      (S.vtx a).1 = (S.vtx b).1 ∧ (((S.vtx a).2, (S.vtx b).2) ∈ (S.compGC (S.vtx a).1).aug.edges ∨
        ((S.vtx b).2, (S.vtx a).2) ∈ (S.compGC (S.vtx a).1).aug.edges) := by
    intro a b hab hne hl ha
    obtain ⟨c, ea, eb, h1, h2, h3⟩ := level_edge S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 S.rootT
      ha hab hne hl
    obtain ⟨hc, e1⟩ := S.vtx_atE h1
    obtain ⟨hc', e2⟩ := S.vtx_atE h2
    rw [e1, e2]
    refine ⟨rfl, ?_⟩
    simp only [compGC]
    rcases h3 with h3|h3
    · exact .inl (GC.edges_aug_mem _ _ h3)
    · exact .inr (GC.edges_aug_mem _ _ h3)
  by_cases hu : Interior S.t₀.reg u
  · exact go huv (S.tri_ne h) hl hu
  · by_cases hv : Interior S.t₀.reg v
    · obtain ⟨e, h'⟩ := go huv.symm (S.tri_ne h).symm hl.symm hv
      refine ⟨e.symm, ?_⟩; rw [← e]; exact h'.symm
    · rw [S.vtx_out hu, S.vtx_out hv]
      exact ⟨rfl, S.outer_edges hu hv huv.ne⟩

/-! ## Owner faces of binding edges -/

/-- **Labels of zone components** are the two corners of the zone. -/
theorem zone_labels {D N c : DTree G} {p : List (Fin 3)} {eL eR m : E3}
    (hz : S.Zone D N p eL eR m c) (hlev : minLev S.L c = minLev S.L N + 1) (hr : RootT S.L c) :
    ∀ x ∈ c.bdry.map (fun e => e.fst), AtE S.R S.hr0 S.hpar S.L S.t₀ D x m ∨
      AtE S.R S.hr0 S.hpar S.L S.t₀ D x (.inr p) := by
  obtain ⟨F, ⟨A, hA, ha, hm⟩, hF, hsub, hb, -, -⟩ := hz
  have ht := (face_inv S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 hA).1.trans ha
  obtain ⟨-, low⟩ := low_labels S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g ht
    (ℓ := minLev S.L N + 1) (fun x hx => ((hF x hx).trans hm).ge) hsub
  intro x hx
  have lx : S.L x = minLev S.L N + 1 := by rw [hr x hx, hlev]
  exact hb x (low x hx lx)

abbrev Triangle := E3 × E3 × E3

noncomputable abbrev tracks (c : DTree G) := (toGC S.R S.hr0 S.hpar S.L c).aug.H

/-- The assignment on all nonempty one-level regions of the decomposition. -/
def Assigned (F : DTree G) (o : S.K × Triangle × Bool) : Prop :=
  (minLev S.L F = 0 ∧ o = (none,outerFace)) ∨
  ∃ x, ∃ h : S.PF F x, o = (some ⟨x.1,S.pf_root h⟩,
    S.ownerOf F x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)

/-- Every boundary label occurs at a corner of the assigned face. -/
theorem owner_contains {F : DTree G} (root : RootT S.L F) {o : S.K × Triangle × Bool}
    (own : S.Assigned F o) {v : V} (hv : v ∈ F.bdry.map (fun e => e.fst)) :
    ∃ i, S.vtx v = (o.1,corner3 o.2.1 i) ∧ (i ≠ 0 → o.2.2 = true) := by
  rcases own with ⟨z,rfl⟩|⟨⟨D,N,p,l,r⟩,h,rfl⟩
  · have low := (root _ hv).trans z
    have out : ¬ Interior S.t₀.reg v := fun hi => by have := S.int_lev hi; omega
    rw [S.vtx_out out]
    unfold outerAddr
    split_ifs
    · exact ⟨0,rfl,fun _ => rfl⟩
    · exact ⟨1,rfl,fun _ => rfl⟩
    · exact ⟨2,rfl,fun _ => rfl⟩
  have face : InFace S.R S.hr0 S.hpar S.L S.t₀ D N p l r F := h
  obtain ⟨_,_,_,lev⟩ := id face
  dsimp only
  unfold ownerOf
  split_ifs with z w
  · obtain ⟨a,b,_⟩ := sortFace_corner (apex (S.tracks D l) (S.tracks D r))
      (S.tracks D r) (frame p l r) (.inr []) (.inl true) (.inr [2])
    rcases S.zone_labels z.2 lev root v hv with m|m
    · obtain ⟨i,eq⟩ := b
      exact ⟨i,by rw [(S.vtx_atE m).choose_spec]; simp only [acrossR]; rw [eq]; rfl,fun _ => rfl⟩
    · obtain ⟨i,eq⟩ := a
      exact ⟨i,by rw [(S.vtx_atE m).choose_spec]; simp only [acrossR]; rw [eq]; simp [frame],fun _ => rfl⟩
  · obtain ⟨a,b,_⟩ := sortFace_corner (apex (S.tracks D l) (S.tracks D r))
      (S.tracks D l) (frame p l r) (.inr []) (.inl false) (.inr [0])
    rcases S.zone_labels w.2 lev root v hv with m|m
    · obtain ⟨i,eq⟩ := b
      exact ⟨i,by rw [(S.vtx_atE m).choose_spec]; simp only [acrossL]; rw [eq]; rfl,fun _ => rfl⟩
    · obtain ⟨i,eq⟩ := a
      exact ⟨i,by rw [(S.vtx_atE m).choose_spec]; simp only [acrossL]; rw [eq]; simp [frame],fun _ => rfl⟩
  · obtain ⟨_,m⟩ := inface_labels S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 face root v hv
    rcases m with m|m|m
    · obtain ⟨i,eq,g⟩ := S.owner_corner face (.inl rfl) m
      exact ⟨i,by rw [(S.vtx_atE m).choose_spec,eq],g⟩
    · obtain ⟨i,eq,g⟩ := S.owner_corner face (.inr (.inl rfl)) m
      exact ⟨i,by rw [(S.vtx_atE m).choose_spec,eq],g⟩
    · obtain ⟨i,eq,g⟩ := S.owner_corner face (.inr (.inr rfl)) m
      exact ⟨i,by rw [(S.vtx_atE m).choose_spec,eq],g⟩

/-- **Binding edges.** The parent end of a binding edge is a corner of the
owner face of the child component, of a genuine face unless it is the base
corner. -/
theorem bind_model {a b : V} (hab : G.Adj a b) (h : S.tri a ≠ S.tri b) (hl : S.L b = S.L a + 1) :
    ∃ k' f, S.cpar (S.vtx b).1 = some (k', f) ∧
      ∃ r : Fin 3, S.vtx a = (k', corner3 f.1 r) ∧ (r ≠ 0 → f.2 = true) := by
  have hb : Interior S.t₀.reg b := by
    by_contra hb; have := S.out_lev hb; omega
  obtain ⟨c, q, -, hrc, hp, ha, -⟩ := bind_edge S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g S.h0 S.rootT
    hb hab (S.tri_ne h) hl
  obtain ⟨c', q', hc', e1, -, hp'⟩ := S.vtx_int hb
  have hp2 : place S.R S.hr0 S.hpar S.L S.t₀ none b = some (c, q) := hp
  rw [hp2] at hp'
  cases hp'
  rw [e1]
  have assigned : ∃ o, S.cpar (some ⟨c, hc'⟩) = some o ∧ S.Assigned c o := by
    by_cases hx : ∃ x, S.PF c x
    · refine ⟨_, ?_, .inr ⟨_, Classical.choose_spec hx, rfl⟩⟩
      simp only [cpar]; rw [dif_pos hx]
    · have hpar : S.cpar (some ⟨c, hc'⟩) = some (none, outerFace) := by
        simp only [cpar]; rw [dif_neg hx]
      have lev := S.cpar_lev _ _ _ hpar
      simp only [clev] at lev
      exact ⟨_, hpar, .inl ⟨by omega, rfl⟩⟩
  obtain ⟨⟨k, f⟩, parent, own⟩ := assigned
  exact ⟨k, f, parent, S.owner_contains hrc own ha⟩

/-! ## Five queues on the quotient -/

/-- Height of a tower vertex in its augmented component. -/
noncomputable def hx (x : S.K × E3) : ℕ := (S.compGC x.1).aug.H x.2

/-- Level classes: span one or two. -/
noncomputable def lcls (x y : S.K × E3) : Fin 5 := if S.hx x + 1 = S.hx y ∨ S.hx y + 1 = S.hx x then 0 else 1

/-- The role of a parent vertex in the owner face of a component. -/
noncomputable def role (x : S.K × E3) (k : S.K) : Fin 3 :=
  match S.cpar k with
  | some (k', f) =>
    if h : ∃ r : Fin 3, x = (k', corner3 f.1 r) ∧ (r ≠ 0 → f.2 = true) then Classical.choose h else 0
  | none => 0

/-- Binding classes: `2 +` the role of the parent end. -/
noncomputable def bcls (x y : S.K × E3) : Fin 5 := ⟨2 + (S.role x y.1).val, by omega⟩

/-- **The five classes** of edges between tripods. -/
noncomputable def tcls (s t : S.T) : Fin 5 :=
  if S.tlev s = S.tlev t then S.lcls (S.tv s) (S.tv t)
  else if S.tlev s < S.tlev t then S.bcls (S.tv s) (S.tv t) else S.bcls (S.tv t) (S.tv s)

theorem lcls_symm (x y : S.K × E3) : S.lcls y x = S.lcls x y := by
  unfold lcls; simp only [or_comm]

theorem tcls_symm (s t : S.T) : S.tcls t s = S.tcls s t := by
  unfold tcls
  by_cases h : S.tlev s = S.tlev t
  · rw [if_pos h.symm, if_pos h, lcls_symm]
  · rw [if_neg (Ne.symm h), if_neg h]
    by_cases h' : S.tlev s < S.tlev t
    · rw [if_neg (by omega), if_pos h']
    · rw [if_pos (by omega), if_neg h']

theorem lcls_lt (x y : S.K × E3) : (S.lcls x y).val < 2 := by unfold lcls; split_ifs <;> decide

theorem tcls_lt2 (s t : S.T) : (S.tcls s t).val < 2 ↔ S.tlev s = S.tlev t := by
  unfold tcls
  by_cases h : S.tlev s = S.tlev t
  · rw [if_pos h]; exact ⟨fun _ => h, fun _ => S.lcls_lt _ _⟩
  · rw [if_neg h]
    split_ifs <;> simp [bcls, h]

theorem role_spec {x : S.K × E3} {k k' : S.K} {f : Triangle × Bool} (hp : S.cpar k = some (k', f))
    (h : ∃ r : Fin 3, x = (k', corner3 f.1 r) ∧ (r ≠ 0 → f.2 = true)) :
    x = (k', corner3 f.1 (S.role x k)) ∧ (S.role x k ≠ 0 → f.2 = true) := by
  unfold role; rw [hp]; simp only; rw [dif_pos h]; exact Classical.choose_spec h

theorem vlt_tlt {x y : S.K × E3} (h : S.vlt x y) (e : x.1 = y.1) : tlt (S.compGC x.1).aug.H x.2 y.2 := by
  rcases h with h|⟨-, h⟩
  · rw [e] at h; exact absurd h (lt_irrefl _)
  · exact h

theorem vlt_rank {x y : S.K × E3} (h : S.vlt x y) : S.tower.rank x.1 ≤ S.tower.rank y.1 := by
  rcases h with h|⟨e, -⟩
  · exact h.le
  · rw [e]

/-- **The level and binding classes are queues** of the quotient. -/
theorem queue {a b c d : V} (e : G.Adj a b) (f : G.Adj c d) (hab : S.tri a ≠ S.tri b)
    (hcd : S.tri c ≠ S.tri d) (hc : S.tcls (S.tri a) (S.tri b) = S.tcls (S.tri c) (S.tri d)) :
    ¬ (S.pos (S.tri a) < S.pos (S.tri c) ∧ S.pos (S.tri c) < S.pos (S.tri d) ∧
      S.pos (S.tri d) < S.pos (S.tri b)) := by
  rintro ⟨h1, h2, h3⟩
  have m1 := S.lev_mono h1
  have m2 := S.lev_mono h2
  have m3 := S.lev_mono h3
  have m4 := S.lev_mono (h1.trans (h2.trans h3))
  rw [S.tlev_tri, S.tlev_tri] at m1 m2 m3 m4
  have v1 := S.pos_lt_iff.mp h1
  have v2 := S.pos_lt_iff.mp h2
  have v3 := S.pos_lt_iff.mp h3
  rw [S.tv_tri, S.tv_tri] at v1 v2 v3
  have v13 := S.vlt_trans v2 v3
  by_cases lv : (S.tcls (S.tri a) (S.tri b)).val < 2
  · -- level classes
    have lab := (S.tcls_lt2 _ _).mp lv
    have lcd := (S.tcls_lt2 _ _).mp (hc ▸ lv)
    rw [S.tlev_tri, S.tlev_tri] at lab lcd
    obtain ⟨k1, E1⟩ := S.level_model e hab lab
    obtain ⟨k2, E2⟩ := S.level_model f hcd lcd
    have r1 := S.vlt_rank v1
    have r2 := S.vlt_rank v13
    rw [← k1] at r2
    have kk : (S.vtx a).1 = (S.vtx c).1 := S.tower.rank_inj _ _ (le_antisymm r1 r2)
    have t1 := S.vlt_tlt v1 kk
    have t2 := S.vlt_tlt v2 k2
    have t3 := S.vlt_tlt v3 (k2.symm.trans (kk.symm.trans k1))
    rw [← kk] at t2
    rw [← k2, ← kk] at t3
    rw [← kk] at E2
    -- spans
    set C := (S.compGC (S.vtx a).1).aug with hC
    have sp1 : Sp (C.H (S.vtx a).2) (C.H (S.vtx b).2) := by
      rcases E1 with h|h
      · exact GC.edges_sp _ _ h
      · exact sp_symm (GC.edges_sp _ _ h)
    have sp2 : Sp (C.H (S.vtx c).2) (C.H (S.vtx d).2) := by
      rcases E2 with h|h
      · exact GC.edges_sp _ _ h
      · exact sp_symm (GC.edges_sp _ _ h)
    have o1 : C.H (S.vtx a).2 ≤ C.H (S.vtx b).2 := by
      have := tlt_trans _ t1 (tlt_trans _ t2 t3); rcases this with h|h; omega; omega
    have o2 : C.H (S.vtx c).2 ≤ C.H (S.vtx d).2 := by rcases t2 with h|h; omega; omega
    have ecls : S.lcls (S.vtx a) (S.vtx b) = S.lcls (S.vtx c) (S.vtx d) := by
      have := hc; unfold tcls at this
      rw [if_pos (by rw [S.tlev_tri, S.tlev_tri]; exact lab), if_pos (by rw [S.tlev_tri, S.tlev_tri]; exact lcd),
        S.tv_tri, S.tv_tri, S.tv_tri, S.tv_tri] at this
      exact this
    have hxa : S.hx (S.vtx a) = C.H (S.vtx a).2 := rfl
    have hxb : S.hx (S.vtx b) = C.H (S.vtx b).2 := by simp only [hx, hC, ← k1]
    have hxc : S.hx (S.vtx c) = C.H (S.vtx c).2 := by simp only [hx, hC, kk]
    have hxd : S.hx (S.vtx d) = C.H (S.vtx d).2 := by simp only [hx, hC, kk, k2]
    unfold lcls at ecls
    rw [hxa, hxb, hxc, hxd] at ecls
    have span : C.H (S.vtx b).2 - C.H (S.vtx a).2 = C.H (S.vtx d).2 - C.H (S.vtx c).2 := by
      unfold Sp at sp1 sp2
      split_ifs at ecls <;> first | omega | exact absurd ecls (by decide)
    rcases E1 with q1|q1 <;> rcases E2 with q2|q2 <;>
      exact GC.queue C (s := C.H (S.vtx b).2 - C.H (S.vtx a).2) q1 q2
        (by first | exact .inl rfl | exact .inr rfl) (by first | exact .inl rfl | exact .inr rfl)
        (by omega) (by omega) ⟨t1, t2, t3⟩
  · -- binding classes
    have nab : S.L a ≠ S.L b := fun h => lv ((S.tcls_lt2 _ _).mpr (by rw [S.tlev_tri, S.tlev_tri]; exact h))
    have ncd : S.L c ≠ S.L d := fun h => lv (hc ▸ (S.tcls_lt2 _ _).mpr (by rw [S.tlev_tri, S.tlev_tri]; exact h))
    have lab : S.L b = S.L a + 1 := by have := S.adj_lev e hab; omega
    have lcd : S.L d = S.L c + 1 := by have := S.adj_lev f hcd; omega
    have cab : S.tcls (S.tri a) (S.tri b) = S.bcls (S.vtx a) (S.vtx b) := by
      unfold tcls; rw [S.tlev_tri, S.tlev_tri, if_neg nab, if_pos (by omega), S.tv_tri, S.tv_tri]
    have ccd : S.tcls (S.tri c) (S.tri d) = S.bcls (S.vtx c) (S.vtx d) := by
      unfold tcls; rw [S.tlev_tri, S.tlev_tri, if_neg ncd, if_pos (by omega), S.tv_tri, S.tv_tri]
    have hr : S.role (S.vtx a) (S.vtx b).1 = S.role (S.vtx c) (S.vtx d).1 := by
      rw [cab, ccd] at hc; unfold bcls at hc
      apply Fin.ext; have := congrArg Fin.val hc; simp only at this; omega
    obtain ⟨k₁', f₁, p₁, sp₁⟩ := S.bind_model e hab lab
    obtain ⟨k₂', f₂, p₂, sp₂⟩ := S.bind_model f hcd lcd
    obtain ⟨xa, g₁⟩ := S.role_spec p₁ sp₁
    obtain ⟨xc, g₂⟩ := S.role_spec p₂ sp₂
    rw [← hr] at xc g₂
    apply GTower.bind_queue S.tower (S.role (S.vtx a) (S.vtx b).1) (k₁ := (S.vtx b).1) (k₂ := (S.vtx d).1) p₁ p₂
      (S.vtx b).2 (S.vtx d).2 (fun h => ⟨g₁ h, g₂ h⟩)
    rw [← xa, ← xc]
    exact ⟨v1, v2, v3⟩

/-! ## Levels and parents of edges -/

theorem level_lev {u v : V} (h : S.tri u ≠ S.tri v) (hc : (S.tcls (S.tri u) (S.tri v)).val < 2) :
    S.tlev (S.tri u) = S.tlev (S.tri v) := (S.tcls_lt2 _ _).mp hc

theorem binding_lev {u v : V} (e : G.Adj u v) (h : S.tri u ≠ S.tri v) (hc : 2 ≤ (S.tcls (S.tri u) (S.tri v)).val) :
    S.tlev (S.tri u) + 1 = S.tlev (S.tri v) ∨ S.tlev (S.tri v) + 1 = S.tlev (S.tri u) := by
  have ne : S.tlev (S.tri u) ≠ S.tlev (S.tri v) := fun q => by have := (S.tcls_lt2 _ _).mpr q; omega
  rw [S.tlev_tri, S.tlev_tri] at ne ⊢
  have := S.adj_lev e h
  omega

/-- **Binding edges to one child component share their parent tripod.** -/
theorem binding_parent {a b c d : V} (e : G.Adj a b) (f : G.Adj c d)
    (hc : S.tcls (S.tri a) (S.tri b) = S.tcls (S.tri c) (S.tri d)) (h2 : 2 ≤ (S.tcls (S.tri a) (S.tri b)).val)
    (l1 : S.tlev (S.tri a) + 1 = S.tlev (S.tri b)) (l2 : S.tlev (S.tri c) + 1 = S.tlev (S.tri d))
    (hk : S.tcomp (S.tri b) = S.tcomp (S.tri d)) : S.tri a = S.tri c := by
  rw [S.tlev_tri, S.tlev_tri] at l1 l2
  have hab : S.tri a ≠ S.tri b := fun q => by rw [← S.tlev_tri a, ← S.tlev_tri b, q] at l1; omega
  have hcd : S.tri c ≠ S.tri d := fun q => by rw [← S.tlev_tri c, ← S.tlev_tri d, q] at l2; omega
  have cab : S.tcls (S.tri a) (S.tri b) = S.bcls (S.vtx a) (S.vtx b) := by
    unfold tcls; rw [S.tlev_tri, S.tlev_tri, if_neg (by omega), if_pos (by omega), S.tv_tri, S.tv_tri]
  have ccd : S.tcls (S.tri c) (S.tri d) = S.bcls (S.vtx c) (S.vtx d) := by
    unfold tcls; rw [S.tlev_tri, S.tlev_tri, if_neg (by omega), if_pos (by omega), S.tv_tri, S.tv_tri]
  have hr : S.role (S.vtx a) (S.vtx b).1 = S.role (S.vtx c) (S.vtx d).1 := by
    rw [cab, ccd] at hc; unfold bcls at hc
    apply Fin.ext; have := congrArg Fin.val hc; simp only at this; omega
  have kk : (S.vtx b).1 = (S.vtx d).1 := by
    unfold tcomp at hk; rw [S.tv_tri, S.tv_tri] at hk; exact S.tower.rank_inj _ _ hk
  obtain ⟨k₁', f₁, p₁, sp₁⟩ := S.bind_model e hab l1.symm
  obtain ⟨k₂', f₂, p₂, sp₂⟩ := S.bind_model f hcd l2.symm
  rw [← kk, p₁] at p₂
  cases p₂
  obtain ⟨xa, -⟩ := S.role_spec p₁ sp₁
  rw [← kk] at hr
  obtain ⟨xc, -⟩ := S.role_spec p₁ sp₂
  rw [← hr] at xc
  have : S.vtx a = S.vtx c := xa.trans xc.symm
  exact Subtype.ext (S.vtx_inj this)

/-! ## Vertical paths and BFS layers -/

/-- The vertical path of a vertex. -/
noncomputable def path (v : V) : Fin 3 := pathOf S.R S.hr0 S.hpar S.t₀ v

/-- The BFS layer of a vertex. -/
noncomputable def layer (v : V) : ℕ := G.dist S.o.fst v

theorem tri_eq {u v : V} (h : S.tri u = S.tri v) : S.own u = S.own v := congrArg Subtype.val h

theorem sep {u v : V} (ht : S.tri u = S.tri v) (hp : S.path u = S.path v) (hl : S.layer u = S.layer v) :
    u = v :=
  tri_sep S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g (S.tri_eq ht) hp hl

theorem layer_adj {u v : V} (h : G.Adj u v) : S.layer u ≤ S.layer v + 1 := by
  unfold layer
  have := S.hG.dist_triangle (u := S.o.fst) (v := v) (w := u)
  rw [SimpleGraph.dist_comm (u := v), (SimpleGraph.dist_eq_one_iff_adj).mpr h] at this
  exact this

theorem miss {s t : S.T} (hst : s ≠ t) : ∃ p : Fin 3,
    (∀ a b, G.Adj a b → S.tri a = s → S.tri b = t → S.path a ≠ p) ∨
    (∀ a b, G.Adj a b → S.tri a = t → S.tri b = s → S.path a ≠ p) := by
  have hst' : s.1 ≠ t.1 := fun e => hst (Subtype.ext e)
  obtain ⟨p, h|h⟩ := tri_miss S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g hst'
  · exact ⟨p, .inl fun a b hab ha hb => h a b hab (by rw [← ha]; rfl) (by rw [← hb]; rfl)⟩
  · exact ⟨p, .inr fun a b hab ha hb => h a b hab (by rw [← ha]; rfl) (by rw [← hb]; rfl)⟩

theorem noncross {a b c d : V} (hab : G.Adj a b) (hcd : G.Adj c d) (h1 : S.tri b = S.tri a)
    (h2 : S.tri c = S.tri a) (h3 : S.tri d = S.tri a) (l1 : S.layer c = S.layer a)
    (l2 : S.layer b = S.layer a + 1) (l3 : S.layer d = S.layer a + 1) (p1 : S.path d = S.path a)
    (p2 : S.path c = S.path b) (p3 : S.path a ≠ S.path b) : False :=
  tri_noncross S.R S.hr0 S.hpar S.o S.hdeg S.hG S.euler S.tri3 S.g hab hcd (S.tri_eq h1) (S.tri_eq h2)
    (S.tri_eq h3) l1 l2 l3 p1 p2 p3

theorem port_low (a : V) : ∃ a' b', G.Adj a' b' ∧ S.tri a' = S.tri a ∧ S.path a' = S.path a ∧
    S.tri b' ≠ S.tri a ∧ S.tlev (S.tri b') ≤ S.tlev (S.tri a) := by
  by_cases ha : Interior S.t₀.reg a
  · obtain ⟨a', b', h, h1, h2, h3, h4⟩ := tri_low S.R S.hr0 S.hpar S.o S.hdeg S.hG S.tri3 S.g ha
    refine ⟨a', b', h, Subtype.ext h1, h2, fun e => h3 (S.tri_eq e), ?_⟩
    rw [S.tlev_tri, S.tlev_tri]; exact h4
  · -- an outer vertex: an edge of the outer triangle
    have f1 : (S.R.face S.o).fst = S.o.snd := face_fst' S.R S.o
    have nb : ∃ b, G.Adj a b ∧ ¬ Interior S.t₀.reg b ∧ a ≠ b := by
      have a1 : G.Adj S.o.fst S.o.snd := S.o.adj
      have a2 : G.Adj S.o.snd (S.R.face S.o).snd := by rw [← f1]; exact (S.R.face S.o).adj
      have a3 : G.Adj (S.R.face S.o).snd S.o.fst := by
        have := (S.R.face (S.R.face S.o)).adj
        have f2 : (S.R.face (S.R.face S.o)).fst = (S.R.face S.o).snd := face_fst' S.R _
        have s3 : (S.R.face (S.R.face S.o)).snd = S.o.fst := by
          have := face_fst' S.R (S.R.face (S.R.face S.o))
          rw [show S.R.face (S.R.face (S.R.face S.o)) = (S.R.face ^ 3) S.o from rfl, S.tri3] at this
          exact this.symm
        rw [f2, s3] at this; exact this
      have o1 : ¬ Interior S.t₀.reg S.o.fst := fun h => by
        rw [S.reg_eq, interior_inner S.R S.tri3] at h; exact h (.inl rfl)
      have o2 : ¬ Interior S.t₀.reg S.o.snd := fun h => by
        rw [S.reg_eq, interior_inner S.R S.tri3] at h; exact h (.inr (.inl rfl))
      have o3 : ¬ Interior S.t₀.reg (S.R.face S.o).snd := fun h => by
        rw [S.reg_eq, interior_inner S.R S.tri3] at h; exact h (.inr (.inr rfl))
      rcases S.outer_of ha with rfl|rfl|rfl
      · exact ⟨_, a1, o2, a1.ne⟩
      · exact ⟨_, a2, o3, a2.ne⟩
      · exact ⟨_, a3, o1, a3.ne⟩
    obtain ⟨b, hab, hb, ne⟩ := nb
    refine ⟨a, b, hab, rfl, rfl, fun e => ne ?_, ?_⟩
    · have := S.tri_eq e
      unfold own Q33.PhaseC.own at this; rw [if_neg hb, if_neg ha] at this; cases this; rfl
    · rw [S.tlev_tri, S.tlev_tri, S.out_lev ha, S.out_lev hb]

end Setup
end Q33.PhaseC
