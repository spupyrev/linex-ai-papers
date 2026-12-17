import Q33.PhaseC.BottomOrder

/-!
# Binding edges with different owner triangles (`lem:multi-p3t`, part ii)

Only contacts at the same corner share a traversal. At that corner
the comparison holds for every pair of edges, hence for first edges.
-/
namespace Q33.PhaseC.Setup
open SimpleGraph Classical P3T PhaseB Creator
variable {V : Type} [Fintype V] {G : SimpleGraph V}
    {S : Setup V G} {i : Fin 3} {x y p : S.K} {f g : Triangle × Bool} {a b c d : V}

theorem Contact.at_corner (h : S.Contact i x a b) (hp : S.cpar x = some (p,f)) :
    S.vtx a = (p,corner3 f.1 i) ∧ (i ≠ 0 → f.2 = true) := by
  obtain ⟨e,_,l,rfl,hi⟩ := h
  have ne := S.bind_ne l
  obtain ⟨_,_,par,hr⟩ := S.bind_model e ne l
  rw [hp] at par
  cases par
  have role := S.role_spec hp hr
  rw [S.tcls_bind ne l] at hi
  have eq : S.role (S.vtx a) (S.vtx b).1 = i := Fin.ext (Nat.add_left_cancel hi)
  rwa [eq] at role

theorem Contact.owned (h : S.Contact i x a b) (hp : S.cpar x = some (p,f))
    {D : DTree G} {t : E3} (src : S.AtAddr D t a) :
    S.OwnedAt D t i ⟨(a,b),h.1⟩ f.1 ∧ (S.compGC p).aug.H = S.tracks D := by
  obtain ⟨_,v⟩ := S.vtx_atE src
  have e := (h.at_corner hp).1
  rw [v] at e
  obtain ⟨ep,et⟩ := Prod.mk.inj e
  refine ⟨⟨src,h.2.2.1,⟨f.2,?_⟩,et.symm⟩,by rw [← ep]; rfl⟩
  change S.cpar (S.vtx b).1 = some ((S.vtx a).1,f)
  rw [h.2.2.2.1,hp,v,ep]

theorem Contact.lower (h : S.Contact i x a b) (nz : i ≠ 0) : S.IsM a b := by
  exact .inr ⟨h.2.2.1,by rw [h.2.2.2.2]; omega⟩

theorem Contact.upper (h : S.Contact 0 x a b) : S.IsT a b :=
  .inr ⟨h.2.2.1,h.2.2.2.2⟩

theorem Contact.corner_tri (h : S.Contact i x a b) (h' : S.Contact i y c d)
    (hp : S.cpar x = some (p,f)) (hq : S.cpar y = some (p,g)) (eq : corner3 f.1 i = corner3 g.1 i) :
    S.tri c = S.tri a := by
  have e := (h.at_corner hp).1
  rw [eq] at e
  exact Subtype.ext (S.vtx_inj ((h'.at_corner hq).1.trans e.symm))

theorem Creator.different {u : S.T} (N : S.Creator u) {key : V → V → ℕ} (num : N.Numbering key)
    (h : S.Contact i x a b) (h' : S.Contact i y c d)
    (hp : S.cpar x = some (p,f)) (hq : S.cpar y = some (p,g))
    (eq : corner3 f.1 i = corner3 g.1 i) (ne : f.1 ≠ g.1)
    (ta : S.tri a = u) (tc : S.tri c = u)
    (lt : if i = 0 then key a b < key c d else key c d < key a b) :
    faceLt' (tlt (S.compGC p).aug.H) f.1 g.1 := by
  let e : G.Dart := ⟨(a,b),h.1⟩
  let e' : G.Dart := ⟨(c,d),h'.1⟩
  rcases num with ⟨hr,rfl⟩|⟨j,st,⟨D,q,l,r,z,w,rel,rfl⟩,real,rfl⟩
  · have zero : i = 0 := by
      by_contra nz
      exact N.root_noM hr h.1 ta (h.lower nz)
    subst i
    obtain ⟨o,he⟩ := h.owned hp (N.root_address hr ta)
    obtain ⟨o',_⟩ := h'.owned hq (N.root_address hr tc)
    rw [if_pos rfl,N.key_eq _ h.1,N.key_eq _ h'.1,N.shift_order N.card_pos ta tc] at lt
    have raw : N.raw e < N.raw e' := by simpa [e,e'] using lt
    rw [he]
    exact (N.root_bottom hr ta tc o o' raw).resolve_left ne
  · obtain ⟨o,he⟩ := h.owned hp (N.slot_address rel ta)
    obtain ⟨o',_⟩ := h'.owned hq (N.slot_address rel tc)
    by_cases zero : i = 0
    · subst i
      have ae : Active S u e := ⟨ta,.inl h.upper⟩
      have ae' : Active S u e' := ⟨tc,.inl h'.upper⟩
      rw [if_pos rfl,N.key_eq _ h.1,N.key_eq _ h'.1,real.2 e e' ae ae'] at lt
      rw [he]
      exact (N.slot_bottom_order rel ta tc o o' h.upper h'.upper lt).resolve_left ne
    · have ae : Active S u e := ⟨ta,.inr (h.lower zero)⟩
      have ae' : Active S u e' := ⟨tc,.inr (h'.lower zero)⟩
      rw [if_neg zero,N.key_eq _ h'.1,N.key_eq _ h.1,real.2 e' e ae' ae] at lt
      obtain ⟨_,cy,shape⟩ := N.cycle_cases rel
      have adv := N.lower_advances rel cy ta tc o o' zero (h.lower zero) (h'.lower zero) shape lt
      have gen := (h.at_corner hp).2 zero
      have gen' := (h'.at_corner hq).2 zero
      exact adv.lex ne (S.compGC p).aug.planar ⟨S.owner_tri hp gen,S.owner_sides hp gen⟩
        ⟨S.owner_tri hq gen',S.owner_sides hq gen'⟩ eq

variable (S) (key : S.T → V → V → ℕ)
    (num : ∀ u, 0 < S.tlev u → ∃ N : S.Creator u, N.Numbering (key u))

noncomputable abbrev FullKey (a b : V) := S.completeKey key (S.tri a) a b

theorem full_key (pos : 0 < S.L a) : S.FullKey key a b = key (S.tri a) a b := by
  simp only [FullKey,completeKey,S.tlev_tri,if_neg pos.ne']

include num in
theorem distinct_owners (hp : S.cpar x = some (p,f)) (hq : S.cpar y = some (p,g))
    (eq : corner3 f.1 i = corner3 g.1 i) (ne : f.1 ≠ g.1)
    (before : S.Before (S.FullKey key) i x y) : faceLt' (tlt (S.compGC p).aug.H) f.1 g.1 := by
  obtain ⟨a,b,c,d,⟨h,_⟩,⟨h',_⟩,lt⟩ := before
  have same := h.corner_tri h' hp hq eq
  obtain ⟨N,n⟩ := num (S.tri a) (by rw [S.tlev_tri]; exact h.2.1)
  rw [stepIndex_lt,S.full_key key h.2.1,S.full_key key h'.2.1,same] at lt
  exact N.different n h h' hp hq eq ne rfl same lt

end Q33.PhaseC.Setup
