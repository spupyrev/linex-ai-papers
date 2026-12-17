import Q33.PhaseC.Classes

/-!
# Binding classes and owner corners

A binding edge from a tripod `a` to a child component has class `2`
(queue `Q_t`, interval `I_t`) exactly when `a` is the bottom corner of the
owner face of that component (`bind_two_iff`); otherwise it has class `3`
or `4`.
-/

namespace Q33.PhaseC
open SimpleGraph Classical P3T

variable {V : Type} [Fintype V] {G : SimpleGraph V}

namespace Setup
variable (S : Setup V G)

theorem tcls_bind {a b : V} (_h : S.tri a ≠ S.tri b) (hl : S.L b = S.L a + 1) :
    S.tcls (S.tri a) (S.tri b) = S.bcls (S.vtx a) (S.vtx b) := by
  unfold tcls; rw [S.tlev_tri, S.tlev_tri, if_neg (by omega), if_pos (by omega), S.tv_tri, S.tv_tri]

/-- Genuine owners are triangles of the augmented layout. -/
theorem owner_tri {k k' : S.K} {f : (E3 × E3 × E3) × Bool} (h : S.cpar k = some (k', f))
    (g : f.2 = true) : Tri3 (S.compGC k').aug.H f.1 :=
  ((S.cpar_face k k' f h).elim (fun m => (S.compGC k').ofaces_ok f m g) (fun q => q.2)).1

/-- **Class `2` is the bottom corner of the owner.** -/
theorem bind_two_iff {a b : V} (hab : G.Adj a b) (h : S.tri a ≠ S.tri b) (hl : S.L b = S.L a + 1) :
    (S.tcls (S.tri a) (S.tri b)).val = 2 ↔
      ∃ k' f, S.cpar (S.vtx b).1 = some (k', f) ∧ S.vtx a = (k', corner3 f.1 0) := by
  rw [S.tcls_bind h hl]
  obtain ⟨k', f, p, r, e, gen⟩ := S.bind_model hab h hl
  obtain ⟨rs, rg⟩ := S.role_spec p ⟨r, e, gen⟩
  unfold bcls
  simp only
  constructor
  · intro h2
    have : S.role (S.vtx a) (S.vtx b).1 = 0 := Fin.ext (by omega)
    rw [this] at rs
    exact ⟨k', f, p, rs⟩
  · rintro ⟨k'', f', p', e'⟩
    rw [p] at p'
    cases p'
    by_contra hne
    have r0 : S.role (S.vtx a) (S.vtx b).1 ≠ 0 := fun q => hne (by rw [q]; rfl)
    have tri := S.owner_tri p (rg r0)
    have e2 : corner3 f.1 0 = corner3 f.1 (S.role (S.vtx a) (S.vtx b).1) := by
      have := e'.symm.trans rs
      simp only [Prod.mk.injEq] at this
      exact this.2
    obtain ⟨t1, t2⟩ := tri
    generalize S.role (S.vtx a) (S.vtx b).1 = q at e2 r0
    fin_cases q
    · exact r0 rfl
    · simp only [corner3] at e2; rw [e2] at t1; omega
    · simp only [corner3] at e2; rw [e2] at t1; omega

end Setup
end Q33.PhaseC
