import Q33.PhaseC.TwoCorners

/-!
# The common child order and the port data (`sec:new-assignment`, `thm:main`)
-/
namespace Q33.PhaseC.Setup
open SimpleGraph Classical P3T
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Setup V G}
    {i : Fin 3} {x y p : S.K} {a b c d : V} {f : Triangle × Bool}

theorem Contact.bridge {A : {t : DTree G // S.IsRoot t}} (h : S.Contact i (some A) a b)
    {u : S.T} (src : S.tri a = u) : S.Bridge u A.1 ⟨(a,b),h.1⟩ :=
  ⟨src,h.2.2.1,A.2,h.2.2.2.1⟩

theorem Contact.not_bottom (h : S.Contact i x a b) (h' : S.Contact 0 x c d)
    (hp : S.cpar x = some (p,f)) (nz : i ≠ 0) : S.tri a ≠ S.tri c := by
  intro eq
  have z := S.vtx_tri (S.tri_eq eq)
  rw [(h.at_corner hp).1,(h'.at_corner hp).1] at z
  have he := congrArg (S.compGC p).aug.H (Prod.mk.inj z).2
  obtain ⟨h1,h2⟩ := S.owner_tri hp ((h.at_corner hp).2 nz)
  fin_cases i
  · exact nz rfl
  · change (S.compGC p).aug.H f.1.2.1 = (S.compGC p).aug.H f.1.1 at he
    omega
  · change (S.compGC p).aug.H f.1.2.2 = (S.compGC p).aug.H f.1.1 at he
    omega

variable (S) (key : S.T → V → V → ℕ)
    (num : ∀ u, 0 < S.tlev u → ∃ N : S.Creator u, N.Numbering (key u))

include num in
theorem common_owner (eq : S.ownerKey x = S.ownerKey y) (bx : S.Hit 0 x) (by' : S.Hit 0 y)
    (before : S.Before (S.FullKey key) i x y) : S.Before (S.FullKey key) 0 x y := by
  by_cases nz : i = 0
  · rwa [nz] at before
  obtain ⟨a,b,c,d,h,g,lt⟩ := before
  obtain ⟨a',b',h'⟩ := S.exists_first (S.FullKey key) bx
  obtain ⟨c',d',g'⟩ := S.exists_first (S.FullKey key) by'
  refine ⟨a',b',c',d',h',g',?_⟩
  have diff : x ≠ y := by
    rintro rfl
    exact not_le_of_gt lt (g.2 _ _ h.1)
  obtain ⟨f,hp,_⟩ := S.contact_corner h.1
  obtain ⟨f',hq,_⟩ := S.contact_corner g.1
  simp [ownerKey,hp,hq] at eq
  rw [← eq.1] at hq
  have hi := g.1.corner_tri h.1 hq hp (by rw [eq.2])
  have hb := g'.1.corner_tri h'.1 hq hp (by rw [eq.2])
  have ne := g.1.not_bottom g'.1 hq nz
  obtain ⟨N,nu⟩ := num (S.tri c) (by rw [S.tlev_tri]; exact g.1.2.1)
  obtain ⟨M,mu⟩ := num (S.tri c') (by rw [S.tlev_tri]; exact g'.1.2.1)
  rw [stepIndex_lt,if_neg nz,S.full_key key g.1.2.1,S.full_key key h.1.2.1,hi] at lt
  rw [stepIndex_lt,if_pos rfl,S.full_key key h'.1.2.1,S.full_key key g'.1.2.1,hb]
  cases x with
  | none => exact (Nat.not_lt_zero _ (S.contact_level h.1)).elim
  | some X =>
    cases y with
    | none => exact (Nat.not_lt_zero _ (S.contact_level g.1)).elim
    | some Y =>
      exact N.clockwise M ne nu mu (g.1.bridge rfl) (g'.1.bridge rfl) (h.1.bridge hi) (h'.1.bridge hb)
        (fun e => diff (congrArg some (Subtype.ext e.symm)))
        (.inl ⟨g.1.lower nz,h.1.lower nz,g'.1.upper,h'.1.upper⟩) lt

/-- The three local lists are compatible within each owner and respect
the lexicographic order between different owners (`lem:multi-p3t`). -/
theorem corner_orders : S.CornerOrders :=
  fun k n => ⟨fun _ _ _ => S.common_owner k n,fun _ _ _ _ _ _ => S.distinct_owners k n⟩

include S in
/-- Assemble the rotations and the common order for `lem:new-admissible-ports`. -/
theorem ports : Nonempty (PhaseB.Ports G) := by
  obtain ⟨_, ⟨D⟩⟩ := S.walk_of_orders S.slot_orders S.corner_orders
  exact ⟨D.toPorts⟩

end Q33.PhaseC.Setup
