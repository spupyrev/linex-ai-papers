import Q33.PhaseC.FirstEdges
import Q33.PhaseC.SlotBinding

/-!
# Local rotation criteria for `lem:multi-p3t` and `lem:new-structure`

A link is specified one tripod at a time. Its internal child comparisons
are handled separately by the first-edge construction. Reordering siblings
preserves all level-edge comparisons and all five edge classes.
-/

namespace Q33.PhaseC.Setup
open SimpleGraph Classical P3T PhaseB
variable {V : Type} [Fintype V] {G : SimpleGraph V} (S : Setup V G)

theorem reorder_role (r : S.K → ℕ) (x : S.K × E3) (k : S.K) :
    (S.reorder r).role x k = S.role x k := by
  unfold role
  rw [S.reorder_cpar]
  cases S.cpar k with
  | none => rfl
  | some p => cases p; rfl

theorem reorder_cls (r : S.K → ℕ) (s t : S.T) :
    (S.reorder r).tcls s t = S.tcls s t := by
  unfold tcls lcls hx bcls
  simp only [S.reorder_gc, S.reorder_role]
  rfl

theorem reorder_pos (r : S.K → ℕ) {s t : S.T} (h : (S.tv s).1 = (S.tv t).1) :
    (S.reorder r).pos s < (S.reorder r).pos t ↔ S.pos s < S.pos t := by
  rw [(S.reorder r).pos_lt_iff, S.pos_lt_iff]
  have eq := S.reorder_gc r (S.tv s).1
  constructor
  · intro lt
    have l : tlt ((S.reorder r).compGC (S.tv s).1).aug.H (S.tv s).2 (S.tv t).2 :=
      (S.reorder r).vlt_tlt lt h
    rw [eq] at l
    exact .inr ⟨h, l⟩
  · intro lt
    have l := S.vlt_tlt lt h
    rw [← eq] at l
    exact .inr ⟨h, l⟩

theorem comp_edge {a b : V} (e : G.Adj a b) (n : S.tri a ≠ S.tri b)
    (l : S.tlev (S.tri b) = S.tlev (S.tri a)) : (S.tv (S.tri a)).1 = (S.tv (S.tri b)).1 := by
  rw [S.tlev_tri, S.tlev_tri] at l
  rw [S.tv_tri, S.tv_tri]
  exact (S.level_model e n l.symm).1

theorem comp_eq (r : S.K → ℕ) {a b : V} :
    (S.reorder r).tcomp (S.tri a) = (S.reorder r).tcomp (S.tri b) ↔
      (S.vtx a).1 = (S.vtx b).1 := by
  change (S.reorder r).tower.rank (S.tv (S.tri a)).1 =
    (S.reorder r).tower.rank (S.tv (S.tri b)).1 ↔ _
  rw [S.tv_tri, S.tv_tri]
  exact ⟨(S.reorder r).tower.rank_inj _ _, congrArg _⟩

theorem same_level {a c : V} (h : S.tri c = S.tri a) : S.L c = S.L a := by
  rw [← S.tlev_tri, ← S.tlev_tri, h]

variable {κ : Type} [LinearOrder κ]

def Earlier (k : V → V → κ) (X : Side) (a b c d : V) : Prop :=
  match X with
  | .t => k a b < k c d
  | .mb => k c d < k a b

def OnSide (k : V → V → κ) (endK : κ) (X : Side) (a b : V) : Prop :=
  match X with
  | .t => k a b < endK
  | .mb => endK ≤ k a b

def ConvexPort (u : S.T) (k : V → V → κ) (P : Fin 3 → Prop) : Prop :=
  ∀ a b c d e f, S.base.InR a b → S.base.InR c d → S.base.InR e f →
    S.tri a = u → S.tri c = u → S.tri e = u → k a b < k c d → k c d < k e f →
    P (S.path a) → P (S.path e) → P (S.path c)

/-- Local order facts of the walk at a single tripod. -/
structure Link (u : S.T) (k : V → V → κ) (cut : κ) : Prop where
  inj : ∀ a b c d, S.base.InR a b → S.base.InR c d → S.tri a = u → S.tri c = u →
    k a b = k c d → a = c ∧ b = d
  arc : ∀ p, S.ConvexPort u k (· = p) ∨ S.ConvexPort u k (· ≠ p)
  upper : ∀ a b, G.Adj a b → S.tri a = u → S.IsT a b → k a b < cut
  lower : ∀ a b, G.Adj a b → S.tri a = u → S.IsM a b → cut ≤ k a b
  contig : ∀ X a b c d e f, G.Adj a b → G.Adj c d → G.Adj e f →
    S.tri a = u → S.tri c = u → S.tri e = u → S.tri b ≠ u → S.tri d ≠ u →
    S.L b = S.tlev u → S.L d = S.tlev u → S.tri f = S.tri b →
    Earlier k X a b c d → Earlier k X c d e f → OnSide k cut X e f → S.tri d = S.tri b
  level : ∀ X a b c d, G.Adj a b → G.Adj c d → S.tri a = u → S.tri c = u →
    u ≠ S.tri b → u ≠ S.tri d → S.L b = S.tlev u → S.L d = S.tlev u →
    S.tcls u (S.tri d) = S.tcls u (S.tri b) → S.tri b ≠ S.tri d →
    OnSide k cut X c d → Earlier k X a b c d → S.pos (S.tri b) < S.pos (S.tri d)
  sector : ∀ a b c d e f, G.Adj a b → G.Adj c d → G.Adj e f →
    S.tri a = u → S.tri c = u → S.tri e = u → S.tri d ≠ u →
    S.L b = S.tlev u + 1 → S.L f = S.tlev u + 1 → (S.vtx b).1 = (S.vtx f).1 →
    k a b ≤ k c d → k c d ≤ k e f → S.tlev u + 1 ≤ S.L d
  outer : S.tlev u = 0 → ∀ X a b c d, G.Adj a b → G.Adj c d → S.tri a = u → S.tri c = u →
    S.L b = 1 → S.L d = 1 → S.tcls u (S.tri d) = S.tcls u (S.tri b) →
    (S.vtx b).1 ≠ (S.vtx d).1 → OnSide k cut X c d → Earlier k X a b c d →
    S.tower.rank (S.vtx b).1 < S.tower.rank (S.vtx d).1

variable {S} {key : S.T → V → V → κ} {cut : S.T → κ}
    {a b c d : V} {u : S.T} {X : Side}

theorem earlier_kl : kl key X u a b c d ↔ Earlier (key u) X a b c d := by cases X <;> rfl

theorem onSide_inI : inI key cut X u a b ↔ OnSide (key u) (cut u) X a b := by cases X <;> rfl

theorem Link.contact_side {i : Fin 3} {x : S.K} (L : S.Link u (key u) (cut u))
    (h : S.Contact i x a b) (ha : S.tri a = u) :
    inI key cut X u a b ↔ (X = .t ↔ i = 0) := by
  obtain ⟨e, -, l, -, cls⟩ := h
  by_cases hi : i = 0
  · have lt := L.upper a b e ha (.inr ⟨l, by rw [cls, hi]; rfl⟩)
    cases X <;> simp [inI, hi, lt, not_le.mpr lt]
  · have le := L.lower a b e ha (.inr ⟨l, by omega⟩)
    cases X <;> simp [inI, hi, le, not_lt.mpr le]

theorem step_lt_kl {i : Fin 3} (hi : X = .t ↔ i = 0) (ha : S.tri a = u) (hc : S.tri c = u) :
    stepIndex (fun v w => key (S.tri v) v w) i a b <
      stepIndex (fun v w => key (S.tri v) v w) i c d ↔ kl key X u a b c d := by
  rw [stepIndex_lt]
  simp only [ha, hc, ← hi]
  cases X <;> simp [kl]

/-- A minimum in a binding queue is the first contact with its component.
Reordering siblings preserves both class and component equality. -/
theorem Link.of_min {i : Fin 3} (L : S.Link u (key u) (cut u))
    (h : S.Contact i (S.vtx b).1 a b) (ha : S.tri a = u) (hi : X = .t ↔ i = 0)
    (r : S.K → ℕ) {q : Fin 5} (hq : q.val = 2 + i.val)
    (m : ∀ c d, G.Adj c d → S.tri c = u → S.tlev (S.tri d) = S.tlev u + 1 →
      (S.reorder r).tcomp (S.tri d) = (S.reorder r).tcomp (S.tri b) →
      (S.reorder r).tcls (S.tri c) (S.tri d) = q →
      inI key cut X u c d → kle key X u a b c d) :
    S.First (fun v w => key (S.tri v) v w) i (S.vtx b).1 a b := by
  refine ⟨h, ?_⟩
  intro c d h'
  have hc := (S.contact_tri h h').trans ha
  have mem := (L.contact_side h' hc).mpr hi
  obtain ⟨e, -, l, eq, cl⟩ := h'
  have lev : S.tlev (S.tri d) = S.tlev u + 1 := by rw [← hc, S.tlev_tri, S.tlev_tri, l]
  have cls : (S.reorder r).tcls (S.tri c) (S.tri d) = q := by
    rw [S.reorder_cls]
    exact Fin.ext (cl.trans hq.symm)
  have le := m c d e hc lev ((S.comp_eq r).mpr eq) cls mem
  rw [← not_lt, step_lt_kl hi hc ha]
  cases X <;> exact not_lt.mpr le

/-- **Assembly of the rotations.** The two first-edge comparisons and the
local links give all fields of `WalkData` simultaneously. -/
theorem walk_of_links (L : ∀ u, S.Link u (key u) (cut u))
    (C : S.Comparisons (fun a b => key (S.tri a) a b)) :
    ∃ r : S.K → ℕ, Nonempty (WalkData (S.reorder r).base κ) := by
  obtain ⟨r, outer, inner⟩ := S.first_order _ C
  refine ⟨r, ⟨{
    key := key
    endK := cut
    inj := fun u => (L u).inj
    arc := fun u => (L u).arc
    level_t := ?_
    level_mb := ?_
    binding_t := ?_
    binding_mb := ?_
    level_contig := ?_
    level_first := ?_
    binding_first := ?_
    sector := ?_ }⟩⟩
  · intro a b e n cl pos
    change ((S.reorder r).tcls (S.tri a) (S.tri b)).val < 2 at cl
    rw [S.reorder_cls, S.tcls_lt2] at cl
    have same := S.comp_edge e n cl.symm
    exact (L _).upper a b e rfl (.inl ⟨n, by rw [← S.tlev_tri, ← S.tlev_tri, cl],
      (S.reorder_pos r same).mp pos⟩)
  · intro a b e n cl pos
    change ((S.reorder r).tcls (S.tri a) (S.tri b)).val < 2 at cl
    rw [S.reorder_cls, S.tcls_lt2] at cl
    have same := S.comp_edge e n cl.symm
    exact (L _).lower a b e rfl (.inl ⟨n, by rw [← S.tlev_tri, ← S.tlev_tri, cl],
      (S.reorder_pos r same.symm).mp pos⟩)
  · intro a b e l cl
    change S.tlev (S.tri b) = S.tlev (S.tri a) + 1 at l
    rw [S.tlev_tri, S.tlev_tri] at l
    exact (L _).upper a b e rfl (.inr ⟨l, by rw [← S.reorder_cls r]; exact cl⟩)
  · intro a b e l cl
    change S.tlev (S.tri b) = S.tlev (S.tri a) + 1 at l
    rw [S.tlev_tri, S.tlev_tri] at l
    exact (L _).lower a b e rfl (.inr ⟨l, by rw [← S.reorder_cls r]; exact cl⟩)
  · intro X a b c d e f ab cd ef tc te nb nd lb ld tf h₁ h₂ mem
    exact (L (S.tri a)).contig X a b c d e f ab cd ef rfl tc te nb nd
      (by rw [← S.tlev_tri]; exact lb) (by rw [← S.tlev_tri]; exact ld) tf
      (earlier_kl.mp h₁) (earlier_kl.mp h₂) (onSide_inI.mp mem)
  · intro X a b c d ab cd tc nb nd lb ld cl _ ne mem _ _ lt
    change S.tri c = S.tri a at tc
    have ac := S.comp_edge ab nb lb
    have ad := S.comp_edge cd (by rw [tc]; exact nd) (by rw [tc]; exact ld)
    rw [tc] at ad
    apply (S.reorder_pos r (ac.symm.trans ad)).mpr
    change (S.reorder r).tcls (S.tri c) (S.tri d) = (S.reorder r).tcls (S.tri a) (S.tri b) at cl
    rw [S.reorder_cls, S.reorder_cls, tc] at cl
    exact (L (S.tri a)).level X a b c d ab cd rfl tc nb nd
      (by rw [← S.tlev_tri]; exact lb) (by rw [← S.tlev_tri]; exact ld) cl ne
      (onSide_inI.mp mem) (earlier_kl.mp lt)
  · intro X a b c d ab cd tc lb ld cl diff mem ma mc lt
    change S.tri c = S.tri a at tc
    change (S.reorder r).tcls (S.tri c) (S.tri d) = (S.reorder r).tcls (S.tri a) (S.tri b) at cl
    rw [S.reorder_cls, S.reorder_cls] at cl
    change S.tlev (S.tri b) = S.tlev (S.tri a) + 1 at lb
    change S.tlev (S.tri d) = S.tlev (S.tri a) + 1 at ld
    rw [S.tlev_tri b] at lb
    rw [S.tlev_tri d] at ld
    change (S.reorder r).tower.rank (S.tv (S.tri b)).1 < (S.reorder r).tower.rank (S.tv (S.tri d)).1
    rw [S.tv_tri, S.tv_tri]
    by_cases zero : S.tlev (S.tri a) = 0
    · rw [zero] at lb ld
      rw [tc] at cl
      exact outer _ _ ((S.vtx_lev b).symm.trans lb) ((S.vtx_lev d).symm.trans ld)
        ((L _).outer zero X a b c d ab cd rfl tc lb ld cl
          (fun e => diff ((S.comp_eq r).mpr e)) (onSide_inI.mp mem) (earlier_kl.mp lt))
    have la : S.L b = S.L a + 1 := by rwa [S.tlev_tri] at lb
    have lc : S.L d = S.L c + 1 := by rw [ld, ← tc, S.tlev_tri]
    let i := S.role (S.vtx a) (S.vtx b).1
    have hi : (S.tcls (S.tri a) (S.tri b)).val = 2 + i.val := by
      rw [S.tcls_bind (S.bind_ne la) la]; rfl
    have ha : S.Contact i (S.vtx b).1 a b :=
      ⟨ab, by rw [← S.tlev_tri]; exact Nat.pos_of_ne_zero zero, la, rfl, hi⟩
    have hc : S.Contact i (S.vtx d).1 c d :=
      ⟨cd, by rw [← S.tlev_tri, tc]; exact Nat.pos_of_ne_zero zero, lc, rfl, by rwa [cl]⟩
    have side := ((L _).contact_side (X := X) hc tc).mp mem
    have hq : ((S.reorder r).tcls (S.tri a) (S.tri b)).val = 2 + i.val := by
      rwa [S.reorder_cls]
    exact inner i _ _ a b c d ((L _).of_min ha rfl side r hq ma)
      ((L _).of_min hc tc side r hq mc) tc ((step_lt_kl side rfl tc).mpr lt)
  · intro X a b e f c d ab ef te lb lf eq _ _ cd tc nd le₁ le₂
    have he := (S.comp_eq r).mp eq
    have lb' : S.L b = S.tlev (S.tri a) + 1 := by rw [← S.tlev_tri]; exact lb
    have lf' : S.L f = S.tlev (S.tri a) + 1 := by rw [← S.tlev_tri]; exact lf
    change S.tlev (S.tri a) + 1 ≤ S.tlev (S.tri d)
    rw [S.tlev_tri d]
    cases X with
    | t => exact (L _).sector a b c d e f ab cd ef rfl tc te nd lb' lf' he.symm le₁ le₂
    | mb => exact (L _).sector e f c d a b ef cd ab te tc rfl nd lf' lb' he le₂ le₁

end Q33.PhaseC.Setup
