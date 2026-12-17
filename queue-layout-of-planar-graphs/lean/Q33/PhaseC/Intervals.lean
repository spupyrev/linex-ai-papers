import Q33.PhaseC.BlockCut

/-!
# Two directed intervals from the three blocks (`lem:multi-p3t`)

The start block has the order lower then upper. In the next two blocks
every upper incidence precedes every lower one. Edges on the preceding
level impose no order constraints, but are retained in the link.
-/
namespace Q33.PhaseC.Setup.Creator
open SimpleGraph Classical PhaseB
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Setup V G} {u : S.T} (N : S.Creator u)

/-- The lower-to-upper transition is in block `j`. The upper-to-lower
transition can be in either of the two remaining blocks. -/
structure Pattern (j : Fin 3) : Prop where
  pivot : N.Pivot j
  later : ∀ e f, S.tri e.fst = u → S.tri f.fst = u → N.block e ≠ j → N.block f = N.block e →
    S.IsT e.fst e.snd → S.IsM f.fst f.snd → N.raw e < N.raw f
  middle : (∀ e, S.tri e.fst = u → N.block e = j+1 → ¬ S.IsM e.fst e.snd) ∨
    (∀ e, S.tri e.fst = u → N.block e = j+2 → ¬ S.IsT e.fst e.snd)

theorem rotated_TM {j : Fin 3} (p : N.Pattern j)
    {e f : G.Dart} (te : S.tri e.fst = u) (tf : S.tri f.fst = u)
    (t : S.IsT e.fst e.snd) (m : S.IsM f.fst f.snd) : N.Rotated j e f := by
  have sep : N.block e = j+2 → N.block f ≠ j+1 := by
    intro h g
    exact p.middle.elim (fun no => no _ tf g m) (fun no => no _ te h t)
  have order : ∀ j a b : Fin 3, (a = j+2 → b ≠ j+1) →
      (¬a < j ∧ (b < j ∨ b = j)) ∨
      ((a < j ↔ b < j ∨ b = j) ∧ (a < b ∨ (a ≠ j ∧ b = a))) := by decide
  unfold Rotated Front
  have no : ¬ S.IsM e.fst e.snd := S.not_TM t
  simp only [no, m, and_false, and_true, or_false]
  rcases order j _ _ sep with h|⟨eq, h|⟨a,b⟩⟩
  · exact .inl h
  · exact .inr ⟨eq, Prod.Lex.left _ _ h⟩
  · exact .inr ⟨eq, p.later _ _ te tf a b t m⟩

/-- The separator at the end of the upper interval, including the case in
which the interval is empty. -/
noncomputable def limit (st : ℕ) : ℕ :=
  (Finset.univ.filter (fun e : G.Dart => S.tri e.fst = u ∧ S.IsT e.fst e.snd)).sup
    (fun e => N.shifted st e + 1)

theorem top_lt (st : ℕ) {e : G.Dart} (te : S.tri e.fst = u) (t : S.IsT e.fst e.snd) :
    N.shifted st e < N.limit st :=
  Finset.le_sup (f := fun e => N.shifted st e + 1)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, te, t⟩)

theorem low_le {st : ℕ} {j : Fin 3} (p : N.Pattern j) (r : N.Realizes j st)
    {f : G.Dart} (tf : S.tri f.fst = u) (m : S.IsM f.fst f.snd) :
    N.limit st ≤ N.shifted st f := by
  apply Finset.sup_le
  intro e he
  obtain ⟨_, te, t⟩ := Finset.mem_filter.mp he
  exact (r.2 _ _ ⟨te, .inl t⟩ ⟨tf, .inr m⟩).mpr (N.rotated_TM p te tf t m)

def Neighbor (S : Setup V G) (u : S.T) (e : G.Dart) : Prop :=
  S.tri e.fst = u ∧ S.tri e.snd ≠ u ∧ S.L e.snd = S.tlev u

theorem neighbor_active {e : G.Dart} (h : Neighbor S u e) : Active S u e := by
  obtain ⟨t, n, l⟩ := h
  have ne := t.trans_ne n.symm
  have le : S.L e.snd = S.L e.fst := by rw [l, ← t, S.tlev_tri]
  refine ⟨t, ?_⟩
  rcases lt_or_gt_of_ne (fun eq => ne (S.pos_inj eq)) with p|p
  · exact .inl (.inl ⟨ne, le, p⟩)
  · exact .inr (.inl ⟨ne, le, p⟩)

/-- Side in which a dart is read. -/
def Mark (S : Setup V G) (X : Side) (e : G.Dart) : Prop :=
  match X with
  | .t => S.IsT e.fst e.snd
  | .mb => S.IsM e.fst e.snd

def Reads (j : Fin 3) (X : Side) (e f : G.Dart) : Prop :=
  match X with
  | .t => N.Rotated j e f
  | .mb => N.Rotated j f e

theorem reads_iff {st : ℕ} {j : Fin 3} (r : N.Realizes j st)
    {a b c d : V} (ab : G.Adj a b) (cd : G.Adj c d)
    (h : Neighbor S u ⟨(a,b),ab⟩) (h' : Neighbor S u ⟨(c,d),cd⟩) (X : Side) :
    N.Reads j X ⟨(a,b),ab⟩ ⟨(c,d),cd⟩ ↔ Earlier (N.key st) X a b c d := by
  have ae := neighbor_active h
  have af := neighbor_active h'
  cases X <;> simp only [Reads, Earlier, N.key_eq st ab, N.key_eq st cd,
    r.2 _ _ ae af, r.2 _ _ af ae]

theorem mark_iff {st : ℕ} {j : Fin 3} (p : N.Pattern j) (r : N.Realizes j st)
    {a b : V} (ab : G.Adj a b) (h : Neighbor S u ⟨(a,b),ab⟩) (X : Side) :
    Mark S X ⟨(a,b),ab⟩ ↔ OnSide (N.key st) (N.limit st) X a b := by
  rcases (neighbor_active h).2 with t|m
  · have lt := N.top_lt st h.1 t
    have no : ¬ S.IsM a b := S.not_TM t
    change S.IsT a b at t
    cases X <;> simp [Mark, OnSide, N.key_eq st ab, t, no, lt, not_le.mpr lt]
  · have le := N.low_le p r h.1 m
    have no : ¬ S.IsT a b := fun t => S.not_TM t m
    change S.IsM a b at m
    cases X <;> simp [Mark, OnSide, N.key_eq st ab, m, no, le, not_lt.mpr le]

/-- Relative order of level neighbours in the two traversals. -/
structure LevelOrder (j : Fin 3) : Prop where
  contig : ∀ X e f g, Neighbor S u e → Neighbor S u f → Neighbor S u g →
    S.tri g.snd = S.tri e.snd → Mark S X g → N.Reads j X e f → N.Reads j X f g →
    S.tri f.snd = S.tri e.snd
  sorted : ∀ X a b c d (ab : G.Adj a b) (cd : G.Adj c d),
    Neighbor S u ⟨(a,b),ab⟩ → Neighbor S u ⟨(c,d),cd⟩ →
    S.tcls u (S.tri d) = S.tcls u (S.tri b) → S.tri b ≠ S.tri d →
    Mark S X ⟨(c,d),cd⟩ → N.Reads j X ⟨(a,b),ab⟩ ⟨(c,d),cd⟩ → S.pos (S.tri b) < S.pos (S.tri d)

/-- The local link follows from the two block properties. -/
theorem slot_link {st : ℕ} {j : Fin 3} (p : N.Pattern j) (r : N.Realizes j st)
    (o : N.LevelOrder j) : S.Link u (N.key st) (N.limit st) where
  inj := N.key_inj r.1
  arc := N.key_arc r.1
  upper a b ab ta t := by
    rw [N.key_eq st ab]; exact N.top_lt (e := ⟨(a,b), ab⟩) st ta t
  lower a b ab ta m := by
    rw [N.key_eq st ab]; exact N.low_le (f := ⟨(a,b), ab⟩) p r ta m
  contig X a b c d e f ab cd ef ta tc te nb nd lb ld tf h₁ h₂ mem := by
    have x : Neighbor S u ⟨(a,b),ab⟩ := ⟨ta, nb, lb⟩
    have y : Neighbor S u ⟨(c,d),cd⟩ := ⟨tc, nd, ld⟩
    have z : Neighbor S u ⟨(e,f),ef⟩ := ⟨te, tf.trans_ne nb, (S.same_level tf).trans lb⟩
    exact o.contig X _ _ _ x y z tf ((N.mark_iff p r ef z X).mpr mem)
      ((N.reads_iff r ab cd x y X).mpr h₁) ((N.reads_iff r cd ef y z X).mpr h₂)
  level X a b c d ab cd ta tc nb nd lb ld cl ne mem lt := by
    have x : Neighbor S u ⟨(a,b),ab⟩ := ⟨ta, nb.symm, lb⟩
    have y : Neighbor S u ⟨(c,d),cd⟩ := ⟨tc, nd.symm, ld⟩
    exact o.sorted X a b c d ab cd x y cl ne ((N.mark_iff p r cd y X).mpr mem)
      ((N.reads_iff r ab cd x y X).mpr lt)
  sector := N.realized_sector r
  outer hz := absurd hz (by rw [N.tlev_eq]; omega)

end Q33.PhaseC.Setup.Creator
