import Q33.PhaseC.SlotBlocks

/-!
# Comparing different blocks in each traversal
-/
namespace Q33.PhaseC.Setup.Creator
open SimpleGraph Classical P3T PhaseB
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Setup V G} {u : S.T} (N : S.Creator u)

def AfterCut (t a b : Fin 3) : Prop :=
  (¬ a < t ∧ b < t) ∨ ((a < t ↔ b < t) ∧ a < b)

def BeforeCut (t a b : Fin 3) : Prop :=
  (¬ b ≤ t ∧ a ≤ t) ∨ ((b ≤ t ↔ a ≤ t) ∧ b < a)

theorem upper_read {e f : G.Dart} {j : Fin 3} (me : Mark S .t e) (mf : Mark S .t f)
    (r : N.Reads j .t e f) :
    (N.block e = N.block f ∧ N.raw e < N.raw f) ∨ AfterCut j (N.block e) (N.block f) := by
  simp only [Reads, Rotated, Front, show ¬ S.IsM e.fst e.snd from S.not_TM me,
    show ¬ S.IsM f.fst f.snd from S.not_TM mf, and_false, or_false] at r
  rcases r with h|⟨eq,lt⟩
  · exact .inr (.inl h)
  rcases (N.block_mono lt).eq_or_lt with h|h
  · exact .inl ⟨h,lt⟩
  · exact .inr (.inr ⟨eq,h⟩)

theorem lower_read {e f : G.Dart} {j : Fin 3} (me : Mark S .mb e) (mf : Mark S .mb f)
    (r : N.Reads j .mb e f) :
    (N.block e = N.block f ∧ N.raw f < N.raw e) ∨ BeforeCut j (N.block e) (N.block f) := by
  simp only [Reads, Rotated, Front, show S.IsM e.fst e.snd from me, show S.IsM f.fst f.snd from mf,
    and_true, ← le_iff_lt_or_eq] at r
  rcases r with h|⟨eq,lt⟩
  · exact .inr (.inl h)
  rcases (N.block_mono lt).eq_or_lt with h|h
  · exact .inl ⟨h.symm,lt⟩
  · exact .inr (.inr ⟨eq,h⟩)

private theorem offsets (b a d : Fin 3) (r : AfterCut b a d) :
    (a = b ∧ d = b+1) ∨ (a = b ∧ d = b+2) ∨ (a = b+1 ∧ d = b+2) := by
  revert b a d
  unfold AfterCut; decide

private theorem backwards (b a d : Fin 3) (r : BeforeCut b a d) :
    (a = b ∧ d = b+2) ∨ (a = b ∧ d = b+1) ∨ (a = b+2 ∧ d = b+1) := by
  revert b a d
  unfold BeforeCut; decide

variable {c : DTree G} {p : List (Fin 3)} {l r : E3} {i k b : Fin 3}
    (h : SlotRel S.R S.hr0 S.hpar S.L S.t₀ c N.node p l r i k)
    (cy : N.Cycle b) (shape : N.kind (b+1) = 2 ∧ N.kind (b+2) = 3 ∨
      l = r ∧ N.kind (b+1) = 1 ∧ N.kind (b+2) = 2)
include cy shape

theorem start_eq : N.startBlock c l r =
    if S.tracks c r + 2 = S.tracks c l then b+2 else b := by
  unfold startBlock tracks
  dsimp only
  split
  · apply N.pick_kind cy
    rcases shape with hs|⟨rfl,-⟩
    · exact hs.2
    · omega
  · exact N.pick_kind cy cy.1

theorem upper_blocks {a d : Fin 3} (read : AfterCut (N.startBlock c l r) a d) :
    (N.kind a = 3 ∧ S.tracks c r + 2 = S.tracks c l ∧ (N.kind d = 0 ∨ N.kind d = 2)) ∨
    (N.kind d = 3 ∧ S.tracks c r + 2 ≠ S.tracks c l ∧ (N.kind a = 0 ∨ N.kind a = 2)) ∨
    (N.kind a < N.kind d ∧ N.kind d ≠ 3) := by
  rw [N.start_eq cy shape] at read
  have hb := cy.1
  split at read
  · rcases shape with ⟨h1,h2⟩|⟨rfl,-⟩
    · have eq : b+2+1 = b ∧ b+2+2 = b+1 := (by decide : ∀ b : Fin 3, b+2+1 = b ∧ b+2+2 = b+1) b
      rcases offsets _ _ _ read with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        simp (config := {decide := true}) [eq.1, eq.2, hb, h1,h2] <;> omega
    · omega
  · rcases shape with ⟨h1,h2⟩|⟨-,h1,h2⟩ <;>
      rcases offsets _ _ _ read with ⟨ha,hd⟩|⟨ha,hd⟩|⟨ha,hd⟩ <;>
      rw [ha,hd] <;> simp (config := {decide := true}) [hb,h1,h2] <;> omega

include h in
theorem lower_blocks {e f : G.Dart} (te : S.tri e.fst = u) (tf : S.tri f.fst = u)
    (me : Mark S .mb e) (mf : Mark S .mb f)
    (read : BeforeCut (N.startBlock c l r) (N.block e) (N.block f)) :
    (N.kind (N.block e) = 0 ∧ N.kind (N.block f) = 3) ∨
    (N.kind (N.block e) = 0 ∧ N.kind (N.block f) = 2) ∨
    (N.kind (N.block e) = 3 ∧ N.kind (N.block f) = 2) := by
  rw [N.start_eq cy shape] at read
  have hb := cy.1
  have en : N.kind (N.block e) ≠ 1 := fun eq => N.top_upper h cy eq te rfl me
  have fn : N.kind (N.block f) ≠ 1 := fun eq => N.top_upper h cy eq tf rfl mf
  split at read
  next high =>
    have en' : N.kind (N.block e) ≠ 0 := fun eq => N.left_upper h cy eq high te rfl me
    have fn' : N.kind (N.block f) ≠ 0 := fun eq => N.left_upper h cy eq high tf rfl mf
    have eq : b+2+1 = b ∧ b+2+2 = b+1 := (by decide : ∀ b : Fin 3, b+2+1 = b ∧ b+2+2 = b+1) b
    rcases shape with ⟨h1,h2⟩|⟨rfl,-⟩
    · rcases backwards _ _ _ read with ⟨ha,hd⟩|⟨ha,hd⟩|⟨ha,hd⟩ <;>
        simp (config := {decide := true}) [ha,hd,eq.1,eq.2,hb,h1,h2] at en' fn' ⊢
    · omega
  · rcases shape with ⟨h1,h2⟩|⟨-,h1,h2⟩ <;>
      rcases backwards _ _ _ read with ⟨ha,hd⟩|⟨ha,hd⟩|⟨ha,hd⟩ <;>
      simp (config := {decide := true}) [ha,hd,hb,h1,h2] at en fn ⊢

end Q33.PhaseC.Setup.Creator
