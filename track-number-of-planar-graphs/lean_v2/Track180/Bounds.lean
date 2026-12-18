import Track180.Cliques

/-!
# The k-tree bounds (`thm:upper`, parts (a) and (b))

Start with the three-track layout of a tree. Each application of
`Board.iterate` multiplies the number of tracks by `c + 2` and gives
`c * (c + 1)` ordered clique classes for the next step.
-/
namespace Track180
open Forest

/-- The pair (tracks, clique classes) for positive treewidth. -/
def bounds : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | 1 => (3,2)
  | k+2 =>
    let (t,c) := bounds (k+1)
    ((c+2)*t,(c+1)*c)

private def Witness (k : ℕ) (tc : ℕ × ℕ) : Prop :=
  tc.2 % 2 = 0 ∧ ∃ (A B P K : Type) (_ : LinearOrder P) (_ : LinearOrder K)
    (L : Board A B P K tc.1 tc.2), Supply L.has k ∧ Board.Complete L.has L.line

private theorem witness (k : ℕ) : Witness (k+1) (bounds (k+1)) := by
  induction k with
  | zero => exact ⟨rfl,_,_,_,_,inferInstance,inferInstance,base,supply,complete⟩
  | succ k ih =>
    obtain ⟨even,A,B,P,K,o,m,L,g,h⟩ := ih
    rw [bounds]
    refine ⟨?_,_,_,_,_,inferInstance,inferInstance,L.iterate even,L.supply g,L.complete h⟩
    simp only [Nat.mul_mod,even,Nat.mul_zero,Nat.zero_mod]

variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- The recurrence following Theorem 1, for every positive k. -/
theorem ktree_tracks {k : ℕ} (pos : 0 < k) (g : KTree G k) :
    ∃ T : TrackLayout G (bounds k).1, CliqueClasses T (bounds k).2 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  obtain ⟨_,A,B,P,K,o,n,L,h,t⟩ := witness m
  exact g.layout L h t

/-- Theorem 1(a), including the six ordered clique classes. -/
theorem two_classes (g : KTree G 2) : ∃ L : TrackLayout G 12, CliqueClasses L 6 :=
  ktree_tracks (by decide) g

/-- Theorem 1(a). Every 2-tree has a layout on at most 12 tracks. -/
theorem two_tracks (g : KTree G 2) : Nonempty (TrackLayout G 12) :=
  (two_classes g).nonempty

/-- Theorem 1(b). Every 3-tree has a layout on at most 96 tracks. -/
theorem three_tracks (g : KTree G 3) : Nonempty (TrackLayout G 96) :=
  (ktree_tracks (by decide) g).nonempty

/-- The 4-tree example after `thm:upper`, with 44 word colours and 96 local tracks. -/
theorem four_tracks (g : KTree G 4) : Nonempty (TrackLayout G 4224) :=
  (ktree_tracks (by decide) g).nonempty

end Track180
