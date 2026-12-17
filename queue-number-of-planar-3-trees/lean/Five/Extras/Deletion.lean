import Five.Realization

/-! ## Checking the exact deletions, lines 618–621 -/
namespace Five.Tree
open QueueProof.Stacking

theorem deleted {f : Face} {i c} (h : corner f i = .inl c) :
    drop (corner f i) = none := by rw [h]; rfl

variable {m d : ℕ}
abbrev End (m d : ℕ) := Corner (Node m d)

/-- Lines 618–621. A joining edge is directed here from the next s
to the t in the preceding copy. -/
def bridge (a b : End m d) :=
  ∃ (i : Fin m) (h : i.val ≠ 0), a = .inr (point i d false) ∧
    b = .inr (point (previous i h) d true)

def kept (a b : End m d) := ∃ (i : Fin m) (u v : W d),
  a = atCopy i u ∧ b = atCopy i v ∧ (H d).Adj u v

theorem kept.symm {a b : End m d} (h : kept a b) : kept b a := by
  obtain ⟨i,u,v,l,r,e⟩ := h
  exact ⟨i,v,u,r,l,e.symm⟩

theorem notBridge (i : Fin m) (u v : W d) : ¬ bridge (atCopy i u) (atCopy i v) := by
  rintro ⟨j,h,x,y⟩
  cases u <;> cases v <;> simp [point,atCopy] at x y
  have z : j = previous j h := x.1.symm.trans y.1
  have p := congrArg Fin.val z
  simp [previous] at p
  omega

theorem realizedCorner {f} (l : depth f < d) (j) : ∃ v : W d, val v = corner f j := by
  cases h : corner f j with
  | inl c => exact ⟨.inl c,rfl⟩
  | inr x => exact ⟨.inr ⟨x,(earlier h).le.trans l⟩,rfl⟩

theorem keptHead (i : Fin m) (f) (l : depth f < d) {b}
    (h : (side i f l).has b) : kept (.inr (i,head f l)) b := by
  have r : ∃ k, readAt (side i f l) k = b := by
    rcases h with h|h|h
    · exact ⟨0,h.symm⟩
    · exact ⟨1,h.symm⟩
    exact ⟨2,h.symm⟩
  obtain ⟨k,rfl⟩ := r
  obtain ⟨j,rfl⟩ := Finite.surjective_of_injective (index_inj f) k
  obtain ⟨v,t⟩ := realizedCorner l j
  refine ⟨i,.inr (head f l),v,rfl,?_,?_⟩
  · rw [slot_eq,← t,image_val]
  change full.Adj (.inr (.head f)) (val v)
  rw [t]
  exact (link (.stack f j)).symm

theorem keptBase (i : Fin m) (c b : Bool) :
    kept (.inr (point i d b)) (.inl (pole c)) :=
  ⟨i,.inr (base _ b),.inl c,rfl,rfl,(link (.base c b)).symm⟩

theorem classify (i : Fin m) (v : V d) {b} (h : (faceAt (i,v)).has b)
    (old : b ≠ .inl 2) (n : ¬ bridge (.inr (i,v)) b) : kept (.inr (i,v)) b := by
  rcases v with ⟨u|f,l⟩
  · cases u
    · rw [faceAt] at h
      split at h
      · rcases h with rfl|rfl|e
        · exact keptBase i false _
        · exact keptBase i true _
        exact (old e).elim
      · rename_i p
        rcases h with rfl|rfl|e
        · exact keptBase i false _
        · exact keptBase i true _
        exact (n ⟨i,p,rfl,e⟩).elim
    rw [faceAt] at h
    rcases h with rfl|rfl|rfl
    · exact keptBase i false _
    · exact keptBase i true _
    exact ⟨i,.inr (base _ true),.inr (base _ false),rfl,rfl,(link .st).symm⟩
  exact keptHead i f l h

theorem keptOfJoin (pos : 0 < m) {a b : End m d} (h : joins faceAt a b)
    (ne : a ≠ b) (x : a ≠ .inl 2) (y : b ≠ .inl 2) (n : ¬ bridge a b) : kept a b := by
  rcases a with j|⟨i,v⟩
  · cases b with
    | inr => contradiction
    | inl k =>
      have other : (j = 0 ∧ k = 1) ∨ (j = 1 ∧ k = 0) := by
        have p : j ≠ 2 := fun t => x (congrArg _ t)
        have q : k ≠ 2 := fun t => y (congrArg _ t)
        have r : j ≠ k := fun t => ne (congrArg _ t)
        omega
      have uv : kept (m := m) (d := d) (.inl 0) (.inl 1) :=
        ⟨⟨0,pos⟩,.inl false,.inl true,rfl,rfl,link .poles⟩
      rcases other with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact uv
      exact uv.symm
  exact classify i v h y n

/-- Lines 618–621. An edge remains after exactly the specified deletions
if and only if it belongs to one of the copies of H_d. -/
theorem afterDeletion (pos : 0 < m) (a b : End m d) :
    kept a b ↔ (ambient m d).Adj a b ∧ a ≠ .inl 2 ∧ b ≠ .inl 2 ∧ ¬ bridge a b ∧ ¬ bridge b a := by
  constructor
  · rintro ⟨i,u,v,rfl,rfl,e⟩
    have old (w : W d) : atCopy i w ≠ .inl 2 := by
      rcases w with c|w
      · cases c <;> simp [atCopy,pole]
      simp [atCopy]
    exact ⟨transfer i e,old _,old _,notBridge _ _ _,notBridge _ _ _⟩
  rintro ⟨e,x,y,n,r⟩
  exact e.2.elim (fun h => keptOfJoin pos h e.ne x y n)
    (fun h => (keptOfJoin pos h e.ne.symm y x r).symm)
end Five.Tree
