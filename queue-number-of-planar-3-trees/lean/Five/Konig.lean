import Five.Ramsey

/-! ## König's infinity lemma for levels with restriction maps (lines 656–659) -/
namespace Five
variable {Ω : ℕ → Type} [∀ n, Finite (Ω n)]

/-- Lines 656–659. Mark a state if arbitrarily late chosen states
restrict to it. At each level a marked state has a marked successor
by finite pigeonhole. No surjectivity of restriction is assumed. -/
theorem konig (pick : ∀ n, Ω n) (res : ∀ {i j}, i ≤ j → Ω j → Ω i)
    (comp : ∀ {i j k} (p : i ≤ j) (q : j ≤ k) (x : Ω k), res p (res q x) = res (p.trans q) x) :
    ∃ w : ∀ n, Ω n, ∀ n, res (Nat.le_succ n) (w (n+1)) = w n := by
  classical
  let atLevel (n k : ℕ) : Ω n := if h : n ≤ k then res h (pick k) else pick n
  let good (n : ℕ) (x : Ω n) := {k | n ≤ k ∧ atLevel n k = x}.Infinite
  have first : ∃ x, good 0 x := by
    obtain ⟨x,_,s⟩ := infiniteFibre (Set.infinite_univ (α := ℕ)) Set.finite_univ (atLevel 0)
      (fun _ _ => trivial)
    exact ⟨x,s.mono (fun _ h => ⟨Nat.zero_le _,h.2⟩)⟩
  have next (n) (x : Subtype (good n)) : ∃ y : Subtype (good (n+1)),
      res (Nat.le_succ n) y.val = x.val := by
    have h : {k | n ≤ k ∧ atLevel n k = x.val}.Infinite := x.property
    obtain ⟨y,_,s⟩ := infiniteFibre (h.diff (Set.finite_singleton n)) Set.finite_univ
      (atLevel (n+1)) (fun _ _ => trivial)
    have g : good (n+1) y := by
      apply s.mono
      rintro k ⟨⟨⟨l,_⟩,r⟩,e⟩
      exact ⟨lt_of_le_of_ne l (Ne.symm (show k ≠ n from r)),e⟩
    obtain ⟨k,⟨⟨l,a⟩,r⟩,b⟩ := s.nonempty
    have t : n+1 ≤ k := lt_of_le_of_ne l (Ne.symm (show k ≠ n from r))
    simp only [atLevel,dif_pos l,dif_pos t] at a b
    exact ⟨⟨y,g⟩,by change res _ y = _; rw [← b,comp]; exact a⟩
  choose step rule using next
  obtain ⟨x,h⟩ := first
  let branch : ∀ n, Subtype (good n) := Nat.rec ⟨x,h⟩ step
  exact ⟨fun n => (branch n).val,fun n => rule n (branch n)⟩

end Five
