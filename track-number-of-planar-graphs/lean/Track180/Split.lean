import Track180.Route

/-!
# Separating the children (`sec:partition`)

The parent function changes at each recursive call. We use Q33's split
facts directly to separate the child interiors from the three walks.
-/
namespace Track180.MapData
open Q33 Q33.PhaseC SimpleGraph Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {M : MapData G} {s : Region G}
  {low : V → Prop} (T : Route M s low) {B : Bdry G} {d : G.Dart}
  {X R₃ Y R₂ T₀ R₁ : Region G} {LX L₃ LY L₂ L₀ L₁ : List G.Dart}

/-- Adapted from Q33.PhaseC.path_not_child. -/
theorem off_legs (h : M.Disk s B.L)
    (d13 : ∀ u, ¬ (T.path d.fst u ∧ T.path (M.R.face d).snd u))
    (d23 : ∀ u, ¬ (T.path d.snd u ∧ T.path (M.R.face d).snd u))
    (hsf : SplitFacts M.R T.zero T.parent s T.out B d X R₃ Y R₂ T₀ R₁ LX L₃ LY L₂ L₀ L₁)
    (sp₃ : Splits M.R s X R₃ LX L₃) (sp₂ : Splits M.R X Y R₂ LY L₂)
    (sp₁ : Splits M.R Y T₀ R₁ L₀ L₁)
    (k : Fin 3) (v : V) (hv : T.legs d v) : ¬ Interior (![R₃,R₁,R₂] k) v := by
  obtain ⟨-, -, -, t, -, VX, -, VY, -, V0, -, mc2, mc1, -⟩ := hsf
  obtain ⟨hX, h₃, -, dis₃, sX, s₃, dL₃, cL₃, dLX, cLX⟩ := sp₃
  obtain ⟨hY, h₂, -, dis₂, sY, s₂, dL₂, cL₂, dLY, cLY⟩ := sp₂
  obtain ⟨hT, h₁, -, dis₁, sT, s₁, dL₁, cL₁, dL₀, cL₀⟩ := sp₁
  have Yd : Y d = 1 := sT d t
  have Xd : X d = 1 := sY d Yd
  have zout : ∀ {Z : G.Dart → F2}, (∀ e, Z e = 1 → s e = 1) → Z M.o = 0 := by
    intro Z sub; rcases F2_cases (Z M.o) with q|q; exact q
    exact absurd (sub _ q) (by rw [h.out]; decide)
  have nz : ∀ {Z : G.Dart → F2} {L : List G.Dart}, Z ∈ Inv M.R → D2 Z = listChain L →
      Z d = 1 → Z M.o = 0 → listChain L ≠ 0 := by
    intro Z L hZ hZL h1 h0 hl
    have kc := inv_ker_const M.R M.conn hZ (LinearMap.mem_ker.mpr (by rw [hZL, hl]))
    have := kc d M.o; rw [h1, h0] at this; exact absurd this (by decide)
  have nX := nz hX dLX Xd (zout sX)
  have nY := nz hY dLY Yd (zout (fun e h => sX e (sY e h)))
  -- a vertex on the boundary of `X` (or of `Y`) is interior to no child
  have offX : ∀ {c : G.Dart}, (c ∈ LX ∨ c.symm ∈ LX) → ∀ k : Fin 3, ¬ Interior (![R₃,R₁,R₂] k) c.fst := by
    intro c hc k hk
    have hb : D2 X c ≠ 0 := by rw [dLX, closed_chain_one' cLX nX hc]; decide
    have nXi := not_int_of_bdry M.R hX hb
    obtain ⟨e, he, xe⟩ := dart_of_bdry M.R hX hb
    fin_cases k
    · exact dis₃ e ⟨xe, hk e he⟩
    · exact nXi (fun e' he' => sY e' (s₁ e' (hk e' he')))
    · exact nXi (fun e' he' => s₂ e' (hk e' he'))
  have offY : ∀ {c : G.Dart}, (c ∈ LY ∨ c.symm ∈ LY) → ¬ Interior (![R₃,R₁,R₂] 1) c.fst ∧
      ¬ Interior (![R₃,R₁,R₂] 2) c.fst := by
    intro c hc
    have hb : D2 Y c ≠ 0 := by rw [dLY, closed_chain_one' cLY nY hc]; decide
    have nYi := not_int_of_bdry M.R hY hb
    obtain ⟨e, he, ye⟩ := dart_of_bdry M.R hY hb
    exact ⟨fun hk => nYi (fun e' he' => s₁ e' (hk e' he')), fun hk => dis₂ e ⟨ye, hk e he⟩⟩
  -- the paths of the new tripod are interior to no child
  have pathDart : ∀ {w v : V}, OnPath T.zero T.parent T.out w v → ∃ e ∈ pathTo T.zero T.parent T.out w, e.fst = v := by
    rintro w v ⟨k, hk, rfl⟩
    have hl : k < (pathTo T.zero T.parent T.out w).length := by rw [pathTo_length]; exact hk
    exact ⟨_, List.getElem_mem hl, (upDarts_get T.parent w _ _ k hl).1⟩
  have hCW : chordOf T.zero T.parent T.out d = revWalk (pathTo T.zero T.parent T.out d.fst) ++
      (d :: pathTo T.zero T.parent T.out d.snd) := rfl
  have f2 : (M.R.face (M.R.face d)).fst = (M.R.face d).snd := face_fst' M.R _
  have hch2 : chord2 T.zero T.parent T.out ((M.R.face ^ 2) d) =
      revWalk (pathTo T.zero T.parent T.out (M.R.face d).snd) ++ [(M.R.face ^ 2) d] := by
    show revWalk (pathTo T.zero T.parent T.out ((M.R.face ^ 2) d).fst) ++ _ = _
    rw [show (M.R.face ^ 2) d = M.R.face (M.R.face d) from rfl, f2]
  have p3X := path3_interior M.R M.conn T.zero T.parent T.out h.inv B h.bd h.out d13 d23 hX dLX cLX sX Xd VX
  have notInt : ∀ k : Fin 3, ∀ v, (∃ i, OnPath T.zero T.parent T.out (corner M.R d i) v) → ¬ Interior (![R₃,R₁,R₂] k) v := by
    intro k v ⟨i, hi⟩
    fin_cases i
    · obtain ⟨e, he, rfl⟩ := pathDart hi
      have : e.symm ∈ chordOf T.zero T.parent T.out d := by
        rw [hCW]; exact List.mem_append_left _ (by rw [mem_revWalk, Dart.symm_symm]; exact he)
      exact offX ((mc1 _ this).elim (fun h => .inr h.1) (fun h => .inl (by simpa using h.1))) k
    · obtain ⟨e, he, rfl⟩ := pathDart hi
      have : e ∈ chordOf T.zero T.parent T.out d := by
        rw [hCW]; exact List.mem_append_right _ (List.mem_cons_of_mem _ he)
      exact offX ((mc1 _ this).elim (fun h => .inl h.1) (fun h => .inr h.1)) k
    · obtain ⟨e, he, rfl⟩ := pathDart hi
      have : e.symm ∈ chord2 T.zero T.parent T.out ((M.R.face ^ 2) d) := by
        rw [hch2]; exact List.mem_append_left _ (by rw [mem_revWalk, Dart.symm_symm]; exact he)
      have oY := offY ((mc2 _ this).elim (fun h => .inr h.1) (fun h => .inl (by simpa using h.1)))
      fin_cases k
      · intro hk
        have iX := p3X e.fst hi
        obtain ⟨e', he'⟩ := M.deg e.fst
        exact dis₃ e' ⟨iX e' he', hk e' he'⟩
      · exact oY.1
      · exact oY.2
  exact notInt k v hv

theorem legs_cut (h : M.Disk s B.L)
    (d13 : ∀ u, ¬ (T.path d.fst u ∧ T.path (M.R.face d).snd u))
    (d23 : ∀ u, ¬ (T.path d.snd u ∧ T.path (M.R.face d).snd u))
    (hsf : SplitFacts M.R T.zero T.parent s T.out B d X R₃ Y R₂ T₀ R₁ LX L₃ LY L₂ L₀ L₁)
    (sp₃ : Splits M.R s X R₃ LX L₃) (sp₂ : Splits M.R X Y R₂ LY L₂)
    (sp₁ : Splits M.R Y T₀ R₁ L₀ L₁) (tf : T₀ = ind (orbit M.R d)) :
    M.Cut s (T.legs d) ![R₃,R₁,R₂] := by
  have off := off_legs T h d13 d23 hsf sp₃ sp₂ sp₁
  obtain ⟨-, -, -, t, -, VX, -, VY, -, V0, -⟩ := hsf
  have part (v : V) := step_partition M.R M.conn T.zero T.parent T.out h.inv B h.bd h.out M.tri
    sp₃ sp₂ sp₁ t tf VX VY V0 (v := v)
  obtain ⟨-, h₃, -, dis₃, sX, s₃, -⟩ := sp₃
  obtain ⟨-, h₂, -, dis₂, sY, s₂, -⟩ := sp₂
  obtain ⟨-, h₁, -, -, -, s₁, -⟩ := sp₁
  refine ⟨fun _ => T.inside,?_,?_,off,?_,?_⟩
  · intro i e a
    fin_cases i
    · exact s₃ e a
    · exact sX e (sY e (s₁ e a))
    · exact sX e (s₂ e a)
  · intro i j e a b
    fin_cases i <;> fin_cases j
    · rfl
    · exact (dis₃ e ⟨sY _ (s₁ _ b),a⟩).elim
    · exact (dis₃ e ⟨s₂ _ b,a⟩).elim
    · exact (dis₃ e ⟨sY _ (s₁ _ a),b⟩).elim
    · rfl
    · exact (dis₂ e ⟨s₁ _ a,b⟩).elim
    · exact (dis₃ e ⟨s₂ _ a,b⟩).elim
    · exact (dis₂ e ⟨s₁ _ b,a⟩).elim
    · rfl
  · intro v hv
    refine or_iff_not_imp_left.mpr fun n => ?_
    rcases part v hv (M.deg v) (fun a => n ⟨0,a⟩) (fun a => n ⟨1,a⟩)
      (fun a => n ⟨2,a⟩) with a|a|a
    · exact ⟨0,a⟩
    · exact ⟨2,a⟩
    · exact ⟨1,a⟩
  · intro i
    fin_cases i
    · exact h₃
    · exact h₁
    · exact h₂

theorem Apart.map {R : Space} {x : Site} {S : Split} (a : Apart R x S)
    (π : Fin 3 → Fin 3) (inj : Function.Injective π) : Apart R x (S ∘ π) :=
  ⟨a.mem,fun i => a.sub (π i),fun i => a.fresh (π i),
    fun _ _ y b c => inj (a.dis _ _ y b c)⟩

end Track180.MapData
