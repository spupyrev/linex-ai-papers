import Q33.PhaseC.RotDist

/-!
# Blocks of the rotation at a tripod

The incidences at the tripod of a node are grouped into three blocks, one for
each child: block `j` holds the darts of child `j` at the vertices of its chord,
and the face dart `φ^j d`. Inside a block, darts are ordered by the position
of their start along the chord, then by the rotation steps to the reversed
incoming chord dart (`klt`).
-/
namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} {G : SimpleGraph V} (R : Rotation G) {r : V} {par : V → V}
  {lay : V → ℕ} (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  (d_out : G.Dart)

section
variable {s : G.Dart → F2} (hrs : ¬ Interior s r) (d : G.Dart) (ch : Fin 3 → DTree G)

/-- The chord of block `j`. -/
noncomputable def bch (j : Fin 3) : List G.Dart := chordOf hr0 hpar hrs ((R.face ^ (j : ℕ)) d)

/-- The tripod vertices along the chord of block `j`. -/
noncomputable def bxs (j : Fin 3) : List V := ((bch R hr0 hpar hrs d j).map fun e => e.fst).tail

/-- The block of a dart. -/
noncomputable def blk (e : G.Dart) : Fin 3 :=
  if h : ∃ j, (ch j).reg e = 1 then Classical.choose h
  else if e = d then 0 else if e = R.face d then 1 else 2

/-- Position of the start of a dart along the chord of its block. -/
noncomputable def vix (e : G.Dart) : ℕ := (bxs R hr0 hpar hrs d (blk R d ch e)).idxOf e.fst

/-- Rotation steps to the reversed incoming chord dart. -/
noncomputable def dst (e : G.Dart) : ℕ :=
  rd R e ((bch R hr0 hpar hrs d (blk R d ch e)).getD (vix R hr0 hpar hrs d ch e) e).symm

/-- The order of the walk around the tripod. -/
def klt (e e' : G.Dart) : Prop :=
  blk R d ch e < blk R d ch e' ∨ (blk R d ch e = blk R d ch e' ∧
    (vix R hr0 hpar hrs d ch e < vix R hr0 hpar hrs d ch e' ∨
      (vix R hr0 hpar hrs d ch e = vix R hr0 hpar hrs d ch e' ∧
        dst R hr0 hpar hrs d ch e < dst R hr0 hpar hrs d ch e')))

theorem klt_irrefl (e : G.Dart) : ¬ klt R hr0 hpar hrs d ch e e := by
  rintro (h|⟨-, h|⟨-, h⟩⟩) <;> exact lt_irrefl _ h

theorem klt_trans {e₁ e₂ e₃ : G.Dart} (h₁ : klt R hr0 hpar hrs d ch e₁ e₂)
    (h₂ : klt R hr0 hpar hrs d ch e₂ e₃) : klt R hr0 hpar hrs d ch e₁ e₃ := by
  unfold klt at *
  rcases h₁ with h₁|⟨b₁, h₁|⟨v₁, h₁⟩⟩ <;> rcases h₂ with h₂|⟨b₂, h₂|⟨v₂, h₂⟩⟩ <;>
    first
    | exact .inl (lt_trans h₁ h₂)
    | exact .inl (b₂ ▸ h₁)
    | exact .inl (b₁ ▸ h₂)
    | exact .inr ⟨b₁.trans b₂, .inl (lt_trans h₁ h₂)⟩
    | exact .inr ⟨b₁.trans b₂, .inl (v₂ ▸ h₁)⟩
    | exact .inr ⟨b₁.trans b₂, .inl (v₁ ▸ h₂)⟩
    | exact .inr ⟨b₁.trans b₂, .inr ⟨v₁.trans v₂, lt_trans h₁ h₂⟩⟩

end

section
variable [Fintype V]
variable {s : G.Dart → F2} {P : Fin 3 → List G.Dart} {d : G.Dart} {ch : Fin 3 → DTree G}
  (tri3 : ∀ e, (R.face ^ 3) e = e) (hdeg : ∀ v : V, ∃ e : G.Dart, e.fst = v) (hG : G.Connected)

theorem blk_eq (g : Good R hr0 hpar d_out (.node s P d ch)) {e : G.Dart} {j : Fin 3}
    (h : (ch j).reg e = 1) : blk R d ch e = j := by
  have parts := node_parts R hr0 hpar d_out g
  have hex : ∃ j, (ch j).reg e = 1 := ⟨j, h⟩
  unfold blk; rw [dif_pos hex]
  exact parts.2.2.1 _ _ e (Classical.choose_spec hex) h

/-- A tripod vertex. -/
def TV (hrs : ¬ Interior s r) (d : G.Dart) (v : V) : Prop := ∃ i, OnPath hr0 hpar hrs (corner R d i) v

include tri3 hdeg hG in
/-- **Darts of a child at tripod vertices start on its chord.** -/
theorem mem_bxs (g : Good R hr0 hpar d_out (.node s P d ch)) (hx : Excl (.node s P d ch))
    (hrs : ¬ Interior s r) {e : G.Dart} {j : Fin 3} (h : (ch j).reg e = 1)
    (he : TV R hr0 hpar hrs d e.fst) : e.fst ∈ bxs R hr0 hpar hrs d j := by
  have gj := g.2.2.2 j
  have hni := path_not_child R hr0 hpar d_out hdeg hG g hrs j e.fst he
  have hsj := good_inv R hr0 hpar d_out gj
  have kid : Closed ((ch j).seg 0 ++ (ch j).seg 1 ++ (ch j).seg 2) ∧
      D2 (ch j).reg = listChain ((ch j).seg 0 ++ (ch j).seg 1 ++ (ch j).seg 2) := by
    obtain ⟨-, -, ⟨hrs', step⟩, -⟩ := g
    obtain ⟨A, B', C, hA, hB, hC, eR, iA, iB, iC, -, hd, tri, d12, d23, d13, X, Y, T₀, LX, L₃, LY, L₂, L₀,
      L₁, -, -, -, -, -, kids⟩ := step
    obtain ⟨c, dd, -⟩ := kids j
    exact ⟨c, dd⟩
  have hb := on_bdry_of_dart R hsj kid.2 kid.1 h hni
  -- not on the parent boundary
  have hint : Interior s e.fst := by obtain ⟨i, hi⟩ := he; exact onPath_interior hr0 hpar hrs hi
  obtain ⟨s0, s1, -⟩ := child_segs R hr0 hpar d_out tri3 g hrs j
  obtain ⟨B, eB⟩ := good_bdry R hr0 hpar d_out g ⟨_, (node_parts R hr0 hpar d_out g).2.2.2 _
    (by simp [ind, mem_orbit]; exact ⟨0, rfl⟩)⟩
  have notP : ∀ v ∈ (DTree.node s P d ch).bdry.map (fun e => e.fst), ¬ Interior s v := by
    intro v hv
    have : v ∈ B.verts := by unfold Bdry.verts; rw [eB]; exact hv
    exact B.not_interior R g.1.1 (by rw [eB]; exact g.1.2.1) this
  simp only [DTree.bdry, List.map_append, List.mem_append] at hb
  rcases hb with (h0|h1)|h2
  · obtain ⟨e', he', ee⟩ := List.mem_map.mp h0
    exact absurd hint (ee ▸ notP _ (s0 e' he'))
  · obtain ⟨e', he', ee⟩ := List.mem_map.mp h1
    exact absurd hint (ee ▸ notP _ (s1 e' he'))
  · obtain ⟨_, A, B', C, k, X₁, Y₁, Y₂, k₀, hP, hY, -, -, -, -, hc, -⟩ :=
      chord_fwd R hr0 hpar d_out g hx j
    unfold bxs bch
    rw [← hc]
    simpa using h2

end


end Q33.PhaseC
