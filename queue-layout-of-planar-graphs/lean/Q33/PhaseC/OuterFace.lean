import Q33.PhaseC.Colour

/-!
# The outer face and the BFS tree (`sec:tripod-decomposition`)

Remove the outer face to obtain the region for `root_tree`. Its interior
excludes exactly the three outer vertices. The BFS parent and the first
separation lemma supply the starting data for the recursive partition.
-/
namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G)

omit [Fintype V] in
theorem face_fst' (x : G.Dart) : (R.face x).fst = x.snd := by rw [R.face_apply, R.fst_next]; rfl

/-- The outer triangle as a closed list. -/
theorem outer_closed (tri3 : ∀ e, (R.face ^ 3) e = e) (o : G.Dart) :
    Closed [o, R.face o, R.face (R.face o)] := by
  have l : (R.face (R.face o)).snd = o.fst := by
    have := face_fst' R (R.face (R.face o))
    rw [show R.face (R.face (R.face o)) = (R.face ^ 3) o from rfl, tri3] at this; exact this.symm
  refine ⟨by simp, ?_, by simpa using l, ?_⟩
  · simp only [List.chain'_cons, List.chain'_singleton, and_true]
    exact ⟨(face_fst' R o).symm, (face_fst' R _).symm⟩
  · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.mem_singleton,
      not_or, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
    rw [face_fst', face_fst']
    refine ⟨⟨o.adj.ne, fun e => ?_⟩, ?_⟩
    · have := (R.face (R.face o)).adj.ne
      rw [face_fst' R (R.face o), ← e, l] at this
      exact this rfl
    · have := (R.face o).adj.ne
      rw [face_fst'] at this
      exact this

theorem sameFace_tri (tri3 : ∀ e, (R.face ^ 3) e = e) {o x : G.Dart} :
    R.SameFace o x ↔ x ∈ [o, R.face o, R.face (R.face o)] := by
  constructor
  · rintro ⟨n, rfl⟩
    have per : ∀ k, (R.face ^ (3 * k)) o = o := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [show 3 * (k + 1) = 3 + 3 * k by ring, pow_add, Equiv.Perm.mul_apply, ih, tri3]
    rw [← Nat.mod_add_div n 3, pow_add, Equiv.Perm.mul_apply, per]
    have hlt : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
    interval_cases n % 3 <;> simp [pow_succ]
  · intro h
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

/-- The region of all faces but the outer one. -/
noncomputable def inner (o : G.Dart) : G.Dart → F2 := (fun _ => 1) + ind (orbit R o)

theorem inner_mem (o : G.Dart) : inner R o ∈ Inv R :=
  (Inv R).add_mem (fun _ => rfl) (ind_mem R (Finset.mem_image_of_mem _ (Finset.mem_univ o)))

theorem inner_apply (tri3 : ∀ e, (R.face ^ 3) e = e) (o x : G.Dart) :
    inner R o x = if x ∈ [o, R.face o, R.face (R.face o)] then 0 else 1 := by
  simp only [inner, Pi.add_apply, ind, mem_orbit, sameFace_tri R tri3]
  split_ifs <;> rfl

theorem inner_boundary (tri3 : ∀ e, (R.face ^ 3) e = e) (o : G.Dart) :
    D2 (inner R o) = listChain [o, R.face o, R.face (R.face o)] := by
  have nd : [o, R.face o, R.face (R.face o)].Nodup :=
    List.Nodup.of_map _ (outer_closed R tri3 o).2.2.2
  funext x
  rw [listChain_apply_nodup nd]
  change inner R o x + inner R o x.symm = _
  rw [inner_apply R tri3, inner_apply R tri3]
  split_ifs <;> rfl

/-- The vertices of the outer face. -/
def Outer (o : G.Dart) (v : V) : Prop := v = o.fst ∨ v = o.snd ∨ v = (R.face o).snd

theorem interior_inner (tri3 : ∀ e, (R.face ^ 3) e = e) (o : G.Dart) (v : V) :
    Interior (inner R o) v ↔ ¬ Outer R o v := by
  constructor
  · intro hi ho
    have tri := fun x hx => hi x hx
    rcases ho with rfl|rfl|rfl
    · have := tri o rfl; rw [inner_apply R tri3] at this; simp at this
    · have := tri (R.face o) (face_fst' R o); rw [inner_apply R tri3] at this; simp at this
    · have := tri (R.face (R.face o)) (face_fst' R _); rw [inner_apply R tri3] at this; simp at this
  · intro hn x hx
    rw [inner_apply R tri3, if_neg]
    intro hm
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm
    apply hn
    rcases hm with rfl|rfl|rfl
    · exact .inl hx.symm
    · exact .inr (.inl (by rw [← hx, face_fst']))
    · exact .inr (.inr (by rw [← hx, face_fst']))

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G)

/-- A BFS parent function. -/
noncomputable def bfsPar (hG : G.Connected) (r : V) (v : V) : V :=
  if h : v = r then v else Classical.choose (exists_parent hG r h)

theorem bfsPar_spec (hG : G.Connected) (r : V) (v : V) (h : v ≠ r) :
    G.Adj v (bfsPar hG r v) ∧ G.dist r (bfsPar hG r v) + 1 = G.dist r v := by
  unfold bfsPar; rw [dif_neg h]; exact Classical.choose_spec (exists_parent hG r h)

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) (hG : G.Connected)
  {r : V} {par : V → V} {lay : V → ℕ}
  (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  {s : G.Dart → F2} (hrs : ¬ Interior s r)

include hG in
/-- The third tree path is interior to the part `X` of the first cut. -/
theorem path3_interior (hs : s ∈ Inv R) (B : Bdry G) (hsB : D2 s = listChain B.L)
    {d_out : G.Dart} (hout : s d_out = 0) {d : G.Dart}
    (d13 : ∀ u, ¬ (OnPath hr0 hpar hrs d.fst u ∧ OnPath hr0 hpar hrs (R.face d).snd u))
    (d23 : ∀ u, ¬ (OnPath hr0 hpar hrs d.snd u ∧ OnPath hr0 hpar hrs (R.face d).snd u))
    {X : G.Dart → F2} {LX : List G.Dart} (hX : X ∈ Inv R) (dLX : D2 X = listChain LX)
    (cLX : Closed LX) (sX : ∀ e, X e = 1 → s e = 1) (Xd : X d = 1)
    (VX : ∀ x ∈ LX.map (fun d => d.fst), x ∈ B.verts ∨ x ∈ (chordOf hr0 hpar hrs d).map fun d => d.fst) :
    ∀ u, OnPath hr0 hpar hrs (R.face d).snd u → Interior X u := by
  have Xo : X d_out = 0 := by
    rcases F2_cases (X d_out) with q|q; exact q; exact absurd (sX _ q) (by rw [hout]; decide)
  let BX := Bdry.ofClosed cLX (closed_length R hG cLX hX dLX Xo Xd)
  have efst : ((R.face ^ 2) d).fst = (R.face d).snd := by
    rw [pow_two, Equiv.Perm.mul_apply, face_fst']
  have hXe : X ((R.face ^ 2) d) = 1 := by rw [pow_two, Equiv.Perm.mul_apply, hX, hX]; exact Xd
  set e := (R.face ^ 2) d
  have off : ∀ u, OnPath hr0 hpar hrs e.fst u → OffBoundary X u := by
    intro u hu
    by_cases h : OffBoundary X u
    · exact h
    exfalso
    rw [efst] at hu
    rcases VX u (BX.mem_of_onBoundary R hX dLX h) with h1|h1
    · exact B.not_interior R hs hsB h1 (onPath_interior hr0 hpar hrs hu)
    · exact not_chord_vert hr0 hpar hrs hu (fun w h => d13 w ⟨h.1, h.2⟩)
        (fun w h => d23 w ⟨h.1, h.2⟩) h1
  intro u hu
  rw [← efst] at hu
  exact path_interior_side R hr0 hpar hrs hX off rfl hXe u hu

/-- **Separation** (`lem:new-structure`(iii), first region). Interior vertices
of `R₃` are not adjacent to the third tree path. -/
theorem sep_R3 {X R₃ : G.Dart → F2} (hX : X ∈ Inv R) (h₃ : R₃ ∈ Inv R)
    (dis : ∀ e, ¬ (X e = 1 ∧ R₃ e = 1)) {u x : V} (hu : Interior X u) (hx : Interior R₃ x) :
    ¬ G.Adj u x := by
  intro adj
  obtain off : OffBoundary R₃ u := by
    intro c hc
    change R₃ c + R₃ c.symm = 0
    have a : R₃ c ≠ 1 := fun h => dis c ⟨hu c hc, h⟩
    subst hc
    have b : R₃ c.symm ≠ 1 := fun h => dis _ ⟨interior_nbr R hX hu c.adj.symm, h⟩
    rcases F2_cases (R₃ c) with p|p <;> rcases F2_cases (R₃ c.symm) with q|q
    · rw [p, q]; rfl
    · exact absurd q b
    · exact absurd p a
    · exact absurd p a
  exact no_edge_to_outside R h₃ hx off ⟨⟨(u, x), adj⟩, rfl, by
    rcases F2_cases (R₃ ⟨(u, x), adj⟩) with p|p
    · exact p
    · exact absurd ⟨hu _ rfl, p⟩ (dis _)⟩ adj

end Q33.PhaseC
