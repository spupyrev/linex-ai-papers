import Q33.PhaseC.OfPhi
import Q33.PhaseC.Homology

/-!
# Phase C.1: every connected planar map embeds in a triangulation

For a connected graph `G` with rotation `R` whose faces have length at least
three, every face with corners `v₁, …, v_k` (the darts `d₁, …, d_k` of the
face, `vᵢ = dᵢ.fst`) receives

* a new *corner vertex* `wᵢ = cor dᵢ`, adjacent to `vᵢ` and `vᵢ₋₁`,
* the cycle `w₁ … w_k`, and
* a new *centre vertex* `ctr f` adjacent to all `wᵢ`.

Around a corner vertex the neighbours are `vᵢ, vᵢ₋₁, wᵢ₋₁, ctr f, wᵢ₊₁` in
rotation order; around an original vertex the two new edges are inserted in
each corner. Every face of the new rotation is a triangle (`Tri.phi_tri`).
-/
namespace Q33.PhaseC.Tri
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G)

/-- Faces as a type. -/
abbrev FaceL := {O : Finset G.Dart // O ∈ faces R}

/-- The face of a dart. -/
noncomputable def fl (d : G.Dart) : FaceL R :=
  ⟨orbit R d, Finset.mem_image_of_mem _ (Finset.mem_univ d)⟩

theorem fl_face (d : G.Dart) : fl R (R.face d) = fl R d :=
  Subtype.ext (orbit_eq R (sameFace_face R d)).symm

theorem fl_face_symm (d : G.Dart) : fl R (R.face.symm d) = fl R d := by
  conv_rhs => rw [← Equiv.apply_symm_apply R.face d]
  rw [fl_face]

/-- Vertices of the triangulation: original vertices, corners, centres. -/
abbrev W := V ⊕ G.Dart ⊕ FaceL R

/-- The edges, one orientation each. -/
def Rel : W R → W R → Prop
  | Sum.inl u, Sum.inl v => G.Adj u v
  | Sum.inl u, Sum.inr (Sum.inl c) => u = c.fst ∨ u = (R.face.symm c).fst
  | Sum.inr (Sum.inl d), Sum.inr (Sum.inl c) => c = R.face d
  | Sum.inr (Sum.inr O), Sum.inr (Sum.inl d) => fl R d = O
  | _, _ => False

/-- The triangulation. -/
def T : SimpleGraph (W R) := SimpleGraph.fromRel (Rel R)

theorem T_adj {a b : W R} : (T R).Adj a b ↔ a ≠ b ∧ (Rel R a b ∨ Rel R b a) :=
  SimpleGraph.fromRel_adj _ _ _

/-- The successor of `w` in the rotation at `v`. -/
noncomputable def succ : W R → W R → W R
  | Sum.inl v, Sum.inl u =>
    if h : G.Adj v u then Sum.inr (Sum.inl (R.next ⟨(v, u), h⟩)) else Sum.inl u
  | Sum.inl v, Sum.inr (Sum.inl c) =>
    if c.fst = v then Sum.inr (Sum.inl (R.face c)) else Sum.inl c.fst
  | Sum.inr (Sum.inl d), Sum.inl u =>
    if u = d.fst then Sum.inl (R.face.symm d).fst else Sum.inr (Sum.inl (R.face.symm d))
  | Sum.inr (Sum.inl d), Sum.inr (Sum.inl c) =>
    if c = R.face.symm d then Sum.inr (Sum.inr (fl R d)) else Sum.inl d.fst
  | Sum.inr (Sum.inl d), Sum.inr (Sum.inr _) => Sum.inr (Sum.inl (R.face d))
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inl d) => Sum.inr (Sum.inl (R.face.symm d))
  | _, w => w

/-! ### Basic facts about faces of length at least three -/

variable {R}

omit [Fintype V] in
theorem face_fst (d : G.Dart) : (R.face d).fst = d.snd := by
  rw [R.face_apply, R.fst_next]; rfl

omit [Fintype V] in
theorem face_symm_snd (c : G.Dart) : (R.face.symm c).snd = c.fst := by
  have := face_fst (R := R) (R.face.symm c)
  rw [Equiv.apply_symm_apply] at this
  exact this.symm

omit [Fintype V] in
theorem face_symm_fst_ne (c : G.Dart) : (R.face.symm c).fst ≠ c.fst := by
  rw [← face_symm_snd (R := R) c]; exact (R.face.symm c).adj.ne

omit [Fintype V] in
theorem face_ne (d : G.Dart) : R.face d ≠ d := fun e => by
  have := face_fst (R := R) d; rw [e] at this; exact d.adj.ne this

omit [Fintype V] in
theorem next_fst (v u : V) (h : G.Adj v u) : (R.next ⟨(v, u), h⟩).fst = v := R.fst_next _

omit [Fintype V] in
/-- `next` of a reversed dart is the face successor. -/
theorem next_symm (d : G.Dart) : R.next d.symm = R.face d := (R.face_apply d).symm

omit [Fintype V] in
theorem next_rev {c : G.Dart} (h : G.Adj c.fst (R.face.symm c).fst) :
    R.next ⟨(c.fst, (R.face.symm c).fst), h⟩ = c := by
  have : (⟨(c.fst, (R.face.symm c).fst), h⟩ : G.Dart) = (R.face.symm c).symm := by
    ext
    · exact (face_symm_snd c).symm
    · rfl
  rw [this, next_symm, Equiv.apply_symm_apply]

omit [Fintype V] in
theorem next_fwd {u v : V} (h : G.Adj v u) :
    R.face.symm (R.next ⟨(v, u), h⟩) = ⟨(u, v), h.symm⟩ := by
  have : (⟨(v, u), h⟩ : G.Dart) = (⟨(u, v), h.symm⟩ : G.Dart).symm := rfl
  rw [this, next_symm, Equiv.symm_apply_apply]

variable (R) in
@[simp] theorem succ_vv (v u : V) : succ R (Sum.inl v) (Sum.inl u) =
    if h : G.Adj v u then Sum.inr (Sum.inl (R.next ⟨(v, u), h⟩)) else Sum.inl u := rfl
variable (R) in
@[simp] theorem succ_vc (v : V) (c : G.Dart) : succ R (Sum.inl v) (Sum.inr (Sum.inl c)) =
    if c.fst = v then Sum.inr (Sum.inl (R.face c)) else Sum.inl c.fst := rfl
variable (R) in
@[simp] theorem succ_cv (d : G.Dart) (u : V) : succ R (Sum.inr (Sum.inl d)) (Sum.inl u) =
    if u = d.fst then Sum.inl (R.face.symm d).fst else Sum.inr (Sum.inl (R.face.symm d)) := rfl
variable (R) in
@[simp] theorem succ_cc (d c : G.Dart) : succ R (Sum.inr (Sum.inl d)) (Sum.inr (Sum.inl c)) =
    if c = R.face.symm d then Sum.inr (Sum.inr (fl R d)) else Sum.inl d.fst := rfl
variable (R) in
@[simp] theorem succ_cz (d : G.Dart) (O : FaceL R) :
    succ R (Sum.inr (Sum.inl d)) (Sum.inr (Sum.inr O)) = Sum.inr (Sum.inl (R.face d)) := rfl
variable (R) in
@[simp] theorem succ_zc (O : FaceL R) (d : G.Dart) :
    succ R (Sum.inr (Sum.inr O)) (Sum.inr (Sum.inl d)) = Sum.inr (Sum.inl (R.face.symm d)) := rfl

variable (long : ∀ d : G.Dart, R.face (R.face d) ≠ d)
include long

omit [Fintype V] in
theorem face_ne_symm (c : G.Dart) : R.face c ≠ R.face.symm c := fun e => by
  apply long c
  conv_rhs => rw [← Equiv.apply_symm_apply R.face c]
  rw [e]

omit [Fintype V] long in
theorem symm_ne (c : G.Dart) : R.face.symm c ≠ c := fun e => by
  have := congrArg R.face e
  rw [Equiv.apply_symm_apply] at this
  exact face_ne c this.symm

/-- The successor is again a neighbour. -/
theorem succ_adj {a b : W R} (h : (T R).Adj a b) : (T R).Adj b (succ R b a) := by
  rw [T_adj] at h ⊢
  obtain ⟨ne, h⟩ := h
  rcases a with u | d | O <;> rcases b with v | c | P <;> simp only [Rel] at h
  · -- original edge
    have hv : G.Adj v u := h.elim (fun h => h.symm) id
    simp only [succ, dif_pos hv]
    exact ⟨by simp, .inl (.inl (next_fst v u hv).symm)⟩
  · -- `u` and the corner `c`
    rcases h with (rfl|rfl)|h
    · simp only [succ, if_pos rfl]
      exact ⟨by simp, .inr (.inr rfl)⟩
    · simp only [succ, if_neg (face_symm_fst_ne c)]
      refine ⟨fun e => symm_ne c (by simpa using e.symm), .inr ?_⟩
      simp [Rel]
    · exact h.elim
  · rcases h with h|h <;> exact h.elim
  · -- the corner `d` and `v`
    rcases h with h|(rfl|rfl)
    · exact h.elim
    · simp only [succ, if_pos rfl]
      refine ⟨by simp, .inl (.inr ?_)⟩
      rw [Equiv.symm_apply_apply]
    · simp only [succ, if_neg (face_symm_fst_ne d).symm]
      refine ⟨by simpa using (face_symm_fst_ne d), .inl ?_⟩
      have := (R.face.symm d).adj
      rw [face_symm_snd] at this
      exact this
  · -- two corners
    rcases h with h|h
    · have : d = R.face.symm c := by rw [h, Equiv.symm_apply_apply]
      simp only [succ, if_pos this]
      exact ⟨by simp, .inr rfl⟩
    · have : d ≠ R.face.symm c := by rw [h]; exact face_ne_symm long c
      simp only [succ, if_neg this]
      exact ⟨by simp, .inr (.inl rfl)⟩
  · -- corner and centre
    rcases h with h|h
    · exact h.elim
    · simp only [succ]
      refine ⟨by simp, .inl ?_⟩
      simp only [Rel]
      rw [fl_face_symm]; exact h
  · rcases h with h|h <;> exact h.elim
  · -- centre and corner
    rcases h with h|h
    · simp only [succ]
      refine ⟨by simpa using (face_ne c).symm, .inl rfl⟩
    · exact h.elim
  · rcases h with h|h <;> exact h.elim

/-- Every face of the new rotation is a triangle. -/
theorem tri_core {a b : W R} (h : (T R).Adj a b) :
    succ R (succ R b a) b = a ∧ succ R a (succ R b a) = b := by
  rw [T_adj] at h
  obtain ⟨ne, h⟩ := h
  rcases a with u | d | O <;> rcases b with v | c | P <;> simp only [Rel] at h
  · have hv : G.Adj v u := h.elim (fun h => h.symm) id
    have f := next_fwd (R := R) hv
    have fv := next_fst (R := R) v u hv
    have : (R.next ⟨(v, u), hv⟩).fst ≠ u := by rw [fv]; exact hv.ne
    simp [hv, fv, f, this, hv.ne]
  · rcases h with (h|h)|h
    · subst h
      have hy := (R.face.symm c).adj
      rw [face_symm_snd] at hy
      have ne' := face_symm_fst_ne (R := R) c
      simp [ne', Ne.symm ne', hy.symm, next_rev]
    · subst h
      have ne' := face_symm_fst_ne (R := R) c
      have n2 : c ≠ R.face.symm (R.face.symm c) := fun e => by
        apply long (R.face.symm (R.face.symm c))
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact e
      simp [ne', n2]
    · exact h.elim
  · rcases h with h|h <;> exact h.elim
  · rcases h with h|(h|h)
    · exact h.elim
    · subst h
      have n1 : (R.face d).fst ≠ d.fst := by rw [face_fst]; exact d.adj.ne.symm
      have n2 : R.face d ≠ R.face.symm d := face_ne_symm long d
      simp [n1, Ne.symm n1, n2]
    · subst h
      have ne' := face_symm_fst_ne (R := R) d
      have hy := (R.face.symm d).adj
      rw [face_symm_snd] at hy
      simp [ne', Ne.symm ne', hy.symm, next_rev]
  · rcases h with h|h
    · subst h
      simp
    · subst h
      have n2 : R.face c ≠ R.face.symm c := face_ne_symm long c
      have n1 : c.fst ≠ (R.face c).fst := by rw [face_fst]; exact c.adj.ne
      simp [n2, n1, Ne.symm n1]
  · rcases h with h|h
    · exact h.elim
    · subst h
      simp
  · rcases h with h|h <;> exact h.elim
  · rcases h with h|h
    · subst h
      simp [fl_face]
    · exact h.elim
  · rcases h with h|h <;> exact h.elim

/-- The face permutation of the triangulation. -/
noncomputable def phi (d : (T R).Dart) : (T R).Dart :=
  ⟨(d.snd, succ R d.snd d.fst), succ_adj long d.adj⟩

theorem phi_fst (d : (T R).Dart) : (phi long d).fst = d.snd := rfl

theorem phi_tri (d : (T R).Dart) : phi long (phi long (phi long d)) = d := by
  obtain ⟨h1, h2⟩ := tri_core long d.adj
  ext
  · exact h1
  · show succ R (succ R (succ R d.snd d.fst) d.snd) (succ R d.snd d.fst) = d.snd
    rw [h1]; exact h2

/-! ### Cyclicity of the successor at every vertex -/

theorem succ_iter_comm (n : ℕ) (x : (T R).Dart) :
    (fun y => phi long y.symm)^[n] x = ⟨(x.fst, (succ R x.fst)^[n] x.snd), by
      induction n with
      | zero => exact x.adj
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact succ_adj long ih.symm⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    ext
    · rfl
    · simp only [phi, Dart.symm_toProd, Prod.fst_swap, Prod.snd_swap]
      rw [Function.iterate_succ_apply']

omit long in
/-- Around a centre vertex the successor runs backwards through the face. -/
theorem cyc_ctr (O : FaceL R) {w w' : W R} (h : (T R).Adj (Sum.inr (Sum.inr O)) w)
    (h' : (T R).Adj (Sum.inr (Sum.inr O)) w') :
    ∃ n, (succ R (Sum.inr (Sum.inr O)))^[n] w = w' := by
  rw [T_adj] at h h'
  rcases w with u | d | P <;> rcases w' with u' | d' | P' <;>
    simp only [Rel, or_false, false_or] at h h' <;> try exact absurd h.2 id
  all_goals try exact absurd h'.2 id
  have hd := h.2; have hd' := h'.2
  have : R.SameFace d' d := by
    have e : orbit R d' = orbit R d := by
      have := congrArg Subtype.val (hd'.trans hd.symm); exact this
    rw [← mem_orbit, e, mem_orbit]; exact sameFace_refl R d
  obtain ⟨k, hk⟩ := this
  refine ⟨k, ?_⟩
  have it : ∀ m (x : G.Dart), (succ R (Sum.inr (Sum.inr O)))^[m] (Sum.inr (Sum.inl x)) =
      Sum.inr (Sum.inl ((R.face.symm ^ m) x)) := by
    intro m; induction m with
    | zero => intro x; rfl
    | succ m ih => intro x; rw [Function.iterate_succ_apply, succ_zc, ih, pow_succ, Equiv.Perm.mul_apply]
  rw [it, ← hk]
  congr 2
  rw [← Equiv.Perm.inv_def, ← Equiv.Perm.mul_apply, inv_pow, inv_mul_cancel, Equiv.Perm.one_apply]

/-- Around a corner vertex the successor is a 5-cycle. -/
theorem cyc_cor (d : G.Dart) {w w' : W R} (h : (T R).Adj (Sum.inr (Sum.inl d)) w)
    (h' : (T R).Adj (Sum.inr (Sum.inl d)) w') :
    ∃ n, (succ R (Sum.inr (Sum.inl d)))^[n] w = w' := by
  set f := succ R (Sum.inr (Sum.inl d)) with hf
  have ne1 := face_symm_fst_ne (R := R) d
  have ne2 := face_ne_symm long d
  have s1 : f (Sum.inl d.fst) = Sum.inl (R.face.symm d).fst := by simp [f]
  have s2 : f (Sum.inl (R.face.symm d).fst) = Sum.inr (Sum.inl (R.face.symm d)) := by
    simp [f, ne1]
  have s3 : f (Sum.inr (Sum.inl (R.face.symm d))) = Sum.inr (Sum.inr (fl R d)) := by simp [f]
  have s4 : f (Sum.inr (Sum.inr (fl R d))) = Sum.inr (Sum.inl (R.face d)) := by simp [f]
  have s5 : f (Sum.inr (Sum.inl (R.face d))) = Sum.inl d.fst := by simp [f, ne2]
  have i1 : f^[1] (Sum.inl d.fst) = Sum.inl (R.face.symm d).fst := s1
  have i2 : f^[2] (Sum.inl d.fst) = Sum.inr (Sum.inl (R.face.symm d)) := by
    rw [Function.iterate_succ_apply', i1, s2]
  have i3 : f^[3] (Sum.inl d.fst) = Sum.inr (Sum.inr (fl R d)) := by
    rw [Function.iterate_succ_apply', i2, s3]
  have i4 : f^[4] (Sum.inl d.fst) = Sum.inr (Sum.inl (R.face d)) := by
    rw [Function.iterate_succ_apply', i3, s4]
  have i5 : f^[5] (Sum.inl d.fst) = Sum.inl d.fst := by
    rw [Function.iterate_succ_apply', i4, s5]
  have cls : ∀ w, (T R).Adj (Sum.inr (Sum.inl d)) w → ∃ i < 5, f^[i] (Sum.inl d.fst) = w := by
    intro w h
    rw [T_adj] at h
    rcases w with u | c | P <;> simp only [Rel, false_or, or_false] at h
    · rcases h.2 with e|e
      · exact ⟨0, by omega, by rw [e]; rfl⟩
      · exact ⟨1, by omega, by rw [i1, e]⟩
    · rcases h.2 with e|e
      · exact ⟨4, by omega, by rw [i4, e]⟩
      · refine ⟨2, by omega, ?_⟩
        rw [i2, e, Equiv.symm_apply_apply]
    · exact ⟨3, by omega, by rw [i3, h.2]⟩
  obtain ⟨i, hi, rfl⟩ := cls w h
  obtain ⟨j, hj, rfl⟩ := cls w' h'
  refine ⟨j + 5 - i, ?_⟩
  rw [← Function.iterate_add_apply, show j + 5 - i + i = j + 5 by omega,
    Function.iterate_add_apply, i5]

omit long in
/-- Around an original vertex the successor visits every corner. -/
theorem cyc_vtx (v₀ : V) {w w' : W R} (h : (T R).Adj (Sum.inl v₀) w)
    (h' : (T R).Adj (Sum.inl v₀) w') :
    ∃ n, (succ R (Sum.inl v₀))^[n] w = w' := by
  set f := succ R (Sum.inl v₀) with hf
  have step : ∀ e : G.Dart, e.fst = v₀ →
      f^[3] (Sum.inr (Sum.inl e)) = Sum.inr (Sum.inl (R.next e)) := by
    intro e he
    have n1 : e.snd ≠ v₀ := by rw [← he]; exact e.adj.ne.symm
    have ad : G.Adj v₀ e.snd := he ▸ e.adj
    have de : (⟨(v₀, e.snd), ad⟩ : G.Dart) = e := by ext <;> simp [he]
    have a1 : f (Sum.inr (Sum.inl e)) = Sum.inr (Sum.inl (R.face e)) := by simp [f, he]
    have a2 : f (Sum.inr (Sum.inl (R.face e))) = Sum.inl e.snd := by simp [f, face_fst, n1]
    have a3 : f (Sum.inl e.snd) = Sum.inr (Sum.inl (R.next e)) := by simp [f, ad, de]
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one, a1, a2, a3]
  have steps : ∀ m (e : G.Dart), e.fst = v₀ →
      f^[3 * m] (Sum.inr (Sum.inl e)) = Sum.inr (Sum.inl ((R.next ^ m) e)) := by
    intro m
    induction m with
    | zero => intro e _; rfl
    | succ m ih =>
      intro e he
      have hm : ((R.next ^ m) e).fst = v₀ := by
        clear ih
        induction m with
        | zero => exact he
        | succ m ihm => rw [pow_succ', Equiv.Perm.mul_apply, R.fst_next, ihm]
      rw [show 3 * (m + 1) = 3 + 3 * m by ring, Function.iterate_add_apply, ih e he, step _ hm,
        pow_succ', Equiv.Perm.mul_apply]
  have cls : ∀ w, (T R).Adj (Sum.inl v₀) w →
      ∃ e : G.Dart, e.fst = v₀ ∧ ∃ i < 3, f^[i] (Sum.inr (Sum.inl e)) = w := by
    intro w h
    rw [T_adj] at h
    rcases w with u | c | P <;> simp only [Rel, false_or, or_false] at h
    · have ad : G.Adj v₀ u := h.2.elim id (fun x => x.symm)
      refine ⟨⟨(v₀, u), ad⟩, rfl, 2, by omega, ?_⟩
      have n1 : u ≠ v₀ := ad.ne.symm
      have a1 : f (Sum.inr (Sum.inl ⟨(v₀, u), ad⟩)) = Sum.inr (Sum.inl (R.face ⟨(v₀, u), ad⟩)) := by
        simp [f]
      have a2 : f (Sum.inr (Sum.inl (R.face ⟨(v₀, u), ad⟩))) = Sum.inl u := by
        simp [f, face_fst, n1]
      rw [Function.iterate_succ_apply', Function.iterate_one, a1, a2]
    · rcases h.2 with e|e
      · exact ⟨c, e.symm, 0, by omega, rfl⟩
      · refine ⟨R.face.symm c, e.symm, 1, by omega, ?_⟩
        simp only [Function.iterate_one, f, succ_vc, if_pos e.symm, Equiv.apply_symm_apply]
    · exact h.2.elim
  obtain ⟨e, he, i, hi, rfl⟩ := cls w h
  obtain ⟨e', he', j, hj, rfl⟩ := cls w' h'
  obtain ⟨m, hm⟩ := R.cyclic e e' (he.trans he'.symm)
  have N := orderOf_pos R.next
  refine ⟨3 * (m + orderOf R.next) + j - i, ?_⟩
  rw [← Function.iterate_add_apply, show 3 * (m + orderOf R.next) + j - i + i =
      j + 3 * (m + orderOf R.next) by omega, Function.iterate_add_apply, steps _ e he,
    pow_add, pow_orderOf_eq_one, mul_one, hm]

/-- Cyclicity of the new rotation at every vertex. -/
theorem cyc (x x' : (T R).Dart) (h : x.fst = x'.fst) :
    ∃ n : ℕ, (fun y => phi long y.symm)^[n] x = x' := by
  have nb : ∃ n, (succ R x.fst)^[n] x.snd = x'.snd := by
    have hx := x.adj
    have hx' := x'.adj
    rw [← h] at hx'
    rcases hv : x.fst with v₀ | d | O <;> rw [hv] at hx hx'
    · exact cyc_vtx v₀ hx hx'
    · exact cyc_cor long d hx hx'
    · exact cyc_ctr O hx hx'
  obtain ⟨n, hn⟩ := nb
  refine ⟨n, ?_⟩
  rw [succ_iter_comm]
  ext
  · exact h
  · exact hn

/-- **The rotation system of the triangulation.** -/
noncomputable def rot : Rotation (T R) :=
  Rotation.ofPhi (phi long) (phi_fst long) (phi_tri long) (cyc long)

theorem rot_face3 (d : (T R).Dart) : (((rot long).face) ^ 3) d = d :=
  Rotation.ofPhi_face3 _ _ _ _ d

end Q33.PhaseC.Tri
