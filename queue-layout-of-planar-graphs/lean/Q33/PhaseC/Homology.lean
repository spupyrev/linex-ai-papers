import Q33.Planar
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Combinatorics.SimpleGraph.Path

/-!
# Faces span the cycle space (mod 2)

For a connected graph with a rotation system satisfying Euler's formula,
every edge set of even degree at every vertex is the mod-2 boundary of a
set of faces. This is the combinatorial form of the Jordan curve theorem
used for all separation arguments of Phase C.

Functions on darts with values in `ZMod 2` encode the chains:

* face sets: functions invariant under the face permutation (`Inv R`);
* edge sets: functions invariant under reversal (`Sym G`);
* `D₂ f d = f d + f d.symm` is the boundary of a face set;
* `D₁ g v = Σ_{d.fst = v} g d` is the boundary of an edge set.

`D₁ ∘ D₂ = 0` on face sets. A dimension count, using Euler's formula,
shows `Sym ⊓ ker D₁ = D₂(Inv)`.
-/
namespace Q33.PhaseC
open SimpleGraph Classical Module

abbrev F2 := ZMod 2

variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- Boundary of a face chain. -/
noncomputable def D2 : (G.Dart → F2) →ₗ[F2] (G.Dart → F2) where
  toFun f d := f d + f d.symm
  map_add' f g := by funext d; simp only [Pi.add_apply]; ring
  map_smul' c f := by funext d; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Boundary of an edge chain. -/
noncomputable def D1 : (G.Dart → F2) →ₗ[F2] (V → F2) where
  toFun g v := ∑ d, if d.fst = v then g d else 0
  map_add' f g := by
    funext v; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    congr 1; funext d; split_ifs <;> simp
  map_smul' c f := by
    funext v; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    congr 1; funext d; split_ifs <;> simp

/-- Edge chains: functions invariant under reversal. -/
def Sym (G : SimpleGraph V) : Submodule F2 (G.Dart → F2) where
  carrier := {g | ∀ d, g d.symm = g d}
  add_mem' ha hb d := by simp only [Pi.add_apply, ha d, hb d]
  zero_mem' _ := rfl
  smul_mem' c g hg d := by simp only [Pi.smul_apply, hg d]

/-- Face chains: functions invariant under the face permutation. -/
def Inv (R : Rotation G) : Submodule F2 (G.Dart → F2) where
  carrier := {f | ∀ d, f (R.face d) = f d}
  add_mem' ha hb d := by simp only [Pi.add_apply, ha d, hb d]
  zero_mem' _ := rfl
  smul_mem' c f hf d := by simp only [Pi.smul_apply, hf d]

theorem sum_symm (g : G.Dart → F2) (v : V) :
    (∑ d : G.Dart, if d.fst = v then g d.symm else 0) =
      ∑ d : G.Dart, if d.snd = v then g d else 0 := by
  exact Fintype.sum_equiv dartReverse _ _ (fun d => by simp [dartReverse])

theorem sum_face (R : Rotation G) (f : G.Dart → F2) (hf : f ∈ Inv R) (v : V) :
    (∑ d : G.Dart, if d.snd = v then f d else 0) =
      ∑ d : G.Dart, if d.fst = v then f d else 0 := by
  refine Fintype.sum_equiv R.face _ _ (fun d => ?_)
  have h := hf d
  rw [R.face_apply] at h ⊢
  rw [R.fst_next, h]
  rfl

theorem D1_D2 (R : Rotation G) {f : G.Dart → F2} (hf : f ∈ Inv R) : D1 (D2 f) = 0 := by
  funext v
  change (∑ d : G.Dart, if d.fst = v then f d + f d.symm else 0) = 0
  have : (∑ d : G.Dart, if d.fst = v then f d + f d.symm else 0) =
      (∑ d : G.Dart, if d.fst = v then f d else 0) +
        ∑ d : G.Dart, if d.fst = v then f d.symm else 0 := by
    rw [← Finset.sum_add_distrib]; congr 1; funext d; split_ifs <;> simp
  rw [this, sum_symm, sum_face R f hf]
  rw [← two_mul, show (2 : F2) = 0 from rfl, zero_mul]

omit [Fintype V] in
theorem D2_mem_sym (f : G.Dart → F2) : D2 f ∈ Sym G := fun d => by
  change f d.symm + f d.symm.symm = f d + f d.symm
  rw [Dart.symm_symm, add_comm]

/-- Rank–nullity for the restriction of a linear map to a submodule. -/
theorem finrank_map_add_inf_ker {M N : Type} [AddCommGroup M] [Module F2 M]
    [FiniteDimensional F2 M] [AddCommGroup N] [Module F2 N] (f : M →ₗ[F2] N)
    (p : Submodule F2 M) :
    finrank F2 (p.map f) + finrank F2 ↥(p ⊓ LinearMap.ker f) = finrank F2 p := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict p)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  have e : (LinearMap.ker f).comap p.subtype = (p ⊓ LinearMap.ker f).comap p.subtype := by
    rw [Submodule.comap_inf, Submodule.comap_subtype_self, top_inf_eq]
  rw [e, LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe inf_le_left)] at h
  exact h

/-! ### Edge chains have dimension at most `|E|` -/

omit [Fintype V] in
theorem exists_dart_of_edge (e : G.edgeSet) : ∃ d : G.Dart, d.edge = e.1 := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | h x y => exact ⟨⟨(x, y), he⟩, rfl⟩

/-- Read an edge chain on one chosen dart of every edge. -/
noncomputable def readEdges : (G.Dart → F2) →ₗ[F2] (G.edgeSet → F2) where
  toFun g e := g (Classical.choose (exists_dart_of_edge e))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finrank_sym_le : finrank F2 (Sym G) ≤ G.edgeFinset.card := by
  have inj : Function.Injective ((readEdges (G := G)).domRestrict (Sym G)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨g, hg⟩ h
    simp only [LinearMap.mem_ker] at h
    ext d
    have hd := congrFun h ⟨d.edge, d.edge_mem⟩
    change g (Classical.choose (exists_dart_of_edge ⟨d.edge, d.edge_mem⟩)) = 0 at hd
    have spec := Classical.choose_spec (exists_dart_of_edge ⟨d.edge, d.edge_mem⟩)
    rcases (dart_edge_eq_iff _ _).mp spec with e|e
    · rw [e] at hd; exact hd
    · rw [e, hg d] at hd; exact hd
  have := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_fintype_fun_eq_card] at this
  rw [edgeFinset_card]
  exact this

/-! ### Boundaries of walks -/

/-- The edge chain of the darts of a walk. -/
noncomputable def walkChain {a b : V} (w : G.Walk a b) : G.Dart → F2 :=
  (w.darts.map fun d => Pi.single d 1 + Pi.single d.symm 1).sum

omit [Fintype V] in
theorem walkChain_nil (a : V) : walkChain (Walk.nil : G.Walk a a) = 0 := rfl

omit [Fintype V] in
theorem walkChain_cons {a b c : V} (h : G.Adj a b) (w : G.Walk b c) :
    walkChain (Walk.cons h w) =
      (Pi.single ⟨(a, b), h⟩ 1 + Pi.single (Dart.symm ⟨(a, b), h⟩) 1) + walkChain w := by
  simp [walkChain, Walk.darts_cons]

omit [Fintype V] in
theorem pair_apply (d x : G.Dart) :
    (Pi.single d 1 + Pi.single d.symm 1 : G.Dart → F2) x = if x.edge = d.edge then 1 else 0 := by
  simp only [Pi.add_apply]
  by_cases h1 : x = d
  · subst h1
    have : x ≠ x.symm := fun e => x.symm_ne e.symm
    simp [Pi.single_apply, this]
  · by_cases h2 : x = d.symm
    · subst h2
      simp [Pi.single_apply, h1, Dart.edge_symm]
    · have : x.edge ≠ d.edge := fun e => by
        rcases (dart_edge_eq_iff _ _).mp e with e|e
        · exact h1 e
        · exact h2 e
      simp [Pi.single_apply, h1, h2, this]

omit [Fintype V] in
theorem single_add_mem_sym (d : G.Dart) :
    (Pi.single d 1 + Pi.single d.symm 1 : G.Dart → F2) ∈ Sym G := by
  intro x
  rw [pair_apply, pair_apply, Dart.edge_symm]

omit [Fintype V] in
theorem walkChain_mem {a b : V} (w : G.Walk a b) : walkChain w ∈ Sym G := by
  induction w with
  | nil => exact (Sym G).zero_mem
  | cons h w ih => rw [walkChain_cons]; exact (Sym G).add_mem (single_add_mem_sym _) ih

theorem D1_single (d : G.Dart) : D1 (Pi.single d 1 : G.Dart → F2) = Pi.single d.fst 1 := by
  funext v
  change (∑ x : G.Dart, if x.fst = v then (Pi.single d 1 : G.Dart → F2) x else 0) = _
  rw [Finset.sum_eq_single d]
  · by_cases h : d.fst = v
    · subst h; simp
    · simp [h, Pi.single_apply, Ne.symm h]
  · intro x _ hx; simp [Pi.single_apply, hx]
  · simp

theorem D1_walkChain {a b : V} (w : G.Walk a b) :
    D1 (walkChain w) = Pi.single a 1 + Pi.single b 1 := by
  induction w with
  | nil =>
    rw [walkChain_nil, map_zero]
    funext v
    simp only [Pi.zero_apply, Pi.add_apply]
    rw [← two_mul, show (2 : F2) = 0 from rfl, zero_mul]
  | cons h w ih =>
    rename_i x y z
    rw [walkChain_cons, map_add, map_add, ih, D1_single, D1_single]
    funext v
    simp only [Pi.add_apply]
    have : ∀ t : F2, t + t = 0 := fun t => by rw [← two_mul, show (2 : F2) = 0 from rfl, zero_mul]
    have h2 := this ((Pi.single y (1 : F2) : V → F2) v)
    change (Pi.single x (1 : F2) : V → F2) v + (Pi.single y (1 : F2) : V → F2) v +
      ((Pi.single y (1 : F2) : V → F2) v + (Pi.single z (1 : F2) : V → F2) v) =
      (Pi.single x (1 : F2) : V → F2) v + (Pi.single z (1 : F2) : V → F2) v
    linear_combination h2

/-- In a connected graph the boundaries of edge chains have dimension at
least `|V| - 1`. -/
theorem finrank_D1_ge (hG : G.Connected) (r : V) :
    Fintype.card V - 1 ≤ finrank F2 ((Sym G).map D1) := by
  let fam : {v // v ≠ r} → (V → F2) := fun v => Pi.single r 1 + Pi.single v.1 1
  have mem : ∀ v, fam v ∈ (Sym G).map D1 := fun v => by
    obtain ⟨w⟩ := hG.preconnected r v.1
    exact ⟨walkChain w, walkChain_mem w, D1_walkChain w⟩
  have li : LinearIndependent F2 fam := by
    rw [linearIndependent_iff']
    intro s g hs i hi
    have := congrFun hs i.1
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      Pi.zero_apply, fam] at this
    rw [Finset.sum_eq_single i] at this
    · simpa [Pi.single_apply, i.2] using this
    · intro j _ hj
      have : i.1 ≠ j.1 := fun e => hj (Subtype.ext e).symm
      simp [Pi.single_apply, i.2, this]
    · intro h; exact absurd hi h
  have h2 : Submodule.span F2 (Set.range fam) ≤ (Sym G).map D1 :=
    Submodule.span_le.mpr (by rintro _ ⟨v, rfl⟩; exact mem v)
  have h3 := Submodule.finrank_mono h2
  rw [finrank_span_eq_card li] at h3
  have : Fintype.card {v // v ≠ r} = Fintype.card V - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  omega

/-! ### Faces -/

section Faces
variable (R : Rotation G)

omit [Fintype V] in
theorem face_pow_add (m n : ℕ) (d : G.Dart) : (R.face ^ m) ((R.face ^ n) d) = (R.face ^ (m + n)) d := by
  rw [pow_add, Equiv.Perm.mul_apply]

omit [Fintype V] in
theorem sameFace_refl (d : G.Dart) : R.SameFace d d := ⟨0, rfl⟩

omit [Fintype V] in
theorem sameFace_trans {a b c : G.Dart} (h : R.SameFace a b) (h' : R.SameFace b c) :
    R.SameFace a c := by
  obtain ⟨m, hm⟩ := h; obtain ⟨n, hn⟩ := h'
  exact ⟨n + m, by rw [← face_pow_add, hm, hn]⟩

theorem sameFace_symm {a b : G.Dart} (h : R.SameFace a b) : R.SameFace b a := by
  obtain ⟨n, hn⟩ := h
  have N := orderOf_pos R.face
  refine ⟨n * (orderOf R.face - 1), ?_⟩
  rw [← hn, face_pow_add]
  have : n * (orderOf R.face - 1) + n = orderOf R.face * n := by
    rw [mul_comm (orderOf R.face)]
    have : orderOf R.face - 1 + 1 = orderOf R.face := Nat.sub_add_cancel N
    calc n * (orderOf R.face - 1) + n = n * (orderOf R.face - 1 + 1) := by ring
      _ = _ := by rw [this]
  rw [this, pow_mul, pow_orderOf_eq_one, one_pow, Equiv.Perm.one_apply]

omit [Fintype V] in
theorem sameFace_face (d : G.Dart) : R.SameFace d (R.face d) := ⟨1, rfl⟩

/-- The face of a dart, as a finite set of darts. -/
noncomputable def orbit (d : G.Dart) : Finset G.Dart := Finset.univ.filter (R.SameFace d)

theorem mem_orbit {d x : G.Dart} : x ∈ orbit R d ↔ R.SameFace d x := by
  simp [orbit]

theorem orbit_eq {d d' : G.Dart} (h : R.SameFace d d') : orbit R d = orbit R d' := by
  ext x
  rw [mem_orbit, mem_orbit]
  exact ⟨fun h' => sameFace_trans R (sameFace_symm R h) h', fun h' => sameFace_trans R h h'⟩

/-- The set of faces. -/
noncomputable def faces : Finset (Finset G.Dart) := Finset.univ.image (orbit R)

/-- The number of faces. -/
noncomputable def faceCount : ℕ := (faces R).card

/-- The indicator function of a face. -/
noncomputable def ind (O : Finset G.Dart) : G.Dart → F2 := fun d => if d ∈ O then 1 else 0

theorem ind_mem {O : Finset G.Dart} (hO : O ∈ faces R) : ind O ∈ Inv R := by
  obtain ⟨d₀, -, rfl⟩ := Finset.mem_image.mp hO
  intro d
  unfold ind
  have : R.face d ∈ orbit R d₀ ↔ d ∈ orbit R d₀ := by
    rw [mem_orbit, mem_orbit]
    exact ⟨fun h => sameFace_trans R h (sameFace_symm R (sameFace_face R d)),
      fun h => sameFace_trans R h (sameFace_face R d)⟩
  simp only [this]

theorem finrank_inv_ge : faceCount R ≤ finrank F2 (Inv R) := by
  let fam : faces R → (G.Dart → F2) := fun O => ind O.1
  have li : LinearIndependent F2 fam := by
    rw [linearIndependent_iff']
    intro s g hs O hO
    obtain ⟨d₀, -, hd⟩ := Finset.mem_image.mp O.2
    have hsum := congrFun hs d₀
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, fam, ind] at hsum
    rw [Finset.sum_eq_single O] at hsum
    · have hin : d₀ ∈ O.1 := by rw [← hd, mem_orbit]; exact sameFace_refl R d₀
      simpa [hin] using hsum
    · intro O' _ hO'
      have : d₀ ∉ O'.1 := by
        intro h
        obtain ⟨d₁, -, hd₁⟩ := Finset.mem_image.mp O'.2
        rw [← hd₁, mem_orbit] at h
        apply hO'
        apply Subtype.ext
        rw [← hd₁, ← hd, orbit_eq R h]
      simp [this]
    · intro h; exact absurd hO h
  have h2 : Submodule.span F2 (Set.range fam) ≤ Inv R :=
    Submodule.span_le.mpr (by rintro _ ⟨O, rfl⟩; exact ind_mem R O.2)
  have h3 := Submodule.finrank_mono h2
  rw [finrank_span_eq_card li, Fintype.card_coe] at h3
  exact h3

theorem add_eq_zero_F2 : ∀ x y : F2, x + y = 0 → y = x := by decide

omit [Fintype V] in
/-- On a connected graph, a face chain without boundary is constant. -/
theorem inv_ker_const (hG : G.Connected) {f : G.Dart → F2} (hf : f ∈ Inv R)
    (h0 : f ∈ LinearMap.ker D2) : ∀ d d', f d = f d' := by
  have hs : ∀ d, f d.symm = f d := fun d =>
    add_eq_zero_F2 _ _ (congrFun (LinearMap.mem_ker.mp h0) d)
  have hn : ∀ d, f (R.next d) = f d := fun d => by
    have := hf d.symm
    rw [R.face_apply, Dart.symm_symm] at this
    rw [this, hs]
  have hpow : ∀ n d, f ((R.next ^ n) d) = f d := by
    intro n
    induction n with
    | zero => intro d; rfl
    | succ n ih => intro d; rw [pow_succ', Equiv.Perm.mul_apply, hn, ih]
  have vert : ∀ d d' : G.Dart, d.fst = d'.fst → f d = f d' := fun d d' e => by
    obtain ⟨n, hn⟩ := R.cyclic d d' e
    rw [← hn, hpow]
  have walk : ∀ {u w : V} (p : G.Walk u w) (x y : G.Dart), x.fst = u → y.fst = w → f x = f y := by
    intro u w p
    induction p with
    | nil => intro x y hx hy; exact vert x y (hx.trans hy.symm)
    | cons h p ih =>
      rename_i a b c
      intro x y hx hy
      let e : G.Dart := ⟨(a, b), h⟩
      rw [vert x e hx, ← hs e]
      exact ih e.symm y rfl hy
  intro d d'
  obtain ⟨p⟩ := hG.preconnected d.fst d'.fst
  exact walk p d d' rfl rfl

omit [Fintype V] in
theorem finrank_inv_ker_le (hG : G.Connected) :
    finrank F2 ↥(Inv R ⊓ LinearMap.ker D2) ≤ 1 := by
  have le : Inv R ⊓ LinearMap.ker (D2 (G := G)) ≤ Submodule.span F2 {(fun _ => 1 : G.Dart → F2)} := by
    rintro f ⟨hf, h0⟩
    by_cases hd : Nonempty G.Dart
    · obtain ⟨d₀⟩ := hd
      rw [Submodule.mem_span_singleton]
      refine ⟨f d₀, ?_⟩
      funext d
      simp [inv_ker_const R hG hf h0 d₀ d]
    · have : f = 0 := funext fun d => absurd ⟨d⟩ hd
      rw [this]; exact Submodule.zero_mem _
  have := Submodule.finrank_mono le
  have h1 := finrank_span_le_card (R := F2) ({(fun _ => 1 : G.Dart → F2)} : Set (G.Dart → F2))
  simp only [Set.toFinset_singleton, Finset.card_singleton] at h1
  omega

end Faces

/-- **Faces span the even edge sets.** In a connected graph with a rotation
system satisfying Euler's formula, every edge chain with zero boundary is
the boundary of a face chain. -/
theorem even_is_boundary (hG : G.Connected) (R : Rotation G)
    (euler : G.edgeFinset.card + 2 ≤ Fintype.card V + faceCount R) :
    Sym G ⊓ LinearMap.ker D1 = (Inv R).map D2 := by
  have le : (Inv R).map D2 ≤ Sym G ⊓ LinearMap.ker D1 := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨D2_mem_sym f, LinearMap.mem_ker.mpr (D1_D2 R hf)⟩
  symm
  apply Submodule.eq_of_le_of_finrank_le le
  obtain ⟨r⟩ := hG.nonempty
  have a1 := finrank_map_add_inf_ker D1 (Sym G)
  have a2 := finrank_sym_le (G := G)
  have a3 := finrank_D1_ge hG r
  have b1 := finrank_map_add_inf_ker D2 (Inv R)
  have b2 := finrank_inv_ge R
  have b3 := finrank_inv_ker_le R hG
  have pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  omega

/-! ### Separation by an even edge set -/

/-- For an edge chain `g` without boundary, a face chain `f` with
`D₂ f = g` assigns a side to every dart. -/
theorem exists_sides (hG : G.Connected) (R : Rotation G)
    (euler : G.edgeFinset.card + 2 ≤ Fintype.card V + faceCount R)
    {g : G.Dart → F2} (hs : g ∈ Sym G) (hb : D1 g = 0) :
    ∃ f ∈ Inv R, ∀ d, f d + f d.symm = g d := by
  have : g ∈ Sym G ⊓ LinearMap.ker D1 := ⟨hs, LinearMap.mem_ker.mpr hb⟩
  rw [even_is_boundary hG R euler] at this
  obtain ⟨f, hf, rfl⟩ := this
  exact ⟨f, hf, fun d => rfl⟩

omit [Fintype V] in
/-- Around a vertex not incident to the chain, the side is constant. -/
theorem side_vertex (R : Rotation G) {f g : G.Dart → F2} (hf : f ∈ Inv R)
    (hfg : ∀ d, f d + f d.symm = g d) {v : V} (hv : ∀ d : G.Dart, d.fst = v → g d = 0) :
    ∀ d d' : G.Dart, d.fst = v → d'.fst = v → f d = f d' := by
  have hs : ∀ d : G.Dart, d.fst = v → f d.symm = f d := fun d h =>
    add_eq_zero_F2 _ _ ((hfg d).trans (hv d h))
  have hn : ∀ d : G.Dart, d.fst = v → f (R.next d) = f d := fun d h => by
    have := hf d.symm
    rw [R.face_apply, Dart.symm_symm] at this
    rw [this, hs d h]
  have hpow : ∀ n (d : G.Dart), d.fst = v → f ((R.next ^ n) d) = f d := by
    intro n
    induction n with
    | zero => intro d _; rfl
    | succ n ih =>
      intro d h
      rw [pow_succ', Equiv.Perm.mul_apply, hn _ (by
        have : ∀ m (x : G.Dart), ((R.next ^ m) x).fst = x.fst := by
          intro m; induction m with
          | zero => intro x; rfl
          | succ m ihm => intro x; rw [pow_succ', Equiv.Perm.mul_apply, R.fst_next, ihm]
        rw [this, h]), ih d h]
  intro d d' h h'
  obtain ⟨n, hn'⟩ := R.cyclic d d' (h.trans h'.symm)
  rw [← hn', hpow n d h]

omit [Fintype V] in
/-- **Separation.** Along a walk avoiding the vertices of an even edge set,
the side does not change. -/
theorem side_walk (R : Rotation G) {f g : G.Dart → F2} (hf : f ∈ Inv R)
    (hfg : ∀ d, f d + f d.symm = g d) :
    ∀ {u w : V} (p : G.Walk u w), (∀ x ∈ p.support, ∀ d : G.Dart, d.fst = x → g d = 0) →
      ∀ d d' : G.Dart, d.fst = u → d'.fst = w → f d = f d' := by
  intro u w p
  induction p with
  | nil =>
    intro hv d d' h h'
    exact side_vertex R hf hfg (hv _ (by simp)) d d' h h'
  | cons h p ih =>
    rename_i a b c
    intro hv d d' hd hd'
    let e : G.Dart := ⟨(a, b), h⟩
    have ha := hv a (by simp)
    rw [side_vertex R hf hfg ha d e hd rfl]
    have : f e.symm = f e := add_eq_zero_F2 _ _ ((hfg e).trans (ha e rfl))
    rw [← this]
    exact ih (fun x hx => hv x (by simp [hx])) e.symm d' rfl hd'

end Q33.PhaseC
