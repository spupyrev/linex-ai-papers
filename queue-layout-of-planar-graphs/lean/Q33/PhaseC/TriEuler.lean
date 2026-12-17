import Q33.PhaseC.Triangulate
import Q33.PhaseC.Euler
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Phase C.1: the triangulation is planar and connected

* `card_dart_T_le`: the triangulation has at most `9` darts per dart of `G`
  (`decode` is injective).
* `card_dart_le_faces`: in a rotation system with triangular faces there are
  at most three darts per face.
* `euler_T`: Euler's inequality `|E| + 2 ≤ |V| + |F|` for the triangulation,
  which is all that `even_is_boundary` needs.
* `T_connected`, `long_of_card`.
-/
namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- In a rotation system with triangular faces every face has at most three
darts. -/
theorem card_dart_le_faces (R : Rotation G) (tri : ∀ d, (R.face ^ 3) d = d) :
    Fintype.card G.Dart ≤ 3 * faceCount R := by
  rw [← Finset.card_univ, Finset.card_eq_sum_card_image (orbit R) Finset.univ]
  unfold faceCount faces
  rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro O hO
  obtain ⟨d₀, -, rfl⟩ := Finset.mem_image.mp hO
  calc _ ≤ ({d₀, R.face d₀, R.face (R.face d₀)} : Finset G.Dart).card := by
        apply Finset.card_le_card
        intro d hd
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
        have : R.SameFace d₀ d := by rw [← mem_orbit, ← hd, mem_orbit]; exact sameFace_refl R d
        obtain ⟨n, hn⟩ := this
        have per : ∀ k, (R.face ^ (3 * k)) d₀ = d₀ := by
          intro k
          induction k with
          | zero => rfl
          | succ k ih => rw [show 3 * (k + 1) = 3 + 3 * k by ring, pow_add, Equiv.Perm.mul_apply, ih, tri]
        rw [← Nat.mod_add_div n 3, pow_add, Equiv.Perm.mul_apply, per] at hn
        have : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
        interval_cases h : n % 3 <;> simp_all [pow_succ, Equiv.Perm.mul_apply]
    _ ≤ 3 := Finset.card_le_three

namespace Tri
variable (R : Rotation G)

theorem adj_vv {u v : V} (h : (T R).Adj (Sum.inl u) (Sum.inl v)) : G.Adj u v := by
  rw [T_adj] at h
  rcases h.2 with h|h
  · exact h
  · exact (h : G.Adj v u).symm

theorem T_ne_vz {u : V} {O : FaceL R} (h : (T R).Adj (Sum.inl u) (Sum.inr (Sum.inr O))) : False := by
  rw [T_adj] at h; rcases h.2 with h|h <;> exact h

theorem T_ne_zz {O P : FaceL R} (h : (T R).Adj (Sum.inr (Sum.inr O)) (Sum.inr (Sum.inr P))) :
    False := by
  rw [T_adj] at h; rcases h.2 with h|h <;> exact h

/-- Code of a dart of the triangulation. -/
noncomputable def decode : (T R).Dart → G.Dart × Fin 9
  | ⟨(Sum.inl u, Sum.inl v), h⟩ => (⟨(u, v), adj_vv R h⟩, 0)
  | ⟨(Sum.inl u, Sum.inr (Sum.inl c)), _⟩ => if u = c.fst then (c, 1) else (R.face.symm c, 3)
  | ⟨(Sum.inr (Sum.inl c), Sum.inl u), _⟩ => if u = c.fst then (c, 2) else (R.face.symm c, 4)
  | ⟨(Sum.inr (Sum.inl d), Sum.inr (Sum.inl c)), _⟩ => if c = R.face d then (d, 5) else (c, 6)
  | ⟨(Sum.inr (Sum.inr _), Sum.inr (Sum.inl d)), _⟩ => (d, 7)
  | ⟨(Sum.inr (Sum.inl d), Sum.inr (Sum.inr _)), _⟩ => (d, 8)
  | ⟨(Sum.inl _, Sum.inr (Sum.inr _)), h⟩ => (T_ne_vz R h).elim
  | ⟨(Sum.inr (Sum.inr _), Sum.inl _), h⟩ => (T_ne_vz R h.symm).elim
  | ⟨(Sum.inr (Sum.inr _), Sum.inr (Sum.inr _)), h⟩ => (T_ne_zz R h).elim

/-- The endpoints of the dart with a given code. -/
noncomputable def recon : G.Dart × Fin 9 → W R × W R
  | (e, k) =>
    match k with
    | 0 => (Sum.inl e.fst, Sum.inl e.snd)
    | 1 => (Sum.inl e.fst, Sum.inr (Sum.inl e))
    | 2 => (Sum.inr (Sum.inl e), Sum.inl e.fst)
    | 3 => (Sum.inl e.fst, Sum.inr (Sum.inl (R.face e)))
    | 4 => (Sum.inr (Sum.inl (R.face e)), Sum.inl e.fst)
    | 5 => (Sum.inr (Sum.inl e), Sum.inr (Sum.inl (R.face e)))
    | 6 => (Sum.inr (Sum.inl (R.face e)), Sum.inr (Sum.inl e))
    | 7 => (Sum.inr (Sum.inr (fl R e)), Sum.inr (Sum.inl e))
    | 8 => (Sum.inr (Sum.inl e), Sum.inr (Sum.inr (fl R e)))

theorem recon_decode (x : (T R).Dart) : recon R (decode R x) = x.toProd := by
  rcases x with ⟨⟨a, b⟩, h⟩
  have h' := h
  rw [T_adj] at h'
  rcases a with u | d | O <;> rcases b with v | c | P <;> simp only [Rel] at h'
  · rfl
  · simp only [decode]
    split_ifs with e
    · simp [recon, e]
    · rcases h'.2 with (e'|e')|e'
      · exact absurd e' e
      · simp [recon, e']
      · exact e'.elim
  · exact (T_ne_vz R h).elim
  · simp only [decode]
    split_ifs with e
    · simp [recon, e]
    · rcases h'.2 with e'|(e'|e')
      · exact e'.elim
      · exact absurd e' e
      · simp [recon, e']
  · simp only [decode]
    split_ifs with e
    · simp [recon, e]
    · rcases h'.2 with e'|e'
      · exact absurd e' e
      · simp [recon, e']
  · rcases h'.2 with e'|e'
    · exact e'.elim
    · simp [decode, recon, e']
  · exact (T_ne_vz R h.symm).elim
  · rcases h'.2 with e'|e'
    · simp [decode, recon, e']
    · exact e'.elim
  · exact (T_ne_zz R h).elim

theorem decode_injective : Function.Injective (decode R) := by
  intro x y h
  have := congrArg (recon R) h
  rw [recon_decode, recon_decode] at this
  exact (Dart.ext_iff x y).mpr this

theorem card_dart_T_le : Fintype.card (T R).Dart ≤ 9 * Fintype.card G.Dart := by
  have := Fintype.card_le_of_injective _ (decode_injective R)
  rw [Fintype.card_prod, Fintype.card_fin, mul_comm] at this
  exact this

theorem card_W : Fintype.card (W R) = Fintype.card V + Fintype.card G.Dart + faceCount R := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_coe]
  unfold faceCount
  ring

variable {R}
variable (long : ∀ d : G.Dart, R.face (R.face d) ≠ d)

/-- **Euler's inequality for the triangulation.** -/
theorem euler_T (euler : G.edgeFinset.card + 2 ≤ Fintype.card V + faceCount R) :
    (T R).edgeFinset.card + 2 ≤ Fintype.card (W R) + faceCount (rot long) := by
  have h1 := (T R).dart_card_eq_twice_card_edges
  have h2 := G.dart_card_eq_twice_card_edges
  have h3 := card_dart_T_le R
  have h4 := card_dart_le_faces (rot long) (rot_face3 long)
  rw [card_W]
  omega

end Tri

namespace Tri
variable (R : Rotation G)

/-- The inclusion of `G` into the triangulation. -/
def embed : G →g T R where
  toFun := Sum.inl
  map_rel' h := (T_adj R).mpr ⟨by simpa using h.ne, .inl h⟩

theorem T_connected (hG : G.Connected) : (T R).Connected := by
  obtain ⟨v₀⟩ := hG.nonempty
  have toV : ∀ w : W R, (T R).Reachable (Sum.inl v₀) w := by
    intro w
    rcases w with v | d | O
    · exact (hG.preconnected v₀ v).map (embed R)
    · have r := (hG.preconnected v₀ d.fst).map (embed R)
      refine r.trans (Adj.reachable ?_)
      exact (T_adj R).mpr ⟨by simp [embed], .inl (.inl rfl)⟩
    · obtain ⟨d, -, hd⟩ := Finset.mem_image.mp O.2
      have r := (hG.preconnected v₀ d.fst).map (embed R)
      refine (r.trans (Adj.reachable ?_)).trans (Adj.reachable (u := Sum.inr (Sum.inl d)) ?_)
      · exact (T_adj R).mpr ⟨by simp [embed], .inl (.inl rfl)⟩
      · refine (T_adj R).mpr ⟨by simp, .inr ?_⟩
        show fl R d = O
        exact Subtype.ext hd
  exact { preconnected := fun a b => (toV a).symm.trans (toV b), nonempty := ⟨Sum.inl v₀⟩ }

omit [Fintype V] in
theorem next_fix_all (R : Rotation G) {x : G.Dart} (h : R.next x = x) :
    ∀ y : G.Dart, y.fst = x.fst → y = x := by
  intro y hy
  obtain ⟨n, hn⟩ := R.cyclic x y hy.symm
  have : ∀ m, (R.next ^ m) x = x := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, h]
  rw [← hn, this]

/-- Faces of a connected graph with at least three vertices have length at
least three. -/
theorem long_of_card (R : Rotation G) (hG : G.Connected) (big : 3 ≤ Fintype.card V) :
    ∀ d : G.Dart, R.face (R.face d) ≠ d := by
  intro d h
  set a := d.fst
  set b := d.snd
  have e1 : (R.face d).fst = b := face_fst d
  have e2 : (R.face d).snd = a := by
    have := face_fst (R := R) (R.face d); rw [h] at this; exact this.symm
  have hs : R.face d = d.symm := (Dart.ext_iff _ _).mpr (Prod.ext e1 e2)
  have fixb : R.next d.symm = d.symm := by rw [next_symm, hs]
  have fixa : R.next d = d := by
    have := congrArg R.face hs; rw [h] at this
    rw [← next_symm, Dart.symm_symm] at this; exact this.symm
  have key : ∀ x y, G.Adj x y → (x = a ∨ x = b) → (y = a ∨ y = b) := by
    intro x y hxy hx
    rcases hx with rfl|rfl
    · have := next_fix_all R fixa ⟨(d.fst, y), hxy⟩ rfl
      right; have := congrArg (fun z : G.Dart => z.snd) this; exact this
    · have := next_fix_all R fixb ⟨(d.snd, y), hxy⟩ rfl
      left; have := congrArg (fun z : G.Dart => z.snd) this; exact this
  have all : ∀ w, w = a ∨ w = b := by
    intro w
    obtain ⟨p⟩ := hG.preconnected a w
    suffices ∀ {x y : V} (q : G.Walk x y), (x = a ∨ x = b) → (y = a ∨ y = b) from this p (.inl rfl)
    intro x y q
    induction q with
    | nil => exact id
    | cons hxy q ih => exact fun hx => ih (key _ _ hxy hx)
  have : Fintype.card V ≤ 2 := by
    calc Fintype.card V = (Finset.univ : Finset V).card := rfl
      _ ≤ ({a, b} : Finset V).card := Finset.card_le_card (fun w _ => by
          rcases all w with rfl|rfl <;> simp)
      _ ≤ 2 := Finset.card_le_two
  omega

end Tri

/-- Every vertex of a nontrivial connected graph starts a dart. -/
theorem dart_at (hG : G.Connected) (big : 1 < Fintype.card V) (v : V) :
    ∃ e : G.Dart, e.fst = v := by
  letI := Fintype.one_lt_card_iff_nontrivial.mp big
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨p⟩ := hG.preconnected v w
  cases p with
  | nil => exact absurd rfl hw
  | cons h _ => exact ⟨⟨(_, _), h⟩, rfl⟩

/-- **Phase C.1.** A connected planar graph with at least three vertices is a
subgraph of a connected graph with a rotation system whose faces are all
triangles and which satisfies Euler's inequality. -/
theorem triangulate (hP : Planar G) (hG : G.Connected) (big : 3 ≤ Fintype.card V) :
    ∃ (W : Type) (_ : Fintype W) (T : SimpleGraph W) (R' : Rotation T) (f : V → W),
      Function.Injective f ∧ (∀ {a b}, G.Adj a b → T.Adj (f a) (f b)) ∧ T.Connected ∧
      (∀ d, (R'.face ^ 3) d = d) ∧
      T.edgeFinset.card + 2 ≤ Fintype.card W + faceCount R' ∧
      Fintype.card V ≤ Fintype.card W := by
  obtain ⟨v⟩ := hG.nonempty
  obtain ⟨e, _⟩ := dart_at hG (by omega) v
  obtain ⟨R, hR⟩ := euler_connected hP hG ⟨_, _, e.adj⟩
  have long := Tri.long_of_card R hG big
  refine ⟨Tri.W R, inferInstance, Tri.T R, Tri.rot long, Sum.inl, Sum.inl_injective,
    fun h => (Tri.embed R).map_rel h, Tri.T_connected R hG, Tri.rot_face3 long, ?_, ?_⟩
  · convert Tri.euler_T long (le_of_eq hR.symm)
  · rw [Tri.card_W]; omega

end Q33.PhaseC
