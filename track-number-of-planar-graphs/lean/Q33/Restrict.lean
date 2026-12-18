import Q33.Planar
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Path

/-!
# Planarity of connected components (Phase C, step 1)

The rotation system of `G` restricts to every connected component, and
Euler's formula for the component in `G` is Euler's formula for the
component as a graph of its own. Thus every connected component of a planar
graph is a connected planar graph.
-/
namespace Q33
open SimpleGraph Classical

variable {V : Type} {G : SimpleGraph V} (C : G.ConnectedComponent)

/-- The part of the partition with index `i`. -/
abbrev part {ι : Type} (G : SimpleGraph V) (f : V → ι) (i : ι) : SimpleGraph {v // f v = i} :=
  G.induce {v | f v = i}

/-- The connected component `C` as a graph of its own. -/
abbrev compGraph (C : G.ConnectedComponent) : SimpleGraph {v // G.connectedComponentMk v = C} :=
  part G G.connectedComponentMk C

theorem compGraph_connected : (compGraph C).Connected := C.connected_induce_supp

/-- A dart of the component is a dart of `G`. -/
def incl (d : (compGraph C).Dart) : G.Dart := ⟨(d.fst.1, d.snd.1), d.adj⟩

theorem incl_injective : Function.Injective (incl C) := by
  rintro ⟨⟨a,b⟩,h⟩ ⟨⟨a',b'⟩,h'⟩ e
  simp only [incl, Dart.mk.injEq, Prod.mk.injEq] at e
  obtain ⟨e1, e2⟩ := e
  have : a = a' := Subtype.ext e1
  have : b = b' := Subtype.ext e2
  subst a' b'
  rfl

theorem comp_snd (d : G.Dart) : G.connectedComponentMk d.snd = G.connectedComponentMk d.fst :=
  (ConnectedComponent.connectedComponentMk_eq_of_adj d.adj).symm

/-- A dart of `G` leaving `C` is a dart of the component. -/
def lift (d : G.Dart) (h : G.connectedComponentMk d.fst = C) : (compGraph C).Dart :=
  ⟨(⟨d.fst, h⟩, ⟨d.snd, (comp_snd d).trans h⟩), d.adj⟩

@[simp] theorem incl_lift (d : G.Dart) (h) : incl C (lift C d h) = d := rfl

theorem incl_symm (d : (compGraph C).Dart) : incl C d.symm = (incl C d).symm := rfl

variable (R : Rotation G)

theorem next_symm_fst (d : G.Dart) : (R.next.symm d).fst = d.fst := by
  have := R.fst_next (R.next.symm d)
  rw [Equiv.apply_symm_apply] at this
  exact this.symm

/-- The restriction of a rotation system to a component. -/
def Rotation.restrict : Rotation (compGraph C) where
  next :=
    { toFun := fun d => lift C (R.next (incl C d)) (by rw [R.fst_next]; exact d.fst.2)
      invFun := fun d => lift C (R.next.symm (incl C d)) (by rw [next_symm_fst]; exact d.fst.2)
      left_inv := fun d => incl_injective C (by simp)
      right_inv := fun d => incl_injective C (by simp) }
  fst_next d := Subtype.ext (R.fst_next (incl C d))
  cyclic d d' h := by
    have key : ∀ n : ℕ, ∀ x, incl C ((((
        { toFun := fun d => lift C (R.next (incl C d)) (by rw [R.fst_next]; exact d.fst.2)
          invFun := fun d => lift C (R.next.symm (incl C d))
            (by rw [next_symm_fst]; exact d.fst.2)
          left_inv := fun d => incl_injective C (by simp)
          right_inv := fun d => incl_injective C (by simp) } :
          Equiv.Perm (compGraph C).Dart)) ^ n) x) = (R.next ^ n) (incl C x) := by
      intro n
      induction n with
      | zero => intro x; rfl
      | succ n ih =>
        intro x
        rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, ← ih]
        rfl
    obtain ⟨n, hn⟩ := R.cyclic (incl C d) (incl C d') (congrArg Subtype.val h)
    exact ⟨n, incl_injective C ((key n d).trans hn)⟩

theorem restrict_next (d : (compGraph C).Dart) :
    incl C ((R.restrict C).next d) = R.next (incl C d) := rfl

theorem restrict_face (d : (compGraph C).Dart) :
    incl C ((R.restrict C).face d) = R.face (incl C d) := rfl

theorem restrict_face_pow (n : ℕ) (d : (compGraph C).Dart) :
    incl C (((R.restrict C).face ^ n) d) = (R.face ^ n) (incl C d) := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, restrict_face, ih]

theorem face_comp (d : G.Dart) :
    G.connectedComponentMk (R.face d).fst = G.connectedComponentMk d.fst := by
  rw [R.face_apply, R.fst_next]
  exact comp_snd d

theorem face_pow_comp (n : ℕ) (d : G.Dart) :
    G.connectedComponentMk ((R.face ^ n) d).fst = G.connectedComponentMk d.fst := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, face_comp, ih]

theorem restrict_sameFace (d d' : (compGraph C).Dart) :
    (R.restrict C).SameFace d d' ↔ R.SameFace (incl C d) (incl C d') := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [← restrict_face_pow, hn]⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, incl_injective C (by rw [restrict_face_pow, hn])⟩

variable [Fintype V]

open Classical in
theorem orbit_map (d : (compGraph C).Dart) :
    (Finset.univ.filter ((R.restrict C).SameFace d)).map ⟨incl C, incl_injective C⟩ =
      Finset.univ.filter (R.SameFace (incl C d)) := by
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (restrict_sameFace C R d y).mp hy
  · rintro ⟨n, hn⟩
    have hx : G.connectedComponentMk x.fst = C := by
      rw [← hn, face_pow_comp]; exact d.fst.2
    refine ⟨lift C x hx, (restrict_sameFace C R d _).mpr ⟨n, hn⟩, rfl⟩

omit [Fintype V] in
/-- Every vertex of the component lies in its unique component. -/
theorem compGraph_comp (C' : (compGraph C).ConnectedComponent) (w) :
    (compGraph C).connectedComponentMk w = C' := by
  induction C' using ConnectedComponent.ind with
  | h v => exact ConnectedComponent.sound ((compGraph_connected C).preconnected w v)

theorem compVerts_restrict (C' : (compGraph C).ConnectedComponent) :
    compVerts C' = compVerts C := by
  have h1 : compVerts C' = Fintype.card {v // G.connectedComponentMk v = C} := by
    unfold compVerts
    have key : ∀ w ∈ (Finset.univ : Finset {v // G.connectedComponentMk v = C}),
        (compGraph C).connectedComponentMk w = C' := fun w _ => compGraph_comp C C' w
    rw [← Finset.card_univ]
    convert congrArg Finset.card (Finset.filter_true_of_mem key)
  rw [h1]
  unfold compVerts
  rw [Fintype.card_subtype]

theorem compEdges_restrict (C' : (compGraph C).ConnectedComponent) :
    compEdges C' = compEdges C := by
  have h1 : compEdges C' = (compGraph C).edgeFinset.card := by
    unfold compEdges
    have key : ∀ e ∈ (compGraph C).edgeFinset, ∀ v ∈ e,
        (compGraph C).connectedComponentMk v = C' := fun e _ v _ => compGraph_comp C C' v
    convert congrArg Finset.card (Finset.filter_true_of_mem key)
  rw [h1]
  unfold compEdges
  apply Finset.card_bij (fun e _ => Sym2.map Subtype.val e)
  · intro e he
    induction e using Sym2.ind with
    | h x y =>
      simp only [mem_edgeFinset, mem_edgeSet, Sym2.map_pair_eq, Finset.mem_filter,
        Sym2.mem_iff] at he ⊢
      refine ⟨he, ?_⟩
      rintro v (rfl|rfl)
      · exact x.2
      · exact y.2
  · intro a _ b _ h
    exact Sym2.map.injective Subtype.val_injective h
  · intro e he
    induction e using Sym2.ind with
    | h x y =>
      simp only [Finset.mem_filter, mem_edgeFinset, mem_edgeSet, Sym2.mem_iff] at he
      obtain ⟨adj, hc⟩ := he
      refine ⟨s(⟨x, hc x (.inl rfl)⟩, ⟨y, hc y (.inr rfl)⟩), ?_, ?_⟩
      · simpa [mem_edgeFinset, mem_edgeSet] using adj
      · simp

theorem compFaces_restrict (C' : (compGraph C).ConnectedComponent) :
    (R.restrict C).compFaces C' = R.compFaces C := by
  have h1 : (R.restrict C).compFaces C' =
      (Finset.univ.image fun d => Finset.univ.filter ((R.restrict C).SameFace d)).card := by
    unfold Rotation.compFaces
    have key : ∀ d ∈ (Finset.univ : Finset (compGraph C).Dart),
        (compGraph C).connectedComponentMk d.fst = C' := fun d _ => compGraph_comp C C' d.fst
    convert congrArg (fun s => (Finset.image (fun d =>
      Finset.univ.filter ((R.restrict C).SameFace d)) s).card) (Finset.filter_true_of_mem key)
  rw [h1]
  unfold Rotation.compFaces
  apply Finset.card_bij (fun S _ => S.map ⟨incl C, incl_injective C⟩)
  · intro S hS
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hS
    obtain ⟨d, rfl⟩ := hS
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨incl C d, d.fst.2, (orbit_map C R d).symm⟩
  · intro a _ b _ h
    exact Finset.map_injective _ h
  · intro T hT
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hT
    obtain ⟨d, hd, rfl⟩ := hT
    exact ⟨Finset.univ.filter ((R.restrict C).SameFace (lift C d hd)), by simp, orbit_map C R _⟩

/-- **Components of planar graphs are planar.** -/
theorem planar_comp (hG : Planar G) (C : G.ConnectedComponent)
    (hC : ∃ v w, G.Adj v w ∧ G.connectedComponentMk v = C) : Planar (compGraph C) := by
  obtain ⟨R, hR⟩ := hG
  refine ⟨R.restrict C, fun C' _ => ?_⟩
  rw [compVerts_restrict, compEdges_restrict, compFaces_restrict]
  exact hR C hC

end Q33
