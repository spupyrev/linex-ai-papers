import Q33.Planar
import Mathlib.Logic.Function.Iterate

/-!
# Rotation systems from triangular face permutations

A permutation `φ` of the darts with `(φ d).fst = d.snd` and `φ³ = id`
determines the rotation `next d = φ d.symm`. If `next` is cyclic at every
vertex, this is a rotation system whose face permutation is `φ` and whose
faces are all triangles. Used for the triangulation step (Phase C.1).
-/
namespace Q33
open SimpleGraph

variable {W : Type} {H : SimpleGraph W}

/-- The rotation system with face permutation `phi`. -/
def Rotation.ofPhi (phi : H.Dart → H.Dart) (fst : ∀ d, (phi d).fst = d.snd)
    (tri : ∀ d, phi (phi (phi d)) = d)
    (cyc : ∀ d d' : H.Dart, d.fst = d'.fst → ∃ n : ℕ, (fun x => phi x.symm)^[n] d = d') :
    Rotation H where
  next :=
    { toFun := fun d => phi d.symm
      invFun := fun d => (phi (phi d)).symm
      left_inv := fun d => by simp only [tri, Dart.symm_symm]
      right_inv := fun d => by simp only [Dart.symm_symm, tri] }
  fst_next d := by simp only [Equiv.coe_fn_mk, fst]; rfl
  cyclic d d' h := by
    obtain ⟨n, hn⟩ := cyc d d' h
    refine ⟨n, ?_⟩
    rw [← hn, Equiv.Perm.coe_pow]
    rfl

theorem Rotation.ofPhi_face (phi : H.Dart → H.Dart) (fst) (tri) (cyc) (d : H.Dart) :
    (Rotation.ofPhi phi fst tri cyc).face d = phi d := by
  simp [Rotation.face_apply, Rotation.ofPhi, Dart.symm_symm]

theorem Rotation.ofPhi_face3 (phi : H.Dart → H.Dart) (fst) (tri) (cyc) (d : H.Dart) :
    ((Rotation.ofPhi phi fst tri cyc).face ^ 3) d = d := by
  simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, Rotation.ofPhi_face]
  exact tri d

end Q33
