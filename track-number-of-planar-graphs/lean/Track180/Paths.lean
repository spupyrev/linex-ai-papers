import Track180.Disk

/-!
# From vertical fibers to ordered paths (`lem:partition`)

Recover the actual vertex lists of the vertical paths.
-/
namespace Track180
open SimpleGraph Classical

variable {V : Type} {G : SimpleGraph V} {α : Type}

/-- The nonempty fibers are simple paths, in order of increasing layer. -/
def LayeredPartition.VerticalPaths (P : LayeredPartition G α) : Prop :=
  ∀ i : Set.range P.part, ∃ L : List V, L ≠ [] ∧ L.Nodup ∧
    L.Chain' (fun u v => G.Adj u v ∧ P.layer u + 1 = P.layer v) ∧
    ∀ v, v ∈ L ↔ P.index v = i

theorem Vertical.paths [Fintype V] (P : LayeredPartition G Port)
    (h : Vertical G P.layer (fun _ => True) P.part) : P.VerticalPaths := by
  intro i
  let S := Finset.univ.filter (fun v => P.part v = i.val)
  have mem (u : V) : u ∈ S ↔ P.part u = i.val := by simp [S]
  have ne : S.Nonempty := by
    obtain ⟨v,e⟩ := i.property
    exact ⟨v,(mem _).mpr e⟩
  obtain ⟨a,ha,lo⟩ := Finset.exists_min_image S P.layer ne
  obtain ⟨b,hb,hi⟩ := Finset.exists_max_image S P.layer ne
  have same {u v} (hu : u ∈ S) (hv : v ∈ S) : P.part u = P.part v :=
    ((mem _).mp hu).trans ((mem _).mp hv).symm
  have lower (k : ℕ) (hk : P.layer a + k ≤ P.layer b) :
      ∃ v ∈ S, P.layer v + k = P.layer b := by
    induction k with
    | zero => exact ⟨b,hb,rfl⟩
    | succ k ih =>
      obtain ⟨v,hv,lev⟩ := ih (by omega)
      obtain ⟨p,_,_,eq,d⟩ := h.step trivial trivial (same ha hv) (by omega)
      exact ⟨p,(mem _).mpr (eq.trans ((mem _).mp hv)),by omega⟩
  let n := P.layer b - P.layer a + 1
  have lt := lo b hb
  have vertex (j : Fin n) : ∃ v ∈ S, P.layer v = P.layer a + j.val := by
    have hj := j.isLt
    unfold n at hj
    obtain ⟨v,hv,l⟩ := lower (P.layer b - (P.layer a + j.val)) (by omega)
    exact ⟨v,hv,by omega⟩
  choose f hf lev using vertex
  refine ⟨List.ofFn f,by simp [n],List.nodup_ofFn.mpr ?_,List.chain'_iff_get.mpr ?_,?_⟩
  · intro j k e
    apply Fin.ext
    have := lev j
    rw [e,lev] at this
    omega
  · have step (j k : Fin n) (e : j.val + 1 = k.val) :
        G.Adj (f j) (f k) ∧ P.layer (f j) + 1 = P.layer (f k) := by
      have d : P.layer (f j) + 1 = P.layer (f k) := by rw [lev,lev]; omega
      obtain ⟨p,_,adj,eq,dep⟩ := h.step trivial trivial (same (hf j) (hf k)) (by omega)
      have z := P.width_one (eq.trans (same (hf k) (hf j))) (by omega)
      exact ⟨z ▸ adj.symm,d⟩
    intro j hj
    simp only [List.get_eq_getElem,List.getElem_ofFn]
    exact step _ _ rfl
  · intro v
    rw [List.mem_ofFn]
    constructor
    · rintro ⟨j,rfl⟩
      exact Subtype.ext ((mem _).mp (hf j))
    · intro e
      have m := (mem v).mpr (congrArg Subtype.val e)
      have := lo v m
      have := hi v m
      let j : Fin n := ⟨P.layer v - P.layer a,by unfold n; omega⟩
      exact ⟨j,P.width_one (same (hf j) m) (by rw [lev]; simp [j]; omega)⟩

end Track180
