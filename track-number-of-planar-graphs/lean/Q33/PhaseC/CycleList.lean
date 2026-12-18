import Q33.PhaseC.Jordan

/-!
# Simple cycles from lists of darts

Boundaries of the regions of the tripod recursion are built by concatenating
tree paths and boundary arcs. `SimpleCycle.ofList` packages a closed list of
darts with distinct start vertices as a `SimpleCycle`, and its edge chain is
the sum of the edge chains of its darts (`ofList_chain`).
-/
namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- The edge chain of one edge. -/
noncomputable def pairf (d : G.Dart) : G.Dart → F2 := Pi.single d 1 + Pi.single d.symm 1

/-- The edge chain of a list of darts. -/
noncomputable def listChain (L : List G.Dart) : G.Dart → F2 := (L.map pairf).sum

omit [Fintype V] in
theorem listChain_append (L M : List G.Dart) :
    listChain (L ++ M) = listChain L + listChain M := by
  simp [listChain]

omit [Fintype V] in
theorem pairf_symm (d : G.Dart) : pairf d.symm = pairf (G := G) d := by
  simp [pairf, Dart.symm_symm, add_comm]

omit [Fintype V] in
theorem listChain_reverse_symm (L : List G.Dart) :
    listChain (L.reverse.map Dart.symm) = listChain L := by
  simp only [listChain, List.map_map, List.map_reverse, List.sum_reverse]
  congr 1
  apply List.map_congr_left
  intro d _
  exact pairf_symm d

/-- A closed list of at least three darts with distinct start vertices. -/
def SimpleCycle.ofList (L : List G.Dart) (m : ℕ) (hm : L.length = m + 3)
    (chain : L.Chain' fun d e => d.snd = e.fst)
    (wrap : (L.getLast (by intro h; simp [h] at hm)).snd = (L.head (by intro h; simp [h] at hm)).fst)
    (nd : (L.map fun d => d.fst).Nodup) : SimpleCycle G m where
  c i := L[i.val]'(by omega)
  next i := by
    rw [List.chain'_iff_get] at chain
    have hv := Fin.val_add_one i
    split_ifs at hv with hl
    · have hi : i.val = m + 2 := by rw [hl]; rfl
      simp only [hv]
      rw [List.getLast_eq_getElem, List.head_eq_getElem] at wrap
      convert wrap using 3; simp [hi, hm]
    · have hi : i.val + 1 < m + 3 := by
        have : i.val ≠ m + 2 := fun e => hl (Fin.ext e)
        omega
      simp only [hv]
      exact chain i.val (by omega)
  inj i j h := by
    have := (List.nodup_iff_injective_getElem.mp nd)
    have e : (L.map fun d => d.fst)[i.val]'(by simp; omega) =
        (L.map fun d => d.fst)[j.val]'(by simp; omega) := by simpa using h
    have hl : (L.map fun d => d.fst).length = m + 3 := by simp [hm]
    have := @this ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ e
    exact Fin.ext (by simpa using this)

omit [Fintype V] in
theorem SimpleCycle.ofList_chain (L : List G.Dart) (m : ℕ) (hm : L.length = m + 3) (chain wrap nd) :
    (SimpleCycle.ofList L m hm chain wrap nd).chain = listChain L := by
  unfold SimpleCycle.chain listChain
  rw [← Fin.sum_univ_fun_getElem]
  exact Equiv.sum_comp (finCongr hm.symm) (fun j : Fin L.length => pairf L[j.val])

end Q33.PhaseC
