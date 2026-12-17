import Q33.PhaseC.Sweep

/-!
# The child sector inside one block (`lem:new-structure`)

Close a putative intervening low edge by a low walk and a prefix of the
chord. The resulting mod-2 chain has zero boundary. Its face colouring
changes exactly once along the chord walk, while it must be constant
along the walk joining two contacts of the same child component.
-/

namespace Q33.PhaseC
open SimpleGraph Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {R : Rotation G}

omit [Fintype V] in
theorem walk_support {x y : V} {w : G.Walk x y} {e : G.Dart} (h : walkChain w e ≠ 0) :
    e.fst ∈ w.support := by
  obtain ⟨b, hb, rfl|rfl⟩ := listChain_supp (L := w.darts) h
  · exact w.dart_fst_mem_support_of_mem_darts hb
  · exact w.dart_snd_mem_support_of_mem_darts hb

namespace Sweep
variable {C : List G.Dart} {D : G.Dart → F2} (W : Sweep R C D)
include W

omit [Fintype V] in
theorem prefix_walk (i : ℕ) (hi : i < C.length) (h0 : 0 < C.length) :
    ∃ w : G.Walk C[i].snd C[0].fst, ∀ e ∈ w.darts, e.symm ∈ C := by
  induction i with
  | zero =>
    refine ⟨.cons C[0].adj.symm .nil, ?_⟩
    intro e he
    simp only [Walk.darts_cons, Walk.darts_nil, List.mem_singleton] at he
    subst e
    exact List.getElem_mem _
  | succ i ih =>
    obtain ⟨w, hw⟩ := ih (by omega)
    have e := W.cons i hi
    have adj : G.Adj C[i+1].snd C[i].snd := by rw [e]; exact C[i+1].adj.symm
    refine ⟨.cons adj w, ?_⟩
    intro b hb
    rw [Walk.darts_cons, List.mem_cons] at hb
    rcases hb with rfl|hb
    · have eq : (⟨(_, _), adj⟩ : G.Dart).symm = C[i+1] := by
        apply Dart.ext
        exact Prod.ext e rfl
      rw [eq]; exact List.getElem_mem _
    exact hw b hb

theorem separates (conn : G.Connected)
    (euler : G.edgeFinset.card + 2 ≤ Fintype.card V + faceCount R)
    (X L H : V → Prop) (xl : ∀ v, X v → ¬ L v) (xh : ∀ v, X v → ¬ H v) (lh : ∀ v, L v → ¬ H v)
    (inner : ∀ i (h : i+1 < C.length), X C[i].snd)
    (ends : ∀ e ∈ C, ¬ H e.fst ∧ ¬ H e.snd)
    (h0 : 0 < C.length) {a m b : G.Dart}
    (ha : OnC C D a) (hm : OnC C D m) (hb : OnC C D b)
    (la : klex (keyC R C a) (keyC R C m)) (lb : klex (keyC R C m) (keyC R C b))
    (lm : L m.snd) (low : Via G L m.snd C[0].fst)
    (high : Via G H a.snd b.snd) : False := by
  obtain ⟨⟨i, hi, em⟩, -⟩ := id hm
  have xm : X m.fst := em.symm ▸ inner i hi
  have pos : klex (0,0) (keyC R C m) := by unfold klex at *; omega
  have notIncoming : ∀ j (hj : j+1 < C.length), m ≠ C[j].symm := by
    intro j hj eq
    cases j with
    | zero =>
      rw [eq, keyC_eq R W.inj h0 rfl, rd_self] at pos
      exact klex_irrefl _ pos
    | succ j =>
      have l : L C[j].snd := by rw [W.cons j (by omega)]; rw [eq] at lm; exact lm
      exact xl _ (inner j (by omega)) l
  obtain ⟨back, hp⟩ := W.prefix_walk i (by omega) h0
  obtain ⟨w, hw⟩ := low
  let g : G.Dart → F2 := walkChain back + pairf m + walkChain w
  have sym : g ∈ Sym G := (Sym G).add_mem
    ((Sym G).add_mem (walkChain_mem back) (pairf_mem m)) (walkChain_mem w)
  have zero : D1 g = 0 := by
    simp only [g, map_add, D1_walkChain, pairf, D1_single, Dart.symm_toProd, Prod.fst_swap, em]
    funext v
    simp only [Pi.add_apply, Pi.zero_apply]
    generalize (Pi.single C[i].snd (1 : F2) : V → F2) v = x
    generalize (Pi.single C[0].fst (1 : F2) : V → F2) v = y
    generalize (Pi.single m.snd (1 : F2) : V → F2) v = z
    revert x y z; decide
  obtain ⟨F, hF, fg⟩ := exists_sides conn R euler sym zero
  have pre {e : G.Dart} (nz : walkChain back e ≠ 0) : e ∈ C ∨ e.symm ∈ C := by
    obtain ⟨d, hd, rfl|rfl⟩ := listChain_supp (L := back.darts) nz
    · exact .inr (hp _ hd)
    · exact .inl (hp _ hd)
  have off (e : G.Dart) (h : H e.fst) : g e = 0 := by
    have p : walkChain back e = 0 := by
      apply Classical.byContradiction; intro nz
      rcases pre nz with mem|mem
      · exact (ends _ mem).1 h
      · exact (ends _ mem).2 h
    have q : pairf m e = 0 := by
      apply Classical.byContradiction; intro nz
      rcases pairf_supp nz with rfl|rfl
      · exact xh _ xm h
      · exact lh _ lm h
    have r : walkChain w e = 0 := by
      apply Classical.byContradiction; intro nz
      exact lh _ (hw _ (walk_support nz)) h
    simp [g, p, q, r]
  have step : ∀ e : G.Dart, OnC C D e → e ∉ C → e.symm ∉ C → (F e = F e.symm ↔ e ≠ m) := by
    intro e he n nr
    obtain ⟨⟨j, hj, ej⟩, -⟩ := he
    have xe : X e.fst := ej.symm ▸ inner j hj
    have p : walkChain back e = 0 := by
      apply Classical.byContradiction; intro nz; exact (pre nz).elim n nr
    have r : walkChain w e = 0 := by
      apply Classical.byContradiction; intro nz; exact xl _ xe (hw _ (walk_support nz))
    have h := fg e
    simp only [g, Pi.add_apply, p, r, zero_add, add_zero] at h
    constructor
    · intro eq same
      subst e
      rw [eq, F2_self, pairf, pair_apply, if_pos rfl] at h
      exact absurd h (by decide)
    · intro ne
      have q : pairf m e = 0 := by
        apply Classical.byContradiction; intro nz
        have eq := (pairf_supp nz).resolve_left ne
        rw [eq] at xe
        exact xl _ xe lm
      exact (add_eq_zero_F2 _ _ (h.trans q)).symm
  obtain ⟨z, hz⟩ := high
  have avoid : ∀ v ∈ z.support, ∀ d : G.Dart, d.fst = v → g d = 0 := by
    rintro v hv d rfl; exact off d (hz _ hv)
  have same : F a = F b := by
    have fa := add_eq_zero_F2 _ _ ((fg a.symm).trans (avoid _ z.start_mem_support _ rfl))
    have fb := add_eq_zero_F2 _ _ ((fg b.symm).trans (avoid _ z.end_mem_support _ rfl))
    exact fa.trans ((side_walk R hF fg z avoid a.symm b.symm rfl rfl).trans fb.symm)
  have left := (W.color hm notIncoming pos hF step ha h0).mpr la
  have right := (W.color hm notIncoming pos hF step hb h0).mp (same.symm.trans left)
  exact klex_irrefl _ (klex_trans lb right)

end Sweep
end Q33.PhaseC
