import Q33.PhaseC.SlotRotation

/-!
# Contacts in the blocks at a slot vertex (`lem:multi-p3t`)

The central triangle can supply a dart after the last dart inside a
block. Its opposite endpoint is the first vertex of segment zero.
-/
namespace Q33.PhaseC.Setup.Creator
open SimpleGraph Classical P3T
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Setup V G} {u : S.T} (N : S.Creator u)

theorem real : ∃ i v, OnPath S.hr0 S.hpar N.hrs (corner S.R N.d i) v := by
  obtain ⟨i,h⟩ := (N.vertices _).mpr (S.tri_rep u)
  exact ⟨i,_,h⟩

theorem central_end {e : G.Dart} (t : S.tri e.fst = u) (ne : S.tri e.snd ≠ u)
    {j : Fin 3} (be : N.block e = j) (outside : (N.ch j).reg e ≠ 1) :
    ∃ z ∈ (N.ch j).seg 0, e.snd = z.fst ∧ segLev S.L ((N.ch j).seg 0) = S.L e.snd := by
  have g := good_sub S.R S.hr0 S.hpar S.o S.g N.sub
  have x := excl_sub S.R S.hr0 S.hpar S.o S.g S.excl_root N.sub
  obtain ⟨hrs, A, B, C, k, Y, k₀, _, _, _, _, _, _, _, _, _, _, hp, head, _⟩ :=
    node_cyc S.R S.hr0 S.hpar S.o S.tri3 g x
  have h := (node_parts S.R S.hr0 S.hpar S.o g).1 e (N.interior t e rfl)
  rcases h with ⟨i,hi⟩|h
  · have eq := (blk_eq S.R S.hr0 S.hpar S.o g hi).symm.trans be
    subst i; exact (outside hi).elim
  have hm : e ∈ [N.d, S.R.face N.d, S.R.face (S.R.face N.d)] := by
    simp only [ind, mem_orbit] at h
    split_ifs at h with hf
    · exact (sameFace_tri S.R S.tri3).mp hf
    · exact absurd h (by decide)
  obtain ⟨i, rfl⟩ : ∃ i : Fin 3, e = (S.R.face ^ (i : ℕ)) N.d := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, by simp [pow_two]⟩
  have eq := (t0_blk S.R S.hr0 S.hpar S.o S.tri3 g i).symm.trans be
  rw [← eq]
  rcases self_onPath_or S.hr0 S.hpar hrs (v := ((S.R.face ^ (i : ℕ)) N.d).snd) with h|⟨h0,-⟩
  · exact (ne ((N.vertices _).mp ⟨i+1, by rw [← (corner_face S.R S.tri3 i).2]; exact h⟩)).elim
  have nil : pathTo S.hr0 S.hpar hrs ((S.R.face ^ (i : ℕ)) N.d).snd = [] := by
    apply List.eq_nil_of_length_eq_zero; rw [pathTo_length]; exact h0
  have he := (head i (hp i)).trans (pathTo_nil_hit S.hr0 S.hpar hrs nil)
  refine ⟨_, List.head_mem (hp i), he.symm, ?_⟩
  rw [← he]
  have aux : ∀ (L : List G.Dart) (h : L ≠ []), segLev S.L L = S.L (L.head h).fst := by
    rintro (_|⟨e,l⟩) h
    · exact absurd rfl h
    · rfl
  exact aux _ _

noncomputable def kind (j : Fin 3) := ctype S.L (minLev S.L N.node) (N.ch j)

theorem neighbor_in {j : Fin 3} {e : G.Dart} (a : Neighbor S u e) (be : N.block e = j)
    (k : N.kind j = 0 ∨ N.kind j = 1) : (N.ch j).reg e = 1 := by
  by_contra out
  obtain ⟨_, _, _, lev⟩ := N.central_end a.1 a.2.1 be out
  rw [a.2.2, N.tlev_eq] at lev
  unfold kind ctype at k
  rw [lev, if_neg (by omega)] at k
  split at k <;> revert k <;> decide

theorem slot_address {c : DTree G} {p : List (Fin 3)} {l r : E3} {i k : Fin 3}
    (h : SlotRel S.R S.hr0 S.hpar S.L S.t₀ c N.node p l r i k) {a : V} (ta : S.tri a = u) :
    AtE S.R S.hr0 S.hpar S.L S.t₀ c a (.inr p) := by
  obtain ⟨i,hi⟩ := (N.vertices a).mpr ta
  exact .inr ⟨_,_,_,_,_,_,h,⟨_,_,_,_,N.hrs,i,rfl,hi⟩,rfl⟩

theorem slot_neighbor {c : DTree G} {ax : E3} {e : G.Dart} (a : Neighbor S u e)
    (atx : AtE S.R S.hr0 S.hpar S.L S.t₀ c e.fst ax) :
    AtE S.R S.hr0 S.hpar S.L S.t₀ c e.snd (S.vtx e.snd).2 ∧ (S.vtx e.snd).2 ≠ ax := by
  have n := a.1.trans_ne a.2.1.symm
  obtain ⟨b,hb,-⟩ := S.nbr_item (S.atE_root atx) [] ax ax atx e.adj (S.tri_ne n)
    (by rw [a.2.2, ← a.1, S.tlev_tri])
  obtain ⟨_, v⟩ := S.vtx_atE hb
  rw [v]
  exact ⟨hb, fun eq => S.tri_ne n ((S.atE_X atx hb).mp eq).symm⟩

theorem slot_range {c : DTree G} {p : List (Fin 3)} {l r ax : E3} {i k j : Fin 3}
    (h : SlotRel S.R S.hr0 S.hpar S.L S.t₀ c (N.ch j) p l r i k)
    {e : G.Dart} (a : Neighbor S u e) (be : N.block e = j)
    (atx : AtE S.R S.hr0 S.hpar S.L S.t₀ c e.fst ax) :
    (S.vtx e.snd).2 = l ∨ (S.vtx e.snd).2 = r ∨ ∃ q, (S.vtx e.snd).2 = .inr (p ++ q) := by
  have lev : S.L e.snd = minLev S.L c + 1 := by
    rw [a.2.2, ← a.1, S.tlev_tri]; exact S.X_lev atx rfl
  apply S.slot_addr h _ lev (slot_neighbor a atx).1
  by_cases m : (N.ch j).reg e = 1
  · have g := (good_sub S.R S.hr0 S.hpar S.o S.g N.sub).2.2.2 j
    exact far_end S.R (good_inv S.R S.hr0 S.hpar S.o g) (good_D2 S.R S.hr0 S.hpar S.o g)
      (closed_of_good S.R S.hr0 S.hpar S.o g ⟨_, m⟩) m
  obtain ⟨z,hz,ez,-⟩ := N.central_end a.1 a.2.1 be m
  left; rw [ez]
  exact List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_left _ hz))

end Q33.PhaseC.Setup.Creator
