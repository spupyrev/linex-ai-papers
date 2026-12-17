import Q33.PhaseC.ExplicitStep

/-!
# Label colourings (`sec:tripod-decomposition`)

The boundary of a region is made of at most three segments, each inside one
boundary tripod. The colouring for Sperner's lemma uses three consecutive
nonempty runs refining these segments: the segments themselves if there are
three, and otherwise a segment is split (`refine_runs`). Each run then lies in
a single segment, so every colour class lies in one boundary tripod.
-/
namespace Q33.PhaseC
open SimpleGraph Classical

variable {α : Type}

/-- Splitting a list of length at least two into two nonempty parts. -/
theorem split2 {S : List α} (h : 2 ≤ S.length) : ∃ X Y : List α, S = X ++ Y ∧ X ≠ [] ∧ Y ≠ [] :=
  ⟨S.take 1, S.drop 1, (List.take_append_drop 1 S).symm,
    by intro e; rw [List.take_eq_nil_iff] at e; rcases e with e|e; omega; subst e; simp at h,
    by intro e; rw [List.drop_eq_nil_iff] at e; omega⟩

/-- Splitting a list of length at least three into three nonempty parts. -/
theorem split3' {S : List α} (h : 3 ≤ S.length) :
    ∃ X Y Z : List α, S = X ++ Y ++ Z ∧ X ≠ [] ∧ Y ≠ [] ∧ Z ≠ [] := by
  refine ⟨S.take 1, (S.drop 1).take 1, S.drop 2, ?_, ?_, ?_, ?_⟩
  · rw [List.append_assoc]
    nth_rewrite 1 [← List.take_append_drop 1 S]
    congr 1
    nth_rewrite 1 [← List.take_append_drop 1 (S.drop 1)]
    rw [List.drop_drop]
  · intro e; rw [List.take_eq_nil_iff] at e; rcases e with e|e; omega; subst e; simp at h
  · intro e; rw [List.take_eq_nil_iff, List.drop_eq_nil_iff] at e
    rcases e with e|e
    · omega
    · omega
  · intro e; rw [List.drop_eq_nil_iff] at e; omega

/-- **Refining runs.** A list of length at least three, cut into three
(possibly empty) segments, is also cut into three nonempty runs, each inside
one segment. -/
theorem refine_runs {S₁ S₂ S₃ : List α} (h : 3 ≤ (S₁ ++ S₂ ++ S₃).length) :
    ∃ A B C : List α, S₁ ++ S₂ ++ S₃ = A ++ B ++ C ∧ A ≠ [] ∧ B ≠ [] ∧ C ≠ [] ∧
      (∃ j : Fin 3, ∀ x ∈ A, x ∈ ![S₁, S₂, S₃] j) ∧ (∃ j : Fin 3, ∀ x ∈ B, x ∈ ![S₁, S₂, S₃] j) ∧
      (∃ j : Fin 3, ∀ x ∈ C, x ∈ ![S₁, S₂, S₃] j) := by
  have in1 : ∀ x ∈ S₁, x ∈ ![S₁, S₂, S₃] 0 := fun x h => h
  have in2 : ∀ x ∈ S₂, x ∈ ![S₁, S₂, S₃] 1 := fun x h => h
  have in3 : ∀ x ∈ S₃, x ∈ ![S₁, S₂, S₃] 2 := fun x h => h
  have sub : ∀ {X S : List α} {j : Fin 3}, (∀ x ∈ S, x ∈ ![S₁, S₂, S₃] j) →
      (∀ x ∈ X, x ∈ S) → ∃ j : Fin 3, ∀ x ∈ X, x ∈ ![S₁, S₂, S₃] j :=
    fun {X S j} hS hX => ⟨j, fun x hx => hS x (hX x hx)⟩
  by_cases e1 : S₁ = [] <;> by_cases e2 : S₂ = [] <;> by_cases e3 : S₃ = []
  · subst e1 e2 e3; simp at h
  · -- only `S₃`
    subst e1 e2
    simp only [List.nil_append] at h ⊢
    obtain ⟨X, Y, Z, e, hX, hY, hZ⟩ := split3' h
    refine ⟨X, Y, Z, e, hX, hY, hZ, sub in3 ?_, sub in3 ?_, sub in3 ?_⟩ <;> intro x hx <;> rw [e] <;>
      simp [hx]
  · subst e1 e3
    simp only [List.nil_append, List.append_nil] at h ⊢
    obtain ⟨X, Y, Z, e, hX, hY, hZ⟩ := split3' h
    refine ⟨X, Y, Z, e, hX, hY, hZ, sub in2 ?_, sub in2 ?_, sub in2 ?_⟩ <;> intro x hx <;> rw [e] <;>
      simp [hx]
  · -- `S₂` and `S₃`: split the longer
    subst e1
    simp only [List.nil_append] at h ⊢
    by_cases l2 : 2 ≤ S₂.length
    · obtain ⟨X, Y, e, hX, hY⟩ := split2 l2
      refine ⟨X, Y, S₃, by rw [e], hX, hY, e3, sub in2 ?_, sub in2 ?_, sub in3 (fun x h => h)⟩ <;>
        intro x hx <;> rw [e] <;> simp [hx]
    · have l3 : 2 ≤ S₃.length := by
        have : S₂.length ≠ 0 := by intro h'; exact e2 (List.length_eq_zero_iff.mp h')
        simp at h; omega
      obtain ⟨X, Y, e, hX, hY⟩ := split2 l3
      refine ⟨S₂, X, Y, by rw [e, List.append_assoc], e2, hX, hY, sub in2 (fun x h => h),
        sub in3 ?_, sub in3 ?_⟩ <;> intro x hx <;> rw [e] <;> simp [hx]
  · subst e2 e3
    simp only [List.append_nil] at h ⊢
    obtain ⟨X, Y, Z, e, hX, hY, hZ⟩ := split3' h
    refine ⟨X, Y, Z, e, hX, hY, hZ, sub in1 ?_, sub in1 ?_, sub in1 ?_⟩ <;> intro x hx <;> rw [e] <;>
      simp [hx]
  · subst e2
    simp only [List.append_nil] at h ⊢
    by_cases l1 : 2 ≤ S₁.length
    · obtain ⟨X, Y, e, hX, hY⟩ := split2 l1
      refine ⟨X, Y, S₃, by rw [e], hX, hY, e3, sub in1 ?_, sub in1 ?_, sub in3 (fun x h => h)⟩ <;>
        intro x hx <;> rw [e] <;> simp [hx]
    · have l3 : 2 ≤ S₃.length := by
        have : S₁.length ≠ 0 := by intro h'; exact e1 (List.length_eq_zero_iff.mp h')
        simp at h; omega
      obtain ⟨X, Y, e, hX, hY⟩ := split2 l3
      refine ⟨S₁, X, Y, by rw [e, List.append_assoc], e1, hX, hY, sub in1 (fun x h => h),
        sub in3 ?_, sub in3 ?_⟩ <;> intro x hx <;> rw [e] <;> simp [hx]
  · subst e3
    simp only [List.append_nil] at h ⊢
    by_cases l1 : 2 ≤ S₁.length
    · obtain ⟨X, Y, e, hX, hY⟩ := split2 l1
      refine ⟨X, Y, S₂, by rw [e], hX, hY, e2, sub in1 ?_, sub in1 ?_, sub in2 (fun x h => h)⟩ <;>
        intro x hx <;> rw [e] <;> simp [hx]
    · have l2 : 2 ≤ S₂.length := by
        have : S₁.length ≠ 0 := by intro h'; exact e1 (List.length_eq_zero_iff.mp h')
        simp at h; omega
      obtain ⟨X, Y, e, hX, hY⟩ := split2 l2
      refine ⟨S₁, X, Y, by rw [e, List.append_assoc], e1, hX, hY, sub in1 (fun x h => h),
        sub in2 ?_, sub in2 ?_⟩ <;> intro x hx <;> rw [e] <;> simp [hx]
  · exact ⟨S₁, S₂, S₃, rfl, e1, e2, e3, ⟨0, in1⟩, ⟨1, in2⟩, ⟨2, in3⟩⟩

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- The colouring of three runs: `0` on the first, `1` on the second, `2` on the rest. -/
noncomputable def runArc (A B : List G.Dart) (v : V) : Fin 3 :=
  if v ∈ A.map (fun d => d.fst) then 0 else if v ∈ B.map (fun d => d.fst) then 1 else 2

/-- **Run colourings satisfy Sperner's hypothesis.** -/
theorem runArc_odd {A B C : List G.Dart} (hA : A ≠ []) (hB : B ≠ []) (hC : C ≠ [])
    (cl : Closed (A ++ B ++ C)) :
    ((A ++ B ++ C).map fun d => if runArc A B d.fst ≠ runArc A B d.snd then (1 : F2) else 0).sum = 1 := by
  obtain ⟨hne, ch, wr, nd⟩ := cl
  rw [List.map_append, List.map_append] at nd
  have nd' := nd
  rw [List.nodup_append, List.nodup_append] at nd'
  obtain ⟨⟨-, -, dAB⟩, -, dABC⟩ := nd'
  have wr' : (C.getLast hC).snd = (A.head hA).fst := by
    rw [List.getLast_append_of_ne_nil _ hC, List.head_append_of_ne_nil
      (List.append_ne_nil_of_left_ne_nil hA _), List.head_append_of_ne_nil hA] at wr
    exact wr
  apply three_runs (runArc A B) hA hB hC ch wr' (a := 0) (b := 1) (c := 2)
  · intro x hx; simp [runArc, List.mem_map_of_mem hx]
  · intro x hx
    have hB' : x.fst ∈ B.map (fun d => d.fst) := List.mem_map_of_mem hx
    have hA' : x.fst ∉ A.map (fun d => d.fst) := fun h => dAB h hB'
    simp [runArc, hA', hB']
  · intro x hx
    have hC' : x.fst ∈ C.map (fun d => d.fst) := List.mem_map_of_mem hx
    have hA' : x.fst ∉ A.map (fun d => d.fst) := fun h => dABC (List.mem_append_left _ h) hC'
    have hB' : x.fst ∉ B.map (fun d => d.fst) := fun h => dABC (List.mem_append_right _ h) hC'
    simp [runArc, hA', hB']
  · decide
  · decide
  · decide

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- The boundary of the chain of a walk: its two ends. -/
theorem D1_walk {L : List G.Dart} (hne : L ≠ []) (ch : L.Chain' fun d e : G.Dart => d.snd = e.fst) :
    D1 (listChain L) = Pi.single (L.head hne).fst 1 + Pi.single (L.getLast hne).snd 1 := by
  rw [D1_listChain]
  have e : (L.map fun d => d.snd) = (L.map fun d => d.fst).tail ++ [(L.getLast hne).snd] :=
    chain_snds_eq ch hne
  have s2 : (L.map fun d => (Pi.single d.snd (1 : F2) : V → F2)).sum =
      ((L.map fun d => d.fst).tail.map fun v => (Pi.single v (1 : F2) : V → F2)).sum +
        Pi.single (L.getLast hne).snd 1 := by
    have : (L.map fun d => (Pi.single d.snd (1 : F2) : V → F2)) =
        (L.map fun d => d.snd).map fun v => (Pi.single v (1 : F2) : V → F2) := by
      simp [List.map_map, Function.comp_def]
    rw [this, e, List.map_append, List.sum_append]; simp
  have s1 : (L.map fun d => (Pi.single d.fst (1 : F2) : V → F2)).sum =
      Pi.single (L.head hne).fst 1 +
        ((L.map fun d => d.fst).tail.map fun v => (Pi.single v (1 : F2) : V → F2)).sum := by
    have : (L.map fun d => (Pi.single d.fst (1 : F2) : V → F2)) =
        (L.map fun d => d.fst).map fun v => (Pi.single v (1 : F2) : V → F2) := by
      simp [List.map_map, Function.comp_def]
    rw [this, fsts_cons' L hne]; simp
  rw [s1, s2]
  funext v
  simp only [Pi.add_apply]
  generalize (Pi.single (L.head hne).fst (1 : F2) : V → F2) v = x
  generalize (((L.map fun d => d.fst).tail.map fun v => (Pi.single v (1 : F2) : V → F2)).sum) v = y
  generalize (Pi.single (L.getLast hne).snd (1 : F2) : V → F2) v = z
  revert x y z; decide

/-- **Arcs are determined by their ends and a vertex they avoid.** Two walks
on a boundary cycle with the same ends, both avoiding a third vertex of the
cycle, have the same chain. -/
theorem arc_chain_eq (B : Bdry G) {X Y : List G.Dart} (hX : X ≠ []) (hY : Y ≠ [])
    (cX : X.Chain' fun d e : G.Dart => d.snd = e.fst) (cY : Y.Chain' fun d e : G.Dart => d.snd = e.fst)
    (h0 : (X.head hX).fst = (Y.head hY).fst) (h1 : (X.getLast hX).snd = (Y.getLast hY).snd)
    (oX : ∀ e ∈ X, e ∈ B.L ∨ e.symm ∈ B.L) (oY : ∀ e ∈ Y, e ∈ B.L ∨ e.symm ∈ B.L) {w : V}
    (hw : w ∈ B.verts) (aX : ∀ e ∈ X, e.fst ≠ w ∧ e.snd ≠ w) (aY : ∀ e ∈ Y, e.fst ≠ w ∧ e.snd ≠ w) :
    listChain X = listChain Y := by
  set E := listChain X + listChain Y
  have hE : E ∈ Sym G := (Sym G).add_mem (listChain_mem X) (listChain_mem Y)
  have dE : D1 E = 0 := by
    simp only [E, map_add, D1_walk hX cX, D1_walk hY cY, h0, h1]
    funext v; simp only [Pi.add_apply, Pi.zero_apply]
    generalize (Pi.single (Y.head hY).fst (1 : F2) : V → F2) v = x
    generalize (Pi.single (Y.getLast hY).snd (1 : F2) : V → F2) v = y
    revert x y; decide
  have onB : ∀ {Z : List G.Dart}, (∀ e ∈ Z, e ∈ B.L ∨ e.symm ∈ B.L) → ∀ d, listChain Z d ≠ 0 →
      d ∈ B.L ∨ d.symm ∈ B.L := by
    intro Z hZ d hd
    obtain ⟨b, hb, rfl|rfl⟩ := listChain_supp hd
    · exact hZ d hb
    · rw [Dart.symm_symm]; exact (hZ b hb).symm
  have supp : ∀ d, E d ≠ 0 → ∃ i, d = B.cyc.c i ∨ d = (B.cyc.c i).symm := by
    intro d hd
    have : listChain X d ≠ 0 ∨ listChain Y d ≠ 0 := by
      by_contra hn; push_neg at hn
      exact hd (by change listChain X d + listChain Y d = 0; rw [hn.1, hn.2]; rfl)
    have hm := B.hm
    rcases (this.elim (onB oX d) (onB oY d)) with h|h
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
      exact ⟨⟨i, by omega⟩, .inl rfl⟩
    · obtain ⟨i, hi, hie⟩ := List.getElem_of_mem h
      exact ⟨⟨i, by omega⟩, .inr (by rw [← Dart.symm_symm d, ← hie]; rfl)⟩
  have const := B.cyc.even_constant hE dE supp
  -- the value at a dart of the cycle at `w`
  obtain ⟨b, hb, hbw⟩ := List.mem_map.mp hw
  have zX : listChain X b = 0 := listChain_zero (fun h => (aX b h).1 hbw)
    (fun h => (aX _ h).2 (by simpa using hbw))
  have zY : listChain Y b = 0 := listChain_zero (fun h => (aY b h).1 hbw)
    (fun h => (aY _ h).2 (by simpa using hbw))
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  have hm := B.hm
  have E0 : E (B.cyc.c 0) = 0 := by
    rw [← const ⟨i, by omega⟩]
    change listChain X _ + listChain Y _ = 0
    show listChain X B.L[i] + listChain Y B.L[i] = 0
    rw [zX, zY]; rfl
  have Eall : ∀ d, E d = 0 := by
    intro d
    by_cases h : E d = 0
    · exact h
    · obtain ⟨j, rfl|rfl⟩ := supp d h
      · rw [const j]; exact E0
      · rw [hE, const j]; exact E0
  funext d
  have := Eall d
  change listChain X d + listChain Y d = 0 at this
  rcases F2_cases (listChain X d) with q|q <;> rcases F2_cases (listChain Y d) with q'|q' <;>
    rw [q, q'] at this ⊢ <;> first | rfl | exact absurd this (by decide)

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- An infix of a walk is a walk. -/
theorem chain_infix {X Y Z : List G.Dart} (h : (X ++ Y ++ Z).Chain' fun d e : G.Dart => d.snd = e.fst) :
    Y.Chain' fun d e : G.Dart => d.snd = e.fst := by
  rw [List.append_assoc, List.chain'_append] at h
  exact (List.chain'_append.mp h.2.1).1

/-- **The arc between two consecutive runs.** In a closed list
`A₁ ++ A₂ ++ B₁ ++ B₂ ++ C`, the walk `A₂ ++ B₁` goes from the head of `A₂`
to the head of `B₂` and avoids every vertex of `C`. -/
theorem run_arc {A₁ A₂ B₁ B₂ C : List G.Dart} (hA₂ : A₂ ≠ []) (hB₂ : B₂ ≠ [])
    (cl : Closed (A₁ ++ A₂ ++ B₁ ++ B₂ ++ C)) :
    (A₂ ++ B₁).Chain' (fun d e : G.Dart => d.snd = e.fst) ∧
    ((A₂ ++ B₁).head (List.append_ne_nil_of_left_ne_nil hA₂ _)).fst = (A₂.head hA₂).fst ∧
    ((A₂ ++ B₁).getLast (List.append_ne_nil_of_left_ne_nil hA₂ _)).snd = (B₂.head hB₂).fst ∧
    ∀ e ∈ A₂ ++ B₁, ∀ c ∈ C, e.fst ≠ c.fst ∧ e.snd ≠ c.fst := by
  obtain ⟨hne, ch, wr, nd⟩ := cl
  have e1 : A₁ ++ A₂ ++ B₁ ++ B₂ ++ C = A₁ ++ (A₂ ++ B₁) ++ (B₂ ++ C) := by simp
  rw [e1] at ch nd
  have cAB := chain_infix ch
  -- the junction into `B₂`
  rw [List.append_assoc, List.chain'_append] at ch
  obtain ⟨-, ch2, -⟩ := ch
  rw [List.chain'_append] at ch2
  obtain ⟨-, -, jn⟩ := ch2
  have hj : ((A₂ ++ B₁).getLast (List.append_ne_nil_of_left_ne_nil hA₂ _)).snd = (B₂.head hB₂).fst :=
    jn _ (by rw [List.getLast?_eq_getLast (List.append_ne_nil_of_left_ne_nil hA₂ _)]; rfl) _
      (by rw [List.head?_append, List.head?_eq_head hB₂]; rfl)
  refine ⟨cAB, by rw [List.head_append_of_ne_nil hA₂], hj, ?_⟩
  -- avoiding `C`: vertices are distinct along the closed list
  rw [List.map_append, List.map_append, List.nodup_append, List.nodup_append] at nd
  obtain ⟨⟨-, -, -⟩, ndBC, dis⟩ := nd
  rw [List.map_append, List.nodup_append] at ndBC
  obtain ⟨-, -, disBC⟩ := ndBC
  intro e he c hc
  have cC : c.fst ∈ (B₂ ++ C).map (fun d => d.fst) :=
    List.mem_map_of_mem (List.mem_append_right _ hc)
  refine ⟨fun h => dis (List.mem_append_right _ (List.mem_map_of_mem he)) (h ▸ cC), fun h => ?_⟩
  -- the end of `e` is the start of the next dart, or the head of `B₂`
  have hs := chain_snds_eq cAB (List.append_ne_nil_of_left_ne_nil hA₂ _)
  have : e.snd ∈ (A₂ ++ B₁).map (fun d => d.snd) := List.mem_map_of_mem he
  rw [hs] at this
  rcases List.mem_append.mp this with h'|h'
  · exact dis (List.mem_append_right _ (List.mem_of_mem_tail h')) (h ▸ cC)
  · rw [List.mem_singleton] at h'
    rw [h', hj] at h
    exact disBC (List.mem_map_of_mem (List.head_mem hB₂)) (h ▸ List.mem_map_of_mem hc)

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- **The boundary of a child.** In a closed list `A₁ A₂ B₁ B₂ C`, the forward
arc `A₂ ++ B₁` closed by a chord `K` from the head of `B₂` back to the head of
`A₂`, whose inner vertices avoid the list, is a closed list. -/
theorem fwd_closed {A₁ A₂ B₁ B₂ C K : List G.Dart} (hA₂ : A₂ ≠ []) (hB₂ : B₂ ≠ []) (hK : K ≠ [])
    (cl : Closed (A₁ ++ A₂ ++ B₁ ++ B₂ ++ C)) (cK : K.Chain' fun d e : G.Dart => d.snd = e.fst)
    (k0 : (K.head hK).fst = (B₂.head hB₂).fst) (k1 : (K.getLast hK).snd = (A₂.head hA₂).fst)
    (ndK : (K.map fun d => d.fst).Nodup)
    (avoid : ∀ x ∈ (K.map fun d => d.fst).tail, x ∉ (A₁ ++ A₂ ++ B₁ ++ B₂ ++ C).map fun d => d.fst) :
    Closed (A₂ ++ B₁ ++ K) := by
  have hAB : A₂ ++ B₁ ≠ [] := List.append_ne_nil_of_left_ne_nil hA₂ _
  have hBC : B₂ ++ C ++ A₁ ≠ [] := List.append_ne_nil_of_left_ne_nil (List.append_ne_nil_of_left_ne_nil hB₂ _) _
  obtain ⟨-, -, jn, -⟩ := run_arc hA₂ hB₂ cl
  -- rotate the boundary to start at `B₂`
  have rot : Closed ((B₂ ++ C ++ A₁) ++ (A₂ ++ B₁)) := by
    have e : A₁ ++ A₂ ++ B₁ ++ B₂ ++ C = (A₁ ++ A₂ ++ B₁) ++ (B₂ ++ C) := by simp
    rw [e] at cl
    obtain ⟨c', -, -⟩ := closed_rotate (A := A₁ ++ A₂ ++ B₁) (C := B₂ ++ C) (by simp [hA₂])
      (by simp [hB₂]) cl
    simpa [List.append_assoc] using c'
  obtain ⟨-, chR, wrR, ndR⟩ := rot
  have wrapB : ((A₂ ++ B₁).getLast hAB).snd = ((B₂ ++ C ++ A₁).head hBC).fst := by
    rw [jn, List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil hB₂ _),
      List.head_append_of_ne_nil hB₂]
  obtain ⟨ch1, nd1, w1⟩ := cut_one hAB hBC hK chR wrapB ndR cK
    (by rw [k0, List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil hB₂ _),
      List.head_append_of_ne_nil hB₂])
    (by rw [k1, List.head_append_of_ne_nil hA₂]) ndK
    (by
      intro x hx hm
      apply avoid x hx
      have perm : ((B₂ ++ C ++ A₁) ++ (A₂ ++ B₁)).Perm (A₁ ++ A₂ ++ B₁ ++ B₂ ++ C) := by
        have : (B₂ ++ C ++ A₁) ++ (A₂ ++ B₁) = (B₂ ++ C) ++ (A₁ ++ A₂ ++ B₁) := by simp
        rw [this]
        have : A₁ ++ A₂ ++ B₁ ++ B₂ ++ C = (A₁ ++ A₂ ++ B₁) ++ (B₂ ++ C) := by simp
        rw [this]; exact List.perm_append_comm
      exact (perm.map _).subset hm)
  have cl1 : Closed (K ++ (A₂ ++ B₁)) := ⟨List.append_ne_nil_of_left_ne_nil hK _, ch1, by
    rw [List.getLast_append_of_ne_nil _ hAB, List.head_append_of_ne_nil hK]; exact w1, nd1⟩
  obtain ⟨c2, -, -⟩ := closed_rotate hK hAB cl1
  exact c2

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- **A child boundary, hits in forward run order.** `L = X ++ Y ++ Z` is a
rotation of the boundary, `x, y, z` are the hits in the three runs, `Arc` the
arc from `x` to `y` avoiding `z`, and `c` a chord from `x` to `y`. The child is
bounded by `X₂ ++ Y₁ ++ revWalk c` with explicit segments. -/
theorem child_fwd (B : Bdry G) {X Y Z : List G.Dart} (hX : X ≠ []) (hY : Y ≠ []) (hZ : Z ≠ [])
    (cl : Closed (X ++ Y ++ Z)) (onL : ∀ e ∈ X ++ Y ++ Z, e ∈ B.L ∨ e.symm ∈ B.L)
    (vL : ∀ v ∈ (X ++ Y ++ Z).map (fun d => d.fst), v ∈ B.verts)
    {x y z : V} (hx : x ∈ X.map fun d => d.fst) (hy : y ∈ Y.map fun d => d.fst)
    (hz : z ∈ Z.map fun d => d.fst)
    {Arc : List G.Dart} (hA : Arc ≠ []) (cA : Arc.Chain' fun d e : G.Dart => d.snd = e.fst)
    (a0 : (Arc.head hA).fst = x) (a1 : (Arc.getLast hA).snd = y)
    (oA : ∀ e ∈ Arc, e ∈ B.L ∨ e.symm ∈ B.L) (avA : ∀ e ∈ Arc, e.fst ≠ z ∧ e.snd ≠ z)
    {c : List G.Dart} (hc : c ≠ []) (cc : c.Chain' fun d e : G.Dart => d.snd = e.fst)
    (c0 : (c.head hc).fst = x) (c1 : (c.getLast hc).snd = y) (ndc : (c.map fun d => d.fst).Nodup)
    (inner : ∀ v ∈ (c.map fun d => d.fst).tail, v ∉ B.verts)
    (lastc : (c.getLast hc).snd ∉ c.map fun d => d.fst) :
    ∃ M P₁ P₂ P₃ : List G.Dart, Closed M ∧ listChain M = listChain Arc + listChain c ∧
      M = P₁ ++ P₂ ++ P₃ ∧ (∀ e ∈ P₁, e.fst ∈ X.map fun d => d.fst) ∧
      (∀ e ∈ P₂, e.fst ∈ Y.map fun d => d.fst) ∧ (∀ e ∈ P₃, e.fst ∈ (c.map fun d => d.fst).tail) ∧
      P₁ ≠ [] ∧ P₂ ≠ [] ∧
      ∃ (X₁ Y₁ Y₂ : List G.Dart) (k₀ : G.Dart) (hP : P₁ ≠ []) (hY : Y₂ ≠ []), X = X₁ ++ P₁ ∧ Y = Y₁ ++ Y₂ ∧
        P₂ = Y₁ ++ [k₀] ∧ k₀ :: P₃ = revWalk c ∧ (P₁.head hP).fst = x ∧ (Y₂.head hY).fst = y := by
  obtain ⟨X₁, X₂, hX₂, rfl, eX⟩ := split_at_vert hx
  obtain ⟨Y₁, Y₂, hY₂, rfl, eY⟩ := split_at_vert hy
  have cl' : Closed (X₁ ++ X₂ ++ Y₁ ++ Y₂ ++ Z) := by simpa [List.append_assoc] using cl
  obtain ⟨cF, f0, f1, avF⟩ := run_arc hX₂ hY₂ cl'
  have hF : X₂ ++ Y₁ ≠ [] := List.append_ne_nil_of_left_ne_nil hX₂ _
  -- the explicit arc has the chain of `Arc`
  have chainEq : listChain Arc = listChain (X₂ ++ Y₁) := by
    obtain ⟨zz, hzz, rfl⟩ := List.mem_map.mp hz
    apply arc_chain_eq B hA hF cA cF (by rw [a0, f0, eX]) (by rw [a1, f1, eY]) oA
      (fun e he => onL e (by simp only [List.mem_append] at he ⊢; tauto))
      (vL _ (List.mem_map_of_mem (by simp [hzz]))) avA
      (fun e he => avF e he zz hzz)
  -- the chord, reversed, closes it
  set K := revWalk c
  have hK : K ≠ [] := revWalk_ne hc
  have k0 : (K.head hK).fst = (Y₂.head hY₂).fst := by
    simp only [K]; rw [revWalk_head hc]; simp only [Dart.symm_toProd, Prod.fst_swap]; rw [c1, eY]
  have k1 : (K.getLast hK).snd = (X₂.head hX₂).fst := by
    simp only [K]; rw [revWalk_getLast hc]; simp only [Dart.symm_toProd, Prod.snd_swap]; rw [c0, eX]
  have fK : K.map (fun d => d.fst) = (c.getLast hc).snd :: ((c.map fun d => d.fst).tail).reverse := by
    simp only [K]
    rw [revWalk_fsts, chain_snds_eq cc hc, List.reverse_append]; rfl
  have ndK : (K.map fun d => d.fst).Nodup := by
    rw [fK, List.nodup_cons]
    refine ⟨fun h => lastc (List.mem_of_mem_tail (List.mem_reverse.mp h)), ?_⟩
    rw [List.nodup_reverse]; exact (List.nodup_cons.mp (by rw [← fsts_cons' c hc]; exact ndc)).2
  have avK : ∀ v ∈ (K.map fun d => d.fst).tail, v ∉ (X₁ ++ X₂ ++ Y₁ ++ Y₂ ++ Z).map fun d => d.fst := by
    intro v hv hm
    rw [fK, List.tail_cons, List.mem_reverse] at hv
    exact inner v hv (vL v (by simpa [List.append_assoc] using hm))
  have clM := fwd_closed hX₂ hY₂ hK cl' (revWalk_chain cc) k0 k1 ndK avK
  refine ⟨X₂ ++ Y₁ ++ K, X₂, Y₁ ++ [K.head hK], K.tail, clM, ?_, ?_, ?_, ?_, ?_, hX₂, by simp,
    X₁, Y₁, Y₂, K.head hK, hX₂, hY₂, rfl, rfl, rfl, List.head_cons_tail K hK, eX, eY⟩
  · rw [listChain_append, ← chainEq, listChain_rev]
  · conv_lhs => rw [← List.head_cons_tail K hK]
    simp
  · intro e he; exact List.mem_map_of_mem (List.mem_append_right _ he)
  · intro e he
    rcases List.mem_append.mp he with h|h
    · exact List.mem_map_of_mem (List.mem_append_left _ h)
    · rw [List.mem_singleton] at h; subst h; rw [k0]
      exact List.mem_map_of_mem (List.mem_append_right _ (List.head_mem hY₂))
  · intro e he
    have : e.fst ∈ K.tail.map fun d => d.fst := List.mem_map_of_mem he
    rw [List.map_tail, fK, List.tail_cons, List.mem_reverse] at this
    exact this

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- **A child boundary, hits in backward run order.** As `child_fwd`, with
`x` in the second run and `y` in the first; the child is bounded by
`X₂ ++ Y₁ ++ c`. -/
theorem child_rev (B : Bdry G) {X Y Z : List G.Dart} (hX : X ≠ []) (hY : Y ≠ []) (hZ : Z ≠ [])
    (cl : Closed (X ++ Y ++ Z)) (onL : ∀ e ∈ X ++ Y ++ Z, e ∈ B.L ∨ e.symm ∈ B.L)
    (vL : ∀ v ∈ (X ++ Y ++ Z).map (fun d => d.fst), v ∈ B.verts)
    {x y z : V} (hx : x ∈ Y.map fun d => d.fst) (hy : y ∈ X.map fun d => d.fst)
    (hz : z ∈ Z.map fun d => d.fst)
    {Arc : List G.Dart} (hA : Arc ≠ []) (cA : Arc.Chain' fun d e : G.Dart => d.snd = e.fst)
    (a0 : (Arc.head hA).fst = x) (a1 : (Arc.getLast hA).snd = y)
    (oA : ∀ e ∈ Arc, e ∈ B.L ∨ e.symm ∈ B.L) (avA : ∀ e ∈ Arc, e.fst ≠ z ∧ e.snd ≠ z)
    {c : List G.Dart} (hc : c ≠ []) (cc : c.Chain' fun d e : G.Dart => d.snd = e.fst)
    (c0 : (c.head hc).fst = x) (c1 : (c.getLast hc).snd = y) (ndc : (c.map fun d => d.fst).Nodup)
    (inner : ∀ v ∈ (c.map fun d => d.fst).tail, v ∉ B.verts) :
    ∃ M P₁ P₂ P₃ : List G.Dart, Closed M ∧ listChain M = listChain Arc + listChain c ∧
      M = P₁ ++ P₂ ++ P₃ ∧ (∀ e ∈ P₁, e.fst ∈ X.map fun d => d.fst) ∧
      (∀ e ∈ P₂, e.fst ∈ Y.map fun d => d.fst) ∧ (∀ e ∈ P₃, e.fst ∈ (c.map fun d => d.fst).tail) ∧
      P₁ ≠ [] ∧ P₂ ≠ [] ∧
      ∃ (X₁ Y₁ Y₂ : List G.Dart) (k₀ : G.Dart) (hP : P₁ ≠ []) (hY : Y₂ ≠ []), X = X₁ ++ P₁ ∧ Y = Y₁ ++ Y₂ ∧
        P₂ = Y₁ ++ [k₀] ∧ k₀ :: P₃ = c ∧ (P₁.head hP).fst = y ∧ (Y₂.head hY).fst = x := by
  obtain ⟨X₁, X₂, hX₂, rfl, eX⟩ := split_at_vert hy
  obtain ⟨Y₁, Y₂, hY₂, rfl, eY⟩ := split_at_vert hx
  have cl' : Closed (X₁ ++ X₂ ++ Y₁ ++ Y₂ ++ Z) := by simpa [List.append_assoc] using cl
  obtain ⟨cF, f0, f1, avF⟩ := run_arc hX₂ hY₂ cl'
  have hF : X₂ ++ Y₁ ≠ [] := List.append_ne_nil_of_left_ne_nil hX₂ _
  have hRF : revWalk (X₂ ++ Y₁) ≠ [] := revWalk_ne hF
  have chainEq : listChain Arc = listChain (X₂ ++ Y₁) := by
    obtain ⟨zz, hzz, rfl⟩ := List.mem_map.mp hz
    rw [← listChain_rev (X₂ ++ Y₁)]
    apply arc_chain_eq B hA hRF cA (revWalk_chain cF)
      (by rw [a0, revWalk_head hF]; simp only [Dart.symm_toProd, Prod.fst_swap]; rw [f1, eY])
      (by rw [a1, revWalk_getLast hF]; simp only [Dart.symm_toProd, Prod.snd_swap]; rw [f0, eX]) oA
      (fun e he => by
        rw [mem_revWalk] at he
        have := onL e.symm (by simp only [List.mem_append] at he ⊢; tauto)
        rw [Dart.symm_symm] at this; exact this.symm)
      (vL _ (List.mem_map_of_mem (by simp [hzz]))) avA
      (fun e he => by
        rw [mem_revWalk] at he
        have := avF e.symm he zz hzz
        simp only [Dart.symm_toProd, Prod.fst_swap, Prod.snd_swap] at this
        exact ⟨this.2, this.1⟩)
  have k0 : (c.head hc).fst = (Y₂.head hY₂).fst := by rw [c0, eY]
  have k1 : (c.getLast hc).snd = (X₂.head hX₂).fst := by rw [c1, eX]
  have avK : ∀ v ∈ (c.map fun d => d.fst).tail, v ∉ (X₁ ++ X₂ ++ Y₁ ++ Y₂ ++ Z).map fun d => d.fst := by
    intro v hv hm
    exact inner v hv (vL v (by simpa [List.append_assoc] using hm))
  have clM := fwd_closed hX₂ hY₂ hc cl' cc k0 k1 ndc avK
  refine ⟨X₂ ++ Y₁ ++ c, X₂, Y₁ ++ [c.head hc], c.tail, clM, ?_, ?_, ?_, ?_, ?_, hX₂, by simp,
    X₁, Y₁, Y₂, c.head hc, hX₂, hY₂, rfl, rfl, rfl, List.head_cons_tail c hc, eX, eY⟩
  · rw [listChain_append, ← chainEq]
  · conv_lhs => rw [← List.head_cons_tail c hc]
    simp
  · intro e he; exact List.mem_map_of_mem (List.mem_append_right _ he)
  · intro e he
    rcases List.mem_append.mp he with h|h
    · exact List.mem_map_of_mem (List.mem_append_left _ h)
    · rw [List.mem_singleton] at h; subst h; rw [k0]
      exact List.mem_map_of_mem (List.mem_append_right _ (List.head_mem hY₂))
  · intro e he
    have : e.fst ∈ c.tail.map fun d => d.fst := List.mem_map_of_mem he
    rw [List.map_tail] at this; exact this

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- **A child boundary in three labelled segments**, for hits in any two runs.
`L = A ++ B ++ C` is the boundary in runs, the arc goes from `x` to `y`
avoiding `z`, and the three hits lie in three different runs. -/
theorem child_seg (B : Bdry G) {A B' C : List G.Dart} (hA : A ≠ []) (hB : B' ≠ []) (hC : C ≠ [])
    (eL : B.L = A ++ B' ++ C)
    {x y z : V} (hx : x ∈ B.verts) (hy : y ∈ B.verts) (hz : z ∈ B.verts)
    (cxy : runArc A B' x ≠ runArc A B' y) (cyz : runArc A B' y ≠ runArc A B' z)
    (cxz : runArc A B' x ≠ runArc A B' z)
    {Arc : List G.Dart} (hAr : Arc ≠ []) (cA : Arc.Chain' fun d e : G.Dart => d.snd = e.fst)
    (a0 : (Arc.head hAr).fst = x) (a1 : (Arc.getLast hAr).snd = y)
    (oA : ∀ e ∈ Arc, e ∈ B.L ∨ e.symm ∈ B.L) (avA : ∀ e ∈ Arc, e.fst ≠ z ∧ e.snd ≠ z)
    {c : List G.Dart} (hc : c ≠ []) (cc : c.Chain' fun d e : G.Dart => d.snd = e.fst)
    (c0 : (c.head hc).fst = x) (c1 : (c.getLast hc).snd = y) (ndc : (c.map fun d => d.fst).Nodup)
    (inner : ∀ v ∈ (c.map fun d => d.fst).tail, v ∉ B.verts)
    (lastc : (c.getLast hc).snd ∉ c.map fun d => d.fst) :
    ∃ M P₁ P₂ P₃ : List G.Dart, Closed M ∧ listChain M = listChain Arc + listChain c ∧
      M = P₁ ++ P₂ ++ P₃ ∧
      (∃ R ∈ [A, B', C], ∀ e ∈ P₁, e.fst ∈ R.map fun d => d.fst) ∧
      (∃ R ∈ [A, B', C], ∀ e ∈ P₂, e.fst ∈ R.map fun d => d.fst) ∧
      (∀ e ∈ P₃, e.fst ∈ (c.map fun d => d.fst).tail) ∧ P₁ ≠ [] ∧ P₂ ≠ [] ∧
      (((∀ e ∈ P₁, runArc A B' e.fst = runArc A B' x) ∧ ∀ e ∈ P₂, runArc A B' e.fst = runArc A B' y) ∨
       ((∀ e ∈ P₁, runArc A B' e.fst = runArc A B' y) ∧ ∀ e ∈ P₂, runArc A B' e.fst = runArc A B' x)) ∧
      (∃ k : Fin 3, (∀ e ∈ P₁, runArc A B' e.fst = k) ∧ ∀ e ∈ P₂, runArc A B' e.fst = k + 1) ∧
      ∃ (k : Fin 3) (X₁ Y₁ Y₂ : List G.Dart) (k₀ : G.Dart) (hP : P₁ ≠ []) (hY : Y₂ ≠ []),
        ![A, B', C] k = X₁ ++ P₁ ∧ ![A, B', C] (k + 1) = Y₁ ++ Y₂ ∧ P₂ = Y₁ ++ [k₀] ∧
        ((k₀ :: P₃ = revWalk c ∧ (P₁.head hP).fst = x ∧ (Y₂.head hY).fst = y) ∨
          (k₀ :: P₃ = c ∧ (P₁.head hP).fst = y ∧ (Y₂.head hY).fst = x)) := by
  have cB : Closed B.L := ⟨by intro h; have := B.hm; simp [h] at this, B.chain, B.wrap, B.nd⟩
  rw [eL] at cB
  have vB : ∀ v, v ∈ B.verts → v ∈ (A ++ B' ++ C).map (fun d => d.fst) := by
    intro v hv; unfold Bdry.verts at hv; rwa [eL] at hv
  -- runs of the colours
  have nd := cB.2.2.2
  rw [List.map_append, List.map_append, List.nodup_append, List.nodup_append] at nd
  obtain ⟨⟨-, -, dAB⟩, -, dABC⟩ := nd
  have run0 : ∀ {v}, v ∈ B.verts → runArc A B' v = 0 → v ∈ A.map (fun d => d.fst) := by
    intro v hv h; unfold runArc at h; split_ifs at h with h1 h2 <;> first | exact h1 | simp at h
  have run1 : ∀ {v}, v ∈ B.verts → runArc A B' v = 1 → v ∈ B'.map (fun d => d.fst) := by
    intro v hv h; unfold runArc at h; split_ifs at h with h1 h2 <;> first | exact h2 | simp at h
  have run2 : ∀ {v}, v ∈ B.verts → runArc A B' v = 2 → v ∈ C.map (fun d => d.fst) := by
    intro v hv h
    unfold runArc at h
    split_ifs at h with h1 h2
    · simp at h
    · simp at h
    · have := vB v hv
      simp only [List.map_append, List.mem_append] at this
      rcases this with (q|q)|q
      · exact absurd q h1
      · exact absurd q h2
      · exact q
  -- the boundary in each rotation
  have onL : ∀ {X Y Z : List G.Dart}, (∀ e, e ∈ X ++ Y ++ Z ↔ e ∈ A ++ B' ++ C) →
      ∀ e ∈ X ++ Y ++ Z, e ∈ B.L ∨ e.symm ∈ B.L := by
    intro X Y Z h e he; left; rw [eL]; exact (h e).mp he
  have vL : ∀ {X Y Z : List G.Dart}, (∀ e, e ∈ X ++ Y ++ Z ↔ e ∈ A ++ B' ++ C) →
      ∀ v ∈ (X ++ Y ++ Z).map (fun d => d.fst), v ∈ B.verts := by
    intro X Y Z h v hv
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
    unfold Bdry.verts; rw [eL]; exact List.mem_map_of_mem ((h e).mp he)
  have r1 : Closed (B' ++ C ++ A) ∧ ∀ e, e ∈ B' ++ C ++ A ↔ e ∈ A ++ B' ++ C := by
    obtain ⟨c', -, m⟩ := closed_rotate (A := A) (C := B' ++ C) hA (by simp [hB])
      (by rw [← List.append_assoc]; exact cB)
    refine ⟨c', fun e => ?_⟩
    have := m e
    rw [← List.append_assoc] at this; exact this
  have r2 : Closed (C ++ A ++ B') ∧ ∀ e, e ∈ C ++ A ++ B' ↔ e ∈ A ++ B' ++ C := by
    obtain ⟨c', -, m⟩ := closed_rotate (A := A ++ B') (C := C) (by simp [hA]) hC cB
    refine ⟨?_, fun e => ?_⟩
    · have : C ++ A ++ B' = C ++ (A ++ B') := List.append_assoc _ _ _
      rw [this]; exact c'
    · have := m e
      rw [List.append_assoc]; exact this
  have r0 : ∀ e, e ∈ A ++ B' ++ C ↔ e ∈ A ++ B' ++ C := fun e => Iff.rfl
  -- the six orders of the colours
  have mem3 : ∀ {R : List G.Dart}, R = A ∨ R = B' ∨ R = C → R ∈ [A, B', C] := by
    rintro R (rfl|rfl|rfl) <;> simp
  -- colours are constant on runs
  have k0 : ∀ v ∈ A.map (fun d => d.fst), runArc A B' v = 0 := fun v hv => by
    unfold runArc; rw [if_pos hv]
  have k1 : ∀ v ∈ B'.map (fun d => d.fst), runArc A B' v = 1 := fun v hv => by
    unfold runArc; rw [if_neg (fun h => dAB h hv), if_pos hv]
  have k2 : ∀ v ∈ C.map (fun d => d.fst), runArc A B' v = 2 := fun v hv => by
    unfold runArc
    rw [if_neg (fun h => dABC (List.mem_append_left _ h) hv),
      if_neg (fun h => dABC (List.mem_append_right _ h) hv)]
  have colRun : ∀ {X : List G.Dart}, (X = A ∨ X = B' ∨ X = C) → ∀ v ∈ X.map (fun d => d.fst),
      ∀ w ∈ X.map (fun d => d.fst), runArc A B' v = runArc A B' w := by
    rintro X (rfl|rfl|rfl) v hv w hw
    · rw [k0 v hv, k0 w hw]
    · rw [k1 v hv, k1 w hw]
    · rw [k2 v hv, k2 w hw]
  have fin : ∀ {X Y Z : List G.Dart}, X ≠ [] → Y ≠ [] → Z ≠ [] → Closed (X ++ Y ++ Z) →
      (∀ e, e ∈ X ++ Y ++ Z ↔ e ∈ A ++ B' ++ C) → (X = A ∨ X = B' ∨ X = C) →
      (Y = A ∨ Y = B' ∨ Y = C) → z ∈ Z.map (fun d => d.fst) →
      ((x ∈ X.map (fun d => d.fst) ∧ y ∈ Y.map (fun d => d.fst)) ∨
        (x ∈ Y.map (fun d => d.fst) ∧ y ∈ X.map (fun d => d.fst))) →
      ((X = A ∧ Y = B') ∨ (X = B' ∧ Y = C) ∨ (X = C ∧ Y = A)) →
      ∃ M P₁ P₂ P₃ : List G.Dart, Closed M ∧ listChain M = listChain Arc + listChain c ∧
        M = P₁ ++ P₂ ++ P₃ ∧
        (∃ R ∈ [A, B', C], ∀ e ∈ P₁, e.fst ∈ R.map fun d => d.fst) ∧
        (∃ R ∈ [A, B', C], ∀ e ∈ P₂, e.fst ∈ R.map fun d => d.fst) ∧
        (∀ e ∈ P₃, e.fst ∈ (c.map fun d => d.fst).tail) ∧ P₁ ≠ [] ∧ P₂ ≠ [] ∧
        (((∀ e ∈ P₁, runArc A B' e.fst = runArc A B' x) ∧ ∀ e ∈ P₂, runArc A B' e.fst = runArc A B' y) ∨
         ((∀ e ∈ P₁, runArc A B' e.fst = runArc A B' y) ∧ ∀ e ∈ P₂, runArc A B' e.fst = runArc A B' x)) ∧
        (∃ k : Fin 3, (∀ e ∈ P₁, runArc A B' e.fst = k) ∧ ∀ e ∈ P₂, runArc A B' e.fst = k + 1) ∧
        ∃ (k : Fin 3) (X₁ Y₁ Y₂ : List G.Dart) (k₀ : G.Dart) (hP : P₁ ≠ []) (hY : Y₂ ≠ []),
          ![A, B', C] k = X₁ ++ P₁ ∧ ![A, B', C] (k + 1) = Y₁ ++ Y₂ ∧ P₂ = Y₁ ++ [k₀] ∧
          ((k₀ :: P₃ = revWalk c ∧ (P₁.head hP).fst = x ∧ (Y₂.head hY).fst = y) ∨
            (k₀ :: P₃ = c ∧ (P₁.head hP).fst = y ∧ (Y₂.head hY).fst = x)) := by
    intro X Y Z hX hY hZ clX mX eX eY hzZ hxy exy
    have cX := colRun eX
    have cY := colRun eY
    have kXY : ∃ k : Fin 3, (∀ v ∈ X.map (fun d => d.fst), runArc A B' v = k) ∧
        (∀ v ∈ Y.map (fun d => d.fst), runArc A B' v = k + 1) ∧
        ![A, B', C] k = X ∧ ![A, B', C] (k + 1) = Y := by
      rcases exy with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
      · exact ⟨0, k0, k1, rfl, rfl⟩
      · exact ⟨1, k1, k2, rfl, rfl⟩
      · exact ⟨2, k2, k0, rfl, rfl⟩
    obtain ⟨kk, kX, kY, rX, rY⟩ := kXY
    rcases hxy with ⟨hxX, hyY⟩|⟨hxY, hyX⟩
    · obtain ⟨M, P₁, P₂, P₃, a, b, c', d, e, f, n1, n2, X₁, Y₁, Y₂, k₀, hP, hY₂, q1, q2, q3, q4, q5, q6⟩ :=
        child_fwd B hX hY hZ clX (onL mX) (vL mX) hxX hyY hzZ hAr cA a0 a1 oA avA hc cc c0 c1 ndc inner lastc
      exact ⟨M, P₁, P₂, P₃, a, b, c', ⟨X, mem3 eX, d⟩, ⟨Y, mem3 eY, e⟩, f, n1, n2,
        .inl ⟨fun e' he' => cX _ (d e' he') _ hxX, fun e' he' => cY _ (e e' he') _ hyY⟩,
        ⟨kk, fun e' he' => kX _ (d e' he'), fun e' he' => kY _ (e e' he')⟩,
        kk, X₁, Y₁, Y₂, k₀, hP, hY₂, rX.trans q1, rY.trans q2, q3, .inl ⟨q4, q5, q6⟩⟩
    · obtain ⟨M, P₁, P₂, P₃, a, b, c', d, e, f, n1, n2, X₁, Y₁, Y₂, k₀, hP, hY₂, q1, q2, q3, q4, q5, q6⟩ :=
        child_rev B hX hY hZ clX (onL mX) (vL mX) hxY hyX hzZ hAr cA a0 a1 oA avA hc cc c0 c1 ndc inner
      exact ⟨M, P₁, P₂, P₃, a, b, c', ⟨X, mem3 eX, d⟩, ⟨Y, mem3 eY, e⟩, f, n1, n2,
        .inr ⟨fun e' he' => cX _ (d e' he') _ hyX, fun e' he' => cY _ (e e' he') _ hxY⟩,
        ⟨kk, fun e' he' => kX _ (d e' he'), fun e' he' => kY _ (e e' he')⟩,
        kk, X₁, Y₁, Y₂, k₀, hP, hY₂, rX.trans q1, rY.trans q2, q3, .inr ⟨q4, q5, q6⟩⟩
  have runOf : ∀ {v}, v ∈ B.verts → (runArc A B' v = 0 ∧ v ∈ A.map (fun d => d.fst)) ∨
      (runArc A B' v = 1 ∧ v ∈ B'.map (fun d => d.fst)) ∨ (runArc A B' v = 2 ∧ v ∈ C.map (fun d => d.fst)) := by
    intro v hv
    rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) (runArc A B' v) with k|k|k
    · exact .inl ⟨k, run0 hv k⟩
    · exact .inr (.inl ⟨k, run1 hv k⟩)
    · exact .inr (.inr ⟨k, run2 hv k⟩)
  rcases runOf hx with ⟨kx, mx⟩|⟨kx, mx⟩|⟨kx, mx⟩ <;> rcases runOf hy with ⟨ky, my⟩|⟨ky, my⟩|⟨ky, my⟩ <;>
    rcases runOf hz with ⟨kz, mz⟩|⟨kz, mz⟩|⟨kz, mz⟩
  · exact absurd (kx.trans ky.symm) cxy
  · exact absurd (kx.trans ky.symm) cxy
  · exact absurd (kx.trans ky.symm) cxy
  · exact absurd (kx.trans kz.symm) cxz
  · exact absurd (ky.trans kz.symm) cyz
  · exact fin hA hB hC cB r0 (.inl rfl) (.inr (.inl rfl)) mz (.inl ⟨mx, my⟩) (.inl ⟨rfl, rfl⟩)
  · exact absurd (kx.trans kz.symm) cxz
  · exact fin hC hA hB r2.1 r2.2 (.inr (.inr rfl)) (.inl rfl) mz (.inr ⟨mx, my⟩) (.inr (.inr ⟨rfl, rfl⟩))
  · exact absurd (ky.trans kz.symm) cyz
  · exact absurd (ky.trans kz.symm) cyz
  · exact absurd (kx.trans kz.symm) cxz
  · exact fin hA hB hC cB r0 (.inl rfl) (.inr (.inl rfl)) mz (.inr ⟨mx, my⟩) (.inl ⟨rfl, rfl⟩)
  · exact absurd (kx.trans ky.symm) cxy
  · exact absurd (kx.trans ky.symm) cxy
  · exact absurd (kx.trans ky.symm) cxy
  · exact fin hB hC hA r1.1 r1.2 (.inr (.inl rfl)) (.inr (.inr rfl)) mz (.inl ⟨mx, my⟩) (.inr (.inl ⟨rfl, rfl⟩))
  · exact absurd (kx.trans kz.symm) cxz
  · exact absurd (ky.trans kz.symm) cyz
  · exact absurd (ky.trans kz.symm) cyz
  · exact fin hC hA hB r2.1 r2.2 (.inr (.inr rfl)) (.inl rfl) mz (.inl ⟨mx, my⟩) (.inr (.inr ⟨rfl, rfl⟩))
  · exact absurd (kx.trans kz.symm) cxz
  · exact fin hB hC hA r1.1 r1.2 (.inr (.inl rfl)) (.inr (.inr rfl)) mz (.inr ⟨mx, my⟩) (.inr (.inl ⟨rfl, rfl⟩))
  · exact absurd (ky.trans kz.symm) cyz
  · exact absurd (kx.trans kz.symm) cxz
  · exact absurd (kx.trans ky.symm) cxy
  · exact absurd (kx.trans ky.symm) cxy
  · exact absurd (kx.trans ky.symm) cxy

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G)
  {r : V} {par : V → V} {lay : V → ℕ}
  (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  {s : G.Dart → F2} (hrs : ¬ Interior s r)

/-- The last vertex of a chord with distinct hits is not one of its first vertices. -/
theorem chordOf_last_not_mem {d : G.Dart}
    (hw : hit hr0 hpar hrs d.fst ≠ hit hr0 hpar hrs d.snd) :
    ((chordOf hr0 hpar hrs d).getLast (chordOf_ne hr0 hpar hrs d)).snd ∉
      (chordOf hr0 hpar hrs d).map fun e => e.fst := by
  rw [chordOf_last]
  intro hm
  obtain ⟨c, hc, hcf⟩ := List.mem_map.mp hm
  have := (chordOf_ends_hit hr0 hpar hrs hc).1
  rw [hcf, hit_hit] at this
  rcases this with q|q
  · exact hw q.symm
  · rw [chordOf_fsts] at hm
    rcases List.mem_append.mp hm with h|h
    · rw [List.mem_reverse] at h
      rcases (snd_mem hr0 hpar hrs h).1 with o|o
      · exact hit_not_interior hr0 hpar hrs d.snd (onPath_interior hr0 hpar hrs o)
      · exact hw o.symm
    · rcases List.mem_cons.mp h with h|h
      · apply hw
        have ni : ¬ Interior s d.fst := h ▸ hit_not_interior hr0 hpar hrs d.snd
        rw [hit_self hr0 hpar hrs ni, h]
      · obtain ⟨c', hc', hc'f⟩ := List.mem_map.mp h
        have := (pathTo_mem hr0 hpar hrs hc').1
        rw [hc'f] at this
        exact hit_not_interior hr0 hpar hrs d.snd (onPath_interior hr0 hpar hrs this)

end Q33.PhaseC

namespace Q33.PhaseC
open SimpleGraph Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rotation G) (hG : G.Connected)
  (euler : G.edgeFinset.card + 2 ≤ Fintype.card V + faceCount R)
  {r : V} {par : V → V} {lay : V → ℕ}
  (hr0 : lay r = 0) (hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ lay (par v) + 1 = lay v)
  {s : G.Dart → F2} (hrs : ¬ Interior s r)

/-- Child boundaries in three labelled segments: closed lists `M` with the
boundary chain of the child, split into a piece of one run, a piece of
another run, and inner vertices of the chord `c`. -/
def ChildSeg (A B' C : List G.Dart) (Z : G.Dart → F2) (c : List G.Dart) (x y : V) : Prop :=
  ∃ M P₁ P₂ P₃ : List G.Dart, Closed M ∧ D2 Z = listChain M ∧ M = P₁ ++ P₂ ++ P₃ ∧
    (∃ Rn ∈ [A, B', C], ∀ e ∈ P₁, e.fst ∈ Rn.map fun d => d.fst) ∧
    (∃ Rn ∈ [A, B', C], ∀ e ∈ P₂, e.fst ∈ Rn.map fun d => d.fst) ∧
    (∀ e ∈ P₃, e.fst ∈ (c.map fun d => d.fst).tail) ∧ P₁ ≠ [] ∧ P₂ ≠ [] ∧
    (((∀ e ∈ P₁, runArc A B' e.fst = runArc A B' x) ∧ ∀ e ∈ P₂, runArc A B' e.fst = runArc A B' y) ∨
     ((∀ e ∈ P₁, runArc A B' e.fst = runArc A B' y) ∧ ∀ e ∈ P₂, runArc A B' e.fst = runArc A B' x)) ∧
    (∃ k : Fin 3, (∀ e ∈ P₁, runArc A B' e.fst = k) ∧ ∀ e ∈ P₂, runArc A B' e.fst = k + 1) ∧
    ∃ (k : Fin 3) (X₁ Y₁ Y₂ : List G.Dart) (k₀ : G.Dart) (hP : P₁ ≠ []) (hY : Y₂ ≠ []),
      ![A, B', C] k = X₁ ++ P₁ ∧ ![A, B', C] (k + 1) = Y₁ ++ Y₂ ∧ P₂ = Y₁ ++ [k₀] ∧
      ((k₀ :: P₃ = revWalk c ∧ (P₁.head hP).fst = x ∧ (Y₂.head hY).fst = y) ∨
        (k₀ :: P₃ = c ∧ (P₁.head hP).fst = y ∧ (Y₂.head hY).fst = x))

include hG euler in
/-- **The labelled tripod step.** For a boundary in three runs, the tricoloured
face of the run colouring splits the region as in `tripod_split_at`, and the
three parts are bounded by closed lists in three labelled segments. -/
theorem labelled_step (hs : s ∈ Inv R) (B : Bdry G) (hsB : D2 s = listChain B.L)
    {d_out : G.Dart} (hout : s d_out = 0) (tri3 : ∀ e, (R.face ^ 3) e = e)
    {A B' C : List G.Dart} (hA : A ≠ []) (hB : B' ≠ []) (hC : C ≠ []) (eL : B.L = A ++ B' ++ C) :
    ∃ d, s d = 1 ∧ Trichromatic R (runArc A B' ∘ hit hr0 hpar hrs) d ∧
      (∀ u, ¬ (OnPath hr0 hpar hrs d.fst u ∧ OnPath hr0 hpar hrs d.snd u)) ∧
      (∀ u, ¬ (OnPath hr0 hpar hrs d.snd u ∧ OnPath hr0 hpar hrs (R.face d).snd u)) ∧
      (∀ u, ¬ (OnPath hr0 hpar hrs d.fst u ∧ OnPath hr0 hpar hrs (R.face d).snd u)) ∧
      ∃ (X R₃ Y R₂ T₀ R₁ : G.Dart → F2) (LX L₃ LY L₂ L₀ L₁ : List G.Dart),
        SplitFacts R hr0 hpar s hrs B d X R₃ Y R₂ T₀ R₁ LX L₃ LY L₂ L₀ L₁ ∧
        Splits R s X R₃ LX L₃ ∧ Splits R X Y R₂ LY L₂ ∧ Splits R Y T₀ R₁ L₀ L₁ ∧
        T₀ = ind (orbit R d) ∧
        ChildSeg A B' C R₃ (chordOf hr0 hpar hrs d) (hit hr0 hpar hrs d.fst) (hit hr0 hpar hrs d.snd) ∧
        ChildSeg A B' C R₁ (chordOf hr0 hpar hrs (R.face d)) (hit hr0 hpar hrs d.snd)
          (hit hr0 hpar hrs (R.face d).snd) ∧
        ChildSeg A B' C R₂ (chordOf hr0 hpar hrs (R.face (R.face d))) (hit hr0 hpar hrs (R.face d).snd)
          (hit hr0 hpar hrs d.fst) := by
  have cB : Closed (A ++ B' ++ C) := by
    rw [← eL]; exact ⟨by intro h; have := B.hm; simp [h] at this, B.chain, B.wrap, B.nd⟩
  have hodd : (B.L.map fun d => if runArc A B' d.fst ≠ runArc A B' d.snd then (1 : F2) else 0).sum = 1 := by
    rw [eL]; exact runArc_odd hA hB hC cB
  have hb := (sperner_count hsB (List.Nodup.of_map _ B.nd) (runArc A B')).trans hodd
  obtain ⟨d, hd, tri, d12, d23, d13⟩ := tripod_step_arcs R hr0 hpar hrs tri3 hs (runArc A B') hb
  refine ⟨d, hd, tri, d12, d23, d13, ?_⟩
  obtain ⟨X, R₃, Y, R₂, T₀, R₁, LX, L₃, LY, L₂, L₀, L₁, A₃, A₁, A₂, hsf, sp₃, sp₂, sp₁, tf, k₃, k₁, k₂,
    cl, lc, onA, e₃, e₁, e₂, D3eq, D1eq, D2eq⟩ :=
    explicit_step R hG euler hr0 hpar hrs hs B hsB hout tri3 (runArc A B') hd tri d12 d23 d13
  refine ⟨X, R₃, Y, R₂, T₀, R₁, LX, L₃, LY, L₂, L₀, L₁, hsf, sp₃, sp₂, sp₁, tf, ?_, ?_, ?_⟩
  all_goals
    obtain ⟨c3, c1, c2, j3, j1, j2, av3, av1, av2⟩ := arc_facts k₃ k₁ k₂ cl
  -- common facts
  all_goals
    have f1 : (R.face d).fst = d.snd := face_fst' R d
    have f2 : (R.face (R.face d)).fst = (R.face d).snd := face_fst' R _
    have s3 : (R.face (R.face d)).snd = d.fst := by
      have := face_fst' R (R.face (R.face d))
      rw [show R.face (R.face (R.face d)) = (R.face ^ 3) d from rfl, tri3] at this
      exact this.symm
    have m1 : hit hr0 hpar hrs d.fst ∈ B.verts := hit_mem R hr0 hpar hrs hs B hsB rfl hd
    have m2 : hit hr0 hpar hrs d.snd ∈ B.verts := hit_mem R hr0 hpar hrs hs B hsB f1 (by rw [hs]; exact hd)
    have m3 : hit hr0 hpar hrs (R.face d).snd ∈ B.verts :=
      hit_mem R hr0 hpar hrs hs B hsB f2 (by rw [hs, hs]; exact hd)
    have inAll : ∀ {Z : List G.Dart}, (∀ e ∈ Z, e ∈ A₃ ++ A₁ ++ A₂) → ∀ e ∈ Z, e ∈ B.L ∨ e.symm ∈ B.L :=
      fun hZ e he => onA e (hZ e he)
    have innerOff : ∀ {x : G.Dart}, ∀ v ∈ ((chordOf hr0 hpar hrs x).map fun e => e.fst).tail,
        v ∉ B.verts := fun v hv hm => B.not_interior R hs hsB hm (chordOf_inner hr0 hpar hrs v hv)
  · -- `R₃`: hits `w₁ → w₂`, avoiding `w₃`
    obtain ⟨M, P₁, P₂, P₃, cM, lM, eM, s1, s2, s3', n1, n2, cc, kc, ls⟩ := child_seg B hA hB hC eL m1 m2 m3
      tri.1 tri.2.1 tri.2.2 k₃ c3 e₃ (by rw [j3, e₁]) (inAll (fun e h => by simp [h]))
      (fun e he => by rw [← e₂]; exact av3 e he) (chordOf_ne hr0 hpar hrs d)
      (chordOf_chain hr0 hpar hrs d) (chordOf_head hr0 hpar hrs d) (chordOf_last hr0 hpar hrs d)
      (chordOf_nodup hr0 hpar hrs d12) innerOff (chordOf_last_not_mem hr0 hpar hrs (hw := fun e =>
        tri.1 (by simp only [Function.comp]; rw [e])))
    exact ⟨M, P₁, P₂, P₃, cM, by rw [D3eq, listChain_append, listChain_rev, lM], eM, s1, s2, s3', n1, n2, cc, kc, ls⟩
  · -- `R₁`: hits `w₂ → w₃`, avoiding `w₁`
    have d23' : ∀ u, ¬ (OnPath hr0 hpar hrs (R.face d).fst u ∧ OnPath hr0 hpar hrs (R.face d).snd u) :=
      fun u h => d23 u ⟨f1 ▸ h.1, h.2⟩
    have hw : hit hr0 hpar hrs (R.face d).fst ≠ hit hr0 hpar hrs (R.face d).snd := by
      rw [f1]; exact fun e => tri.2.1 (by simp only [Function.comp]; rw [e])
    obtain ⟨M, P₁, P₂, P₃, cM, lM, eM, s1, s2, s3', n1, n2, cc, kc, ls⟩ := child_seg B hA hB hC eL m2 m3 m1
      tri.2.1 (Ne.symm tri.2.2) (Ne.symm tri.1) k₁ c1 e₁ (by rw [j1, e₂])
      (inAll (fun e h => by simp [h])) (fun e he => by rw [← e₃]; exact av1 e he)
      (chordOf_ne hr0 hpar hrs _) (chordOf_chain hr0 hpar hrs _)
      (by rw [chordOf_head, f1]) (chordOf_last hr0 hpar hrs _)
      (chordOf_nodup hr0 hpar hrs d23') innerOff (chordOf_last_not_mem hr0 hpar hrs hw)
    exact ⟨M, P₁, P₂, P₃, cM, by rw [D1eq, listChain_append, listChain_rev, lM], eM, s1, s2, s3', n1, n2, cc, kc, ls⟩
  · -- `R₂`: hits `w₃ → w₁`, avoiding `w₂`
    have d31 : ∀ u, ¬ (OnPath hr0 hpar hrs (R.face (R.face d)).fst u ∧
        OnPath hr0 hpar hrs (R.face (R.face d)).snd u) :=
      fun u h => d13 u ⟨by rw [← s3]; exact h.2, by rw [← f2]; exact h.1⟩
    have hw : hit hr0 hpar hrs (R.face (R.face d)).fst ≠ hit hr0 hpar hrs (R.face (R.face d)).snd := by
      rw [f2, s3]; exact fun e => tri.2.2 (by simp only [Function.comp]; rw [e])
    obtain ⟨M, P₁, P₂, P₃, cM, lM, eM, s1, s2, s3', n1, n2, cc, kc, ls⟩ := child_seg B hA hB hC eL m3 m1 m2
      (Ne.symm tri.2.2) tri.1 (Ne.symm tri.2.1) k₂ c2 e₂ (by rw [j2, e₃])
      (inAll (fun e h => by simp [h])) (fun e he => by rw [← e₁]; exact av2 e he)
      (chordOf_ne hr0 hpar hrs _) (chordOf_chain hr0 hpar hrs _)
      (by rw [chordOf_head, f2]) (by rw [chordOf_last, s3])
      (chordOf_nodup hr0 hpar hrs d31) innerOff (chordOf_last_not_mem hr0 hpar hrs hw)
    exact ⟨M, P₁, P₂, P₃, cM, by rw [D2eq, listChain_append, listChain_rev, lM], eM, s1, s2, s3', n1, n2, cc, kc, ls⟩

end Q33.PhaseC
