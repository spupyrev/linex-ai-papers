import Track180.Disk

/-!
# Local successors and vertical paths (`lem:contact`)

The rank counts steps to an auxiliary root on this disk's boundary.
The depth used for the layout is always the original BFS depth. A walk
stops on first contact with the boundary.
-/
namespace Track180.MapData
open Q33 Q33.PhaseC SimpleGraph Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {M : MapData G} {s : Region G}

def Touch (G : SimpleGraph V) (s : Region G) (low : V → Prop) (v w : V) :=
  G.Adj v w ∧ ¬ Interior s w ∧ low w

structure Route (M : MapData G) (s : Region G) (low : V → Prop) where
  r : V
  par : V → V
  rank : V → ℕ
  zero : rank r = 0
  parent : ∀ v, v ≠ r → G.Adj v (par v) ∧ rank (par v) + 1 = rank v
  out : ¬ Interior s r
  vert : ∀ v, Interior s v → Interior s (par v) → M.depth (par v) + 1 = M.depth v
  priority : ∀ v, Interior s v → (∃ w, Touch G s low v w) → Touch G s low v (par v)

omit [Fintype V] in
theorem rank_of_descent (r : V) (potential : V → ℕ)
    (next : V → V) (dec : ∀ v, v ≠ r → potential (next v) < potential v) :
    ∃ rank : V → ℕ, rank r = 0 ∧ ∀ v, v ≠ r → rank (next v) + 1 = rank v := by
  have reach (v : V) : ∃ i : ℕ, next^[i] v = r := by
    suffices ∀ n v, potential v ≤ n → ∃ i : ℕ, next^[i] v = r from this _ v le_rfl
    intro n
    induction n with
    | zero =>
      intro v h
      by_cases e : v = r
      · exact ⟨0,e⟩
      have := dec v e; omega
    | succ n ih =>
      intro v h
      by_cases e : v = r
      · exact ⟨0,e⟩
      have := dec v e
      obtain ⟨k,hk⟩ := ih (next v) (by omega)
      exact ⟨k+1,by rw [Function.iterate_succ_apply]; exact hk⟩
  refine ⟨fun v => Nat.find (reach v), (Nat.find_eq_zero _).mpr rfl, ?_⟩
  intro v hv
  change Nat.find (reach (next v)) + 1 = Nat.find (reach v)
  apply le_antisymm
  · have he := Nat.find_spec (reach v)
    cases e : Nat.find (reach v) with
    | zero => rw [e] at he; exact (hv he).elim
    | succ k =>
      rw [e,Function.iterate_succ_apply] at he
      exact Nat.succ_le_succ (Nat.find_min' (reach (next v)) he)
  · apply Nat.find_min'
    rw [Function.iterate_succ_apply]
    exact Nat.find_spec (reach (next v))

theorem route (B : Bdry G) (h : M.Disk s B.L) (low : V → Prop) :
    Nonempty (Route M s low) := by
  have len : B.verts.length = B.L.length := List.length_map _
  have pos : 0 < B.verts.length := by have := B.hm; omega
  let r := B.verts[0]
  have rm : r ∈ B.verts := List.getElem_mem _
  have out := B.not_interior M.R h.inv h.bd rm
  let f (v : V) := if v ∈ B.verts then B.verts.idxOf v else
    B.verts.length + if Interior s v then M.depth v else G.dist r v
  have bound {v} (a : v ∈ B.verts) : f v < B.verts.length := by
    rw [show f v = B.verts.idxOf v by simp [f,a]]
    exact List.idxOf_lt_length a
  have step (v : V) (ne : v ≠ r) :
      ∃ w, G.Adj v w ∧ f w < f v ∧ (Interior s v → Interior s w → M.depth w + 1 = M.depth v) ∧
        (Interior s v → (∃ u, Touch G s low v u) → Touch G s low v w) := by
    by_cases hv : Interior s v
    · have nv : v ∉ B.verts := fun e => B.not_interior M.R h.inv h.bd e hv
      have fv : f v = B.verts.length + M.depth v := by simp [f,nv,hv]
      have bd {w} (a : G.Adj v w) (e : ¬Interior s w) : f w < f v :=
        (bound (nbr_on_bdry M.R h.inv h.bd h.cl hv a.symm e)).trans_le (by omega)
      by_cases t : ∃ u, Touch G s low v u
      · obtain ⟨w,a⟩ := t
        exact ⟨w,a.1,bd a.1 a.2.1,fun _ i => (a.2.1 i).elim,fun _ _ => a⟩
      have e : v ≠ M.o.fst := fun eq => h.outRoot (eq ▸ hv)
      obtain ⟨w,a,d⟩ := exists_parent M.conn M.o.fst e
      refine ⟨w,a,?_,fun _ _ => d,fun _ k => (t k).elim⟩
      by_cases hw : Interior s w
      · have nw : w ∉ B.verts := fun b => B.not_interior M.R h.inv h.bd b hw
        rw [fv]; simp [f,nw,hw,depth,d]; omega
      exact bd a hw
    have trivial (w : V) (a : G.Adj v w) (l : f w < f v) :
        ∃ w, G.Adj v w ∧ f w < f v ∧ (Interior s v → Interior s w → M.depth w + 1 = M.depth v) ∧
          (Interior s v → (∃ u, Touch G s low v u) → Touch G s low v w) :=
      ⟨w,a,l,fun h => (hv h).elim,fun h => (hv h).elim⟩
    by_cases a : v ∈ B.verts
    · obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem a
      cases i with
      | zero => exact (ne rfl).elim
      | succ i =>
        apply trivial (B.verts[i]'(by omega)) (by
          have z := List.chain'_iff_get.mp B.chain i (by omega)
          simp only [List.get_eq_getElem] at z
          simp only [Bdry.verts,List.getElem_map]
          rw [← z]; exact (B.L[i]).adj.symm)
        have nd : B.verts.Nodup := B.nd
        simp only [f,if_pos (List.getElem_mem _),List.idxOf_getElem nd]; omega
    obtain ⟨w,adj,d⟩ := exists_parent M.conn r ne
    apply trivial w adj
    have fv : f v = B.verts.length + G.dist r v := by simp [f,a,hv]
    by_cases b : w ∈ B.verts
    · have := bound b; omega
    have nw : ¬ Interior s w := fun hw => a (nbr_on_bdry M.R h.inv h.bd h.cl hw adj hv)
    rw [fv]; simp [f,b,nw,d]; omega
  have total (v : V) : ∃ w, v ≠ r → G.Adj v w ∧ f w < f v ∧
      (Interior s v → Interior s w → M.depth w + 1 = M.depth v) ∧
      (Interior s v → (∃ u, Touch G s low v u) → Touch G s low v w) := by
    by_cases e : v = r
    · exact ⟨r,fun ne => (ne e).elim⟩
    obtain ⟨w,a⟩ := step v e
    exact ⟨w,fun _ => a⟩
  choose par hp using total
  obtain ⟨rank,z,l⟩ := rank_of_descent r f par (fun v e => (hp v e).2.1)
  have ne (v) (i : Interior s v) : v ≠ r := fun e => out (e ▸ i)
  exact ⟨r,par,rank,z,fun v e => ⟨(hp v e).1,l v e⟩,out,
    fun v i => (hp v (ne v i)).2.2.1 i,fun v i => (hp v (ne v i)).2.2.2 i⟩


namespace Route
variable {low : V → Prop} (T : Route M s low)
abbrev path := OnPath T.zero T.parent T.out
noncomputable abbrev stop := hit T.zero T.parent T.out

theorem depth_iter (v : V) {i} (hi : i < hitN T.zero T.parent T.out v) :
    M.depth (T.par^[i] v) + i = M.depth v := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h := T.vert _ (interior_before T.zero T.parent T.out v (Nat.lt_of_succ_lt hi))
    have k := interior_before T.zero T.parent T.out v hi
    rw [Function.iterate_succ_apply'] at k ⊢
    have := h k
    specialize ih (Nat.lt_of_succ_lt hi)
    omega

theorem contact {u : V} (hu : Interior s u) (a : ∃ v, Touch G s low u v) : low (T.stop u) := by
  have h := T.priority u hu a
  have l : hitN T.zero T.parent T.out u ≤ 1 :=
    Nat.find_min' (exists_hit T.zero T.parent T.out u) (by simpa using h.2.1)
  have n : hitN T.zero T.parent T.out u ≠ 0 := fun e =>
    hit_not_interior T.zero T.parent T.out u (by rw [hit,e]; exact hu)
  rw [stop,hit,show hitN T.zero T.parent T.out u = 1 by omega]
  exact h.2.2

def legs (d : G.Dart) (u : V) := ∃ i, T.path (corner M.R d i) u
theorem inside {d : G.Dart} {u} (a : T.legs d u) : Interior s u := by
  obtain ⟨_,h⟩ := a
  exact onPath_interior T.zero T.parent T.out h

theorem vertical {d : G.Dart} {w : Paint V} {c : V → Fin 3} {x : Site} {rank : Fin 3 → Fin 3}
    (tri : Trichromatic M.R (c ∘ T.stop) d) (inj : Function.Injective rank)
    (eq : ∀ u, T.legs d u → w u = ⟨x,rank (c (T.stop u))⟩) :
    Vertical G M.depth (T.legs d) w := by
  have unique : Function.Injective ((c ∘ T.stop) ∘ corner M.R d) := by
    obtain ⟨a,b,e⟩ := tri
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact (a h).elim | exact (a h.symm).elim | exact (b h).elim | exact (b h.symm).elim | exact (e h).elim | exact (e h.symm).elim
  have paint {i u} (h : T.path (corner M.R d i) u) :
      w u = ⟨x,rank (c (T.stop (corner M.R d i)))⟩ := by
    rw [eq u ⟨i,h⟩,show T.stop u = T.stop (corner M.R d i) from onPath_hit T.zero T.parent T.out h]
  have same {i j u v} (a : T.path (corner M.R d i) u) (b : T.path (corner M.R d j) v)
      (h : w u = w v) : i = j := by
    rw [paint a,paint b] at h
    exact unique (inj (congrArg Port.s h))
  constructor
  · rintro u v ⟨i,a⟩ ⟨j,b⟩ h l
    obtain rfl := same a b h
    obtain ⟨p,hp,rfl⟩ := a
    obtain ⟨q,hq,rfl⟩ := b
    have := T.depth_iter _ hp
    have := T.depth_iter _ hq
    rw [show p = q by omega]
  · rintro u v ⟨i,a⟩ ⟨j,b⟩ h l
    obtain rfl := same a b h
    have pv := paint b
    obtain ⟨p,hp,rfl⟩ := a
    obtain ⟨q,hq,rfl⟩ := b
    have := T.depth_iter _ hp
    have := T.depth_iter _ hq
    let v := T.par^[q] (corner M.R d i)
    have m : T.path (corner M.R d i) (T.par v) :=
      ⟨q+1,by omega,Function.iterate_succ_apply' ..⟩
    have z := interior_before T.zero T.parent T.out _ hq
    exact ⟨_,⟨i,m⟩,(T.parent v (fun e => T.out (e ▸ z))).1,(paint m).trans pv.symm,
      T.vert _ z (T.inside ⟨i,m⟩)⟩
end Route
end Track180.MapData
