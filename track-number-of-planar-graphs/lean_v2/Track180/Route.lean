import Track180.Disk

/-!
# Vertical paths in a fixed BFS tree (`cor:planar`)

Each walk follows the BFS parent map up to the boundary of its disk.
-/
namespace Track180.MapData
open Planar SimpleGraph Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {M : MapData G} {s : Region G}

structure Route (M : MapData G) (s : Region G) where
  r : V
  par : V → V
  rank : V → ℕ
  zero : rank r = 0
  parent : ∀ v, v ≠ r → G.Adj v (par v) ∧ rank (par v) + 1 = rank v
  out : ¬ Interior s r
  vert : ∀ v, Interior s v → Interior s (par v) → M.depth (par v) + 1 = M.depth v

theorem route (B : Bdry G) (h : M.Disk s B.L) : Nonempty (Route M s) :=
  ⟨M.o.fst,bfsPar M.conn M.o.fst,M.depth,by simp [depth],
   bfsPar_spec M.conn M.o.fst,h.outRoot,
   fun v hv _ => (bfsPar_spec M.conn M.o.fst v (fun e => h.outRoot (e ▸ hv))).2⟩

namespace Route
variable (T : Route M s)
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
