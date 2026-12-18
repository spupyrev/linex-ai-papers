import Track180.Disk

/-!
# Removing a boundary triangle (`sec:partition`)

Remove a triangle along the final edge of a boundary walk. Boundary
lists in the parity formalization can have either orientation.
-/
namespace Track180.MapData
open Q33 Q33.PhaseC SimpleGraph Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {M : MapData G} {s : Region G}
  {e : G.Dart} {L : List G.Dart}

structure Peel (M : MapData G) (s : Region G) (e : G.Dart) where
  d : G.Dart
  hd : s d = 1
  dir : d = e ∨ d = e.symm
  v : V
  apex : (M.R.face d).snd = v
  av : G.Dart
  vb : G.Dart
  a : av.fst = e.fst
  avv : av.snd = v
  vbv : vb.fst = v
  b : vb.snd = e.snd
  touch : s vb.symm = 1 ∨ s vb = 1
  chain : D2 (ind (orbit M.R d)) = listChain [e] + listChain [av] + listChain [vb]

omit [Fintype V] in
theorem one_symm (d : G.Dart) : listChain [d.symm] = listChain [d] := by
  simp [listChain,pairf,add_comm]

theorem peel (h : M.Disk s L) (len : 3 ≤ L.length) (mem : e ∈ L) :
    Nonempty (Peel M s e) := by
  have at_e : s e + s e.symm = 1 := by
    change D2 s e = 1
    rw [h.bd]
    exact (Bdry.ofClosed h.cl len).chain_one mem
  have inv : ∀ d, s (M.R.face d) = s d := h.inv
  rcases F2_cases (s e) with hd|hd
  · rw [hd,zero_add] at at_e
    let d := e.symm
    refine ⟨d,at_e,Or.inr rfl,_,rfl,M.R.face d,M.R.face (M.R.face d),
      face_fst' M.R d,rfl,face_fst' M.R _,face2_snd M.R M.tri d,
      Or.inr (by rw [inv,inv]; exact at_e),?_⟩
    rw [D2_face_chain M.R M.tri,← one_symm e]
    simp [listChain,d,add_assoc]
  · refine ⟨e,hd,Or.inl rfl,_,rfl,(M.R.face (M.R.face e)).symm,(M.R.face e).symm,
      face2_snd M.R M.tri e,face_fst' M.R _,rfl,face_fst' M.R e,
      Or.inl (by rw [Dart.symm_symm,inv,hd]),?_⟩
    rw [D2_face_chain M.R M.tri,one_symm,one_symm]
    simp [listChain,add_assoc,add_comm,add_left_comm]

namespace Peel
variable (p : Peel M s e)
noncomputable def trim (t : Region G) := t + ind (orbit M.R p.d)

theorem inv {t : Region G} (ht : t ∈ Inv M.R) : p.trim t ∈ Inv M.R :=
  (Inv M.R).add_mem ht (ind_mem M.R (Finset.mem_image.mpr ⟨p.d,Finset.mem_univ _,rfl⟩))

theorem sub {t : Region G} (ht : t ∈ Inv M.R) (hd : t p.d = 1) :
    ∀ d, p.trim t d = 1 → t d = 1 := by
  have hv : ∀ d, t (M.R.face d) = t d := ht
  intro d a
  by_cases m : d ∈ orbit M.R p.d
  · rw [mem_orbit,sameFace_tri M.R M.tri] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl <;> simp only [hv,hd]
  · simpa [trim,ind,m] using a

theorem gone {t : Region G} (hd : t p.d = 1) : p.trim t p.d ≠ 1 := by
  simp [trim,ind,mem_orbit,sameFace_refl,hd]

theorem retain {t : Region G} {u : V} (hu : Interior t u)
    (a : u ≠ e.fst) (b : u ≠ e.snd) (n : u ≠ p.v) : Interior (p.trim t) u := by
  intro d h
  have m : d ∉ orbit M.R p.d := by
    intro m
    have z := face_fst_cases M.R M.tri ((mem_orbit M.R).mp m)
    rw [h,p.apex] at z
    rcases p.dir with q|q <;> rw [q] at z
    · exact z.elim a (fun k => k.elim b n)
    · exact z.elim b (fun k => k.elim a n)
  simp [trim,ind,m,hu d h]

theorem off (hs : s ∈ Inv M.R) : ¬ Interior (p.trim s) p.v := by
  intro t
  have hv : ∀ d, p.trim s (M.R.face d) = p.trim s d := p.inv hs
  have := t (M.R.face (M.R.face p.d)) ((face_fst' M.R _).trans p.apex)
  rw [hv,hv] at this
  exact p.gone p.hd this


omit [Fintype V] in
theorem cancel (z : Region G) : z + z = 0 := by
  funext d
  change z d + z d = 0
  rcases F2_cases (z d) with h|h <;> rw [h] <;> decide

omit [Fintype V] in
theorem finish {X Y : List G.Dart} (hx : X ≠ []) (hy : Y ≠ [])
    (c : (X ++ [e]).Chain' (fun d f => d.snd = f.fst))
    (cy : Y.Chain' (fun d f => d.snd = f.fst)) (fst : (Y.head hy).fst = e.fst)
    (last : (Y.getLast hy).snd = (X.head hx).fst)
    (nd : ((X ++ Y).map fun d => d.fst).Nodup) : Closed (X ++ Y) := by
  obtain ⟨cx,_,link⟩ := List.chain'_append.mp c
  have chain := link (X.getLast hx) (by simp [List.getLast?_eq_getLast hx]) e (by simp)
  refine ⟨by simp [hy],List.chain'_append.mpr ⟨cx,cy,?_⟩,?_,nd⟩
  · simp only [List.getLast?_eq_getLast hx,List.head?_eq_head hy,Option.mem_def,Option.some.injEq]
    rintro a rfl b rfl
    exact chain.trans fst.symm
  · rw [List.getLast_append_of_ne_nil _ hy,List.head_append_of_ne_nil hx,last]

theorem single (h : M.Disk s (L ++ [e])) (ne : L ≠ []) (len : 3 ≤ (L ++ [e]).length)
    (hv : Interior s p.v) : M.Disk (p.trim s) (L ++ [p.av,p.vb]) := by
  refine ⟨p.inv h.inv,h.restrict (p.sub h.inv p.hd),?_,?_⟩
  · have last := h.cl.2.2.1
    rw [List.getLast_append_of_ne_nil _ (by simp),List.head_append_of_ne_nil ne] at last
    refine finish ne (by simp) h.cl.2.1 ?_ p.a (p.b.trans last) ?_
    · simp [p.avv,p.vbv]
    · have n : p.v ∉ (L ++ [e]).map (fun d => d.fst) :=
        fun a => (Bdry.ofClosed h.cl len).not_interior M.R h.inv h.bd a hv
      have nd := h.cl.2.2.2
      have u : (p.v :: (L ++ [e]).map (fun d => d.fst)).Nodup := List.nodup_cons.mpr ⟨n,nd⟩
      rw [← List.singleton_append,List.nodup_append_comm] at u
      simpa [p.a,p.vbv] using u
  · rw [trim,map_add,h.bd,p.chain,listChain_append,listChain_append,
        show [p.av,p.vb] = [p.av] ++ [p.vb] from rfl,listChain_append]
    calc
      _ = listChain L + (listChain [p.av] + listChain [p.vb]) + (listChain [e] + listChain [e]) := by ac_rfl
      _ = _ := by rw [cancel,add_zero]

theorem second {t : Region G} {Q : List G.Dart} (hq : Q ≠ []) (head : (Q.head hq).fst = p.v)
    (h : M.Disk t ([p.vb.symm] ++ (Q ++ [e]))) (hd : t p.d = 1) :
    M.Disk (p.trim t) (Q ++ [p.av]) := by
  refine ⟨p.inv h.inv,h.restrict (p.sub h.inv hd),?_,?_⟩
  · refine finish hq (by simp) (List.chain'_append.mp h.cl.2.1).2.1
      (by simp) p.a (p.avv.trans head.symm) ?_
    have nd := h.cl.2.2.2
    rw [List.map_append] at nd
    simpa [p.a] using (List.nodup_append.mp nd).2.1
  · rw [trim,map_add,h.bd,p.chain,listChain_append,listChain_append,listChain_append,one_symm]
    calc
      _ = listChain Q + listChain [p.av] + (listChain [e] + listChain [e]) +
          (listChain [p.vb] + listChain [p.vb]) := by ac_rfl
      _ = _ := by rw [cancel,cancel,add_zero,add_zero]

theorem on_rim (h : M.Disk s (L ++ [e])) (ne : L ≠ []) (hv : ¬ Interior s p.v) :
    ∃ P Q, L = P ++ Q ∧ P ≠ [] ∧ ∃ hq : Q ≠ [], (Q.head hq).fst = p.v := by
  have inv : ∀ d, s (M.R.face d) = s d := h.inv
  have m : p.v ∈ (L ++ [e]).map fun d => d.fst := by
    have hd : s (M.R.face (M.R.face p.d)) = 1 := by rw [inv,inv,p.hd]
    have eq := (face_fst' M.R (M.R.face p.d)).trans p.apex
    rw [← eq] at hv ⊢
    exact on_bdry_of_dart M.R h.inv h.bd h.cl hd hv
  have va : p.v ≠ e.fst := by rw [← p.avv,← p.a]; exact p.av.adj.ne.symm
  have vb : p.v ≠ e.snd := by rw [← p.vbv,← p.b]; exact p.vb.adj.ne
  have m' : p.v ∈ L.map fun d => d.fst := by simpa [va] using m
  obtain ⟨d,mem,fst⟩ := List.mem_map.mp m'
  obtain ⟨P,Q,rfl⟩ := List.mem_iff_append.mp mem
  refine ⟨P,d::Q,rfl,?_,by simp,fst⟩
  rintro rfl
  have last := h.cl.2.2.1
  rw [List.getLast_append_of_ne_nil _ (by simp),List.head_append_of_ne_nil ne] at last
  exact vb (fst.symm.trans last.symm)

theorem contains {t : Region G} {J : List G.Dart}
    (h : M.Disk s L) (len : 3 ≤ L.length) (mem : e ∈ L)
    (sub : ∀ d, t d = 1 → s d = 1)
    (g : M.Disk t J) (len' : 3 ≤ J.length) (mem' : e ∈ J) : t p.d = 1 := by
  have m : p.d ∈ L ∨ p.d.symm ∈ L := by
    rcases p.dir with q|q <;> simp [q,mem]
  have out := symm_out h.bd (Bdry.ofClosed h.cl len) rfl m p.hd
  have o : t p.d.symm = 0 := by
    rcases F2_cases (t p.d.symm) with z|z
    · exact z
    · have := sub _ z; rw [out] at this; contradiction
  have x : listChain J e = 1 := (Bdry.ofClosed g.cl len').chain_one mem'
  have a : t p.d + t p.d.symm = 1 := by
    change D2 t p.d = 1
    rw [g.bd]
    rcases p.dir with q|q
    · rw [q,x]
    · rw [q,listChain_symm_eq,x]
  rwa [o,add_zero] at a

theorem avoid (h : M.Disk s L) (len : 3 ≤ L.length) (mem : e ∈ L)
    {u} (hu : Interior s u) : u ≠ e.fst ∧ u ≠ e.snd := by
  let B := Bdry.ofClosed h.cl len
  exact ⟨fun a => B.not_interior M.R h.inv h.bd (B.fst_mem mem) (a ▸ hu),
    fun a => B.not_interior M.R h.inv h.bd (B.snd_mem mem) (a ▸ hu)⟩

theorem two_cut {P Q : List G.Dart} (h : M.Disk s (P ++ Q ++ [e]))
    (hp : P ≠ []) (hq : Q ≠ []) (head : (Q.head hq).fst = p.v) :
    ∃ y z, M.Disk y (P ++ [p.vb]) ∧ M.Disk z (Q ++ [p.av]) ∧
      size y < size s ∧ size z < size s ∧ M.Cut s (fun _ => False) ![y,z,0] := by
  have lp := List.length_pos_iff.mpr hp
  have lq := List.length_pos_iff.mpr hq
  have len : 3 ≤ (P ++ Q ++ [e]).length := by simp; omega
  let B := Bdry.ofClosed h.cl len
  have mem : e ∈ B.L := List.mem_append_right _ (by simp)
  have chord : ChordOK s [p.vb.symm] e.snd p.v :=
    ⟨by simp,by simp,p.b,p.vbv,by simp,by simp,by simpa using p.touch⟩
  have ha : (P.head hp).fst = e.snd := by
    have a := h.cl.2.2.1
    rw [List.getLast_append_of_ne_nil _ (by simp),List.head_append_of_ne_nil (by simp [hp]),
      List.head_append_of_ne_nil hp] at a
    exact a.symm
  obtain ⟨t,ht,y,hy,dt,dy,sum,dis,st,sy,ct,cy,_⟩ :=
    chord_cut_oriented M.R M.conn M.eul h.inv B h.bd h.out chord
      (X := []) (Y := P) (Z := Q ++ [e]) (by simp [B,Bdry.ofClosed]) hp (by simp) ha
      (by rw [List.head_append_of_ne_nil hq,head])
  simp only [List.append_nil,revWalk,List.reverse_singleton,List.map_singleton,Dart.symm_symm] at ct cy dt dy
  have disk : M.Disk t ([p.vb.symm] ++ (Q ++ [e])) := ⟨ht,h.restrict st,ct,dt⟩
  have hd := p.contains h len mem st disk (by simp; omega) (by simp)
  have dz := p.second hq head disk hd
  have sub := p.sub ht hd
  have sz := fun d a => st d (sub d a)
  refine ⟨y,p.trim t,⟨hy,h.restrict sy,cy,dy⟩,dz,
    size_lt sy p.hd (fun a => dis _ ⟨hd,a⟩),size_lt sz p.hd (p.gone hd),
    fun _ f => f.elim,?_,?_,fun _ _ f => f.elim,?_,?_⟩
  · intro i d a
    fin_cases i
    · exact sy d a
    · exact sz d a
    · exact absurd a (show (0 : F2) ≠ 1 by decide)
  · intro i j d a b
    have n : (0 : Region G) d ≠ 1 := by change (0 : F2) ≠ 1; decide
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals try exact (n a).elim
    all_goals try exact (n b).elim
    · exact (dis d ⟨sub d b,a⟩).elim
    · exact (dis d ⟨sub d a,b⟩).elim
  · intro u hu
    have ⟨ua,ub⟩ := avoid h len mem hu
    have uv : u ≠ p.v := by
      intro q
      apply B.not_interior M.R h.inv h.bd _ hu
      rw [q,← head]
      exact B.fst_mem (List.mem_append_left _ (List.mem_append_right _ (List.head_mem hq)))
    have off : OffBoundary t u := by
      by_contra z
      let D := Bdry.ofClosed ct (by simp; omega)
      have m' : u ∈ ([p.vb.symm] ++ (Q ++ [e])).map fun d => d.fst :=
        D.mem_of_onBoundary dt z
      simp only [List.map_append,List.map_singleton,List.mem_append,List.mem_singleton,
        Dart.symm_toProd,Prod.fst_swap,p.b] at m'
      rcases m' with z|z|z
      · exact ub z
      · obtain ⟨f,m,rfl⟩ := List.mem_map.mp z
        exact B.not_interior M.R h.inv h.bd
          (B.fst_mem (List.mem_append_left _ (List.mem_append_right _ m))) hu
      · exact ua z
    rcases side_of_split M.R ht sum hu off with a|a
    · exact .inr ⟨1,p.retain a ua ub uv⟩
    · exact .inr ⟨0,a⟩
  · intro i
    fin_cases i
    · exact hy
    · exact dz.inv
    · exact (Inv M.R).zero_mem
end Peel
end Track180.MapData
