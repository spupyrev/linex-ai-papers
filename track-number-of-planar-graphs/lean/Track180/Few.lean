import Track180.Three
import Track180.Peel

/-!
# One or two boundary arcs (`sec:partition`)

Allowing an empty first arc lets both cases use the same boundary edge.
The third vertex of its incident triangle determines whether the new
tripod has one vertex or none. The last theorem closes the induction.
-/
namespace Track180.MapData
open Q33 Q33.PhaseC SimpleGraph Classical
variable {V : Type} {G : SimpleGraph V} {A B C P Q : List G.Dart}
  {w : Paint V} {f : Corners} {x y z : Site} {e : G.Dart}

theorem Arc.append (a : Arc w x A) (b : Arc w x B) : Arc w x (A ++ B) :=
  fun d m => (List.mem_append.mp m).elim (a d) (b d)

theorem Arc.left (a : Arc w x (A ++ B)) : Arc w x A :=
  fun d m => a d (List.mem_append_left _ m)

theorem Arc.right (a : Arc w x (A ++ B)) : Arc w x B :=
  fun d m => a d (List.mem_append_right _ m)

theorem Arc.single (a : (w e.fst).site = x) : Arc w x [e] := by
  intro d m; rw [List.mem_singleton.mp m,a]

theorem Arc.nil : Arc (G := G) w x [] := by simp [Arc]

variable [Fintype V] {M : MapData G} {s : Region G} {r : ℕ} {R : Space} {S : Split}

theorem again (ih : M.Solve r) (h : M.Disk s (A ++ B ++ C)) (len : size s ≤ r) (b : B ≠ [])
    (fit : Fits M.N r ![x,y,z] R) (a1 : Arc w x A) (a2 : Arc w y B) (a3 : Arc w z C) :
    M.Solves s R w := by
  by_cases a : A = []
  · subst A
    exact ih _ B [] C (by simpa using h) len b _ _ fit.swap w ⟨a2,Arc.nil,a3⟩
  · exact ih _ A B C h len a _ _ fit w ⟨a1,a2,a3⟩

theorem alone (ih : M.Solve r) (h : M.Disk s A) (len : size s ≤ r)
    (fit : Fits M.N r ![x,y,z] R) (a : Arc w x A) : M.Solves s R w :=
  ih _ A [] [] (by simpa using h) len h.cl.1 _ _ fit w ⟨a,Arc.nil,Arc.nil⟩

def Children (N r : ℕ) (f : Corners) (x : Site) (S : Split) :=
  ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → Fits N r ![f i,f j,x] (S k)

theorem two_glue {u v : Region G} {i j k : Fin 3} (ap : Apart R x S)
    (g : M.Cut s (fun _ => False) ![u,v,0]) (inj : Function.Injective ![i,j,k])
    (a : M.Solves u (S i) w) (b : M.Solves v (S j) w) : M.Solves s R w := by
  refine g.glue (Apart.map ap _ inj) (base := w) (fun _ _ => rfl) (fun _ t => t.elim)
    ⟨fun t => t.elim,fun t => t.elim⟩ (fun _ _ t => t.elim) ?_
  intro l
  fin_cases l
  · exact a
  · exact b
  · exact M.zero

theorem rim (ih : M.Solve r) (p : M.Peel s e) (h : M.Disk s (A ++ B ++ [e]))
    (len : size s ≤ r+1) (lng : 3 ≤ (A ++ B ++ [e]).length)
    (lab : Arc w (f 0) A) (lab' : Arc w (f 1) (B ++ [e])) (ap : Apart R x S)
    (kids : Children M.N r f x S) (hv : ¬ Interior s p.v) : M.Solves s R w := by
  obtain ⟨P,Q,cut,hp,hq,head⟩ := p.on_rim h (by
    intro eq; rw [eq] at lng; simp at lng) hv
  rw [cut] at h
  obtain ⟨u,v,du,dv,lu,lv,g⟩ := p.two_cut h hp hq head
  have av : Arc w (f 1) [p.av] :=
    Arc.single (by rw [p.a]; exact lab' e (by simp))
  have eq : p.vb.fst = (Q.head hq).fst := p.vbv.trans head.symm
  have split : (∃ D, P = A ++ D ∧ B = D ++ Q) ∨
      (∃ D, A = P ++ D ∧ Q = D ++ B ∧ D ≠ []) := by
    rcases List.append_eq_append_iff.mp cut with a|⟨D,h1,h2⟩
    · exact .inl a
    by_cases d : D = []
    · subst D; simp at h1 h2
      exact .inl ⟨[],by simp [h1],by simp [h2]⟩
    · exact .inr ⟨D,h1,h2,d⟩
  rcases split with ⟨D,ep,eb⟩|⟨D,ea,eq',hd⟩
  · have b := lab'.left
    rw [eb] at b
    have vb : Arc w (f 1) [p.vb] := Arc.single (by rw [eq]; exact b.right _ (List.head_mem hq))
    refine two_glue (i := 2) (j := 0) (k := 1) ap g (by unfold Function.Injective; decide) ?_ ?_
    · rw [ep] at du
      exact again (C := []) ih (by simpa using du) (by omega) (by simp)
        (kids 0 1 2 (by decide) (by decide) (by decide)) lab (b.left.append vb) Arc.nil
    · exact alone ih dv (by omega) (kids 1 2 0 (by decide) (by decide) (by decide))
        (b.right.append av)
  · rw [ea] at lab
    have vb : Arc w (f 0) [p.vb] := Arc.single (by
      rw [eq]
      have hh : Q.head hq ∈ D := by
        subst Q; rw [List.head_append_of_ne_nil hd]; exact List.head_mem _
      exact lab.right _ hh)
    refine two_glue (i := 1) (j := 2) (k := 0) ap g (by unfold Function.Injective; decide) ?_ ?_
    · exact alone ih du (by omega) (kids 0 2 1 (by decide) (by decide) (by decide)) (lab.left.append vb)
    · rw [eq'] at dv
      exact again (C := []) ih (by simpa using dv) (by omega) (by simp)
        (kids 0 1 2 (by decide) (by decide) (by decide)) lab.right (lab'.left.append av) Arc.nil

theorem singleton_cut (p : M.Peel s e) (h : M.Disk s A) (len : 3 ≤ A.length)
    (mem : e ∈ A) (hv : Interior s p.v) :
    M.Cut s (fun v => v = p.v) ![0,0,p.trim s] := by
  have n (d : G.Dart) : (0 : Region G) d ≠ 1 := by change (0 : F2) ≠ 1; decide
  have off : ¬ Interior (0 : Region G) p.v := by
    obtain ⟨d,a⟩ := M.deg p.v
    exact fun t => n _ (t d a)
  constructor
  · rintro _ rfl; exact hv
  · intro i d a
    fin_cases i
    · exact (n _ a).elim
    · exact (n _ a).elim
    · exact p.sub h.inv p.hd _ a
  · intro i j d a b
    fin_cases i <;> fin_cases j <;> first | rfl | exact (n _ a).elim | exact (n _ b).elim
  · rintro i _ rfl
    fin_cases i
    · exact off
    · exact off
    · exact p.off h.inv
  · intro u hu
    have ⟨ua,ub⟩ := Peel.avoid h len mem hu
    exact or_iff_not_imp_left.mpr (fun a => ⟨2,p.retain hu ua ub a⟩)
  · intro i
    fin_cases i
    · exact (Inv M.R).zero_mem
    · exact (Inv M.R).zero_mem
    · exact p.inv h.inv

theorem singleton_step (ih : M.Solve r) (p : M.Peel s e) (h : M.Disk s (A ++ B ++ [e]))
    (len : size s ≤ r+1) (lng : 3 ≤ (A ++ B ++ [e]).length)
    (lab : Arc w (f 0) A) (lab' : Arc w (f 1) (B ++ [e])) (ap : Apart R x S)
    (kids : Children M.N r f x S) {rank} (ins : Insert M.N f x rank)
    (hv : Interior s p.v) : M.Solves s R w := by
  have ⟨i,hi⟩ : ∃ i, ∀ j, Over x f j → Over x f i := by
    by_cases a : ∃ i, Over x f i
    · obtain ⟨i,t⟩ := a; exact ⟨i,fun _ _ => t⟩
    · exact ⟨0,fun j h => (a ⟨j,h⟩).elim⟩
  let base : Paint V := fun v => if v = p.v then ⟨x,rank i⟩ else w v
  have value : base p.v = ⟨x,rank i⟩ := if_pos rfl
  have fix (v) (n : ¬ Interior s v) : base v = w v := if_neg (fun eq : v = p.v => n (eq.symm ▸ hv))
  have old (d) (a : d ∈ A ++ B ++ [e]) : base d.fst = w d.fst :=
    fix _ ((Bdry.ofClosed h.cl lng).not_interior M.R h.inv h.bd (List.mem_map.mpr ⟨_,a,rfl⟩))
  have g := singleton_cut p h lng (by simp) hv
  refine g.glue ap fix (by rintro _ rfl; rw [value])
    ⟨by rintro _ _ rfl rfl _ _; rfl,by rintro _ _ rfl rfl _ lt; exact (lt_irrefl _ lt).elim⟩ ?_ ?_
  · rintro _ v rfl n a
    rw [value,fix _ n]
    have m := nbr_on_bdry M.R h.inv h.bd h.cl hv a.symm n
    rw [List.append_assoc,List.map_append] at m
    rcases List.mem_append.mp m with t|t
    · exact (ins.link 0 i (w v) (lab.at_vertex t) (hi 0)).flip
    · exact (ins.link 1 i (w v) (lab'.at_vertex t) (hi 1)).flip
  intro j
  fin_cases j
  · exact M.zero
  · exact M.zero
  have d := p.single h (by intro a; rw [a] at lng; simp at lng) lng hv
  have z := size_lt (p.sub h.inv p.hd) p.hd (p.gone p.hd)
  have a1 : Arc base (f 0) A := by
    intro d m; rw [old _ (by simp [m]),lab d m]
  have a2 : Arc base (f 1) (B ++ [p.av]) := by
    apply Arc.append
    · intro d m; rw [old _ (by simp [m]),lab'.left d m]
    · apply Arc.single; rw [p.a,old _ (by simp),lab' _ (by simp)]
  have a3 : Arc base x [p.vb] := Arc.single (by rw [p.vbv,value])
  exact again (s := p.trim s) ih (by simpa using d) (by omega) (by simp)
    (kids 0 1 2 (by decide) (by decide) (by decide)) a1 a2 a3


theorem few (ih : M.Solve r) (h : M.Disk s (A ++ B)) (len : size s ≤ r+1)
    (b : B ≠ []) (fit : Fits M.N (r+1) f R)
    (lab : Arc w (f 0) A) (lab' : Arc w (f 1) B) : M.Solves s R w := by
  by_cases empty : ∀ v, ¬ Interior s v
  · exact M.empty empty
  push_neg at empty
  obtain ⟨u,hu⟩ := empty
  obtain ⟨d,hd⟩ := M.deg u
  rw [Fits] at fit
  obtain ⟨x,rank,S,ins,ap,kids⟩ := fit
  rw [← List.dropLast_append_getLast b] at h lab'
  rw [← List.append_assoc] at h
  have lng := closed_length M.R M.conn h.cl h.inv h.bd h.out (hu d hd)
  obtain ⟨p⟩ := peel (e := B.getLast b) h lng (by simp)
  by_cases hv : Interior s p.v
  · exact singleton_step ih p h len lng lab lab' ap kids ins hv
  · exact rim ih p h len lng lab lab' ap kids hv

theorem solve (M : MapData G) (r : ℕ) : M.Solve r := by
  induction r with
  | zero =>
    intro s A B C _ len _ f R _ w _
    apply M.empty
    intro u hu
    obtain ⟨d,hd⟩ := M.deg u
    have pos : 0 < size s := Finset.card_pos.mpr ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu d hd⟩⟩
    omega
  | succ r ih =>
    intro s A B C h len a f R fit w lab
    by_cases c : C = []
    · subst C; rw [List.append_nil] at h
      by_cases b : B = []
      · subst B; rw [List.append_nil] at h
        exact few ih (A := []) (by simpa using h) len a
          (fit.map ![1,0,2] (by unfold Function.Injective; decide)) Arc.nil lab.1
      · exact few ih h len b fit lab.1 lab.2.1
    by_cases b : B = []
    · subst B; rw [List.append_nil] at h
      exact few ih h len c (fit.map ![0,2,1] (by unfold Function.Injective; decide)) lab.1 lab.2.2
    exact three ih h len a b c fit lab

end Track180.MapData
