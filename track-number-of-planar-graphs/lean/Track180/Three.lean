import Track180.Split

/-!
# Three nonempty boundary arcs (`sec:partition`)

The three corners of a trichromatic face determine the slots of the new
tripod. Each child uses the space indexed by its omitted boundary label.
-/
namespace Track180.MapData
open Q33 Q33.PhaseC SimpleGraph Classical
variable {V : Type} {G : SimpleGraph V} {A B C : List G.Dart}
  {w : Paint V} {f : Corners}

theorem Arc.at_vertex {x : Site} (h : Arc w x A) {v}
    (hv : v ∈ A.map fun d => d.fst) : (w v).site = x := by
  obtain ⟨d,m,rfl⟩ := List.mem_map.mp hv
  exact h d m

theorem Boundary.site (h : Boundary w f A B C) {v}
    (hv : v ∈ (A ++ B ++ C).map fun d => d.fst) : (w v).site = f (runArc A B v) := by
  unfold runArc
  split_ifs with a b
  · exact h.1.at_vertex a
  · exact h.2.1.at_vertex b
  · exact h.2.2.at_vertex (by simpa [a,b] using hv)

variable [Fintype V] {M : MapData G} {s : Region G} {r : ℕ} {R : Space} {x : Site}

theorem child (ih : M.Solve r) {Z : Region G} {c : List G.Dart} {u v : V}
    (inv : Z ∈ Inv M.R) (out : Z M.o = 0) (len : size Z ≤ r)
    (a : ChildSeg A B C Z c u v)
    (old : ∀ z ∈ (A ++ B ++ C).map (fun d => d.fst), (w z).site = f (runArc A B z))
    (new : ∀ z ∈ (c.map fun d => d.fst).tail, (w z).site = x)
    (fit : Fits M.N r ![f (runArc A B u),f (runArc A B v),x] R) : M.Solves Z R w := by
  obtain ⟨L,P,Q,W,cl,bd,rfl,p,q,n,hp,_,col,_⟩ := a
  have disk : M.Disk Z (P ++ Q ++ W) := ⟨inv,out,cl,bd⟩
  have arc {D : List G.Dart} {z : V}
      (part : ∃ m ∈ [A,B,C], ∀ e ∈ D, e.fst ∈ m.map fun d => d.fst)
      (same : ∀ e ∈ D, runArc A B e.fst = runArc A B z) : Arc w (f (runArc A B z)) D := by
    intro e he
    rw [← same e he]
    apply old
    obtain ⟨m,hm,h⟩ := part
    have := h e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl <;> simp [this]
  have aw : Arc w x W := fun e he => new _ (n e he)
  rcases col with ⟨a,b⟩|⟨a,b⟩
  · exact ih _ _ _ _ disk len hp _ _ fit w ⟨arc p a,arc q b,aw⟩
  · exact ih _ _ _ _ disk len hp _ _ fit.swap w ⟨arc p a,arc q b,aw⟩


theorem three (ih : M.Solve r) (h : M.Disk s (A ++ B ++ C)) (len : size s ≤ r+1)
    (a : A ≠ []) (b : B ≠ []) (c : C ≠ []) (fit : Fits M.N (r+1) f R)
    (lab : Boundary w f A B C) : M.Solves s R w := by
  let D := Bdry.ofClosed h.cl (by
    simp only [List.length_append]
    have := List.length_pos_iff.mpr a
    have := List.length_pos_iff.mpr b
    have := List.length_pos_iff.mpr c
    omega)
  rw [Fits] at fit
  obtain ⟨x,rank,S,ins,ap,kids⟩ := fit
  let arc := runArc A B
  obtain ⟨T⟩ := route D h (fun v => Over x f (arc v))
  obtain ⟨d,hd,tri,_,d23,d13,X,R₃,Y,R₂,T₀,R₁,LX,L₃,LY,L₂,L₀,L₁,hsf,sp₃,sp₂,sp₁,tf,ch₀,ch₁,ch₂⟩ :=
    labelled_step M.R M.conn M.eul T.zero T.parent T.out h.inv D h.bd h.out M.tri a b c rfl
  have g := legs_cut T (B := D) h d13 d23 hsf sp₃ sp₂ sp₁ tf
  let col := arc ∘ T.stop
  let base : Paint V := fun u => if T.legs d u then ⟨x,rank (col u)⟩ else w u
  have assign (u) (t : T.legs d u) : base u = ⟨x,rank (col u)⟩ := if_pos t
  have new (u) (t : T.legs d u) : (base u).site = x := by rw [assign u t]
  have fix (u) (t : ¬Interior s u) : base u = w u := if_neg (fun m => t (T.inside m))
  have old (u) (t : u ∈ D.verts) : (base u).site = f (arc u) := by
    rw [fix u (D.not_interior M.R h.inv h.bd t)]
    exact lab.site t
  let i := col d.fst
  let j := col d.snd
  let k := col (M.R.face d).snd
  have ⟨ij,jk,ik⟩ : i ≠ j ∧ j ≠ k ∧ i ≠ k := tri
  have inj : Function.Injective ![k,i,j] := by
    intro u v e
    fin_cases u <;> fin_cases v <;> first | rfl | exact (ij e).elim | exact (ij e.symm).elim | exact (jk e).elim | exact (jk e.symm).elim | exact (ik e).elim | exact (ik e.symm).elim
  refine g.glue (Apart.map ap _ inj) fix new (T.vertical tri ins.inj assign) ?_ ?_
  · intro u v hu hv adj
    have m := T.inside hu
    rw [assign u hu]
    exact (ins.link (arc v) (col u) (base v)
      (old v (nbr_on_bdry M.R h.inv h.bd h.cl m adj.symm hv))
      (fun e => T.contact m ⟨v,adj,hv,e⟩)).flip
  have t : T₀ d = 1 := by rw [tf]; simp [ind, mem_orbit, sameFace_refl]
  obtain ⟨z₃,z₂,z₁⟩ := split_sizes hd sp₃ sp₂ sp₁ t
  have tail (l : Fin 3) : ∀ u ∈ ((chordOf T.zero T.parent T.out ((M.R.face ^ (l : ℕ)) d)).map
      fun e => e.fst).tail, (base u).site = x :=
    fun u m => new u (chord_tail_corner M.R T.zero T.parent T.out M.tri l m)
  intro l
  fin_cases l
  · exact child ih (g.inv 0) (h.restrict (g.sub 0)) (show size R₃ ≤ r by omega)
      ch₀ old (tail 0) (kids i j k ij jk ik)
  · exact child ih (g.inv 1) (h.restrict (g.sub 1)) (show size R₁ ≤ r by omega)
      ch₁ old (tail 1) (kids j k i jk ik.symm ij.symm)
  · exact child ih (g.inv 2) (h.restrict (g.sub 2)) (show size R₂ ≤ r by omega)
      ch₂ old (tail 2) (kids k i j ik.symm ij jk.symm)
end Track180.MapData
