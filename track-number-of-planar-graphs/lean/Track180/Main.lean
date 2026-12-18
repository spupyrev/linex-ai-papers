import Track180.Few
import Track180.Paths
import Track180.Lift
import Track180.Reduction

/-!
# Vertical paths and the planar track bound (`thm:main`)

Start the disk recursion at the outer triangle. Extract the paths,
wrap their quotient into 60 tracks and lift to 180 tracks. Restriction
and concatenation extend the result to all finite planar graphs.
-/
namespace Track180
open Q33 Q33.PhaseC SimpleGraph Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V}

namespace MapData
theorem outer (M : MapData G) (n : size (inner M.R M.o) + 2 = M.N) :
    ∃ w : Paint V, Vertical G M.depth (fun _ => True) w ∧
      ∀ {u v}, G.Adj u v → Port.Link M.N (w u) (w v) := by
  let s := inner M.R M.o
  let a := M.o
  let b := M.R.face a
  let c := M.R.face b
  have h : M.Disk s ([a] ++ [b] ++ [c]) :=
    ⟨inner_mem M.R a,by simp [s,inner_apply M.R M.tri],
      outer_closed M.R M.tri a,inner_boundary M.R M.tri a⟩
  have nd : [a.fst,b.fst,c.fst].Nodup := h.cl.2.2.2
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,not_false_eq_true,and_true] at nd
  obtain ⟨⟨ab,ac⟩,bc⟩ := nd
  let color := runArc [a] [b]
  have ca : color a.fst = 0 := by simp [color,runArc]
  have cb : color b.fst = 1 := by simp [color,runArc,Ne.symm ab]
  have cc : color c.fst = 2 := by simp [color,runArc,Ne.symm ac,Ne.symm bc]
  have points (u) (hu : ¬Interior s u) : u = a.fst ∨ u = b.fst ∨ u = c.fst := by
    have t := not_not.mp (mt (interior_inner M.R M.tri M.o u).mpr hu)
    rw [show c.fst = b.snd from face_fst' M.R _,show b.fst = a.snd from face_fst' M.R _]
    exact t
  obtain ⟨f,fit,sep,inj,link⟩ := initial M.N (by omega)
  let old : Paint V := fun u => ⟨f (color u),0⟩
  have lab : Boundary old f [a] [b] [c] :=
    ⟨Arc.single (congrArg f ca),Arc.single (congrArg f cb),Arc.single (congrArg f cc)⟩
  obtain ⟨w,done⟩ := M.solve M.N _ _ _ _ h (by unfold s; omega) (by simp) f _ fit old lab
  have diff {u v} (hu : Interior s u) (hv : ¬ Interior s v) (eq : w u = w v) : False := by
    have t := done.uses u hu
    rw [eq,done.stay v hv] at t
    exact sep (color v) t
  have same {u v} (eq : w u = w v) :
      (Interior s u ∧ Interior s v) ∨ u = v := by
    by_cases hu : Interior s u
    · exact .inl ⟨hu,by_contra fun hv => diff hu hv eq⟩
    by_cases hv : Interior s v
    · exact (diff hv hu eq.symm).elim
    rw [done.stay u hu,done.stay v hv] at eq
    have e : color u = color v := inj (congrArg Port.site eq)
    rcases points u hu with rfl|rfl|rfl <;> rcases points v hv with rfl|rfl|rfl <;>
      simp [ca,cb,cc] at e ⊢
  refine ⟨w,⟨?_,?_⟩,?_⟩
  · intro u v _ _ eq l
    exact (same eq).elim (fun h => done.path.one h.1 h.2 eq l) id
  · intro u v _ _ eq l
    rcases same eq with ⟨a,b⟩|rfl
    · obtain ⟨p,_,adj,pw,d⟩ := done.path.step a b eq l
      exact ⟨p,trivial,adj,pw,d⟩
    · exact (lt_irrefl _ l).elim
  · intro u v e
    by_cases a : Interior s u
    · exact done.edge a e
    by_cases b : Interior s v
    · exact (done.edge b e.symm).flip
    rw [done.stay u a,done.stay v b]
    exact link (color u) (color v)
end MapData

/-- With any designated outer dart, the nonempty vertical paths partition
the vertices and their exact quotient admits a 60-track layout. -/
theorem vertical_quotient (R : Rotation G) (conn : G.Connected)
    (tri : ∀ d, (R.face ^ 3) d = d)
    (eul : G.edgeFinset.card + 2 ≤ Fintype.card V + faceCount R) (o : G.Dart) :
    ∃ P : LayeredPartition G Port, P.layer = G.dist o.fst ∧
      P.VerticalPaths ∧ Nonempty (TrackLayout P.quotient 60) := by
  have card := Fintype.one_lt_card_iff.mpr ⟨o.fst,o.snd,o.adj.ne⟩
  let M : MapData G := ⟨R,conn,eul,tri,dart_at conn card,o,size (inner R o) + 2⟩
  obtain ⟨w,h,edges⟩ := M.outer rfl
  let P : LayeredPartition G Port :=
    ⟨G.dist o.fst,w,layer_adj conn o.fst,fun eq => h.one trivial trivial eq⟩
  exact ⟨P,rfl,Vertical.paths P h,⟨quotientLayout P edges⟩⟩

theorem triangulated : TriangulatedBound 180 := by
  intro V _ G R conn tri eul card
  obtain ⟨v⟩ := conn.nonempty
  obtain ⟨o,_⟩ := dart_at conn (by omega) v
  obtain ⟨P,_,_,⟨L⟩⟩ := vertical_quotient R conn tri eul o
  exact ⟨P.lift L⟩

/-- Every finite simple planar graph admits a layout on at most 180 tracks. -/
theorem planar_tracks : PlanarBound 180 :=
  planar_of_triangulated (by decide) triangulated

end Track180
