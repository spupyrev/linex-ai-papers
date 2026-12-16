import Five.Expansion
import Five.ChainBound

/-! ## The two rooted ternary trees (lines 616–622, 650–660 and 691–696) -/
namespace Five.Tree

/-- Lines 617–618. The root bit selects u (false) or v (true). The
three children are indexed by the logical corner replaced. -/
inductive Face where
  | root (c : Bool)
  | child (f : Face) (j : Fin 3)
  deriving DecidableEq

inductive Vertex where
  | base (b : Bool)
  | head (f : Face)
  deriving DecidableEq

abbrev All := Bool ⊕ Vertex
abbrev s := Vertex.base false
abbrev t := Vertex.base true

def depth : Face → ℕ
  | .root _ => 0
  | .child f _ => depth f + 1

def birth : Vertex → ℕ
  | .base _ => 0
  | .head f => depth f + 1

/-- Lines 617–618. Every surviving slot is unchanged except the one
replaced by the head. Root slots are s, t and the shared vertex. -/
def corner : Face → Fin 3 → All
  | .root c, j => if j = 0 then .inr s else if j = 1 then .inr t else .inl c
  | .child f k, j => if j = k then .inr (.head f) else corner f j

theorem earlier {f : Face} {i v} (h : corner f i = .inr v) :
    birth v < birth (.head f) := by
  induction f with
  | root c => simp only [corner] at h; split at h <;> [skip; split at h] <;> cases h <;> simp [birth,depth,s,t]
  | child f k ih =>
    rw [corner] at h
    split at h
    · cases h; exact Nat.lt_succ_self _
    exact (ih h).trans (Nat.lt_succ_self _)

/-- Lines 616–622. Include both shared vertices here. The only
other edges are st and the three incident edges at each new head. -/
inductive Link : All → All → Prop
  | poles : Link (.inl false) (.inl true)
  | base (c b) : Link (.inl c) (.inr (.base b))
  | st : Link (.inr s) (.inr t)
  | stack (f i) : Link (corner f i) (.inr (.head f))

def full := SimpleGraph.fromRel Link
def induced {V W : Type} (G : SimpleGraph W) (f : V → W) : SimpleGraph V where
  Adj a b := G.Adj (f a) (f b)
  symm := fun _ _ e => e.symm
  loopless := fun _ e => e.ne rfl

def graph := induced full (Sum.inr : Vertex → All)

theorem link {x y} (l : Link x y) : full.Adj x y := by
  refine ⟨?_,.inl l⟩
  cases l with
  | stack f i => exact fun h => (lt_irrefl _) (earlier h)
  | _ => simp [s,t]

/-- Lines 650, 694–695. Neither shared vertex belongs to the expansion.
Their slots become none and supply no head adjacency. -/
def drop : All → Option Vertex
  | .inl _ => none
  | .inr v => some v

theorem deleted {f : Face} {i c} (h : corner f i = .inl c) :
    drop (corner f i) = none := by rw [h]; rfl

theorem retained {x v} (h : drop x = some v) : x = .inr v := by
  cases x <;> cases h; rfl

def Covered (a b : Vertex) :=
  ∃ f i j, drop (corner f i) = some a ∧ drop (corner f j) = some b

theorem coverLink {a b} (l : Link (.inr a) (.inr b)) : Covered a b := by
  generalize ha : (Sum.inr a : All) = x at l
  generalize hb : (Sum.inr b : All) = y at l
  cases l with
  | poles | base => cases ha
  | st =>
    cases ha; cases hb
    exact ⟨.root false,0,1,rfl,rfl⟩
  | stack f i =>
    cases hb
    have other : ∀ j : Fin 3, ∃ k, j ≠ k := by decide
    obtain ⟨k,u⟩ := other i
    exact ⟨.child f k,i,k,by rw [corner,if_neg u,← ha]; rfl,by simp [corner,drop]⟩

/-- Lines 691–704. The infinite geometry discharges every forest field. -/
def forest : Forest graph where
  Face := Face
  corner f i := drop (corner f i)
  head := Vertex.head
  child := Face.child
  birth := birth
  head_inj := fun _ _ => Vertex.head.inj
  child_inj := by rintro ⟨f,i⟩ ⟨g,j⟩ h; exact Prod.ext (Face.child.inj h).1 (Face.child.inj h).2
  replace := by intro f k j; rw [corner]; split <;> rfl
  older h := earlier (retained h)
  touch := by
    intro f i x e
    change full.Adj (.inr x) (.inr (.head f))
    rw [← retained e]
    exact link (.stack f i)
  covers := by
    intro x y e
    rcases e.2 with l|l
    · exact coverLink l
    obtain ⟨f,i,j,p,q⟩ := coverLink l
    exact ⟨f,j,i,q,p⟩
  seed := ⟨s,t,link .st⟩

end Five.Tree

/-! ## Finite rounds and connectivity of H_d (lines 616–622, 650–655) -/
namespace Five.Tree

theorem faces (d) : {f | depth f < d}.Finite := by
  induction d with
  | zero => simp
  | succ d ih =>
    have p := (ih.prod (Set.finite_univ (α := Fin 3))).image (fun t => Face.child t.1 t.2)
    apply ((Set.finite_range Face.root).union p).subset
    rintro (c|⟨f,k⟩) l
    · exact .inl ⟨c,rfl⟩
    exact .inr ⟨(f,k),⟨Nat.lt_of_succ_lt_succ l,trivial⟩,rfl⟩

theorem vertices (d) : {v | birth v ≤ d}.Finite := by
  apply ((Set.finite_range Vertex.base).union ((faces d).image Vertex.head)).subset
  rintro (b|f) l
  · exact .inl ⟨b,rfl⟩
  exact .inr ⟨f,l,rfl⟩

/-- Line 650. V_d consists of the base pair and all heads from d rounds. -/
abbrev V (d : ℕ) := {v : Vertex // birth v ≤ d}
noncomputable instance finiteV (d) : Fintype (V d) := (vertices d).fintype
abbrev W (d : ℕ) := Bool ⊕ V d

variable {d : ℕ}

def val : W d → All
  | .inl c => .inl c
  | .inr v => .inr v.val

theorem val_inj : Function.Injective (@val d) := by
  rintro (c|v) (b|w) <;> simp [val,Subtype.val_inj]

/-- Lines 618–621. H_d has two shared vertices. The graph J_d left
after their removal is the finite restriction of the expansion graph. -/
def H (d) := induced full (@val d)
def J (d) := induced graph (Subtype.val : V d → Vertex)
def shared (d) : Set (W d) := Set.range Sum.inl

theorem priv (v : V d) : Sum.inr v ∉ shared d := by simp [shared]

def base (d : ℕ) (b : Bool) : V d := ⟨.base b,Nat.zero_le _⟩
def head (f : Face) (l : depth f < d) : V d := ⟨.head f,l⟩

theorem st : (J d).Adj (base d false) (base d true) := link .st

/-- Lines 620–622. Every head has a path to s without using either pole. -/
theorem reach (P : V d → Prop) (step : ∀ x y, (J d).Adj x y → P x → P y)
    (s0 : P (base d false)) (x) : P x := by
  have all (f) (l : depth f < d) : P (head f l) := by
    induction f with
    | root c =>
      exact step _ _ (show (J d).Adj (base d false) (head (.root c) l) from
        link (.stack (.root c) 0)) s0
    | child f k ih =>
      have p := ih (Nat.lt_of_succ_lt l)
      apply step _ _ _ p
      have e := link (.stack (.child f k) k)
      rw [corner,if_pos rfl] at e
      exact e
  obtain ⟨v,l⟩ := x
  cases v with
  | base b => cases b; exact s0; exact step _ _ st s0
  | head f => exact all f l

theorem connectedPrivate : ConnectedOn (H d) (shared d)ᶜ := by
  intro P step x hx px y hy
  have a (u v : V d) (e : (J d).Adj u v) : P (.inr u) → P (.inr v) :=
    step _ (priv u) _ (priv v) e
  have b (u v : V d) (e : (J d).Adj u v) : ¬ P (.inr u) → ¬ P (.inr v) :=
    fun n p => n (a v u e.symm p)
  cases x with
  | inl c => exact (hx ⟨c,rfl⟩).elim
  | inr u =>
    have s0 : P (.inr (base d false)) := Classical.byContradiction
      (fun n => reach (fun v => ¬ P (.inr v)) b n u px)
    cases y with
    | inl c => exact (hy ⟨c,rfl⟩).elim
    | inr v => exact reach (fun v => P (.inr v)) a s0 v

theorem connected : ConnectedOn (H d) Set.univ := by
  intro P step x _ px y _
  have a (u v) (e : (H d).Adj u v) := step u trivial v trivial e
  have pole (c) : (H d).Adj (.inl c) (.inr (base d false)) := link (.base c false)
  have s0 : P (.inr (base d false)) := by
    cases x with
    | inl c => exact a _ _ (pole c) px
    | inr v => exact connectedPrivate P (fun u _ w _ => a u w) _ (priv v) px _ (priv _)
  cases y with
  | inl c => exact a _ _ (pole c).symm s0
  | inr v => exact connectedPrivate P (fun u _ w _ => a u w) _ (priv _) s0 _ (priv v)
end Five.Tree

/-! ## Physical slots in `QueueProof.Stacking` (lines 616–621) -/
namespace Five.Tree
open QueueProof.Stacking
variable {m d : ℕ}

/-- Lines 616–618. Private vertices are tagged by their copy number. -/
abbrev Node (m d : ℕ) := Fin m × V d
abbrev point (i : Fin m) (d : ℕ) (b : Bool) : Node m d := (i,base d b)
def pole (c : Bool) : Fin 3 := if c then 1 else 0
def rootSlot (c : Bool) : Fin 3 := if c then 0 else 1

def atCopy (i : Fin m) : W d → Corner (Node m d)
  | .inl c => .inl (pole c)
  | .inr v => .inr (i,v)

/-- Lines 618–621. Distinct private images even with equal vertex names. -/
theorem copy_eq (i j : Fin m) (x y : W d) :
    atCopy i x = atCopy j y ↔ x = y ∧ (i = j ∨ x ∈ shared d) := by
  have p : Function.Injective pole := by unfold Function.Injective; decide
  cases x <;> cases y <;> simp [atCopy,shared,p.eq_iff,and_comm]

/-- Lines 616–621. `Face.child` reorders the two retained corners. This permutation
sends their old indices and the replaced slot to their new indices. -/
def move (i : Fin 3) : Fin 3 → Fin 3 :=
  if i = 0 then Fin.cons 1 (Fin.cons 2 (fun _ => 0)) else if i = 1 then Fin.cons 2 (Fin.cons 1 (fun _ => 0)) else id

theorem move_inj (i) : Function.Injective (move i) := by
  fin_cases i <;> unfold Function.Injective <;> decide

def index : Face → Fin 3 → Fin 3
  | .root _ => id
  | .child f k => move (index f k) ∘ index f

theorem index_inj (f) : Function.Injective (index f) := by
  induction f with
  | root => exact Function.injective_id
  | child _ _ ih => exact (move_inj _).comp ih

def readAt {α : Type} (f : QueueProof.Stacking.Face α) (i : Fin 3) :=
  if i = 0 then f.a else if i = 1 then f.b else f.c

theorem hasAt {α : Type} (f : QueueProof.Stacking.Face α) (i) : f.has (readAt f i) := by
  unfold readAt
  split
  · exact .inl rfl
  split
  · exact .inr (.inl rfl)
  exact .inr (.inr rfl)

/-- Lines 616–621. The local table has only three slots and three choices of child. -/
theorem childSlot {α : Type} (f : QueueProof.Stacking.Face α) (v : α) (i j : Fin 3) :
    readAt (f.child v i) (move i j) = if j = i then .inr v else readAt f j := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Lines 617–618. Face above s is uvs. Its two sides after stacking t
are stv and stu in the physical slot convention. -/
def side (i : Fin m) : (f : Face) → depth f < d → QueueProof.Stacking.Face (Node m d)
  | .root c, _ => ⟨.inr (point i d false),.inr (point i d true),.inl (pole c)⟩
  | .child f k, l =>
    (side i f (Nat.lt_of_succ_lt l)).child (i,head f (Nat.lt_of_succ_lt l)) (index f k)

/-- Lines 616–621. The default outside the depth cutoff is never read in a valid face. -/
def imageAt (i : Fin m) : All → Corner (Node m d)
  | .inl c => .inl (pole c)
  | .inr v => if l : birth v ≤ d then .inr (i,⟨v,l⟩) else .inl 2

theorem image_val (i : Fin m) (x : W d) : imageAt i (val x) = atCopy i x := by
  rcases x with c|⟨v,l⟩
  · rfl
  simp [val,imageAt,l,atCopy]

theorem slot_eq (i : Fin m) (f) (l : depth f < d) (j) :
    readAt (side i f l) (index f j) = imageAt i (corner f j) := by
  induction f with
  | root c =>
    fin_cases j
    · simp [readAt,side,index,corner,s,imageAt,birth,point,base]
    · simp [readAt,side,index,corner,t,imageAt,birth,point,base]
    rfl
  | child f k ih =>
    simp only [side,index,Function.comp_apply,childSlot,(index_inj f).eq_iff,corner]
    split
    · have h : birth (.head f) ≤ d := Nat.lt_of_succ_lt l
      simp [imageAt,h,head]
    exact ih _

end Five.Tree

/-! ## Stacking all copies (lines 616–621) -/
namespace Five.Tree
open QueueProof.Stacking
variable {m d : ℕ}

def previous (i : Fin m) (_h : i.val ≠ 0) : Fin m := ⟨i.val-1,by omega⟩

def faceAt : Node m d → QueueProof.Stacking.Face (Node m d)
  | (i,⟨.base false,_⟩) => if h : i.val = 0 then initial else
      ⟨.inl 0,.inl 1,.inr (point (previous i h) d true)⟩
  | (i,⟨.base true,_⟩) => ⟨.inl 0,.inl 1,.inr (point i d false)⟩
  | (i,⟨.head f,l⟩) => side i f l

/-- Lines 616–618. Use slot 2 for the next vertex adjacent to u and v.
The other slots of each t are reserved for the two expanding roots. -/
def slot : Node m d → Slot (Node m d)
  | (i,⟨.base false,_⟩) => if h : i.val = 0 then none else some (point (previous i h) d true,2)
  | (i,⟨.base true,_⟩) => some (point i d false,2)
  | (i,⟨.head (.root c),_⟩) => some (point i d true,rootSlot c)
  | (i,⟨.head (.child f k),l⟩) => some ((i,head f (Nat.lt_of_succ_lt l)),index f k)

/-- Lines 616–618. All 2m base vertices precede the first round. -/
def time : Node m d → ℕ
  | (i,⟨.base false,_⟩) => 2*i.val
  | (i,⟨.base true,_⟩) => 2*i.val+1
  | (_,⟨.head f,_⟩) => 2*m+depth f

/-- Lines 616–621. Decode an occupied slot without its depth proofs. -/
noncomputable def decode : Slot (Node m d) → ℕ × Vertex
  | none => (0,s)
  | some ((i,⟨.base false,_⟩),_) => (i.val,t)
  | some ((i,⟨.base true,_⟩),k) =>
    if k = 2 then (i.val+1,s) else (i.val,.head (.root (decide (k = 0))))
  | some ((i,⟨.head f,_⟩),k) => (i.val,.head (.child f (Function.invFun (index f) k)))

theorem recover (v : Node m d) : decode (slot v) = (v.1.val,v.2.val) := by
  rcases v with ⟨i,⟨(_|f),l⟩⟩
  · rename_i b
    cases b
    · rw [slot]
      split
      · simp_all [decode,s]
      · simp [decode,previous,point,base,s]; omega
    rfl
  cases f with
  | root c => cases c <;> rfl
  | child f k =>
    simp [slot,head,decode,Function.leftInverse_invFun (index_inj f) k]

theorem unique : Function.Injective (@slot m d) := by
  intro v u e
  have p := (recover v).symm.trans ((congrArg decode e).trans (recover u))
  exact Prod.ext (Fin.ext (Prod.mk.inj p).1) (Subtype.ext (Prod.mk.inj p).2)

theorem prior (v u : Node m d) (k) (e : slot v = some (u,k)) : time u < time v := by
  rcases v with ⟨i,⟨b|f,l⟩⟩
  · cases b
    · rw [slot] at e
      split at e
      · contradiction
      cases e
      simp [point,base,time,previous]
      omega
    rw [slot] at e
    cases e; exact Nat.lt_succ_self _
  cases f with
  | root c =>
    rw [slot] at e
    cases e
    simp [point,base,time,depth]
    omega
  | child f j =>
    rw [slot] at e
    cases e
    simp [head,time,depth]

theorem fits (v : Node m d) : faceAt v = corners faceAt (slot v) := by
  rcases v with ⟨i,⟨b|f,l⟩⟩
  · cases b
    · rw [slot,faceAt]; split <;> rfl
    change _ = (faceAt (point i d false)).child (point i d false) 2
    simp only [point,base,faceAt]
    split <;> rfl
  cases f with
  | root c => cases c <;> rfl
  | child f k => rfl

/-- Lines 616–621. `Stacking.build` certifies the complete
stacked triangulation before any deletions. -/
theorem stacked (m d) : Stacked (QueueProof.Stacking.graph (@faceAt m d)) :=
  build faceAt slot time unique prior fits

end Five.Tree

/-! ## Realizing H_d inside a stacked triangulation (lines 616–622, 652–655) -/
namespace Five.Tree
open QueueProof.Stacking
variable {m d : ℕ}

abbrev ambient (m d : ℕ) := QueueProof.Stacking.graph (@faceAt m d)

theorem sideJoin (i : Fin m) (x y : W d) (l : Link (val x) (val y)) :
    joins faceAt (atCopy i y) (atCopy i x) := by
  rw [← image_val,← image_val]
  have hy : ∀ v, val y = .inr v → birth v ≤ d := by
    rcases y with _|⟨v,h⟩
    · intro _ e; cases e
    intro w e
    cases Sum.inr.inj e
    exact h
  generalize hx : val x = a at l
  generalize hz : val y = b at l
  cases l with
  | poles => trivial
  | base c b =>
    have hb : birth (.base b) ≤ d := Nat.zero_le _
    simp only [imageAt,dif_pos hb,joins]
    cases b
    · rw [faceAt]; split <;> cases c <;> simp [Face.has,initial,pole]
    rw [faceAt]
    cases c <;> simp [Face.has,pole]
  | st =>
    have hs : birth s ≤ d := Nat.zero_le _
    have ht : birth t ≤ d := Nat.zero_le _
    simp only [imageAt,dif_pos hs,dif_pos ht,joins]
    exact .inr (.inr rfl)
  | stack f j =>
    have e := hy _ hz
    rw [imageAt,dif_pos e]
    change (side i f e).has (imageAt i (corner f j))
    rw [← slot_eq i f e j]
    exact hasAt _ _

theorem transfer (i : Fin m) {x y : W d} (e : (H d).Adj x y) :
    (ambient m d).Adj (atCopy i x) (atCopy i y) := by
  have ne : x ≠ y := e.ne
  exact ⟨fun h => ne ((copy_eq i i x y).mp h).1,
    e.2.elim (fun h => .inr (sideJoin i x y h)) (fun h => .inl (sideJoin i y x h))⟩

/-- Lines 618–621. Forget z₀ and the extra edges joining adjacent
copies. Equality and edge preservation suffice for chainBound. -/
def copies (m d) : Copies (H d) (ambient m d) (shared d) m :=
  ⟨atCopy,copy_eq,transfer⟩

/-- Lines 652–655. AllFour is the temporary contradiction hypothesis.
The base graph and its private part are both connected. -/
theorem grouped (all : AllFour) (d : ℕ) : Nonempty (Grouped (H d) (shared d) 4) := by
  let m := Copies.needed (W d) 4
  obtain ⟨L⟩ := all (Node m d) (ambient m d) (stacked m d)
  letI := L.ord
  obtain ⟨_,D,_⟩ := chainBound (S := shared d) (by decide : 2 ≤ 4) connected
    ⟨.inl false,false,rfl⟩ connectedPrivate (copies m d) (layoutBound L)
  exact ⟨D⟩

end Five.Tree

/-! ## Checking the exact deletions, lines 618–621 -/
namespace Five.Tree
open QueueProof.Stacking
variable {m d : ℕ}
abbrev End (m d : ℕ) := Corner (Node m d)

/-- Lines 618–621. A joining edge is directed here from the next s
to the t in the preceding copy. -/
def bridge (a b : End m d) :=
  ∃ (i : Fin m) (h : i.val ≠ 0), a = .inr (point i d false) ∧
    b = .inr (point (previous i h) d true)

def kept (a b : End m d) := ∃ (i : Fin m) (u v : W d),
  a = atCopy i u ∧ b = atCopy i v ∧ (H d).Adj u v

theorem kept.symm {a b : End m d} (h : kept a b) : kept b a := by
  obtain ⟨i,u,v,l,r,e⟩ := h
  exact ⟨i,v,u,r,l,e.symm⟩

theorem notBridge (i : Fin m) (u v : W d) : ¬ bridge (atCopy i u) (atCopy i v) := by
  rintro ⟨j,h,x,y⟩
  cases u <;> cases v <;> simp [point,atCopy] at x y
  have z : j = previous j h := x.1.symm.trans y.1
  have p := congrArg Fin.val z
  simp [previous] at p
  omega

theorem realizedCorner {f} (l : depth f < d) (j) : ∃ v : W d, val v = corner f j := by
  cases h : corner f j with
  | inl c => exact ⟨.inl c,rfl⟩
  | inr x => exact ⟨.inr ⟨x,(earlier h).le.trans l⟩,rfl⟩

theorem keptHead (i : Fin m) (f) (l : depth f < d) {b}
    (h : (side i f l).has b) : kept (.inr (i,head f l)) b := by
  have r : ∃ k, readAt (side i f l) k = b := by
    rcases h with h|h|h
    · exact ⟨0,h.symm⟩
    · exact ⟨1,h.symm⟩
    exact ⟨2,h.symm⟩
  obtain ⟨k,rfl⟩ := r
  obtain ⟨j,rfl⟩ := Finite.surjective_of_injective (index_inj f) k
  obtain ⟨v,t⟩ := realizedCorner l j
  refine ⟨i,.inr (head f l),v,rfl,?_,?_⟩
  · rw [slot_eq,← t,image_val]
  change full.Adj (.inr (.head f)) (val v)
  rw [t]
  exact (link (.stack f j)).symm

theorem keptBase (i : Fin m) (c b : Bool) :
    kept (.inr (point i d b)) (.inl (pole c)) :=
  ⟨i,.inr (base _ b),.inl c,rfl,rfl,(link (.base c b)).symm⟩

theorem classify (i : Fin m) (v : V d) {b} (h : (faceAt (i,v)).has b)
    (old : b ≠ .inl 2) (n : ¬ bridge (.inr (i,v)) b) : kept (.inr (i,v)) b := by
  rcases v with ⟨u|f,l⟩
  · cases u
    · rw [faceAt] at h
      split at h
      · rcases h with rfl|rfl|e
        · exact keptBase i false _
        · exact keptBase i true _
        exact (old e).elim
      · rename_i p
        rcases h with rfl|rfl|e
        · exact keptBase i false _
        · exact keptBase i true _
        exact (n ⟨i,p,rfl,e⟩).elim
    rw [faceAt] at h
    rcases h with rfl|rfl|rfl
    · exact keptBase i false _
    · exact keptBase i true _
    exact ⟨i,.inr (base _ true),.inr (base _ false),rfl,rfl,(link .st).symm⟩
  exact keptHead i f l h

theorem keptOfJoin (pos : 0 < m) {a b : End m d} (h : joins faceAt a b)
    (ne : a ≠ b) (x : a ≠ .inl 2) (y : b ≠ .inl 2) (n : ¬ bridge a b) : kept a b := by
  rcases a with j|⟨i,v⟩
  · cases b with
    | inr => contradiction
    | inl k =>
      have other : (j = 0 ∧ k = 1) ∨ (j = 1 ∧ k = 0) := by
        have p : j ≠ 2 := fun t => x (congrArg _ t)
        have q : k ≠ 2 := fun t => y (congrArg _ t)
        have r : j ≠ k := fun t => ne (congrArg _ t)
        omega
      have uv : kept (m := m) (d := d) (.inl 0) (.inl 1) :=
        ⟨⟨0,pos⟩,.inl false,.inl true,rfl,rfl,link .poles⟩
      rcases other with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact uv
      exact uv.symm
  exact classify i v h y n

/-- Lines 618–621. An edge remains after exactly the specified deletions
if and only if it belongs to one of the copies of H_d. -/
theorem afterDeletion (pos : 0 < m) (a b : End m d) :
    kept a b ↔ (ambient m d).Adj a b ∧ a ≠ .inl 2 ∧ b ≠ .inl 2 ∧ ¬ bridge a b ∧ ¬ bridge b a := by
  constructor
  · rintro ⟨i,u,v,rfl,rfl,e⟩
    have old (w : W d) : atCopy i w ≠ .inl 2 := by
      rcases w with c|w
      · cases c <;> simp [atCopy,pole]
      simp [atCopy]
    exact ⟨transfer i e,old _,old _,notBridge _ _ _,notBridge _ _ _⟩
  rintro ⟨e,x,y,n,r⟩
  exact e.2.elim (fun h => keptOfJoin pos h e.ne x y n)
    (fun h => (keptOfJoin pos h e.ne.symm y x r).symm)
end Five.Tree
