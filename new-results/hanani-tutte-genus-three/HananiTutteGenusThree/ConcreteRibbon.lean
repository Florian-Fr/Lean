import HananiTutteGenusThree.RibbonRealization
import HananiTutteGenusThree.PlanarizationRibbonChecks

namespace HananiTutteGenusThree.Planarization

open HananiTutteGenusThree.Ribbon
open TopComb.TriangulatedSurfaces

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

abbrev D := Fin 1228
abbrev V := Fin 306
abbrev E := Fin 614
abbrev F := Fin 306

def vertexMap (d : D) : V := ⟨tail d.val,(dartProps d.val d.isLt).1⟩
def revMap (d : D) : D := ⟨rev d.val,(dartProps d.val d.isLt).2.1⟩
def nextMap (d : D) : D := ⟨nextDart d.val,(dartProps d.val d.isLt).2.2.1⟩
def prevMap (d : D) : D := ⟨prevDart d.val,(dartProps d.val d.isLt).2.2.2.1⟩
def edgeMap (d : D) : E := ⟨d.val/2,by omega⟩
def faceMap (d : D) : F := ⟨ng faceOf d.val,(dartProps d.val d.isLt).2.2.2.2.2.2.2.2.2.1⟩

def nextPerm : Equiv.Perm D where
  toFun := nextMap
  invFun := prevMap
  left_inv d := Fin.ext (dartProps d.val d.isLt).2.2.2.2.2.1
  right_inv d := Fin.ext (dartProps d.val d.isLt).2.2.2.2.1

def revPerm : Equiv.Perm D where
  toFun := revMap
  invFun := revMap
  left_inv d := Fin.ext (dartProps d.val d.isLt).2.2.2.2.2.2.1
  right_inv d := Fin.ext (dartProps d.val d.isLt).2.2.2.2.2.2.1

theorem edge_fibre (d a : D) :
    edgeMap a = edgeMap d ↔ a=d ∨ a=revMap d := by
  simp only [Fin.ext_iff,edgeMap,revMap,rev]
  by_cases h : d.val%2=0 <;> simp [h] <;> omega

theorem edge_onto : Function.Surjective edgeMap := by
  intro a
  exact ⟨⟨2*a.val,by omega⟩,Fin.ext (by change (2*a.val)/2=a.val; omega)⟩

def vertexCoordinates (v : V) : CycleCoordinates nextPerm vertexMap v := by
  let r := row rotations v.val
  let n := r.length-2
  have h := vertexRowProps v.val v.isLt
  have hn : n+2=r.length := by dsimp [n,r]; omega
  let pos (i : Fin (n+2)) : D := ⟨lg r i.val,(h.2 _ (by change i.val < r.length; have := i.isLt; omega)).1⟩
  refine {n:=n,pos:=pos,inj:=?_,cover:=?_,succ:=?_}
  · intro i j heq
    have h1 := (h.2 i.val (by change i.val < r.length; have := i.isLt; omega)).2.2.1
    have h2 := (h.2 j.val (by change j.val < r.length; have := j.isLt; omega)).2.2.1
    apply Fin.ext
    calc
      i.val = rotPos (pos i).val := h1.symm
      _ = rotPos (pos j).val := congrArg (fun d : D => rotPos d.val) heq
      _ = j.val := h2
  · intro d
    constructor
    · intro hv
      have hv' : tail d.val=v.val := congrArg Fin.val hv
      have hh := dartProps d.val d.isLt
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hpos,hinv,_,_⟩ := hh
      let i : Fin (n+2) := ⟨rotPos d.val,by rw [hn]; dsimp [r]; rwa [← hv']⟩
      refine ⟨i,Fin.ext ?_⟩
      change lg r (rotPos d.val)=d.val
      simpa [r,hv'] using hinv
    · rintro ⟨i,rfl⟩
      exact Fin.ext (h.2 _ (by change i.val < r.length; have := i.isLt; omega)).2.1
  · intro i
    apply Fin.ext
    change nextDart (lg r i.val) = lg r (i+1).val
    have hh := (h.2 i.val (by change i.val < r.length; have := i.isLt; omega)).2.2.2
    change nextDart (lg r i.val) = lg r ((i.val+1)%r.length) at hh
    rw [hh,Fin.val_add,Fin.val_one]
    exact congrArg (fun k => lg r ((i.val+1)%k)) hn.symm

def faceCoordinates (f : F) : CycleCoordinates (revPerm.trans nextPerm) faceMap f := by
  let r := row faces f.val
  let n := r.length-2
  have h := faceRowProps f.val f.isLt
  have hn : n+2=r.length := by dsimp [n,r]; omega
  let pos (i : Fin (n+2)) : D := ⟨lg r i.val,(h.2 _ (by change i.val < r.length; have := i.isLt; omega)).1⟩
  refine {n:=n,pos:=pos,inj:=?_,cover:=?_,succ:=?_}
  · intro i j heq
    have h1 := (h.2 i.val (by change i.val < r.length; have := i.isLt; omega)).2.2.1
    have h2 := (h.2 j.val (by change j.val < r.length; have := j.isLt; omega)).2.2.1
    apply Fin.ext
    calc
      i.val = ng facePos (pos i).val := h1.symm
      _ = ng facePos (pos j).val := congrArg (fun d : D => ng facePos d.val) heq
      _ = j.val := h2
  · intro d
    constructor
    · intro hf
      have hf' : ng faceOf d.val=f.val := congrArg Fin.val hf
      have hh := dartProps d.val d.isLt
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hpos,hinv⟩ := hh
      let i : Fin (n+2) := ⟨ng facePos d.val,by rw [hn]; dsimp [r]; rwa [← hf']⟩
      refine ⟨i,Fin.ext ?_⟩
      change lg r (ng facePos d.val)=d.val
      simpa [r,hf'] using hinv
    · rintro ⟨i,rfl⟩
      exact Fin.ext (h.2 _ (by change i.val < r.length; have := i.isLt; omega)).2.1
  · intro i
    apply Fin.ext
    change faceNext (lg r i.val) = lg r (i+1).val
    have hh := (h.2 i.val (by change i.val < r.length; have := i.isLt; omega)).2.2.2
    change faceNext (lg r i.val) = lg r ((i.val+1)%r.length) at hh
    rw [hh,Fin.val_add,Fin.val_one]
    exact congrArg (fun k => lg r ((i.val+1)%k)) hn.symm

/-- The actual finite rotation system represented by the independently-even planarization. -/
def concreteRibbon : RibbonData D V E F where
  next := nextPerm
  rev := revPerm
  vertex := vertexMap
  edge := edgeMap
  face := faceMap
  rev_rev := fun d => revPerm.left_inv d
  vertex_next := fun d => Fin.ext (dartProps d.val d.isLt).2.2.2.2.2.2.2.1
  vertex_rev_ne := fun d h => (dartProps d.val d.isLt).2.2.2.2.2.2.2.2.1 (congrArg Fin.val h)
  edge_fibre := edge_fibre
  edge_surj := edge_onto
  face_next_rev := fun d => Fin.ext (dartProps d.val d.isLt).2.2.2.2.2.2.2.2.2.2.1
  vertex_cycle := vertexCoordinates
  face_cycle := faceCoordinates

def Adj (a b : V) : Prop :=
  ∃ d : D, vertexMap d=a ∧ vertexMap (revMap d)=b

theorem Adj_symm (a b : V) (h : Adj a b) : Adj b a := by
  obtain ⟨d,ha,hb⟩ := h
  have hh : revMap (revMap d) = d := concreteRibbon.rev_rev d
  exact ⟨revMap d,hb,by simpa only [hh] using ha⟩

theorem reach_root (x : V) : Relation.ReflTransGen Adj x 0 := by
  have h : ∀ n : Nat, ∀ v : V, ng distanceToRoot v.val=n →
      Relation.ReflTransGen Adj v 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v hn
      rcases parentProps v.val v.isLt with hzero|⟨hd,ht,hlt⟩
      · have hz : v=0 := Fin.ext hzero
        subst v
        exact .refl
      · let d : D := ⟨ng parentDart v.val,hd⟩
        let w := vertexMap (revMap d)
        have hw : ng distanceToRoot w.val < n := by
          change ng distanceToRoot (head (ng parentDart v.val)) < n
          omega
        have hstep : Adj v w := ⟨d,Fin.ext ht,rfl⟩
        exact (Relation.ReflTransGen.single hstep).trans (ih _ hw w rfl)
  exact h _ x rfl

theorem concrete_connected (x y : V) :
    Relation.ReflTransGen (fun a b => ∃ d, concreteRibbon.vertex d=a ∧
      concreteRibbon.vertex (concreteRibbon.rev d)=b) x y := by
  have hs : Std.Symm Adj := ⟨Adj_symm⟩
  exact (reach_root x).trans (Std.Symm.symm _ _ (reach_root y))

theorem concrete_euler : concreteRibbon.surface.eulerChar = -2 := by
  rw [concreteRibbon.eulerChar_ribbon]
  norm_num

/-- The verified planarization lives in a genuine oriented genus-two surface, not just a rank
certificate. Its prescribed subdivided graph embeds in that surface. -/
theorem planarization_surface :
    Nonempty (TopComb.Nerve.Poly concreteRibbon.surface ≃ₜ WordSpace (SurfaceType.orientable 2).word) ∧
      Topology.IsClosedEmbedding concreteRibbon.graphInclusion := by
  exact ⟨concreteRibbon.nonempty_homeomorph_orientable_surface concrete_connected 2 (by simpa using concrete_euler),
    concreteRibbon.graphInclusion_closedEmbedding⟩

#print axioms concreteRibbon
#print axioms concrete_connected
#print axioms concrete_euler
#print axioms planarization_surface

end HananiTutteGenusThree.Planarization
