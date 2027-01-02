import HananiTutteGenusThree.AuxSpines

set_option linter.unusedTactic false

namespace HananiTutteGenusThree.Grid
set_option linter.unusedSectionVars false

inductive CombVertex
  | center (i : Fin 3)
  | west (j : Fin 7)
  | east (j : Fin 7)
  | x
  | y
  deriving DecidableEq

inductive CombEdge
  | star (s : Fin 12)
  | westSpine (j : Fin 6)
  | eastSpine (j : Fin 6)
  | westAux
  | eastAux
  | westMid
  | eastMid
  deriving DecidableEq

def CombEdge.start : CombEdge→CombVertex
  | .star s => .center (centerOf s)
  | .westSpine j=>.west ⟨j.val,by omega⟩
  | .eastSpine j=>.east ⟨j.val,by omega⟩
  | .westAux | .eastAux=>.x
  | .westMid | .eastMid=>.y

def CombEdge.finish : CombEdge→CombVertex
  | .star s => if s.val%4<2 then .west (leftPortIdx s) else .east (rightPortIdx s)
  | .westSpine j=>.west ⟨j.val+1,by omega⟩
  | .eastSpine j=>.east ⟨j.val+1,by omega⟩
  | .westAux=>.west 0
  | .eastAux=>.east 6
  | .westMid=>.west 3
  | .eastMid=>.east 3

def combCoord (b : Block) : CombVertex→NatCoord
  | .center _=>(0,0)
  | .west j=>westSpine b j.val
  | .east j=>eastSpine b j.val
  | .x=>(500,950)
  | .y=>combMiddle b 3

def combVertex (b : Block) : CombVertex→KVertex
  | .center i=>.inr i
  | v=>.inl (toGrid (combCoord b v))

theorem combCoord_bounds (b : Block) (v : CombVertex) :
    (combCoord b v).1≤1000 ∧ (combCoord b v).2≤1000 := by
  have h := block_bounds b
  cases v <;> simp [combCoord,westSpine,eastSpine,combMiddle] <;> omega

theorem combVertex_injective (b : Block) : Function.Injective (combVertex b) := by
  intro u v h
  have hbound := block_bounds b
  cases u <;> cases v <;> simp only [combVertex,Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,
    CombVertex.center.injEq,CombVertex.west.injEq,CombVertex.east.injEq] at h ⊢
  all_goals
    first
    | assumption
    | contradiction
    | rfl
    | have hc := toGrid_inj_of_bounds (combCoord_bounds b _) (combCoord_bounds b _) h
      have hx := congrArg Prod.fst hc
      have hy := congrArg Prod.snd hc
      simp [combCoord,westSpine,eastSpine,combMiddle] at hx hy <;>
        first | exact Fin.ext (by omega) | omega

namespace KPath

def single {u v : KVertex} (h:Adj u v) : KPath u v where
  length:=1
  point:=fun i=>if i.val=0 then u else v
  inj:=by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp at he ⊢ <;> exact False.elim (adj_ne h (by first | assumption | exact he.symm))
  start:=rfl
  finish:=rfl
  step:=by intro i; fin_cases i; exact h

end KPath

def westMidPath (b : Block) :
    KPath (.inl (toGrid (combMiddle b 3))) (.inl (toGrid (westSpine b 3))) := by
  have hb:=block_bounds b
  let p := fun k=>combMiddle b (3-k)
  let P := liftPath 3 p (by intro k hk; simp [p,combMiddle]; omega)
    (by intro k l hk hl h; have he:=congrArg Prod.fst h; simp [p,combMiddle] at he; omega)
    (by
      intro k hk
      have he:3-(k+1)+1=3-k := by omega
      simpa only [p,he] using adj_symm (middle_adj b (3-(k+1)) (by omega)))
  have hs : p 0=combMiddle b 3 := rfl
  have hf : p 3=westSpine b 3 := (middle_endpoints b).1
  rw [hs,hf] at P
  exact P

def eastMidPath (b : Block) :
    KPath (.inl (toGrid (combMiddle b 3))) (.inl (toGrid (eastSpine b 3))) := by
  have hb:=block_bounds b
  let p := fun k=>combMiddle b (3+k)
  let P := liftPath 4 p (by intro k hk; simp [p,combMiddle]; omega)
    (by intro k l hk hl h; have he:=congrArg Prod.fst h; simp [p,combMiddle] at he; omega)
    (by
      intro k hk
      simpa only [p,add_assoc] using middle_adj b (3+k) (by omega))
  have hs : p 0=combMiddle b 3 := rfl
  have hf : p 4=eastSpine b 3 := (middle_endpoints b).2
  rw [hs,hf] at P
  exact P

/-- Every one of the 28 labelled comb edges has its specified actual simple
path in K. Their mutual disjointness is a separate extraction obligation. -/
def combPaths (b : Block) (e : CombEdge) :
    KPath (combVertex b e.start) (combVertex b e.finish) := by
  cases e with
  | star s =>
    by_cases h:s.val%4<2
    · simpa [CombEdge.start,CombEdge.finish,combVertex,combCoord,h] using
        leftStarPath b (leftPortIdx s) s (leftPort_exact s h)
    · simpa [CombEdge.start,CombEdge.finish,combVertex,combCoord,h] using
        rightStarPath b (rightPortIdx s) s (rightPort_exact s (by omega))
  | westSpine j => exact KPath.single (west_spine_adj b j.val j.isLt)
  | eastSpine j => exact KPath.single (east_spine_adj b j.val j.isLt)
  | westAux=>exact leftAuxToSpine b
  | eastAux=>exact rightAuxToSpine b
  | westMid=>exact westMidPath b
  | eastMid=>exact eastMidPath b

#print axioms combVertex_injective
#print axioms combPaths
end HananiTutteGenusThree.Grid
