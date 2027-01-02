import HananiTutteGenusThree.GridActualPaths
import HananiTutteGenusThree.GridOrientationAll

set_option linter.unreachableTactic false

set_option linter.unusedTactic false

namespace HananiTutteGenusThree.Grid
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

def blockX (b : Block) : Nat := 110+9*b.1.val
def blockY (b : Block) : Nat := 110+9*b.2.val
def westSpine (b : Block) (j : Nat) : NatCoord := (blockX b+1,blockY b+1+j)
def eastSpine (b : Block) (j : Nat) : NatCoord := (blockX b+8,blockY b+1+j)
def westBoundary (b : Block) (j : Nat) : NatCoord := (blockX b,blockY b+1+j)
def eastBoundary (b : Block) (j : Nat) : NatCoord := (blockX b+9,blockY b+1+j)
def combMiddle (b : Block) (i : Nat) : NatCoord := (blockX b+1+i,blockY b+4)

theorem block_bounds (b : Block) :
    110≤blockX b ∧ blockX b+9≤890 ∧ 110≤blockY b ∧ blockY b+9≤890 := by
  simp [blockX,blockY]; omega

theorem west_spoke_adj (b : Block) (j : Fin 7) :
    Adj (.inl (toGrid (westBoundary b j.val))) (.inl (toGrid (westSpine b j.val))) := by
  have h := block_bounds b
  apply horizontalAdj <;> simp [westBoundary,westSpine] <;> omega

theorem east_spoke_adj (b : Block) (j : Fin 7) :
    Adj (.inl (toGrid (eastSpine b j.val))) (.inl (toGrid (eastBoundary b j.val))) := by
  have h := block_bounds b
  apply horizontalAdj <;> simp [eastBoundary,eastSpine] <;> omega

theorem west_spine_adj (b : Block) (j : Nat) (hj:j<6) :
    Adj (.inl (toGrid (westSpine b j))) (.inl (toGrid (westSpine b (j+1)))) := by
  have h := block_bounds b
  apply verticalAdj <;> simp [westSpine] <;> omega

theorem east_spine_adj (b : Block) (j : Nat) (hj:j<6) :
    Adj (.inl (toGrid (eastSpine b j))) (.inl (toGrid (eastSpine b (j+1)))) := by
  have h := block_bounds b
  apply verticalAdj <;> simp [eastSpine] <;> omega

theorem middle_adj (b : Block) (i : Nat) (hi:i<7) :
    Adj (.inl (toGrid (combMiddle b i))) (.inl (toGrid (combMiddle b (i+1)))) := by
  have h := block_bounds b
  apply horizontalAdj <;> simp [combMiddle] <;> omega

def westSpinePath (b : Block) :
    KPath (.inl (toGrid (westSpine b 0))) (.inl (toGrid (westSpine b 6))) := by
  have h := block_bounds b
  exact liftPath 6 (westSpine b) (by intro k hk; simp [westSpine]; omega)
    (by intro k l hk hl he; have hn := congrArg Prod.snd he; simp [westSpine] at hn; exact hn)
    (west_spine_adj b)

def eastSpinePath (b : Block) :
    KPath (.inl (toGrid (eastSpine b 0))) (.inl (toGrid (eastSpine b 6))) := by
  have h := block_bounds b
  exact liftPath 6 (eastSpine b) (by intro k hk; simp [eastSpine]; omega)
    (by intro k l hk hl he; have hn := congrArg Prod.snd he; simp [eastSpine] at hn; exact hn)
    (east_spine_adj b)

def middlePath (b : Block) :
    KPath (.inl (toGrid (combMiddle b 0))) (.inl (toGrid (combMiddle b 7))) := by
  have h := block_bounds b
  exact liftPath 7 (combMiddle b) (by intro k hk; simp [combMiddle]; omega)
    (by intro k l hk hl he; have hn := congrArg Prod.fst he; simp [combMiddle] at hn; exact hn)
    (middle_adj b)

theorem middle_endpoints (b : Block) :
    combMiddle b 0=westSpine b 3 ∧ combMiddle b 7=eastSpine b 3 := by
  constructor <;> apply Prod.ext <;> simp [combMiddle,westSpine,eastSpine] <;> omega

theorem middle_spines_intersection (b : Block) (i j : Fin 8) :
    (combMiddle b i.val=westSpine b j.val ↔ i.val=0 ∧ j.val=3) ∧
    (combMiddle b i.val=eastSpine b j.val ↔ i.val=7 ∧ j.val=3) := by
  constructor <;> simp [combMiddle,westSpine,eastSpine,Prod.mk.injEq] <;> omega

theorem spines_disjoint (b : Block) (i j : Nat) : westSpine b i≠eastSpine b j := by
  intro h
  have he := congrArg Prod.fst h
  simp [westSpine,eastSpine] at he

theorem west_interior (b : Block) (j : Fin 7) :
    westSpine b j.val=interiorCoord b 0 ⟨j.val,by omega⟩ := by
  apply Prod.ext <;> simp [westSpine,blockX,blockY,interiorCoord] <;> omega

theorem east_interior (b : Block) (j : Fin 7) :
    eastSpine b j.val=interiorCoord b 7 ⟨j.val,by omega⟩ := by
  apply Prod.ext <;> simp [eastSpine,blockX,blockY,interiorCoord] <;> omega

/-- Every spine vertex is in the common-oriented interior block; the row
connector and both sets of spokes are actual K edges. -/
theorem comb_geometry (b : Block) :
    (∀ j : Fin 7, Adj (.inl (toGrid (westBoundary b j.val))) (.inl (toGrid (westSpine b j.val)))) ∧
    (∀ j : Fin 7, Adj (.inl (toGrid (eastSpine b j.val))) (.inl (toGrid (eastBoundary b j.val)))) ∧
    (∀ j<6, Adj (.inl (toGrid (westSpine b j))) (.inl (toGrid (westSpine b (j+1))))) ∧
    (∀ j<6, Adj (.inl (toGrid (eastSpine b j))) (.inl (toGrid (eastSpine b (j+1))))) ∧
    (∀ i<7, Adj (.inl (toGrid (combMiddle b i))) (.inl (toGrid (combMiddle b (i+1))))) :=
  ⟨west_spoke_adj b,east_spoke_adj b,west_spine_adj b,east_spine_adj b,middle_adj b⟩

#print axioms comb_geometry
#print axioms middle_spines_intersection
end HananiTutteGenusThree.Grid
