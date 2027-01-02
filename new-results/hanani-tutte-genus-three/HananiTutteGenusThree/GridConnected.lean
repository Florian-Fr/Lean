import HananiTutteGenusThree.GridActualPaths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Acyclic

set_option linter.style.haveILetI false

namespace HananiTutteGenusThree.Grid
set_option linter.unusedSectionVars false

def KGraph : SimpleGraph KVertex where
  Adj:=Adj
  symm:=⟨fun _ _ h => adj_symm h⟩
  loopless:=⟨fun _ h => adj_ne h rfl⟩

theorem vertical_reach_top (x y : Nat) (hx:x≤1000) (hy:y≤1000) :
    Relation.ReflTransGen Adj (.inl (toGrid (x,y))) (.inl (toGrid (x,1000))) := by
  have h : ∀ k : Nat, ∀ y≤1000, 1000-y=k →
      Relation.ReflTransGen Adj (.inl (toGrid (x,y))) (.inl (toGrid (x,1000))) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro y hy hk
      by_cases hy':y=1000
      · subst y; exact .refl
      · have hadj : Adj (.inl (toGrid (x,y))) (.inl (toGrid (x,y+1))) :=
          verticalAdj (x,y) (x,y+1) ⟨hx,hy⟩ ⟨hx,by omega⟩ rfl rfl
        exact (Relation.ReflTransGen.single hadj).trans
          (ih (1000-(y+1)) (by omega) (y+1) (by omega) rfl)
  exact h _ y hy rfl

theorem top_reach_left (x : Nat) (hx:x≤1000) :
    Relation.ReflTransGen Adj (.inl (toGrid (x,1000))) (.inl (toGrid (0,1000))) := by
  induction x with
  | zero => exact .refl
  | succ x ih =>
    have hadj : Adj (.inl (toGrid (x,1000))) (.inl (toGrid (x+1,1000))) :=
      horizontalAdj (x,1000) (x+1,1000) ⟨by omega,le_rfl⟩ ⟨hx,le_rfl⟩ rfl rfl (by omega)
    exact (Relation.ReflTransGen.single (adj_symm hadj)).trans (ih (by omega))

theorem grid_reach_root (p : Coord) :
    Relation.ReflTransGen Adj (.inl p) (.inl (toGrid (0,1000))) := by
  let x:=p.1.val
  let y:=p.2.val
  have hx:x≤1000 := by dsimp [x]; omega
  have hy:y≤1000 := by dsimp [y]; omega
  have he : toGrid (x,y)=p := Prod.ext (Fin.ext (Nat.mod_eq_of_lt (by omega))) (Fin.ext (Nat.mod_eq_of_lt (by omega)))
  have h := (vertical_reach_top x y hx hy).trans (top_reach_left x hx)
  rwa [he] at h

theorem K_reach_root (v : KVertex) :
    Relation.ReflTransGen Adj v (.inl (toGrid (0,1000))) := by
  rcases v with p|i
  · exact grid_reach_root p
  · let s : Fin 12 := ⟨4*i.val,by omega⟩
    have hs : centerOf s=i := Fin.ext (by simp [centerOf,s])
    have h := star_edge s
    rw [hs] at h
    exact (Relation.ReflTransGen.single h).trans (grid_reach_root (port s))

theorem KGraph_connected : KGraph.Connected := by
  letI : Nonempty KVertex := ⟨.inl (toGrid (0,1000))⟩
  apply SimpleGraph.Connected.mk
  intro u v
  rw [SimpleGraph.reachable_iff_reflTransGen]
  change Relation.ReflTransGen Adj u v
  have hrev : ∀ {a b : KVertex}, Relation.ReflTransGen Adj a b → Relation.ReflTransGen Adj b a := by
    intro a b h
    induction h with
    | refl => exact .refl
    | tail _ hstep ih=>exact (Relation.ReflTransGen.single (adj_symm hstep)).trans ih
  exact (K_reach_root u).trans (hrev (K_reach_root v))

/-- Any chosen acyclic part of the comb routes can be extended to a spanning
tree of the explicit connected full graph. -/
theorem K_extend_spanning_tree {T : SimpleGraph KVertex} (hT:T≤KGraph) (hacyc:T.IsAcyclic) :
    ∃ U:SimpleGraph KVertex, T≤U ∧ U≤KGraph ∧ U.IsTree :=
  KGraph_connected.exists_isTree_le_of_le_of_isAcyclic hT hacyc

#print axioms KGraph_connected
#print axioms K_extend_spanning_tree
end HananiTutteGenusThree.Grid
