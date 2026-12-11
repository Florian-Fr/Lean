module

public import TopologicalFLM.AlgorithmBudget
public import TopologicalFLM.Main

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms
open TopComb

open Finset
variable {V : Type} [DecidableEq V] {K : AbstractSimplicialComplex V}

/-- A free simplicial involution in combinatorial form. No face contains
an antipodal pair (including a fixed vertex). -/
structure Involution (K : AbstractSimplicialComplex V) where
  s : Equiv.Perm V
  ss : Function.Involutive s
  simplicial : ∀ a ∈ K,a.image s ∈ K
  noPair : ∀ a ∈ K,∀ v ∈ a,s v ∉ a
namespace Involution
variable (t : Involution K)
def simplicialMap : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex :=
  ⟨t.s,fun {s} h => t.simplicial s h⟩
def map : C(K.Realization,K.Realization) := t.simplicialMap.realizationMap

theorem coord (x : K.Realization) : Neighborhood.coord K (t.map x) = Neighborhood.coord K x ∘ t.s := by
  funext v
  change (t.simplicialMap.realizationMap x).val v = x.val (t.s v)
  rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val]
  change Finsupp.mapDomain t.s x.val v = _
  simpa only [t.ss v] using Finsupp.mapDomain_apply_of_injective t.s.injective x.val (t.s v)

variable (fs : Facets V)
def inc (i : Fin fs.length) (v : V) : ℝ := if v ∈ fs.get i then 1 else 0
def matrix : PairedMatrix (Fin fs.length ⊕ Fin fs.length) V where
  B i v := Sum.elim (fun a => inc fs a v - inc fs a (t.s v)) (fun a => inc fs a (t.s v) - inc fs a v) i
  r := Equiv.sumComm _ _
  s := t.s
  rr i := by cases i <;> rfl
  ss := t.ss
  neg_row i j := by cases i <;> simp [neg_sub]
  neg_col i j := by cases i <;> simp [neg_sub,t.ss j]
  bound i j := by cases i <;> dsimp [inc] <;> split_ifs <;> norm_num
variable [Fintype V]
theorem carries (hp : Presents K fs) (x : K.Realization) :
    Neighborhood.coord K x ∈ (t.matrix fs).region 1 := by
  classical
  obtain ⟨hne,a,ha,hs⟩ := (hp _).mp (K.support_mem x)
  obtain ⟨i,rfl⟩ := List.get_of_mem ha
  have hface := (hp _).mpr ⟨hne.mono hs,fs.get i,ha,Subset.rfl⟩
  have h := Neighborhood.coord_prob K x
  refine ⟨h,Sum.inl i,?_⟩
  unfold row
  rw [←h.2]
  apply Finset.sum_le_sum
  intro v _
  by_cases e : Neighborhood.coord K x v = 0
  · simp [e]
  have hv := hs (Finsupp.mem_support_iff.mpr e)
  have hv' := t.noPair _ hface v hv
  change Neighborhood.coord K x v ≤ (inc fs i v-inc fs i (t.s v))*Neighborhood.coord K x v
  simp only [List.mem_toFinset] at hv hv'
  simp only [inc,hv,hv',ite_true,ite_false,sub_zero,one_mul,le_refl]

theorem bound (hp : Presents K fs) (hn : 2 ≤ Fintype.card V) (L : ℕ) (hl : Fintype.card V ≤ L) (hf : fs.length ≤ L) :
    ∃ d,d ≤ depth 8 L ∧ IndexLE t.map d := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  let v := Classical.choice (inferInstance : Nonempty V)
  obtain ⟨_,a,ha,_⟩ := (hp {v}).mp (K.singleton_mem v)
  have hh : 0 < fs.length := List.length_pos_of_mem ha
  have : Nontrivial (Fin fs.length ⊕ Fin fs.length) := ⟨⟨Sum.inl ⟨0,hh⟩,Sum.inr ⟨0,hh⟩,by simp⟩⟩
  let u : C(K.Realization,(t.matrix fs).region 1) :=
    ⟨fun x => ⟨Neighborhood.coord K x,t.carries fs hp x⟩,(Neighborhood.coord K).continuous.subtype_mk _⟩
  have he : ∀ x,u (t.map x) = (t.matrix fs).swap 1 (u x) := fun x => Subtype.ext (t.coord x)
  refine ⟨_,?_,(simplexEstimate inferInstance inferInstance (t.matrix fs) 1 zero_lt_one le_rfl).pullback u he⟩
  simp only [Fintype.card_sum,Fintype.card_fin,targetDim,one_pow,div_one]
  have hv : (2:ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hfv : (1:ℝ) ≤ fs.length := by exact_mod_cast hh
  have hL : (2:ℝ) ≤ L := by exact_mod_cast (hn.trans hl)
  have hv' := Real.log_le_log (by linarith : (0:ℝ)<Fintype.card V) (show (Fintype.card V:ℝ) ≤ L by exact_mod_cast hl)
  have hfv' : Real.log (↑(fs.length + fs.length):ℝ) ≤ 2*Real.log (L:ℝ) := by
    have := Real.log_le_log (show (0:ℝ)<↑(fs.length+fs.length) by positivity) (show (↑(fs.length+fs.length):ℝ) ≤ (L:ℝ)^2 by
      have : (fs.length:ℝ) ≤ L := by exact_mod_cast hf
      push_cast;nlinarith)
    simpa [Real.log_pow] using this
  apply (Nat.cast_le (α := ℝ)).mp
  refine (Nat.floor_le (by positivity)).trans (le_trans ?_ (depth_bounds _ _ (hn.trans hl)).1)
  calc
    _ ≤ 4*Real.log (L:ℝ)*(2*Real.log (L:ℝ)) := by gcongr
    _ = _ := by norm_num;ring
end Involution
end TopologicalFLM.Algorithms
