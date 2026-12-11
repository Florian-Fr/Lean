module

public import TopologicalFLM.LocalSampling
public import TopologicalFLM.PostnikovFactor

@[expose] public section
noncomputable section
namespace TopologicalFLM.Postnikov
open TopComb TopComb.Postnikov
open Sampling ContinuousMap Topology
universe u v
variable {V : Type u} [Fintype V] (K : AbstractSimplicialComplex V)

def localConstant (r : ℕ) := constant r * varianceBudget (Neighborhood.epsilon (r+2))
def localDimension (r N : ℕ) := ⌊localBound (r+2) (Neighborhood.epsilon (r+2)) N⌋₊
theorem localDimension_eq (r N : ℕ) : localDimension r N = ⌊localConstant r*Real.log N^2⌋₊ := by
  unfold localDimension localBound bound localConstant constant
  congr 1;ring
theorem localConstant_eq (r : ℕ) : localConstant r =
    2*((r+2:ℕ):ℝ)*((r+1:ℕ):ℝ)*((2:ℝ)^(r+3)*(r+2).factorial-1) := by
  let M := (2:ℝ)^(r+3)*(r+2).factorial
  have hm : 2 ≤ M := by
    have hp : (2:ℝ)^1 ≤ 2^(r+3) := by gcongr <;> norm_num
    have hf : (1:ℝ) ≤ (r+2).factorial := by exact_mod_cast Nat.factorial_pos (r+2)
    dsimp [M];nlinarith
  have e : Neighborhood.epsilon (r+2)=1/M := by
    unfold Neighborhood.epsilon Neighborhood.cost M
    rw [show (2:ℝ)^(r+3)=2*2^(r+2) by rw [pow_succ']];ring
  have h : (1:ℝ)/M ≤ 1/2 := by gcongr
  rw [localConstant,constant_eq,e,varianceBudget,ite_eq_left h]
  change _ * M^2 * (1/M*(1-1/M)) = _*(M-1)
  field_simp
variable (r : ℕ)
theorem local_neighborhood (hN : 2 ≤ Fintype.card V) :
    ∃ (Z : FiniteModel.{u} (localDimension r (Fintype.card V))) (j : C(K.Realization,Z.set))
        (v : C(Z.set,Neighborhood.low K (r+2))), (v.comp j).Homotopic (Neighborhood.inclusion K (r+2)) ∧
        (ConnectedSpace K.Realization → ConnectedSpace Z.set) := by
  let k := r+2
  let ε := Neighborhood.epsilon k
  let b := bad K ∅
  have hε := Neighborhood.epsilon_pos k
  obtain ⟨Z,f,g,h⟩ := local_sampling hN (n := k) (by omega) (bad_unit K) hε
  have he (p) : avg p k b = Neighborhood.energy K k p := avg_bad K p k ∅
  let a : C(K.Realization,zeros k b) := ⟨fun x => ⟨Neighborhood.coord K x,Neighborhood.coord_prob K x,
    (he _).trans (Neighborhood.energy_coord K _ _)⟩,(Neighborhood.coord K).continuous.subtype_mk _⟩
  let c : C(region k b ε,Neighborhood.low K k) := ⟨fun x => ⟨x.val,x.2.1,(he _).symm.trans_lt x.2.2⟩,by fun_prop⟩
  obtain ⟨W,j,v,hv,hconn⟩ := Z.choose (f.comp a)
  refine ⟨W,j,(c.comp g).comp v,?_,hconn⟩
  rw [comp_assoc,hv]
  exact ((Homotopic.refl c).comp h).comp (Homotopic.refl a)

theorem local_universal (hN : 2 ≤ Fintype.card V) :
    ∃ (Z : FiniteModel.{u} (localDimension r (Fintype.card V))) (j : C(K.Realization,Z.set)),
      (ConnectedSpace K.Realization → ConnectedSpace Z.set) ∧ Universal.{v} r j := by
  obtain ⟨Z,j,v,h,hconn⟩ := local_neighborhood K r hN
  refine ⟨Z,j,hconn,fun T _ ht f => ?_⟩
  obtain ⟨g,hg⟩ := Neighborhood.extend_low K ht f
  exact ⟨g.comp v,((Homotopic.refl g).comp h).trans hg⟩
attribute [local instance] cw
theorem localized_postnikov (hN : 2 ≤ Fintype.card V) :
    localConstant r = 2*((r+2:ℕ):ℝ)*((r+1:ℕ):ℝ)*((2:ℝ)^(r+3)*(r+2).factorial-1) ∧
    (sectionMap r K.Realization).IsNConnected (r+1) ∧ Truncated.IsType (sectionCW r K.Realization) r ∧
    ∃ (Z : FiniteModel.{u} (localDimension r (Fintype.card V))) (j : C(K.Realization,Z.set))
      (g : C(Z.set,sectionCW r K.Realization)), (g.comp j).Homotopic (sectionMap r K.Realization) ∧
      (ConnectedSpace K.Realization → ConnectedSpace Z.set) ∧ Universal.{v} r j := by
  obtain ⟨Z,j,v,h,hconn⟩ := local_neighborhood K r hN
  obtain ⟨b,hb⟩ := Neighborhood.extend_low K (section_truncated r K.Realization) (sectionMap r K.Realization)
  refine ⟨localConstant_eq r,section_connected r K.Realization,section_truncated r K.Realization,
    Z,j,b.comp v,((Homotopic.refl b).comp h).trans hb,hconn,fun T _ ht f => ?_⟩
  obtain ⟨f',hf⟩ := Neighborhood.extend_low K ht f
  exact ⟨f'.comp v,((Homotopic.refl f').comp h).trans hf⟩
end TopologicalFLM.Postnikov
