module

public import TopComb.CW.FiniteModel
public import TopologicalFLM.NeighborhoodExtension
public import TopologicalFLM.SampleLaw
public import TopologicalFLM.SamplingFactor

@[expose] public section
noncomputable section
open Finset
namespace TopologicalFLM.Postnikov
open TopComb

open Sampling ContinuousMap Topology
universe u v
variable {V : Type u} [Fintype V] (K : AbstractSimplicialComplex V)
def constant (r : ℕ) : ℝ := let k := r+2; 2*(k : ℝ)*(k-1)/(Neighborhood.epsilon k)^2
def dimension (r N : ℕ) := ⌊constant r * Real.log N^2⌋₊
theorem constant_pos (r) : 0 < constant r := by
  have h : (1 : ℝ) < (r+2 : ℕ) := by exact_mod_cast (show 1 < r+2 by omega)
  have := Neighborhood.epsilon_pos (r+2)
  unfold constant; dsimp only; positivity
theorem constant_eq (r) : constant r =
    2*((r+2 : ℕ) : ℝ)*((r+1 : ℕ) : ℝ)*((2 : ℝ)^(r+3)*(r+2).factorial)^2 := by
  simp only [constant,Neighborhood.epsilon,Neighborhood.cost,one_div,inv_pow,div_inv_eq_mul,
    Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,show (2:ℝ)^(r+3)=2*2^(r+2) by rw [pow_succ']];ring
theorem constant_bound (r) : constant r ≤ (2*((r+2 : ℕ) : ℝ))^(2*(r+2)+4) := by
  let k := r+2
  have hk : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  have h : (k.factorial : ℝ) ≤ (k : ℝ)^k := by exact_mod_cast Nat.factorial_le_pow k
  have he : constant r = (2*(k : ℝ)*(k-1))*(2*2^k*k.factorial)^2 := by
    rw [constant_eq]; simp [k,pow_succ];ring
  rw [he]
  change _ ≤ (2*(k : ℝ))^(2*k+4)
  let t := 2*(k : ℝ)
  have h₁ : 2*(k : ℝ)*(k-1) ≤ t^2 := by unfold t;nlinarith
  have h₂ : 2*2^k*k.factorial ≤ t^(k+1) := calc
    _ ≤ 2*(2 : ℝ)^k*(k : ℝ)^k := by gcongr
    _ = 2*t^k := by unfold t;rw [mul_pow];ring
    _ ≤ t^(k+1) := by rw [pow_succ' t k];gcongr;unfold t;linarith
  calc
    _ ≤ t^2*(t^(k+1))^2 := by gcongr
    _ = _ := by rw [←pow_mul,←pow_add];congr 1;omega

theorem constant_quadratic (r) (hr : 1 ≤ r) : constant r ≤ (2 : ℝ)^(40*r^2) := by
  refine (constant_bound r).trans ?_
  have h : (↑(r+2) : ℝ) ≤ 2^(r+2) := by exact_mod_cast (Nat.lt_two_pow_self (n := r+2)).le
  calc
    _ ≤ ((2 : ℝ)^(r+3))^(2*(r+2)+4) := by rw [show (2:ℝ)^(r+3) = 2*2^(r+2) by rw [pow_succ']];gcongr
    _ ≤ _ := by rw [←pow_mul];apply pow_le_pow_right₀ (by norm_num);nlinarith

variable (r : ℕ)
theorem neighborhood_factor (hN : 2 ≤ Fintype.card V) :
    ∃ (Z : FiniteModel.{u} (dimension r (Fintype.card V))) (j : C(K.Realization,Z.set))
        (v : C(Z.set,Neighborhood.low K (r+2))), (v.comp j).Homotopic (Neighborhood.inclusion K (r+2)) ∧
        (ConnectedSpace K.Realization → ConnectedSpace Z.set) := by
  let k := r+2
  let ε := Neighborhood.epsilon k
  let b := bad K ∅
  have hε := Neighborhood.epsilon_pos k
  obtain ⟨Z,f,g,h⟩ := sampling_factor hN (n := k) (by omega) (bad_unit K) hε
  have he (p) : avg p k b = Neighborhood.energy K k p := avg_bad K p k ∅
  let a : C(K.Realization,zeros k b) := ⟨fun x => ⟨Neighborhood.coord K x,Neighborhood.coord_prob K x,
    (he _).trans (Neighborhood.energy_coord K _ _)⟩,(Neighborhood.coord K).continuous.subtype_mk _⟩
  let c : C(region k b ε,Neighborhood.low K k) := ⟨fun x => ⟨x.val,x.2.1,(he _).symm.trans_lt x.2.2⟩,by fun_prop⟩
  obtain ⟨W,j,v,hv,hconn⟩ := Z.choose (f.comp a)
  refine ⟨W,j,(c.comp g).comp v,?_,hconn⟩
  rw [comp_assoc,hv]
  exact ((Homotopic.refl c).comp h).comp (Homotopic.refl a)

def Universal {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (r : ℕ) (j : C(X,Y)) :=
  ∀ (T : Type v) (_ : TopologicalSpace T), Truncated.IsType T r → ∀ f : C(X,T), ∃ g : C(Y,T), (g.comp j).Homotopic f

/-- A single finite CW complex and a single map work for every truncated target.
This applies to any chosen Postnikov section, in every component. -/
theorem universal_factor (hN : 2 ≤ Fintype.card V) :
    ∃ (Z : FiniteModel.{u} (dimension r (Fintype.card V))) (j : C(K.Realization,Z.set)),
      (ConnectedSpace K.Realization → ConnectedSpace Z.set) ∧ Universal.{v} r j := by
  obtain ⟨Z,j,v,h,hconn⟩ := neighborhood_factor K r hN
  refine ⟨Z,j,hconn,fun T _ ht f => ?_⟩
  obtain ⟨g,hg⟩ := Neighborhood.extend_low K ht f
  exact ⟨g.comp v,((Homotopic.refl g).comp h).trans hg⟩
end TopologicalFLM.Postnikov
