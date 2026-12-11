module

public import TopologicalFLM.Main

@[expose] public section
noncomputable section
open Finset
namespace TopologicalFLM.LowRank
open TopComb

open Module TauCeti
open scoped RealInnerProductSpace
variable {I J : Type*} [Fintype I] [Fintype J]
theorem residual_trace {V : Type*} [AddCommGroup V] [Module ℝ V]
    (z : V →ₗ[ℝ] (J → ℝ)) (hz : Function.Injective z)
    (p : J → ℝ) (hp : ∀ j, 0 < p j) 
    (q : I → ℝ) (hq : ∀ i, 0 ≤ q i) 
    (B : I → J → ℝ) (t : ℝ)
    (hl : ∀ x, t * (∑ j, (z x j) ^ 2 / p j) ≤ ∑ i, q i * (∑ j, B i j * z x j) ^ 2) :
    t * (finrank ℝ V : ℝ) ≤ ∑ i, q i * ∑ j, (B i j)^2 * p j := by
  have hp' (j : J) : √(p j) ≠ 0 := (Real.sqrt_pos.mpr (hp j)).ne'
  let f : V →ₗ[ℝ] EuclideanSpace ℝ J :=
    { toFun := fun x => WithLp.toLp 2 (fun j => z x j / √(p j))
      map_add' := by
        intro x y
        ext j
        change z (x + y) j / _ = z x j / _ + z y j / _
        rw [map_add, Pi.add_apply, add_div]
      map_smul' := by
        intro c x
        ext j
        change z (c • x) j / _ = c * (z x j / _)
        rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_div_assoc] }
  have hf : Function.Injective f := by
    intro x y h
    apply hz
    funext j
    exact (div_left_inj₀ (hp' j)).mp (congrArg (fun w : EuclideanSpace ℝ J => w j) h)
  let u : I → EuclideanSpace ℝ J := fun i => WithLp.toLp 2 (fun j => B i j * √(p j))
  have hnorm (x : V) : ‖f x‖ ^ 2 = ∑ j, (z x j) ^ 2 / p j := by
    rw [EuclideanSpace.real_norm_sq_eq]
    apply sum_congr rfl
    intro j _
    change (z x j / √(p j)) ^ 2 = _
    rw [div_pow, Real.sq_sqrt (hp j).le]
  have hinner (x : V) (i : I) : ⟪f x, u i⟫ = ∑ j, B i j * z x j := by
    rw [PiLp.inner_apply]
    apply sum_congr rfl
    intro j _
    rw [Real.inner_apply]
    change z x j / √(p j) * (B i j * √(p j)) = _
    field_simp [hp']
  rw [← LinearMap.finrank_range_of_inj hf]
  have hh := weighted_trace f.range u q hq t (by
    rintro _ ⟨x,rfl⟩; simp only [hnorm,hinner]; exact hl x)
  have hr (i : I) : ‖u i‖^2 = ∑ j, (B i j)^2*p j := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact sum_congr rfl (fun j _ => by change (B i j * √(p j))^2 = _; rw [mul_pow,Real.sq_sqrt (hp j).le])
  simpa only [hr] using hh

/-- Every product weighting admits at most m approximating rows at
mean squared error at most δ. -/
def Approximable (B : I → J → ℝ) (m δ : ℝ) :=
  ∀ p ∈ simplex J, ∀ q ∈ simplex I, ∃ (H : Type) (_ : Fintype H) (b : H → J → ℝ) (u : I → H),
    (Fintype.card H : ℝ) ≤ m ∧ ∑ i, q i * ∑ j, (B i j - b (u i) j)^2 * p j ≤ δ

theorem dimension_of_error {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (B : I → J → ℝ) {m δ : ℝ} (hb : Approximable B m δ)
    (z : V →ₗ[ℝ] (J → ℝ)) (hz : Function.Injective z)
    (p : J → ℝ) (hp : ∀ j, 0 < p j) (hs : ∑ j, p j = 1)
    (q : I → ℝ) (hq : q ∈ simplex I) {t : ℝ} (ht : 0 < t)
    (hl : ∀ x, t * (∑ j, (z x j)^2 / p j) ≤ ∑ i, q i * (∑ j, B i j * z x j)^2) :
    (finrank ℝ V : ℝ) ≤ m + δ/t := by
  obtain ⟨H,_,b,u,hm,he⟩ := hb p ⟨fun j => (hp j).le,hs⟩ q hq
  let f : V →ₗ[ℝ] (H → ℝ) :=
    { toFun := fun x a => ∑ j, b a j * z x j
      map_add' := by intros; ext; simp [mul_add,sum_add_distrib]
      map_smul' := by intros; ext; simp [mul_left_comm,mul_sum] }
  have h (x : f.ker) (i : I) : (∑ j, (B i j - b (u i) j)*z x j) = ∑ j, B i j*z x j := by
    have hx : ∑ j, b (u i) j * z x j = 0 := congrFun x.property (u i)
    simp_rw [sub_mul,sum_sub_distrib,hx,sub_zero]
  have hker := residual_trace (z.comp f.ker.subtype) (hz.comp Subtype.val_injective)
    p hp q hq.1 (fun i j => B i j - b (u i) j) t (by
      intro x; change t * (∑ j, (z x j)^2 / p j) ≤ ∑ i, q i * (∑ j, (B i j - b (u i) j)*z x j)^2
      simp_rw [h]; exact hl x)
  have hr : finrank ℝ f.range ≤ Fintype.card H := by simpa using f.range.finrank_le
  rw [← f.finrank_range_add_finrank_ker, Nat.cast_add]
  exact add_le_add ((Nat.cast_le.mpr hr).trans hm) ((le_div_iff₀ ht).mpr (by rw [mul_comm]; exact hker.trans he))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x v : E}
theorem dimension_approximated [FiniteDimensional ℝ E] [Nonempty I] (B : I → J → ℝ) {m δ : ℝ} (hB : Approximable B m δ)
    (a b η : ℝ) (ha : 0 < a) (hb : 0 < b) (hη : 0 ≤ η)
    (c : J → ℝ) (L : E →L[ℝ] (J → ℝ)) (hL : Function.Injective L) (x : E)
    (hp : ∀ j, 0 < (c + L x) j) (hs : ∑ j, (c + L x) j = 1)
    (R : E → ℝ) (hR : ContDiffAt ℝ 2 R x) (hR' : ∀ v, 0 ≤ hessianQuadraticForm R x v)
    (U : Submodule ℝ E)
    (hU : ∀ v : U, hessianQuadraticForm (fun y => negPotential B a b η (c + L y) + R y) x v ≤ 0) :
    (finrank ℝ U : ℝ) ≤ m + δ / (a*b) := by
  let p := fun y => c + L y
  let q := prob b (row B (p x))
  apply dimension_of_error B hB (L.toLinearMap.comp U.subtype) (hL.comp Subtype.val_injective)
    (p x) hp hs q ⟨prob_nonneg _ _,prob_sum _ _⟩ (mul_pos ha hb)
  intro v
  let z := L (v : E)
  have hj (j : J) : Jet x (v : E) (fun y => p y j) (z j) 0 :=
    Jet.affine (c j) ((ContinuousLinearMap.proj j).comp L)
  have h := hU v
  change hessianQuadraticForm (fun y => negPotential B a b η (p y) + R y) x v ≤ 0 at h
  rw [hessian_negPotential B a b η hb.ne' (p := p) (fun j => (hp j).ne') hj R hR] at h
  have hbar : 0 ≤ η * (∑ j, (z j / p x j)^2) := mul_nonneg hη (sum_nonneg fun _ _ => sq_nonneg _)
  let A := ∑ j, z j ^ 2 / p x j
  let M := ∑ i, q i * row B z i
  let T := ∑ i, q i * (row B z i)^2
  change -(T - M^2) / b + a*A + _ + _ ≤ 0 at h
  have hle : a*A ≤ (T - M^2) / b := by
    rw [neg_div] at h
    linarith only [h, hbar, hR' v]
  change a*b*A ≤ T
  rw [mul_right_comm]
  exact ((le_div_iff₀ hb).mp hle).trans (sub_le_self _ (sq_nonneg _))

/-- The actual TauCeti Morse index of the negated FLM potential is bounded
at every interior point. Criticality and nondegeneracy are unnecessary here. -/
theorem morseIndex_approximated [FiniteDimensional ℝ E] [Nonempty I] (B : I → J → ℝ) {m δ : ℝ} (hB : Approximable B m δ)
    (a b η : ℝ) (ha : 0 < a) (hb : 0 < b) (hη : 0 ≤ η)
    (c : J → ℝ) (L : E →L[ℝ] (J → ℝ)) (hL : Function.Injective L) (x : E)
    (hp : ∀ j, 0 < (c + L x) j) (hs : ∑ j, (c + L x) j = 1)
    (R : E → ℝ) (hR : ContDiffAt ℝ 2 R x) (hR' : ∀ v, 0 ≤ hessianQuadraticForm R x v) :
    (morseIndex (fun y => negPotential B a b η (c + L y) + R y) x : ℝ) ≤ m + δ / (a*b) := by
  let G := fun y => negPotential B a b η (c + L y) + R y
  obtain ⟨U, hdim, hneg⟩ := exists_finrank_eq_sigNeg_and_negDef (hessianQuadraticForm G x)
  rw [morseIndex_def]
  change (sigNeg (hessianQuadraticForm G x) : ℝ) ≤ m + δ / (a*b)
  rw [← hdim]
  apply dimension_approximated B hB a b η ha hb hη c L hL x hp hs R hR hR'
  intro v
  by_cases hv : v = 0
  · simp [hv]
  · exact neg_nonneg.mp (hneg v hv).le


theorem indexLE_sublevel [Nontrivial I] [Nontrivial J] (A : PairedMatrix I J)
    {m δ : ℝ} (hB : Approximable A.B m δ) {ρ η a : ℝ} (hρ : 0 < ρ) (hη : 0 < η) (ha : a < -ρ) :
    IndexLE (A.sublevelSwap ρ η a) ⌊m + δ / (temperature (Fintype.card J) ρ * temperature (Fintype.card I) ρ)⌋₊ := by
  obtain ⟨b, hab, hb⟩ := exists_between ha
  let f : C(A.sublevel ρ η a, Z J) := ⟨fun x => center x.val, continuous_center.comp continuous_subtype_val⟩
  have hf (x : A.sublevel ρ η a) : decode (f x) = x.val := decode_center x.property.1.1.2
  refine indexLE_open_potential A.domain A.T A.T_inv A.T_mem (fun _ hx => hx.2)
    (decode ⁻¹' simplex J) (compact_decode_preimage (compact_simplex J) Set.Subset.rfl)
    (fun _ hx => A.decode_mem hx) (zeroSum J).subtypeL Subtype.val_injective
    (A.G ρ η ∘ decode) (A.smooth_G ρ η) (fun x _ => A.G_swap ρ η (decode x))
    hab (A.compact_domain_sublevel hρ hη hb) ?_ f ?_ ?_ ?_
  · exact fun R x hx hR hp => Nat.le_floor (morseIndex_approximated A.B hB _ _ _ (temperature_pos Fintype.one_lt_card hρ) (temperature_pos Fintype.one_lt_card hρ) hη.le (uniform J) (zeroSum J).subtypeL
      Subtype.val_injective x hx.1 (decode_sum x) R hR hp)
  · intro x
    apply A.mem_domain_of_sublevel hρ hη ha
    rw [hf]; exact x.property
  · intro x
    apply decode_inj
    rw [A.decode_T, hf, hf]
    rfl
  · intro x
    simpa only [Function.comp_apply, hf] using x.property.2


theorem region_bound [Nontrivial I] [Nontrivial J] (A : PairedMatrix I J)
    {m δ : ℝ} (hB : Approximable A.B m δ) :
    IndexLE (A.swap 1) ⌊m + δ * (4 * Real.log (Fintype.card J) * Real.log (Fintype.card I))⌋₊ := by
  obtain ⟨η, c, hη, hc, f, hf⟩ := A.exists_sublevel_map zero_lt_one
  have h := (indexLE_sublevel A hB zero_lt_one hη hc).pullback f hf
  have eq : δ / (temperature (Fintype.card J) 1 * temperature (Fintype.card I) 1) =
      δ * (4 * Real.log (Fintype.card J) * Real.log (Fintype.card I)) := by
    simp only [temperature,one_div,← mul_inv,div_inv_eq_mul]; ring
  rwa [eq] at h
end TopologicalFLM.LowRank
