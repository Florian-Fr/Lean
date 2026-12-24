module

public import TopComb.TransformationGroups.CircleDegrees.RepresentationDegree
public import TopComb.TransformationGroups.CircleDegrees.WeightModel
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Degrees of equivariant maps between representation spheres of the circle

Let `V` and `W` be unitary representations of the circle `C`. The orthogonal complement `V_C` of
the fixed space `V^C` is an orthogonal sum of one-dimensional representations `V(k)`, on which `z`
acts as multiplication by `zᵏ`.

* `TopComb.UnitaryRep.IsWeightBasis`: an orthonormal basis of `V_C` of eigenvectors with weights
  `k₁, …, kₙ`.
* `TopComb.UnitaryRep.degree_mul_prod_weights`: `d(f) ∏ kᵢ = d(f^C) ∏ lᵢ` for an equivariant map
  `f : S(V) → S(W)`, where `dim V^C = dim W^C` and `kᵢ`, `lᵢ`, `i = 1, …, n`, are the weights of
  `V_C` and `W_C` (T. tom Dieck, *Transformation Groups*, II(5.15)).
-/

@[expose] public section

noncomputable section

open Metric Module

namespace TopComb.UnitaryRep

section Moved

variable {G : Type*} [Group G] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (ρ : G →* (V ≃ₗᵢ[ℂ] V))

/-- The orthogonal complement `V_G` of the space `V^G` of fixed vectors. -/
abbrev moved : Submodule ℂ V := (fixed ρ ⊤)ᗮ

variable {ρ}

/-- A fixed vector in `V_G` is zero. -/
theorem eq_zero_of_mem_moved {v : V} (hv : v ∈ moved ρ) (h : ∀ g, ρ g v = v) : v = 0 :=
  inner_self_eq_zero (𝕜 := ℂ).1 (hv v fun g _ ↦ h g)

end Moved

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : Circle →* (V ≃ₗᵢ[ℂ] V)} {σ : Circle →* (W ≃ₗᵢ[ℂ] W)} {ι : Type*} [Fintype ι]

/-- An orthonormal basis of `V_C` consisting of eigenvectors: `z` acts on the `i`-th vector as
multiplication by `z ^ k i`. This is a decomposition of `V_C` as an orthogonal sum of the
representations `V(k i)`. -/
def IsWeightBasis (ρ : Circle →* (V ≃ₗᵢ[ℂ] V)) (b : OrthonormalBasis ι ℂ (moved ρ)) (k : ι → ℤ) :
    Prop := ∀ (z : Circle) (i : ι), ρ z (b i) = ((z ^ k i : Circle) : ℂ) • (b i : V)

omit [FiniteDimensional ℂ V] in
/-- The weights of `V_C` are nonzero. -/
theorem IsWeightBasis.ne_zero {b : OrthonormalBasis ι ℂ (moved ρ)} {k : ι → ℤ}
    (h : IsWeightBasis ρ b k) (i : ι) : k i ≠ 0 := fun hk ↦ by
  have h0 := eq_zero_of_mem_moved (b i).2 fun z ↦ by rw [h z i, hk]; simp
  exact b.orthonormal.ne_zero i (Subtype.ext h0)

section Coordinates

variable {d n : ℕ}

local notation "U" => EuclideanSpace ℂ (Fin d)

/-- The coordinates `V ≅ U ⊕ ℂⁿ` given by an isometry `U ≅ V^C` and an orthonormal basis of
`V_C`. -/
private def coord (u : U ≃ₗᵢ[ℂ] fixed ρ ⊤) (b : OrthonormalBasis (Fin n) ℂ (moved ρ)) :
    WithLp 2 (U × EuclideanSpace ℂ (Fin n)) ≃ₗᵢ[ℂ] V :=
  (LinearIsometryEquiv.withLpProdCongr 2 u b.repr.symm).trans
    (fixed ρ ⊤).orthogonalDecomposition.symm

private theorem coord_apply (u : U ≃ₗᵢ[ℂ] fixed ρ ⊤) (b : OrthonormalBasis (Fin n) ℂ (moved ρ))
    (x : WithLp 2 (U × EuclideanSpace ℂ (Fin n))) :
    coord u b x = (u x.fst : V) + (b.repr.symm x.snd : V) := rfl

private theorem coord_weightAction (u : U ≃ₗᵢ[ℂ] fixed ρ ⊤)
    (b : OrthonormalBasis (Fin n) ℂ (moved ρ)) {k : Fin n → ℤ} (hb : IsWeightBasis ρ b k)
    (z : Circle) (x : WithLp 2 (U × EuclideanSpace ℂ (Fin n))) :
    coord u b (RadialMap.weightAction U k z x) = ρ z (coord u b x) := by
  rw [coord_apply, coord_apply, map_add, (u x.fst).2 z trivial, ← b.sum_repr_symm,
    ← b.sum_repr_symm, Submodule.coe_sum, Submodule.coe_sum, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [RadialMap.weightAction_snd, Submodule.coe_smul, Submodule.coe_smul, map_smul, hb z i,
    smul_smul, mul_comm]

end Coordinates

/-- **Degrees of maps between representation spheres of the circle.** Let `f : S(V) → S(W)` be an
equivariant map, `dim V^C = dim W^C`, and let `kᵢ` and `lᵢ`, `i = 1, …, n`, be the weights of `V_C`
and `W_C`. Then `d(f) ∏ kᵢ = d(f^C) ∏ lᵢ`. -/
theorem degree_mul_prod_weights {n : ℕ} (hd : finrank ℂ (fixed ρ ⊤) = finrank ℂ (fixed σ ⊤))
    {b : OrthonormalBasis (Fin n) ℂ (moved ρ)} {k : Fin n → ℤ} (hb : IsWeightBasis ρ b k)
    {c : OrthonormalBasis (Fin n) ℂ (moved σ)} {l : Fin n → ℤ} (hc : IsWeightBasis σ c l)
    (f : EquivariantMap Circle (Sphere ρ) (Sphere σ)) :
    degree f * ∏ i, k i = fixedDegree f ⊤ * ∏ i, l i := by
  let U := EuclideanSpace ℂ (Fin (finrank ℂ (fixed ρ ⊤)))
  let u : U ≃ₗᵢ[ℂ] fixed ρ ⊤ := (stdOrthonormalBasis ℂ (fixed ρ ⊤)).repr.symm
  let u' : U ≃ₗᵢ[ℂ] fixed σ ⊤ :=
    ((stdOrthonormalBasis ℂ (fixed σ ⊤)).reindex (finCongr hd.symm)).repr.symm
  let i : WithLp 2 (U × EuclideanSpace ℂ (Fin n)) ≃ₗᵢ[ℝ] V := realIsometry (coord u b)
  let i' : WithLp 2 (U × EuclideanSpace ℂ (Fin n)) ≃ₗᵢ[ℝ] W := realIsometry (coord u' c)
  let F := ((RadialMap.ofIsometry i'.symm).comp (radial f)).comp (RadialMap.ofIsometry i)
  let g := ((RadialMap.ofIsometry (realIsometry u').symm).comp (fixedRadial f ⊤)).comp
    (RadialMap.ofIsometry (realIsometry u))
  have hF : degree f = F.degree := RadialMap.complexDegree_eq
    ((coord u b).symm.trans (coord u' c)) i.symm i'.symm
    (fun v ↦ (coord u' c).symm_apply_apply _) (radial f)
  have hg : fixedDegree f ⊤ = g.degree := by
    rw [fixedDegree_eq, ← RadialMap.complexDegree_eq_degree]
    refine (RadialMap.complexDegree_congr u.symm u'.symm (fixedRadial f ⊤) g fun v ↦ ?_).symm
    exact congrArg (fun y ↦ u'.symm (fixedRadial f ⊤ y)) (u.apply_symm_apply v)
  have hiF (x) : i' (F x) = radial f (i x) := i'.apply_symm_apply _
  rw [hF, hg]
  refine RadialMap.degree_mul_prod_weights ?_ k l hc.ne_zero F (fun z x ↦ i'.injective ?_) g
    fun x ↦ i'.injective ?_
  · rw [finrank_real_of_complex]
    omega
  · rw [hiF]
    change radial f (coord u b (RadialMap.weightAction U k z x)) =
      coord u' c (RadialMap.weightAction U l z (F x))
    rw [coord_weightAction u b hb, coord_weightAction u' c hc, radial_equivariant]
    exact congrArg _ (hiF x).symm
  · rw [hiF]
    change radial f (coord u b (WithLp.toLp 2 (x, 0))) = coord u' c (WithLp.toLp 2 (g x, 0))
    rw [coord_apply, coord_apply]
    change radial f (u x + (b.repr.symm 0 : V)) = u' (g x) + (c.repr.symm 0 : W)
    rw [map_zero, map_zero, Submodule.coe_zero, Submodule.coe_zero, add_zero, add_zero]
    exact congrArg Subtype.val (u'.apply_symm_apply (fixedRadial f ⊤ (u x))).symm

end TopComb.UnitaryRep
