module

public import TopComb.TransformationGroups.CircleDegrees.Comparison
public import Mathlib.Analysis.Complex.Isometry

/-!
# Degrees of equivariant radial maps between sums of weight spaces of the circle

Let the circle act on `U ⊕ ℂⁿ` trivially on `U` and by `z ↦ zᵏⁱ` on the `i`-th coordinate of `ℂⁿ`
(`TopComb.RadialMap.weightAction`). Let `f` be a radial map of `U ⊕ ℂⁿ` which is equivariant for
nonzero weights `kᵢ` on the source and nonzero weights `lᵢ` on the target, and let `g` be its
restriction to `U`. Then `d(f) ∏ kᵢ = d(g) ∏ lᵢ` (`TopComb.RadialMap.degree_mul_prod_weights`).

For the proof `f` is composed with power maps `⊕ V(1) → ⊕ V(kᵢ)` and `⊕ V(lᵢ) → ⊕ V(∏ lⱼ)`. The
action on the source is then free outside of `U`, and the composition has the same degree as the
join of `g` with a power map.
-/

@[expose] public section

noncomputable section

open Metric Module

namespace TopComb.RadialMap

section Action

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {ι : Type*} [Fintype ι]

/-- The action of the circle on `U ⊕ ℂⁿ`, trivial on `U` and with weights `kᵢ` on `ℂⁿ`. -/
def weightAction (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U] {ι : Type*} [Fintype ι]
    (k : ι → ℤ) : Circle →* (WithLp 2 (U × EuclideanSpace ℂ ι) ≃ₗᵢ[ℝ]
      WithLp 2 (U × EuclideanSpace ℂ ι)) where
  toFun z := LinearIsometryEquiv.withLpProdCongr 2 (.refl ℝ U)
    (LinearIsometryEquiv.piLpCongrRight 2 fun i ↦ rotation (z ^ k i))
  map_one' := by
    ext x : 1
    refine congrArg (fun y ↦ WithLp.toLp 2 (x.fst, y)) ?_
    ext i
    change (((1 : Circle) ^ k i : Circle) : ℂ) * x.snd i = x.snd i
    simp
  map_mul' z w := by
    ext x : 1
    refine congrArg (fun y ↦ WithLp.toLp 2 (x.fst, y)) ?_
    ext i
    change (((z * w) ^ k i : Circle) : ℂ) * x.snd i =
      ((z ^ k i : Circle) : ℂ) * (((w ^ k i : Circle) : ℂ) * x.snd i)
    rw [mul_zpow, Circle.coe_mul, mul_assoc]

/-- The circle acts trivially on the summand `U`. -/
@[simp]
theorem weightAction_fst (k : ι → ℤ) (z : Circle) (x : WithLp 2 (U × EuclideanSpace ℂ ι)) :
    (weightAction U k z x).fst = x.fst := rfl

/-- The element `z` of the circle acts on the coordinate `i` as multiplication by `z ^ kᵢ`. -/
@[simp]
theorem weightAction_snd (k : ι → ℤ) (z : Circle) (x : WithLp 2 (U × EuclideanSpace ℂ ι)) (i : ι) :
    (weightAction U k z x).snd i = ((z ^ k i : Circle) : ℂ) * x.snd i := rfl

omit [NormedAddCommGroup U] [InnerProductSpace ℝ U] [Fintype ι] in
/-- Two elements of `U ⊕ ℂⁿ` with the same coordinates are equal. -/
theorem ext_coord {x y : WithLp 2 (U × EuclideanSpace ℂ ι)} (h : x.fst = y.fst)
    (h' : ∀ i, x.snd i = y.snd i) : x = y := by
  have : x.snd = y.snd := PiLp.ext h'
  exact (WithLp.equiv 2 _).injective (Prod.ext h this)

/-- The direct sum of a map `g` of `U` and power maps with exponents `tᵢ` changes the weights from
`kᵢ` to `kᵢ tᵢ`. -/
theorem prod_pows_weightAction (g : RadialMap U U) (k t : ι → ℤ) (z : Circle)
    (x : WithLp 2 (U × EuclideanSpace ℂ ι)) :
    g.prod (pows t) (weightAction U k z x) =
      weightAction U (fun i ↦ k i * t i) z (g.prod (pows t) x) := by
  refine ext_coord rfl fun i ↦ ?_
  rw [prod_apply_snd, pows_apply, weightAction_snd, pow_mul, weightAction_snd, prod_apply_snd,
    pows_apply, zpow_mul, Circle.coe_zpow (z ^ k i)]

end Action

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] {n : ℕ}

/-- **Degrees of equivariant maps between sums of weight spaces.** Let `f` be a radial map of
`U ⊕ ℂⁿ`, equivariant for the actions of the circle with nonzero weights `kᵢ` on the source and
`lᵢ` on the target, and `g` its restriction to `U`, the space of fixed vectors. Then
`d(f) ∏ kᵢ = d(g) ∏ lᵢ`. -/
theorem degree_mul_prod_weights (hU : finrank ℝ U ≠ 1) (k l : Fin n → ℤ) (hl : ∀ i, l i ≠ 0)
    (f : RadialMap (WithLp 2 (U × EuclideanSpace ℂ (Fin n)))
      (WithLp 2 (U × EuclideanSpace ℂ (Fin n))))
    (hf : ∀ z x, f (weightAction U k z x) = weightAction U l z (f x)) (g : RadialMap U U)
    (hg : ∀ u, f (WithLp.toLp 2 (u, 0)) = WithLp.toLp 2 (g u, 0)) :
    f.degree * ∏ i, k i = g.degree * ∏ i, l i := by
  rcases n with _ | n
  · have h : f = g.prod (pows k) := by
      ext x
      have hx : x = WithLp.toLp 2 (x.fst, 0) := ext_coord rfl fun i ↦ i.elim0
      rw [hx, hg]
      exact ext_coord rfl fun i ↦ i.elim0
    rw [h, degree_prod_pows hU]
    simp
  let M := ∏ i, l i
  let s : Fin (n + 1) → ℤ := fun i ↦ ∏ j ∈ Finset.univ.erase i, l j
  have hs (i) : l i * s i = M := Finset.mul_prod_erase Finset.univ l (Finset.mem_univ i)
  have hs0 : ∏ i, s i ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ ↦ Finset.prod_ne_zero_iff.2 fun j _ ↦ hl j
  have hM : (∏ i, l i) * ∏ i, s i = ∏ _i : Fin (n + 1), M := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ hs i
  have hE : 2 ≤ finrank ℝ (WithLp 2 (U × EuclideanSpace ℂ (Fin (n + 1)))) := by
    rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, finrank_prod,
      finrank_real_of_complex (EuclideanSpace ℂ (Fin (n + 1))), finrank_euclideanSpace_fin]
    omega
  have key : (((id U).prod (pows s)).comp (f.comp ((id U).prod (pows k)))).degree =
      (g.prod (pows fun _ : Fin (n + 1) ↦ M)).degree := by
    refine degree_eq_of_circle (weightAction U fun _ ↦ 1) (weightAction U fun _ ↦ M) hE _ _
      (fun z x ↦ ?_) (fun z x ↦ ?_) (N := {x | x.snd = 0}) ?_ (fun z x hx ↦ ?_) (fun x hx z hz ↦ ?_)
      fun x hx ↦ ?_
    · rw [comp_apply, comp_apply, prod_pows_weightAction]
      simp only [one_mul]
      rw [hf, prod_pows_weightAction]
      simp only [hs]
      rfl
    · rw [prod_pows_weightAction]
      simp only [one_mul]
    · exact isClosed_eq (by fun_prop) continuous_const
    · ext i
      change ((z ^ (1 : ℤ) : Circle) : ℂ) * x.snd i = 0
      rw [show x.snd = 0 from hx]
      simp
    · obtain ⟨i, hi⟩ : ∃ i, x.snd i ≠ 0 := by
        by_contra! h
        exact hx (PiLp.ext h)
      have h := congrArg (fun y ↦ y.snd i) hz
      change ((z ^ (1 : ℤ) : Circle) : ℂ) * x.snd i = x.snd i at h
      rw [zpow_one, mul_eq_right₀ hi] at h
      exact Circle.ext h
    · have hx' : x = WithLp.toLp 2 (x.fst, 0) := by
        refine ext_coord rfl fun i ↦ ?_
        rw [show x.snd = 0 from hx]
        rfl
      have h1 (h : RadialMap U U) (t : Fin (n + 1) → ℤ) (u : U) :
          h.prod (pows t) (WithLp.toLp 2 (u, 0)) = WithLp.toLp 2 (h u, 0) :=
        ext_coord rfl fun i ↦ map_zero _
      rw [hx', comp_apply, comp_apply, h1, id_apply, hg, h1, h1, id_apply]
  rw [degree_comp, degree_comp, degree_prod_pows hU, degree_prod_pows hU, degree_prod_pows hU,
    degree_id, one_mul, one_mul, ← hM] at key
  refine mul_left_cancel₀ hs0 ?_
  rw [key]
  ring

end TopComb.RadialMap
