module

public import TopComb.GNumbers.JoinStresses
public import TopComb.GNumbers.GenericEmbeddings
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import TopComb.GNumbers.PlaneLinearForms
import TopComb.RealAlg.HarmonicPolynomials
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Spheres whose quotient rings are not level

Let `u ≥ 3` and `L = ∂σ^{u-1} * ∂σ^{u-1} * ∂σ^2`, the join of the boundaries of two simplices with
`u` vertices and of a triangle. This is a sphere in the class `S(u, 2u - 1)`. For a map `p` of its
vertices to `ℝ^{2u}` let `A` be the quotient of the polynomial ring by `affineIdeal L p`, the ring
`A(L)` of Section 6 of arXiv:2604.16905.

* `TopComb.GNumbers.finrank_quotientPiece_le_mul_succ`: if the socle of a graded quotient is zero in
  degree `i`, then `dim A_i ≤ dim A_1 * dim A_{i+1}`.
* `TopComb.GNumbers.HasFacetFunctionals.finrank_quotientPiece_middle`: `dim A_u = 1`, for all
  natural embeddings.
* `TopComb.GNumbers.exists_isSocle_joinBoundary`: if `dim A_1 ≤ 2` and `dim A_u ≤ 1`, then the socle
  of `A` is not zero in degree `u - 1`, because `dim A_{u-1} ≥ 3`.
* `TopComb.GNumbers.exists_sphere_not_isLevel`: **Corollary 6.9 of arXiv:2604.16905**: for natural
  and for generic embeddings of `L` the ring `A` is not level, and not all affine `(u-1)`-stresses
  are linear combinations of derivatives of affine `u`-stresses.
* `TopComb.GNumbers.exists_polynomial_not_isLevel`: the same for all `p` at which one polynomial
  with rational coefficients is not zero.

## References

* I. Novik, H. Zheng, *Lower bounds on the g-numbers of spheres without large missing faces*,
  arXiv:2604.16905.
-/

@[expose] public section

open MvPolynomial PreAbstractSimplicialComplex TopComb.GTheorem TopComb.Polytope Convex Finset
open Module (finrank)

namespace TopComb.GNumbers

/-! ### The socle in one degree -/

section Socle

variable {ι K : Type*} [Finite ι] [Field K] {I : Ideal (MvPolynomial ι K)} {i : ℕ}

/-- **The inequality `a_i ≤ a_1 a_{i+1}`** if the socle is zero in degree `i`. -/
theorem finrank_quotientPiece_le_mul_succ (hsoc : ∀ p, IsSocle I i p → p ∈ I) :
    finrank K (quotientPiece I i) ≤
      finrank K (quotientPiece I 1) * finrank K (quotientPiece I (i + 1)) := by
  let b := Module.finBasis K (quotientPiece I 1)
  have hex : ∀ k, ∃ q : MvPolynomial ι K, q.IsHomogeneous 1 ∧
      (I.restrictScalars K).mkQ q = b k := fun k => (b k).2
  choose q hq hqb using hex
  let f : homogeneousSubmodule ι K i →ₗ[K]
      (Fin (finrank K (quotientPiece I 1)) → quotientPiece I (i + 1)) :=
    LinearMap.pi fun k => (((I.restrictScalars K).mkQ.comp (LinearMap.mulLeft K (q k))).domRestrict
      (homogeneousSubmodule ι K i)).codRestrict (quotientPiece I (i + 1)) fun p =>
        ⟨q k * p, add_comm 1 i ▸ (hq k).mul p.2, rfl⟩
  have hf : ∀ p, f p = 0 ↔ ∀ k, q k * (p : MvPolynomial ι K) ∈ I := fun p => by
    rw [funext_iff]
    refine forall_congr' fun k => Subtype.ext_iff.trans ?_
    exact Submodule.Quotient.mk_eq_zero (I.restrictScalars K)
  rw [finrank_quotientPiece_eq_finrank_range f fun p => (hf p).trans ⟨fun h => ?_, fun h k =>
    I.mul_mem_left _ h⟩]
  · refine (Submodule.finrank_le _).trans ?_
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  · have key (r : Fin (finrank K (quotientPiece I 1)) → K) :
        (∑ k, r k • q k) * (p : MvPolynomial ι K) ∈ I := by
      rw [Finset.sum_mul]
      refine I.sum_mem fun k _ => ?_
      rw [smul_mul_assoc]
      exact (I.restrictScalars K).smul_mem _ (h k)
    refine hsoc _ ⟨p.2, fun v => ?_⟩
    have h1 := congrArg Subtype.val (b.sum_repr ⟨_, MvPolynomial.X v, isHomogeneous_X K v, rfl⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, ← hqb, ← map_smul, ← map_sum] at h1
    have h2 := (Submodule.Quotient.eq (I.restrictScalars K)).mp h1
    have h4 := I.sub_mem (key fun k => b.repr ⟨_, MvPolynomial.X v, isHomogeneous_X K v, rfl⟩ k)
      (I.mul_mem_right (p : MvPolynomial ι K) h2)
    rwa [← sub_mul, sub_sub_cancel] at h4

end Socle

/-! ### The dimension in the middle degree -/

section Middle

variable {u d : ℕ} {p : Fin u ⊕ Fin u ⊕ Fin 3 → EuclideanSpace ℝ (Fin d)}

/-- The value of the linear form `w_1(v) z_1 + w_2(v) z_2` as a function of `z`. -/
def planeFunctional {ι : Type*} (w₁ w₂ : ι → ℝ) (v : ι) : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
  w₁ v • LinearMap.proj 0 + w₂ v • LinearMap.proj 1

theorem planeFunctional_apply {ι : Type*} (w₁ w₂ : ι → ℝ) (v : ι) (z : Fin 2 → ℝ) :
    planeFunctional w₁ w₂ v z = w₁ v * z 0 + w₂ v * z 1 := rfl

theorem differentiableAt_eval_line (q : MvPolynomial (Fin 2) ℝ) (z y : Fin 2 → ℝ) (t : ℝ) :
    DifferentiableAt ℝ (fun t : ℝ => eval (z + t • y) q) t := by
  induction q using MvPolynomial.induction_on with
  | C r => simp
  | add q r h1 h2 =>
    simp only [map_add]
    exact h1.fun_add h2
  | mul_X q i h =>
    simp only [map_mul, eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact h.fun_mul (by fun_prop)

/-- The products of the linear forms of the three blocks are linearly independent in degree `u`:
`α P_1 + β P_2 + P_3 g = 0` only for `α = β = 0` and `g = 0`. -/
theorem HasFacetFunctionals.eq_zero_of_blockForm_add (h : HasFacetFunctionals p) (hu : 1 ≤ u)
    {w₁ w₂ : Fin u ⊕ Fin u ⊕ Fin 3 → ℝ} {y₀ : Fin u} {z₀ : Fin 3}
    (h1 : w₁ ∈ affineRelations p) (h2 : w₂ ∈ affineRelations p)
    (h3 : w₁ (.inr (.inl y₀)) = 1 ∧ w₁ (.inr (.inr z₀)) = 0 ∧ w₂ (.inr (.inl y₀)) = 0 ∧
      w₂ (.inr (.inr z₀)) = 1) {α β : ℝ} {g : MvPolynomial (Fin 2) ℝ}
    (heq : α • blockForm w₁ w₂ 0 + (β • blockForm w₁ w₂ 1 + blockForm w₁ w₂ 2 * g) = 0) :
    α = 0 ∧ β = 0 ∧ g = 0 := by
  obtain ⟨h3, h4, h5, h6⟩ := h3
  have hrel (k : Fin 3) (i j : Fin u) : ∃ s t r : ℝ, 0 < s ∧ 0 < t ∧ 0 < r ∧
      ∀ z, s * planeFunctional w₁ w₂ (.inl i) z + t * planeFunctional w₁ w₂ (.inr (.inl j)) z +
        r * planeFunctional w₁ w₂ (.inr (.inr k)) z = 0 := by
    obtain ⟨s, t, r, hs, ht, hr, -, h7⟩ := h.exists_relation ⊥ i j k
    refine ⟨s, t, r, hs, ht, hr, fun z => ?_⟩
    simp only [planeFunctional_apply]
    linear_combination z 0 * h7 w₁ h1 + z 1 * h7 w₂ h2
  have h0 (z : Fin 2 → ℝ) (ha : ∀ i, planeFunctional w₁ w₂ (.inl i) z = 0)
      (hb : ∀ j, planeFunctional w₁ w₂ (.inr (.inl j)) z = 0) : z = 0 := by
    have h7 := hb y₀
    rw [planeFunctional_apply, h3, h5, one_mul, zero_mul, add_zero] at h7
    obtain ⟨s, t, r, -, -, hr, h8⟩ := hrel z₀ ⟨0, hu⟩ y₀
    have h9 := h8 z
    rw [ha, hb, mul_zero, mul_zero, zero_add, zero_add, planeFunctional_apply, h4, h6, zero_mul,
      one_mul, zero_add] at h9
    ext i
    fin_cases i
    exacts [h7, (mul_eq_zero.mp h9).resolve_left hr.ne']
  have he (z) (v) : eval z (planeForm w₁ w₂ v) = planeFunctional w₁ w₂ v z := eval_planeForm z v
  have hE (z : Fin 2 → ℝ) := congrArg (eval z) heq
  simp only [map_add, map_mul, smul_eval, blockForm, joinBlock, Finset.prod_map, map_prod, he,
    Fin.prod_univ_three, map_zero, Function.Embedding.inl_apply, Function.Embedding.trans_apply,
    Function.Embedding.inr_apply] at hE
  obtain ⟨hα, hβ⟩ := eq_zero_of_dvd_prod_add_prod hu (hrel 0) (hrel 1) h0 (α := α) (β := β)
    (g := fun z => -eval z (planeForm w₁ w₂ (.inr (.inr 2)) * g))
    (fun z y => (differentiableAt_eval_line _ z y 0).fun_neg) fun z => by
      rw [map_mul, he]
      linear_combination hE z
  refine ⟨hα, hβ, ?_⟩
  rw [hα, hβ, zero_smul, zero_smul, zero_add, zero_add] at heq
  refine (mul_eq_zero.mp heq).resolve_left (Finset.prod_ne_zero_iff.mpr fun v hv => ?_)
  simp only [joinBlock, mem_map, mem_univ, true_and] at hv
  obtain ⟨k, rfl⟩ := hv
  obtain ⟨z, hz⟩ := exists_apply_ne_zero hu (hrel k) h0
  intro h7
  refine hz ?_
  rw [← he]
  change eval z (planeForm w₁ w₂ (Function.Embedding.trans .inr .inr k)) = 0
  rw [h7, map_zero]

/-- **The dimension in the middle degree.** For the join of the boundaries of simplices with `u`,
`u` and `3` vertices and facet functionals the space `A_u` has dimension one. -/
theorem HasFacetFunctionals.finrank_quotientPiece_middle (h : HasFacetFunctionals p) (hu : 3 ≤ u)
    (hd : d = 2 * u) : finrank ℝ (quotientPiece (affineIdeal (joinBoundary u u 3) p) u) = 1 := by
  have hlow := le_finrank_quotientPiece_joinBoundary (p := p) (by omega) (by omega) (by omega)
    (by omega) u
  refine le_antisymm ?_ (by omega)
  obtain ⟨w₁, h1, w₂, h2, h3⟩ := h.exists_affineRelations (by omega) (by omega)
    ⟨0, by omega⟩ 0
  let Θ : ℝ × ℝ × homogeneousSubmodule (Fin 2) ℝ (u - 3) →ₗ[ℝ] MvPolynomial (Fin 2) ℝ :=
    (LinearMap.toSpanSingleton ℝ _ (blockForm w₁ w₂ 0)).coprod
      ((LinearMap.toSpanSingleton ℝ _ (blockForm w₁ w₂ 1)).coprod
        ((LinearMap.mulLeft ℝ (blockForm w₁ w₂ 2)).comp
          (homogeneousSubmodule (Fin 2) ℝ (u - 3)).subtype))
  have hΘ (t) : Θ t = t.1 • blockForm w₁ w₂ 0 + (t.2.1 • blockForm w₁ w₂ 1 +
      blockForm w₁ w₂ 2 * t.2.2.1) := rfl
  have hinj : Function.Injective Θ := by
    refine (injective_iff_map_eq_zero Θ).mpr fun t ht => ?_
    rw [hΘ] at ht
    obtain ⟨h4, h5, h6⟩ := h.eq_zero_of_blockForm_add (by omega) h1 h2 h3 ht
    exact Prod.ext h4 (Prod.ext h5 (Subtype.ext h6))
  have hdeg (j) : (blockForm w₁ w₂ j).IsHomogeneous (![u, u, 3] j) :=
    card_joinBlock (a := u) (b := u) (c := 3) j ▸ blockForm_isHomogeneous w₁ w₂ j
  have hmem (j) : planeSection ⟨0, by omega⟩ 0 (blockForm w₁ w₂ j) ∈
      affineIdeal (joinBoundary u u 3) p := by
    refine Ideal.Quotient.eq_zero_iff_mem.mp ?_
    rw [blockForm, map_prod, map_prod]
    refine Eq.trans (Finset.prod_congr rfl fun v _ => (Ideal.Quotient.eq.mpr
      (h.X_sub_mem (by omega) (joinBoundary u u 3) h1 h2 h3 v)).symm) ?_
    rw [← map_prod]
    refine Ideal.Quotient.eq_zero_iff_mem.mpr (prod_X_mem_faceFormIdeal fun h' => ?_)
    exact (mem_augFaces_joinBoundary_iff_forall (by omega) (by omega) (by omega)).mp h' j subset_rfl
  have hup := finrank_quotientPiece_add_le
    (h.X_sub_mem (by omega) (joinBoundary u u 3) h1 h2 h3) (n := u) (N := LinearMap.range Θ) ?_ ?_
  · rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, Module.finrank_prod,
      Module.finrank_self, finrank_homogeneousSubmodule_two] at hup
    omega
  · rintro _ ⟨⟨α, β, g⟩, rfl⟩
    rw [hΘ]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (hdeg 0)) (Submodule.add_mem _
      (Submodule.smul_mem _ _ (hdeg 1)) ?_)
    have h4 := (hdeg 2).mul g.2
    change (blockForm w₁ w₂ 2 * g.1).IsHomogeneous (3 + (u - 3)) at h4
    rwa [show 3 + (u - 3) = u by omega] at h4
  · rintro _ ⟨⟨α, β, g⟩, rfl⟩
    rw [hΘ, map_add, map_add, map_smul, map_smul, map_mul]
    set I := affineIdeal (joinBoundary u u 3) p
    exact I.add_mem ((I.restrictScalars ℝ).smul_mem _ (hmem 0))
      (I.add_mem ((I.restrictScalars ℝ).smul_mem _ (hmem 1)) (I.mul_mem_right _ (hmem 2)))

end Middle

/-! ### The quotient rings that are not level -/

section NotLevel

variable {u d : ℕ} {p : Fin u ⊕ Fin u ⊕ Fin 3 → EuclideanSpace ℝ (Fin d)}

/-- **A socle element below the middle degree.** If `dim A_1 ≤ 2` and `dim A_u ≤ 1` for the join of
the boundaries of simplices with `u`, `u` and `3` vertices, `u ≥ 3`, then the socle of `A` is not
zero in degree `u - 1`. -/
theorem exists_isSocle_joinBoundary (hu : 3 ≤ u) (hd : d = 2 * u)
    (h1 : finrank ℝ (quotientPiece (affineIdeal (joinBoundary u u 3) p) 1) ≤ 2)
    (h2 : finrank ℝ (quotientPiece (affineIdeal (joinBoundary u u 3) p) u) ≤ 1) :
    ∃ q, IsSocle (affineIdeal (joinBoundary u u 3) p) (u - 1) q ∧
      q ∉ affineIdeal (joinBoundary u u 3) p := by
  by_contra! h
  have h3 := finrank_quotientPiece_le_mul_succ h
  rw [show u - 1 + 1 = u by omega] at h3
  have h4 := le_finrank_quotientPiece_joinBoundary (p := p) (by omega) (by omega) (by omega)
    (by omega) (u - 1)
  have h5 := h3.trans (Nat.mul_le_mul h1 h2)
  omega

/-- A quotient whose socle is not zero in degree `u - 1` and whose part of degree `u` is not zero
is not level. For the joins the second condition holds for all `p`. -/
theorem not_isLevel_joinBoundary (hu : 3 ≤ u) (hd : d = 2 * u)
    (h : ∃ q, IsSocle (affineIdeal (joinBoundary u u 3) p) (u - 1) q ∧
      q ∉ affineIdeal (joinBoundary u u 3) p) :
    ¬ ∃ s, IsLevel (affineIdeal (joinBoundary u u 3) p) s := by
  rintro ⟨s, hs⟩
  obtain ⟨q, hq, hqI⟩ := h
  have h1 : s < u := by
    by_contra! h1
    exact hqI (hs.mem_of_isSocle (u - 1) (by omega) q hq)
  have h2 := le_finrank_quotientPiece_joinBoundary (p := p) (by omega) (by omega) (by omega)
    (by omega) u
  have h3 : quotientPiece (affineIdeal (joinBoundary u u 3) p) u = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨r, hr, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr (hs.mem_of_lt u h1 r hr)
  rw [h3, finrank_bot] at h2
  omega

/-- The condition of Conjecture 6.7 of arXiv:2604.16905: a nonzero socle element of degree `i` gives
an affine `i`-stress that is not a linear combination of derivatives of `(i+1)`-stresses. -/
theorem affineStress_ne_span_pderiv {ι : Type*} [Fintype ι] {L : PreAbstractSimplicialComplex ι}
    {p : ι → EuclideanSpace ℝ (Fin d)} {i : ℕ}
    (h : ∃ q, IsSocle (affineIdeal L p) i q ∧ q ∉ affineIdeal L p) :
    affineStress L (affineRows p) i ≠
      Submodule.span ℝ {η | ∃ ω ∈ affineStress L (affineRows p) (i + 1), ∃ v, η = pderiv v ω} := by
  intro h1
  rw [affineStress_eq_span_pderiv_iff, soclePiece, Submodule.eq_bot_iff] at h1
  obtain ⟨q, hq, hqI⟩ := h
  exact hqI ((Submodule.Quotient.mk_eq_zero _).mp (h1 _ ⟨q, hq, rfl⟩))

/-- **Generic embeddings.** There is a polynomial `q` with rational coefficients in the coordinates
of the points, which is not zero at the points `joinVertex (2u) u u 3`, such that for every map `p`
with `q(p) ≠ 0` the socle of the quotient ring of the join of the boundaries of simplices with `u`,
`u` and `3` vertices is not zero in degree `u - 1`, and the ring is not level. -/
theorem exists_polynomial_not_isLevel (hu : 3 ≤ u) :
    ∃ q : MvPolynomial ((Fin u ⊕ Fin u ⊕ Fin 3) × Fin (2 * u)) ℚ,
      aeval (fun x => joinVertex (2 * u) u u 3 x.1 x.2) q ≠ 0 ∧
      ∀ p : Fin u ⊕ Fin u ⊕ Fin 3 → EuclideanSpace ℝ (Fin (2 * u)),
        aeval (fun x : (Fin u ⊕ Fin u ⊕ Fin 3) × Fin (2 * u) => p x.1 x.2) q ≠ 0 →
          (∃ f, IsSocle (affineIdeal (joinBoundary u u 3) p) (u - 1) f ∧
            f ∉ affineIdeal (joinBoundary u u 3) p) ∧
          ¬ ∃ s, IsLevel (affineIdeal (joinBoundary u u 3) p) s := by
  have h : HasFacetFunctionals (joinVertex (2 * u) u u 3) :=
    (isNaturalEmbedding_joinVertex (by omega) (by omega) (by omega)
      (by omega)).hasFacetFunctionals (by omega) (by omega) (by omega) (by omega)
  obtain ⟨q₁, h1, h2⟩ := exists_polynomial_finrank_quotientPiece_le (L := joinBoundary u u 3)
    (joinVertex (2 * u) u u 3) 1
  obtain ⟨q₂, h3, h4⟩ := exists_polynomial_finrank_quotientPiece_le (L := joinBoundary u u 3)
    (joinVertex (2 * u) u u 3) u
  refine ⟨q₁ * q₂, ?_, fun p hp => ?_⟩
  · rw [map_mul]
    exact mul_ne_zero h1 h3
  · rw [map_mul] at hp
    have h5 := exists_isSocle_joinBoundary hu rfl
      ((h2 p (left_ne_zero_of_mul hp)).trans (h.finrank_quotientPiece_one_le (by omega) (by omega)
        (by omega) (by omega) _))
      ((h4 p (right_ne_zero_of_mul hp)).trans (h.finrank_quotientPiece_middle hu rfl).le)
    exact ⟨h5, not_isLevel_joinBoundary hu rfl h5⟩

/-- **Corollary 6.9 of arXiv:2604.16905.** For every `u ≥ 3` there is a sphere `L` in the class
`S(u, 2u - 1)`, the join `∂σ^{u-1} * ∂σ^{u-1} * ∂σ^2`, that is the boundary complex of a simplicial
polytope in `ℝ^{2u}` with the origin in the interior, and such that the following holds for all
natural embeddings `p` in `ℝ^{2u}`, for all simplicial polytopes `P` with boundary complex `L`, and
for all generic `p`, that is, with coordinates that are algebraically independent over the rational
numbers.

* The socle of the quotient ring `A` of `(L, p)` contains a nonzero element of degree `u - 1`.
* The ring `A` is not level, for any socle degree.
* Not every affine `(u-1)`-stress is a linear combination of partial derivatives of affine
  `u`-stresses, so that the condition of Conjecture 6.7 is not satisfied. -/
theorem exists_sphere_not_isLevel (hu : 3 ≤ u) :
    ∃ L : PreAbstractSimplicialComplex (Fin u ⊕ Fin u ⊕ Fin 3),
      IsSphereInClass (ZMod 2) u (2 * u - 1) L ∧
      (∃ (P : Set (EuclideanSpace ℝ (Fin (2 * u))))
        (p : Fin u ⊕ Fin u ⊕ Fin 3 → EuclideanSpace ℝ (Fin (2 * u))),
          IsNaturalEmbedding L P p ∧ 0 ∈ interior P) ∧
      ∀ p : Fin u ⊕ Fin u ⊕ Fin 3 → EuclideanSpace ℝ (Fin (2 * u)),
        ((∃ P, IsNaturalEmbedding L P p) ∨ AlgebraicIndependent ℚ
          fun x : (Fin u ⊕ Fin u ⊕ Fin 3) × Fin (2 * u) => p x.1 x.2) →
        (∃ q, IsSocle (affineIdeal L p) (u - 1) q ∧ q ∉ affineIdeal L p) ∧
        (¬ ∃ s, IsLevel (affineIdeal L p) s) ∧
        affineStress L (affineRows p) (u - 1) ≠ Submodule.span ℝ
          {η | ∃ ω ∈ affineStress L (affineRows p) u, ∃ v, η = pderiv v ω} := by
  refine ⟨joinBoundary u u 3, isSphereInClass_joinBoundary _ (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega), ⟨_, _,
      isNaturalEmbedding_joinVertex (by omega) (by omega) (by omega) (by omega),
      zero_mem_interior_joinPolytope (by omega) (by omega) (by omega) (by omega)⟩, fun p hp => ?_⟩
  suffices h : (∃ q, IsSocle (affineIdeal (joinBoundary u u 3) p) (u - 1) q ∧
      q ∉ affineIdeal (joinBoundary u u 3) p) by
    refine ⟨h, not_isLevel_joinBoundary hu rfl h, ?_⟩
    have h1 := affineStress_ne_span_pderiv h
    rwa [show u - 1 + 1 = u by omega] at h1
  rcases hp with ⟨P, hP⟩ | hp
  · have h := hP.hasFacetFunctionals (by omega) (by omega) (by omega) (by omega)
    exact exists_isSocle_joinBoundary hu rfl
      (h.finrank_quotientPiece_one_le (by omega) (by omega) (by omega) (by omega) _)
      (h.finrank_quotientPiece_middle hu rfl).le
  · obtain ⟨q, hq, h⟩ := exists_polynomial_not_isLevel hu
    refine (h p fun h0 => hq ?_).1
    rw [algebraicIndependent_iff.mp hp q h0, map_zero]

end NotLevel

end TopComb.GNumbers
