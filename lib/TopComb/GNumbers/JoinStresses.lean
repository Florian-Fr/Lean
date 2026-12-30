module

public import TopComb.GNumbers.AffineStresses
public import TopComb.GNumbers.JoinPolytopes
import TopComb.RealAlg.HarmonicPolynomials

/-!
# The quotient rings of the joins of three boundaries of simplices

Let `L = joinBoundary a b c` with `d + 3 = a + b + c` for a map `p` of the vertices to `ℝ^d`, and
let `A` be the quotient of the polynomial ring by `affineIdeal L p`. The vectors `w` with
`∑ w_v p(v) = 0` and `∑ w_v = 0` form a space of dimension at least two. Two linearly independent
vectors `w_1, w_2` of this space define a map `x_v ↦ w_1(v) z_1 + w_2(v) z_2` of the polynomial ring
onto a polynomial ring in two variables.

* `TopComb.GNumbers.le_finrank_quotientPiece_joinBoundary`: **for every `p`**,
  `n + 1 ≤ dim A_n + (n + 1 - a) + (n + 1 - b) + (n + 1 - c)` with truncated subtraction.
* `TopComb.GNumbers.HasFacetFunctionals`: for one vertex in each block there is an affine functional
  that is positive at the three vertices and zero at all others. Natural embeddings have this
  property.
* `TopComb.GNumbers.finrank_quotientPiece_add_le`: with facet functionals the ring `A` is generated
  by the variables of two vertices, and `dim A_n ≤ n + 1 - dim N` for each space `N` of forms of
  degree `n` in two variables that are mapped into the ideal.
* `TopComb.GNumbers.HasFacetFunctionals.finrank_quotientPiece_one_le`: `dim A_1 ≤ 2`.

## References

* I. Novik, H. Zheng, *Lower bounds on the g-numbers of spheres without large missing faces*,
  arXiv:2604.16905.
-/

@[expose] public section

open MvPolynomial PreAbstractSimplicialComplex TopComb.GTheorem TopComb.Polytope Convex Finset
open Module (finrank)

namespace TopComb.GNumbers

/-! ### The affine relations of the points -/

section Relations

variable {ι : Type*} [Fintype ι] {d : ℕ}

/-- The vectors `w` with `∑ w_v p(v) = 0` and `∑ w_v = 0`. -/
def affineRelations (p : ι → EuclideanSpace ℝ (Fin d)) : Submodule ℝ (ι → ℝ) :=
  LinearMap.ker (Matrix.mulVecLin (Matrix.of (affineRows p)))

variable {p : ι → EuclideanSpace ℝ (Fin d)} {w w₁ w₂ : ι → ℝ}

theorem mem_affineRelations : w ∈ affineRelations p ↔ ∀ r, ∑ v, affineRows p r v * w v = 0 := by
  rw [affineRelations, LinearMap.mem_ker, funext_iff]
  rfl

theorem sum_mul_eq_zero_of_mem_affineRelations (hw : w ∈ affineRelations p)
    (l : StrongDual ℝ (EuclideanSpace ℝ (Fin d))) (r : ℝ) : ∑ v, (l (p v) + r) * w v = 0 := by
  rw [mem_affineRelations] at hw
  have h1 : ∑ v, w v • p v = 0 := by
    ext j
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) (hw (some j))
    exact mul_comm _ _
  have h2 : ∑ v, w v = 0 := by simpa [affineRows] using hw none
  have h3 := congrArg l h1
  rw [map_sum, map_zero] at h3
  simp only [map_smul, smul_eq_mul] at h3
  simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, h2, mul_zero, add_zero]
  rw [← h3]
  exact Finset.sum_congr rfl fun v _ => mul_comm _ _

/-- There are at least `|ι| - (d + 1)` linearly independent relations. -/
theorem card_le_finrank_affineRelations :
    Fintype.card ι ≤ finrank ℝ (affineRelations p) + (d + 1) := by
  have h1 := (Matrix.mulVecLin (Matrix.of (affineRows p))).finrank_range_add_finrank_ker
  have h2 := Submodule.finrank_le (LinearMap.range (Matrix.mulVecLin (Matrix.of (affineRows p))))
  rw [Module.finrank_fintype_fun_eq_card] at h1 h2
  rw [Fintype.card_option, Fintype.card_fin] at h2
  change _ ≤ finrank ℝ (LinearMap.ker (Matrix.mulVecLin (Matrix.of (affineRows p)))) + (d + 1)
  omega

/-- The linear form `w_1(v) z_1 + w_2(v) z_2`. -/
noncomputable def planeForm (w₁ w₂ : ι → ℝ) (v : ι) : MvPolynomial (Fin 2) ℝ :=
  C (w₁ v) * MvPolynomial.X 0 + C (w₂ v) * MvPolynomial.X 1

/-- The map `x_v ↦ w_1(v) z_1 + w_2(v) z_2`. -/
noncomputable def planeMap (w₁ w₂ : ι → ℝ) : MvPolynomial ι ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
  aeval (planeForm w₁ w₂)

omit [Fintype ι] in
theorem planeForm_isHomogeneous (v : ι) : (planeForm w₁ w₂ v).IsHomogeneous 1 :=
  (IsHomogeneous.C_mul (isHomogeneous_X _ _) _).add (IsHomogeneous.C_mul (isHomogeneous_X _ _) _)

omit [Fintype ι] in
theorem planeMap_X (v : ι) : planeMap w₁ w₂ (MvPolynomial.X v) = planeForm w₁ w₂ v := aeval_X _ _

omit [Fintype ι] in
theorem planeMap_isHomogeneous {f : MvPolynomial ι ℝ} {n : ℕ} (hf : f.IsHomogeneous n) :
    (planeMap w₁ w₂ f).IsHomogeneous n := by
  have := hf.aeval (planeForm w₁ w₂) planeForm_isHomogeneous
  rwa [one_mul] at this

theorem planeMap_row (h1 : w₁ ∈ affineRelations p) (h2 : w₂ ∈ affineRelations p)
    (r : Option (Fin d)) : planeMap w₁ w₂ (∑ v, C (affineRows p r v) * MvPolynomial.X v) = 0 := by
  have h : ∀ v, planeMap w₁ w₂ (C (affineRows p r v) * MvPolynomial.X v) =
      C (affineRows p r v * w₁ v) * MvPolynomial.X 0 +
        C (affineRows p r v * w₂ v) * MvPolynomial.X 1 := fun v => by
    rw [map_mul, planeMap_X, planeForm, planeMap, aeval_C, C_mul, C_mul]
    change C _ * _ = _
    ring
  rw [map_sum, Finset.sum_congr rfl fun v _ => h v, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, ← map_sum, ← map_sum, mem_affineRelations.mp h1, mem_affineRelations.mp h2]
  simp

omit [Fintype ι] in
theorem eval_planeForm (z : Fin 2 → ℝ) (v : ι) :
    eval z (planeForm w₁ w₂ v) = w₁ v * z 0 + w₂ v * z 1 := by
  simp [planeForm]

end Relations

/-! ### The lower bound -/

section LowerBound

/-- The component of degree `n` of a product with a homogeneous polynomial. -/
theorem homogeneousComponent_mul_of_isHomogeneous {σ R : Type*} [CommSemiring R]
    {P : MvPolynomial σ R} {k : ℕ} (hP : P.IsHomogeneous k) (n : ℕ) (q : MvPolynomial σ R) :
    homogeneousComponent n (P * q) =
      if k ≤ n then P * homogeneousComponent (n - k) q else 0 := by
  induction q using MvPolynomial.induction_on' with
  | monomial m r =>
    have h : (monomial m r).IsHomogeneous m.degree := isHomogeneous_monomial r rfl
    rw [homogeneousComponent_of_mem (hP.mul h), homogeneousComponent_of_mem h]
    split_ifs <;> first | rfl | omega | simp
  | add q r h1 h2 =>
    rw [mul_add, map_add, h1, h2, map_add]
    split_ifs
    · rw [mul_add]
    · rw [add_zero]

theorem finrank_homogeneousSubmodule_two (n : ℕ) :
    finrank ℝ (homogeneousSubmodule (Fin 2) ℝ n) = n + 1 := by
  rw [Harmonic.finrank_homogeneousSubmodule, Fintype.card_fin, Nat.multichoose_two]

variable {a b c d : ℕ} {p : Fin a ⊕ Fin b ⊕ Fin c → EuclideanSpace ℝ (Fin d)}

/-- The products of the linear forms of a block. -/
noncomputable def blockForm (w₁ w₂ : Fin a ⊕ Fin b ⊕ Fin c → ℝ) (j : Fin 3) :
    MvPolynomial (Fin 2) ℝ :=
  ∏ v ∈ joinBlock a b c j, planeForm w₁ w₂ v

theorem blockForm_isHomogeneous (w₁ w₂ : Fin a ⊕ Fin b ⊕ Fin c → ℝ) (j : Fin 3) :
    (blockForm w₁ w₂ j).IsHomogeneous (joinBlock a b c j).card := by
  have h := IsHomogeneous.prod (joinBlock a b c j) (planeForm w₁ w₂) (fun _ => 1)
    fun v _ => planeForm_isHomogeneous v
  rwa [sum_const, smul_eq_mul, mul_one] at h

/-- The multiples of degree `n` of the product of the linear forms of a block. -/
noncomputable def blockMultiples (w₁ w₂ : Fin a ⊕ Fin b ⊕ Fin c → ℝ) (n : ℕ) (j : Fin 3) :
    Submodule ℝ (MvPolynomial (Fin 2) ℝ) :=
  if (joinBlock a b c j).card ≤ n then
    (homogeneousSubmodule (Fin 2) ℝ (n - (joinBlock a b c j).card)).map
      (LinearMap.mulLeft ℝ (blockForm w₁ w₂ j)) else ⊥

instance (w₁ w₂ : Fin a ⊕ Fin b ⊕ Fin c → ℝ) (n : ℕ) (j : Fin 3) :
    FiniteDimensional ℝ (blockMultiples w₁ w₂ n j) := by
  by_cases h : (joinBlock a b c j).card ≤ n
  · rw [blockMultiples, ite_eq_left h]
    exact Module.Finite.map _ _
  · rw [blockMultiples, ite_eq_right h]
    infer_instance

theorem finrank_blockMultiples_le (w₁ w₂ : Fin a ⊕ Fin b ⊕ Fin c → ℝ) (n : ℕ) (j : Fin 3) :
    finrank ℝ (blockMultiples w₁ w₂ n j) ≤ n + 1 - ![a, b, c] j := by
  rw [← card_joinBlock j]
  by_cases h : (joinBlock a b c j).card ≤ n
  · rw [blockMultiples, ite_eq_left h]
    refine (Submodule.finrank_map_le (LinearMap.mulLeft ℝ (blockForm w₁ w₂ j))
      (homogeneousSubmodule (Fin 2) ℝ (n - (joinBlock a b c j).card))).trans ?_
    rw [finrank_homogeneousSubmodule_two]
    omega
  · rw [blockMultiples, ite_eq_right h, finrank_bot]
    exact Nat.zero_le _

/-- **The lower bound for the dimensions.** For every map `p` of the vertices of
`joinBoundary a b c` to `ℝ^d`, `d + 3 = a + b + c`, the dimension of `A_n` is at least
`n + 1 - (n + 1 - a) - (n + 1 - b) - (n + 1 - c)`, where a negative difference `n + 1 - a` is
replaced by zero. -/
theorem le_finrank_quotientPiece_joinBoundary (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : d + 3 = a + b + c) (n : ℕ) :
    n + 1 ≤ finrank ℝ (quotientPiece (affineIdeal (joinBoundary a b c) p) n) +
      ((n + 1 - a) + (n + 1 - b) + (n + 1 - c)) := by
  -- two linearly independent relations and a dual pair of vectors
  have hW : 2 ≤ finrank ℝ (affineRelations p) := by
    have := card_le_finrank_affineRelations (p := p)
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    omega
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank hW
  have hf' : LinearIndependent ℝ (fun i => (f i : Fin a ⊕ Fin b ⊕ Fin c → ℝ)) :=
    hf.map' (affineRelations p).subtype (Submodule.ker_subtype _)
  obtain ⟨e, he⟩ : ∃ e : Fin 2 → Fin a ⊕ Fin b ⊕ Fin c → ℝ,
      ∀ i j, ∑ v, e i v * (f j : Fin a ⊕ Fin b ⊕ Fin c → ℝ) v = if j = i then 1 else 0 := by
    obtain ⟨g, hg⟩ := (Fintype.linearCombination ℝ
      fun i => (f i : Fin a ⊕ Fin b ⊕ Fin c → ℝ)).exists_leftInverse_of_injective
        (LinearMap.ker_eq_bot.mpr (linearIndependent_iff_injective_fintypeLinearCombination.mp hf'))
    refine ⟨fun i v => g (Pi.single v 1) i, fun i j => ?_⟩
    have h1 := congrFun (LinearMap.congr_fun hg (Pi.single j 1)) i
    rw [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul,
      LinearMap.id_apply, Pi.single_apply] at h1
    rw [if_congr eq_comm rfl rfl, ← h1]
    conv_rhs => rw [← Finset.univ_sum_single (f j : Fin a ⊕ Fin b ⊕ Fin c → ℝ), map_sum,
      Finset.sum_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [show (Pi.single v ((f j : Fin a ⊕ Fin b ⊕ Fin c → ℝ) v) : Fin a ⊕ Fin b ⊕ Fin c → ℝ) =
      (f j : Fin a ⊕ Fin b ⊕ Fin c → ℝ) v • Pi.single v 1 by
        rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  set w₁ : Fin a ⊕ Fin b ⊕ Fin c → ℝ := (f 0).1
  set w₂ : Fin a ⊕ Fin b ⊕ Fin c → ℝ := (f 1).1
  let η : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin a ⊕ Fin b ⊕ Fin c) ℝ :=
    aeval fun i => ∑ v, C (e i v) * MvPolynomial.X v
  have hη (t) : planeMap w₁ w₂ (η t) = t := by
    have h : (planeMap w₁ w₂).comp η = AlgHom.id ℝ _ := by
      refine algHom_ext fun i => ?_
      have h1 (v) : planeMap w₁ w₂ (C (e i v) * MvPolynomial.X v) =
          C (e i v * w₁ v) * MvPolynomial.X 0 + C (e i v * w₂ v) * MvPolynomial.X 1 := by
        rw [map_mul, planeMap_X, planeForm, planeMap, aeval_C, C_mul, C_mul]
        change C _ * _ = _
        ring
      rw [AlgHom.comp_apply, aeval_X, map_sum, Finset.sum_congr rfl fun v _ => h1 v,
        Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← map_sum, ← map_sum, he i 0,
        he i 1]
      fin_cases i <;> simp
    exact DFunLike.congr_fun h t
  have hηn {t} (ht : t ∈ homogeneousSubmodule (Fin 2) ℝ n) :
      η t ∈ homogeneousSubmodule (Fin a ⊕ Fin b ⊕ Fin c) ℝ n := by
    have := IsHomogeneous.aeval ht (fun i => ∑ v, C (e i v) * MvPolynomial.X v) (n := 1) fun i =>
      IsHomogeneous.sum _ _ _ fun v _ => IsHomogeneous.C_mul (isHomogeneous_X _ _) _
    rwa [one_mul] at this
  -- the quotient by the multiples of the three products
  let M := blockMultiples w₁ w₂ n
  let N := M 0 ⊔ M 1 ⊔ M 2
  have hMN (j) : M j ≤ N := by
    fin_cases j
    exacts [le_sup_left.trans le_sup_left, le_sup_right.trans le_sup_left, le_sup_right]
  let φ : MvPolynomial (Fin a ⊕ Fin b ⊕ Fin c) ℝ →ₗ[ℝ] MvPolynomial (Fin 2) ℝ ⧸ N :=
    N.mkQ ∘ₗ homogeneousComponent n ∘ₗ (planeMap w₁ w₂).toLinearMap
  have hφ (q) : φ q = N.mkQ (homogeneousComponent n (planeMap w₁ w₂ q)) := rfl
  have hφI : (affineIdeal (joinBoundary a b c) p).restrictScalars ℝ ≤ LinearMap.ker φ := by
    intro q hq
    refine eq_zero_of_mem_faceFormIdeal φ (fun m hm => ?_) (fun m r => ?_) hq
    · rw [mem_augFaces_joinBoundary_iff_forall ha hb hc, not_forall] at hm
      obtain ⟨j, hj⟩ := hm
      obtain ⟨q, hq⟩ := prod_X_dvd_monomial (R := ℝ) (not_not.mp hj)
      have h1 : planeMap w₁ w₂ (monomial m 1) = blockForm w₁ w₂ j * planeMap w₁ w₂ q := by
        rw [hq, map_mul, map_prod, blockForm]
        exact congrArg (· * _) (Finset.prod_congr rfl fun v _ => planeMap_X v)
      rw [hφ, h1, homogeneousComponent_mul_of_isHomogeneous (blockForm_isHomogeneous _ _ j)]
      refine (Submodule.Quotient.mk_eq_zero N).mpr ?_
      split_ifs with h
      · refine hMN j ?_
        change _ ∈ blockMultiples w₁ w₂ n j
        rw [blockMultiples, ite_eq_left h]
        exact ⟨_, homogeneousComponent_mem _ _, rfl⟩
      · exact N.zero_mem
    · rw [hφ, map_mul, planeMap_row (f 0).2 (f 1).2, mul_zero, map_zero, map_zero]
  -- the comparison of the dimensions
  have h1 : (homogeneousSubmodule (Fin 2) ℝ n).map N.mkQ ≤
      (quotientPiece (affineIdeal (joinBoundary a b c) p) n).map
        (Submodule.liftQ _ φ hφI) := by
    rw [quotientPiece, ← Submodule.map_comp, Submodule.liftQ_mkQ]
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨η t, hηn ht, ?_⟩
    rw [hφ, hη, homogeneousComponent_eq_self ht]
  have h2 := (Submodule.finrank_mono h1).trans (Submodule.finrank_map_le _ _)
  let g := N.mkQ.domRestrict (homogeneousSubmodule (Fin 2) ℝ n)
  have h3 := g.finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, finrank_homogeneousSubmodule_two] at h3
  have h4 : finrank ℝ (LinearMap.ker g) ≤ finrank ℝ N := by
    refine LinearMap.finrank_le_finrank_of_injective
      (f := ((homogeneousSubmodule (Fin 2) ℝ n).subtype.comp (LinearMap.ker g).subtype).codRestrict
        N fun t => (Submodule.Quotient.mk_eq_zero N).mp t.2) fun s t hst => ?_
    have h5 := congrArg (fun q : N => (q : MvPolynomial (Fin 2) ℝ)) hst
    exact Subtype.ext (Subtype.ext h5)
  have h5 := (Submodule.finrank_add_le_finrank_add_finrank (M 0 ⊔ M 1) (M 2)).trans
    (Nat.add_le_add_right (Submodule.finrank_add_le_finrank_add_finrank (M 0) (M 1)) _)
  have h6 : finrank ℝ (M 0) ≤ n + 1 - a := finrank_blockMultiples_le w₁ w₂ n 0
  have h7 : finrank ℝ (M 1) ≤ n + 1 - b := finrank_blockMultiples_le w₁ w₂ n 1
  have h8 : finrank ℝ (M 2) ≤ n + 1 - c := finrank_blockMultiples_le w₁ w₂ n 2
  change finrank ℝ N ≤ _ at h5
  omega

end LowerBound

/-! ### The upper bounds -/

section UpperBound

variable {a b c d : ℕ}

/-- For one vertex in each of the three blocks there is an affine functional that is positive at the
three points and zero at all other points. -/
def HasFacetFunctionals (p : Fin a ⊕ Fin b ⊕ Fin c → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ t : Fin a × Fin b × Fin c, ∃ (l : StrongDual ℝ (EuclideanSpace ℝ (Fin d))) (r : ℝ),
    (∀ v ∈ joinTransversal t, 0 < l (p v) + r) ∧ ∀ v ∉ joinTransversal t, l (p v) + r = 0

variable {p : Fin a ⊕ Fin b ⊕ Fin c → EuclideanSpace ℝ (Fin d)}

/-- Natural embeddings have facet functionals. -/
theorem IsNaturalEmbedding.hasFacetFunctionals (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hn : 4 ≤ a + b + c) {P : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsNaturalEmbedding (joinBoundary a b c) P p) : HasFacetFunctionals p :=
  h.exists_facet_functional ha hb hc hn

/-- A facet functional gives a relation of the three variables with positive coefficients. -/
theorem HasFacetFunctionals.exists_relation (h : HasFacetFunctionals p)
    (L : PreAbstractSimplicialComplex (Fin a ⊕ Fin b ⊕ Fin c)) (x : Fin a) (y : Fin b) (z : Fin c) :
    ∃ s t r : ℝ, 0 < s ∧ 0 < t ∧ 0 < r ∧
      C s * MvPolynomial.X (.inl x) + C t * MvPolynomial.X (.inr (.inl y)) +
        C r * MvPolynomial.X (.inr (.inr z)) ∈ affineIdeal L p ∧
      ∀ w ∈ affineRelations p, s * w (.inl x) + t * w (.inr (.inl y)) + r * w (.inr (.inr z)) = 0
      := by
  obtain ⟨l, r, hpos, hzero⟩ := h (x, y, z)
  refine ⟨l (p (.inl x)) + r, l (p (.inr (.inl y))) + r, l (p (.inr (.inr z))) + r,
    hpos _ (by simp [joinTransversal]), hpos _ (by simp [joinTransversal]),
    hpos _ (by simp [joinTransversal]), ?_, fun w hw => ?_⟩
  · have h1 := sum_mem_affineIdeal (L := L) (p := p) l.toLinearMap r
    rw [← Finset.sum_subset (subset_univ (joinTransversal (x, y, z))) fun v _ hv => ?_,
      joinTransversal, Finset.sum_insert (by simp), Finset.sum_pair (by simp), ← add_assoc] at h1
    · exact h1
    · change C (l (p v) + r) * _ = _
      rw [hzero v hv, C_0, zero_mul]
  · have h1 := sum_mul_eq_zero_of_mem_affineRelations hw l r
    rwa [← Finset.sum_subset (subset_univ (joinTransversal (x, y, z))) fun v _ hv => by
        rw [hzero v hv, zero_mul],
      joinTransversal, Finset.sum_insert (by simp), Finset.sum_pair (by simp), ← add_assoc] at h1

/-- A property that holds for the third vertex of each transversal if it holds for two of the
vertices holds for all vertices if it holds for one vertex of the second and one of the third
block. -/
theorem forall_of_two_of_three {Q : Fin a ⊕ Fin b ⊕ Fin c → Prop} (ha : 1 ≤ a) {y₀ : Fin b}
    {z₀ : Fin c} (h1 : ∀ x y z, Q (.inr (.inl y)) → Q (.inr (.inr z)) → Q (.inl x))
    (h2 : ∀ x y z, Q (.inl x) → Q (.inr (.inr z)) → Q (.inr (.inl y)))
    (h3 : ∀ x y z, Q (.inl x) → Q (.inr (.inl y)) → Q (.inr (.inr z)))
    (hy : Q (.inr (.inl y₀))) (hz : Q (.inr (.inr z₀))) (v) : Q v := by
  have hx (x) : Q (.inl x) := h1 x y₀ z₀ hy hz
  rcases v with x | y | z
  exacts [hx x, h2 ⟨0, ha⟩ y z₀ (hx _) hz, h3 ⟨0, ha⟩ y₀ z (hx _) hy]

/-- The two relations with prescribed values at one vertex of the second and one vertex of the third
block. -/
theorem HasFacetFunctionals.exists_affineRelations (h : HasFacetFunctionals p) (ha : 1 ≤ a)
    (hd : d + 3 = a + b + c) (y₀ : Fin b) (z₀ : Fin c) :
    ∃ w₁ ∈ affineRelations p, ∃ w₂ ∈ affineRelations p, w₁ (.inr (.inl y₀)) = 1 ∧
      w₁ (.inr (.inr z₀)) = 0 ∧ w₂ (.inr (.inl y₀)) = 0 ∧ w₂ (.inr (.inr z₀)) = 1 := by
  let f : affineRelations p →ₗ[ℝ] ℝ × ℝ :=
    ((LinearMap.proj (.inr (.inl y₀))).prod (LinearMap.proj (.inr (.inr z₀)))) ∘ₗ
      (affineRelations p).subtype
  have hf (w) : f w = (w.1 (.inr (.inl y₀)), w.1 (.inr (.inr z₀))) := rfl
  have hinj : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).mpr fun w hw => ?_
    rw [hf, Prod.mk_eq_zero] at hw
    refine Subtype.ext (funext (forall_of_two_of_three (Q := fun v => w.1 v = 0) ha ?_ ?_ ?_
      hw.1 hw.2))
    all_goals
      intro x y z h1 h2
      obtain ⟨s, t, r, hs, ht, hr, -, h3⟩ := h.exists_relation ⊥ x y z
      have h4 := h3 w.1 w.2
      simp only [h1, h2, mul_zero, zero_add, add_zero] at h4
      first
        | exact (mul_eq_zero.mp h4).resolve_left hs.ne'
        | exact (mul_eq_zero.mp h4).resolve_left ht.ne'
        | exact (mul_eq_zero.mp h4).resolve_left hr.ne'
  have h1 := LinearMap.finrank_le_finrank_of_injective hinj
  have h2 := card_le_finrank_affineRelations (p := p)
  simp only [Fintype.card_sum, Fintype.card_fin] at h2
  rw [Module.finrank_prod, Module.finrank_self] at h1
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f)
    (by rw [Module.finrank_prod, Module.finrank_self]; omega)).mp hinj
  obtain ⟨w₁, h3⟩ := hsurj (1, 0)
  obtain ⟨w₂, h4⟩ := hsurj (0, 1)
  rw [hf, Prod.mk.injEq] at h3 h4
  exact ⟨w₁, w₁.2, w₂, w₂.2, h3.1, h3.2, h4.1, h4.2⟩

/-- The map `z_1 ↦ x_{y₀}`, `z_2 ↦ x_{z₀}`. -/
noncomputable def planeSection (y₀ : Fin b) (z₀ : Fin c) :
    MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin a ⊕ Fin b ⊕ Fin c) ℝ :=
  aeval ![MvPolynomial.X (.inr (.inl y₀)), MvPolynomial.X (.inr (.inr z₀))]

variable {w₁ w₂ : Fin a ⊕ Fin b ⊕ Fin c → ℝ} {y₀ : Fin b} {z₀ : Fin c}

theorem planeSection_planeForm (v : Fin a ⊕ Fin b ⊕ Fin c) :
    planeSection (a := a) y₀ z₀ (planeForm w₁ w₂ v) =
      C (w₁ v) * MvPolynomial.X (.inr (.inl y₀)) + C (w₂ v) * MvPolynomial.X (.inr (.inr z₀)) := by
  simp [planeSection, planeForm, algebraMap_eq]

/-- Modulo the ideal, each variable is the combination of `x_{y₀}` and `x_{z₀}` that is given by the
two relations. -/
theorem HasFacetFunctionals.X_sub_mem (h : HasFacetFunctionals p) (ha : 1 ≤ a)
    (L : PreAbstractSimplicialComplex (Fin a ⊕ Fin b ⊕ Fin c))
    (h1 : w₁ ∈ affineRelations p) (h2 : w₂ ∈ affineRelations p)
    (h3 : w₁ (.inr (.inl y₀)) = 1 ∧ w₁ (.inr (.inr z₀)) = 0 ∧ w₂ (.inr (.inl y₀)) = 0 ∧
      w₂ (.inr (.inr z₀)) = 1) (v : Fin a ⊕ Fin b ⊕ Fin c) :
    MvPolynomial.X v - planeSection y₀ z₀ (planeForm w₁ w₂ v) ∈ affineIdeal L p := by
  obtain ⟨h3, h4, h5, h6⟩ := h3
  set I := affineIdeal L p
  have hC {s : ℝ} (hs : 0 < s) {q} (hq : C s * q ∈ I) : q ∈ I := by
    have := I.mul_mem_left (C s⁻¹) hq
    rwa [← mul_assoc, ← C_mul, inv_mul_cancel₀ hs.ne', C_1, one_mul] at this
  have key (x : Fin a) (y : Fin b) (z : Fin c) : ∃ s t r : ℝ, 0 < s ∧ 0 < t ∧ 0 < r ∧
      C s * (MvPolynomial.X (.inl x) - planeSection y₀ z₀ (planeForm w₁ w₂ (.inl x))) +
      C t * (MvPolynomial.X (.inr (.inl y)) -
        planeSection y₀ z₀ (planeForm w₁ w₂ (.inr (.inl y)))) +
      C r * (MvPolynomial.X (.inr (.inr z)) -
        planeSection y₀ z₀ (planeForm w₁ w₂ (.inr (.inr z)))) ∈ I := by
    obtain ⟨s, t, r, hs, ht, hr, hI, hw⟩ := h.exists_relation L x y z
    refine ⟨s, t, r, hs, ht, hr, ?_⟩
    have h7 := congrArg (C (σ := Fin a ⊕ Fin b ⊕ Fin c)) (hw w₁ h1)
    have h8 := congrArg (C (σ := Fin a ⊕ Fin b ⊕ Fin c)) (hw w₂ h2)
    simp only [C_add, C_mul, C_0] at h7 h8
    simp only [planeSection_planeForm]
    convert! hI using 1
    linear_combination (-MvPolynomial.X (.inr (.inl y₀))) * h7 -
      MvPolynomial.X (.inr (.inr z₀)) * h8
  refine forall_of_two_of_three (Q := fun v =>
    MvPolynomial.X v - planeSection y₀ z₀ (planeForm w₁ w₂ v) ∈ I) ha (y₀ := y₀) (z₀ := z₀)
    (fun x y z hy hz => ?_) (fun x y z hx hz => ?_) (fun x y z hx hy => ?_) ?_ ?_ v
  · obtain ⟨s, t, r, hs, -, -, h7⟩ := key x y z
    refine hC hs ?_
    convert! I.sub_mem h7 (I.add_mem (I.mul_mem_left (C t) hy) (I.mul_mem_left (C r) hz)) using 1
    ring
  · obtain ⟨s, t, r, -, ht, -, h7⟩ := key x y z
    refine hC ht ?_
    convert! I.sub_mem h7 (I.add_mem (I.mul_mem_left (C s) hx) (I.mul_mem_left (C r) hz)) using 1
    ring
  · obtain ⟨s, t, r, -, -, hr, h7⟩ := key x y z
    refine hC hr ?_
    convert! I.sub_mem h7 (I.add_mem (I.mul_mem_left (C s) hx) (I.mul_mem_left (C t) hy)) using 1
    ring
  · rw [planeSection_planeForm, h3, h5, C_0, C_1, zero_mul, one_mul, add_zero, sub_self]
    exact I.zero_mem
  · rw [planeSection_planeForm, h4, h6, C_0, C_1, zero_mul, one_mul, zero_add, sub_self]
    exact I.zero_mem

/-- **The upper bound for the dimensions.** The ring `A` is generated by two variables, so that
`dim A_n ≤ n + 1 - dim N` for each space `N` of forms of degree `n` in two variables that are mapped
into the ideal. -/
theorem finrank_quotientPiece_add_le {I : Ideal (MvPolynomial (Fin a ⊕ Fin b ⊕ Fin c) ℝ)}
    (h : ∀ v, MvPolynomial.X v - planeSection y₀ z₀ (planeForm w₁ w₂ v) ∈ I) {n : ℕ}
    {N : Submodule ℝ (MvPolynomial (Fin 2) ℝ)} (hN : N ≤ homogeneousSubmodule (Fin 2) ℝ n)
    (hNI : ∀ q ∈ N, planeSection y₀ z₀ q ∈ I) :
    finrank ℝ (quotientPiece I n) + finrank ℝ N ≤ n + 1 := by
  have h1 (q) : q - planeSection y₀ z₀ (planeMap w₁ w₂ q) ∈ I := by
    have h2 : (Ideal.Quotient.mkₐ ℝ I).comp ((planeSection y₀ z₀).comp (planeMap w₁ w₂)) =
        Ideal.Quotient.mkₐ ℝ I := algHom_ext fun v => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, planeMap_X]
      exact (Ideal.Quotient.eq.mpr (h v)).symm
    exact Ideal.Quotient.eq.mp (DFunLike.congr_fun h2 q).symm
  let f : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] MvPolynomial (Fin a ⊕ Fin b ⊕ Fin c) ℝ ⧸
      I.restrictScalars ℝ := (I.restrictScalars ℝ).mkQ ∘ₗ (planeSection y₀ z₀).toLinearMap
  have hle : quotientPiece I n ≤ (homogeneousSubmodule (Fin 2) ℝ n).map f := by
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨planeMap w₁ w₂ q, planeMap_isHomogeneous hq, ?_⟩
    exact ((Submodule.Quotient.eq (I.restrictScalars ℝ)).mpr (h1 q)).symm
  let g := f.domRestrict (homogeneousSubmodule (Fin 2) ℝ n)
  have h3 := g.finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, finrank_homogeneousSubmodule_two] at h3
  have h4 : finrank ℝ N ≤ finrank ℝ (LinearMap.ker g) := by
    refine LinearMap.finrank_le_finrank_of_injective
      (f := (Submodule.inclusion hN).codRestrict (LinearMap.ker g) fun q =>
        (Submodule.Quotient.mk_eq_zero (I.restrictScalars ℝ)).mpr (hNI q q.2)) fun s t hst => ?_
    exact Submodule.inclusion_injective hN (congrArg Subtype.val hst)
  have h5 := Submodule.finrank_mono hle
  omega

/-- **The space `A_1` has dimension at most two** if there are facet functionals. -/
theorem HasFacetFunctionals.finrank_quotientPiece_one_le (h : HasFacetFunctionals p) (ha : 1 ≤ a)
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : d + 3 = a + b + c)
    (L : PreAbstractSimplicialComplex (Fin a ⊕ Fin b ⊕ Fin c)) :
    finrank ℝ (quotientPiece (affineIdeal L p) 1) ≤ 2 := by
  obtain ⟨w₁, h1, w₂, h2, h3⟩ := h.exists_affineRelations ha hd ⟨0, hb⟩ ⟨0, hc⟩
  have h4 := finrank_quotientPiece_add_le (h.X_sub_mem ha L h1 h2 h3) (n := 1) (N := ⊥) bot_le
    fun q hq => by
      rw [(Submodule.mem_bot ℝ).mp hq, map_zero]
      exact Ideal.zero_mem _
  rwa [finrank_bot] at h4

end UpperBound

end TopComb.GNumbers
