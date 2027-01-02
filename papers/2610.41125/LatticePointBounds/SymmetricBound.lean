module

public import LatticePointBounds.MainTheorems

/-!
# The symmetric lower bound in dimension three

Remark 8.2 of arXiv:2610.41125. The lattice `Λ` consists of the vectors in `ℤ³` with an even sum of
the coordinates, and `K = [-2, 2]³`.

* `evenLattice`, `mem_evenLattice`, `covolume_evenLattice`: the lattice and its determinant `2`;
* `cube c`: the cube `[-c, c]³`, `succMin_cube`: its successive minima are `1 / c`;
* `remark_8_2_count`, `remark_8_2_count_dilate`: the interior of `K`, and the body `s K` for
  `1 / 2 < s < 1`, have `13` lattice points;
* `remark_8_2`, `not_symmetricBoundConjecture`: the symmetric lower bound of Conjecture 1.1 does not
  hold for `n = 3`;
* `remark_8_2_original`: the same for the version with the number of lattice points of the body, for
  the bodies `s K` with `s < 1` close to `1`;
* `OriginalSymmetricBoundConjecture`, `not_originalSymmetricBoundConjecture`: the conjecture with
  this number, and its negation for `n = 3`.
-/

@[expose] public section

open MeasureTheory Module Finset TopComb.GeometryOfNumbers
open scoped Pointwise NNReal

namespace LatticePointBounds

/-! ### The lattice -/

/-- The lattice of the vectors in `ℤ³` with an even sum of the coordinates. -/
def evenLattice : Submodule ℤ (EuclideanSpace ℝ (Fin 3)) where
  carrier := {x | ∃ z : Fin 3 → ℤ, (∀ i, x i = z i) ∧ Even (∑ i, z i)}
  add_mem' := by
    rintro x y ⟨z, hz, hz'⟩ ⟨w, hw, hw'⟩
    exact ⟨z + w, fun i => by simp [hz, hw], by simpa [sum_add_distrib] using hz'.add hw'⟩
  zero_mem' := ⟨0, fun i => by simp, by simp⟩
  smul_mem' := by
    rintro c x ⟨z, hz, hz'⟩
    exact ⟨c • z, fun i => by simp [hz], by simpa [← mul_sum] using hz'.mul_left c⟩

theorem mem_evenLattice {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ evenLattice ↔ ∃ z : Fin 3 → ℤ, (∀ i, x i = z i) ∧ Even (∑ i, z i) := Iff.rfl

/-- The matrix with the rows `e_1 + e_2`, `e_1 - e_2` and `e_1 + e_3`. -/
private def evenMatrix : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 0; 1, -1, 0; 1, 0, 1]

private theorem det_evenMatrix : evenMatrix.det = -2 := by
  rw [evenMatrix, Matrix.det_fin_three]; simp; norm_num

/-- The vectors `e_1 + e_2`, `e_1 - e_2` and `e_1 + e_3`. -/
private noncomputable def evenVector (i : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (evenMatrix i)

private theorem linearIndependent_evenVector : LinearIndependent ℝ evenVector := by
  have h1 : LinearIndependent ℝ evenMatrix.row :=
    Matrix.linearIndependent_rows_of_det_ne_zero (by rw [det_evenMatrix]; norm_num)
  exact h1.map' (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap (LinearEquiv.ker _)

private noncomputable def evenBasis : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  basisOfLinearIndependentOfCardEqFinrank linearIndependent_evenVector (by simp)

private theorem evenBasis_apply (i : Fin 3) : evenBasis i = evenVector i := by simp [evenBasis]

private theorem evenVector_mem (i : Fin 3) : evenVector i ∈ evenLattice := by
  fin_cases i
  · exact ⟨![1, 1, 0], fun i => by fin_cases i <;> simp [evenVector, evenMatrix], by decide⟩
  · exact ⟨![1, -1, 0], fun i => by fin_cases i <;> simp [evenVector, evenMatrix], by decide⟩
  · exact ⟨![1, 0, 1], fun i => by fin_cases i <;> simp [evenVector, evenMatrix], by decide⟩

private theorem evenLattice_eq_span : evenLattice = Submodule.span ℤ (Set.range evenBasis) := by
  have h0 : Set.range evenBasis = Set.range evenVector := by
    congr 1; exact funext evenBasis_apply
  rw [h0]
  refine le_antisymm ?_ (Submodule.span_le.2 (Set.range_subset_iff.2 evenVector_mem))
  rintro x ⟨z, hz, k, hk⟩
  have h1 (i : Fin 3) := Submodule.subset_span (R := ℤ) (Set.mem_range_self (f := evenVector) i)
  have h2 : x = (k - z 2) • evenVector 0 + (k - z 2 - z 1) • evenVector 1 + z 2 • evenVector 2 := by
    rw [Fin.sum_univ_three] at hk
    have h3 : (z 0 : ℝ) + z 1 + z 2 = k + k := by exact_mod_cast hk
    ext i
    rw [hz i]
    fin_cases i <;> simp [evenVector, evenMatrix]
    linarith
  rw [h2]
  exact add_mem (add_mem (Submodule.smul_mem _ _ (h1 0)) (Submodule.smul_mem _ _ (h1 1)))
    (Submodule.smul_mem _ _ (h1 2))

instance : DiscreteTopology evenLattice := by
  rw [evenLattice_eq_span]; infer_instance

instance : IsZLattice ℝ evenLattice where
  span_top := by
    rw [evenLattice_eq_span]
    exact IsZLattice.span_top (K := ℝ) (L := Submodule.span ℤ (Set.range evenBasis))

/-- The determinant of the lattice is `2`. -/
theorem covolume_evenLattice : ZLattice.covolume evenLattice = 2 := by
  let b : Basis (Fin 3) ℤ evenLattice := (evenBasis.restrictScalars ℤ).map
    (LinearEquiv.ofEq _ _ evenLattice_eq_span.symm)
  have hb : ((↑) ∘ b : Fin 3 → EuclideanSpace ℝ (Fin 3)) = evenVector := by
    funext i
    simp [b, evenBasis_apply]
  have h1 := ZLattice.covolume_eq_det_mul_measureReal evenLattice volume b
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have h2 : volume.real (ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis)
      = 1 := by
    rw [Measure.real, measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped _ volume),
      OrthonormalBasis.coe_toBasis, OrthonormalBasis.volume_parallelepiped, ENNReal.toReal_one]
  have h3 : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det evenVector = -2 := by
    rw [Basis.det_apply, ← det_evenMatrix, ← Matrix.det_transpose evenMatrix]
    congr 1
  rw [h1, hb, h2, h3]
  norm_num

/-! ### Cubes -/

/-- The cube `[-c, c]³`. -/
def cube (c : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) := {x | ∀ i, |x i| ≤ c}

theorem cube_eq_preimage (c : ℝ) :
    cube c = WithLp.ofLp ⁻¹' Set.univ.pi fun _ : Fin 3 => Set.Icc (-c) c :=
  Set.ext fun _ => ⟨fun h i _ => abs_le.1 (h i), fun h i => abs_le.2 (h i trivial)⟩

theorem isConvexBody_cube {c : ℝ} (hc : 0 < c) : IsConvexBody (cube c) := by
  have h1 : cube c = (EuclideanSpace.equiv (Fin 3) ℝ) ⁻¹' Set.univ.pi fun _ => Set.Icc (-c) c :=
    cube_eq_preimage c
  have h2 : cube c =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm '' Set.univ.pi fun _ => Set.Icc (-c) c := by
    rw [h1]; exact ((EuclideanSpace.equiv (Fin 3) ℝ).image_symm_eq_preimage _).symm
  refine ⟨?_, ?_, ⟨0, mem_interior.2 ⟨{x | ∀ i, |x i| < c}, fun x hx i => (hx i).le, ?_, ?_⟩⟩⟩
  · rw [h2]
    exact (isCompact_univ_pi fun _ => isCompact_Icc).image
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous
  · rw [h1]
    exact (convex_pi fun _ _ => convex_Icc _ _).linear_preimage
      (EuclideanSpace.equiv (Fin 3) ℝ).toLinearMap
  · rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
  · intro i; simpa using hc

theorem interior_cube (c : ℝ) : interior (cube c) = {x | ∀ i, |x i| < c} := by
  have h1 : cube c = (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph ⁻¹'
      Set.univ.pi fun _ => Set.Icc (-c) c := cube_eq_preimage c
  rw [h1, ← Homeomorph.preimage_interior, interior_pi_set Set.finite_univ]
  ext x
  simp [abs_lt, Set.mem_pi]

theorem volume_cube {c : ℝ} (hc : 0 < c) : volume.real (cube c) = (2 * c) ^ 3 := by
  have h1 := (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Icc (a := -c) (b := c)).nullMeasurableSet
  rw [cube_eq_preimage, Measure.real, h1, volume_pi_pi]
  simp only [Real.volume_Icc, prod_const, card_univ, Fintype.card_fin]
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith)]
  ring

theorem smul_cube {c s : ℝ} (hs : 0 < s) : s • cube c = cube (s * c) := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hs.ne']
  refine forall_congr' fun i => ?_
  rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hs), inv_mul_le_iff₀ hs]

theorem neg_cube (c : ℝ) : -cube c = cube c := by
  ext x; simp [cube]

/-- The successive minima of the cube `[-c, c]³` are `1 / c`. -/
theorem succMin_cube {c : ℝ} (hc : 0 < c) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ 3) :
    succMin evenLattice (cube c) i = 1 / c := by
  have hK := isConvexBody_cube hc
  refine (isLeast_succMin hK h1 (by simpa using hi)).unique ⟨⟨by positivity, ?_⟩, ?_⟩
  · have h2 : Set.range evenVector ⊆ (1 / c) • halfDifference (cube c) ∩ evenLattice := by
      rintro _ ⟨k, rfl⟩
      refine ⟨mem_smul_halfDifference.2 ⟨c • evenVector k, ?_, -(c • evenVector k), ?_, ?_⟩,
        evenVector_mem k⟩
      · intro j
        rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc]
        refine mul_le_of_le_one_right hc.le ?_
        fin_cases k <;> fin_cases j <;> simp [evenVector, evenMatrix]
      · intro j
        rw [PiLp.neg_apply, abs_neg, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc]
        refine mul_le_of_le_one_right hc.le ?_
        fin_cases k <;> fin_cases j <;> simp [evenVector, evenMatrix]
      · rw [sub_neg_eq_add, ← two_smul ℝ, smul_smul, smul_smul]
        have : 1 / c / 2 * 2 * c = 1 := by field_simp
        rw [this, one_smul]
    have h3 := Submodule.finrank_mono (Submodule.span_mono (R := ℝ) h2)
    rw [finrank_span_eq_card linearIndependent_evenVector, Fintype.card_fin] at h3
    exact hi.trans h3
  · rintro ρ ⟨hρ, h2⟩
    by_contra h3
    have h4 : ρ * c < 1 := (lt_div_iff₀ hc).1 (not_le.1 h3)
    have h5 : ρ • halfDifference (cube c) ∩ evenLattice ⊆ {0} := by
      rintro x ⟨hx, z, hz, -⟩
      obtain ⟨p, hp, q, hq, rfl⟩ := mem_smul_halfDifference.1 hx
      refine PiLp.ext fun j => ?_
      have h6 : |(z j : ℝ)| < 1 := by
        rw [← hz j, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, abs_mul,
          abs_of_pos (half_pos hρ)]
        have h7 : |p j - q j| ≤ 2 * c := (abs_sub _ _).trans (by linarith [hp j, hq j])
        nlinarith
      have h8 : |z j| < 1 := by exact_mod_cast h6
      rw [hz j, Int.abs_lt_one_iff.1 h8]; simp
    have h6 := Submodule.finrank_mono (Submodule.span_mono (R := ℝ) h5)
    rw [Submodule.span_zero_singleton, finrank_bot] at h6
    omega

/-! ### The number of lattice points -/

/-- A set of points with the integer points `z`, `|z i| ≤ 1`, contains `13` points of the
lattice. -/
theorem ncard_inter_evenLattice {T : Set (EuclideanSpace ℝ (Fin 3))}
    (hT : ∀ (x : EuclideanSpace ℝ (Fin 3)) (z : Fin 3 → ℤ), (∀ i, x i = z i) →
      (x ∈ T ↔ ∀ i, |z i| ≤ 1)) : (T ∩ evenLattice).ncard = 13 := by
  let F : Finset (Fin 3 → ℤ) :=
    (Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-1 : ℤ) 1).filter fun z => Even (∑ i, z i)
  let f : (Fin 3 → ℤ) → EuclideanSpace ℝ (Fin 3) := fun z => WithLp.toLp 2 fun i => (z i : ℝ)
  have hf : Function.Injective f := fun z w h => funext fun i => by
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x i) h
    simpa [f] using h1
  have h1 : T ∩ evenLattice = f '' F := by
    ext x
    constructor
    · rintro ⟨hx, z, hz, hz'⟩
      refine ⟨z, mem_coe.2 (mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => ?_, hz'⟩),
        PiLp.ext fun i => (hz i).symm⟩
      exact mem_Icc.2 (abs_le.1 ((hT x z hz).1 hx i))
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨h2, h3⟩ := mem_filter.1 (mem_coe.1 hz)
      exact ⟨(hT _ z fun i => rfl).2 fun i => abs_le.2 (mem_Icc.1 (Fintype.mem_piFinset.1 h2 i)),
        z, fun i => rfl, h3⟩
  rw [h1, Set.ncard_image_of_injective _ hf, Set.ncard_coe_finset]
  decide +kernel

/-- **The count in Remark 8.2 of arXiv:2610.41125**: the interior of `[-2, 2]³` has `13` lattice
points. -/
theorem remark_8_2_count : (interior (cube 2) ∩ evenLattice).ncard = 13 := by
  refine ncard_inter_evenLattice fun x z hz => ?_
  rw [interior_cube]
  refine forall_congr' fun i => ?_
  rw [hz i, ← Int.cast_abs, ← Int.lt_add_one_iff]
  norm_cast

/-- **The count for the dilates in Remark 8.2 of arXiv:2610.41125**: for `1 / 2 < s < 1` the body
`s [-2, 2]³` has `13` lattice points. -/
theorem remark_8_2_count_dilate {s : ℝ} (h1 : 1 / 2 < s) (h2 : s < 1) :
    (s • cube 2 ∩ evenLattice).ncard = 13 := by
  rw [smul_cube (by linarith)]
  refine ncard_inter_evenLattice fun x z hz => ?_
  refine forall_congr' fun i => ?_
  rw [hz i, ← Int.cast_abs]
  constructor
  · intro h
    have h3 : ((|z i| : ℤ) : ℝ) < (2 : ℤ) := by push_cast at h ⊢; linarith
    exact Int.lt_add_one_iff.1 (Int.cast_lt.1 h3)
  · intro h
    have h3 : ((|z i| : ℤ) : ℝ) ≤ (1 : ℤ) := Int.cast_le.2 h
    push_cast at h3 ⊢
    linarith

/-! ### The remark -/

/-- **Remark 8.2 of arXiv:2610.41125** for `K = [-2, 2]³` and the lattice `Λ` of the vectors in `ℤ³`
with an even sum of the coordinates: `det Λ = 2`, `vol K / det Λ = 32`, all successive minima are
`1 / 2`, and `G(int K, Λ) = 13 < 27 / 2 = vol K / det Λ * ∏ i, (1 - λ_i / 2)`. -/
theorem remark_8_2 : ZLattice.covolume evenLattice = 2 ∧
    volume.real (cube 2) / ZLattice.covolume evenLattice = 32 ∧
    (∀ i ∈ Icc 1 3, succMin evenLattice (cube 2) i = 1 / 2) ∧
    (interior (cube 2) ∩ evenLattice).ncard = 13 ∧
    volume.real (cube 2) / ZLattice.covolume evenLattice *
      ∏ i ∈ Icc 1 3, (1 - succMin evenLattice (cube 2) i / 2) = 27 / 2 := by
  have h1 : volume.real (cube 2) / ZLattice.covolume evenLattice = 32 := by
    rw [volume_cube two_pos, covolume_evenLattice]; norm_num
  have h2 : ∀ i ∈ Icc 1 3, succMin evenLattice (cube 2) i = 1 / 2 := fun i hi =>
    succMin_cube two_pos (mem_Icc.1 hi).1 (mem_Icc.1 hi).2
  refine ⟨covolume_evenLattice, h1, h2, remark_8_2_count, ?_⟩
  rw [h1, prod_congr rfl fun i hi => by rw [h2 i hi]]
  norm_num

/-- **The symmetric lower bound (1.5) of Conjecture 1.1 of arXiv:2610.41125 does not hold for
`n = 3`.** -/
theorem not_symmetricBoundConjecture : ¬ SymmetricBoundConjecture 3 := fun h => by
  obtain ⟨-, -, h2, h3, h4⟩ := remark_8_2
  have h5 := h (cube 2) evenLattice (isConvexBody_cube two_pos) (neg_cube 2).symm
    (by rw [h2 3 (by decide)]; norm_num)
  rw [h4, h3] at h5
  norm_num at h5

/-- **The version of Remark 8.2 of arXiv:2610.41125 with the lattice points of the body**: for
`1 / 2 < s < 1` the symmetric convex body `s K`, `K = [-2, 2]³`, has `13` lattice points and
`λ_3 ≤ 2`, and the symmetric lower bound is equal to `32 (s - 1 / 4)³`. This is greater than `13`
for all `s < 1` close to `1`. -/
theorem remark_8_2_original :
    (∀ s : ℝ, 1 / 2 < s → s < 1 → IsConvexBody (s • cube 2) ∧ s • cube 2 = -(s • cube 2) ∧
      (s • cube 2 ∩ evenLattice).ncard = 13 ∧
      succMin evenLattice (s • cube 2) 3 ≤ 2 ∧
      volume.real (s • cube 2) / ZLattice.covolume evenLattice *
        ∏ i ∈ Icc 1 3, (1 - succMin evenLattice (s • cube 2) i / 2) = 32 * (s - 1 / 4) ^ 3) ∧
    ∃ s₀ < 1, ∀ s, s₀ < s → s < 1 → 13 < 32 * (s - 1 / 4 : ℝ) ^ 3 := by
  refine ⟨fun s h1 h2 => ⟨?_, ?_, remark_8_2_count_dilate h1 h2, ?_, ?_⟩, 199 / 200, by norm_num,
    fun s h1 _ => ?_⟩
  · rw [smul_cube (by linarith)]; exact isConvexBody_cube (by linarith)
  · rw [smul_cube (by linarith), neg_cube]
  · rw [smul_cube (by linarith), succMin_cube (by linarith) (by norm_num) le_rfl,
      div_le_iff₀ (by linarith)]
    linarith
  · have hs : 0 < s * 2 := by linarith
    rw [smul_cube (by linarith), volume_cube hs, covolume_evenLattice,
      prod_congr rfl fun i hi => by rw [succMin_cube hs (mem_Icc.1 hi).1 (mem_Icc.1 hi).2]]
    have hs' : s ≠ 0 := by linarith
    have h3 : 1 - 1 / (s * 2) / 2 = (s - 1 / 4) / s := by field_simp; ring
    rw [h3, prod_const, Nat.card_Icc, div_pow]
    field_simp
    ring
  · have h3 : (199 / 200 - 1 / 4 : ℝ) ^ 3 < (s - 1 / 4) ^ 3 :=
      pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
    have h4 : (13 : ℝ) < 32 * (199 / 200 - 1 / 4) ^ 3 := by norm_num
    linarith

/-- The original version of the symmetric lower bound (1.5) in dimension `n`, with the number
`G(K, Λ)` of the lattice points of the body (Remark 8.2 of arXiv:2610.41125, after U. Betke,
M. Henk, J. M. Wills). -/
def OriginalSymmetricBoundConjecture (n : ℕ) : Prop :=
  ∀ (K : Set (EuclideanSpace ℝ (Fin n))) (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ], IsConvexBody K → K = -K → succMin Λ K n ≤ 2 →
      volume.real K / ZLattice.covolume Λ * ∏ i ∈ Icc 1 n, (1 - succMin Λ K i / 2) ≤
        (K ∩ Λ).ncard

/-- **The original version of the symmetric lower bound does not hold for `n = 3`** (Remark 8.2 of
arXiv:2610.41125). -/
theorem not_originalSymmetricBoundConjecture : ¬ OriginalSymmetricBoundConjecture 3 := fun h => by
  obtain ⟨h1, s₀, hs₀, h2⟩ := remark_8_2_original
  obtain ⟨s, h3, h4⟩ := exists_between (max_lt (by norm_num : (1 / 2 : ℝ) < 1) hs₀)
  obtain ⟨h5, h6, h7, h8, h9⟩ := h1 s ((le_max_left _ _).trans_lt h3) h4
  have h10 := h (s • cube 2) evenLattice h5 h6 h8
  rw [h9, h7] at h10
  exact absurd h10 (not_le.2 (by exact_mod_cast h2 s ((le_max_right _ _).trans_lt h3) h4))

end LatticePointBounds
