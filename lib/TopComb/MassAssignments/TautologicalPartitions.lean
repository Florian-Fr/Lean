module

public import TopComb.MassAssignments.Hyperplanes
public import TopComb.MassAssignments.TautologicalNumbers

/-!
# Partitions of mass assignments on the subspaces of a Euclidean space

Let `V` be a Euclidean space of dimension `d` and `k ≤ ℓ ≤ d`. A continuous function on the sphere
bundle of the tautological bundle over the Grassmannian assigns a continuous function on the unit
sphere of `A` to each `ℓ`-dimensional subspace `A` of `V`, continuously in `A`.

* `exists_subspace_hyperplanes`: for `j ≤ 2^t + r` such functions, `0 ≤ r < 2^t`, there are an
  `ℓ`-dimensional subspace `A` and `k` hyperplanes in `A` such that for each function the integrals
  over the `2^k` orthants of the unit sphere of `A` are equal, if `d ≥ 2^{t+k-1} + r + 1`;
* `exists_subspace_hyperplanes_of_le_iota`: the same for `j ≤ ι_k(d, …, d)`, for all `ℓ` with
  `k ≤ ℓ ≤ d`;
* `exists_orthantIntegral_coord_ne`: for the `d` coordinate functions of an orthonormal basis of `V`
  no hyperplane in a subspace has equal integrals over the two halves of the sphere for all of
  them. Hence for `k = 1` and `j = 2^t + r` the bound `d ≥ 2^{t+k-1} + r + 1 = j + 1` cannot be
  improved (`exists_functions_forall_hyperplane_ne`).

## References

* P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass assignments*, Doc. Math. 30 (2025),
  no. 1, 41–104.
* P. V. M. Blagojević, J. Calles Loperena, M. C. Crabb, A. S. Dimitrijević Blagojević, *Topology of
  the Grünbaum–Hadwiger–Ramos problem for mass assignments*, Topol. Methods Nonlinear Anal.,
  arXiv:2208.00666.
-/

@[expose] public section

noncomputable section

open Module MeasureTheory
open scoped RealInnerProductSpace
open TopComb.Height TopComb.ProjectionBundle

namespace TopComb.MassAssignments

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {k l j : ℕ}

/-- **Equipartitions in a subspace, with the number `ι_k`.** Let `V` have dimension `d`, let
`1 ≤ k ≤ ℓ ≤ d` and `j ≤ ι_k(d, …, d)`. For `j` continuous functions on the sphere bundle of the
tautological bundle over the Grassmannian of the `ℓ`-dimensional subspaces of `V` there are a
subspace `A` and `k` hyperplanes in `A`, with unit normals `u_r ∈ A`, such that for each function
the integrals over the `2^k` orthants of the unit sphere of `A` are equal. -/
theorem exists_subspace_hyperplanes_of_le_iota (hk : 0 < k) (hkl : k ≤ l) (hl : l ≤ finrank ℝ V)
    (hj : j ≤ iota fun _ : Fin k => finrank ℝ V) (φ : Fin j → C((universal V l).Sph, ℝ)) :
    ∃ A : Grassmannian V l, ∃ u : Fin k → V,
      (∀ r, u r ∈ (universal V l).fiber A ∧ ‖u r‖ = 1) ∧
      ∀ i ε ε', orthantIntegral (φ i) A u ε = orthantIntegral (φ i) A u ε' :=
  exists_hyperplanes_self hasRank_universal
    (eulerForm_pow_notMem_anti _ hj (isGreatest_iota_tautological hk hkl hl).1) φ

/-- **Equipartitions in a subspace.** Let `V` have dimension `d`, let `k ≤ ℓ ≤ d` and
`j ≤ 2^t + r` with `0 ≤ r < 2^t`, and let `d ≥ 2^{t+k-1} + r + 1`. For `j` continuous functions on
the sphere bundle of the tautological bundle over the Grassmannian of the `ℓ`-dimensional subspaces
of `V` there are a subspace `A` and `k` hyperplanes in `A`, with unit normals `u_r ∈ A`, such that
for each function the integrals over the `2^k` orthants of the unit sphere of `A` are equal. This is
Corollary 2.9 of P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass assignments*, Doc. Math.
30 (2025) (number of arXiv:2303.01085v2), with `d ≥ 2^{t+k-1} + r + 1`. -/
theorem exists_subspace_hyperplanes {t r : ℕ} (hkl : k ≤ l) (hl : l ≤ finrank ℝ V)
    (hr : r < 2 ^ t) (hd : 2 ^ (t + k - 1) + r + 1 ≤ finrank ℝ V) (hj : j ≤ 2 ^ t + r)
    (φ : Fin j → C((universal V l).Sph, ℝ)) :
    ∃ A : Grassmannian V l, ∃ u : Fin k → V,
      (∀ r, u r ∈ (universal V l).fiber A ∧ ‖u r‖ = 1) ∧
      ∀ i ε ε', orthantIntegral (φ i) A u ε = orthantIntegral (φ i) A u ε' :=
  exists_hyperplanes_self hasRank_universal
    (eulerForm_pow_notMem_anti _ hj (eulerForm_pow_notMem_swIdeal_universal hkl hl hr hd)) φ

/-! ### Coordinate functions -/

section Coordinates

variable {X : Type} [TopologicalSpace X] {F : ProjectionBundle X V}

/-- The function `z ↦ ⟪e, z⟫` on the sphere bundle, for a vector `e` of `V`. -/
def coordFun (F : ProjectionBundle X V) (e : V) : C(F.Sph, ℝ) :=
  ⟨fun z => ⟪e, z.vec⟫, continuous_const.inner Sph.continuous_vec⟩

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
@[simp] theorem coordFun_apply (e : V) (z : F.Sph) : coordFun F e z = ⟪e, z.vec⟫ := rfl

/-- **The coordinate functions.** Let `e` be an orthonormal basis of `V`. For every hyperplane in a
fibre of a subbundle of the trivial bundle with fibre `V`, with unit normal `u`, there is an `i`
such that the integrals of `z ↦ ⟪e_i, z⟫` over the two halves of the sphere of the fibre are
different. So the number of functions in the partition theorem for one hyperplane is at most
`dim V - 1`. -/
theorem exists_orthantIntegral_coord_ne {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ V)
    {b : X} {u : V} (hu : u ∈ F.fiber b) (h1 : ‖u‖ = 1) :
    ∃ i, orthantIntegral (coordFun F (e i)) b (fun _ : Fin 1 => u) (fun _ => 1) ≠
      orthantIntegral (coordFun F (e i)) b (fun _ : Fin 1 => u) (fun _ => -1) := by
  by_contra! h
  let μ : Measure (Metric.sphere (0 : F.fiber b) 1) := (volume : Measure (F.fiber b)).toSphere
  let f : Metric.sphere (0 : F.fiber b) 1 → ℝ := fun z => ⟪((z : F.fiber b) : V), u⟫
  have hf : Continuous f :=
    (continuous_subtype_val.comp continuous_subtype_val).inner continuous_const
  have : ProperSpace (F.fiber b) := FiniteDimensional.proper ℝ _
  have hint : ∀ {g : Metric.sphere (0 : F.fiber b) 1 → ℝ}, Continuous g → Integrable g μ :=
    fun hg => hg.integrable_of_hasCompactSupport (.of_compactSpace _)
  -- the integrals of `⟪z, u⟫` are combinations of those of the coordinates
  have key : ∀ s : Set (Metric.sphere (0 : F.fiber b) 1),
      ∑ i, ⟪u, e i⟫ * ∫ z in s, coordFun F (e i) (fiberPoint F b z) ∂μ = ∫ z in s, f z ∂μ := by
    intro s
    have hi : ∀ i, Integrable (fun z => ⟪u, e i⟫ * coordFun F (e i) (fiberPoint F b z))
        (μ.restrict s) := fun i => ((hint
      ((coordFun F (e i)).continuous.comp (continuous_fiberPoint b))).const_mul _).integrableOn
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun i _ => hi i]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [coordFun_apply, vec_fiberPoint, f]
    rw [e.sum_inner_mul_inner, real_inner_comm]
  simp only [orthantIntegral_one, orthantIntegral_neg_one] at h
  have h2 : ∫ z in {z | 0 < f z}, f z ∂μ = ∫ z in {z | f z < 0}, f z ∂μ := by
    rw [← key, ← key]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (h i)
  have h3 : ∫ z in {z | f z < 0}, f z ∂μ ≤ 0 :=
    setIntegral_nonpos (isOpen_lt hf continuous_const).measurableSet fun z hz => le_of_lt hz
  have hO : IsOpen {z | 0 < f z} := isOpen_lt continuous_const hf
  have h4 : 0 < ∫ z in {z | 0 < f z}, f z ∂μ := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem hO.measurableSet).mono fun z hz => le_of_lt hz) (hint hf).integrableOn]
    refine (hO.measure_pos μ ⟨⟨⟨u, hu⟩, by simpa using h1⟩, ?_⟩).trans_le
      (measure_mono fun z hz => ⟨ne_of_gt hz, hz⟩)
    change 0 < ⟪u, u⟫
    rw [real_inner_self_eq_norm_sq, h1]
    norm_num
  exact absurd (h2 ▸ h4) (not_lt.2 h3)

end Coordinates

variable (V) in
/-- For every `ℓ` there are `d = dim V` continuous functions on the sphere bundle of the
tautological bundle over the Grassmannian of the `ℓ`-dimensional subspaces of `V` such that no
hyperplane in any of the subspaces has equal integrals over the two halves of the sphere for all of
them. So `exists_subspace_hyperplanes` for `k = 1` and `j = 2^t + r` functions needs `d ≥ j + 1`,
which is `d ≥ 2^{t+k-1} + r + 1`. -/
theorem exists_functions_forall_hyperplane_ne (l : ℕ) :
    ∃ φ : Fin (finrank ℝ V) → C((universal V l).Sph, ℝ), ∀ A : Grassmannian V l,
      ∀ u ∈ (universal V l).fiber A, ‖u‖ = 1 →
        ∃ i, orthantIntegral (φ i) A (fun _ : Fin 1 => u) (fun _ => 1) ≠
          orthantIntegral (φ i) A (fun _ : Fin 1 => u) (fun _ => -1) :=
  ⟨fun i => coordFun _ (stdOrthonormalBasis ℝ V i),
    fun _ _ hu h1 => exists_orthantIntegral_coord_ne (stdOrthonormalBasis ℝ V) hu h1⟩

end TopComb.MassAssignments
