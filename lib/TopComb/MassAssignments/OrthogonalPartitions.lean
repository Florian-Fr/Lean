module

public import TopComb.MassAssignments.OrthogonalLines
public import TopComb.MassAssignments.OrthogonalNumbers
public import TopComb.MassAssignments.Hyperplanes
public import TopComb.MassAssignments.Tautological
public import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# Equipartitions by pairwise orthogonal hyperplanes

Results of P. V. M. Blagojević and M. C. Crabb, *Many partitions of mass assignments*, on common
equipartitions of continuous functions on the sphere bundle of a vector bundle by `k` pairwise
orthogonal hyperplanes in one fibre. A hyperplane is given by a unit normal.

* `exists_orthogonal_hyperplanes_of_notMem`: if `e_k^j` is not in the ideal `(f₁, …, f_k)` of the
  relations for a subbundle `E` of `F`, then for `j` functions on `S(F)` there are orthogonal
  normals in a fibre of `E` such that the integrals over the `2^k` orthants are equal for each
  function;
* `eulerForm_pow_notMem_bundleOrthIdeal`: it is enough that `e_k^{j+1}` is not in the
  ideal for `k` hyperplanes without condition in the sum of `E` and a trivial line bundle;
* `exists_orthogonal_hyperplanes_of_le_omega`, `exists_orthogonal_hyperplanes`: all bundles of rank
  `n`, `j ≤ ω_k(n)`, and `j ≤ 2^t + r - 1` with `n ≥ 2^{t+k-1} + r`;
* `exists_orthonormal_sphere`, `exists_orthonormal_sphere_two_pow_add`: functions on the unit sphere
  of a Euclidean space;
* `exists_subspace_orthogonal_hyperplanes`: `k` orthogonal hyperplanes in a subspace of dimension
  `ℓ` of a space of dimension `d ≥ 2^{t+k-1} + r`, for `2^t + r - 1` functions and `k ≤ ℓ`.

## References

* P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass assignments*, Doc. Math. 30 (2025),
  no. 1, 41–104 (arXiv:2303.01085).
* P. V. M. Blagojević, R. Karasev, *Extensions of theorems of Rattray and Makeev*, Topol. Methods
  Nonlinear Anal. 40 (2012), 189–213.
-/

@[expose] public section

noncomputable section

open Module MeasureTheory
open scoped RealInnerProductSpace
open TopComb.Height TopComb.ProjectionBundle

namespace TopComb.MassAssignments

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {E F : ProjectionBundle X V} {k j n : ℕ}

/-! ### The condition -/

/-- **One more dimension.** Let `E` be a bundle of rank `n` over `X`. If `e_k^{j+1}` is not in the
ideal `(∑_s w_{n+1-s}(E ⊕ ℝ) x_r^s : 1 ≤ r ≤ k)`, then `e_k^j` is not in the ideal `(f₁, …, f_k)` of
the relations for orthogonal lines in `E`. This is Proposition 2.16 of P. V. M. Blagojević,
M. C. Crabb, *Many partitions of mass assignments*, Doc. Math. 30 (2025) (number of
arXiv:2303.01085v2). -/
theorem eulerForm_pow_notMem_bundleOrthIdeal (hE : E.HasRank n)
    (hE' : (E.sum (trivial X ℝ)).HasRank (n + 1))
    (h : eulerForm k (HRing X) ^ (j + 1) ∉
      swIdeal (E := fun _ : Fin k => E.sum (trivial X ℝ)) fun _ => hE') :
    eulerForm k (HRing X) ^ j ∉ bundleOrthIdeal hE k := by
  have hL : (trivial X ℝ).HasRank 1 := by
    rw [← finrank_self ℝ]
    exact hasRank_trivial
  have h1 : hE'.swPoly = Polynomial.X * hE.swPoly := by
    rw [show hE'.swPoly = (hE.sum hL).swPoly from rfl, HasRank.swPoly_sum hE hL,
      HasRank.swPoly_trivial, pow_one, mul_comm]
  rw [swIdeal_eq_relIdeal] at h
  simp only [h1] at h
  exact eulerForm_pow_notMem_orthIdeal _ hRing_add_self hE.swPoly hE.natDegree_swPoly_le
    (fun m hm => hE.coeff_swPoly hm) h

/-- If `e_k^j` is not in the ideal for the trivial bundle of rank `n` over a point, then it is not
in the ideal of the relations for orthogonal lines in any bundle of rank `n` over a nonempty space.
-/
theorem OrthPowNotMem.notMem_bundleOrthIdeal [Nonempty X] (h : OrthPowNotMem k n j)
    (hE : E.HasRank n) : eulerForm k (HRing X) ^ j ∉ bundleOrthIdeal hE k := fun hj => h (by
  obtain ⟨x⟩ := ‹Nonempty X›
  have := nontrivial_hRing (X := Unit)
  let f : HRing X →+* HRing Unit := pullRing (.const Unit x)
  have hw : (fun a => f (cls a (hE.sw a))) = fun a => algebraMap (ZMod 2) (HRing Unit)
      (unitSeq (ZMod 2) a) := funext fun a => by
    rw [unitSeq]
    by_cases ha : a ≤ n
    · have h1 := congrArg (fun q => q.coeff (n - a)) (hE.map_swPoly_const x)
      simp only [Polynomial.coeff_map, Polynomial.coeff_X_pow,
        hE.coeff_swPoly (Nat.sub_le n a)] at h1
      rw [Nat.sub_sub_self ha] at h1
      refine h1.trans ?_
      by_cases h0 : a = 0
      · rw [ite_eq_left h0, ite_eq_left (by omega), map_one]
      · rw [ite_eq_right h0, ite_eq_right (by omega), map_zero]
    · rw [hE.sw_eq_zero (not_le.1 ha), map_zero, map_zero, ite_eq_right (by omega), map_zero]
  have h1 := map_mem_orthIdeal _ f hj
  rw [map_pow, map_eulerForm, hw, ← map_eulerForm (algebraMap (ZMod 2) (HRing Unit)),
    ← map_pow] at h1
  rw [← orthIdeal_unitSeq, ← eulerForm_zmod_two]
  refine mem_span_of_map_mem (S := HRing Unit) _ ?_
  simp only [map_orthRel]
  exact h1)

/-! ### Bundles -/

variable [MeasurableSpace V] [BorelSpace V]

/-- **Equipartitions by orthogonal hyperplanes with normals in a subbundle.** Let `E` be a subbundle
of rank `n` of `F`. If `e_k^j` is not in the ideal `(f₁, …, f_k)` of `H*(X; 𝔽₂)[x₁, …, x_k]`, where
`f_i = ∑ w_{n - i + 1 - (r₁ + ⋯ + r_i)}(E) x₁^{r₁} ⋯ x_i^{r_i}`, then for continuous functions
`φ₁, …, φ_j` on the sphere bundle of `F` there are a point `b` and `k` pairwise orthogonal
hyperplanes in `F_b`, with unit normals in `E_b`, such that for every `i` the integrals of `φ_i`
over the `2^k` orthants of the sphere `S(F_b)` are equal. -/
theorem exists_orthogonal_hyperplanes_of_notMem (hF : ∀ x, E.fiber x ≤ F.fiber x)
    (hE : E.HasRank n) (h : eulerForm k (HRing X) ^ j ∉ bundleOrthIdeal hE k)
    (φ : Fin j → C(F.Sph, ℝ)) :
    ∃ b, ∃ u : Fin k → V, (∀ r, u r ∈ E.fiber b) ∧ Orthonormal ℝ u ∧
      ∀ i ε ε', orthantIntegral (φ i) b u ε = orthantIntegral (φ i) b u ε' := by
  rw [← OrthLines.nzProd_cl_pow_eq_zero_iff, Dickson.nzProd, filter_nonempty_eq_erase] at h
  obtain ⟨y, u, hu, hφ⟩ := exists_orthantIntegral_eq F (fun _ : Fin k => E) (fun _ => hF) φ
    (OrthLines.base E k) OrthLines.proj OrthLines.toBase_proj h
  have hpt : ∀ r, (u r).pt = OrthLines.base E k y := fun r => by
    rw [← E.toBase_line, hu, OrthLines.toBase_proj]
  refine ⟨OrthLines.base E k y, fun r => (u r).vec, fun r => hpt r ▸ (u r).vec_mem,
    ⟨fun r => (u r).norm_vec, fun r s hrs => ?_⟩, fun i ε ε' => (hφ i ε).trans (hφ i ε').symm⟩
  have h1 := y.isOrtho hrs
  rw [← hu, ← hu, fiber_tautLine, fiber_tautLine] at h1
  exact h1.inner_eq (Submodule.mem_span_singleton_self _) (Submodule.mem_span_singleton_self _)

/-- **Equipartitions by `k` pairwise orthogonal hyperplanes.** Let `F` be a bundle of rank `n` over
`X`. If `e_k^j` is not in the ideal generated by the polynomials
`∑ w_{n - i + 1 - (r₁ + ⋯ + r_k)}(F) x₁^{r₁} ⋯ x_k^{r_k}`, `1 ≤ i ≤ k`, or equivalently by the
polynomials `f_i` in the first `i` variables, then for `j` continuous functions on the sphere bundle
of `F` there are a point `b` and `k` pairwise orthogonal hyperplanes in the fibre `F_b` such that
for each function the integrals over the `2^k` orthants of `S(F_b)` are equal. This is Theorem 2.15
(2) of P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass assignments*, Doc. Math. 30 (2025)
(number of arXiv:2303.01085v2); part (1) is `orthIdeal_eq_orthIdeal'`. -/
theorem exists_orthogonal_hyperplanes_self (hF : F.HasRank n)
    (h : eulerForm k (HRing X) ^ j ∉ orthIdeal' k n fun a => cls a (hF.sw a))
    (φ : Fin j → C(F.Sph, ℝ)) :
    ∃ b, ∃ u : Fin k → V, (∀ r, u r ∈ F.fiber b) ∧ Orthonormal ℝ u ∧
      ∀ i ε ε', orthantIntegral (φ i) b u ε = orthantIntegral (φ i) b u ε' :=
  exists_orthogonal_hyperplanes_of_notMem (fun _ => le_rfl) hF
    (by rwa [bundleOrthIdeal, orthIdeal_eq_orthIdeal']) φ

/-- **All bundles of one rank.** Let `1 ≤ k ≤ n` and `j ≤ ω_k(n)`, and let `E` be a subbundle of
rank `n` of a bundle `F` over a nonempty space. For `j` continuous functions on the sphere bundle of
`F` there are a point `b` and `k` pairwise orthogonal hyperplanes in `F_b`, with unit normals in
`E_b`, such that for each function the integrals over the `2^k` orthants of `S(F_b)` are equal. -/
theorem exists_orthogonal_hyperplanes_of_le_omega [Nonempty X] (hk : 0 < k) (hn : k ≤ n)
    (hj : j ≤ omega k n) (hF : ∀ x, E.fiber x ≤ F.fiber x) (hE : E.HasRank n)
    (φ : Fin j → C(F.Sph, ℝ)) :
    ∃ b, ∃ u : Fin k → V, (∀ r, u r ∈ E.fiber b) ∧ Orthonormal ℝ u ∧
      ∀ i ε ε', orthantIntegral (φ i) b u ε = orthantIntegral (φ i) b u ε' :=
  exists_orthogonal_hyperplanes_of_notMem hF hE
    (((le_omega_iff hk hn).1 hj).notMem_bundleOrthIdeal hE) φ

/-- **Equipartitions of `2^t + r - 1` functions by orthogonal hyperplanes.** Let `F` be a bundle of
rank `n ≥ 2^{t+k-1} + r` over a nonempty space, `0 ≤ r < 2^t`, and `j ≤ 2^t + r - 1`. For `j`
continuous functions on the sphere bundle of `F` there are a point `b` and `k` pairwise orthogonal
hyperplanes in the fibre `F_b` such that for each function the integrals over the `2^k` orthants of
`S(F_b)` are equal. -/
theorem exists_orthogonal_hyperplanes [Nonempty X] {t r : ℕ} (hr : r < 2 ^ t)
    (hn : 2 ^ (t + k - 1) + r ≤ n) (hj : j + 1 ≤ 2 ^ t + r) (hF : F.HasRank n)
    (φ : Fin j → C(F.Sph, ℝ)) :
    ∃ b, ∃ u : Fin k → V, (∀ r, u r ∈ F.fiber b) ∧ Orthonormal ℝ u ∧
      ∀ i ε ε', orthantIntegral (φ i) b u ε = orthantIntegral (φ i) b u ε' :=
  exists_orthogonal_hyperplanes_of_notMem (fun _ => le_rfl) hF
    ((orthPowNotMem_two_pow_add hr hn hj).notMem_bundleOrthIdeal hF) φ

/-! ### One vector space -/

/-- The integrals over the orthants of the unit sphere of `V`, from the trivial bundle over a
point. -/
theorem orthantIntegral_trivial (φ : C(Metric.sphere (0 : V) 1, ℝ)) (u : Fin k → V)
    (ε : Fin k → ℤˣ) :
    orthantIntegral (F := trivial Unit V)
        (fun z => φ ⟨z.vec, mem_sphere_zero_iff_norm.2 z.norm_vec⟩) () u ε =
      ∫ z in {z : Metric.sphere (0 : V) 1 | ∀ r, 0 < ((ε r : ℤ) : ℝ) * ⟪(z : V), u r⟫}, φ z
        ∂(volume : Measure V).toSphere := by
  let e : (trivial Unit V).fiber () ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.ofTop V _ (fiber_trivial ())
  let O : Set (Metric.sphere (0 : V) 1) := {z | ∀ r, 0 < ((ε r : ℤ) : ℝ) * ⟪(z : V), u r⟫}
  have hO : MeasurableSet O := by
    rw [show O = _ from Set.ofPred_forall _]
    exact MeasurableSet.iInter fun r => (isOpen_lt continuous_const (continuous_const.mul
      (continuous_subtype_val.inner continuous_const))).measurableSet
  have hO' : MeasurableSet (sphereMap e ⁻¹' O) := (measurePreserving_sphereMap e).measurable hO
  have h1 := integral_sphere_comp_isometry e (φ.continuous.measurable.indicator hO)
  rw [integral_indicator hO] at h1
  rw [← h1]
  exact (integral_indicator hO').symm

/-- **Orthogonal equipartitions of the sphere.** Let `V` be a Euclidean space of dimension `n`. If
`e_k^j` is not in the ideal of `𝔽₂[x₁, …, x_k]` generated by the sums of all monomials of degree
`n - i + 1` in `x₁, …, x_k`, `1 ≤ i ≤ k`, or equivalently in `x₁, …, x_i`
(`completeIdeal_eq`), then for `j` continuous functions on the unit sphere of `V` there are `k`
pairwise orthogonal hyperplanes such that for each function the integrals over the `2^k` orthants of
the sphere are equal. This is Corollary 2.17 of P. V. M. Blagojević, M. C. Crabb, *Many partitions
of mass assignments*, Doc. Math. 30 (2025) (number of arXiv:2303.01085v2). See also
P. V. M. Blagojević, R. Karasev, *Extensions of theorems of Rattray and Makeev* (2012). -/
theorem exists_orthonormal_sphere (h : OrthPowNotMem k (finrank ℝ V) j)
    (φ : Fin j → C(Metric.sphere (0 : V) 1, ℝ)) :
    ∃ u : Fin k → V, Orthonormal ℝ u ∧ ∀ i (ε ε' : Fin k → ℤˣ),
      ∫ z in {z : Metric.sphere (0 : V) 1 | ∀ r, 0 < ((ε r : ℤ) : ℝ) * ⟪(z : V), u r⟫}, φ i z
          ∂(volume : Measure V).toSphere =
        ∫ z in {z : Metric.sphere (0 : V) 1 | ∀ r, 0 < ((ε' r : ℤ) : ℝ) * ⟪(z : V), u r⟫}, φ i z
          ∂(volume : Measure V).toSphere := by
  let ψ (i : Fin j) : C((trivial Unit V).Sph, ℝ) :=
    ⟨fun z => φ i ⟨z.vec, mem_sphere_zero_iff_norm.2 z.norm_vec⟩,
      (φ i).continuous.comp (Sph.continuous_vec.subtype_mk _)⟩
  obtain ⟨_, u, -, hu, hφ⟩ := exists_orthogonal_hyperplanes_of_notMem (F := trivial Unit V)
    (fun _ => le_rfl) hasRank_trivial (h.notMem_bundleOrthIdeal hasRank_trivial) ψ
  refine ⟨u, hu, fun i ε ε' => ?_⟩
  rw [← orthantIntegral_trivial, ← orthantIntegral_trivial]
  exact hφ i ε ε'

/-- **Orthogonal equipartitions of `2^t + r - 1` functions on the sphere.** Let `V` be a Euclidean
space of dimension at least `2^{t+k-1} + r`, `0 ≤ r < 2^t`, and let `j ≤ 2^t + r - 1`. For `j`
continuous functions on the unit sphere of `V` there are `k` pairwise orthogonal hyperplanes such
that for each function the integrals over the `2^k` orthants of the sphere are equal. -/
theorem exists_orthonormal_sphere_two_pow_add {t r : ℕ} (hr : r < 2 ^ t)
    (hV : 2 ^ (t + k - 1) + r ≤ finrank ℝ V) (hj : j + 1 ≤ 2 ^ t + r)
    (φ : Fin j → C(Metric.sphere (0 : V) 1, ℝ)) :
    ∃ u : Fin k → V, Orthonormal ℝ u ∧ ∀ i (ε ε' : Fin k → ℤˣ),
      ∫ z in {z : Metric.sphere (0 : V) 1 | ∀ r, 0 < ((ε r : ℤ) : ℝ) * ⟪(z : V), u r⟫}, φ i z
          ∂(volume : Measure V).toSphere =
        ∫ z in {z : Metric.sphere (0 : V) 1 | ∀ r, 0 < ((ε' r : ℤ) : ℝ) * ⟪(z : V), u r⟫}, φ i z
          ∂(volume : Measure V).toSphere :=
  exists_orthonormal_sphere (orthPowNotMem_two_pow_add hr hV hj) φ

/-! ### Tautological bundles -/

omit [MeasurableSpace V] [BorelSpace V] in
/-- For the tautological bundle over the Grassmannian of the `ℓ`-dimensional subspaces of a space of
dimension `d` and `k ≤ ℓ`: if `e_k^{j+1}` is not in the ideal `(x₁^{d+1}, …, x_k^{d+1})`, then
`e_k^j` is not in the ideal of the relations for orthogonal lines. -/
theorem EulerPowNotMem.notMem_bundleOrthIdeal_universal {l : ℕ} (hkl : k ≤ l)
    (hl : l ≤ finrank ℝ V) (h : EulerPowNotMem (fun _ : Fin k => finrank ℝ V + 1) (j + 1)) :
    eulerForm k (HRing (Grassmannian V l)) ^ j ∉
      bundleOrthIdeal (hasRank_universal (V := V) (r := l)) k := by
  have hE := hasRank_universal (V := V) (r := l)
  have hd : ∀ i, finrank ℝ V - l < i → hE.dualSW i = 0 := fun i hi => by
    rw [HasRank.dualSW_eq_sw_compl]
    exact HasRank.sw_eq_zero _ hi
  let q : Polynomial (HRing (Grassmannian V l)) := ∑ i ∈ Finset.range (finrank ℝ V - l + 1),
    Polynomial.C (cls (finrank ℝ V - l - i) (hE.dualSW (finrank ℝ V - l - i))) * Polynomial.X ^ i
  refine eulerForm_pow_notMem_orthIdeal _ hRing_add_self hE.swPoly hE.natDegree_swPoly_le
    (fun m hm => hE.coeff_swPoly hm)
    ((eulerPowNotMemRel_iff_of_mul_eq_X_pow (q := fun _ => q) (fun _ => ?_) ?_ _).2 h)
  · rw [mul_assoc, hE.swPoly_mul_dual hd, Nat.add_sub_cancel' hl, ← pow_succ']
  · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 (Nat.succ_pos _)), Nat.sub_zero]
    exact fun h0 => Grassmannian.cls_dualSW_pow_ne_zero hl (pow_eq_zero_of_le hkl h0)

/-- **Orthogonal hyperplanes in a subspace.** Let `V` have dimension `d ≥ 2^{t+k-1} + r` with
`0 ≤ r < 2^t`, let `k ≤ ℓ ≤ d` and `j ≤ 2^t + r - 1`. For `j` continuous functions on the sphere
bundle of the tautological bundle over the Grassmannian of the `ℓ`-dimensional subspaces of `V`
there are a subspace `A` and `k` pairwise orthogonal hyperplanes in `A`, with unit normals in `A`,
such that for each function the integrals over the `2^k` orthants of the unit sphere of `A` are
equal. It follows from the method of P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass
assignments*, Doc. Math. 30 (2025). -/
theorem exists_subspace_orthogonal_hyperplanes {l t r : ℕ} (hkl : k ≤ l) (hl : l ≤ finrank ℝ V)
    (hr : r < 2 ^ t) (hd : 2 ^ (t + k - 1) + r ≤ finrank ℝ V) (hj : j + 1 ≤ 2 ^ t + r)
    (φ : Fin j → C((universal V l).Sph, ℝ)) :
    ∃ A : Grassmannian V l, ∃ u : Fin k → V,
      (∀ r, u r ∈ (universal V l).fiber A) ∧ Orthonormal ℝ u ∧
      ∀ i ε ε', orthantIntegral (φ i) A u ε = orthantIntegral (φ i) A u ε' :=
  exists_orthogonal_hyperplanes_of_notMem (fun _ => le_rfl) hasRank_universal
    (EulerPowNotMem.notMem_bundleOrthIdeal_universal hkl hl
      ((eulerPowNotMem_two_pow_add hr fun _ => Nat.succ_le_succ hd).anti hj)) φ

end TopComb.MassAssignments
