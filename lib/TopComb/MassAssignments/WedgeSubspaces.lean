module

public import TopComb.MassAssignments.AffineScheme
public import TopComb.MassAssignments.Measures
public import TopComb.MassAssignments.IotaNumbers
public import TopComb.MassAssignments.TautologicalNumbers
public import TopComb.MassAssignments.WedgeBundles
public import TopComb.StiefelWhitney.DualProducts

/-!
# Equipartitions of functions and measures on a sphere by wedges

Let `V` be a Euclidean space of dimension `n`, let `V' 1, …, V' k` be proper subspaces of `V`, and
let `j ≤ ι_k(n + 1, …, n + 1)`. Then for `j` integrable functions on the sphere `S(V)` there are
subspaces `U r ⊇ V' r` with `dim U r = dim V' r + 1` and unit vectors `v r ∈ ℝ ⊕ U r` such that for
each function the integrals over the `2 ^ k` intersections of the open wedges of `± v r` and `U r`
are equal (`TopComb.MassAssignments.exists_wedges`; the case of prescribed dimensions of the `U r`
is `TopComb.MassAssignments.exists_wedges_of_finrank`, and the case of caps, `U r = V`, is
`TopComb.MassAssignments.exists_caps`). For one wedge the condition is `j ≤ n`
(`TopComb.MassAssignments.exists_wedge`). For arbitrary finite measures on the sphere each of the
open sets has at most the part `2 ^ (-k)` of the measure
(`TopComb.MassAssignments.exists_wedges_measure_le`).

The results are first proved for functions and measures on an arbitrary space `Ω` with a map to `V`
(`TopComb.MassAssignments.exists_setIntegral_wedges_eq`,
`TopComb.MassAssignments.exists_measure_wedges_le`): the sphere is one example, and an affine
hyperplane of `V` another.

The space of parameters is the product of the projective spaces of the lines `L r` orthogonal to
`V' r`, with the bundles `ℝ ⊕ V' r ⊕ L r` (`TopComb.MassAssignments.sumPlane`). Their classes are
computed in `TopComb.MassAssignments.eulerForm_pow_notMem_sumPlane`.

## References

* P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass assignments*, Doc. Math. 30 (2025),
  no. 1, 41–104, arXiv:2303.01085, Section 9.
* P. Schnider, *Equipartitions with wedges and cones*, arXiv:1910.13352.
* P. Soberón, Y. Takahashi, *Lifting methods in mass partition problems*, Int. Math. Res. Not. IMRN.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Metric Module Function
open scoped RealInnerProductSpace
open TopComb.Height TopComb.ProjectionBundle

namespace TopComb.MassAssignments

section Bundles

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {k : ℕ}

/-- The product of the projective spaces of the lines orthogonal to the subspaces `V' r`. -/
abbrev LinesPerpProd (V' : Fin k → Submodule ℝ V) : Type :=
  FibProj fun r => constSubspace Unit (V' r)ᗮ

/-- The projection to the space of the lines orthogonal to `V' r`. -/
def lineProj (V' : Fin k → Submodule ℝ V) (r : Fin k) : C(LinesPerpProd V', LinesPerp (V' r)) :=
  FibProj.proj (E := fun r => constSubspace Unit (V' r)ᗮ) r

/-- The bundle over the product of the spaces of the lines `L r` orthogonal to `V' r` with the fibre
`V' r ⊕ L r`. -/
def wedgePlane (V' : Fin k → Submodule ℝ V) (r : Fin k) : ProjectionBundle (LinesPerpProd V') V :=
  (containing (V' r)).pullback (lineProj V' r)

/-- The bundle over the product of the spaces of the lines `L r` orthogonal to `V' r` with the fibre
`ℝ ⊕ V' r ⊕ L r`. -/
def sumPlane (V' : Fin k → Submodule ℝ V) (r : Fin k) :
    ProjectionBundle (LinesPerpProd V') (WithLp 2 (ℝ × V)) :=
  (trivial _ ℝ).sum (wedgePlane V' r)

theorem hasRank_wedgePlane (V' : Fin k → Submodule ℝ V) (r : Fin k) :
    (wedgePlane V' r).HasRank (1 + finrank ℝ (V' r)) := (hasRank_containing _).pullback _

theorem hasRank_sumPlane (V' : Fin k → Submodule ℝ V) (r : Fin k) :
    (sumPlane V' r).HasRank (finrank ℝ ℝ + (1 + finrank ℝ (V' r))) :=
  hasRank_trivial.sum (hasRank_wedgePlane V' r)

theorem le_fiber_wedgePlane (V' : Fin k → Submodule ℝ V) (r : Fin k) (b : LinesPerpProd V') :
    V' r ≤ (wedgePlane V' r).fiber b := le_fiber_containing _ _

theorem mem_fiber_sumPlane {V' : Fin k → Submodule ℝ V} {r : Fin k} {b : LinesPerpProd V'}
    {v : WithLp 2 (ℝ × V)} : v ∈ (sumPlane V' r).fiber b ↔ v.snd ∈ (wedgePlane V' r).fiber b := by
  rw [sumPlane, mem_fiber_sum, fiber_trivial]
  simp

/-- The dual classes of `ℝ ⊕ V' r ⊕ L r` are the powers of the class `x r` of the projective space
of the lines `L r`. -/
theorem cls_dualSW_sumPlane (V' : Fin k → Submodule ℝ V) (r : Fin k) (i : ℕ) :
    cls i ((hasRank_sumPlane V' r).dualSW i) =
      FibProj.cl (fun r => constSubspace Unit (V' r)ᗮ) r ^ i := by
  have h1 : (hasRank_sumPlane V' r).dualSeries =
      ((constSubspace Unit (V' r)ᗮ).hasRank_tautLine.dualSeries).map
        (pullRing (lineProj V' r)) := by
    have h2 := HasRank.dualSeries_sum (hasRank_trivial (X := LinesPerpProd V') (V := ℝ))
      (hasRank_wedgePlane V' r)
    have h3 : (hasRank_wedgePlane V' r).dualSeries =
        (hasRank_containing (V' r)).dualSeries.map (pullRing (lineProj V' r)) :=
      (hasRank_containing (V' r)).dualSeries_pullback (lineProj V' r)
    rw [HasRank.dualSeries_trivial, one_mul, h3, dualSeries_containing] at h2
    exact h2
  rw [← HasRank.coeff_dualSeries, h1, PowerSeries.coeff_map, HasRank.coeff_dualSeries,
    cls_dualSW_tautLine, map_pow]
  rfl

/-- The monomial `∏ x_r ^ (d r - 1)` in the cohomology of a product of projective spaces of
dimensions `d r - 1` is not zero. -/
theorem prod_cl_pow_ne_zero (V' : Fin k → Submodule ℝ V) (hV' : ∀ r, V' r ≠ ⊤) :
    ∏ r, FibProj.cl (fun r => constSubspace Unit (V' r)ᗮ) r ^ (finrank ℝ (V' r)ᗮ - 1) ≠ 0 := by
  have hr (r : Fin k) := hasRank_constSubspace (X := Unit) (V' r)ᗮ
  let M : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun r => finrank ℝ (V' r)ᗮ - 1
  let p : MvPolynomial (Fin k) (ZMod 2) := MvPolynomial.monomial M 1
  have hd (r : Fin k) (i : ℕ) (hi : 0 < i) : (hr r).dualSW i = 0 :=
    (hr r).dualSW_eq_zero_of_injective (.const _ (V' r)ᗮ.orthogonalProjectionOnto)
      (fun _ v hv h0 => by
        rw [← (V' r)ᗮ.starProjection_eq_self_iff.2 (mem_fiber_constSubspace.1 hv)]
        exact congrArg Subtype.val h0) (by omega)
  have h1 := HasRank.map_mem_span_swPoly_iff (m := fun _ => 0) hr hd (by
    simp only [HasRank.dualSW_zero]
    have := nontrivial_hRing (X := Unit)
    exact (Finset.prod_eq_one fun _ _ => rfl).trans_ne one_ne_zero) p
  have h2 : p ∉ Ideal.span (Set.range fun r =>
      (MvPolynomial.X r : MvPolynomial (Fin k) (ZMod 2)) ^ (finrank ℝ (V' r)ᗮ + 0)) := by
    refine (not_mem_span_X_pow_iff_lt _ _).2 ⟨M, fun r => ?_, ?_⟩
    · have h3 := (V' r).finrank_add_finrank_orthogonal
      have h4 := Submodule.finrank_lt (hV' r)
      change finrank ℝ (V' r)ᗮ - 1 < _
      omega
    · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl]
      exact one_ne_zero
  have h5 := (not_congr h1).2 h2
  intro h0
  refine h5 ?_
  have h6 := (FibProj.eval₂_eq_zero_iff hr (p := p.map (algebraMap (ZMod 2) (HRing Unit)))).1 (by
    rw [MvPolynomial.map_monomial, map_one, MvPolynomial.eval₂_monomial, map_one, one_mul,
      Finsupp.prod_fintype _ _ fun _ => pow_zero _]
    exact h0)
  rw [swIdeal_eq_relIdeal] at h6
  exact h6

/-- **The classes of the bundles `ℝ ⊕ V' r ⊕ L r`.** Let `n = dim V`. If `e_k ^ j` is not in the
ideal `(x₁ ^ (n + 1), …, x_k ^ (n + 1))`, then it is not in the ideal of the relations of the
bundles `ℝ ⊕ V' r ⊕ L r` over the product of the projective spaces of the lines `L r` orthogonal to
the proper subspaces `V' r`. -/
theorem eulerForm_pow_notMem_sumPlane (V' : Fin k → Submodule ℝ V) (hV' : ∀ r, V' r ≠ ⊤) {j : ℕ}
    (hj : EulerPowNotMem (fun _ : Fin k => finrank ℝ V + 1) j) :
    eulerForm k (HRing (LinesPerpProd V')) ^ j ∉ swIdeal (hasRank_sumPlane V') := by
  have h1 (r : Fin k) := (V' r).finrank_add_finrank_orthogonal
  have h2 (r : Fin k) := Submodule.finrank_lt (hV' r)
  have key := eulerPowNotMemRel_swPoly_iff (d := fun r => finrank ℝ (V' r)ᗮ - 1)
    (hasRank_sumPlane V') (fun r i hi => ?_) ?_ j
  · rw [swIdeal_eq_relIdeal]
    refine key.2 ?_
    refine hj.mono fun r => ?_
    have := h1 r
    have := h2 r
    rw [finrank_self]
    omega
  · refine (hasRank_sumPlane V' r).dualSW_eq_zero_of_injective (.const _ (.id ℝ _))
      (fun _ v _ h0 => h0) ?_
    have := h1 r
    have := h2 r
    have h3 : finrank ℝ (WithLp 2 (ℝ × V)) = 1 + finrank ℝ V := by
      rw [(WithLp.linearEquiv 2 ℝ (ℝ × V)).finrank_eq, Module.finrank_prod, finrank_self]
    rw [h3, finrank_self]
    omega
  · simp only [cls_dualSW_sumPlane]
    exact prod_cl_pow_ne_zero V' hV'

end Bundles

/-! ### Functions and measures on a space over `V` -/

section General

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {k j : ℕ} {Ω : Type*} [TopologicalSpace Ω] [T2Space Ω] [MeasurableSpace Ω]
  [BorelSpace Ω]

/-- **Equal integrals over intersections of wedges.** Let `V` be a Euclidean space of dimension `n`,
let `q : Ω → V` be a continuous map from a space with a finite measure `μ`, let `V' 1, …, V' k` be
proper subspaces of `V`, and let `e_k ^ j ∉ (x₁ ^ (n + 1), …, x_k ^ (n + 1))`. Assume that for every
`U ⊇ V' r` with `dim U = dim V' r + 1` and every unit vector `v ∈ ℝ ⊕ U` the preimage in `Ω` of the
boundary of the wedges of `v` and `U` is a null set. Then for `j` functions that are integrable
with respect to `μ` there are subspaces `U r ⊇ V' r` of dimension `dim V' r + 1` and unit vectors
`v r ∈ ℝ ⊕ U r` such that for each function the integrals over the preimages of the `2 ^ k`
intersections of the open wedges of `± v r` and `U r` are equal. -/
theorem exists_setIntegral_wedges_eq [NormalSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [μ.InnerRegularCompactLTTop] [μ.WeaklyRegular] {q : Ω → V} (hq : Continuous q)
    (V' : Fin k → Submodule ℝ V) (hV' : ∀ r, V' r ≠ ⊤)
    (h0 : ∀ r (U : Submodule ℝ V) (v : WithLp 2 (ℝ × V)), V' r ≤ U →
      finrank ℝ U = finrank ℝ (V' r) + 1 → v.snd ∈ U → ‖v‖ = 1 → ∀ᵐ x ∂μ, wedgeFun U v (q x) ≠ 0)
    (hj : EulerPowNotMem (fun _ : Fin k => finrank ℝ V + 1) j) {Φ : Fin j → Ω → ℝ}
    (hΦ : ∀ i, Integrable (Φ i) μ) :
    ∃ (U : Fin k → Submodule ℝ V) (v : Fin k → WithLp 2 (ℝ × V)),
      (∀ r, V' r ≤ U r ∧ finrank ℝ (U r) = finrank ℝ (V' r) + 1 ∧ (v r).snd ∈ U r ∧ ‖v r‖ = 1) ∧
        ∀ i (ε : Fin k → ℤˣ),
          ∫ x in {x | ∀ r, 0 < ((ε r : ℤ) : ℝ) * wedgeFun (U r) (v r) (q x)}, Φ i x ∂μ =
            1 / 2 ^ k * ∫ x, Φ i x ∂μ := by
  have hrk (r : Fin k) (b : LinesPerpProd V') :
      finrank ℝ ((wedgePlane V' r).fiber b) = finrank ℝ (V' r) + 1 := by
    rw [hasRank_wedgePlane V' r b, add_comm]
  have key := exists_setIntegral_orthant_eq_of_notMem (μ := μ) (hasRank_sumPlane V')
    (eulerForm_pow_notMem_sumPlane V' hV' hj)
    (h := fun r u x => u.vec.fst * ‖(wedgePlane V' r).pr u.pt (q x)‖ + ⟪q x, u.vec.snd⟫)
    (fun r => ?_) (fun r u x => ?_) (fun r u => ?_) hΦ
  · obtain ⟨b, u, hu, hφ⟩ := key
    refine ⟨fun r => (wedgePlane V' r).fiber b, fun r => (u r).vec, fun r =>
      ⟨le_fiber_wedgePlane V' r b, hrk r b, mem_fiber_sumPlane.1 (hu r ▸ (u r).vec_mem),
        (u r).norm_vec⟩, fun i ε => ?_⟩
    rw [← hφ i ε]
    simp only [wedgeFun, starProjection_fiber, hu]
  · have h1 : Continuous fun a : (sumPlane V' r).Sph × Ω => (wedgePlane V' r).pr a.1.pt (q a.2) :=
      ((wedgePlane V' r).pr.continuous.comp (Sph.continuous_pt.comp continuous_fst)).clm_apply
        (hq.comp continuous_snd)
    exact (((WithLp.continuous_fst 2 ℝ V).comp (Sph.continuous_vec.comp continuous_fst)).mul
      h1.norm).add ((hq.comp continuous_snd).inner
        ((WithLp.continuous_snd 2 ℝ V).comp (Sph.continuous_vec.comp continuous_fst)))
  · simp only [Sph.vec_neg_one_smul, Sph.pt_smul, WithLp.neg_fst, WithLp.neg_snd, inner_neg_right]
    ring
  · have h1 := h0 r _ u.vec (le_fiber_wedgePlane V' r u.pt) (hrk r _)
      (mem_fiber_sumPlane.1 u.vec_mem) u.norm_vec
    simp only [wedgeFun, starProjection_fiber] at h1
    exact h1

/-- **Finite measures and intersections of wedges.** Let `V` be a Euclidean space of dimension `n`,
let `q : Ω → V` be a continuous map, let `V' 1, …, V' k` be proper subspaces of `V`, and let
`e_k ^ j ∉ (x₁ ^ (n + 1), …, x_k ^ (n + 1))`. Then for `j` finite measures on `Ω` there are
subspaces `U r ⊇ V' r` of dimension `dim V' r + 1` and unit vectors `v r ∈ ℝ ⊕ U r` such that for
each measure the preimages of the `2 ^ k` intersections of the open wedges of `± v r` and `U r` have
at most the part `2 ^ (-k)` of the measure of `Ω`. -/
theorem exists_measure_wedges_le (μ : Fin j → Measure Ω) [∀ i, IsFiniteMeasure (μ i)]
    [∀ i, (μ i).InnerRegularCompactLTTop] {q : Ω → V} (hq : Continuous q)
    (V' : Fin k → Submodule ℝ V) (hV' : ∀ r, V' r ≠ ⊤)
    (hj : EulerPowNotMem (fun _ : Fin k => finrank ℝ V + 1) j) :
    ∃ (U : Fin k → Submodule ℝ V) (v : Fin k → WithLp 2 (ℝ × V)),
      (∀ r, V' r ≤ U r ∧ finrank ℝ (U r) = finrank ℝ (V' r) + 1 ∧ (v r).snd ∈ U r ∧ ‖v r‖ = 1) ∧
        ∀ i (ε : Fin k → ℤˣ),
          μ i {x | ∀ r, 0 < ((ε r : ℤ) : ℝ) * wedgeFun (U r) (v r) (q x)} ≤ μ i univ / 2 ^ k := by
  have key := exists_measure_region_le_of_notMem (hasRank_sumPlane V')
    (eulerForm_pow_notMem_sumPlane V' hV' hj)
    (fun r v b x => v.fst * ‖(wedgePlane V' r).pr b (q x)‖ + ⟪q x, v.snd⟫) (fun r => ?_)
    (fun r v b x => ?_) (fun i _ => μ i) (fun i => isContinuousFamily_const (μ i))
  · obtain ⟨b, v, hv, hφ⟩ := key
    refine ⟨fun r => (wedgePlane V' r).fiber b, v, fun r => ⟨le_fiber_wedgePlane V' r b, ?_,
      mem_fiber_sumPlane.1 (hv r).1, (hv r).2⟩, fun i ε => ?_⟩
    · rw [hasRank_wedgePlane V' r b, add_comm]
    · simpa only [wedgeFun, starProjection_fiber] using hφ i ε
  · have h1 : Continuous fun a : WithLp 2 (ℝ × V) × LinesPerpProd V' × Ω =>
        (wedgePlane V' r).pr a.2.1 (q a.2.2) :=
      ((wedgePlane V' r).pr.continuous.comp (continuous_fst.comp continuous_snd)).clm_apply
        (hq.comp (continuous_snd.comp continuous_snd))
    exact (((WithLp.continuous_fst 2 ℝ V).comp continuous_fst).mul h1.norm).add
      ((hq.comp (continuous_snd.comp continuous_snd)).inner
        ((WithLp.continuous_snd 2 ℝ V).comp continuous_fst))
  · simp only [WithLp.neg_fst, WithLp.neg_snd, inner_neg_right]
    ring

end General

/-! ### Functions and measures on the sphere -/

section Sphere

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {k j : ℕ}

/-- **Equipartitions by wedges with prescribed subspaces** (P. V. M. Blagojević, M. C. Crabb, *Many
partitions of mass assignments*, Doc. Math. 30 (2025), Section 9). Let `V` be a Euclidean space of
dimension `n`, let `V' 1, …, V' k`, `k ≥ 1`, be subspaces of `V` with `1 ≤ dim V' r ≤ n - 1`, and
let `j ≤ ι_k(n + 1, …, n + 1)`. Then for `j` integrable functions on the unit sphere of `V` there
are subspaces `U r ⊇ V' r` of dimension `dim V' r + 1` and unit vectors `v r ∈ ℝ ⊕ U r` such that
for each function the integrals over the `2 ^ k` intersections of the open wedges of `± v r` and
`U r` are equal. -/
theorem exists_wedges (hk : 0 < k) (V' : Fin k → Submodule ℝ V) (h1 : ∀ r, 1 ≤ finrank ℝ (V' r))
    (h2 : ∀ r, finrank ℝ (V' r) < finrank ℝ V) (hj : j ≤ iota fun _ : Fin k => finrank ℝ V + 1)
    {φ : Fin j → sphere (0 : V) 1 → ℝ}
    (hφ : ∀ i, Integrable (φ i) (volume : Measure V).toSphere) :
    ∃ (U : Fin k → Submodule ℝ V) (v : Fin k → WithLp 2 (ℝ × V)),
      (∀ r, V' r ≤ U r ∧ finrank ℝ (U r) = finrank ℝ (V' r) + 1 ∧ (v r).snd ∈ U r ∧ ‖v r‖ = 1) ∧
        ∀ i (ε : Fin k → ℤˣ),
          ∫ z in {z : sphere (0 : V) 1 | ∀ r, 0 < ((ε r : ℤ) : ℝ) * wedgeFun (U r) (v r) (z : V)},
            φ i z ∂(volume : Measure V).toSphere =
              1 / 2 ^ k * ∫ z, φ i z ∂(volume : Measure V).toSphere := by
  refine exists_setIntegral_wedges_eq continuous_subtype_val V' (fun r h => ?_)
    (fun r U v _ hU _ hv => ?_) ((eulerPowNotMem_iff_le_iota hk fun _ => Nat.succ_pos _).2 hj) hφ
  · have := h2 r
    rw [h, finrank_top] at this
    exact lt_irrefl _ this
  · rw [ae_iff]
    simp only [not_not]
    refine toSphere_setOf_wedgeFun_eq_zero (by rw [hU]; exact Nat.succ_le_succ (h1 r)) fun h => ?_
    rw [h, norm_zero] at hv
    exact zero_ne_one hv

/-- **Equipartitions by wedges** (P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass
assignments*, Doc. Math. 30 (2025), Section 9). Let `V` be a Euclidean space of dimension `n`, let
`k ≥ 1` and `2 ≤ m r ≤ n` for `1 ≤ r ≤ k`, and let `j ≤ ι_k(n + 1, …, n + 1)`. Then for `j`
integrable functions on the unit sphere of `V` there are subspaces `U r` of dimension `m r` and
unit vectors `v r ∈ ℝ ⊕ U r` such that for each function the integrals over the `2 ^ k`
intersections of the open wedges of `± v r` and `U r` are equal. -/
theorem exists_wedges_of_finrank (hk : 0 < k) {m : Fin k → ℕ} (h1 : ∀ r, 2 ≤ m r)
    (h2 : ∀ r, m r ≤ finrank ℝ V) (hj : j ≤ iota fun _ : Fin k => finrank ℝ V + 1)
    {φ : Fin j → sphere (0 : V) 1 → ℝ}
    (hφ : ∀ i, Integrable (φ i) (volume : Measure V).toSphere) :
    ∃ (U : Fin k → Submodule ℝ V) (v : Fin k → WithLp 2 (ℝ × V)),
      (∀ r, finrank ℝ (U r) = m r ∧ (v r).snd ∈ U r ∧ ‖v r‖ = 1) ∧
        ∀ i (ε : Fin k → ℤˣ),
          ∫ z in {z : sphere (0 : V) 1 | ∀ r, 0 < ((ε r : ℤ) : ℝ) * wedgeFun (U r) (v r) (z : V)},
            φ i z ∂(volume : Measure V).toSphere =
              1 / 2 ^ k * ∫ z, φ i z ∂(volume : Measure V).toSphere := by
  have h3 (r : Fin k) : ∃ W : Submodule ℝ V, finrank ℝ W = m r - 1 := by
    obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank
      (show m r - 1 ≤ finrank ℝ V by have := h2 r; omega)
    exact ⟨Submodule.span ℝ (Set.range f), by rw [finrank_span_eq_card hf, Fintype.card_fin]⟩
  choose W hW using h3
  obtain ⟨U, v, hU, hφ'⟩ := exists_wedges hk W (fun r => by rw [hW]; have := h1 r; omega)
    (fun r => by rw [hW]; have := h1 r; have := h2 r; omega) hj hφ
  refine ⟨U, v, fun r => ⟨?_, (hU r).2.2⟩, hφ'⟩
  rw [(hU r).2.1, hW]
  have := h1 r
  omega

/-- **Equipartitions of functions on the sphere by caps** (P. V. M. Blagojević, M. C. Crabb, *Many
partitions of mass assignments*, Doc. Math. 30 (2025), Section 9). Let `V` be a Euclidean space of
dimension `n ≥ 2`, let `k ≥ 1` and `j ≤ ι_k(n + 1, …, n + 1)`. For `j` integrable functions on the
unit sphere of `V` there are unit vectors `(t r, w r)` of `ℝ ⊕ V` such that for each function the
integrals over the `2 ^ k` intersections of the open caps `{z | ± (t r + ⟪z, w r⟫) > 0}` are
equal. -/
theorem exists_caps (hk : 0 < k) (hn : 2 ≤ finrank ℝ V)
    (hj : j ≤ iota fun _ : Fin k => finrank ℝ V + 1) {φ : Fin j → sphere (0 : V) 1 → ℝ}
    (hφ : ∀ i, Integrable (φ i) (volume : Measure V).toSphere) :
    ∃ v : Fin k → WithLp 2 (ℝ × V), (∀ r, ‖v r‖ = 1) ∧ ∀ i (ε : Fin k → ℤˣ),
      ∫ z in {z : sphere (0 : V) 1 |
          ∀ r, 0 < ((ε r : ℤ) : ℝ) * ((v r).fst + ⟪(z : V), (v r).snd⟫)},
        φ i z ∂(volume : Measure V).toSphere =
          1 / 2 ^ k * ∫ z, φ i z ∂(volume : Measure V).toSphere := by
  obtain ⟨U, v, hU, h⟩ := exists_wedges_of_finrank hk (m := fun _ => finrank ℝ V) (fun _ => hn)
    (fun _ => le_rfl) hj hφ
  refine ⟨v, fun r => (hU r).2.2, fun i ε => ?_⟩
  rw [← h i ε]
  congr 2
  ext z
  refine forall_congr' fun r => ?_
  rw [wedgeFun_of_mem (by rw [Submodule.eq_top_of_finrank_eq (hU r).1]; exact Submodule.mem_top)
    (mem_sphere_zero_iff_norm.1 z.2)]

/-- **Finite measures on the sphere and wedges.** Let `V` be a Euclidean space of dimension `n`, let
`V' 1, …, V' k`, `k ≥ 1`, be proper subspaces of `V`, and let `j ≤ ι_k(n + 1, …, n + 1)`. Then for
`j` finite Borel measures on the unit sphere of `V` there are subspaces `U r ⊇ V' r` of dimension
`dim V' r + 1` and unit vectors `v r ∈ ℝ ⊕ U r` such that for each measure the `2 ^ k` intersections
of the open wedges of `± v r` and `U r` have at most the part `2 ^ (-k)` of the measure of the
sphere. -/
theorem exists_wedges_measure_le (hk : 0 < k) (V' : Fin k → Submodule ℝ V)
    (h2 : ∀ r, finrank ℝ (V' r) < finrank ℝ V) (hj : j ≤ iota fun _ : Fin k => finrank ℝ V + 1)
    (μ : Fin j → Measure (sphere (0 : V) 1)) [∀ i, IsFiniteMeasure (μ i)] :
    ∃ (U : Fin k → Submodule ℝ V) (v : Fin k → WithLp 2 (ℝ × V)),
      (∀ r, V' r ≤ U r ∧ finrank ℝ (U r) = finrank ℝ (V' r) + 1 ∧ (v r).snd ∈ U r ∧ ‖v r‖ = 1) ∧
        ∀ i (ε : Fin k → ℤˣ),
          μ i {z | ∀ r, 0 < ((ε r : ℤ) : ℝ) * wedgeFun (U r) (v r) (z : V)} ≤
            μ i univ / 2 ^ k := by
  refine exists_measure_wedges_le μ continuous_subtype_val V' (fun r h => ?_)
    ((eulerPowNotMem_iff_le_iota hk fun _ => Nat.succ_pos _).2 hj)
  have := h2 r
  rw [h, finrank_top] at this
  exact lt_irrefl _ this

/-- **One wedge** (P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass assignments*, Doc.
Math. 30 (2025), Section 9; for one wedge without a prescribed subspace P. Schnider, *Equipartitions
with wedges and cones*, and P. Soberón, Y. Takahashi, *Lifting methods in mass partition problems*).
Let `V` be a Euclidean space of dimension `n`, let `V'` be a subspace with `1 ≤ dim V' ≤ n - 1`, and
let `j ≤ n`. For `j` integrable functions on the unit sphere of `V` there are a subspace `U ⊇ V'` of
dimension `dim V' + 1` and a unit vector `v ∈ ℝ ⊕ U` such that for each function the integrals over
the two closed wedges `W(v, U)` and `W(-v, U)` are half of the integral over the sphere. -/
theorem exists_wedge (V' : Submodule ℝ V) (h1 : 1 ≤ finrank ℝ V')
    (h2 : finrank ℝ V' < finrank ℝ V) (hj : j ≤ finrank ℝ V) {φ : Fin j → sphere (0 : V) 1 → ℝ}
    (hφ : ∀ i, Integrable (φ i) (volume : Measure V).toSphere) :
    ∃ (U : Submodule ℝ V) (v : WithLp 2 (ℝ × V)), V' ≤ U ∧ finrank ℝ U = finrank ℝ V' + 1 ∧
      v.snd ∈ U ∧ ‖v‖ = 1 ∧ ∀ i,
        ∫ z in {z : sphere (0 : V) 1 | 0 ≤ wedgeFun U v (z : V)}, φ i z
            ∂(volume : Measure V).toSphere =
          1 / 2 * ∫ z, φ i z ∂(volume : Measure V).toSphere ∧
        ∫ z in {z : sphere (0 : V) 1 | 0 ≤ wedgeFun U (-v) (z : V)}, φ i z
            ∂(volume : Measure V).toSphere =
          1 / 2 * ∫ z, φ i z ∂(volume : Measure V).toSphere := by
  obtain ⟨U, v, hU, hφ'⟩ := exists_wedges (k := 1) one_pos (fun _ => V') (fun _ => h1)
    (fun _ => h2) (by rwa [iota_one (Nat.succ_pos _), Nat.add_sub_cancel]) hφ
  obtain ⟨h3, h4, h5, h6⟩ := hU 0
  have hnull : ∀ᵐ z : sphere (0 : V) 1 ∂(volume : Measure V).toSphere,
      wedgeFun (U 0) (v 0) (z : V) ≠ 0 := by
    rw [ae_iff]
    simp only [not_not]
    refine toSphere_setOf_wedgeFun_eq_zero (by rw [h4]; exact Nat.succ_le_succ h1) fun h => ?_
    rw [h, norm_zero] at h6
    exact zero_ne_one h6
  refine ⟨U 0, v 0, h3, h4, h5, h6, fun i => ⟨?_, ?_⟩⟩
  · rw [← pow_one (2 : ℝ), ← hφ' i fun _ => 1]
    refine setIntegral_congr_set ?_
    filter_upwards [hnull] with z hz
    refine ⟨fun h r => ?_, fun h => ?_⟩
    · rw [Subsingleton.elim r 0, Units.val_one, Int.cast_one, one_mul]
      exact lt_of_le_of_ne h hz.symm
    · have := h 0
      rw [Units.val_one, Int.cast_one, one_mul] at this
      exact this.le
  · rw [← pow_one (2 : ℝ), ← hφ' i fun _ => -1]
    refine setIntegral_congr_set ?_
    filter_upwards [hnull] with z hz
    refine ⟨fun h r => ?_, fun h => ?_⟩
    · have h' : 0 ≤ -wedgeFun (U 0) (v 0) (z : V) := by rw [← wedgeFun_neg]; exact h
      rw [Subsingleton.elim r 0, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
        neg_one_mul]
      exact lt_of_le_of_ne h' (neg_ne_zero.2 hz).symm
    · have := h 0
      rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
        ← wedgeFun_neg] at this
      exact this.le

end Sphere

end TopComb.MassAssignments
