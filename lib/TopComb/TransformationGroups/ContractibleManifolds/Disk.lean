module

public import TopComb.Manifold.OneManifold
public import TopComb.TransformationGroups.ContractibleManifolds.Double
import TopComb.Manifold.TopologicalSurface.SphereDisk
import TopComb.TransformationGroups.HomotopySpheres.Recognition
import DifferentialGeometry.Topology.Schoenflies.BrownSchoenflies

/-!
# Compact contractible manifolds bounded by a sphere

A compact contractible `k`-manifold `X` whose boundary is homeomorphic to `Sᵏ⁻¹` is homeomorphic to
the closed ball `Dᵏ`, if `k ≠ 3, 4` (G. E. Bredon, *Introduction to Compact Transformation Groups*,
Academic Press, 1972, p. 232). A manifold of dimension `k = m + 1` is a space with
`TopComb.IsManifoldWithBoundaryOfDim X m`.

For `k = 1` this is the classification of one-manifolds, for `k = 2` the theorem that a compact
surface with nonempty boundary and without first cohomology is a disk. For `k ≥ 5` the double of `X`
is a simply connected closed manifold and a cohomology sphere, so it is homeomorphic to `Sᵏ` by the
topological Poincaré theorem. The boundary of `X` is a bicollared `(k - 1)`-sphere in the double,
and by the generalized Schoenflies theorem of M. Brown the two halves are closed balls.

* `TopComb.IsManifoldWithBoundaryOfDim.nonempty_homeomorph_closedBall`: the theorem.
* `TopComb.IsManifoldWithBoundaryOfDim.nonempty_homeomorph_sphere_iff`: for `k ≥ 6` the boundary of
  a compact contractible `k`-manifold is homeomorphic to `Sᵏ⁻¹` if and only if it is simply
  connected.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace TauCeti Metric

namespace TopComb

/-- The sphere `Sᵐ`, `m ≥ 1`, is path connected. -/
theorem pathConnectedSpace_euclideanSphere {m : ℕ} (hm : m ≠ 0) :
    PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) := by
  refine isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere ?_ 0 zero_le_one)
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  exact_mod_cast (by omega : 1 < m + 1)

namespace IsManifoldWithBoundaryOfDim

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] {m : ℕ}

/-- **Compact contractible one-manifolds** are homeomorphic to `D¹`. -/
theorem nonempty_homeomorph_closedBall_one [ContractibleSpace X]
    (hX : IsManifoldWithBoundaryOfDim X 0) :
    Nonempty (X ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) := by
  have := hX.secondCountableTopology
  rcases classification_oneManifold_of_compactSpace hX with ⟨e, -⟩ | ⟨-, h⟩
  · have hn : ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ = |v 0| := fun v => by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _),
        Real.norm_eq_abs]
    have h₁ : ∀ t : Icc (-1 : ℝ) 1, EuclideanSpace.single (0 : Fin 1) (t : ℝ) ∈
        closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := fun t => by
      rw [mem_closedBall_zero_iff, PiLp.norm_single]
      exact abs_le.2 t.2
    have h₂ : ∀ v : closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
        (v : EuclideanSpace ℝ (Fin 1)) 0 ∈ Icc (-1 : ℝ) 1 := fun v => by
      have h := v.2
      rw [mem_closedBall_zero_iff, hn] at h
      exact abs_le.1 h
    refine ⟨(e.trans (iccHomeoI (-1 : ℝ) 1 (by norm_num)).symm).trans ({
      toFun := fun t => ⟨EuclideanSpace.single 0 (t : ℝ), h₁ t⟩
      invFun := fun v => ⟨v.1 0, h₂ v⟩
      left_inv := fun t => Subtype.ext (by simp)
      right_inv := fun v => Subtype.ext (PiLp.ext fun i => by
        rw [Subsingleton.elim (α := Fin 1) i 0]
        simp)
      continuous_toFun := ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
        rw [Subsingleton.elim (α := Fin 1) i 0]
        simpa using continuous_subtype_val)).subtype_mk h₁
      continuous_invFun := ((PiLp.continuous_apply 2 _ 0).comp
        continuous_subtype_val).subtype_mk h₂ })⟩
  · exact absurd h (hX.nonempty_manifoldBoundary Cech.isAcyclic_of_contractibleSpace).ne_empty

/-- **Compact contractible surfaces** are homeomorphic to `D²`. -/
theorem nonempty_homeomorph_closedBall_two [ContractibleSpace X]
    (hX : IsManifoldWithBoundaryOfDim X 1) :
    Nonempty (X ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1) := by
  have hXa : Cech.IsAcyclic X := Cech.isAcyclic_of_contractibleSpace
  have h₁ : Subsingleton (Cech.cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, 0} (ZMod 2)) 1) :=
    rank_zero_iff.mp (Cardinal.toENat_eq_zero.mp
      ((hXa.isModCohomologyDisk (q := 2) 1).trans (by simp)))
  obtain ⟨e⟩ := Surface.nonempty_homeomorph_closedBall_of_subsingleton_cohomology_one hX
    (hX.nonempty_manifoldBoundary hXa) h₁
  exact ⟨e.trans (Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z => by
    rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff]
    exact (congrArg (· ≤ 1) (Complex.orthonormalBasisOneI.repr.norm_map z)).to_iff.symm)⟩

omit [CompactSpace X] in
/-- **The boundary is bicollared in the double.** For the function `φ` of `exists_collarFunction`
the points of the double with `|4 w| ≤ 1` form a product `Sᵐ × [-1, 1]` with projection `4 w`, if
the boundary is homeomorphic to `Sᵐ`. -/
theorem exists_height_collar {φ : X → ℝ} {c : manifoldBoundary X m × Ico (0 : ℝ) 1 → X}
    (hc : IsCollar (Subtype.val : manifoldBoundary X m → X) c)
    (hφc : ∀ p, φ (c p) = min (p.2 : ℝ) (1 / 2)) (hφr : ∀ x, φ x < 1 / 2 → x ∈ range c)
    {S : Type} [TopologicalSpace S] [CompactSpace S] (e : S ≃ₜ manifoldBoundary X m) :
    ∃ Φ : (S × Icc (-1 : ℝ) 1) ≃ₜ {p : DoubleModel φ // 4 * p.height ∈ Icc (-1 : ℝ) 1},
      ∀ q, 4 * (Φ q).1.height = (q.2 : ℝ) := by
  have hr : ∀ r : Icc (-1 : ℝ) 1, |(r : ℝ) / 4| ≤ 1 / 4 := fun r => by
    rw [abs_div, abs_of_pos (four_pos : (0 : ℝ) < 4)]
    exact div_le_div_of_nonneg_right (abs_le.2 r.2) four_pos.le
  let s : Icc (-1 : ℝ) 1 → Ico (0 : ℝ) 1 := fun r =>
    ⟨|(r : ℝ) / 4|, abs_nonneg _, (hr r).trans_lt (by norm_num)⟩
  have hs : Continuous s := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have h₁ : ∀ q : S × Icc (-1 : ℝ) 1, |(q.2 : ℝ) / 4| = φ (c (e q.1, s q.2)) := fun q => by
    rw [hφc, min_eq_left]
    exact (hr q.2).trans (by norm_num)
  let f : S × Icc (-1 : ℝ) 1 → {p : DoubleModel φ // 4 * p.height ∈ Icc (-1 : ℝ) 1} := fun q =>
    ⟨DoubleModel.ofHeight ((q.2 : ℝ) / 4) (c (e q.1, s q.2)) (h₁ q), by
      rw [DoubleModel.height_ofHeight, mul_div_cancel₀ _ four_ne_zero]
      exact q.2.2⟩
  have hfh : ∀ q, 4 * (f q).1.height = (q.2 : ℝ) := fun q => by
    change 4 * (DoubleModel.ofHeight ((q.2 : ℝ) / 4) (c (e q.1, s q.2)) (h₁ q)).height = _
    rw [DoubleModel.height_ofHeight, mul_div_cancel₀ _ four_ne_zero]
  have hf : Continuous f := (DoubleModel.continuous_ofHeight (by fun_prop)
    (hc.isOpenEmbedding.continuous.comp ((e.continuous.comp continuous_fst).prodMk
      (hs.comp continuous_snd))) h₁).subtype_mk _
  have hbij : Function.Bijective f := by
    constructor
    · intro q q' h
      have h₂ : q.2 = q'.2 := Subtype.ext (by rw [← hfh, ← hfh, h])
      have h₃ : c (e q.1, s q.2) = c (e q'.1, s q'.2) :=
        congrArg (fun p : {p : DoubleModel φ // 4 * p.height ∈ Icc (-1 : ℝ) 1} => p.1.base) h
      exact Prod.ext (e.injective (congrArg Prod.fst (hc.isOpenEmbedding.injective h₃))) h₂
    · rintro ⟨p, hp⟩
      have h₂ : |p.height| ≤ 1 / 4 := abs_le.2 ⟨by linarith [hp.1], by linarith [hp.2]⟩
      rw [p.abs_height] at h₂
      obtain ⟨⟨b, t⟩, ht⟩ := hφr p.base (h₂.trans_lt (by norm_num))
      have h₃ : (t : ℝ) = |p.height| := by
        have h₄ := hφc (b, t)
        rw [ht] at h₄
        rcases min_choice (t : ℝ) (1 / 2) with h₅ | h₅
        · rw [p.abs_height, h₄, h₅]
        · rw [h₄, h₅] at h₂
          norm_num at h₂
      refine ⟨(e.symm b, ⟨4 * p.height, hp⟩), Subtype.ext (DoubleModel.ext_height ?_ ?_)⟩
      · exact mul_left_cancel₀ four_ne_zero (hfh (e.symm b, ⟨4 * p.height, hp⟩))
      · change c (e (e.symm b), s ⟨4 * p.height, hp⟩) = p.base
        rw [e.apply_symm_apply, ← ht]
        refine congrArg c (Prod.ext rfl (Subtype.ext ?_))
        change |4 * p.height / 4| = (t : ℝ)
        rw [mul_div_cancel_left₀ _ four_ne_zero, h₃]
  exact ⟨hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij), hfh⟩

/-- **Compact contractible manifolds of dimension at least five** bounded by a sphere are balls. -/
theorem nonempty_homeomorph_closedBall_of_five_le [ContractibleSpace X] (hm : 4 ≤ m)
    (hX : IsManifoldWithBoundaryOfDim X m)
    (e : manifoldBoundary X m ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    Nonempty (X ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) := by
  have hXa : Cech.IsAcyclic X := Cech.isAcyclic_of_contractibleSpace
  have := hX.secondCountableTopology
  obtain ⟨c, φ, hc, hφ, hφ₀, hB, hφc, hφr⟩ := hX.exists_collarFunction
  have := pathConnectedSpace_euclideanSphere (m := m) (by omega)
  have : PathConnectedSpace (manifoldBoundary X m) := e.symm.surjective.pathConnectedSpace
    e.symm.continuous
  have : CompactSpace (DoubleModel φ) := ComplementaryModel.compactSpace hφ
  have := DoubleModel.simplyConnectedSpace hφ hφ₀ hX hB
  obtain ⟨E⟩ := nonempty_homeomorph_sphere_of_isIntCohomologySphere (M := DoubleModel φ)
    (by omega : 5 ≤ m + 1) (DoubleModel.isLocallyEuclidean hφ hφ₀ hX hB)
    (DoubleModel.isIntCohomologySphere hφ hφ₀ hX hB hXa)
  obtain ⟨Φ, hΦ⟩ := exists_height_collar hc hφc hφr e.symm
  let := metrizableSpaceMetric (DoubleModel φ)
  obtain ⟨-, g, hg, hgr, -⟩ := DifferentialGeometry.Topology.exists_side_disks_of_height_collar E
    (fun p => 4 * p.height) (by fun_prop) Φ hΦ
  have hgr' : range g = {p : DoubleModel φ | 0 ≤ p.height} := by
    rw [hgr]
    exact Set.ext fun p => (mul_nonneg_iff_of_pos_left four_pos : 0 ≤ 4 * p.height ↔ 0 ≤ p.height)
  exact ⟨(DoubleModel.upperHomeomorph hφ hφ₀).trans
    ((hg.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hgr')).symm)⟩

/-- **Compact contractible manifolds bounded by a sphere are balls** (Bredon, *Introduction to
Compact Transformation Groups*, p. 232). A compact contractible manifold `X` of dimension
`k = m + 1 ≠ 3, 4` whose boundary is homeomorphic to `Sᵏ⁻¹` is homeomorphic to `Dᵏ`. -/
theorem nonempty_homeomorph_closedBall [ContractibleSpace X] (h₂ : m ≠ 2) (h₃ : m ≠ 3)
    (hX : IsManifoldWithBoundaryOfDim X m)
    (e : manifoldBoundary X m ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    Nonempty (X ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) := by
  rcases m with _ | _ | m
  · exact hX.nonempty_homeomorph_closedBall_one
  · exact hX.nonempty_homeomorph_closedBall_two
  · exact hX.nonempty_homeomorph_closedBall_of_five_le (by omega) e

/-- **Boundaries of compact contractible manifolds** (Bredon, *Introduction to Compact
Transformation Groups*, p. 232). The boundary of a compact contractible manifold of dimension
`k = m + 1 > 5` is homeomorphic to `Sᵏ⁻¹` if and only if it is simply connected. -/
theorem nonempty_homeomorph_sphere_iff [ContractibleSpace X] (hm : 5 ≤ m)
    (hX : IsManifoldWithBoundaryOfDim X m) :
    Nonempty (manifoldBoundary X m ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) ↔
      SimplyConnectedSpace (manifoldBoundary X m) := by
  constructor
  · rintro ⟨e⟩
    have := simplyConnectedSpace_sphere_euclideanSpace (n := m) (by omega)
    exact e.toHomotopyEquiv.simplyConnectedSpace
  · intro
    have : CompactSpace (manifoldBoundary X m) :=
      isCompact_iff_compactSpace.1 (isClosed_manifoldBoundary hX).isCompact
    refine nonempty_homeomorph_sphere_of_isIntCohomologySphere hm ?_
      (hX.isIntCohomologySphere_manifoldBoundary Cech.isAcyclic_of_contractibleSpace (by omega))
    let := hX.chartedSpace
    rw [manifoldBoundary_eq_boundary]
    exact Cech.isLocallyEuclidean_of_chartedSpace

end IsManifoldWithBoundaryOfDim

end TopComb
