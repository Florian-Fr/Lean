module

public import TopComb.UncountableUnions.AdmissibleSets
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
import TopComb.UncountableUnions.ConvexBodies
import TopComb.Dimension.SpernerInvariance
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.TietzeExtension

/-!
# Arbitrary unions of topological simplices

A topological `n`-simplex in `ℝⁿ` is a subset that is homeomorphic to a nondegenerate closed
`n`-simplex in `ℝⁿ`. By invariance of domain it is contained in the closure of its interior, so the
union of an arbitrary family of topological `n`-simplices in `ℝⁿ` has the Baire property. For
`n ≥ 2` such a union need not be Lebesgue measurable.

For the example let `K` be a closed set of real numbers with positive measure and without rational
points, and let `C` be the set of the points in `ℝⁿ` with all coordinates in `K`. Every point `x`
of `C` lies in a topological `n`-simplex that meets `C` only in `x`: a neighbourhood, with a cusp at
`x`, of the graph of a function that maps the points of `K` close to `x₀` into the complement of
`K`. The union of the topological `n`-simplices that meet `C` in a subset of a fixed nonmeasurable
subset `N` of `C` meets `C` in `N`.

## Main results

* `exists_subset_not_nullMeasurableSet`: a set of positive outer measure in `ℝⁿ`, `n ≥ 1`, has a
  subset that is not Lebesgue measurable.
* `IsTopologicalSimplex.isAdmissible`, `baireMeasurableSet_sUnion_topologicalSimplex`: the Baire
  property.
* `exists_topologicalSimplices_not_nullMeasurableSet`: a union that is not Lebesgue measurable.

## References

* M. Balcerzak, A. Kharazishvili, *On uncountable unions and intersections of measurable sets*,
  Georgian Math. J. 6 (1999), 201–212.
-/

@[expose] public section

open Set Topology MeasureTheory Metric Filter Module
open scoped ENNReal

namespace TopComb.UncountableUnions

/-! ### Subsets that are not Lebesgue measurable -/

/-- A set of positive outer Haar measure has a subset that is not null-measurable: the intersection
with a translate of a set of representatives for the cosets of a countable dense subgroup. -/
theorem exists_subset_not_nullMeasurableSet_of_dense {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (D : AddSubgroup E) [Countable D] (hD : Dense (D : Set E))
    {A : Set E} (hA : μ A ≠ 0) : ∃ N ⊆ A, ¬ NullMeasurableSet N μ := by
  by_contra! h
  let r : E → E := fun x ↦ (QuotientAddGroup.mk x : E ⧸ D).out
  have hr : ∀ x, x - r x ∈ D := fun x ↦ by
    have : (QuotientAddGroup.mk (r x) : E ⧸ D) = QuotientAddGroup.mk x := Quotient.out_eq' _
    have := QuotientAddGroup.eq.1 this
    rwa [neg_add_eq_sub] at this
  have hcover : A ⊆ ⋃ d : D, A ∩ {x | x - r x = d} := fun x hx ↦
    mem_iUnion.2 ⟨⟨_, hr x⟩, hx, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : D, μ (A ∩ {x | x - r x = d}) ≠ 0 := by
    by_contra! hall
    exact hA (measure_mono_null hcover (measure_iUnion_null hall))
  obtain ⟨T, hT, hTm, hTe⟩ := (h _ inter_subset_left :
    NullMeasurableSet (A ∩ {x | x - r x = d}) μ).exists_measurable_subset_ae_eq
  have hnhds := Measure.sub_mem_nhds_zero_of_addHaar_pos μ T hTm
    (by rw [measure_congr hTe]; exact pos_iff_ne_zero.2 hd)
  obtain ⟨e, ⟨heD, he0⟩, he⟩ := (hD.sdiff_singleton 0).inter_nhds_nonempty hnhds
  obtain ⟨a, ha, b, hb, rfl⟩ := he
  have hab : r a = r b := by
    have : (QuotientAddGroup.mk b : E ⧸ D) = QuotientAddGroup.mk a :=
      QuotientAddGroup.eq.2 (by rwa [neg_add_eq_sub])
    simp only [r, this]
  have h1 : a - r a = d := (hT ha).2
  have h2 : b - r b = d := (hT hb).2
  refine he0 (mem_singleton_iff.2 (sub_eq_zero.2 ?_))
  rw [← sub_add_cancel a (r a), ← sub_add_cancel b (r b), h1, h2, hab]

/-- **Subsets that are not Lebesgue measurable** (G. Vitali): a set of positive outer measure in
`ℝⁿ`, `n ≥ 1`, has a subset that is not Lebesgue measurable. -/
theorem exists_subset_not_nullMeasurableSet {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Set (EuclideanSpace ℝ ι)} (hA : volume A ≠ 0) :
    ∃ N ⊆ A, ¬ NullMeasurableSet N volume := by
  let φ : (ι → ℚ) →+ EuclideanSpace ℝ ι :=
    { toFun := fun q ↦ WithLp.toLp 2 fun i ↦ (q i : ℝ)
      map_zero' := by ext i; simp
      map_add' := fun p q ↦ by ext i; simp }
  have hd : Dense (φ.range : Set (EuclideanSpace ℝ ι)) := by
    have h1 : DenseRange fun (q : ι → ℚ) (i : ι) ↦ (q i : ℝ) :=
      DenseRange.piMap fun _ ↦ Rat.denseRange_cast
    have h2 := (PiLp.homeomorph 2 (fun _ : ι ↦ ℝ)).symm.surjective.denseRange.comp h1
      (PiLp.homeomorph 2 (fun _ : ι ↦ ℝ)).symm.continuous
    exact h2
  have : Countable φ.range := (countable_range φ).to_subtype
  exact exists_subset_not_nullMeasurableSet_of_dense volume φ.range hd hA

/-! ### Topological simplices -/

/-- A topological `n`-simplex in a space `F`: a subset that is homeomorphic to a nondegenerate
closed `n`-simplex in `ℝⁿ`. -/
def IsTopologicalSimplex (n : ℕ) {F : Type*} [TopologicalSpace F] (s : Set F) : Prop :=
  ∃ Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n,
    Nonempty (s ≃ₜ convexHull ℝ (range Δ.points))

/-- Injective continuous images of convex bodies in `ℝⁿ` are topological `n`-simplices. -/
theorem isTopologicalSimplex_image {n : ℕ} {F : Type*} [TopologicalSpace F] [T2Space F]
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex ℝ K) (hKc : IsCompact K)
    (hne : (interior K).Nonempty) {f : EuclideanSpace ℝ (Fin n) → F} (hf : ContinuousOn f K)
    (hinj : InjOn f K) : IsTopologicalSimplex n (f '' K) := by
  obtain ⟨b⟩ := AffineBasis.exists_affineBasis_of_finiteDimensional (ι := Fin (n + 1)) (k := ℝ)
    (P := EuclideanSpace ℝ (Fin n)) (by simp)
  set Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n := ⟨b, b.ind⟩
  have hΔ : IsCompact (convexHull ℝ (range Δ.points)) :=
    (finite_range _).isCompact_convexHull ℝ
  obtain ⟨e, -, he, -⟩ := exists_homeomorph_image_eq hK hne
    (NormedSpace.isVonNBounded_of_isBounded ℝ hKc.isBounded) (convex_convexHull ℝ (range Δ.points))
    (interior_convexHull_simplex_nonempty Δ) (NormedSpace.isVonNBounded_of_isBounded ℝ hΔ.isBounded)
  rw [hKc.isClosed.closure_eq, hΔ.isClosed.closure_eq] at he
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  have hcont : Continuous (Equiv.Set.imageOfInjOn f K hinj) :=
    hf.domRestrict.subtype_mk _
  refine ⟨Δ, ⟨hcont.homeoOfEquivCompactToT2.symm.trans ((e.image K).trans (.setCongr he))⟩⟩

/-- Topological `n`-simplices in an `n`-dimensional space are admissible: they are contained in the
closure of their interior. This follows from the invariance of domain. -/
theorem IsTopologicalSimplex.isAdmissible {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {s : Set F} (hs : IsTopologicalSimplex (finrank ℝ F) s) :
    IsAdmissible s := by
  obtain ⟨Δ, ⟨e⟩⟩ := hs
  set K := convexHull ℝ (range Δ.points) with hK
  have hne := interior_convexHull_simplex_nonempty Δ
  -- Extend the inverse homeomorphism to a map on the whole space.
  obtain ⟨x₀, hx₀⟩ := hne
  set f : EuclideanSpace ℝ (Fin (finrank ℝ F)) → F := fun x ↦
    open Classical in if h : x ∈ K then (e.symm ⟨x, h⟩ : F) else 0 with hf
  have hfK : ∀ x : K, f x = e.symm x := fun x ↦ by simp [hf]
  have hcont : ContinuousOn f K := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : K.domRestrict f = fun x ↦ (e.symm x : F) := funext hfK
    rw [this]
    exact continuous_subtype_val.comp e.symm.continuous
  have hinj : InjOn f K := by
    intro x hx y hy hxy
    rw [hfK ⟨x, hx⟩, hfK ⟨y, hy⟩] at hxy
    exact congrArg Subtype.val (e.symm.injective (Subtype.ext hxy))
  have himg : f '' K = s := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hfK ⟨x, hx⟩]
      exact (e.symm ⟨x, hx⟩).2
    · intro hy
      exact ⟨e ⟨y, hy⟩, (e ⟨y, hy⟩).2, by rw [hfK, e.symm_apply_apply]⟩
  have hopen : IsOpen (f '' interior K) :=
    SpernerInvariance.isOpen_image (by simp) isOpen_interior (hcont.mono interior_subset)
      (hinj.mono interior_subset)
  have hcl : closure (interior K) = K := by
    rw [(convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior ⟨x₀, hx₀⟩]
    exact ((finite_range _).isCompact_convexHull ℝ).isClosed.closure_eq
  calc
    s = f '' closure (interior K) := by rw [hcl, himg]
    _ ⊆ closure (f '' interior K) := ContinuousOn.image_closure (by rwa [hcl])
    _ ⊆ closure (interior s) := closure_mono <| interior_maximal
      ((image_mono interior_subset).trans himg.le) hopen

/-- **Unions of topological simplices have the Baire property** (M. Balcerzak, A. Kharazishvili,
*On uncountable unions and intersections of measurable sets*, Corollary 2.1): the union of an
arbitrary family of topological `n`-simplices in `ℝⁿ` has the Baire property. -/
theorem baireMeasurableSet_sUnion_topologicalSimplex {n : ℕ}
    {𝓕 : Set (Set (EuclideanSpace ℝ (Fin n)))} (h𝓕 : ∀ s ∈ 𝓕, IsTopologicalSimplex n s) :
    BaireMeasurableSet (⋃₀ 𝓕) :=
  baireMeasurableSet_sUnion fun s hs ↦
    IsTopologicalSimplex.isAdmissible (by simpa using h𝓕 s hs)

/-! ### A union that is not Lebesgue measurable -/

/-- Let `K` be a closed set of irrational numbers and `a ∈ K`. There is a continuous function with a
prescribed value at `a` that maps the points of `K` above `a` into the complement of `K`. -/
theorem exists_continuousMap_notMem {K : Set ℝ} (hK : IsClosed K) (hq : ∀ q : ℚ, (q : ℝ) ∉ K)
    {a : ℝ} (ha : a ∈ K) (b : ℝ) : ∃ g : C(ℝ, ℝ), g a = b ∧ ∀ s ∈ K, a < s → g s ∉ K := by
  classical
  obtain ⟨u, hu, hua, hulim⟩ := Rat.denseRange_cast (𝕜 := ℝ) |>.exists_seq_strictAnti_tendsto
    Rat.cast_strictMono.monotone a
  obtain ⟨v, -, -, hvlim⟩ := Rat.denseRange_cast (𝕜 := ℝ) |>.exists_seq_strictAnti_tendsto
    Rat.cast_strictMono.monotone b
  have hex : ∀ s : ℝ, a < s → ∃ n, (u n : ℝ) < s := fun s hs ↦
    (hulim.eventually (gt_mem_nhds hs)).exists
  -- On `K` the function is `v n` between `u n` and `u (n - 1)`.
  set g : ℝ → ℝ := fun s ↦ if h : a < s then (v (Nat.find (hex s h)) : ℝ) else b with hg
  have hga : g a = b := by simp [hg]
  have hcont : ContinuousOn g (K ∩ Ici a) := by
    rintro s ⟨hsK, has⟩
    rcases (mem_Ici.1 has).eq_or_lt with rfl | has
    · rw [ContinuousWithinAt, hga, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hvlim ε hε
      refine ⟨u N - a, sub_pos.2 (hua N), fun {t} ht hta ↦ ?_⟩
      rcases (mem_Ici.1 ht.2).eq_or_lt with rfl | hat
      · rw [hga, dist_self]
        exact hε
      · simp only [hg, dite_eq_left hat]
        refine hN _ ?_
        rw [Real.dist_eq, abs_of_pos (sub_pos.2 hat), sub_lt_sub_iff_right] at hta
        by_contra! hlt
        have h1 := Nat.find_spec (hex t hat)
        have h2 : (u N : ℝ) < u (Nat.find (hex t hat)) := by exact_mod_cast hu hlt
        linarith
    · set n := Nat.find (hex s has) with hn
      have h1 : (u n : ℝ) < s := Nat.find_spec (hex s has)
      have h2 : ∀ᶠ t in 𝓝 s, ∀ m ∈ Finset.range n, t < (u m : ℝ) := by
        rw [Finset.eventually_all]
        intro m hm
        have : ¬ (u m : ℝ) < s := Nat.find_min (hex s has) (Finset.mem_range.1 hm)
        exact gt_mem_nhds <| lt_of_le_of_ne (not_lt.1 this) fun h ↦ hq (u m) (h ▸ hsK)
      refine ContinuousAt.continuousWithinAt ?_
      refine (continuousAt_const (y := (v n : ℝ))).congr ?_
      filter_upwards [h2, lt_mem_nhds h1, lt_mem_nhds has] with t ht hnt hat
      simp only [hg, dite_eq_left hat]
      congr 2
      exact ((Nat.find_eq_iff (hex t hat)).2
        ⟨hnt, fun m hm ↦ not_lt.2 (ht m (Finset.mem_range.2 hm)).le⟩).symm
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq (hK.inter isClosed_Ici)
    ⟨(K ∩ Ici a).domRestrict g, hcont.domRestrict⟩
  have hG' : ∀ s ∈ K ∩ Ici a, G s = g s := fun s hs ↦ DFunLike.congr_fun hG ⟨s, hs⟩
  refine ⟨G, (hG' a ⟨ha, self_mem_Ici⟩).trans hga, fun s hs has ↦ ?_⟩
  rw [hG' s ⟨hs, has.le⟩]
  simp only [hg, dite_eq_left has]
  exact hq _

/-- The convex body `{z | 0 ≤ z j ≤ 1, |z i| ≤ z j for all i}`, a cone over a cube. -/
theorem convexBody_cone {n : ℕ} (j : Fin n) {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB : B = {z | z j ≤ 1 ∧ ∀ i, |z i| ≤ z j}) :
    Convex ℝ B ∧ IsCompact B ∧ (interior B).Nonempty := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz w hw s t hs ht hst
    rw [hB] at hz hw ⊢
    refine ⟨?_, fun i ↦ ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_left hz.1 hs, mul_le_mul_of_nonneg_left hw.1 ht]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
      exact add_le_add (mul_le_mul_of_nonneg_left (hz.2 i) hs)
        (mul_le_mul_of_nonneg_left (hw.2 i) ht)
  · refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · rw [hB, ofPred_and, ofPred_forall]
      exact (isClosed_le (by fun_prop) (by fun_prop)).inter
        (isClosed_iInter fun i ↦ isClosed_le (by fun_prop) (by fun_prop))
    · refine (isBounded_iff_forall_norm_le.2 ⟨√n, fun z hz ↦ ?_⟩)
      rw [hB] at hz
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      calc ∑ i, ‖z i‖ ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [Real.norm_eq_abs]
            exact pow_le_one₀ (abs_nonneg _) ((hz.2 i).trans hz.1)
        _ = n := by simp
  · refine ⟨EuclideanSpace.single j (1 / 2), mem_interior.2
      ⟨{z | z j < 1 ∧ 0 < z j ∧ ∀ i, i ≠ j → |z i| < z j}, fun z hz ↦ ?_, ?_, ?_⟩⟩
    · rw [hB]
      refine ⟨hz.1.le, fun i ↦ ?_⟩
      by_cases hi : i = j
      · rw [hi, abs_of_pos hz.2.1]
      · exact (hz.2.2 i hi).le
    · simp only [ofPred_and, ofPred_forall]
      exact (isOpen_lt (by fun_prop) (by fun_prop)).inter
        ((isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_iInter_of_finite fun i ↦
          isOpen_iInter_of_finite fun _ ↦ isOpen_lt (by fun_prop) (by fun_prop)))
    · refine ⟨by simp; norm_num, by simp, fun i hi ↦ by simp [hi]⟩

/-- Let `K` be a closed set of irrational numbers and `n ≥ 2`. Every point `x` of `ℝⁿ` with all
coordinates in `K` lies in a topological `n`-simplex in which `x` is the only point with all
coordinates in `K`. -/
theorem exists_topologicalSimplex_inter_eq_singleton {n : ℕ} (hn : 2 ≤ n) {K : Set ℝ}
    (hK : IsClosed K) (hq : ∀ q : ℚ, (q : ℝ) ∉ K) {x : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ i, x i ∈ K) :
    ∃ Z, IsTopologicalSimplex n Z ∧ x ∈ Z ∧ ∀ z ∈ Z, (∀ i, z i ∈ K) → z = x := by
  set j : Fin n := ⟨0, by lia⟩
  set j' : Fin n := ⟨1, by lia⟩
  have hj' : j' ≠ j := by simp [j, j']
  have hKne : K.Nonempty := ⟨_, hx j⟩
  choose g hga hgK using fun i ↦ exists_continuousMap_notMem hK hq (hx j) (x i)
  -- The half-width of the neighbourhood of the graph.
  set h : Fin n → ℝ → ℝ := fun i s ↦ (infDist (g i s) K + infDist s K) / 2 with hh
  have hhc : ∀ i, Continuous (h i) := fun i ↦ by
    have := continuous_infDist_pt K
    simp only [hh]
    fun_prop
  have hh0 : ∀ i, h i (x j) = 0 := fun i ↦ by
    simp [hh, hga, infDist_zero_of_mem (hx i), infDist_zero_of_mem (hx j)]
  have hhpos : ∀ i s, x j < s → 0 < h i s := by
    intro i s hs
    by_cases hsK : s ∈ K
    · have := (hK.notMem_iff_infDist_pos hKne).1 (hgK i s hsK hs)
      have h2 : 0 ≤ infDist s K := infDist_nonneg
      simp only [hh]
      linarith
    · have := (hK.notMem_iff_infDist_pos hKne).1 hsK
      have h2 : 0 ≤ infDist (g i s) K := infDist_nonneg
      simp only [hh]
      linarith
  set B : Set (EuclideanSpace ℝ (Fin n)) := {z | z j ≤ 1 ∧ ∀ i, |z i| ≤ z j} with hB
  obtain ⟨hBconv, hBc, hBne⟩ := convexBody_cone j hB
  set f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z ↦ WithLp.toLp 2 fun i ↦
    if i = j then x j + z j else g i (x j + z j) + z i / z j * h i (x j + z j) with hf
  have hfj : ∀ z, f z j = x j + z j := fun z ↦ by simp [hf]
  have hfi : ∀ z i, i ≠ j → f z i = g i (x j + z j) + z i / z j * h i (x j + z j) :=
    fun z i hi ↦ by simp [hf, hi]
  have hBj : ∀ z ∈ B, 0 ≤ z j := fun z hz ↦ (abs_nonneg _).trans (hz.2 j)
  have hB0 : ∀ z ∈ B, z j = 0 → z = 0 := fun z hz h0 ↦ by
    ext i
    exact abs_eq_zero.1 (le_antisymm (h0 ▸ hz.2 i) (abs_nonneg _))
  have hratio : ∀ z ∈ B, ∀ i, |z i / z j| ≤ 1 := fun z hz i ↦ by
    rw [abs_div, abs_of_nonneg (hBj z hz)]
    exact div_le_one_of_le₀ (hz.2 i) (hBj z hz)
  have hf0 : f 0 = x := by
    ext i
    by_cases hi : i = j
    · rw [hi, hfj]; simp
    · rw [hfi _ i hi]; simp [hga]
  have hcont : ContinuousOn f B := by
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i ↦ ?_)
    by_cases hi : i = j
    · simp only [hi, ite_true]
      fun_prop
    simp only [hi, ite_false]
    have hhi := hhc i
    refine ContinuousOn.add (by fun_prop) fun z hz ↦ ?_
    by_cases hz0 : z j = 0
    · obtain rfl := hB0 z hz hz0
      rw [ContinuousWithinAt]
      simp only [PiLp.zero_apply, div_zero, zero_mul]
      have hlim : Tendsto (fun z : EuclideanSpace ℝ (Fin n) ↦ h i (x j + z j)) (𝓝[B] 0) (𝓝 0) := by
        have : Continuous fun z : EuclideanSpace ℝ (Fin n) ↦ h i (x j + z j) := by fun_prop
        have h1 := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := B))
        simpa [hh0] using h1
      refine squeeze_zero_norm' (a := fun z ↦ ‖h i (x j + z j)‖) ?_ (by simpa using hlim.norm)
      filter_upwards [self_mem_nhdsWithin] with w hw
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hratio w hw i)
    · refine ContinuousAt.continuousWithinAt ?_
      have : Continuous fun z : EuclideanSpace ℝ (Fin n) ↦ h i (x j + z j) := by fun_prop
      exact ContinuousAt.mul (ContinuousAt.div (by fun_prop) (by fun_prop) hz0) this.continuousAt
  have hinj : InjOn f B := by
    intro z hz w hw hzw
    have h1 : z j = w j := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) hzw
      simpa [hfj] using this
    by_cases h0 : z j = 0
    · rw [hB0 z hz h0, hB0 w hw (h1 ▸ h0)]
    · ext i
      by_cases hi : i = j
      · rw [hi, h1]
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hzw
      have hpos : 0 < z j := lt_of_le_of_ne (hBj z hz) (Ne.symm h0)
      have h3 := (hhpos i (x j + w j) (by linarith)).ne'
      simp only [hfi _ i hi, h1, add_right_inj] at h2
      have h4 := mul_right_cancel₀ h3 h2
      rwa [div_left_inj₀ (h1 ▸ h0)] at h4
  refine ⟨f '' B, isTopologicalSimplex_image hBconv hBc hBne hcont hinj, ⟨0, ?_, hf0⟩, ?_⟩
  · simp [hB]
  rintro _ ⟨z, hz, rfl⟩ hzK
  by_cases h0 : z j = 0
  · rw [hB0 z hz h0, hf0]
  exfalso
  have hpos : 0 < z j := lt_of_le_of_ne (hBj z hz) (Ne.symm h0)
  have hsK : x j + z j ∈ K := hfj z ▸ hzK j
  have hgj := (hK.notMem_iff_infDist_pos hKne).1 (hgK j' _ hsK (by linarith))
  have hle := infDist_le_dist_of_mem (x := g j' (x j + z j)) (hzK j')
  rw [hfi z j' hj', dist_self_add_right, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (hhpos j' _ (by linarith))] at hle
  have h3 : h j' (x j + z j) = infDist (g j' (x j + z j)) K / 2 := by
    simp [hh, infDist_zero_of_mem hsK]
  have h4 := mul_le_mul_of_nonneg_right (hratio z hz j') (hhpos j' (x j + z j) (by linarith)).le
  rw [h3] at hle h4
  linarith

/-- **Unions of topological simplices need not be Lebesgue measurable** (M. Balcerzak,
A. Kharazishvili, *On uncountable unions and intersections of measurable sets*, Theorem 2.2): for
every `n ≥ 2` there is a family of topological `n`-simplices in `ℝⁿ` whose union is not Lebesgue
measurable. -/
theorem exists_topologicalSimplices_not_nullMeasurableSet {n : ℕ} (hn : 2 ≤ n) :
    ∃ 𝓕 : Set (Set (EuclideanSpace ℝ (Fin n))), (∀ Z ∈ 𝓕, IsTopologicalSimplex n Z) ∧
      ¬ NullMeasurableSet (⋃₀ 𝓕) volume := by
  have : Nonempty (Fin n) := ⟨⟨0, by lia⟩⟩
  -- A closed set of irrational numbers with positive measure.
  obtain ⟨U, hUq, hUo, hU⟩ := (range ((↑) : ℚ → ℝ)).exists_isOpen_lt_of_lt (μ := volume) 1
    (by rw [(countable_range _).measure_zero volume]; exact one_pos)
  have hK : IsClosed Uᶜ := hUo.isClosed_compl
  have hq : ∀ q : ℚ, (q : ℝ) ∉ Uᶜ := fun q hq ↦ hq (hUq (mem_range_self q))
  have hKpos : volume Uᶜ ≠ 0 := by
    intro h0
    have := measure_univ_le_add_compl (μ := (volume : Measure ℝ)) U
    rw [h0, add_zero, Real.volume_univ] at this
    exact (hU.trans_le le_top).not_ge this
  set C : Set (EuclideanSpace ℝ (Fin n)) := {z | ∀ i, z i ∈ Uᶜ} with hC
  have hCc : IsClosed C := by
    rw [hC, ofPred_forall]
    exact isClosed_iInter fun i ↦ hK.preimage (by fun_prop)
  have hCpos : volume C ≠ 0 := by
    have hpre : C = WithLp.ofLp ⁻¹' (univ.pi fun _ ↦ Uᶜ) := by ext z; simp [hC]
    rw [hpre, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ hK.measurableSet).nullMeasurableSet, volume_pi_pi]
    exact Finset.prod_ne_zero_iff.2 fun _ _ ↦ hKpos
  obtain ⟨N, hNC, hN⟩ := exists_subset_not_nullMeasurableSet hCpos
  refine ⟨{Z | IsTopologicalSimplex n Z ∧ Z ∩ C ⊆ N}, fun Z hZ ↦ hZ.1, fun hmeas ↦ hN ?_⟩
  convert hmeas.inter hCc.measurableSet.nullMeasurableSet using 1
  refine Subset.antisymm (fun x hx ↦ ⟨?_, hNC hx⟩) ?_
  · obtain ⟨Z, hZ, hxZ, huniq⟩ := exists_topologicalSimplex_inter_eq_singleton hn hK hq (hNC hx)
    exact ⟨Z, ⟨hZ, fun z hz ↦ huniq z hz.1 hz.2 ▸ hx⟩, hxZ⟩
  · rintro x ⟨⟨Z, hZ, hxZ⟩, hxC⟩
    exact hZ.2 ⟨hxZ, hxC⟩

end TopComb.UncountableUnions
