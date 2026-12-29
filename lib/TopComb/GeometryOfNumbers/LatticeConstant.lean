module

public import TopComb.GeometryOfNumbers.LatticeConvergence
public import TauCeti.Algebra.Module.ZLattice.Scaling
import Mathlib.Analysis.Convex.Topology

@[expose] public section

/-!
# The lattice constant of a set

A lattice is admissible for a set `C` if the origin is its only point in the interior of `C`. The
lattice constant `Δ(C)` is the least determinant of an admissible lattice.

## Main results

* `GeometryOfNumbers.latticeConstant`: the infimum of the determinants of admissible lattices.
* `GeometryOfNumbers.isLeast_latticeConstant`: the infimum is a minimum if `C` is bounded and
  contains the origin in its interior. This follows from Mahler's compactness theorem.
* `GeometryOfNumbers.latticeConstant_smul`: `Δ(t C) = t ^ n Δ(C)`.
* `GeometryOfNumbers.isLeast_div_latticeConstant`: for a bounded star body `C` the number
  `vol(C) / Δ(C)` is the least `D` such that `C` contains a nonzero point of every lattice `Λ` with
  `D det(Λ) < vol(C)`.

* `GeometryOfNumbers.not_isLeast_covolume`: among the lattices without a nonzero point in a compact
  set `C` there is none of least determinant. Therefore the definition of `Δ(C)` uses the interior
  of `C`.

## References

* K. Mahler, *On lattice points in n-dimensional star bodies I. Existence theorems*, Proc. Roy. Soc.
  London Ser. A 187 (1946), 151–187.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 2.2.
-/

noncomputable section

open Filter Metric Module MeasureTheory Set Submodule Bornology
open scoped Topology Pointwise

namespace TopComb.GeometryOfNumbers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The subgroup `Λ` is a lattice, and the origin is its only point in the interior of `C`. -/
def IsAdmissibleLattice (Λ : Submodule ℤ E) (C : Set E) : Prop :=
  (∃ _ : DiscreteTopology Λ, IsZLattice ℝ Λ) ∧ ∀ x ∈ Λ, x ∈ interior C → x = 0

/-- The lattice constant `Δ(C)`: the infimum of the determinants of the lattices that have no point
except the origin in the interior of `C`. -/
def latticeConstant [MeasurableSpace E] (C : Set E) (μ : Measure E := by volume_tac) : ℝ :=
  sInf {c | ∃ Λ : Submodule ℤ E, IsAdmissibleLattice Λ C ∧ ZLattice.covolume Λ μ = c}

variable {C : Set E} {Λ : Submodule ℤ E}

/-- Admissibility passes to smaller sets. -/
theorem IsAdmissibleLattice.mono {C' : Set E} (h : IsAdmissibleLattice Λ C) (hC : C' ⊆ C) :
    IsAdmissibleLattice Λ C' :=
  ⟨h.1, fun x hx hx' => h.2 x hx (interior_mono hC hx')⟩

/-- Admissibility under scaling. -/
theorem isAdmissibleLattice_smul_iff {t : ℝ} (ht : t ≠ 0) :
    IsAdmissibleLattice (t • Λ) (t • C) ↔ IsAdmissibleLattice Λ C := by
  have key : ∀ {s : ℝ} (_ : s ≠ 0) {Λ : Submodule ℤ E} {C : Set E}, IsAdmissibleLattice Λ C →
      IsAdmissibleLattice (s • Λ) (s • C) := by
    rintro s hs Λ C ⟨⟨h1, h2⟩, h3⟩
    have : NeZero s := ⟨hs⟩
    refine ⟨⟨inferInstance, inferInstance⟩, ?_⟩
    rintro x ⟨y, hy, rfl⟩ hx
    rw [interior_smul₀ hs] at hx
    have hy' := (smul_mem_smul_set_iff₀ hs _ _).1 hx
    simp [h3 y hy hy']
  refine ⟨fun h => ?_, key ht⟩
  simpa [smul_smul, inv_mul_cancel₀ ht] using key (inv_ne_zero ht) h

/-- A bounded set has admissible lattices, even lattices without a nonzero point in the set. -/
theorem exists_isAdmissibleLattice [FiniteDimensional ℝ E] (hC : IsBounded C) :
    ∃ Λ : Submodule ℤ E, IsAdmissibleLattice Λ C := by
  obtain ⟨R, hR⟩ := hC.subset_closedBall 0
  obtain ⟨Λ, h1, h2, h3⟩ := ZLattice.exists_forall_ne_zero_lt_norm (E := E) R
  refine ⟨Λ, ⟨h1, h2⟩, fun x hx hxC => ?_⟩
  by_contra h0
  have h4 := mem_closedBall_zero_iff.1 (hR (interior_subset hxC))
  linarith [h3 x hx h0]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
  [μ.IsAddHaarMeasure]

theorem IsAdmissibleLattice.covolume_pos (h : IsAdmissibleLattice Λ C) :
    0 < ZLattice.covolume Λ μ := by
  obtain ⟨⟨_, _⟩, -⟩ := h
  exact ZLattice.covolume_pos Λ μ

theorem bddBelow_covolume (C : Set E) :
    BddBelow {c | ∃ Λ : Submodule ℤ E, IsAdmissibleLattice Λ C ∧ ZLattice.covolume Λ μ = c} := by
  refine ⟨0, ?_⟩
  rintro c ⟨Λ, h, rfl⟩
  exact (h.covolume_pos μ).le

theorem IsAdmissibleLattice.latticeConstant_le (h : IsAdmissibleLattice Λ C) :
    latticeConstant C μ ≤ ZLattice.covolume Λ μ :=
  csInf_le (bddBelow_covolume μ C) ⟨Λ, h, rfl⟩

/-- **The lattice constant is attained.** Let `C` be a bounded set with the origin in its interior.
Among the lattices that have no point except the origin in the interior of `C` there is one of
least determinant. -/
theorem isLeast_latticeConstant (hC : IsBounded C) (h0 : (0 : E) ∈ interior C) :
    IsLeast {c | ∃ Λ : Submodule ℤ E, IsAdmissibleLattice Λ C ∧ ZLattice.covolume Λ μ = c}
      (latticeConstant C μ) := by
  refine ⟨?_, fun c hc => csInf_le (bddBelow_covolume μ C) hc⟩
  obtain ⟨Λ₀, hΛ₀⟩ := exists_isAdmissibleLattice hC
  have hne : {c | ∃ Λ : Submodule ℤ E, IsAdmissibleLattice Λ C ∧
      ZLattice.covolume Λ μ = c}.Nonempty := ⟨_, Λ₀, hΛ₀, rfl⟩
  obtain ⟨u, -, hu, hmem⟩ := exists_seq_tendsto_sInf hne (bddBelow_covolume μ C)
  choose Λ hΛ hΛu using hmem
  have hd : ∀ n, DiscreteTopology (Λ n) := fun n => (hΛ n).1.choose
  have hz : ∀ n, IsZLattice ℝ (Λ n) := fun n => (hΛ n).1.choose_spec
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior 0 h0
  obtain ⟨M, hM⟩ := hu.bddAbove_range
  obtain ⟨φ, hφ, Λ', hΛ'⟩ := exists_latticeTendsto_subseq μ Λ hr (fun n x hx hx0 => by
    by_contra hlt
    exact hx0 ((hΛ n).2 x hx (hball (mem_ball_zero_iff.2 (not_le.1 hlt)))))
    (fun n => (hΛu n).trans_le (hM (mem_range_self n)))
  refine ⟨Λ', ⟨hΛ'.isZLattice, fun x hx hxC => ?_⟩, ?_⟩
  · obtain ⟨y, hy, hyx⟩ := hΛ'.mem_iff.1 hx
    have hy0 : y =ᶠ[atTop] fun _ => (0 : E) := by
      filter_upwards [hyx.eventually (isOpen_interior.mem_nhds hxC)] with n hn
      exact (hΛ (φ n)).2 _ (hy n) hn
    exact tendsto_nhds_unique (hyx.congr' hy0) tendsto_const_nhds
  · refine tendsto_nhds_unique (hΛ'.tendsto_covolume μ) ?_
    simpa only [Function.comp_def, hΛu, latticeConstant] using hu.comp hφ.tendsto_atTop

/-- The lattice constant of a bounded set with the origin in its interior is positive. -/
theorem latticeConstant_pos (hC : IsBounded C) (h0 : (0 : E) ∈ interior C) :
    0 < latticeConstant C μ := by
  obtain ⟨Λ, hΛ, h⟩ := (isLeast_latticeConstant μ hC h0).1
  exact h ▸ hΛ.covolume_pos μ

/-- `Δ(t C) = t ^ n Δ(C)`. -/
theorem latticeConstant_smul {t : ℝ} (ht : 0 < t) :
    latticeConstant (t • C) μ = t ^ finrank ℝ E * latticeConstant C μ := by
  have ht' : 0 < t ^ finrank ℝ E := by positivity
  have h : {c | ∃ Λ : Submodule ℤ E, IsAdmissibleLattice Λ (t • C) ∧ ZLattice.covolume Λ μ = c} =
      (t ^ finrank ℝ E) •
        {c | ∃ Λ : Submodule ℤ E, IsAdmissibleLattice Λ C ∧ ZLattice.covolume Λ μ = c} := by
    ext c
    constructor
    · rintro ⟨Λ, h, rfl⟩
      have hΛ : Λ = t • t⁻¹ • Λ := by rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
      rw [hΛ, isAdmissibleLattice_smul_iff ht.ne'] at h
      obtain ⟨⟨_, _⟩, -⟩ := id h
      refine ⟨_, ⟨_, h, rfl⟩, ?_⟩
      change t ^ finrank ℝ E * _ = _
      conv_rhs => rw [hΛ, ZLattice.covolume_smul _ μ, abs_of_pos ht]
    · rintro ⟨_, ⟨Λ, h, rfl⟩, rfl⟩
      obtain ⟨⟨_, _⟩, -⟩ := id h
      refine ⟨t • Λ, (isAdmissibleLattice_smul_iff ht.ne').2 h, ?_⟩
      rw [ZLattice.covolume_smul _ μ, abs_of_pos ht]
      rfl
  rw [latticeConstant, h, Real.sInf_smul_of_nonneg ht'.le]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A convex set with the origin in its interior is a star body: with a point it contains the
segment to the origin, without the point itself, in its interior. -/
theorem smul_mem_interior_of_convex (hC : Convex ℝ C) (h0 : (0 : E) ∈ interior C) {x : E}
    (hx : x ∈ C) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) : t • x ∈ interior C := by
  have h := hC.combo_interior_self_mem_interior h0 hx (a := 1 - t) (b := t) (by linarith) ht0
    (by ring)
  simpa using h

/-- **The best constant in a theorem of Minkowski's type.** Let `C` be a bounded set with the
origin in its interior such that `t x` is an interior point for all `x ∈ C` and `0 ≤ t < 1`. Then
`vol(C) / Δ(C)` is the least number `D` such that every lattice `Λ` with `D det(Λ) < vol(C)` has a
nonzero point in `C`. -/
theorem isLeast_div_latticeConstant (hC : IsBounded C) (h0 : (0 : E) ∈ interior C)
    (hs : ∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → t < 1 → t • x ∈ interior C) :
    IsLeast {D : ℝ | ∀ Λ : Submodule ℤ E, (∃ _ : DiscreteTopology Λ, IsZLattice ℝ Λ) →
        D * ZLattice.covolume Λ μ < μ.real C → ∃ x ∈ Λ, x ≠ 0 ∧ x ∈ C}
      (μ.real C / latticeConstant C μ) := by
  have hpos := latticeConstant_pos μ hC h0
  have hvol : 0 < μ.real C := ENNReal.toReal_pos
    (Measure.measure_pos_of_mem_nhds μ (mem_interior_iff_mem_nhds.1 h0)).ne' hC.measure_lt_top.ne
  constructor
  · intro Λ hΛ hlt
    by_contra hno
    push Not at hno
    have hadm : IsAdmissibleLattice Λ C := ⟨hΛ, fun x hx hxC => by
      by_contra hx0
      exact hno x hx hx0 (interior_subset hxC)⟩
    have h1 := hadm.latticeConstant_le μ
    rw [div_mul_eq_mul_div, div_lt_iff₀ hpos] at hlt
    exact absurd hlt (not_lt.2 (mul_le_mul_of_nonneg_left h1 hvol.le))
  · intro D hD
    by_contra hlt
    rw [not_le, lt_div_iff₀ hpos] at hlt
    obtain ⟨Λ, hΛ, hc⟩ := (isLeast_latticeConstant μ hC h0).1
    have hcont : Tendsto (fun t : ℝ => D * (t ^ finrank ℝ E * latticeConstant C μ)) (𝓝[>] 1)
        (𝓝 (D * latticeConstant C μ)) := by
      have h : Continuous fun t : ℝ => D * (t ^ finrank ℝ E * latticeConstant C μ) := by fun_prop
      simpa using (h.tendsto 1).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht, ht1⟩ := ((hcont.eventually (gt_mem_nhds hlt)).and self_mem_nhdsWithin).exists
    have ht1' : 1 < t := ht1
    have ht0 : 0 < t := by linarith
    obtain ⟨⟨_, _⟩, hadm⟩ := hΛ
    have : NeZero t := ⟨ht0.ne'⟩
    obtain ⟨x, ⟨y, hy, hyx⟩, hx0, hxC⟩ := hD (t • Λ) ⟨inferInstance, inferInstance⟩ (by
      rwa [ZLattice.covolume_smul _ μ, abs_of_pos ht0, hc])
    have hyx' : t • y = x := hyx
    have hy' : y = t⁻¹ • x := by rw [← hyx', smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
    have hy0 : y = 0 := hadm y hy (hy' ▸ hs x hxC _ (by positivity) (inv_lt_one_of_one_lt₀ ht1'))
    exact hx0 (by rw [← hyx', hy0, smul_zero])

/-- Let `C` be a compact set in a space of positive dimension. Among the lattices that have no
nonzero point in `C` itself there is none of least determinant: a slightly smaller multiple of such
a lattice has no nonzero point in `C` either. For `C = [-1, 1]` these are the lattices generated by
a number `t > 1`. -/
theorem not_isLeast_covolume [Nontrivial E] (hC : IsCompact C) (c : ℝ) :
    ¬ IsLeast {c | ∃ Λ : Submodule ℤ E, (∃ _ : DiscreteTopology Λ, IsZLattice ℝ Λ) ∧
      (∀ x ∈ Λ, x ∈ C → x = 0) ∧ ZLattice.covolume Λ μ = c} c := by
  rintro ⟨⟨Λ, ⟨_, _⟩, hΛ, hc⟩, hmin⟩
  obtain ⟨R', hR'⟩ := hC.isBounded.subset_closedBall 0
  set R := max R' 0
  have hR : C ⊆ closedBall 0 R := hR'.trans (closedBall_subset_closedBall (le_max_left _ _))
  have hR0 : 0 ≤ R := le_max_right _ _
  have hfin : (closedBall (0 : E) (2 * R) ∩ (Λ : Set E)).Finite :=
    Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete isBounded_closedBall
      Λ.toAddSubgroup.isClosed_of_discreteTopology
  have hev : ∀ x ∈ closedBall (0 : E) (2 * R) ∩ (Λ : Set E), ∀ᶠ t : ℝ in 𝓝[<] 1,
      t • x ∈ C → x = 0 := by
    intro x hx
    by_cases hxC : x ∈ C
    · exact Eventually.of_forall fun _ _ => hΛ x hx.2 hxC
    · have ht : Tendsto (fun t : ℝ => t • x) (𝓝[<] 1) (𝓝 x) := by
        have h : Continuous fun t : ℝ => t • x := by fun_prop
        simpa using (h.tendsto 1).mono_left nhdsWithin_le_nhds
      filter_upwards [ht.eventually (hC.isClosed.isOpen_compl.mem_nhds hxC)] with t h1 h2
      exact absurd h2 h1
  obtain ⟨t, h1, h2⟩ := (((eventually_all_finite hfin).2 hev).and
    (Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num))).exists
  have ht0 : 0 < t := by linarith [h2.1]
  have : NeZero t := ⟨ht0.ne'⟩
  have h3 : c ≤ t ^ finrank ℝ E * c := by
    refine hmin ⟨t • Λ, ⟨inferInstance, inferInstance⟩, ?_, ?_⟩
    · rintro x ⟨y, hy, hyx⟩ hxC
      have hyx' : t • y = x := hyx
      rw [← hyx'] at hxC ⊢
      have hy2 : y ∈ closedBall (0 : E) (2 * R) := by
        have h4 := mem_closedBall_zero_iff.1 (hR hxC)
        rw [norm_smul, Real.norm_of_nonneg ht0.le] at h4
        rw [mem_closedBall_zero_iff]
        nlinarith [norm_nonneg y, h2.1]
      rw [h1 y ⟨hy2, hy⟩ hxC, smul_zero]
    · rw [ZLattice.covolume_smul _ μ, abs_of_pos ht0, hc]
  have hcpos : 0 < c := hc ▸ ZLattice.covolume_pos Λ μ
  have h4 : t ^ finrank ℝ E < 1 := pow_lt_one₀ ht0.le h2.2 finrank_pos.ne'
  nlinarith

end TopComb.GeometryOfNumbers
