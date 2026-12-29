module

public import TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond
public import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.Convex.Topology
import TauCeti.Algebra.Order.BigOperators.Factorial
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Algebra.Module.Cardinality

@[expose] public section

/-!
# The lattice width and the flatness theorem

Let `Λ` be a lattice in a real vector space `E` of dimension `n`. The lattice width of a set `K` is
the least width `max f - min f` on `K` over the nonzero linear forms `f` with integral values on
`Λ`.

## Main results

* `GeometryOfNumbers.directionWidth`, `GeometryOfNumbers.latticeWidth`: the width in the direction
  of a linear form, and the lattice width.
* `GeometryOfNumbers.isLeast_latticeWidth`: the minimum is attained for bounded sets with interior
  points.
* `GeometryOfNumbers.exists_sub_eq_smul`: every compact convex set `K` contains a point `c` with
  `-(K - c) ⊆ n (K - c)`.
* `GeometryOfNumbers.exists_linearMap_sub_le_of_disjoint`: **the flatness theorem**. If a compact
  convex set `K` contains no point of `Λ`, there is a nonzero linear form with integral values on
  `Λ` whose values on `K` differ by at most `n (n + 1) (n!)² / 2 ^ n`.
* `GeometryOfNumbers.latticeWidth_le_of_disjoint`: the bound for the lattice width.

The proof uses the successive minima of `Λ` with respect to the difference body `D = K - K`. By
Minkowski's second theorem there is a basis `b` of `Λ` with `b i ∈ μ i • D` for which the product of
the `μ i` is bounded in terms of `vol(D)`. If all `μ i` are small, rounding the coordinates of `c`
gives a point of `Λ` in `K`. Otherwise some `μ j` is large. Then the `j`-th coordinate is small on
`D`: the cross-polytope spanned by a point `x ∈ D` and the points `b i / μ i`, `i ≠ j`, lies in `D`,
and its volume is proportional to the `j`-th coordinate of `x`.

## References

* A. Khinchin, *A quantitative formulation of the approximation theory of Kronecker*, Izv. Akad.
  Nauk SSSR Ser. Mat. 12 (1948), 113–122.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 2.2.
-/

noncomputable section

open Filter Metric Module MeasureTheory Set Bornology
open scoped Topology Pointwise

namespace TopComb.GeometryOfNumbers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The width of `K` in the direction of the linear form `f`: the difference of the supremum and the
infimum of `f` on `K`. -/
def directionWidth (f : E →ₗ[ℝ] ℝ) (K : Set E) : ℝ := sSup (f '' K) - sInf (f '' K)

/-- The lattice width of `K` with respect to `Λ`: the infimum of the widths in the directions of the
nonzero linear forms with integral values on `Λ`. -/
def latticeWidth (Λ : Submodule ℤ E) (K : Set E) : ℝ :=
  sInf {w | ∃ f : E →ₗ[ℝ] ℝ, f ≠ 0 ∧ (∀ x ∈ Λ, ∃ m : ℤ, f x = m) ∧ directionWidth f K = w}

theorem directionWidth_nonneg [FiniteDimensional ℝ E] {K : Set E} (hK : IsBounded K)
    (f : E →ₗ[ℝ] ℝ) : 0 ≤ directionWidth f K := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp [directionWidth]
  have hb : IsBounded (f '' K) :=
    (LinearMap.toContinuousLinearMap f).lipschitzWith.isBounded_image hK
  exact sub_nonneg.2 (csInf_le_csSup (hne.image f) hb.bddBelow hb.bddAbove)

theorem sub_le_directionWidth [FiniteDimensional ℝ E] {K : Set E} (hK : IsBounded K)
    (f : E →ₗ[ℝ] ℝ) {x y : E} (hx : x ∈ K) (hy : y ∈ K) : f x - f y ≤ directionWidth f K := by
  have hb : IsBounded (f '' K) :=
    (LinearMap.toContinuousLinearMap f).lipschitzWith.isBounded_image hK
  exact sub_le_sub (le_csSup hb.bddAbove ⟨x, hx, rfl⟩) (csInf_le hb.bddBelow ⟨y, hy, rfl⟩)

theorem directionWidth_le {K : Set E} (f : E →ₗ[ℝ] ℝ) {w : ℝ} (hw : 0 ≤ w)
    (h : ∀ x ∈ K, ∀ y ∈ K, f x - f y ≤ w) : directionWidth f K ≤ w := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simpa [directionWidth] using hw
  rw [directionWidth, sub_le_iff_le_add]
  refine csSup_le (hne.image f) ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [← sub_le_iff_le_add']
  refine le_csInf (hne.image f) ?_
  rintro _ ⟨y, hy, rfl⟩
  linarith [h x hx y hy]

theorem latticeWidth_le [FiniteDimensional ℝ E] {Λ : Submodule ℤ E} {K : Set E} (hK : IsBounded K)
    {f : E →ₗ[ℝ] ℝ} (hf : f ≠ 0) (hfΛ : ∀ x ∈ Λ, ∃ m : ℤ, f x = m) :
    latticeWidth Λ K ≤ directionWidth f K := by
  refine csInf_le ⟨0, ?_⟩ ⟨f, hf, hfΛ, rfl⟩
  rintro _ ⟨g, -, -, rfl⟩
  exact directionWidth_nonneg hK g

/-- For a bounded set with interior points the lattice width is attained. -/
theorem isLeast_latticeWidth [FiniteDimensional ℝ E] [Nontrivial E] (Λ : Submodule ℤ E)
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] {K : Set E} (hK : IsBounded K)
    (hi : (interior K).Nonempty) :
    IsLeast {w | ∃ f : E →ₗ[ℝ] ℝ, f ≠ 0 ∧ (∀ x ∈ Λ, ∃ m : ℤ, f x = m) ∧ directionWidth f K = w}
      (latticeWidth Λ K) := by
  classical
  let b := (Free.chooseBasis ℤ Λ).ofZLatticeBasis ℝ Λ
  have hbΛ : ∀ i, b i ∈ Λ := fun i => by
    rw [Basis.ofZLatticeBasis_apply]
    exact (Free.chooseBasis ℤ Λ i).2
  have hspan : Submodule.span ℤ (range b) = Λ := Basis.ofZLatticeBasis_span ℝ Λ _
  have hcoord : ∀ i, ∀ x ∈ Λ, ∃ m : ℤ, b.coord i x = m := by
    intro i x hx
    rw [← hspan, Basis.mem_span_iff_repr_mem] at hx
    obtain ⟨m, hm⟩ := hx i
    exact ⟨m, by simpa using hm.symm⟩
  obtain ⟨p, hp⟩ := hi
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1 hp)
  have hne : Nonempty (Free.ChooseBasisIndex ℤ Λ) := b.index_nonempty
  obtain ⟨i₀⟩ := hne
  set S := {f : E →ₗ[ℝ] ℝ | f ≠ 0 ∧ ∀ x ∈ Λ, ∃ m : ℤ, f x = m}
  have hf₀ : b.coord i₀ ∈ S := ⟨fun h => by
    have := LinearMap.congr_fun h (b i₀)
    simp at this, hcoord i₀⟩
  set W := directionWidth (b.coord i₀) K
  -- values on the basis are bounded by the width
  have hbound : ∀ f : E →ₗ[ℝ] ℝ, directionWidth f K ≤ W → ∀ i, |f (b i)| ≤ W * ‖b i‖ / (2 * r) := by
    intro f hf i
    have hbi : 0 < ‖b i‖ := norm_pos_iff.2 (b.ne_zero i)
    have hmem : ∀ s : ℝ, |s| = 1 → p + (s * (r / ‖b i‖)) • b i ∈ K := fun s hs => by
      refine hball ?_
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_mul,
        Real.norm_eq_abs, hs, Real.norm_of_nonneg (by positivity), one_mul,
        div_mul_cancel₀ _ hbi.ne']
    have h1 := hmem 1 (by simp)
    have h2 := hmem (-1) (by simp)
    have h3 := (sub_le_directionWidth hK f h1 h2).trans hf
    have h4 := (sub_le_directionWidth hK f h2 h1).trans hf
    simp only [map_add, map_smul, smul_eq_mul] at h3 h4
    have h5 : |2 * (r / ‖b i‖) * f (b i)| ≤ W := abs_le.2 ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos (by positivity)] at h5
    rw [le_div_iff₀ (by positivity)]
    calc |f (b i)| * (2 * r) = 2 * (r / ‖b i‖) * |f (b i)| * ‖b i‖ := by field_simp
      _ ≤ W * ‖b i‖ := by gcongr
  have hfin : {f | f ∈ S ∧ directionWidth f K ≤ W}.Finite := by
    have hinj : Function.Injective fun (f : E →ₗ[ℝ] ℝ) i => f (b i) := fun f g h =>
      b.ext fun i => congrFun h i
    refine Finite.of_finite_image (f := fun (f : E →ₗ[ℝ] ℝ) i => f (b i)) ?_ hinj.injOn
    refine (Finite.pi (t := fun i => ((↑) : ℤ → ℝ) '' {m : ℤ | |(m : ℝ)| ≤ W * ‖b i‖ / (2 * r)})
      fun i => Finite.image _ ?_).subset ?_
    · refine (finite_Icc (-⌈W * ‖b i‖ / (2 * r)⌉) ⌈W * ‖b i‖ / (2 * r)⌉).subset fun m hm => ?_
      have h1 : ((|m| : ℤ) : ℝ) ≤ ⌈W * ‖b i‖ / (2 * r)⌉ := by
        rw [Int.cast_abs]
        exact le_trans hm (Int.le_ceil _)
      exact abs_le.1 (by exact_mod_cast h1)
    · rintro _ ⟨f, ⟨hf, hfW⟩, rfl⟩ i _
      obtain ⟨m, hm⟩ := hf.2 (b i) (hbΛ i)
      exact ⟨m, by simpa [← hm] using hbound f hfW i, hm.symm⟩
  obtain ⟨f, ⟨hfS, hfW⟩, hmin⟩ := exists_min_image _ (fun f => directionWidth f K) hfin
    ⟨b.coord i₀, hf₀, le_rfl⟩
  have hleast : ∀ g ∈ S, directionWidth f K ≤ directionWidth g K := fun g hg => by
    rcases le_total (directionWidth g K) W with h | h
    · exact hmin g ⟨hg, h⟩
    · exact hfW.trans h
  have heq : latticeWidth Λ K = directionWidth f K := by
    refine le_antisymm (latticeWidth_le hK hfS.1 hfS.2) (le_csInf ⟨_, f, hfS.1, hfS.2, rfl⟩ ?_)
    rintro _ ⟨g, h1, h2, rfl⟩
    exact hleast g ⟨h1, h2⟩
  rw [heq]
  refine ⟨⟨f, hfS.1, hfS.2, rfl⟩, ?_⟩
  rintro _ ⟨g, h1, h2, rfl⟩
  exact hleast g ⟨h1, h2⟩

/-- Every nonempty compact convex set `K` in dimension `n` has a point `c` such that every
difference `p - q` of points of `K` has the form `(n + 1) (u - c)` with `u ∈ K`. In particular `-(K
- c) ⊆ n (K - c)`. -/
theorem exists_sub_eq_smul [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K)
    (hc : Convex ℝ K) (hne : K.Nonempty) :
    ∃ c ∈ K, ∀ p ∈ K, ∀ q ∈ K, ∃ u ∈ K, p - q = ((finrank ℝ E : ℝ) + 1) • (u - c) := by
  classical
  set n := finrank ℝ E
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have : Nonempty K := hne.to_subtype
  -- the points `c` of `K` with `(n + 1) c - x ∈ n K`
  let F : ℕ × K → Set E := fun x => (fun y => ((n : ℝ) + 1)⁻¹ • ((x.2 : E) + (n : ℝ) • y)) '' K
  have hF1 : ∀ x, Convex ℝ (F x) := fun x => by
    have h : F x = ((n : ℝ) + 1)⁻¹ • ((x.2 : E) +ᵥ ((n : ℝ) • K)) := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
        exact ⟨y, hy, rfl⟩
    rw [h]
    exact ((hc.smul _).vadd _).smul _
  have hF2 : ∀ x, IsCompact (F x) := fun x => hK.image (by fun_prop)
  obtain ⟨c, hcF⟩ := Convex.helly_theorem_compact (𝕜 := ℝ) (F := F) (by simp) hF1 hF2 (by
    intro I hI
    refine ⟨((n : ℝ) + 1)⁻¹ • ∑ x ∈ I, (x.2 : E), mem_iInter₂.2 fun x hx => ?_⟩
    have hcard : (I.erase x).card = n := by
      rw [Finset.card_erase_of_mem hx, hI, Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · refine ⟨x.2, x.2.2, ?_⟩
      rw [h0, Finset.card_eq_zero] at hcard
      change _ • (_ + _) = _
      rw [← Finset.add_sum_erase I (fun x => (x.2 : E)) hx, hcard, Finset.sum_empty, h0]
      simp
    · have hpos' : (0 : ℝ) < n := by exact_mod_cast hpos
      refine ⟨∑ y ∈ I.erase x, (n : ℝ)⁻¹ • (y.2 : E), hc.sum_mem (fun _ _ => by positivity) ?_
        fun y _ => y.2.2, ?_⟩
      · rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_inv_cancel₀ hpos'.ne']
      · change _ • (_ + _) = _
        rw [← Finset.smul_sum, smul_smul, mul_inv_cancel₀ hpos'.ne', one_smul,
          Finset.add_sum_erase I (fun x => (x.2 : E)) hx])
  have hcF' : ∀ x ∈ K, ∃ y ∈ K, ((n : ℝ) + 1) • c = x + (n : ℝ) • y := by
    intro x hx
    obtain ⟨y, hy, hyc⟩ := mem_iInter.1 hcF (0, ⟨x, hx⟩)
    refine ⟨y, hy, ?_⟩
    rw [← hyc]
    change ((n : ℝ) + 1) • ((n : ℝ) + 1)⁻¹ • (x + (n : ℝ) • y) = _
    rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have hmem : ∀ x ∈ K, ∀ y ∈ K, ((n : ℝ) + 1)⁻¹ • (x + (n : ℝ) • y) ∈ K := by
    intro x hx y hy
    have h := hc hx hy (a := ((n : ℝ) + 1)⁻¹) (b := ((n : ℝ) + 1)⁻¹ * n) (by positivity)
      (by positivity) (by field_simp; ring)
    rwa [mul_smul, ← smul_add] at h
  refine ⟨c, ?_, fun p hp q hq => ?_⟩
  · obtain ⟨x, hx⟩ := hne
    obtain ⟨y, hy, h⟩ := hcF' x hx
    have h1 := hmem x hx y hy
    rwa [← h, smul_smul, inv_mul_cancel₀ hn.ne', one_smul] at h1
  · obtain ⟨y, hy, h⟩ := hcF' q hq
    refine ⟨_, hmem p hp y hy, ?_⟩
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hn.ne', one_smul, h]
    abel

/-- If the differences of points of `K` have the form `s (u - c)` with `u ∈ K`, then `c` plus a
small combination of such differences lies in `K`. -/
theorem add_sum_smul_mem {K : Set E} (hK : Convex ℝ K) {s : ℝ} (hs : 0 ≤ s) {c : E} (hc : c ∈ K)
    (h : ∀ p ∈ K, ∀ q ∈ K, ∃ u ∈ K, p - q = s • (u - c)) {κ : Type*} [Fintype κ] {t : κ → ℝ}
    {x : κ → E} (hx : ∀ i, x i ∈ K - K) (ht : s * ∑ i, |t i| ≤ 1) : c + ∑ i, t i • x i ∈ K := by
  have h1 : ∀ i, ∃ u ∈ K, t i • x i = (s * |t i|) • (u - c) := by
    intro i
    obtain ⟨p, hp, q, hq, hpq⟩ := hx i
    have hpq' : p - q = x i := hpq
    rcases le_total 0 (t i) with h0 | h0
    · obtain ⟨u, hu, huc⟩ := h p hp q hq
      exact ⟨u, hu, by rw [← hpq', huc, smul_smul, abs_of_nonneg h0, mul_comm]⟩
    · obtain ⟨u, hu, huc⟩ := h q hq p hp
      refine ⟨u, hu, ?_⟩
      rw [← hpq', ← neg_sub q p, huc, smul_neg, ← neg_smul, smul_smul, abs_of_nonpos h0, mul_comm]
  choose u hu hux using h1
  have h2 : c + ∑ i, t i • x i = ∑ o : Option κ, (o.elim (1 - s * ∑ i, |t i|) fun i => s * |t i|) •
      (o.elim c u) := by
    rw [Fintype.sum_option]
    simp only [Option.elim, hux, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
      ← Finset.mul_sum, sub_smul, one_smul]
    abel
  rw [h2]
  refine hK.sum_mem ?_ ?_ ?_
  · rintro (_ | i) _
    · exact sub_nonneg.2 ht
    · exact mul_nonneg hs (abs_nonneg _)
  · rw [Fintype.sum_option]
    simp only [Option.elim, ← Finset.mul_sum, sub_add_cancel]
  · rintro (_ | i) _
    · exact hc
    · exact hu i

section Width

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The width of a symmetric body in the direction of a coordinate.** Let `D = -D` be a convex set
that contains `b i / a i` for the vectors `b i` of a basis, with `a i > 0`. For `x ∈ D` the
cross-polytope with the vertices `± x` and `± b i / a i`, `i ≠ j`, lies in `D`, and this bounds the
`j`-th coordinate of `x`. -/
theorem abs_repr_mul_le (μ : Measure E) [μ.IsAddHaarMeasure] {D : Set E} (hD : Convex ℝ D)
    (hs : ∀ x ∈ D, -x ∈ D) (hb : IsBounded D) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Basis κ ℝ E) {a : κ → ℝ} (ha : ∀ i, 0 < a i) (hbD : ∀ i, b i ∈ a i • D) {x : E}
    (hx : x ∈ D) (j : κ) :
    2 ^ finrank ℝ E / ((finrank ℝ E).factorial : ℝ) *
        (|b.repr x j| * ZLattice.covolume (Submodule.span ℤ (range b)) μ) * a j ≤
      (∏ i, a i) * μ.real D := by
  have hD0 : (0 : E) ∈ D := by
    have h := hD hx (hs x hx) (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    simpa using h
  rcases eq_or_ne (b.repr x j) 0 with h0 | h0
  · rw [h0]
    simp only [abs_zero, zero_mul, mul_zero]
    exact mul_nonneg (Finset.prod_nonneg fun i _ => (ha i).le) measureReal_nonneg
  have hdet : b.det (Function.update b j x) = b.repr x j := by
    rw [Basis.det_apply, Basis.toMatrix_update, Basis.toMatrix_self, ← Matrix.cramer_apply,
      Matrix.cramer_one]
    rfl
  obtain ⟨hli, hsp⟩ := (Basis.is_basis_iff_det b).2 (hdet ▸ isUnit_iff_ne_zero.2 h0)
  set b' := Basis.mk hli hsp.ge with hb'
  have hb'' : (b' : κ → E) = Function.update b j x := Basis.coe_mk _ _
  have hcov : ZLattice.covolume (Submodule.span ℤ (range b')) μ =
      |b.repr x j| * ZLattice.covolume (Submodule.span ℤ (range b)) μ := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain _ μ (ZSpan.isAddFundamentalDomain b' μ),
      ZLattice.covolume_eq_measure_fundamentalDomain _ μ (ZSpan.isAddFundamentalDomain b μ),
      ZSpan.measureReal_fundamentalDomain b' μ b, hb'', hdet]
  have h1 := ZLattice.two_pow_div_factorial_mul_covolume_le_prod_mul_measure
    (Submodule.span ℤ (range b')) μ hD hD0 hs b' (fun i => Submodule.subset_span (mem_range_self i))
    (a := Function.update a j 1) (fun i => by
      rcases eq_or_ne i j with rfl | h
      · simp
      · simpa [h] using (ha i).le) (fun i => by
      rw [hb'']
      rcases eq_or_ne i j with rfl | h
      · simpa using hx
      · simpa [h] using hbD i)
  have hprod : (∏ i, Function.update a j 1 i) * a j = ∏ i, a i := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), ← Finset.prod_erase_mul _ a
      (Finset.mem_univ j), Function.update_self, mul_one]
    congr 1
    exact Finset.prod_congr rfl fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
  have hnn : 0 ≤ ∏ i, Function.update a j 1 i := by
    refine Finset.prod_nonneg fun i _ => ?_
    rcases eq_or_ne i j with rfl | h
    · simp
    · simpa [h] using (ha i).le
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb.measure_lt_top.ne) h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hnn, ENNReal.toReal_ofReal
    (mul_nonneg (by positivity) (ZLattice.covolume_pos _ μ).le), hcov, ← measureReal_def] at h2
  calc _ ≤ (∏ i, Function.update a j 1 i) * μ.real D * a j :=
        mul_le_mul_of_nonneg_right h2 (ha j).le
    _ = _ := by rw [← hprod]; ring

end Width

/-- The bound in the flatness theorem: `n (n + 1) (n!)² / 2 ^ n`. -/
def flatnessConstant (n : ℕ) : ℝ := n * (n + 1) * (n.factorial : ℝ) ^ 2 / 2 ^ n

theorem flatnessConstant_nonneg (n : ℕ) : 0 ≤ flatnessConstant n := by
  unfold flatnessConstant
  positivity

/-- The flatness theorem for sets with interior points. -/
private theorem exists_linearMap_of_interior [FiniteDimensional ℝ E] [Nontrivial E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ] {K : Set E} (hK : IsCompact K)
    (hc : Convex ℝ K) (hi : (interior K).Nonempty) (hd : Disjoint K (Λ : Set E)) :
    ∃ f : E →ₗ[ℝ] ℝ, f ≠ 0 ∧ (∀ x ∈ Λ, ∃ m : ℤ, f x = m) ∧
      ∀ x ∈ K, ∀ y ∈ K, f x - f y ≤ flatnessConstant (finrank ℝ E) := by
  classical
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  have hn0 : 0 < finrank ℝ E := finrank_pos
  have hn : (0 : ℝ) < finrank ℝ E := by exact_mod_cast hn0
  -- the difference body
  have hDc : IsCompact (K - K) := by
    rw [← sub_image_prod]
    exact (hK.prod hK).image continuous_sub
  let D : ConvexBody E := ⟨K - K, hc.sub hc, hDc, (hi.mono interior_subset).sub
    (hi.mono interior_subset)⟩
  have hDcoe : (D : Set E) = K - K := rfl
  have hDs : ∀ x ∈ D, -x ∈ D := by
    rintro _ ⟨p, hp, q, hq, rfl⟩
    exact ⟨q, hq, p, hp, (neg_sub p q).symm⟩
  have hD0 : (0 : E) ∈ interior (D : Set E) := by
    obtain ⟨p, hp⟩ := hi
    have h : (fun x => x - p) '' interior K ⊆ interior (D : Set E) := by
      refine interior_maximal ?_ ((Homeomorph.subRight p).isOpenMap _ isOpen_interior)
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, interior_subset hx, p, interior_subset hp, rfl⟩
    exact h ⟨p, hp, sub_self p⟩
  obtain ⟨b₀, hb₀⟩ := ZLattice.exists_basis_mem_smul_successiveMin Λ hD0 hDs
  set b := b₀.ofZLatticeBasis ℝ Λ
  have hspan : Submodule.span ℤ (range b) = Λ := b₀.ofZLatticeBasis_span ℝ Λ
  have hbΛ : ∀ i, b i ∈ Λ := fun i => by
    rw [Basis.ofZLatticeBasis_apply]
    exact (b₀ i).2
  set l := ZLattice.successiveMin Λ D with hl
  have hlpos : ∀ i, 0 < l i := ZLattice.successiveMin_pos Λ hD0
  set a : Fin (finrank ℝ E) → ℝ := fun i => max 1 ((((i : ℕ) : ℝ) + 1) / 2) * l i with ha
  have hapos : ∀ i, 0 < a i := fun i => mul_pos (lt_max_of_lt_left one_pos) (hlpos i)
  have hbD : ∀ i, b i ∈ a i • (D : Set E) := fun i => by
    rw [Basis.ofZLatticeBasis_apply]
    exact hb₀ i
  -- some factor is large
  obtain ⟨j, hj⟩ : ∃ j, 2 / ((finrank ℝ E : ℝ) * (finrank ℝ E + 1)) < a j := by
    by_contra hcon
    push Not at hcon
    obtain ⟨c, hcK, hdiff⟩ := exists_sub_eq_smul hK hc (hi.mono interior_subset)
    choose x hx hxb using hbD
    set t : Fin (finrank ℝ E) → ℝ := fun i => ((round (b.repr c i) : ℤ) - b.repr c i) * a i
    have hmem := add_sum_smul_mem hc (by positivity) hcK hdiff (t := t) (x := x) hx (by
      have ht : ∀ i, |t i| ≤ 1 / ((finrank ℝ E : ℝ) * (finrank ℝ E + 1)) := fun i => by
        have h1 : |((round (b.repr c i) : ℤ) : ℝ) - b.repr c i| ≤ 1 / 2 := by
          rw [abs_sub_comm]
          exact abs_sub_round _
        rw [abs_mul, abs_of_pos (hapos i)]
        calc _ ≤ 1 / 2 * (2 / ((finrank ℝ E : ℝ) * (finrank ℝ E + 1))) :=
              mul_le_mul h1 (hcon i) (hapos i).le (by norm_num)
          _ = _ := by ring
      calc _ ≤ ((finrank ℝ E : ℝ) + 1) *
            ∑ _i : Fin (finrank ℝ E), 1 / ((finrank ℝ E : ℝ) * (finrank ℝ E + 1)) := by
              gcongr with i
              exact ht i
        _ = 1 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp)
    have hz : c + ∑ i, t i • x i = ∑ i, round (b.repr c i) • b i := by
      have h1 : ∀ i, t i • x i = round (b.repr c i) • b i - b.repr c i • b i := fun i => by
        have h2 : a i • x i = b i := hxb i
        rw [mul_smul, h2, sub_smul, Int.cast_smul_eq_zsmul]
      simp only [h1, Finset.sum_sub_distrib, b.sum_repr]
      abel
    refine Set.disjoint_left.1 hd hmem ?_
    rw [hz]
    exact Λ.sum_mem fun i _ => Λ.smul_mem _ (hbΛ i)
  refine ⟨b.coord j, fun h => ?_, fun x hx => ?_, fun x hx y hy => ?_⟩
  · have := LinearMap.congr_fun h (b j)
    simp at this
  · rw [← hspan, Basis.mem_span_iff_repr_mem] at hx
    obtain ⟨m, hm⟩ := hx j
    exact ⟨m, by simpa using hm.symm⟩
  · have hxy : x - y ∈ (D : Set E) := ⟨x, hx, y, hy, rfl⟩
    have h1 := abs_repr_mul_le μ D.convex hDs D.isCompact.isBounded b hapos hbD hxy j
    rw [hspan] at h1
    have h2 := ZLattice.prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume Λ μ hDs
    have hcov := ZLattice.covolume_pos Λ μ
    have h3 : ∏ i, a i = ((finrank ℝ E).factorial : ℝ) / 2 ^ (finrank ℝ E - 1) * ∏ i, l i := by
      rw [ha, Finset.prod_mul_distrib, TauCeti.prod_max_one_add_one_div_two]
    set F : ℝ := ((finrank ℝ E).factorial : ℝ)
    have hF : 0 < F := by positivity
    have h4 : 2 ^ finrank ℝ E / F * (|b.repr (x - y) j| * ZLattice.covolume Λ μ) * a j ≤
        F / 2 ^ (finrank ℝ E - 1) * (2 ^ finrank ℝ E * ZLattice.covolume Λ μ) := by
      refine h1.trans ?_
      rw [h3, mul_assoc]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    have hpow : (2 : ℝ) ^ finrank ℝ E = 2 * 2 ^ (finrank ℝ E - 1) :=
      (mul_pow_sub_one hn0.ne' 2).symm
    have h5 : |b.repr (x - y) j| * a j ≤ F ^ 2 / 2 ^ (finrank ℝ E - 1) := by
      have h6 : 2 ^ finrank ℝ E / F * ZLattice.covolume Λ μ * (|b.repr (x - y) j| * a j) ≤
          2 ^ finrank ℝ E / F * ZLattice.covolume Λ μ * (F ^ 2 / 2 ^ (finrank ℝ E - 1)) := by
        calc _ = 2 ^ finrank ℝ E / F * (|b.repr (x - y) j| * ZLattice.covolume Λ μ) * a j := by ring
          _ ≤ _ := h4
          _ = _ := by field_simp
      exact le_of_mul_le_mul_left h6 (by positivity)
    have h7 : |b.repr (x - y) j| * (2 / ((finrank ℝ E : ℝ) * (finrank ℝ E + 1))) ≤
        F ^ 2 / 2 ^ (finrank ℝ E - 1) :=
      (mul_le_mul_of_nonneg_left hj.le (abs_nonneg _)).trans h5
    have h8 : b.coord j x - b.coord j y ≤ |b.repr (x - y) j| := by
      rw [← map_sub]
      exact le_abs_self _
    refine h8.trans ?_
    rw [flatnessConstant, hpow]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at h7
    rw [le_div_iff₀ (by positivity)]
    calc _ = |b.repr (x - y) j| * 2 * 2 ^ (finrank ℝ E - 1) := by ring
      _ ≤ F ^ 2 / 2 ^ (finrank ℝ E - 1) * ((finrank ℝ E : ℝ) * (finrank ℝ E + 1)) *
          2 ^ (finrank ℝ E - 1) := by gcongr
      _ = _ := by
        field_simp
        rfl

/-- **The flatness theorem.** Let `Λ` be a lattice in a space of dimension `n ≥ 1` and `K` a compact
convex set that contains no point of `Λ`. Then there is a nonzero linear form with integral values
on `Λ` whose values on `K` differ by at most `n (n + 1) (n!)² / 2 ^ n`. -/
theorem exists_linearMap_sub_le_of_disjoint [FiniteDimensional ℝ E] [Nontrivial E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ] {K : Set E} (hK : IsCompact K)
    (hc : Convex ℝ K) (hd : Disjoint K (Λ : Set E)) :
    ∃ f : E →ₗ[ℝ] ℝ, f ≠ 0 ∧ (∀ x ∈ Λ, ∃ m : ℤ, f x = m) ∧
      ∀ x ∈ K, ∀ y ∈ K, f x - f y ≤ flatnessConstant (finrank ℝ E) := by
  have hcl : IsClosed (Λ : Set E) := Λ.toAddSubgroup.isClosed_of_discreteTopology
  rcases K.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · -- a small ball away from the lattice has interior points
    have hcount : (Λ : Set E).Countable := (inferInstance : Countable Λ).to_set
    obtain ⟨q, hq⟩ := (hcount.dense_compl ℝ).nonempty
    obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hcl.isOpen_compl.mem_nhds hq)
    obtain ⟨f, h1, h2, -⟩ := exists_linearMap_of_interior Λ (isCompact_closedBall q r)
      (convex_closedBall q r) ⟨q, mem_interior_iff_mem_nhds.2 (closedBall_mem_nhds q hr)⟩
      (Set.disjoint_left.2 hball)
    exact ⟨f, h1, h2, by simp⟩
  · obtain ⟨δ, hδ, hdis⟩ := hd.exists_cthickenings hK hcl
    obtain ⟨f, h1, h2, h3⟩ := exists_linearMap_of_interior Λ (hK.cthickening (r := δ))
      (hc.cthickening δ) ⟨p, mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset
        (closedBall_mem_nhds p hδ) (closedBall_subset_cthickening hp δ))⟩
      (hdis.mono_right (self_subset_cthickening _))
    exact ⟨f, h1, h2, fun x hx y hy => h3 x (self_subset_cthickening _ hx) y
      (self_subset_cthickening _ hy)⟩

/-- **The flatness theorem** for the lattice width: a compact convex set without points of the
lattice has lattice width at most `n (n + 1) (n!)² / 2 ^ n`. -/
theorem latticeWidth_le_of_disjoint [FiniteDimensional ℝ E] [Nontrivial E] (Λ : Submodule ℤ E)
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] {K : Set E} (hK : IsCompact K) (hc : Convex ℝ K)
    (hd : Disjoint K (Λ : Set E)) : latticeWidth Λ K ≤ flatnessConstant (finrank ℝ E) := by
  obtain ⟨f, h1, h2, h3⟩ := exists_linearMap_sub_le_of_disjoint Λ hK hc hd
  exact (latticeWidth_le hK.isBounded h1 h2).trans
    (directionWidth_le f (flatnessConstant_nonneg _) h3)

end TopComb.GeometryOfNumbers
