module

public import TauCeti.Topology.Path.Variation
public import TauCeti.Topology.MetricSpace.Length
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# The length of elements of the fundamental group

The length of an element `g` of the fundamental group of a metric space `Y` at `y` is the infimum of
the lengths of the loops representing `g`. The length of `g⁻¹ * h` defines a left-invariant distance
on the fundamental group (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Definition 8.3.12).

The length takes values in `[0, ∞]`. It is symmetric and subadditive in every space. If `y` has a
ball in which all loops at `y` are null-homotopic in `Y`, then the length of `g ≠ 1` is bounded
below by the radius of the ball. In a length space in which every point has a neighbourhood such
that paths in it with the same endpoints are homotopic in the space, for example a simply connected
neighbourhood, the length is finite.

## Main results

* `loopLength`, `loopLength_one`, `loopLength_inv`, `loopLength_mul_le`
* `le_loopLength_of_ne_one`, `loopLength_eq_zero_iff`
* `exists_homotopic_eVariationOn_ne_top`, `loopLength_ne_top`
* `loopMetricSpace`: the left-invariant metric, if the length is finite and positive
-/

@[expose] public section

open Set Metric TauCeti Topology
open scoped ENNReal unitInterval

namespace TopComb.QuasiIsometries

section Length

variable {Y : Type*} [PseudoEMetricSpace Y] {y : Y}

/-- The **length** of an element of the fundamental group: the infimum of the lengths of the
representing loops. -/
noncomputable def loopLength (g : FundamentalGroup Y y) : ℝ≥0∞ :=
  ⨅ (γ : Path y y) (_ : FundamentalGroup.fromPath (.mk γ) = g), eVariationOn γ univ

theorem loopLength_fromPath_le (γ : Path y y) :
    loopLength (FundamentalGroup.fromPath (.mk γ)) ≤ eVariationOn γ univ :=
  iInf₂_le (f := fun (δ : Path y y)
    (_ : FundamentalGroup.fromPath (.mk δ) = FundamentalGroup.fromPath (.mk γ)) ↦
      eVariationOn δ univ) γ rfl

theorem exists_eVariationOn_lt_of_loopLength_lt {g : FundamentalGroup Y y} {c : ℝ≥0∞}
    (h : loopLength g < c) :
    ∃ γ : Path y y, FundamentalGroup.fromPath (.mk γ) = g ∧ eVariationOn γ univ < c := by
  simpa only [loopLength, iInf_lt_iff, exists_prop] using h

@[simp]
theorem loopLength_one : loopLength (1 : FundamentalGroup Y y) = 0 :=
  le_antisymm ((loopLength_fromPath_le (Path.refl y)).trans_eq (Path.eVariationOn_refl y)) zero_le

private theorem loopLength_inv_le (g : FundamentalGroup Y y) : loopLength g⁻¹ ≤ loopLength g := by
  refine le_of_forall_gt fun c hc ↦ ?_
  obtain ⟨γ, rfl, hγ⟩ := exists_eVariationOn_lt_of_loopLength_lt hc
  rw [← γ.eVariationOn_symm] at hγ
  exact (loopLength_fromPath_le γ.symm).trans_lt hγ

@[simp]
theorem loopLength_inv (g : FundamentalGroup Y y) : loopLength g⁻¹ = loopLength g :=
  le_antisymm (loopLength_inv_le g) (by simpa using loopLength_inv_le g⁻¹)

theorem loopLength_mul_le (g h : FundamentalGroup Y y) :
    loopLength (g * h) ≤ loopLength g + loopLength h := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin ↦ ?_
  have hε' : (ε / 2 : ℝ≥0∞) ≠ 0 := by simpa using hε.ne'
  obtain ⟨γ, rfl, hγ⟩ := exists_eVariationOn_lt_of_loopLength_lt
    (ENNReal.lt_add_right (ENNReal.add_lt_top.1 hfin).1.ne hε')
  obtain ⟨δ, rfl, hδ⟩ := exists_eVariationOn_lt_of_loopLength_lt
    (ENNReal.lt_add_right (ENNReal.add_lt_top.1 hfin).2.ne hε')
  refine (loopLength_fromPath_le (δ.trans γ)).trans ?_
  rw [Path.eVariationOn_trans, add_comm]
  refine (add_le_add hγ.le hδ.le).trans_eq ?_
  rw [add_add_add_comm, ENNReal.add_halves]

/-- If all loops at `y` in the ball of radius `r` are null-homotopic, then a nontrivial element of
the fundamental group has length at least `r`. -/
theorem le_loopLength_of_ne_one {r : ℝ≥0∞}
    (hr : ∀ γ : Path y y, range γ ⊆ eball y r → γ.Homotopic (Path.refl y))
    {g : FundamentalGroup Y y} (hg : g ≠ 1) : r ≤ loopLength g := by
  by_contra! h
  obtain ⟨γ, rfl, hγ⟩ := exists_eVariationOn_lt_of_loopLength_lt h
  refine hg (congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 (hr γ ?_)))
  rintro _ ⟨t, rfl⟩
  rw [mem_eball]
  have h1 := eVariationOn.edist_le (γ : I → Y) (mem_univ t) (mem_univ 0)
  rw [γ.source] at h1
  exact h1.trans_lt hγ

/-- If all loops at `y` in some neighbourhood of `y` are null-homotopic, then only the trivial
element has length `0`. -/
theorem loopLength_eq_zero_iff {U : Set Y} (hU : U ∈ 𝓝 y)
    (hr : ∀ γ : Path y y, range γ ⊆ U → γ.Homotopic (Path.refl y)) {g : FundamentalGroup Y y} :
    loopLength g = 0 ↔ g = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ loopLength_one⟩
  by_contra hg
  obtain ⟨r, hr0, hrU⟩ := EMetric.mem_nhds_iff.1 hU
  have h1 := le_loopLength_of_ne_one (fun γ hγ ↦ hr γ (hγ.trans hrU)) hg
  exact hr0.ne' (le_antisymm (h ▸ h1) zero_le)

end Length

/-! ### Rectifiable representatives -/

section Rectifiable

variable {Y : Type*} [PseudoMetricSpace Y] [IsLengthSpace Y]

/-- Two points in a ball of radius `ρ` of a length space are joined by a path of finite length in
the ball of radius `3 * ρ`. -/
private theorem exists_path_ball {z a b : Y} {ρ : ℝ} (ha : a ∈ ball z ρ) (hb : b ∈ ball z ρ) :
    ∃ δ : Path a b, range δ ⊆ ball z (3 * ρ) ∧ eVariationOn δ univ ≠ ⊤ := by
  rw [mem_ball] at ha hb
  obtain ⟨γ, hγ, hlen⟩ := IsLengthSpace.exists_eVariationOn_lt_ofReal (x := a) (y := b) (r := 2 * ρ)
    (by linarith [dist_triangle_right a b z])
  let δ : Path a b := ⟨⟨fun t ↦ γ t,
    hγ.continuousOn.comp_continuous continuous_subtype_val fun t ↦ t.2⟩,
    hγ.source, hγ.target⟩
  have h1 : eVariationOn δ univ ≤ eVariationOn γ (Icc 0 1) :=
    eVariationOn.comp_le_of_monotoneOn γ (Subtype.val : I → ℝ) (fun _ _ _ _ h ↦ h) fun t _ ↦ t.2
  refine ⟨δ, ?_, (h1.trans_lt (hlen.trans_le le_top)).ne⟩
  rintro _ ⟨t, rfl⟩
  have h2 := (eVariationOn.edist_le (δ : I → Y) (mem_univ t) (mem_univ 0)).trans_lt
    (h1.trans_lt hlen)
  rw [δ.source, edist_dist, ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg] at h2
  rw [mem_ball]
  linarith [dist_triangle (δ t) a z]

private theorem homotopic_cast {X : Type*} [TopologicalSpace X] {a b a' b' : X} {p q : Path a b}
    (h : p.Homotopic q) (ha : a' = a) (hb : b' = b) : (p.cast ha hb).Homotopic (q.cast ha hb) := by
  subst ha hb
  exact h

variable (hY : ∀ z : Y, ∃ U ∈ 𝓝 z, IsPathHomotopyTrivial U)

include hY

/-- **Every path is homotopic to a path of finite length**, in a length space in which every point
has a neighbourhood such that paths in it with the same endpoints are homotopic in the space. -/
theorem exists_homotopic_eVariationOn_ne_top {a b : Y} (γ : Path a b) :
    ∃ δ : Path a b, γ.Homotopic δ ∧ eVariationOn δ univ ≠ ⊤ := by
  have h1 (z : Y) : ∃ ρ : ℝ, 0 < ρ ∧ IsPathHomotopyTrivial (ball z (3 * ρ)) := by
    obtain ⟨U, hU, hU'⟩ := hY z
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
    refine ⟨ε / 3, by positivity, isPathHomotopyTrivial_def.2 fun p q r s hr hs ↦ ?_⟩
    rw [mul_div_cancel₀ _ (three_ne_zero' ℝ)] at hr hs
    exact isPathHomotopyTrivial_def.1 hU' r s (hr.trans hεU) (hs.trans hεU)
  choose ρ hρ htriv using h1
  obtain ⟨n, t, ht0, ht1, -, ht⟩ := γ.exists_monotone_range_subpath_subset
    (U := fun z ↦ ball z (ρ z))
    fun s ↦ ⟨γ s, γ.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds _ (hρ _))⟩
  choose z hz using ht
  have h2 (k : Fin n) : ∃ δ : Path (γ (t k.castSucc)) (γ (t k.succ)),
      (γ.subpath (t k.castSucc) (t k.succ)).Homotopic δ ∧ eVariationOn δ univ ≠ ⊤ := by
    obtain ⟨δ, hδ, hδ'⟩ := exists_path_ball (z := z k) (ρ := ρ (z k))
      (hz k ⟨0, Path.source _⟩) (hz k ⟨1, Path.target _⟩)
    refine ⟨δ, isPathHomotopyTrivial_def.1 (htriv _) _ _ ((hz k).trans (ball_subset_ball ?_)) hδ,
      hδ'⟩
    linarith [hρ (z k)]
  choose δ hδ hδ' using h2
  have h3 := (Path.Homotopic.concat_subpath γ t).symm.trans
    (Path.Homotopic.concat_hcomp (γ ∘ t) _ δ hδ)
  have ha : a = γ (t 0) := by rw [ht0, γ.source]
  have hb : b = γ (t (Fin.last n)) := by rw [ht1, γ.target]
  refine ⟨(Path.concat (γ ∘ t) δ).cast ha hb, ?_, ?_⟩
  · have h4 : (γ.subpath (t 0) (t (Fin.last n))).cast ha hb = γ := by
      ext s
      simp [Path.subpath, ht0, ht1]
    have h5 := homotopic_cast h3 ha hb
    rwa [h4] at h5
  · rw [Path.cast_coe, Path.eVariationOn_concat]
    exact ENNReal.sum_ne_top.2 fun k _ ↦ hδ' k

/-- The length of an element of the fundamental group is finite, in a length space in which every
point has a neighbourhood such that paths in it with the same endpoints are homotopic in the space.
-/
theorem loopLength_ne_top {y : Y} (g : FundamentalGroup Y y) : loopLength g ≠ ⊤ := by
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  obtain ⟨δ, hγδ, hδ⟩ := exists_homotopic_eVariationOn_ne_top hY γ
  refine ne_top_of_le_ne_top hδ ((loopLength_fromPath_le δ).trans_eq' (congrArg loopLength ?_))
  rw [← Path.Homotopic.Quotient.eq.2 hγδ, hγ]

/-- **The left-invariant metric of the fundamental group** of a length space in which every point
has a neighbourhood such that paths in it with the same endpoints are homotopic in the space (D.
Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Definition 8.3.12): the distance
of `g` and `h` is the length of `g⁻¹ * h`. -/
@[instance_reducible]
noncomputable def loopMetricSpace (y : Y) : MetricSpace (FundamentalGroup Y y) where
  dist g h := (loopLength (g⁻¹ * h)).toReal
  dist_self g := by simp
  dist_comm g h := by rw [← loopLength_inv, mul_inv_rev, inv_inv]
  dist_triangle g h k := by
    rw [← ENNReal.toReal_add (loopLength_ne_top hY _) (loopLength_ne_top hY _)]
    refine ENNReal.toReal_mono
      (ENNReal.add_ne_top.2 ⟨loopLength_ne_top hY _, loopLength_ne_top hY _⟩)
      ((congrArg loopLength ?_).trans_le (loopLength_mul_le (g⁻¹ * h) (h⁻¹ * k)))
    rw [mul_assoc, mul_inv_cancel_left]
  eq_of_dist_eq_zero {g h} hgh := by
    obtain ⟨U, hU, hU'⟩ := hY y
    have h1 := ((ENNReal.toReal_eq_zero_iff _).1 hgh).resolve_right (loopLength_ne_top hY _)
    exact inv_mul_eq_one.1 ((loopLength_eq_zero_iff hU hU'.nullhomotopic).1 h1)

/-- Left multiplication preserves the distance of the fundamental group. -/
theorem loopMetricSpace_dist_mul_left {y : Y} (a g h : FundamentalGroup Y y) :
    (loopMetricSpace hY y).dist (a * g) (a * h) = (loopMetricSpace hY y).dist g h := by
  change (loopLength ((a * g)⁻¹ * (a * h))).toReal = (loopLength (g⁻¹ * h)).toReal
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]

end Rectifiable

end TopComb.QuasiIsometries
