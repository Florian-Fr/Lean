module

public import TopComb.NonpositiveCurvatureGroups.Overview

/-!
# Chapter 9, Section 3: the fundamental group of a nonpositively curved space

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, pp. 338–340: 9.3.1–9.3.4.

The spaces are length spaces with finite distances, and `CurvatureLE k X` is the condition of
curvature at most `k`. A closed geodesic of length `l` is a geodesic `γ : ℝ → X`, parametrized by
arc length, with period `l` (`IsClosedGeodesic l γ`); it gives the map `h.circleMap` from the circle
to `X`. Free homotopy of maps from the circle is `Joined` in the space of continuous maps.
-/

@[expose] public section

open Set TauCeti TopComb.LengthSpaces TopComb.NonpositiveCurvatureGroups

namespace MetricGeometry

variable {X : Type*} [MetricSpace X] [IsLengthSpace X]

/-- **Theorem 9.3.1** (p. 339): every finite group `Γ` of isometries of a Hadamard space has a fixed
point. -/
theorem theorem_9_3_1 [CompleteSpace X] [SimplyConnectedSpace X] [CurvatureLE 0 X]
    (Γ : Subgroup (X ≃ᵢ X)) [Finite Γ] : ∃ q : X, ∀ γ ∈ Γ, γ q = q := by
  have := isCATSpace_zero_iff.1 (isCATSpace_of_simplyConnectedSpace (X := X) (κ := 0) le_rfl)
  let _ : MulAction Γ X :=
    { smul := fun γ x => γ.1 x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have : IsIsometricSMul Γ X := ⟨fun γ => γ.1.isometry⟩
  obtain ⟨q, hq⟩ := nonempty_fixedPoints_of_finite (G := Γ) (X := X)
  exact ⟨q, fun γ hγ => hq ⟨γ, hγ⟩⟩

/-- **Corollary 9.3.2** (p. 339): the fundamental group of a complete space of nonpositive curvature
does not contain nontrivial finite subgroups. -/
theorem corollary_9_3_2 [CompleteSpace X] [CurvatureLE 0 X] {p : X}
    (H : Subgroup (FundamentalGroup X p)) [Finite H] : H = ⊥ :=
  subgroup_fundamentalGroup_eq_bot (κ := 0) le_rfl H

/-- **After Corollary 9.3.2** (p. 339): every element of the fundamental group except the identity
generates an infinite subgroup. -/
theorem corollary_9_3_2_infinite [CompleteSpace X] [CurvatureLE 0 X] {p : X}
    {g : FundamentalGroup X p} (hg : g ≠ 1) : Infinite (Subgroup.zpowers g) :=
  infinite_zpowers.2 (not_isOfFinOrder_fundamentalGroup (κ := 0) le_rfl hg)

/-- **Theorem 9.3.3** (p. 339), a step of the proof: in a compact space of nonpositive curvature
every free homotopy class of loops, except the class of the constant loops, contains a closed
geodesic, and it is a shortest loop of the class. The loop `f` on the circle is parametrized on
`[0, 1]` by `f.toBasedLoop`. -/
theorem theorem_9_3_3_closed_geodesic [CompactSpace X] [CurvatureLE 0 X] {f : C(Circle, X)}
    (hf : ∀ q, ¬ Joined f (.const Circle q)) :
    ∃ (l : ℝ) (γ : ℝ → X) (h : IsClosedGeodesic l γ), Joined f h.circleMap ∧
      eVariationOn h.path univ = ENNReal.ofReal l ∧
      ∀ f' : C(Circle, X), Joined f f' → ENNReal.ofReal l ≤ eVariationOn f'.toBasedLoop univ := by
  obtain ⟨l, γ, h, hj⟩ := exists_isClosedGeodesic_joined (κ := 0) le_rfl (f := f) fun h =>
    let ⟨q, hq⟩ := mem_contractibleLoops_iff.1 h
    hf q hq
  exact ⟨l, γ, h, hj, h.eVariationOn_path (κ := 0) le_rfl, fun f' hf' =>
    h.ofReal_le_eVariationOn (κ := 0) le_rfl (hf'.symm.trans hj)⟩

/-- **Theorem 9.3.3** (Preissmann, p. 339): let `X` be a compact space of curvature at most `k`,
where `k < 0`. Then every two commuting elements of the fundamental group belong to a cyclic
subgroup. -/
theorem theorem_9_3_3 [CompactSpace X] {k : ℝ} (hk : k < 0) [CurvatureLE k X] {p : X}
    {a b : FundamentalGroup X p} (h : a * b = b * a) :
    ∃ C : Subgroup (FundamentalGroup X p), IsCyclic C ∧ a ∈ C ∧ b ∈ C :=
  let ⟨c, ha, hb⟩ := exists_mem_zpowers_of_commute_fundamentalGroup hk h
  ⟨Subgroup.zpowers c, inferInstance, ha, hb⟩

/-- **Corollary 9.3.4** (p. 340): let `X` be a compact space of curvature at most `k`, where
`k < 0`. Then every nontrivial abelian subgroup of the fundamental group is isomorphic to `ℤ`. -/
theorem corollary_9_3_4 [CompactSpace X] {k : ℝ} (hk : k < 0) [CurvatureLE k X] {p : X}
    (H : Subgroup (FundamentalGroup X p)) (hcomm : ∀ a ∈ H, ∀ b ∈ H, a * b = b * a) (hH : H ≠ ⊥) :
    Nonempty (H ≃* Multiplicative ℤ) :=
  nonempty_mulEquiv_int_of_commute hk H hcomm hH

end MetricGeometry
