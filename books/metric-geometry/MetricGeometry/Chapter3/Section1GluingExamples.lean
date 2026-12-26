module

public import TopComb.MetricGluing.Overview

/-!
# Chapter 3, Section 1: examples of gluing

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 3.1.2, pp. 61–65.

The quotient semi-metric of a relation `r` is `TopComb.MetricGluing.gluingEDist r`, the quotient
metric space is `MetricQuotient r`, and `Relation.EqvGen r` is the equivalence relation generated
by `r`.
-/

@[expose] public section

open Set Filter TauCeti TopComb.LengthStructures TopComb.MetricGluing
open scoped Topology ENNReal NNReal

namespace MetricGeometry

/-- **Example 3.1.6** (p. 61): in the strip `ℝ × [0, 1]` with `(x, 1)` glued to `(x + 100, 0)` the
points `(0, 1/2)` and `(1000, 1/2)` are joined by a path of length `10`. -/
theorem example_3_1_6 : ∃ γ : ℝ → MetricQuotient (stripRel 100),
    IsCurveJoining γ (.mk _ (stripMiddle 0)) (.mk _ (stripMiddle 1000)) ∧
      eVariationOn γ (Icc 0 1) = 10 :=
  exists_isCurveJoining_stripMiddle

/-- **Example 3.1.6** (p. 61), all distances: in the strip with `(x, 1)` glued to `(x + c, 0)` the
distance of `p` and `q` is the infimum over the integers `n` of the Euclidean distances of `p` and
`q + n (c, -1)`. -/
theorem example_3_1_6_edist (c : ℝ) (p q : strip) :
    edist (MetricQuotient.mk (stripRel c) p) (.mk _ q) =
      ⨅ n : ℤ, ENNReal.ofReal √((p.1 0 - q.1 0 - n * c) ^ 2 + (p.1 1 - q.1 1 + n) ^ 2) :=
  gluingEDist_strip c p q

/-- **Exercise 3.1.7** (p. 61): the path of length `10` in Example 3.1.6 is a shortest path. -/
theorem exercise_3_1_7 : edist (MetricQuotient.mk (stripRel 100) (stripMiddle 0))
    (.mk _ (stripMiddle 1000)) = 10 :=
  gluingEDist_stripMiddle

/-- The linear map `(x, y) ↦ (-y, 2 x)`. -/
private def turn : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ := (-LinearMap.snd ℝ ℝ ℝ).prod ((2 : ℝ) • LinearMap.fst ℝ ℝ ℝ)

/-- **Example 3.1.10** (pp. 61–62): if each point `(x, y)` of the plane is glued to `(-y, 2 x)`,
then all distances are `0`. -/
theorem example_3_1_10 (p q : WithLp 2 (ℝ × ℝ)) :
    gluingEDist (Relation.EqvGen fun p q : WithLp 2 (ℝ × ℝ) => q.fst = -p.snd ∧ q.snd = 2 * p.fst)
      p q = 0 := by
  let e := (WithLp.linearEquiv 2 ℝ (ℝ × ℝ))
  let T : WithLp 2 (ℝ × ℝ) →ₗ[ℝ] WithLp 2 (ℝ × ℝ) := e.symm.toLinearMap ∘ₗ turn ∘ₗ e.toLinearMap
  have hT0 (v : WithLp 2 (ℝ × ℝ)) : (T v).fst = -v.snd := rfl
  have hT1 (v : WithLp 2 (ℝ × ℝ)) : (T v).snd = 2 * v.fst := rfl
  have hext {v w : WithLp 2 (ℝ × ℝ)} (h0 : v.fst = w.fst) (h1 : v.snd = w.snd) : v = w :=
    e.injective (Prod.ext h0 h1)
  have hr : (fun p q : WithLp 2 (ℝ × ℝ) => q.fst = -p.snd ∧ q.snd = 2 * p.fst) =
      fun v w => w = T v := by
    ext v w
    exact ⟨fun h => hext h.1 h.2, by rintro rfl; exact ⟨rfl, rfl⟩⟩
  rw [gluingEDist_eqvGen, hr]
  refine gluingEDist_eq_zero_of_sq_eq_neg_two (fun v => hext ?_ ?_) p q
  · rw [hT0, hT1]
    change -(2 * v.fst) = -2 * v.fst
    ring
  · rw [hT1, hT0]
    change 2 * -v.snd = -2 * v.snd
    ring

/-- **Exercise 3.1.11** (p. 62): if each point `(x, y)` of the plane is glued to `(-y, 2 x)`, then
for each `ε > 0` any two points are joined by finitely many segments of total length less than `ε`
such that the end of each segment is equivalent to the start of the next one. -/
theorem exercise_3_1_11 (x y : WithLp 2 (ℝ × ℝ)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (n : ℕ) (p q : ℕ → WithLp 2 (ℝ × ℝ)), p 0 = x ∧ q n = y ∧
      (∀ i < n, Relation.EqvGen (fun p q : WithLp 2 (ℝ × ℝ) => q.fst = -p.snd ∧ q.snd = 2 * p.fst)
        (q i) (p (i + 1))) ∧ ∑ i ∈ Finset.range (n + 1), edist (p i) (q i) < ε :=
  (gluingEDist_lt_iff (Relation.EqvGen.is_equivalence _)).1 ((example_3_1_10 x y).trans_lt hε)

/-- **Example 3.1.16** (p. 64): the interval `[0, 1]` with `0` glued to `1` is isometric to the
circle `ℝ / ℤ` of length `1`. -/
theorem example_3_1_16 : Nonempty (MetricQuotient
    (Relation.EqvGen fun s t : Icc (0 : ℝ) 1 => s = 0 ∧ t = 1) ≃ᵢ AddCircle (1 : ℝ)) :=
  ⟨(MetricQuotient.congr (gluingEDist_eqvGen _)).trans intervalIsometryEquiv⟩

/-- **Example 3.1.17** (p. 64): the bouquet of segments of lengths `ℓ i`, whose left ends are glued
together. The distance of the right ends of two segments is `ℓ i + ℓ j`; it is `2` if all lengths
are `1`. The bouquet is compact if and only if the lengths tend to `0`. -/
theorem example_3_1_17 {ι : Type*} (ℓ : ι → ℝ≥0) :
    (∀ i j, i ≠ j → edist (Bouquet.mk ℓ i (rightEnd ℓ i)) (.mk ℓ j (rightEnd ℓ j)) = ℓ i + ℓ j) ∧
      (CompactSpace (Bouquet ℓ) ↔ Tendsto ℓ cofinite (𝓝 0)) :=
  ⟨fun _ _ h => Bouquet.edist_mk_rightEnd h, Bouquet.compactSpace_iff⟩

/-- **Example 3.1.17** (p. 64), the two examples: the bouquet of countably many segments of length
`1` is not compact, and the bouquet of segments of lengths `1, 1/2, 1/3, …` is compact. -/
theorem example_3_1_17_compact : ¬CompactSpace (Bouquet fun _ : ℕ => (1 : ℝ≥0)) ∧
    CompactSpace (Bouquet fun n : ℕ => 1 / ((n : ℝ≥0) + 1)) := by
  rw [Bouquet.compactSpace_iff, Bouquet.compactSpace_iff, Nat.cofinite_eq_atTop]
  exact ⟨fun h => one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h),
    tendsto_one_div_add_atTop_nhds_zero_nat⟩

/-- **Example 3.1.17** (p. 64), comparison with the topological quotient: no two different points
have quotient distance `0`, but for infinitely many segments of positive lengths the bouquet is not
homeomorphic to the topological quotient, whatever the lengths are: the topological quotient is not
first countable. -/
theorem example_3_1_17_topology {ι : Type*} [Infinite ι] {ℓ : ι → ℝ≥0} (hℓ : ∀ i, 0 < ℓ i) :
    Function.Bijective (MetricQuotient.ofQuot (wedgeRel (leftEnd ℓ))) ∧
      ¬FirstCountableTopology (Quot (wedgeRel (leftEnd ℓ))) ∧
      IsEmpty (Quot (wedgeRel (leftEnd ℓ)) ≃ₜ Bouquet ℓ) :=
  ⟨⟨MetricQuotient.ofQuot_injective_iff.2 Bouquet.eqvGen_of_gluingEDist_eq_zero,
    MetricQuotient.ofQuot_surjective⟩, Bouquet.not_firstCountableTopology_quot hℓ,
    Bouquet.isEmpty_homeomorph hℓ⟩

/-- **Example 3.1.19** (p. 64): the unit square with opposite sides glued is isometric to the torus
`ℝ² / ℤ²` with the quotient of the Euclidean metric. -/
theorem example_3_1_19 : Nonempty (MetricQuotient (Relation.EqvGen fun p q : unitCube (Fin 2) =>
    (p.1 0 = 0 ∧ q.1 0 = 1 ∧ p.1 1 = q.1 1) ∨ (p.1 1 = 0 ∧ q.1 1 = 1 ∧ p.1 0 = q.1 0)) ≃ᵢ
      FlatTorus (Fin 2)) := by
  have h : (fun p q : unitCube (Fin 2) => (p.1 0 = 0 ∧ q.1 0 = 1 ∧ p.1 1 = q.1 1) ∨
      (p.1 1 = 0 ∧ q.1 1 = 1 ∧ p.1 0 = q.1 0)) = oppositeFaces := by
    ext p q
    simp [oppositeFaces, Fin.exists_fin_two, Fin.forall_fin_two]
  rw [h]
  exact ⟨(MetricQuotient.congr (gluingEDist_eqvGen _)).trans cubeIsometryEquiv⟩

/-- **Exercise 3.1.20** (p. 65): in the unit square with opposite sides glued each point has a
neighbourhood that is isometric to an open subset of the plane. This holds in particular for the
common image of the vertices of the square. -/
theorem exercise_3_1_20 (p : MetricQuotient (oppositeFaces (κ := Fin 2))) :
    ∃ U ∈ 𝓝 p, ∃ V : Set (EuclideanSpace ℝ (Fin 2)), IsOpen V ∧ Nonempty (U ≃ᵢ V) :=
  ((isLocallyIsometricTo_quotientAddGroup (integerVectors (Fin 2)) one_pos
    fun _ hg h0 => one_le_norm_of_mem_integerVectors hg h0).of_isometryEquiv
      cubeIsometryEquiv.symm) p

/-- **Example 3.1.21** (p. 65): for a group `G` of isometries of the plane the relation
"`x = g y` for some `g` in `G`" is an equivalence relation. -/
theorem example_3_1_21 {G : Type*} [Group G] [MulAction G (EuclideanSpace ℝ (Fin 2))] :
    Equivalence fun x y : EuclideanSpace ℝ (Fin 2) => ∃ g : G, x = g • y := by
  have h : (fun x y : EuclideanSpace ℝ (Fin 2) => ∃ g : G, x = g • y) = smulRel G := by
    ext x y
    exact exists_congr fun g => eq_comm
  rw [h]
  exact equivalence_smulRel

/-- **Exercise 3.1.22** (p. 65): for a group `G` of isometries of the plane the quotient distance of
the orbits of `x` and `y` is the infimum of the distances `|x - g y|`. -/
theorem exercise_3_1_22 {G : Type*} [Group G] [MulAction G (EuclideanSpace ℝ (Fin 2))]
    [IsIsometricSMul G (EuclideanSpace ℝ (Fin 2))] (x y : EuclideanSpace ℝ (Fin 2)) :
    gluingEDist (fun x y => ∃ g : G, x = g • y) x y = ⨅ g : G, edist x (g • y) := by
  have h : (fun x y : EuclideanSpace ℝ (Fin 2) => ∃ g : G, x = g • y) = smulRel G := by
    ext x y
    exact exists_congr fun g => eq_comm
  rw [h, gluingEDist_smulRel]

/-- **After Exercise 3.1.22** (p. 65): the quotient of the plane by the group of rotations about the
origin is isometric to the ray `[0, ∞)`. The plane is `ℂ`, and the rotations are the multiplications
by the elements of the unit circle. -/
theorem exercise_3_1_22_rotations :
    Nonempty (MetricQuotient (fun z w : ℂ => ∃ g : Circle, z = g • w) ≃ᵢ ℝ≥0) := by
  have h : (fun z w : ℂ => ∃ g : Circle, z = g • w) = smulRel Circle := by
    ext z w
    exact exists_congr fun g => eq_comm
  rw [h]
  exact ⟨rotationIsometryEquiv⟩

end MetricGeometry
