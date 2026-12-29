module

public import TopComb.Dimension.Dold
public import TopComb.Dimension.Hausdorff
public import TopComb.Dimension.PaperLib
public import TopComb.Dimension.Sphere
public import TopComb.WeakHedetniemi.GeneralizedBorsukGraph
public import Mathlib.Analysis.Normed.Module.Ball.Action
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.MetricSpace.ThickenedIndicator

/-!
# The chromatic number of generalized Borsuk graphs

Let `G` be a finite group of prime order that acts by isometries on a metric space `X`, and let
`ω ∈ G` move every point of `X` by at least `η > 0`. If `X` is `(|G| n)`-connected, then for every
`ε > 0` the generalized Borsuk graph of `ω` on `X` has no proper coloring with `n` colors
(`TopComb.WeakHedetniemi.not_colorable_generalizedBorsukGraph`).

Let `Cᵢ` be the color classes of a proper coloring, for small `ε`. No point `x` is in the
`ε/2`-neighborhood of `Cᵢ` together with `ω x`. With functions `fᵢ : X → [0, 1]` that are `1` on
`Cᵢ` and `0` outside of this neighborhood, `x ↦ (g ↦ (fᵢ (g⁻¹ x))ᵢ)` is an equivariant map to the
space of the nonconstant functions `G → ℝⁿ`. The group acts freely on this space, since it has prime
order, and Dold's theorem excludes such a map.

The result applies to the unit sphere of `ℂᵐ` and the multiplication by a complex number `z` of
prime order (`TopComb.WeakHedetniemi.not_colorable_generalizedBorsukGraph_smul`), in particular to
the antipodal map (`TopComb.WeakHedetniemi.not_colorable_generalizedBorsukGraph_neg`).

## References

* S. Raanes, *Counterexamples to the weak Hedetniemi conjecture*, arXiv:2608.07818, Lemma 3.4. The
  proof there uses Hom complexes in place of the functions `fᵢ`.
-/

@[expose] public section

noncomputable section

open Metric Module TopologicalSpace

namespace TopComb.WeakHedetniemi

section Nonconstant

variable (G : Type) [Group G] (n : ℕ)

/-- The nonconstant functions `G → ℝⁿ`. -/
def nonconstant : Set (G → Fin n → ℝ) := {y | ∃ g, y g ≠ y 1}

variable {G n}

/-- The action of `G` on the nonconstant functions by left translations of `G`. -/
instance : MulAction G (nonconstant G n) where
  smul h y := ⟨fun g => y.1 (h⁻¹ * g), by
    by_contra hc
    have hc' (g : G) : y.1 (h⁻¹ * g) = y.1 (h⁻¹ * 1) := not_not.1 (not_exists.1 hc g)
    obtain ⟨g, hg⟩ := y.2
    have h1 := hc' (h * g)
    have h2 := hc' h
    rw [inv_mul_cancel_left] at h1
    rw [inv_mul_cancel] at h2
    exact hg (h1.trans h2.symm)⟩
  one_smul y := Subtype.ext <| funext fun g => by
    change y.1 (1⁻¹ * g) = y.1 g
    rw [inv_one, one_mul]
  mul_smul a b y := Subtype.ext <| funext fun g => by
    change y.1 ((a * b)⁻¹ * g) = y.1 (b⁻¹ * (a⁻¹ * g))
    rw [mul_inv_rev, mul_assoc]

theorem smul_nonconstant_apply (h : G) (y : nonconstant G n) (g : G) :
    (h • y).1 g = y.1 (h⁻¹ * g) := rfl

instance : ContinuousConstSMul G (nonconstant G n) where
  continuous_const_smul h := continuous_induced_rng.2
    (continuous_pi fun g => (continuous_apply (h⁻¹ * g)).comp continuous_subtype_val)

/-- A group of prime order acts freely on the nonconstant functions. -/
theorem isFreeAction_nonconstant (hp : (Nat.card G).Prime) :
    IsFreeAction G (nonconstant G n) := by
  intro h y hy
  by_contra hne
  have : Fact (Nat.card G).Prime := ⟨hp⟩
  have h1 (g : G) : y.1 (h * g) = y.1 g := by
    conv_lhs => rw [← hy, smul_nonconstant_apply, inv_mul_cancel_left]
  have h2 (k : ℕ) : y.1 (h ^ k) = y.1 1 := by
    induction k with
    | zero => rw [pow_zero]
    | succ k ih => rw [pow_succ', h1, ih]
  obtain ⟨g, hg⟩ := y.2
  have : Finite G := Nat.finite_of_card_ne_zero hp.ne_zero
  obtain ⟨k, rfl⟩ := mem_powers_iff_mem_zpowers.2 (mem_zpowers_of_prime_card rfl hne (g' := g))
  exact hg (h2 k)

theorem coveringDimLE_nonconstant [Finite G] :
    CoveringDimLE (nonconstant G n) (Nat.card G * n) := by
  have := Fintype.ofFinite G
  refine coveringDimLE_iff_hasCoveringDimLE.2 (hasCoveringDimLE_of_dimH_le ?_)
  refine (dimH_mono (Set.subset_univ _)).trans ?_
  rw [Real.dimH_univ_eq_finrank, finrank_pi_fintype]
  simp

end Nonconstant

/-- **Generalized Borsuk graphs of highly connected spaces need many colors.** Let a group `G` of
prime order act by isometries on an `(|G| n)`-connected metric space, and let `ω ∈ G` move every
point by at least `η > 0`. Then the generalized Borsuk graph of `ω` has no proper coloring with `n`
colors, for every parameter `ε > 0`. -/
theorem not_colorable_generalizedBorsukGraph {G : Type} [Group G] (hp : (Nat.card G).Prime)
    {X : Type*} [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X] {n : ℕ}
    (hX : IsConnBelow (Nat.card G * n + 1) X) (ω : G) {η : ℝ} (hη : 0 < η)
    (hω : ∀ x : X, η ≤ dist x (ω • x)) {ε : ℝ} (hε : 0 < ε) :
    ¬ (generalizedBorsukGraph (fun x : X => ω • x) ε).Colorable n := by
  rintro ⟨c'⟩
  have : Finite G := Nat.finite_of_card_ne_zero hp.ne_zero
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 hp.one_lt
  set ρ := min ε η with hρ
  have hρ0 : 0 < ρ / 2 := half_pos (lt_min hε hη)
  let c : (generalizedBorsukGraph (fun x : X => ω • x) ρ).Coloring (Fin n) :=
    c'.comp (SimpleGraph.Hom.ofLE (generalizedBorsukGraph.mono _ (min_le_left ε η)))
  let f (i : Fin n) (x : X) : ℝ := thickenedIndicator hρ0 {a | c a = i} x
  have hf (i) : Continuous (f i) := NNReal.continuous_coe.comp (thickenedIndicator hρ0 _).continuous
  have h1 (x : X) : f (c x) x = 1 := by
    simp only [f, thickenedIndicator_one hρ0 {a | c a = c x} (x := x) rfl, NNReal.coe_one]
  have h0 (x : X) : f (c x) (ω • x) = 0 := by
    simp only [f, NNReal.coe_eq_zero]
    refine thickenedIndicator_zero hρ0 _ fun h => ?_
    obtain ⟨b, hb, hxb⟩ := mem_thickening_iff.1 h
    have h2 : dist b (ω • x) < ρ := by rw [dist_comm]; linarith
    refine c.valid (v := x) (w := b) ⟨?_, Or.inl h2⟩ hb.symm
    rintro rfl
    exact ((min_le_right ε η).trans (hω x)).not_gt h2
  refine (GIndex.isEmpty_equivariantMap_of_coveringDimLE hX
    (isFreeAction_nonconstant (n := n) hp) coveringDimLE_nonconstant).false
    { toFun := fun x => ⟨fun g i => f i (g⁻¹ • x), ω⁻¹, fun h => ?_⟩
      continuous_toFun := ?_
      map_smul' := fun g x => ?_ }
  · have h2 := congrFun h (c x)
    simp only [inv_inv, inv_one, one_smul, h0, h1] at h2
    exact zero_ne_one h2
  · exact Continuous.subtype_mk (continuous_pi fun g => continuous_pi fun i =>
      (hf i).comp (isometry_smul X g⁻¹).continuous) _
  · refine Subtype.ext (funext fun h => funext fun i => ?_)
    change f i (h⁻¹ • g • x) = f i ((g⁻¹ * h)⁻¹ • x)
    rw [mul_inv_rev, inv_inv, mul_smul]

/-- The unit sphere of `ℂᵐ`. -/
abbrev ComplexSphere (m : ℕ) : Type := sphere (0 : EuclideanSpace ℂ (Fin m)) 1

theorem dist_smul_complexSphere {m : ℕ} (z : sphere (0 : ℂ) 1) (x : ComplexSphere m) :
    dist x (z • x) = ‖1 - (z : ℂ)‖ := by
  have h : (x : EuclideanSpace ℂ (Fin m)) - (z : ℂ) • x.1 = (1 - (z : ℂ)) • x.1 := by
    rw [sub_smul, one_smul]
  rw [Subtype.dist_eq, dist_eq_norm]
  change ‖x.1 - (z : ℂ) • x.1‖ = _
  rw [h, norm_smul, mem_sphere_zero_iff_norm.1 x.2, mul_one]

theorem isometry_smul_complexSphere {m : ℕ} (z : sphere (0 : ℂ) 1) :
    Isometry fun x : ComplexSphere m => z • x := by
  refine Isometry.of_dist_eq fun x y => ?_
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
  change ‖(z : ℂ) • x.1 - (z : ℂ) • y.1‖ = _
  rw [← smul_sub, norm_smul, mem_sphere_zero_iff_norm.1 z.2, one_mul]

/-- Let `z` be a complex number of absolute value `1` and prime order `p`. If `p n + 1 < 2 m`, then
the generalized Borsuk graph of the multiplication by `z` on the unit sphere of `ℂᵐ` has no proper
coloring with `n` colors, for every parameter `ε > 0` (arXiv:2608.07818, Lemma 3.4). -/
theorem not_colorable_generalizedBorsukGraph_smul {z : sphere (0 : ℂ) 1}
    (hp : (orderOf z).Prime) {n m : ℕ} (hm : orderOf z * n + 1 < 2 * m) {ε : ℝ} (hε : 0 < ε) :
    ¬ (generalizedBorsukGraph (fun x : ComplexSphere m => z • x) ε).Colorable n := by
  have hz : z ≠ 1 := fun h => hp.ne_one (h ▸ orderOf_one)
  have : IsIsometricSMul (Subgroup.zpowers z) (ComplexSphere m) :=
    ⟨fun g => isometry_smul_complexSphere g.1⟩
  refine not_colorable_generalizedBorsukGraph (G := Subgroup.zpowers z)
    (by rwa [Nat.card_zpowers]) ?_ ⟨z, Subgroup.mem_zpowers z⟩ (η := ‖1 - (z : ℂ)‖) ?_
    (fun x => (dist_smul_complexSphere z x).ge) hε
  · rw [Nat.card_zpowers]
    refine isConnBelow_sphere_of_finrank ?_
    rw [← finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex, finrank_euclideanSpace_fin]
    exact hm
  · exact norm_pos_iff.2 (sub_ne_zero.2 fun h => hz (Subtype.ext h.symm))

theorem orderOf_neg_one_sphere : orderOf (-1 : sphere (0 : ℂ) 1) = 2 := by
  refine orderOf_eq_prime neg_one_sq fun h => ?_
  have h1 : (-1 : ℂ) = 1 := congrArg Subtype.val h
  norm_num at h1

/-- The generalized Borsuk graph of the antipodal map on the unit sphere of `ℂᵐ` has no proper
coloring with `n` colors if `n < m`. -/
theorem not_colorable_generalizedBorsukGraph_neg {n m : ℕ} (hm : n < m) {ε : ℝ} (hε : 0 < ε) :
    ¬ (generalizedBorsukGraph (fun x : ComplexSphere m => -x) ε).Colorable n := by
  have h : (fun x : ComplexSphere m => -x) = fun x => (-1 : sphere (0 : ℂ) 1) • x := by
    funext x
    refine Subtype.ext ?_
    change -x.1 = (-1 : ℂ) • x.1
    rw [neg_one_smul]
  rw [h]
  refine not_colorable_generalizedBorsukGraph_smul ?_ ?_ hε
  · rw [orderOf_neg_one_sphere]; exact Nat.prime_two
  · rw [orderOf_neg_one_sphere]; omega

end TopComb.WeakHedetniemi
