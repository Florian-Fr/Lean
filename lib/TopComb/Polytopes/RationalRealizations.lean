module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TopComb.Polytopes.SimpleForms
public import TopComb.Polytopes.VertexPerturbation

/-!
# Rational and integral realizations of simplicial and simple polytopes

A polytope in `ℝ^d` is rational if all coordinates of its vertices are rational numbers.

* `TopComb.Polytopes.exists_rat_extremePoints_oneSidedPolar`: **the polar of a rational polytope is
  rational**: if the vertices of a polytope `P` in `ℝ^d` have rational coordinates, then so do the
  vertices of the polar.
* `TopComb.Polytopes.exists_integral_of_rational`: a multiple of a rational polytope has integral
  vertices.
* `TopComb.Polytope.IsSimplicial.exists_rational`: a simplicial polytope with the interior point `0`
  has a combinatorially equivalent rational polytope with the interior point `0`.
* `TopComb.Polytopes.exists_integral_realization`: **every simple and every simplicial polytope is
  combinatorially equivalent to a polytope with integral vertices**, in the space of its own
  dimension; `exists_integral_realization_of_le`: in every space of at least this dimension.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Proposition 2.17.
-/

@[expose] public section

open Set Convex Filter Topology Module TopComb.Polytope
open scoped RealInnerProductSpace

namespace TopComb.Polytopes

variable {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}

/-! ### The polar of a rational polytope -/

/-- The vertices of `P` at which a vertex `y` of the polar has the value `1` span the space: only
`0` is orthogonal to all of them. -/
theorem eq_zero_of_mem_extremePoints_oneSidedPolar {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {P : Set E} (hP : IsPolytope P) {y : E}
    (hy : y ∈ (InnerProductSpace.oneSidedPolar P).extremePoints ℝ) {z : E}
    (hz : ∀ v ∈ P.extremePoints ℝ, ⟪v, y⟫ = 1 → ⟪v, z⟫ = 0) : z = 0 := by
  have hfin := hP.extremePoints_finite
  have hle := InnerProductSpace.mem_oneSidedPolar.1 hy.1
  -- small multiples of `z` can be added to `y`
  have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ v ∈ P.extremePoints ℝ, ⟪v, y + ε • z⟫ ≤ 1 := by
    refine (eventually_all_finite hfin).2 fun v hv => ?_
    rcases (hle v hv.1).eq_or_lt with h | h
    · refine Eventually.of_forall fun ε => ?_
      rw [inner_add_right, inner_smul_right, hz v hv h, mul_zero, add_zero, h]
    · have hc : ContinuousAt (fun ε : ℝ => ⟪v, y + ε • z⟫) 0 := by fun_prop
      exact (hc.eventually_lt continuousAt_const (by simpa using h)).mono fun _ h => h.le
  have h2 : ∀ᶠ ε in 𝓝 (0 : ℝ), y + ε • z ∈ InnerProductSpace.oneSidedPolar P := by
    filter_upwards [h1] with ε hε
    refine InnerProductSpace.mem_oneSidedPolar.2 fun x hx => ?_
    rw [hP.convexHull_extremePoints] at hx
    rw [real_inner_comm]
    refine convexHull_min (fun v hv => ?_) (convex_halfSpace_le
      (innerSL ℝ (y + ε • z)).isLinear 1) hx
    change ⟪y + ε • z, v⟫ ≤ 1
    rw [real_inner_comm]
    exact hε v hv
  have h3 : ∀ᶠ ε in 𝓝 (0 : ℝ), y + (-ε) • z ∈ InnerProductSpace.oneSidedPolar P :=
    (continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually h2
  obtain ⟨ε, ⟨h4, h5⟩, hε⟩ := (((h2.and h3).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  have h6 := (mem_extremePoints_iff_left.1 hy).2 _ h4 _ h5
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  rw [add_eq_left, smul_eq_zero] at h6
  exact h6.resolve_left (ne_of_gt hε)

/-- **The polar of a rational polytope is rational**: if the vertices of a polytope in `ℝ^d` have
rational coordinates, then the vertices of the polar have rational coordinates. -/
theorem exists_rat_extremePoints_oneSidedPolar (hP : IsPolytope P)
    (hr : ∀ v ∈ P.extremePoints ℝ, ∀ i, ∃ q : ℚ, v i = q) :
    ∀ y ∈ (InnerProductSpace.oneSidedPolar P).extremePoints ℝ, ∀ i, ∃ q : ℚ, y i = q := by
  classical
  intro y hy i
  let T := {v // v ∈ P.extremePoints ℝ ∧ ⟪v, y⟫ = 1}
  have hT : {v | v ∈ P.extremePoints ℝ ∧ ⟪v, y⟫ = 1} ⊆ P.extremePoints ℝ := fun _ h => h.1
  have : Finite T := (hP.extremePoints_finite.subset hT).to_subtype
  have := Fintype.ofFinite T
  choose a ha using fun (v : T) (j : Fin d) => hr v.1 v.2.1 j
  let A : Matrix T (Fin d) ℚ := Matrix.of a
  have hinner : ∀ (v : T) (z : EuclideanSpace ℝ (Fin d)), ⟪v.1, z⟫ = ∑ j, (a v j : ℝ) * z j :=
    fun v z => by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ => by
        rw [← ha, RCLike.inner_apply, conj_trivial, mul_comm]
  -- the rational matrix of these vertices has a rational left inverse
  have hinj : LinearMap.ker A.mulVecLin = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun q hq => ?_
    have h1 : (WithLp.toLp 2 fun j => (q j : ℝ) : EuclideanSpace ℝ (Fin d)) = 0 := by
      refine eq_zero_of_mem_extremePoints_oneSidedPolar hP hy fun v hv hvy => ?_
      rw [hinner ⟨v, hv, hvy⟩]
      have h2 : ∑ j, a ⟨v, hv, hvy⟩ j * q j = 0 := congrFun hq ⟨v, hv, hvy⟩
      change ∑ j, (a ⟨v, hv, hvy⟩ j : ℝ) * (q j : ℝ) = 0
      exact_mod_cast h2
    ext j
    have h2 : (q j : ℝ) = 0 := congrArg (fun z : EuclideanSpace ℝ (Fin d) => z j) h1
    exact_mod_cast h2
  obtain ⟨B, hB⟩ := A.mulVecLin.exists_leftInverse_of_injective hinj
  let b : T → ℚ := fun v => LinearMap.toMatrix' B i v
  have hBA : ∀ j, ∑ v, b v * a v j = if i = j then 1 else 0 := fun j => by
    have h1 := congrArg LinearMap.toMatrix' hB
    rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id, ← Matrix.toLin'_apply',
      LinearMap.toMatrix'_toLin'] at h1
    have h2 := congrFun (congrFun h1 i) j
    rwa [Matrix.mul_apply, Matrix.one_apply] at h2
  refine ⟨∑ v, b v, ?_⟩
  calc y i
    _ = ∑ j, ((if i = j then 1 else 0 : ℚ) : ℝ) * y j := by
      symm
      refine (Finset.sum_eq_single i (fun j _ hj => ?_) fun h =>
        absurd (Finset.mem_univ i) h).trans ?_
      · rw [ite_eq_right hj.symm, Rat.cast_zero, zero_mul]
      · rw [ite_eq_left rfl, Rat.cast_one, one_mul]
    _ = ∑ j, ∑ v, (b v : ℝ) * ((a v j : ℝ) * y j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hBA j]
      push_cast
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun v _ => mul_assoc _ _ _
    _ = ∑ v, (b v : ℝ) * ⟪(v : T).1, y⟫ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ => by rw [hinner, Finset.mul_sum]
    _ = ((∑ v, b v : ℚ) : ℝ) := by
      push_cast
      exact Finset.sum_congr rfl fun v _ => by rw [v.2.2, mul_one]

/-! ### Clearing denominators -/

/-- Finitely many rational numbers have a common denominator. -/
theorem exists_common_denominator {κ : Type*} [Finite κ] (q : κ → ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∀ k, ∃ m : ℤ, N * q k = m := by
  have := Fintype.ofFinite κ
  refine ⟨∏ k, (q k).den, Finset.prod_pos fun k _ => (q k).den_pos, fun k => ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun k => (q k).den) (Finset.mem_univ k)
  refine ⟨c * (q k).num, ?_⟩
  have h1 := Rat.den_mul_eq_num (q k)
  rw [hc]
  push_cast
  rw [mul_comm ((q k).den : ℚ), mul_assoc, h1]

/-- **A multiple of a rational polytope has integral vertices**; it is combinatorially equivalent to
the given polytope. -/
theorem exists_integral_of_rational (hP : IsPolytope P)
    (hr : ∀ v ∈ P.extremePoints ℝ, ∀ i, ∃ q : ℚ, v i = q) :
    ∃ Q : Set (EuclideanSpace ℝ (Fin d)), IsPolytope Q ∧
      (∀ v ∈ Q.extremePoints ℝ, ∀ i, ∃ m : ℤ, v i = m) ∧
      Nonempty (FaceLattice P ≃o FaceLattice Q) := by
  have := hP.extremePoints_finite.to_subtype
  choose q hq using fun (k : P.extremePoints ℝ × Fin d) => hr k.1 k.1.2 k.2
  obtain ⟨N, hN, hm⟩ := exists_common_denominator q
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  let f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
    ((N : ℝ) • LinearMap.id).toAffineMap
  have hfi : Function.Injective f := smul_right_injective _ hN'
  refine ⟨f '' P, AffinelyIsomorphic.isPolytope hP ⟨f, hfi.injOn.bijOn_image⟩, ?_,
    ⟨imageFaceOrderIso hfi.injOn⟩⟩
  rw [extremePoints_image_of_injective hP hfi]
  rintro _ ⟨v, hv, rfl⟩ i
  obtain ⟨m, hm⟩ := hm (⟨v, hv⟩, i)
  refine ⟨m, ?_⟩
  change (N : ℝ) * v i = m
  rw [hq (⟨v, hv⟩, i)]
  exact_mod_cast hm

/-! ### Realizations -/

/-- **Rational realizations of simplicial polytopes**: a simplicial polytope in `ℝ^d` with the
interior point `0` is combinatorially equivalent to a polytope in `ℝ^d` with the interior point `0`
whose vertices have rational coordinates. -/
theorem _root_.TopComb.Polytope.IsSimplicial.exists_rational (hP : IsPolytope P)
    (hs : IsSimplicial P) (h0 : 0 ∈ interior P) :
    ∃ Q : Set (EuclideanSpace ℝ (Fin d)), IsPolytope Q ∧ 0 ∈ interior Q ∧
      (∀ v ∈ Q.extremePoints ℝ, ∀ i, ∃ q : ℚ, v i = q) ∧
      Nonempty (FaceLattice P ≃o FaceLattice Q) := by
  have := hP.extremePoints_finite.to_subtype
  let v : P.extremePoints ℝ → EuclideanSpace ℝ (Fin d) := Subtype.val
  have hv : P.extremePoints ℝ = range v := Subtype.range_val.symm
  have hPv : P = convexHull ℝ (range v) := by rw [← hv]; exact hP.convexHull_extremePoints
  have h1 := hs.eventually_exists_orderIso hP ⟨0, h0⟩ hv Subtype.val_injective
  have h2 := eventually_mem_interior_convexHull (v := v) (p := fun _ => 0) continuousAt_const
    (hPv ▸ h0)
  -- families of points with rational coordinates are dense
  have hdense : DenseRange fun (q : P.extremePoints ℝ → Fin d → ℚ) k =>
      (WithLp.toLp 2 fun j => (q k j : ℝ) : EuclideanSpace ℝ (Fin d)) := by
    have h3 : DenseRange fun (q : Fin d → ℚ) j => (q j : ℝ) :=
      DenseRange.piMap fun _ => Rat.denseRange_cast
    exact DenseRange.piMap fun _ => (WithLp.toLp_surjective 2).denseRange.comp h3
      (PiLp.continuous_toLp 2 _)
  obtain ⟨_, ⟨⟨-, hext, e, -⟩, h4⟩, q, rfl⟩ := mem_closure_iff_nhds.1 (hdense v) _ (h1.and h2)
  refine ⟨_, isPolytope_convexHull_range _, h4, ?_, ⟨e⟩⟩
  rw [hext]
  rintro _ ⟨k, rfl⟩ i
  exact ⟨q k i, rfl⟩

/-- **Integral realizations of simplicial and of simple polytopes** (G. M. Ziegler, *Lectures on
Polytopes*, Proposition 2.17): every simple and every simplicial polytope is combinatorially
equivalent to a polytope in the space of its own dimension whose vertices have integral
coordinates. -/
theorem exists_integral_realization {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Set E} (hP : IsPolytope P) (h : IsSimple P ∨ IsSimplicial P) :
    ∃ Q : Set (EuclideanSpace ℝ (Fin (affineDim P))), IsPolytope Q ∧
      (∀ v ∈ Q.extremePoints ℝ, ∀ i, ∃ m : ℤ, v i = m) ∧
      Nonempty (FaceLattice P ≃o FaceLattice Q) := by
  rcases P.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, ⟨∅, by simp⟩, by simp, AffinelyIsomorphic.nonempty_orderIso convex_empty
      ⟨AffineMap.const ℝ _ 0, bijOn_empty _⟩⟩
  obtain ⟨P₀, hP₀, hfull, hcent, ⟨e₀⟩⟩ := exists_centered hP hne
  have h0 : 0 ∈ interior P₀ := (Convex.isPolytope_oneSidedPolar hP₀ hfull hcent).2.2.1
  suffices hrat : ∃ Q : Set (EuclideanSpace ℝ (Fin (affineDim P))), IsPolytope Q ∧
      (∀ v ∈ Q.extremePoints ℝ, ∀ i, ∃ q : ℚ, v i = q) ∧
      Nonempty (FaceLattice P₀ ≃o FaceLattice Q) by
    obtain ⟨Q, hQ, hr, ⟨e⟩⟩ := hrat
    obtain ⟨R, hR, hm, ⟨e'⟩⟩ := exists_integral_of_rational hQ hr
    exact ⟨R, hR, hm, ⟨(e₀.trans e).trans e'⟩⟩
  rcases h with hs | hs
  · -- the polar is simplicial, and the polar of a rational realization of it is rational
    have hs' := (InnerProductSpace.isSimplicial_oneSidedPolar_iff hP₀ h0).2
      ((isSimple_iff_of_orderIso hP hP₀ e₀).1 hs)
    obtain ⟨R, hR, hR0, hr, ⟨e⟩⟩ := hs'.exists_rational
      (InnerProductSpace.isPolytope_oneSidedPolar hP₀ h0)
      (InnerProductSpace.zero_mem_interior_oneSidedPolar hP₀.isCompact.isBounded)
    exact ⟨_, InnerProductSpace.isPolytope_oneSidedPolar hR hR0,
      exists_rat_extremePoints_oneSidedPolar hR hr,
      ⟨((InnerProductSpace.dualFaceOrderIso hP₀ h0).trans e.dual).trans
        ((InnerProductSpace.dualFaceOrderIso hR hR0).dual.trans
          (OrderIso.dualDual _).symm)⟩⟩
  · obtain ⟨Q, hQ, -, hr, he⟩ :=
      ((isSimplicial_iff_of_orderIso hP hP₀ e₀).1 hs).exists_rational hP₀ h0
    exact ⟨Q, hQ, hr, he⟩

/-- The realization with integral vertices can be chosen in `ℝ^n` for every `n ≥ dim P`; in
particular, a simple or simplicial polytope in `ℝ^n` has such a realization in `ℝ^n`. -/
theorem exists_integral_realization_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Set E} (hP : IsPolytope P) (h : IsSimple P ∨ IsSimplicial P)
    {n : ℕ} (hn : affineDim P ≤ n) :
    ∃ Q : Set (EuclideanSpace ℝ (Fin n)), IsPolytope Q ∧
      (∀ v ∈ Q.extremePoints ℝ, ∀ i, ∃ m : ℤ, v i = m) ∧
      Nonempty (FaceLattice P ≃o FaceLattice Q) := by
  obtain ⟨Q, hQ, hm, ⟨e⟩⟩ := exists_integral_realization hP h
  -- the additional coordinates are `0`
  let g : EuclideanSpace ℝ (Fin (affineDim P)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun x => WithLp.toLp 2 fun j => if hj : (j : ℕ) < affineDim P then x ⟨j, hj⟩ else 0
      map_add' := fun x y => by
        ext j
        by_cases hj : (j : ℕ) < affineDim P <;> simp [hj]
      map_smul' := fun c x => by
        ext j
        by_cases hj : (j : ℕ) < affineDim P <;> simp [hj] }
  have hg : ∀ x j, g x j = if hj : (j : ℕ) < affineDim P then x ⟨j, hj⟩ else 0 := fun _ _ => rfl
  have hgi : Function.Injective g.toAffineMap := fun x y hxy => by
    ext i
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin n) => z (i.castLE hn)) hxy
    change g x _ = g y _ at h1
    simpa [hg] using h1
  refine ⟨g.toAffineMap '' Q, AffinelyIsomorphic.isPolytope hQ ⟨_, hgi.injOn.bijOn_image⟩, ?_,
    ⟨e.trans (imageFaceOrderIso hgi.injOn)⟩⟩
  rw [extremePoints_image_of_injective hQ hgi]
  rintro _ ⟨v, hv, rfl⟩ j
  change ∃ m : ℤ, g v j = m
  rw [hg]
  split_ifs with hj
  · exact hm v hv _
  · exact ⟨0, by simp⟩

end TopComb.Polytopes
