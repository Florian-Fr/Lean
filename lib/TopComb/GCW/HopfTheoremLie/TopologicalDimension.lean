module

public import TopComb.GCW.HopfTheoremLie.Classification
public import TopComb.EquivariantHomotopy.TorusRep.CellBounds
public import TopComb.TransformationGroups.FreeOrbitDimension
public import TopComb.TransformationGroups.SubgroupSpaceLimits.WeylTori
public import TopComb.AdditiveInvariant.Over.Induction

/-!
# The Hopf theorem with the topological dimension of the fixed point sets

Let `X` be a `G`-complex for a compact Lie group `G`. The assumptions (4.10) of T. tom Dieck,
*Transformation Groups*, Section II.4, use the topological dimension of the space `X^K`, which is
the covering dimension here. A cell of type `G/K` and dimension `k` contributes the product of a
`k`-dimensional disk and `WK = NK/K` to `X^K`. Hence `k + dim WK ≤ dim X^K`; in particular
`k < dim X^K` if `WK` is infinite (tom Dieck, p. 127).

* `TopComb.RelGCWComplex.add_le_of_hasCoveringDimLE`: `k + dim WK ≤ dim X^K`.
* `TopComb.RelGCWComplex.fixedPoints_subset_of_infinite`: if `WK` is infinite, the cells of type
  `G/K` have dimension less than `dim X^K`.
* `TopComb.RelGCWComplex.fixedAbove_subset_skeletonLT`: a bound for the topological dimension of
  `X^{>K}` is a bound for the dimension of its cells.
* `TopComb.LieHopfAssumptions`: the assumptions (4.10), and
  `TopComb.LieHopfAssumptions.cellular`: they imply the cellular form
  `TopComb.CellHopfAssumptions` for every structure of a `G`-complex on `X`.
-/

@[expose] public section

noncomputable section

open TauCeti Set Topology MulAction

namespace TopComb

open RelGCWComplex (isotropyIn)

variable {G : Type} [Group G] [TopologicalSpace G] {X : Type} [MulAction G X] [TopologicalSpace X]

namespace RelGCWComplex

variable {D : Set X} (K : RelGCWComplex.{0, 0} G (univ : Set X) D) {H : Subgroup G}

/-- A point of an open `k`-cell lies in a `k`-dimensional cube, whose points have the same isotropy
group and lie in different orbits. -/
theorem exists_cube_of_mem_openCell [ContinuousConstSMul G X] {k : ℕ} {j : K.cell k} {x : X}
    (hx : x ∈ K.openCell k j) : ∃ φ : C(Icc (0 : Fin k → ℝ) 1, X),
      (∀ z, stabilizer G (φ z) = stabilizer G x) ∧ ∀ (g : G) z z', g • φ z = φ z' → z = z' := by
  obtain ⟨g, y, hy, rfl⟩ := hx
  have hs (z : CubeDisk k) (hz : ‖z.1‖ < 1) :
      stabilizer G ((K.cells k).charMap j z) = (K.cells k).isotropy j := by
    refine le_antisymm (fun l hl ↦ ?_) fun l hl ↦ (K.cells k).smul_charMap j l hl z
    have h1 : (1 : G) • (K.cells k).charMap j z = l • (K.cells k).charMap j z := by
      rw [one_smul]
      exact hl.symm
    simpa using ((K.cells k).injective hz hz h1).2.2
  refine ⟨⟨fun z ↦ g • (K.cells k).charMap j (TorusRep.halfPoint z),
    (((K.cells k).charMap j).continuous.comp TorusRep.continuous_halfPoint).const_smul g⟩,
    fun z ↦ ?_, fun l z z' h ↦ ?_⟩
  · change stabilizer G (g • (K.cells k).charMap j (TorusRep.halfPoint z)) = _
    rw [stabilizer_smul_eq_stabilizer_map_conj, stabilizer_smul_eq_stabilizer_map_conj,
      hs _ (TorusRep.norm_halfPoint z), hs _ hy]
  · refine TorusRep.halfPoint_injective ((K.cells k).injective (TorusRep.norm_halfPoint z)
      (TorusRep.norm_halfPoint z') (j := j) (j' := j) (g := l * g) (g' := g) ?_).2.1
    rw [mul_smul]
    exact h

variable [T2Space X]

/-- **The dimension of the cells of `X^{>H}`** is at most the topological dimension of `X^{>H}`. -/
theorem fixedAbove_subset_skeletonLT [ContinuousConstSMul G X] {n : ℕ}
    (hd : HasCoveringDimLT (fixedAbove H X) n) :
    fixedAbove H X ⊆ D ∪ K.skeletonLT n := fun x hx ↦ by
  rcases K.mem_iff.1 (mem_univ x) with h | ⟨k, j, h⟩
  · exact .inl h
  obtain ⟨φ, hφ, hφ'⟩ := K.exists_cube_of_mem_openCell h
  refine .inr (K.skeletonLT_mono ?_ (K.openCell_subset_skeletonLT k j h))
  by_contra! hk
  let f : Icc (0 : Fin k → ℝ) 1 → fixedAbove H X := fun z ↦
    ⟨φ z, fun l ↦ (hφ z).ge (hx.1 l), fun h ↦ hx.2 ((hφ z).symm.trans h)⟩
  have hf : Continuous f := φ.continuous.subtype_mk _
  have hi : Function.Injective f := fun z w h ↦ hφ' 1 z w (by
    rw [one_smul]
    exact congrArg Subtype.val h)
  exact not_hasCoveringDimLT_unitCube_pi k
    ((hf.isClosedEmbedding hi).hasCoveringDimLT (hd.mono (by omega)))

/-- The cells of type `G/H` have dimension at most `dim X^H`. -/
theorem fixedPoints_subset_of_hasCoveringDimLE [ContinuousConstSMul G X] {n : ℕ}
    (hd : HasCoveringDimLE (MulAction.fixedPoints H X) n) :
    MulAction.fixedPoints H X ⊆ D ∪ K.skeletonLT (n + 1) := fun x hx ↦ by
  rcases K.mem_iff.1 (mem_univ x) with h | ⟨k, j, h⟩
  · exact .inl h
  obtain ⟨φ, hφ, hφ'⟩ := K.exists_cube_of_mem_openCell h
  refine .inr (K.skeletonLT_mono ?_ (K.openCell_subset_skeletonLT k j h))
  by_contra! hk
  let f : Icc (0 : Fin k → ℝ) 1 → MulAction.fixedPoints H X := fun z ↦
    ⟨φ z, fun l ↦ (hφ z).ge (hx l)⟩
  have hf : Continuous f := φ.continuous.subtype_mk _
  have hi : Function.Injective f := fun z w h ↦ hφ' 1 z w (by
    rw [one_smul]
    exact congrArg Subtype.val h)
  exact not_hasCoveringDimLT_unitCube_pi k
    ((hf.isClosedEmbedding hi).hasCoveringDimLT (HasCoveringDimLT.mono (by omega) hd))

variable [IsTopologicalGroup G] [ContinuousSMul G X]

/-- **The dimension of `X^H` and of `WH`** (tom Dieck, p. 127). If a cell of type `G/H` and
dimension `k` exists, `k + dim WH` is at most the topological dimension of `X^H`. -/
theorem add_le_of_hasCoveringDimLE {k d n : ℕ} {j : K.cell k}
    {x : X} (hx : x ∈ K.openCell k j) (hxH : stabilizer G x = H)
    (hW : IsLocallyEuclideanAt (1 : NormalizerQuotient H) d)
    (hd : HasCoveringDimLE (MulAction.fixedPoints H X) n) : k + d ≤ n := by
  obtain ⟨φ, hφ, hφ'⟩ := K.exists_cube_of_mem_openCell hx
  obtain ⟨ψ, hψ, -⟩ := hW
  let tl : Icc (0 : Fin (k + d) → ℝ) 1 → Icc (0 : Fin k → ℝ) 1 := fun z ↦
    ⟨fun i ↦ z.1 (Fin.castAdd d i), fun i ↦ z.2.1 _, fun i ↦ z.2.2 _⟩
  have htl : Continuous tl := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    exact (continuous_apply (Fin.castAdd d i)).comp continuous_subtype_val
  let w : Icc (0 : Fin (k + d) → ℝ) 1 → NormalizerQuotient H := fun z ↦
    ψ (WithLp.toLp 2 fun i ↦ z.1 (Fin.natAdd k i))
  have hw : Continuous w := hψ.continuous.comp ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ (continuous_apply (Fin.natAdd k i)).comp continuous_subtype_val))
  let v : Icc (0 : Fin k → ℝ) 1 → MulAction.fixedPoints H X := fun z ↦
    ⟨φ z, fun l ↦ ((hφ z).trans hxH).ge l.2⟩
  have hv : Continuous v := φ.continuous.subtype_mk _
  let f : Icc (0 : Fin (k + d) → ℝ) 1 → MulAction.fixedPoints H X := fun z ↦ w z • v (tl z)
  have hf : Continuous f := hw.smul (hv.comp htl)
  have hi : Function.Injective f := fun z z' h ↦ by
    have h1 : ((w z')⁻¹ * w z) • v (tl z) = v (tl z') := by
      rw [mul_smul, inv_smul_eq_iff]
      exact h
    have h2 : tl z = tl z' := by
      revert h1
      induction (w z')⁻¹ * w z using QuotientGroup.induction_on with | H g =>
      exact fun h1 ↦ hφ' g _ _ (congrArg Subtype.val h1)
    have h3 : w z' = w z := by
      rw [← inv_mul_eq_one]
      rw [← h2] at h1
      revert h1
      induction (w z')⁻¹ * w z using QuotientGroup.induction_on with | H g =>
      intro h1
      have h4 : (g : G) ∈ H := ((hφ _).trans hxH).le (congrArg Subtype.val h1)
      exact (QuotientGroup.eq_one_iff g).2 (Subgroup.mem_subgroupOf.2 h4)
    have h5 := congrArg WithLp.ofLp (hψ.injective h3)
    refine Subtype.ext (funext fun i ↦ ?_)
    induction i using Fin.addCases with
    | left i => exact congrFun (congrArg Subtype.val h2) i
    | right i => exact (congrFun h5 i).symm
  by_contra! hk
  exact not_hasCoveringDimLT_unitCube_pi (k + d)
    ((hf.isClosedEmbedding hi).hasCoveringDimLT (HasCoveringDimLT.mono hk hd))

end RelGCWComplex

variable [IsTopologicalGroup G] [CompactSpace G]

/-- If `WH` is infinite, for a closed subgroup `H` of a compact Lie group, then `WH` has positive
dimension. -/
theorem exists_isLocallyEuclideanAt_normalizerQuotient
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {H : Subgroup G}
    (hH : IsClosed (H : Set G)) (hW : Infinite (NormalizerQuotient H)) :
    ∃ d, 0 < d ∧ IsLocallyEuclideanAt (1 : NormalizerQuotient H) d := by
  obtain ⟨hWc, hWL⟩ := SubgroupSpace.isFiniteDimRealLieGroup_normalizerQuotient hG
    (SubgroupSpace.mk H hH)
  have hWc : CompactSpace (NormalizerQuotient H) := hWc
  obtain ⟨d, hd⟩ := exists_isLocallyEuclideanAt_group (G := NormalizerQuotient H) hWL
  refine ⟨d, Nat.pos_of_ne_zero ?_, hd 1⟩
  rintro rfl
  have : DiscreteTopology (NormalizerQuotient H) := by
    refine discreteTopology_iff_isOpen_singleton.2 fun w ↦ ?_
    obtain ⟨φ, hφ, y, rfl⟩ := hd w
    have h1 : ({φ y} : Set (NormalizerQuotient H)) = range φ := by
      refine Subset.antisymm (singleton_subset_iff.2 (mem_range_self y)) ?_
      rintro _ ⟨y', rfl⟩
      exact congrArg φ (Subsingleton.elim _ _)
    rw [h1]
    exact hφ.isOpen_range
  exact not_finite_iff_infinite.2 hW (finite_of_compact_of_discrete)

variable [T2Space X] [ContinuousSMul G X]

/-- **The cells of type `G/H` for infinite `WH`** (tom Dieck, p. 127): their dimension is less than
the topological dimension of `X^H`. -/
theorem RelGCWComplex.fixedPoints_subset_of_infinite {D : Set X}
    (K : RelGCWComplex.{0, 0} G (univ : Set X) D)
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {H : Subgroup G}
    (hH : IsClosed (H : Set G)) (hW : Infinite (NormalizerQuotient H)) {n : ℕ}
    (hd : HasCoveringDimLE (MulAction.fixedPoints H X) n) :
    MulAction.fixedPoints H X ⊆ fixedAbove H X ∪ (D ∪ K.skeletonLT n) := fun x hx ↦ by
  by_cases hxH : stabilizer G x = H
  swap
  · exact .inl ⟨hx, hxH⟩
  rcases K.mem_iff.1 (mem_univ x) with h | ⟨k, j, h⟩
  · exact .inr (.inl h)
  obtain ⟨d, hd0, hWd⟩ := exists_isLocallyEuclideanAt_normalizerQuotient hG hH hW
  have := K.add_le_of_hasCoveringDimLE h hxH hWd hd
  exact .inr (.inr (K.skeletonLT_mono (by omega) (K.openCell_subset_skeletonLT k j h)))

variable {Y : Type} [MulAction G Y] [TopologicalSpace Y] [ContinuousSMul G Y]

omit [CompactSpace G] [T2Space X] in
variable (G X Y) in
/-- **The assumptions II(4.10)** (tom Dieck, p. 125) for a `G`-space `X`, a `G`-space `Y` and
integers `n(K) ≥ 0`.

* `X` has finite orbit type.
* For the isotropy groups `K` of `X` the topological dimension of `X^K` is at most `n(K)`, and `Y^K`
  is nonempty and `(n(K) - 1)`-connected.
* For the groups `K` in `φ(G, X, Y)` with `n = n(K) > 0`: the groups `Hⁿ(X^K; ℤ)` and `πₙ(Y^K)` are
  isomorphic to `ℤ`, and `Hⁿ(X^K; ℤ)` and `Hⁿ(Y^K; ℤ)` are isomorphic `WK`-modules. -/
structure LieHopfAssumptions (n : Subgroup G → ℕ) : Prop where
  finite_orbitTypes : (range (orbitTypeOf G : X → OrbitType G)).Finite
  dim_le : ∀ H ∈ isotropyTypes G X, HasCoveringDimLE (MulAction.fixedPoints H X) (n H)
  nonempty : ∀ H ∈ isotropyTypes G X, Nonempty (MulAction.fixedPoints H Y)
  connected : ∀ H ∈ isotropyTypes G X, ∀ k < n H, ∀ y : MulAction.fixedPoints H Y,
    Subsingleton (HomotopyGroup (Fin k) (MulAction.fixedPoints H Y) y)
  cohomology : ∀ H ∈ degreeSupport X Y n,
    Nonempty (CohomologyOrientation (MulAction.fixedPoints H X) (n H))
  homotopy_equiv : ∀ H ∈ degreeSupport X Y n, ∀ m, n H = m + 1 → ∀ y : MulAction.fixedPoints H Y,
    Nonempty (HomotopyGroup (Fin (m + 1)) (MulAction.fixedPoints H Y) y ≃* Multiplicative ℤ)
  behaviour : ∀ H ∈ degreeSupport X Y n,
    ∃ φ : integralCohomology (MulAction.fixedPoints H Y) (n H) ≃ₗ[ℤ]
      integralCohomology (MulAction.fixedPoints H X) (n H),
    ∀ (w : NormalizerQuotient H) v,
      φ (integralPullback (translation (MulAction.fixedPoints H Y) w) (n H) v) =
        integralPullback (translation (MulAction.fixedPoints H X) w) (n H) (φ v)

/-- **The assumptions II(4.10) in cellular form.** Let `X` be a `G`-complex for a compact Lie group
`G`. The bounds for the topological dimension of the spaces `X^K` give the bounds for the dimension
of the cells of type `G/K`. -/
theorem LieHopfAssumptions.cellular (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {n : Subgroup G → ℕ} (A : LieHopfAssumptions G X Y n)
    (K : RelGCWComplex.{0, 0} G (univ : Set X) ∅) : CellHopfAssumptions K Y n where
  dim_le H hH := ((K.fixedPoints_subset_of_hasCoveringDimLE (A.dim_le H hH)).trans
    (empty_union _).le).trans subset_union_right
  dim_lt H hH hW := by
    have hHc : IsClosed (H : Set G) := by
      obtain ⟨x, hx⟩ := hH
      exact hx ▸ isClosed_stabilizer_of_continuousSMul x
    exact (K.fixedPoints_subset_of_infinite hG hHc hW (A.dim_le H hH)).trans
      (union_subset_union_right _ (empty_union _).le)
  nonempty := A.nonempty
  connected := A.connected
  cohomology := A.cohomology
  homotopy_equiv := A.homotopy_equiv
  behaviour := A.behaviour

end TopComb
