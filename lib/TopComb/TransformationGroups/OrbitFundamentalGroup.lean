module

public import TopComb.TransformationGroups.PathLifting
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
public import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Naturality
public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.RingTheory.Flat.Localization

/-!
# Fundamental groups of orbit spaces

Consequences of path lifting (Theorem II.6.2) from Section II.6 of G. E. Bredon, *Introduction to
Compact Transformation Groups* (Academic Press, 1972), for a compact Lie group `G` acting on a
Hausdorff space `X` with orbit map `π : X → X/G`.

* `isPathConnected_orbit`: a connected orbit of a compact Lie group is path connected.
* `fundamentalGroup_map_orbitMap_surjective`: if `X` is path connected and some orbit is
  connected, then `π₁(X, x) → π₁(X/G, π x)` is onto at every base point (Corollary II.6.3);
  `simplyConnectedSpace_orbitRel_quotient`: then `X/G` is simply connected when `X` is.
* `IsLocallySimplyConnected`: every neighbourhood `V` of a point `x` contains a neighbourhood `U`
  of `x` such that every loop at `x` in `U` is null-homotopic in `V`;
  `isLocallySimplyConnected_orbitRel_quotient`: local simple connectivity passes to orbit spaces
  of completely regular spaces (Corollary II.6.4).
* `exists_pow_mem_range_fundamentalGroup_map`: if `X` is path connected, some power `c ^ n`,
  `n > 0`, of each element `c` of `π₁(X/G, π x)` lies in the image of `π₁(X, x)`;
  `exists_nsmul_mem_range_singularHomologyMap`: the same for `H₁(−; ℤ)`;
  `singularHomologyMap_orbitMap_surjective_rat`: `H₁(X; ℚ) → H₁(X/G; ℚ)` is onto
  (Corollary II.6.5).
-/

@[expose] public section

noncomputable section

open Set Filter Topology MulAction Function

namespace TopComb

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {X : Type*}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

omit [TopologicalSpace G] [CompactSpace G] [ContinuousSMul G X] in
/-- The orbit map `π : X → X/G` as a continuous map. -/
def orbitMap (G X : Type*) [Group G] [MulAction G X] [TopologicalSpace X] :
    C(X, orbitRel.Quotient G X) :=
  ⟨Quotient.mk (orbitRel G X), continuous_quotient_mk'⟩

omit [TopologicalSpace G] [CompactSpace G] [ContinuousSMul G X] in
@[simp]
theorem orbitMap_apply (x : X) : orbitMap G X x = Quotient.mk (orbitRel G X) x :=
  rfl

omit [CompactSpace G] in
/-- A compact Lie group is locally path connected. -/
theorem locallyPathConnectedSpace_of_isFiniteDimRealLieGroup
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) : LocallyPathConnectedSpace G := by
  obtain ⟨-, d, cs, -⟩ := hG
  exact ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin d)) G

/-- **Connected orbits are path connected**: an orbit of a compact Lie group acting on a Hausdorff
space is path connected as soon as it is connected. It is the image of the locally path connected
group `G` under the quotient map `g ↦ g x` (closed, as `G` is compact). -/
theorem isPathConnected_orbit [T2Space X] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {x : X} (hx : IsConnected (orbit G x)) : IsPathConnected (orbit G x) := by
  have := locallyPathConnectedSpace_of_isFiniteDimRealLieGroup hG
  let ω : G → orbit G x := fun g => ⟨g • x, mem_orbit x g⟩
  have hω : Continuous ω := (continuous_id.smul continuous_const).subtype_mk _
  have hq : IsQuotientMap ω :=
    hω.isClosedMap.isQuotientMap hω fun ⟨y, g, hg⟩ => ⟨g, Subtype.ext hg⟩
  have := hq.locallyPathConnectedSpace
  have := isConnected_iff_connectedSpace.mp hx
  exact isPathConnected_iff_pathConnectedSpace.mpr
    (pathConnectedSpace_iff_connectedSpace.mpr inferInstance)

/-! ### Corollary II.6.3 -/

section Surjective

variable [T2Space X]

/-- **Loops lift up to a path in an orbit**: if the orbit of `x` is path connected, then
`π₁(X, x) → π₁(X/G, π x)` is onto. A loop at `π x` lifts to a path from `x` (Theorem II.6.2),
which ends in the orbit of `x` and is closed up by a path in that orbit. -/
theorem fundamentalGroup_map_orbitMap_surjective_of_isPathConnected
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {x : X}
    (hx : IsPathConnected (orbit G x)) :
    Surjective (FundamentalGroup.map (orbitMap G X) x) := by
  intro a
  obtain ⟨a⟩ := a
  induction a using Path.Homotopic.Quotient.ind with | mk γ =>
  obtain ⟨l, hl, hl0⟩ := exists_lift_path_of_mk_eq hG γ.toContinuousMap
    (x₀ := x) γ.source.symm
  have hl1 : l 1 ∈ orbit G x :=
    orbitRel_apply.mp (Quotient.exact ((hl 1).trans γ.target))
  let k := (hx.joinedIn _ hl1 _ (mem_orbit_self x)).somePath
  have hk : ∀ t, k t ∈ orbit G x := (hx.joinedIn _ hl1 _ (mem_orbit_self x)).somePath_mem
  let L : Path x (l 1) := ⟨l, hl0, rfl⟩
  refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (L.trans k)), ?_⟩
  rw [TauCeti.FundamentalGroup.map_fromPath]
  congr 1
  refine (Path.Homotopic.Quotient.eq.mpr ⟨?_⟩).trans
    (Path.Homotopic.Quotient.eq.mpr ⟨Path.Homotopy.transRefl γ⟩)
  refine Path.Homotopy.refl _ |>.cast rfl (Path.ext (funext fun t => ?_))
  simp only [Path.map_coe, comp_apply, Path.trans_apply, Path.refl_apply]
  split_ifs
  · exact hl _
  · obtain ⟨g, hg⟩ := hk ⟨2 * t - 1, _⟩
    change Quotient.mk (orbitRel G X) _ = _
    rw [← hg, quotient_mk_orbitRel_smul]
    rfl

/-- **Corollary II.6.3** (Bredon, *Introduction to Compact Transformation Groups*, p. 91). Let
`G` be a compact Lie group acting on a path connected Hausdorff space `X` with a connected orbit.
Then the fundamental group of `X` maps onto that of `X/G`, at every base point. -/
theorem fundamentalGroup_map_orbitMap_surjective
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [PathConnectedSpace X]
    (h : ∃ x : X, IsConnected (orbit G x)) (x : X) :
    Surjective (FundamentalGroup.map (orbitMap G X) x) := by
  obtain ⟨x₀, hx₀⟩ := h
  exact FundamentalGroup.map_surjective_of_path _ (PathConnectedSpace.somePath x₀ x)
    (fundamentalGroup_map_orbitMap_surjective_of_isPathConnected hG (isPathConnected_orbit hG hx₀))

/-- **Corollary II.6.3**, second part (Bredon, *Introduction to Compact Transformation Groups*,
p. 91). Let `G` be a compact Lie group acting on a simply connected Hausdorff space `X` with a
connected orbit. Then `X/G` is simply connected. -/
theorem simplyConnectedSpace_orbitRel_quotient
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [SimplyConnectedSpace X]
    (h : ∃ x : X, IsConnected (orbit G x)) : SimplyConnectedSpace (orbitRel.Quotient G X) := by
  have : PathConnectedSpace (orbitRel.Quotient G X) :=
    Quotient.mk_surjective.pathConnectedSpace continuous_quotient_mk'
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨this, fun y γ => ?_⟩
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective y
  obtain ⟨b, hb⟩ := fundamentalGroup_map_orbitMap_surjective hG h x
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
  rw [Subsingleton.elim b 1, map_one, FundamentalGroup.one_def] at hb
  exact (FundamentalGroupoid.fromPath_eq_iff_homotopic _ _).mp
    (congrArg CategoryTheory.End.asHom hb).symm

end Surjective

/-! ### Corollary II.6.4 -/

/-- **Local simple connectivity** (in the pointed form used in the proof of Corollary II.6.4 of
Bredon, *Introduction to Compact Transformation Groups*): every neighbourhood `V` of a point `y`
contains a neighbourhood `U` of `y` such that every loop at `y` in `U` is null-homotopic in `V`,
that is, `π₁(U, y) → π₁(V, y)` is trivial. -/
def IsLocallySimplyConnected (Y : Type*) [TopologicalSpace Y] : Prop :=
  ∀ y : Y, ∀ V ∈ 𝓝 y, ∃ U ∈ 𝓝 y, U ⊆ V ∧ ∀ γ : Path y y, (∀ t, γ t ∈ U) →
    ∃ H : Path.Homotopy γ (Path.refl y), ∀ p, H p ∈ V

/-- **Local simple connectivity of orbit spaces** (Corollary II.6.4 of Bredon, *Introduction to
Compact Transformation Groups*, p. 92, without the hypothesis that `X` is arcwise connected,
which the proof does not use). For a compact Lie group `G` acting on a locally simply connected,
completely regular Hausdorff space `X`, the orbit space `X/G` is locally simply connected. For a
neighbourhood `V*` of `π x`, take `U ⊆ π⁻¹(V*)` with loops in `U` null-homotopic in `π⁻¹(V*)`
and a slice `S ⊆ U` at `x`: loops in `G(S)/G = S/G_x` lift to loops at `x` in `S`, since `x` is
fixed by `G_x` (Theorem II.6.2), and the images of their null-homotopies lie in `V*`. -/
theorem isLocallySimplyConnected_orbitRel_quotient [T2Space X] [CompletelyRegularSpace X]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySimplyConnected X) :
    IsLocallySimplyConnected (orbitRel.Quotient G X) := by
  have := hG.isTopologicalGroup
  intro y V hV
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective y
  obtain ⟨U, hU, hUV, hloops⟩ :=
    hX x _ (continuous_quotient_mk'.continuousAt.preimage_mem_nhds hV)
  obtain ⟨S₀, hS₀⟩ := exists_isSlice_of_isFiniteDimRealLieGroup hG x
  obtain ⟨S, hSsub, hS⟩ := hS₀.exists_subset_nhds hU
  let T := subMulActionOfSMulSubset (stabilizer G x) S hS.2.1.subset
  have hT : IsSlice G x (T : Set X) := hS
  set A : Set (orbitRel.Quotient G X) := Quotient.mk (orbitRel G X) '' (T : Set X)
  refine ⟨A, hT.isOpen_image_quotient_mk.mem_nhds ⟨x, hT.mem, rfl⟩, ?_, fun γ hγ => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hUV (hSsub hz).2
  have := compactSpace_stabilizer (G := G) x
  let e := hT.sliceOverOrbitHomeomorph T (subset_refl A)
  have hx' : x ∈ sliceOver T A := ⟨hT.mem, x, hT.mem, rfl⟩
  have he : ∀ z : sliceOver T A, (e (Quotient.mk _ z) : orbitRel.Quotient G X) =
      Quotient.mk (orbitRel G X) (z : X) := fun z =>
    hT.coe_sliceOverOrbitHomeomorph_mk T (subset_refl A) z
  -- the loop in `S / G_x`
  let γ' : C(unitInterval, orbitRel.Quotient (stabilizer G x) (sliceOver T A)) :=
    ⟨fun t => e.symm ⟨γ t, hγ t⟩, e.symm.continuous.comp (γ.continuous.subtype_mk _)⟩
  have hγ'x : ∀ t, γ t = Quotient.mk (orbitRel G X) x →
      γ' t = Quotient.mk _ (⟨x, hx'⟩ : sliceOver T A) := fun t ht =>
    e.symm_apply_eq.mpr (Subtype.ext (ht.trans (he ⟨x, hx'⟩).symm))
  obtain ⟨l, hl, hl0⟩ := exists_lift_path_of_mk_eq (isFiniteDimRealLieGroup_stabilizer hG x) γ'
    (x₀ := ⟨x, hx'⟩) (hγ'x 0 γ.source).symm
  have hl1 : (l 1 : X) = x := by
    obtain ⟨h, hh⟩ := mem_orbit_iff.mp (orbitRel_apply.mp
      (Quotient.exact ((hl 1).trans (hγ'x 1 γ.target))))
    rw [← hh]
    exact h.2
  have hπl : ∀ t, Quotient.mk (orbitRel G X) (l t : X) = γ t := fun t => by
    rw [← he, hl]
    exact congrArg Subtype.val (e.apply_symm_apply _)
  let Γ : Path x x := ⟨⟨fun t => (l t : X), continuous_subtype_val.comp l.continuous⟩,
    congrArg Subtype.val hl0, hl1⟩
  obtain ⟨H, hH⟩ := hloops Γ fun t => (hSsub (l t).2.1).2
  refine ⟨(H.map (orbitMap G X)).cast (Path.ext (funext fun t => hπl t)) rfl, fun p => ?_⟩
  exact hH p

/-! ### Corollary II.6.5 -/

section Homology

omit [CompactSpace G] in
/-- In a compact Lie group, some positive power of every element lies in the identity component
(the identity component is open, so it has finite index). -/
theorem exists_pow_mem_connectedComponent_one [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (g : G) :
    ∃ n : ℕ, 0 < n ∧ g ^ n ∈ connectedComponent (1 : G) := by
  have := hG.isTopologicalGroup
  have := locallyPathConnectedSpace_of_isFiniteDimRealLieGroup hG
  let H := Subgroup.connectedComponentOfOne G
  have : Finite (G ⧸ H) := Subgroup.quotient_finite_of_isOpen H isOpen_connectedComponent
  obtain ⟨i, j, hij, heq⟩ :=
    Finite.exists_ne_map_eq_of_infinite fun i : ℕ => ((g ^ i : G) : G ⧸ H)
  have key : ∀ i j : ℕ, i < j → ((g ^ i : G) : G ⧸ H) = ((g ^ j : G) : G ⧸ H) →
      ∃ n : ℕ, 0 < n ∧ g ^ n ∈ connectedComponent (1 : G) := fun i j hlt h => by
    refine ⟨j - i, by omega, ?_⟩
    have h' := QuotientGroup.eq.mp h
    rwa [show g ^ j = g ^ i * g ^ (j - i) by rw [← pow_add, Nat.add_sub_cancel' hlt.le],
      inv_mul_cancel_left] at h'
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h heq
  · exact key j i h heq.symm

variable [T2Space X]

/-- **Powers of loops lift** (the main step of the proof of Corollary II.6.5 of Bredon,
*Introduction to Compact Transformation Groups*, p. 92). For a compact Lie group `G` acting on a
Hausdorff space `X` and a point `x`, some positive power of every element of `π₁(X/G, π x)` is
in the image of `π₁(X, x)`. A loop lifts to a path from `x` to `g x`; with `gⁿ` in the identity
component, the translates of the lift by `1, g, …, gⁿ⁻¹`, followed by a path from `gⁿ x` to `x` in
the orbit, form a loop at `x` over the `n`-th power of the loop. -/
theorem exists_pow_mem_range_fundamentalGroup_map
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (x : X)
    (c : FundamentalGroup (orbitRel.Quotient G X) (orbitMap G X x)) :
    ∃ n : ℕ, 0 < n ∧ c ^ n ∈ (FundamentalGroup.map (orbitMap G X) x).range := by
  obtain ⟨a⟩ := c
  induction a using Path.Homotopic.Quotient.ind with | mk γ =>
  obtain ⟨l, hl, hl0⟩ := exists_lift_path_of_mk_eq hG γ.toContinuousMap (x₀ := x) γ.source.symm
  obtain ⟨g, hg⟩ := mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact ((hl 1).trans γ.target)))
  obtain ⟨n, hn, hgn⟩ := exists_pow_mem_connectedComponent_one hG g
  have := hG.isTopologicalGroup
  have := locallyPathConnectedSpace_of_isFiniteDimRealLieGroup hG
  rw [← pathComponent_eq_connectedComponent] at hgn
  let c : Path (g ^ n) 1 := (show Joined (1 : G) (g ^ n) from hgn).somePath.symm
  let L : Path x (g • x) := ⟨l, hl0, hg.symm⟩
  -- the translate of the lift by `gᵐ`, from `gᵐ x` to `gᵐ⁺¹ x`
  let Lm : ∀ m : ℕ, Path (g ^ m • x) (g ^ (m + 1) • x) := fun m =>
    (L.map (continuous_const_smul (g ^ m))).cast rfl (by rw [pow_succ, mul_smul])
  -- the composite of the first `m` translates, and the `m`-fold composite of `γ`
  let Q : ∀ m : ℕ, Path x (g ^ m • x) := fun m =>
    Nat.rec ((Path.refl x).cast rfl (by rw [pow_zero, one_smul])) (fun m q => q.trans (Lm m)) m
  let R : ℕ → Path (orbitMap G X x) (orbitMap G X x) := fun m =>
    Nat.rec (Path.refl _) (fun _ r => r.trans γ) m
  have hQR : ∀ m t, orbitMap G X (Q m t) = R m t := by
    intro m
    induction m with
    | zero => exact fun t => rfl
    | succ m ih =>
      intro t
      change orbitMap G X (((Q m).trans (Lm m)) t) = ((R m).trans γ) t
      rw [Path.trans_apply, Path.trans_apply]
      split_ifs
      · exact ih _
      · change Quotient.mk (orbitRel G X) (g ^ m • l _) = γ _
        rw [quotient_mk_orbitRel_smul, hl]
        rfl
  have hR : ∀ m, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (R m)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) ^ m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', ← ih]
      change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((R m).trans γ)) = _
      rw [Path.Homotopic.Quotient.mk_trans]
      rfl
  -- the closing path in the orbit, from `gⁿ x` to `x`
  let k : Path (g ^ n • x) x :=
    (c.map (f := fun h : G => h • x) (continuous_id.smul continuous_const)).cast rfl
      (one_smul G x).symm
  refine ⟨n, hn, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((Q n).trans k)), ?_⟩
  rw [TauCeti.FundamentalGroup.map_fromPath, ← hR]
  congr 1
  refine (Path.Homotopic.Quotient.eq.mpr ⟨?_⟩).trans
    (Path.Homotopic.Quotient.eq.mpr ⟨Path.Homotopy.transRefl (R n)⟩)
  refine Path.Homotopy.refl _ |>.cast rfl (Path.ext (funext fun t => ?_))
  simp only [Path.map_coe, comp_apply, Path.trans_apply, Path.refl_apply]
  split_ifs
  · exact hQR n _
  · change Quotient.mk (orbitRel G X) (c _ • x) = _
    rw [quotient_mk_orbitRel_smul]
    rfl

end Homology

/-! ### Singular homology -/

section SingularHomology

open CategoryTheory TauCeti.HurewiczOne

variable {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T2Space X]

/-- **Corollary II.6.5, integral form.** Let `G` be a compact Lie group acting on a path
connected Hausdorff space `X`. Then for every class `a ∈ H₁(X/G; ℤ)` of integral singular homology
some positive multiple `n • a` is the image of a class of `H₁(X; ℤ)`. By the Hurewicz theorem
`a` is the class of a loop, and some positive power of the loop lifts
(`exists_pow_mem_range_fundamentalGroup_map`). -/
theorem exists_nsmul_mem_range_singularHomologyMap [PathConnectedSpace X]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (a : ((TauCeti.singularChains ℤ).obj (TopCat.of (orbitRel.Quotient G X))).homology 1) :
    ∃ n : ℕ, 0 < n ∧
      n • a ∈ LinearMap.range (ContinuousMap.singularHomologyMap ℤ 1 (orbitMap G X)) := by
  have : PathConnectedSpace (orbitRel.Quotient G X) :=
    Quotient.mk_surjective.pathConnectedSpace continuous_quotient_mk'
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨b, rfl⟩ := (hurewiczHomologyAddEquiv (X := TopCat.of (orbitRel.Quotient G X))
    (orbitMap G X x)).surjective a
  obtain ⟨c, hc⟩ := QuotientGroup.mk'_surjective _ b.toMul
  rw [show b = Additive.ofMul (Group.Abelianization.of c) from
    (ofMul_toMul b).symm.trans (congrArg Additive.ofMul hc.symm)]
  obtain ⟨n, hn, d, hd⟩ := exists_pow_mem_range_fundamentalGroup_map hG x c
  refine ⟨n, hn, hurewiczHomologyAddEquiv (X := TopCat.of X) x
    (Additive.ofMul (Group.Abelianization.of d)), ?_⟩
  have h := homologyMap_hurewiczHomologyAddEquiv (TopCat.ofHom (orbitMap G X)) (x := x)
    (Additive.ofMul (Group.Abelianization.of d))
  rw [toMul_ofMul, Group.Abelianization.map_of] at h
  refine h.trans ?_
  change hurewiczHomologyAddEquiv (X := TopCat.of (orbitRel.Quotient G X)) (orbitMap G X x)
    (Additive.ofMul (Group.Abelianization.of
    (FundamentalGroup.map (orbitMap G X) x d))) = _
  rw [hd, map_pow, ofMul_pow, map_nsmul]

/-- Extension of scalars from `ℤ` to `ℚ` is additive. -/
theorem additive_extendScalars_int_rat :
    (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℤ ℚ)).Additive where
  map_add {_ _ _ _} := by
    ext m
    exact TensorProduct.tmul_add _ _ _

/-- Extension of scalars from `ℤ` to `ℚ` turns a homomorphism whose image contains a positive
multiple of every element into a surjection. -/
theorem extendScalars_map_surjective {M N : ModuleCat.{0} ℤ} (h : M ⟶ N)
    (hh : ∀ n : N, ∃ k : ℕ, 0 < k ∧ k • n ∈ LinearMap.range h.hom) :
    Surjective ((ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℤ ℚ)).map h).hom := by
  rw [← LinearMap.range_eq_top, eq_top_iff]
  intro z _
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ h₁ h₂ => exact add_mem (h₁ trivial) (h₂ trivial)
  | tmul s n =>
    obtain ⟨k, hk, m, hm⟩ := hh n
    let E := (ModuleCat.restrictScalars (algebraMap ℤ ℚ)).obj (ModuleCat.of ℚ ℚ)
    let q : ℚ := s
    have hR : ∀ (x : E) (y : N) (j : ℕ),
        TensorProduct.tmul ℤ x (j • y) = TensorProduct.tmul ℤ (j • x) y := by
      intro x y j
      induction j with
      | zero => rw [zero_nsmul, zero_nsmul, TensorProduct.tmul_zero, TensorProduct.zero_tmul]
      | succ j ih =>
        rw [succ_nsmul, succ_nsmul, TensorProduct.tmul_add, TensorProduct.add_tmul, ih]
    refine ⟨TensorProduct.tmul ℤ (show E from q / (k : ℚ)) m, ?_⟩
    change TensorProduct.tmul ℤ (show E from q / (k : ℚ)) (h.hom m) = TensorProduct.tmul ℤ s n
    rw [hm, hR]
    congr 1
    change (k • (q / (k : ℚ)) : ℚ) = q
    have : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    rw [nsmul_eq_mul]
    field_simp

/-- Extension of scalars of `ℤ` from `ℤ` to `ℚ` is `ℚ`. -/
def extendScalarsIntRatIso :
    (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℤ ℚ)).obj (ModuleCat.of ℤ ℤ) ≅
      ModuleCat.of ℚ ℚ := by
  let E := (ModuleCat.restrictScalars (algebraMap ℤ ℚ)).obj (ModuleCat.of ℚ ℚ)
  let e := TensorProduct.rid ℤ E
  refine LinearEquiv.toModuleIso (X₁ := TensorProduct ℤ E ℤ) (X₂ := ℚ)
    { toFun := e, invFun := e.symm, left_inv := e.left_inv, right_inv := e.right_inv
      map_add' := e.map_add, map_smul' := fun s z => ?_ }
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ h₁ h₂ =>
    rw [smul_add, map_add, h₁, h₂, map_add]
    exact (mul_add s (show ℚ from e z₁) (show ℚ from e z₂)).symm
  | tmul q n =>
    let q' : ℚ := q
    change e ((show E from s * q') ⊗ₜ[ℤ] n) = s * (show ℚ from e (q ⊗ₜ[ℤ] n))
    rw [TensorProduct.rid_tmul, TensorProduct.rid_tmul]
    change (algebraMap ℤ ℚ n) * (s * q') = s * ((algebraMap ℤ ℚ n) * q')
    ring

/-- **Corollary II.6.5** (Bredon, *Introduction to Compact Transformation Groups*, p. 92). Let
`G` be a compact Lie group acting on a path connected Hausdorff space `X`. Then the map
`H₁(X; ℚ) → H₁(X/G; ℚ)` of rational singular homology induced by the orbit map is onto.
Extension of scalars from `ℤ` to `ℚ` is exact and commutes with singular homology, and it turns
the integral map, whose image contains a positive multiple of every class
(`exists_nsmul_mem_range_singularHomologyMap`), into a surjection. -/
theorem singularHomologyMap_orbitMap_surjective_rat [PathConnectedSpace X]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    Surjective (ContinuousMap.singularHomologyMap ℚ 1 (orbitMap G X)) := by
  let F := ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℤ ℚ)
  have := additive_extendScalars_int_rat
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat ℚ (nonZeroDivisors ℤ)))
  let Φ := Functor.singularHomologyFunctorObjCompIso F (ModuleCat.of ℤ ℤ) 1 ≪≫
    (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) 1).mapIso extendScalarsIntRatIso
  let f := TopCat.ofHom (orbitMap G X)
  have hsurj : Surjective (F.map (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ)
      1).obj (ModuleCat.of ℤ ℤ)).map f)).hom :=
    extendScalars_map_surjective _ fun a => exists_nsmul_mem_range_singularHomologyMap hG a
  intro z
  obtain ⟨u, hu⟩ := hsurj ((Φ.inv.app _).hom z)
  refine ⟨(Φ.hom.app _).hom u, ?_⟩
  have h := congr($(Φ.hom.naturality f).hom u)
  simp only [Functor.comp_map, ModuleCat.hom_comp, LinearMap.comp_apply] at h
  change (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj
    (ModuleCat.of ℚ ℚ)).map f).hom ((Φ.hom.app _).hom u) = z
  rw [← h, hu]
  change (Φ.inv.app _ ≫ Φ.hom.app _).hom z = z
  rw [Iso.inv_hom_id_app]
  rfl

end SingularHomology

end TopComb
