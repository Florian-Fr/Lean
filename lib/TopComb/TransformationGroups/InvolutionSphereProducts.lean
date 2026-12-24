module

public import TopComb.CechBorel.DualitySpheres
public import TopComb.TransformationGroups.FixedPointRepresentationsProducts
public import TopComb.TransformationGroups.InvolutionFixedDegrees
public import TopComb.TransformationGroups.InvolutionTangentSpaces

@[expose] public section

/-!
# Smooth involutions on products of two spheres

Let the group `G` of order two act smoothly on `Sⁿ × Sᵐ`, `n ≤ m`, with the fixed point set `F`, and
let `Φ(n)` be the number of the integers `1 ≤ i ≤ n` which are congruent to `0`, `1`, `2` or `4`
modulo `8`.

* `TopComb.two_pow_dvd_finrank_sub_sphere_prod`: the difference of the dimensions of `F` at two
  points is divisible by `2 ^ Φ(n)`;
* `TopComb.two_pow_dvd_sub_of_isModCohomologySphere`: if `F` has the mod 2 cohomology of the
  disjoint union of `S^q` and `S^r`, then `r - q` is divisible by `2 ^ Φ(n)`;
* `TopComb.sphere_prod_projectivePlane`: if `F` has the mod 2 cohomology of the disjoint union of a
  point and `P²(q)`, then `q = 2` and `(n, m) = (3, 4)`, or `q = 4` and `(n, m)` is one of `(5, 8)`,
  `(6, 8)`, `(6, 9)`, `(7, 8)`, `(7, 9)`, `(7, 10)`.

These are Theorems VII.8.4 and VII.8.3 of G. E. Bredon, *Introduction to Compact Transformation
Groups* (pp. 414-415). The proofs use Theorem VI.11.6 for `k = n`: the tangent bundle of `Sⁿ × Sᵐ`
is stably trivial. For `n = 1` the manifold is only connected, which is sufficient for `k = 1`.
-/

noncomputable section

open TauCeti (adamsCliffordExp)
open Set Topology Function MulAction Module Metric
open scoped Manifold ContDiff

namespace TopComb

open KTheory EquivariantVectorBundle

/-! ### The difference of the dimensions -/

/-- The fixed point set of an action on a compact Hausdorff space is compact. -/
theorem compactSpace_fixedPoints {G X : Type*} [Group G] [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [MulAction G X] [ContinuousConstSMul G X] : CompactSpace (fixedPoints G X) :=
  isCompact_iff_compactSpace.1 TauCeti.isClosed_fixedPoints_of_continuousConstSMul.isCompact

section Dimensions

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (J : ModelWithCorners ℝ EG HG)
  {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [ChartedSpace HG G]
  [LieGroup J ∞ G]
  {E E' : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] {n m : ℕ}
  [Fact (finrank ℝ E = n + 1)] [Fact (finrank ℝ E' = m + 1)]
  [MulAction G (sphere (0 : E) 1 × sphere (0 : E') 1)]
  [ContMDiffSMul J ((𝓡 n).prod (𝓡 m)) ∞ G (sphere (0 : E) 1 × sphere (0 : E') 1)]
  {x y : sphere (0 : E) 1 × sphere (0 : E') 1}

include J in
/-- **The dimensions of the fixed point set of an involution on `Sⁿ × Sᵐ`**: for a smooth action of
the group `G` of order two on `Sⁿ × Sᵐ`, `n ≤ m`, the difference of the dimensions of the fixed
point set at two fixed points is divisible by `2 ^ Φ(n)` (G. E. Bredon, *Introduction to Compact
Transformation Groups*, Theorem VII.8.4 (p. 415)). -/
theorem two_pow_dvd_finrank_sub_sphere_prod (hG : Nat.card G = 2) (hnm : n ≤ m)
    (hx : ∀ g : G, g • x = x) (hy : ∀ g : G, g • y = y) :
    (2 : ℤ) ^ adamsCliffordExp n ∣
      (finrank ℝ (TauCeti.fixedTangentSubspace ((𝓡 n).prod (𝓡 m)) G x) : ℤ) -
        finrank ℝ (TauCeti.fixedTangentSubspace ((𝓡 n).prod (𝓡 m)) G y) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show adamsCliffordExp 0 = 0 from TauCeti.adamsCliffordExp_zero, pow_zero]
    exact one_dvd _
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : IsCyclic G := isCyclic_of_prime_card (p := 2) hG
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨χ, hχ⟩ := exists_injective_character G
  have hE : finrank ℝ E = n + 1 := Fact.out
  have hE' : finrank ℝ E' = m + 1 := Fact.out
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  have : FiniteDimensional ℝ E' := .of_fact_finrank_eq_succ m
  have : ContinuousSMul G (sphere (0 : E) 1 × sphere (0 : E') 1) :=
    ContMDiffSMul.continuousSMul («I» := J) (I' := (𝓡 n).prod (𝓡 m)) ∞
  have hT : ∀ (E₀ : Type) [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
      [FiniteDimensional ℝ E₀], finrank ℝ E₀ = n →
      ∀ ψ : C(Suspension (sphere (0 : E₀) 1), sphere (0 : E) 1 × sphere (0 : E') 1),
        ((tangentBundleOf ((𝓡 n).prod (𝓡 m)) _).pullback ψ).IsStablyDivisible 2 :=
    fun E₀ _ _ _ _ ψ =>
      (isStablyTrivial_tangentBundleOf_sphere_prod.isStablyDivisible two_ne_zero).pullback ψ
  refine two_pow_dvd_finrank_sub_of_traceHom _ J hx hy hG hg ?_
  rcases (show 1 ≤ n from hn).eq_or_lt with rfl | hn1
  · have : PathConnectedSpace (sphere (0 : E) 1) :=
      isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere (by
        rw [← finrank_eq_rank, hE]; exact_mod_cast (by norm_num : 1 < 1 + 1)) 0 zero_le_one)
    have : PathConnectedSpace (sphere (0 : E') 1) :=
      isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere (by
        rw [← finrank_eq_rank, hE']; exact_mod_cast (by omega : 1 < m + 1)) 0 zero_le_one)
    exact exists_traceHom_tangentDifference_of_pathConnected _ J hx hy hG hχ hT hg
  · have : SimplyConnectedSpace (sphere (0 : E) 1) :=
      TauCeti.simplyConnectedSpace_sphere (by
      rw [← finrank_eq_rank, hE]; exact_mod_cast (by omega : 2 < n + 1)) 0 zero_le_one
    have : SimplyConnectedSpace (sphere (0 : E') 1) :=
      TauCeti.simplyConnectedSpace_sphere (by
      rw [← finrank_eq_rank, hE']; exact_mod_cast (by omega : 2 < m + 1)) 0 zero_le_one
    refine exists_traceHom_tangentDifference_of_isStablyDivisible _ J hx hy hG hχ hn.ne'
      (fun i hi => ?_) hT hg
    have h1 : Subsingleton (HomotopyGroup (Fin (i + 2)) (sphere (0 : E) 1) x.1) :=
      TauCeti.subsingleton_homotopyGroup_sphere_of_lt hE (by rw [Nat.card_fin]; omega) _
    have h2 : Subsingleton (HomotopyGroup (Fin (i + 2)) (sphere (0 : E') 1) x.2) :=
      TauCeti.subsingleton_homotopyGroup_sphere_of_lt hE' (by rw [Nat.card_fin]; omega) _
    have : Subsingleton (HomotopyGroup (Fin (i + 2)) (sphere (0 : E) 1 × sphere (0 : E') 1) x) :=
      (HomotopyGroup.prodEquiv x.1 x.2).subsingleton
    exact subsingleton_groupCohomology_homotopyRep hx

variable [J.Boundaryless]
  {D : Set (fixedPoints G (sphere (0 : E) 1 × sphere (0 : E') 1))}

include J in
/-- An open subset of the fixed point set is locally Euclidean of the dimension of the space of the
fixed tangent vectors. -/
theorem isLocallyEuclideanAt_sphere_prod (hG : Nat.card G = 2) (hD : IsOpen D) (z : D) :
    IsLocallyEuclideanAt z
      (finrank ℝ (TauCeti.fixedTangentSubspace ((𝓡 n).prod (𝓡 m)) G z.1.1)) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  have : FiniteDimensional ℝ E' := .of_fact_finrank_eq_succ m
  exact (isLocallyEuclideanAt_fixedPoints_of_contMDiffSMul ((𝓡 n).prod (𝓡 m)) J z.1).of_map
    hD.isOpenEmbedding_subtypeVal

include J in
/-- **Smooth involutions on `Sⁿ × Sᵐ` with two spheres as fixed point set** (G. E. Bredon,
*Introduction to Compact Transformation Groups*, Theorem VII.8.4 (p. 415)): let the group `G` of
order two act smoothly on `Sⁿ × Sᵐ`, `n ≤ m`, and let the fixed point set be the union of an open
and closed subset `D` with the mod 2 cohomology of `S^q` and of a set with the mod 2 cohomology of
`S^r`, `q, r ≥ 0`. Then `r - q` is divisible by `2 ^ Φ(n)`. -/
theorem two_pow_dvd_sub_of_isModCohomologySphere (hG : Nat.card G = 2) (hnm : n ≤ m)
    (hD : IsClopen D) {q r : ℕ} (hq : Cech.IsModCohomologySphere 2 D q)
    (hr : Cech.IsModCohomologySphere 2 ↥Dᶜ r) : (2 : ℤ) ^ adamsCliffordExp n ∣ (r : ℤ) - q := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  have : FiniteDimensional ℝ E' := .of_fact_finrank_eq_succ m
  have : ContinuousSMul G (sphere (0 : E) 1 × sphere (0 : E') 1) :=
    ContMDiffSMul.continuousSMul («I» := J) (I' := (𝓡 n).prod (𝓡 m)) ∞
  have := compactSpace_fixedPoints (G := G) (X := sphere (0 : E) 1 × sphere (0 : E') 1)
  have : CompactSpace D := isCompact_iff_compactSpace.1 hD.isClosed.isCompact
  have : CompactSpace ↥Dᶜ := isCompact_iff_compactSpace.1 hD.compl.isClosed.isCompact
  have h := isLocallyEuclideanAt_sphere_prod (n := n) (m := m) J hG hD.isOpen
  have h' := isLocallyEuclideanAt_sphere_prod (n := n) (m := m) J hG hD.compl.isOpen
  obtain ⟨y⟩ := Cech.nonempty_of_isModCohomologySphere hq
  obtain ⟨x⟩ := Cech.nonempty_of_isModCohomologySphere hr
  have hy := hq.eq_of_isLocallyEuclideanAt (fun z => ⟨_, h z⟩) (h y)
  have hx := hr.eq_of_isLocallyEuclideanAt (fun z => ⟨_, h' z⟩) (h' x)
  have := two_pow_dvd_finrank_sub_sphere_prod J hG hnm x.1.2 y.1.2
  rwa [hx, hy] at this

end Dimensions

/-! ### Squares in products of spheres -/

section Squares

open Cech CechBorel

/-- **Squares in a product with a sphere**: for `0 < n < m` and `0 < q` the square `Sq^q` is zero on
`Ȟⁿ(Sⁿ × Sᵐ; ℤ₂)`, since the projection to `Sⁿ` induces an epimorphism in the degree `n`. -/
theorem sq_sphere_prod_eq_zero {n m q : ℕ} (hn : 0 < n) (hnm : n < m) (hq : 0 < q)
    (a : CohomologyGroup (ZMod 2) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) n) :
    (Cech.sq (∅ : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)) q n (n + q) (Nat.add_comm q n)).hom a =
        0 := by
  have hY : IsModCohomologySphere 2 (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) n :=
    isModCohomologySphere_sphere 2 finrank_euclideanSpace_fin hn.ne'
  have hX := isCohomologySphereProduct_spheres 2 n m
  obtain ⟨z⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  let f := groupMap (R := ZMod 2) (continuous_fst : Continuous (Prod.fst :
    sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → _)) n
  have hc : Continuous fun y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => (y, z) := by
    fun_prop
  have hf : Function.Injective f := fun x x' h => by
    have e : ∀ x, groupMap (R := ZMod 2) hc n (f x) = x := fun x =>
      (groupMap_comp hc continuous_fst continuous_id x).symm.trans (groupMap_id continuous_id x)
    rw [← e x, h, e]
  have h1 := hY n
  have : FiniteDimensional (ZMod 2) (CohomologyGroup (ZMod 2)
      (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) n) :=
    finiteDimensional_of_rankENat_lt_top (h1.trans_lt (ENat.natCast_lt_top _))
  have := (hX.finrank_eq n).1
  have hs : Function.Surjective f := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hf
    rw [rankENat_eq_finrank (M := CohomologyGroup (ZMod 2)
      (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) n)] at h1
    rw [(hX.finrank_eq n).2, Nat.cast_inj.1 h1, ite_eq_right hn.ne', ite_eq_left rfl,
      ite_eq_right hnm.ne, ite_eq_right (by omega)]
  obtain ⟨s, rfl⟩ := hs a
  refine (Cech.cohomologyMap_sq _ _ q n (n + q) (Nat.add_comm q n) s).symm.trans ?_
  have : Subsingleton (CohomologyGroup (ZMod 2)
      (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (n + q)) := by
    refine (rank_zero_iff (R := ZMod 2)).1 (Cardinal.toENat_eq_zero.1 ?_)
    exact (hY (n + q)).trans (by
      rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.cast_zero])
  exact (congrArg _ (Subsingleton.elim _ 0)).trans (map_zero _)

end Squares

/-! ### Fixed point sets with a point and a projective plane -/

/-- For `n ≥ 8` the number `2 ^ Φ(n)` is at least `2 n`. -/
theorem two_mul_le_two_pow_adamsCliffordExp {n : ℕ} (hn : 8 ≤ n) :
    2 * n ≤ 2 ^ adamsCliffordExp n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n 16 with h | h
    · rcases hn.eq_or_lt with rfl | h9
      · rw [TauCeti.adamsCliffordExp_eight]
        norm_num
      have h9' : adamsCliffordExp 9 = 5 := by
        rw [TauCeti.adamsCliffordExp_add_eight 1, TauCeti.adamsCliffordExp_one]
      have := Nat.pow_le_pow_right (n := 2) (by norm_num) (monotone_adamsCliffordExp h9)
      rw [Nat.succ_eq_add_one, h9'] at this
      omega
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have := ih k (by omega) (by omega)
      rw [TauCeti.adamsCliffordExp_add_eight, pow_add]
      omega

/-- The numbers `n ≤ m` and `q` with `q < n < 2 q ≤ m < n + q` such that `2 q` is divisible by
`2 ^ Φ(n)`. -/
theorem eq_of_two_pow_dvd {n m q : ℕ} (hqn : q < n) (hqm : 2 * q ≤ m) (hm : n < 2 * q → m < n + q)
    (hq : 1 ≤ q) (h : 2 ^ adamsCliffordExp n ∣ 2 * q) :
    q = 2 ∧ n = 3 ∧ m = 4 ∨ q = 4 ∧ (n = 5 ∧ m = 8 ∨ n = 6 ∧ m = 8 ∨ n = 6 ∧ m = 9 ∨
      n = 7 ∧ m = 8 ∨ n = 7 ∧ m = 9 ∨ n = 7 ∧ m = 10) := by
  have hle := Nat.le_of_dvd (by omega) h
  rcases lt_or_ge n 8 with hn | hn
  · interval_cases n <;> simp at h hle <;> omega
  · have := two_mul_le_two_pow_adamsCliffordExp hn
    omega

section Plane

open Cech CechBorel

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (J : ModelWithCorners ℝ EG HG) [J.Boundaryless]
  {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [ChartedSpace HG G]
  [LieGroup J ∞ G] {n m : ℕ}
  [MulAction G (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ×
    sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)]
  [ContMDiffSMul J ((𝓡 n).prod (𝓡 m)) ∞ G (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ×
    sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)]

include J in
/-- **Smooth involutions on `Sⁿ × Sᵐ` with a point and a projective plane as fixed point set**
(G. E. Bredon, *Introduction to Compact Transformation Groups*, Theorem VII.8.3 (p. 414)): let the
group `G` of order two act smoothly on `Sⁿ × Sᵐ`, `n ≤ m`, and let the fixed point set be the union
of an open and closed subset `D` with the mod 2 cohomology ring of `P²(q)` and of a set with the mod
2 cohomology of a point. Then `q = 2` and `(n, m) = (3, 4)`, or `q = 4` and `(n, m)` is one of
`(5, 8)`, `(6, 8)`, `(6, 9)`, `(7, 8)`, `(7, 9)`, `(7, 10)`. -/
theorem sphere_prod_projectivePlane (hG : Nat.card G = 2) (hnm : n ≤ m)
    {D : Set (fixedPoints G (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1))} (hD : IsClopen D)
    (hd : IsModCohomologyDisk 2 ↥Dᶜ ∅ 0) {q : ℕ}
    (hP : IsCohomologyProjectiveSpace (ZMod 2) D 2 q) :
    q = 2 ∧ n = 3 ∧ m = 4 ∨ q = 4 ∧ (n = 5 ∧ m = 8 ∨ n = 6 ∧ m = 8 ∨ n = 6 ∧ m = 9 ∨
      n = 7 ∧ m = 8 ∨ n = 7 ∧ m = 9 ∨ n = 7 ∧ m = 10) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) := ⟨finrank_euclideanSpace_fin⟩
  have : ContinuousSMul G (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    ContMDiffSMul.continuousSMul («I» := J) (I' := (𝓡 n).prod (𝓡 m)) ∞
  obtain ⟨hq, hqn, hqm, hsq⟩ := involution_projectivePlane hG finitistic_of_compactSpace hnm
    (isCohomologySphereProduct_spheres 2 n m) hD hd hP
  refine eq_of_two_pow_dvd hqn hqm (fun hn => hsq hn fun a =>
    sq_sphere_prod_eq_zero (by omega) (by omega) hq a) hq ?_
  have := compactSpace_fixedPoints (G := G) (X := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ×
    sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
  have : CompactSpace D := isCompact_iff_compactSpace.1 hD.isClosed.isCompact
  have : CompactSpace ↥Dᶜ := isCompact_iff_compactSpace.1 hD.compl.isClosed.isCompact
  have h := isLocallyEuclideanAt_sphere_prod (n := n) (m := m) J hG hD.isOpen
  have h' := isLocallyEuclideanAt_sphere_prod (n := n) (m := m) J hG hD.compl.isOpen
  obtain ⟨x⟩ := nonempty_of_isModCohomologyDisk hd
  obtain ⟨y⟩ : Nonempty D := by
    by_contra hne
    have := not_nonempty_iff.1 hne
    have e := hP.totalRank_plane le_rfl
    rw [totalRank_of_isEmpty] at e
    omega
  have hy := hP.eq_of_isLocallyEuclideanAt (fun z => ⟨_, h z⟩) (h y)
  have hx := hd.eq_of_isLocallyEuclideanAt (fun z => ⟨_, h' z⟩) (h' x)
  have := two_pow_dvd_finrank_sub_sphere_prod J hG hnm y.1.2 x.1.2
  rw [hx, hy, Nat.cast_zero, sub_zero] at this
  exact_mod_cast this

end Plane

end TopComb
