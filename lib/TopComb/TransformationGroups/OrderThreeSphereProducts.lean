module

public import TopComb.CechBorel.SphereProductDegrees
public import TopComb.TransformationGroups.FixedPointDimensionCohomology
public import TopComb.TransformationGroups.FixedPointRepresentationsProducts

@[expose] public section

/-!
# Smooth actions of the group of order 3 on products of two spheres

Let the group `G` of order 3 act smoothly on `Sⁿ × Sᵐ`.

* `TopComb.two_mul_three_pow_dvd_finrank_sub_sphere_prod`: if `n, m ≥ k ≥ 2`, then the difference of
  the dimensions of the fixed point set at two fixed points is divisible by `2 · 3^[k/4]`;
* `TopComb.not_point_add_projectivePlane_sphere_prod`: the fixed point set does not have the mod 3
  cohomology of `point + P²(q)`;
* `TopComb.point_add_sphere_sphere_prod`: if the fixed point set has the mod 3 cohomology of
  `point + S^q`, then `n = m`, and either `(n, q)` is one of `(1, 0)`, `(3, 2)`, `(7, 6)`, or
  `n ≥ 3` is odd and `q = 0`.

Reference: G. E. Bredon, *Introduction to Compact Transformation Groups*, Theorems VII.9.2 and
VII.9.3 (pp. 420-421).
-/

noncomputable section

open Set Topology CategoryTheory Function MulAction Module
open Metric (sphere)
open scoped Manifold ContDiff

namespace TopComb

open KTheory EquivariantVectorBundle

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (J : ModelWithCorners ℝ EG HG)
  {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [ChartedSpace HG G]
  [LieGroup J ∞ G]

section Dimension

variable {E E' : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] {n m : ℕ}
  [Fact (finrank ℝ E = n + 1)] [Fact (finrank ℝ E' = m + 1)]
  [MulAction G (sphere (0 : E) 1 × sphere (0 : E') 1)]
  [ContMDiffSMul J ((𝓡 n).prod (𝓡 m)) ∞ G (sphere (0 : E) 1 × sphere (0 : E') 1)]
  {x y : sphere (0 : E) 1 × sphere (0 : E') 1}

include J in
/-- **Dimensions of the fixed point sets of actions of the group of order 3 on `Sⁿ × Sᵐ`**: if
`n, m ≥ k ≥ 2`, then the difference of the dimensions of the fixed point set at two fixed points is
divisible by `2 · 3^[k/4]` (after G. E. Bredon, *Introduction to Compact Transformation Groups*,
Corollary VI.11.5 (p. 362) and the proof of Theorem VII.9.2 (p. 420)). -/
theorem two_mul_three_pow_dvd_finrank_sub_sphere_prod (h3 : Nat.card G = 3)
    (hx : ∀ g : G, g • x = x) (hy : ∀ g : G, g • y = y) {k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    (hkm : k ≤ m) : 2 * (3 : ℤ) ^ (k / 4) ∣
      (finrank ℝ (TauCeti.fixedTangentSubspace ((𝓡 n).prod (𝓡 m)) G x) : ℤ) -
        finrank ℝ (TauCeti.fixedTangentSubspace ((𝓡 n).prod (𝓡 m)) G y) := by
  have hf : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : IsCyclic G := isCyclic_of_prime_card h3
  obtain ⟨χ, hχ⟩ := exists_injective_character G
  have hE : finrank ℝ E = n + 1 := Fact.out
  have hE' : finrank ℝ E' = m + 1 := Fact.out
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  have : FiniteDimensional ℝ E' := .of_fact_finrank_eq_succ m
  have : SimplyConnectedSpace (sphere (0 : E) 1) :=
    TauCeti.simplyConnectedSpace_sphere (by
    rw [← finrank_eq_rank, hE]; exact_mod_cast (by omega : 2 < n + 1)) 0 zero_le_one
  have : SimplyConnectedSpace (sphere (0 : E') 1) :=
    TauCeti.simplyConnectedSpace_sphere (by
    rw [← finrank_eq_rank, hE']; exact_mod_cast (by omega : 2 < m + 1)) 0 zero_le_one
  have : ContinuousSMul G (sphere (0 : E) 1 × sphere (0 : E') 1) :=
    ContMDiffSMul.continuousSMul («I» := J) (I' := (𝓡 n).prod (𝓡 m)) ∞
  have hp : (Nat.card G).Prime := h3 ▸ Nat.prime_three
  have : Fact (Nat.card G).Prime := ⟨hp⟩
  have hp2 : Nat.card G ≠ 2 := by omega
  have h0 : (1 - CyclicRepRing.gen (Nat.card G)) ^ (2 * (k / 2 / 2) + 2) ∣
      (cyclicRepEquiv χ hχ).symm (tangentDifference J ((𝓡 n).prod (𝓡 m)) hx hy) := by
    refine one_sub_pow_dvd_of_pullback_isStablyDivisible ((𝓡 n).prod (𝓡 m)) J hx hy
      (hp.odd_of_ne_two hp2) hχ (n := k / 2) (by omega) (fun i hi => ?_) (fun ψ => ?_)
    · have h1 : Subsingleton (HomotopyGroup (Fin (i + 2)) (sphere (0 : E) 1) x.1) :=
        TauCeti.subsingleton_homotopyGroup_sphere_of_lt hE (by rw [Nat.card_fin]; omega) _
      have h2 : Subsingleton (HomotopyGroup (Fin (i + 2)) (sphere (0 : E') 1) x.2) :=
        TauCeti.subsingleton_homotopyGroup_sphere_of_lt hE' (by rw [Nat.card_fin]; omega) _
      have : Subsingleton (HomotopyGroup (Fin (i + 2)) (sphere (0 : E) 1 × sphere (0 : E') 1) x) :=
        (HomotopyGroup.prodEquiv x.1 x.2).subsingleton
      exact subsingleton_groupCohomology_homotopyRep hx
    · rw [h3]
      exact (isStablyTrivial_tangentBundleOf_sphere_prod.isStablyDivisible three_ne_zero).pullback ψ
  have h1 := prime_pow_dvd_of_one_sub_pow_dvd (p := Nat.card G) (CyclicRepRing.gen_pow _) h0
  have h2 := two_mul_prime_pow_dvd_finrank_sub_of_dvd J ((𝓡 n).prod (𝓡 m)) hx hy hp hp2 hχ
    (k / 4) ((pow_dvd_pow _ (by rw [h3]; omega)).trans h1)
  rwa [h3] at h2

end Dimension

/-- `3ʲ > 4j + 3` for `j ≥ 3`. -/
theorem four_mul_add_three_lt_three_pow {j : ℕ} (hj : 3 ≤ j) : 4 * j + 3 < 3 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih => rw [pow_succ]; omega

variable [FiniteDimensional ℝ EG] [J.Boundaryless] {n m : ℕ}
  [MulAction G (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ×
    sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)]
  [ContMDiffSMul J ((𝓡 n).prod (𝓡 m)) ∞ G (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ×
    sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)]

/-- The product of the unit spheres `Sⁿ × Sᵐ`. -/
local notation "SS" n:max m:max => (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ×
    sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)

theorem isLocallyEuclidean_sphere_prod (n m : ℕ) : Cech.IsLocallyEuclidean (n + m) (SS n m) :=
  Cech.isLocallyEuclidean_iff.2 fun x => by
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) (SS n m) :=
      prodChartedSpace _ _ _ _
    have h := isLocallyEuclideanAt_of_chartedSpace
      (E := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) x
    rwa [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at h

include J in
/-- **The dimension of the fixed point set at the points of a part with known cohomology**, for
actions of the group of order 3 on `Sⁿ × Sᵐ`, `n, m ≥ 2`. -/
theorem finrank_fixedTangentSubspace_sphere_prod (h3 : Nat.card G = 3) (hn : 2 ≤ n) (hm : 2 ≤ m)
    {D : Set (fixedPoints G (SS n m))} (hD : IsClopen D) (hDc : PreconnectedSpace D)
    {s : Multiset ℕ} (hs : Cech.HasDegrees 3 D s) {d : ℕ} (hd : d ∈ s) (hd' : ∀ i ∈ s, i ≤ d)
    {x : fixedPoints G (SS n m)} (hx : x ∈ D) :
    finrank ℝ (TauCeti.fixedTangentSubspace ((𝓡 n).prod (𝓡 m)) G (x : SS n m)) = d := by
  have hf : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : IsCyclic G := isCyclic_of_prime_card h3
  have : Group.IsSolvable G := by
    let _ : CommGroup G := IsCyclic.commGroup
    infer_instance
  have hc : ∀ {k : ℕ}, 2 ≤ k → ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
    fun {k} hk => isConnected_iff_connectedSpace.1 (isConnected_sphere (by
      rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast (by omega : 1 < k + 1)) 0 zero_le_one)
  have := hc hn
  have := hc hm
  have h1 : Subsingleton (Cech.CohomologyGroup (ZMod 2) (SS n m) 1) :=
    ((Cech.isCohomologySphereProduct_spheres 2 n m).hasDegrees).subsingleton (by
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
      omega)
  exact finrank_fixedTangentSubspace_eq_of_cohomology J ((𝓡 n).prod (𝓡 m)) (h3 ▸ by decide)
    (isLocallyEuclidean_sphere_prod n m) (BorelCech.isOrientable_of_subsingleton_one
      (isLocallyEuclidean_sphere_prod n m) h1) 3 hD
      (isPreconnected_iff_preconnectedSpace.2 hDc) (hs.nontrivial hd)
      (fun i hi => hs.subsingleton fun h => (hd' i h).not_gt hi) hx

include J in
/-- **Theorem VII.9.2** (G. E. Bredon, *Introduction to Compact Transformation Groups*, p. 420): the
fixed point set of a smooth action of the group of order 3 on `Sⁿ × Sᵐ` does not have the mod 3
cohomology of `point + P²(q)`, `q ≥ 1`. -/
theorem not_point_add_projectivePlane_sphere_prod (h3 : Nat.card G = 3) {q : ℕ} (hq : 1 ≤ q)
    {D : Set (fixedPoints G (SS n m))} (hD : IsClopen D)
    (h1 : Cech.IsModCohomologyDisk 3 ↥Dᶜ ∅ 0) :
    ¬ Cech.IsCohomologyProjectiveSpace (ZMod 3) D 2 q := fun h2 => by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : ContinuousSMul G (SS n m) :=
    ContMDiffSMul.continuousSMul («I» := J) (I' := (𝓡 n).prod (𝓡 m)) ∞
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hqe, hqn, hqm⟩ : Even n ∧ Even m ∧ Even q ∧ q < n ∧ q < m := by
    rcases le_total n m with hnm | hnm
    · have := CechBorel.sphereProduct_of_point_add_projectivePlane h3
        Cech.finitistic_of_compactSpace hnm (Cech.isCohomologySphereProduct_spheres 3 n m)
        hq hD h1 h2
      exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2, by omega⟩
    · have := CechBorel.sphereProduct_of_point_add_projectivePlane h3
        Cech.finitistic_of_compactSpace hnm (Cech.isCohomologySphereProduct_spheres_swap 3 n m)
        hq hD h1 h2
      exact ⟨this.2.1, this.1, this.2.2.1, by omega, this.2.2.2⟩
  have hd := Cech.hasDegrees_projectivePlane hq h2
  have : ConnectedSpace ↥Dᶜ := h1.connectedSpace
  have hDc : PreconnectedSpace D := hd.preconnectedSpace (by
      simp [(show 0 ≠ q by omega), (show 0 ≠ 2 * q by omega)])
  obtain ⟨x⟩ : Nonempty ↥Dᶜ := inferInstance
  obtain ⟨y⟩ : Nonempty D := hd.nonempty (by simp)
  have hx := finrank_fixedTangentSubspace_sphere_prod J h3 (by omega) (by omega) hD.compl
    inferInstance h1.hasDegrees (d := 0) (by simp)
    (by simp) x.2
  have hy := finrank_fixedTangentSubspace_sphere_prod J h3 (by omega) (by omega) hD
    inferInstance hd (d := 2 * q) (by simp)
    (by simp; omega) y.2
  obtain ⟨c, hc⟩ := hqe
  have hf : ∀ k : ℕ, Fact (finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) := fun k =>
    ⟨finrank_euclideanSpace_fin⟩
  have h4 := two_mul_three_pow_dvd_finrank_sub_sphere_prod J h3 y.1.2 x.1.2 (k := min n m)
    (by omega) (min_le_left _ _) (min_le_right _ _)
  rw [hx, hy] at h4
  have h5 : 2 * 3 ^ (min n m / 4) ∣ 2 * q := by
    zify; simpa using h4
  have h6 := Nat.dvd_of_mul_dvd_mul_left two_pos h5
  have h7 : 2 * 3 ^ (min n m / 4) ∣ q := by
    refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ ⟨c, by omega⟩ h6
    exact Nat.Coprime.pow_right _ (by norm_num)
  have h8 := Nat.le_of_dvd (by omega) h7
  rcases Nat.lt_or_ge (min n m / 4) 3 with h9 | h9
  · interval_cases h : min n m / 4 <;> simp at h8 <;> omega
  · have := four_mul_add_three_lt_three_pow h9
    omega

include J in
/-- **Theorem VII.9.3 up to the case of three fixed points** (G. E. Bredon, *Introduction to Compact
Transformation Groups*, p. 420): if the fixed point set of a smooth action of the group of order 3
on `Sⁿ × Sᵐ` has the mod 3 cohomology of `point + S^q`, then `n = m`, and either `q = n - 1` (and
`n` is 1, 3 or 7), or `q = 0` and `n ≥ 3` is odd. -/
theorem point_add_sphere_sphere_prod (h3 : Nat.card G = 3) {q : ℕ}
    {D : Set (fixedPoints G (SS n m))} (hD : IsClopen D)
    (h1 : Cech.IsModCohomologyDisk 3 ↥Dᶜ ∅ 0) (h2 : Cech.IsModCohomologySphere 3 D q) :
    n = m ∧ ((n = 1 ∧ q = 0) ∨ (n = 3 ∧ q = 2) ∨ (n = 7 ∧ q = 6) ∨ (Odd n ∧ 3 ≤ n ∧ q = 0)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : ContinuousSMul G (SS n m) :=
    ContMDiffSMul.continuousSMul («I» := J) (I' := (𝓡 n).prod (𝓡 m)) ∞
  obtain ⟨hnm, hno, hqe, hqn⟩ : n = m ∧ Odd n ∧ Even q ∧ q < n := by
    rcases le_total n m with hnm | hnm
    · exact CechBorel.sphereProduct_of_point_add_sphere h3 Cech.finitistic_of_compactSpace
        hnm (Cech.isCohomologySphereProduct_spheres 3 n m) hD h1 h2
    · obtain ⟨rfl, h⟩ := CechBorel.sphereProduct_of_point_add_sphere h3
        Cech.finitistic_of_compactSpace hnm (Cech.isCohomologySphereProduct_spheres_swap 3 n m)
          hD h1 h2
      exact ⟨rfl, h⟩
  subst hnm
  refine ⟨rfl, ?_⟩
  obtain ⟨c, hc⟩ := hqe
  obtain ⟨j, hj⟩ := hno
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · by_cases h : n = 1
    · exact .inl ⟨h, rfl⟩
    · exact .inr (.inr (.inr ⟨⟨j, hj⟩, by omega, rfl⟩))
  have hd := h2.hasDegrees
  have : ConnectedSpace ↥Dᶜ := h1.connectedSpace
  have hDc : PreconnectedSpace D := hd.preconnectedSpace (by simp [hq.ne])
  obtain ⟨x⟩ : Nonempty ↥Dᶜ := inferInstance
  obtain ⟨y⟩ : Nonempty D := hd.nonempty (by simp)
  have hx := finrank_fixedTangentSubspace_sphere_prod J h3 (by omega) (by omega) hD.compl
    inferInstance h1.hasDegrees (d := 0) (by simp) (by simp) x.2
  have hy := finrank_fixedTangentSubspace_sphere_prod J h3 (by omega) (by omega) hD
    inferInstance hd (d := q) (by simp) (by simp) y.2
  have hf : ∀ k : ℕ, Fact (finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) := fun k =>
    ⟨finrank_euclideanSpace_fin⟩
  have h4 := two_mul_three_pow_dvd_finrank_sub_sphere_prod J h3 y.1.2 x.1.2 (k := n)
    (by omega) le_rfl le_rfl
  rw [hx, hy] at h4
  have h5 : 2 * 3 ^ (n / 4) ∣ q := by
    zify; simpa using h4
  have h8 := Nat.le_of_dvd (by omega) h5
  rcases Nat.lt_or_ge (n / 4) 3 with h9 | h9
  · interval_cases h : n / 4 <;> simp at h8 h5 <;> omega
  · have := four_mul_add_three_lt_three_pow h9
    omega

end TopComb
