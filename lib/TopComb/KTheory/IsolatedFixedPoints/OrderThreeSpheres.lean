module

public import TopComb.KTheory.IsolatedFixedPoints.Integrality
public import TopComb.KTheory.IsolatedFixedPoints.SphereFrames
public import TopComb.TransformationGroups.OrderThreeSphereProducts
import TopComb.TransformationGroups.PGroupNormalizer

/-!
# Actions of the group of order 3 on `Sⁿ × Sᵐ` with fixed point set `point + S^q`

Let the group `G` of order 3 act smoothly on `Sⁿ × Sᵐ` such that the fixed point set has the mod 3
cohomology of `point + S^q`. Then `n = m`, and `(n, q)` is one of `(1, 0)`, `(3, 2)`, `(7, 6)`
(`TopComb.point_add_sphere_sphere_prod_eq`).

By `TopComb.point_add_sphere_sphere_prod` it remains to exclude the case `q = 0` and `n = m ≥ 3`. In
this case the fixed point set consists of three isolated points
(`TopComb.natCard_and_finrank_fixedTangentSubspace_sphere_prod`), and the integrality theorem
`TopComb.StableFrame.three_pow_le_sq_card_fixedPoints` gives `3ⁿ ≤ 9`.

Reference: G. E. Bredon, *Introduction to Compact Transformation Groups*, Theorem VII.9.3 (p. 420).
The proof there uses the order of a class in the bordism group of free `ℤ₃`-actions.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Module
open Metric (sphere)
open scoped Manifold ContDiff

namespace TopComb

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (J : ModelWithCorners ℝ EG HG) [J.Boundaryless]
  {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [ChartedSpace HG G]
  [LieGroup J ∞ G] {n m : ℕ}

/-- The product of the unit spheres `Sⁿ × Sᵐ`. -/
local notation "SS" n:max m:max => (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ×
    sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)

variable [MulAction G (SS n m)] [ContMDiffSMul J ((𝓡 n).prod (𝓡 m)) ∞ G (SS n m)]

/-- A point with a neighbourhood homeomorphic to `ℝ⁰` is open. -/
theorem isOpen_singleton_of_isLocallyEuclideanAt_zero {X : Type*} [TopologicalSpace X] {x : X}
    (h : IsLocallyEuclideanAt x 0) : IsOpen ({x} : Set X) := by
  obtain ⟨φ, hφ, y, rfl⟩ := h
  have h1 : ({φ y} : Set X) = range φ :=
    (subset_antisymm (singleton_subset_iff.2 (mem_range_self y)) (by
      rintro _ ⟨z, rfl⟩
      exact congrArg φ (Subsingleton.elim z y)))
  rw [h1]
  exact hφ.isOpen_range

include J in
/-- **Parts of the fixed point set with cohomology in degree zero**, for actions of the group of
order 3 on `Sⁿ × Sᵐ`, `n, m ≥ 2`: an open and closed part of the fixed point set whose mod 3
cohomology is concentrated in degree zero, of rank `k`, consists of `k` isolated points without
nonzero invariant tangent vectors. -/
theorem natCard_and_finrank_fixedTangentSubspace_sphere_prod (h3 : Nat.card G = 3) (hn : 2 ≤ n)
    (hm : 2 ≤ m) (k : ℕ) : ∀ {D : Set (fixedPoints G (SS n m))}, IsClopen D →
      Cech.HasDegrees 3 D (Multiset.replicate k 0) → Nat.card D = k ∧
        ∀ x ∈ D, finrank ℝ (TauCeti.fixedTangentSubspace ((𝓡 n).prod (𝓡 m)) G (x : SS n m)) =
          0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : ContinuousSMul G (SS n m) :=
    ContMDiffSMul.continuousSMul («I» := J) (I' := (𝓡 n).prod (𝓡 m)) ∞
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro D hD hs
  rcases isEmpty_or_nonempty D with hE | hE
  · have h0 : k = 0 := by
      by_contra h
      have h1 : (Multiset.replicate k 0 : Multiset ℕ) ≠ 0 := fun h' ↦ h (by
        simpa using congrArg Multiset.card h')
      exact not_isEmpty_iff.2 (hs.nonempty h1) hE
    exact ⟨by rw [Nat.card_of_isEmpty, h0], fun x hx ↦ (hE.false ⟨x, hx⟩).elim⟩
  have hfd (i : ℕ) : FiniteDimensional (ZMod 3) (Cech.PairGroup (ZMod 3) D ∅ i) := (hs i).1
  by_cases hc : PreconnectedSpace D
  · obtain ⟨x, hx⟩ := id hE
    have hk : 0 ∈ Multiset.replicate k 0 := by
      refine Multiset.mem_replicate.2 ⟨fun h ↦ ?_, rfl⟩
      have h1 := Cech.one_le_rankENat_cohomology_zero (X := D) 3
      have h2 := h1.trans_eq (hs.rankENat_eq 0)
      rw [h] at h2
      simp at h2
    have hd {y : fixedPoints G (SS n m)} (hy : y ∈ D) :=
      finrank_fixedTangentSubspace_sphere_prod J h3 hn hm hD hc hs hk
        (fun i hi ↦ (Multiset.mem_replicate.1 hi).2.le) hy
    have h1 := isLocallyEuclideanAt_fixedPoints_of_contMDiffSMul ((𝓡 n).prod (𝓡 m)) J (G := G) x
    rw [hd hx] at h1
    have h2 : D ⊆ {x} := (isPreconnected_iff_preconnectedSpace.2 hc).subset_isClopen
      ⟨isClosed_singleton, isOpen_singleton_of_isLocallyEuclideanAt_zero h1⟩ ⟨x, hx, rfl⟩
    have h4 : D = {x} := h2.antisymm (singleton_subset_iff.2 hx)
    have : Subsingleton D := subsingleton_coe _ |>.2 (h4 ▸ subsingleton_singleton)
    have : Nonempty D := ⟨⟨x, hx⟩⟩
    have h5 := hs.unique (Cech.isModCohomologyDisk_of_subsingleton (p := 3) (X := D)).hasDegrees
    have h6 : k = 1 := by simpa using congrArg Multiset.card h5
    exact ⟨by rw [h6, h4, Nat.card_unique], fun y hy ↦ hd hy⟩
  · obtain ⟨A, hA, ⟨a, ha⟩, ⟨b, hb⟩⟩ : ∃ A : Set D, IsClopen A ∧ A.Nonempty ∧ Aᶜ.Nonempty := by
      by_contra! h
      refine hc (preconnectedSpace_iff_clopen.2 fun A hA ↦ ?_)
      rcases A.eq_empty_or_nonempty with h1 | h1
      · exact .inl h1
      · exact .inr (compl_empty_iff.1 (h A hA h1))
    have hsum (i : ℕ) := (Cech.finrank_eq_add_compl (k := ZMod 3) hA i).symm.trans (hs i).2
    have key {B : Set D} (hB : IsClopen B)
        (hB' : ∀ i, finrank (ZMod 3) (Cech.PairGroup (ZMod 3) B ∅ i) ≤
          (Multiset.replicate k 0).count i)
        (hlt : finrank (ZMod 3) (Cech.PairGroup (ZMod 3) B ∅ 0) < k) :
        Nat.card B = finrank (ZMod 3) (Cech.PairGroup (ZMod 3) B ∅ 0) ∧ ∀ x ∈ B,
          finrank ℝ (TauCeti.fixedTangentSubspace ((𝓡 n).prod (𝓡 m)) G (x : SS n m)) = 0 := by
      have h1 : Cech.HasDegrees 3 B (Multiset.replicate
          (finrank (ZMod 3) (Cech.PairGroup (ZMod 3) B ∅ 0)) 0) := fun i ↦ by
        refine ⟨Cech.finiteDimensional_of_isClopen hB i, ?_⟩
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · rw [Multiset.count_replicate_self]
        · have h2 := hB' i
          rw [Multiset.count_replicate, ite_eq_right_of_eq_false _ _ (by simp [hi.ne])] at h2 ⊢
          exact Nat.le_zero.1 h2
      let e := IsEmbedding.subtypeVal.homeomorphImage B
      obtain ⟨h2, h4⟩ := ih _ hlt (D := Subtype.val '' B)
        ⟨hD.1.isClosedEmbedding_subtypeVal.isClosedMap _ hB.1,
          hD.2.isOpenEmbedding_subtypeVal.isOpenMap _ hB.2⟩ (h1.of_homeomorph e)
      exact ⟨(Nat.card_congr e.toEquiv).trans h2, fun x hx ↦ h4 _ ⟨x, hx, rfl⟩⟩
    have hpos {B : Set D} (hB : IsClopen B) (hne : B.Nonempty) :
        0 < finrank (ZMod 3) (Cech.PairGroup (ZMod 3) B ∅ 0) := by
      have := hne.to_subtype
      have := Cech.finiteDimensional_of_isClopen (k := ZMod 3) hB 0
      exact_mod_cast (Cech.one_le_rankENat_cohomology_zero (X := B) 3).trans_eq
        (rankENat_eq_finrank (M := Cech.PairGroup (ZMod 3) B ∅ 0))
    have h0 := hsum 0
    rw [Multiset.count_replicate_self] at h0
    have hp1 := hpos hA ⟨a, ha⟩
    have hp2 := hpos hA.compl ⟨b, hb⟩
    obtain ⟨h1, h2⟩ := key hA (fun i ↦ (Nat.le_add_right _ _).trans_eq (hsum i)) (by omega)
    obtain ⟨h4, h5⟩ := key hA.compl (fun i ↦ (Nat.le_add_left _ _).trans_eq (hsum i)) (by omega)
    refine ⟨?_, fun x hx ↦ ?_⟩
    · have : Finite A := Nat.finite_of_card_ne_zero (by omega)
      have : Finite ↥Aᶜ := Nat.finite_of_card_ne_zero (by omega)
      classical
      rw [← Nat.card_congr (Equiv.Set.sumCompl A), Nat.card_sum, h1, h4, h0]
    · by_cases hxA : (⟨x, hx⟩ : D) ∈ A
      · exact h2 _ hxA
      · exact h5 _ hxA

include J in
/-- **Theorem VII.9.3 for products of two spheres** (G. E. Bredon, *Introduction to Compact
Transformation Groups*, p. 420, for `n = m`): if the fixed point set of a smooth action of the group
of order 3 on `Sⁿ × Sᵐ` has the mod 3 cohomology of `point + S^q`, then `n = m` and `q = n - 1`, and
`n` is 1, 3 or 7. -/
theorem point_add_sphere_sphere_prod_eq (h3 : Nat.card G = 3) {q : ℕ}
    {D : Set (fixedPoints G (SS n m))} (hD : IsClopen D)
    (h1 : Cech.IsModCohomologyDisk 3 ↥Dᶜ ∅ 0) (h2 : Cech.IsModCohomologySphere 3 D q) :
    n = m ∧ ((n = 1 ∧ q = 0) ∨ (n = 3 ∧ q = 2) ∨ (n = 7 ∧ q = 6)) := by
  obtain ⟨hnm, h | h | h | ⟨-, hn, rfl⟩⟩ := point_add_sphere_sphere_prod J h3 hD h1 h2
  · exact ⟨hnm, .inl h⟩
  · exact ⟨hnm, .inr (.inl h)⟩
  · exact ⟨hnm, .inr (.inr h)⟩
  exfalso
  subst hnm
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hF : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : ContinuousSMul G (SS n n) :=
    ContMDiffSMul.continuousSMul («I» := J) (I' := (𝓡 n).prod (𝓡 n)) ∞
  obtain ⟨hc, hd⟩ := natCard_and_finrank_fixedTangentSubspace_sphere_prod J h3 (by omega)
    (by omega) 2 hD h2.hasDegrees
  obtain ⟨hc', hd'⟩ := natCard_and_finrank_fixedTangentSubspace_sphere_prod J h3 (by omega)
    (by omega) 1 hD.compl h1.hasDegrees
  have hcard : Nat.card (fixedPoints G (SS n n)) = 3 := by
    have : Finite D := Nat.finite_of_card_ne_zero (by omega)
    have : Finite ↥Dᶜ := Nat.finite_of_card_ne_zero (by omega)
    classical
    rw [← Nat.card_congr (Equiv.Set.sumCompl D), Nat.card_sum, hc, hc']
  have hT : ∀ x ∈ fixedPoints G (SS n n), ∀ v : TangentSpace ((𝓡 n).prod (𝓡 n)) x,
      (∀ g : G, (mfderiv ((𝓡 n).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) (g • · : SS n n → SS n n) x v :
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) = v) → v = 0 := by
    intro x hx v hv
    have h4 : finrank ℝ (TauCeti.fixedTangentSubspace ((𝓡 n).prod (𝓡 n)) G x) = 0 := by
      by_cases hxD : (⟨x, hx⟩ : fixedPoints G (SS n n)) ∈ D
      · exact hd _ hxD
      · exact hd' _ hxD
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
      TauCeti.fixedTangentSubspace ((𝓡 n).prod (𝓡 n)) G x
    have h5 : W = ⊥ := Submodule.finrank_eq_zero.1 h4
    have h6 : v ∈ W := (TauCeti.mem_fixedTangentSubspace_iff_of_mem_fixedPoints hx).2 hv
    exact (Submodule.mem_bot ℝ).1 (h5 ▸ h6)
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (by
      rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast (by omega : 1 < n + 1)) 0 zero_le_one)
  have e : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := Classical.arbitrary _
  have hf : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have h7 := (sphereProdFrame e e).three_pow_le_sq_card_fixedPoints h3
    (fun g ↦ ContMDiffSMul.contMDiff_const_smul (I := J) g) hT (m := n)
    (by rw [finrank_prod, finrank_euclideanSpace_fin, two_mul]) (by rw [hcard]; decide)
  rw [hcard] at h7
  have h8 : 3 ^ 3 ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  omega

end TopComb
