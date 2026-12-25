module

public import TopComb.Cech.OrientationCovering
public import TopComb.Cech.OrientationSubspace
public import TopComb.Cech.PuncturedManifold
public import TopComb.TransformationGroups.BrieskornQuotients.VarietyCohomology
public import TopComb.TransformationGroups.BrieskornRoundSphere

/-!
# The complement of an open tube of a circle in a cohomology sphere

Let `W` be a closed manifold of dimension `m + 1` with the integral cohomology of a sphere, and
let `U ⊆ W` be an open set homeomorphic to `S¹ × ℝᵐ`, `m ≥ 2`, `U ≠ W`. Then `W - U` is an integral
cohomology sphere of dimension `m - 1`. In the example of Bredon, *Introduction to Compact
Transformation Groups*, p. 392, `W = W_{p,q}^{4n+1}` and `U` is an open invariant tube of the fixed
circle.

* `TopComb.Cech.nonempty_cohomology_prodEuclidean`: `Ȟⁱ⁺ᵐ((X × ℝᵐ)⁺, ∞; M) ≅ Ȟⁱ(X; M)` for
  compact `X`;
* `TopComb.Cech.subsingleton_cohomology_prodEuclidean`: the groups of degree `< m` vanish;
* `TopComb.Cech.isIntCohomologySphere_compl_tube`: the theorem.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory
open scoped OnePoint

namespace TopComb.Cech

section Suspension

variable (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] {R : Type} [CommRing R]
  (M : ModuleCat.{0} R)

/-- The homeomorphism `(X × ℝᵐ⁺¹)⁺ ≅ ((X × ℝᵐ) × ℝ)⁺` in cohomology. -/
def prodEuclideanSuccIso (m i : ℕ) :
    cohomology PUnit.{1} (OnePoint ((X × EuclideanSpace ℝ (Fin m)) × ℝ)) {∞} M i ≅
      cohomology PUnit.{1} (OnePoint (X × EuclideanSpace ℝ (Fin (m + 1)))) {∞} M i :=
  cohomologyIsoOfHomeomorph .rel M i (prodEuclideanSuccHomeomorph X m).onePointCongr (by
    ext z
    induction z using OnePoint.rec with
    | infty => simp
    | coe y => simp)

/-- **Iterated suspension**: `Ȟⁱ⁺ᵐ((X × ℝᵐ)⁺, ∞; M) ≅ Ȟⁱ(X; M)` for a compact Hausdorff space
`X`. -/
theorem nonempty_cohomology_prodEuclidean (m i : ℕ) :
    Nonempty (cohomology PUnit.{1} (OnePoint (X × EuclideanSpace ℝ (Fin m))) {∞} M (i + m) ≃ₗ[R]
      cohomology PUnit.{1} X ∅ M i) := by
  induction m with
  | zero =>
    exact ⟨(cohomologyIsoOfHomeomorph .rel M i
      (Homeomorph.prodUnique X (EuclideanSpace ℝ (Fin 0))).symm.onePointCongr (by
        ext z
        induction z using OnePoint.rec with
        | infty => simp
        | coe y => simp)).toLinearEquiv.trans (compactSpaceEquiv M i)⟩
  | succ m ih =>
    obtain ⟨e⟩ := ih
    exact ⟨((prodEuclideanSuccIso X M m (i + m + 1)).symm.toLinearEquiv.trans
      (suspInftyMap M (i + m))).trans e⟩

/-- `Ȟⁱ((X × ℝᵐ)⁺, ∞; M) = 0` for `i < m` and a compact connected space `X`. -/
theorem subsingleton_cohomology_prodEuclidean [ConnectedSpace X] {m i : ℕ} (hi : i < m) :
    Subsingleton (cohomology PUnit.{1} (OnePoint (X × EuclideanSpace ℝ (Fin m))) {∞} M i) := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
    rcases i with _ | i
    · have : NoncompactSpace (X × EuclideanSpace ℝ (Fin (m + 1))) := inferInstance
      exact subsingleton_cohomology_zero_of_preconnected (singleton_nonempty _) M
    · have := ih (i := i) (by omega)
      exact ((prodEuclideanSuccIso X M m (i + 1)).symm.toLinearEquiv.trans
        (suspInftyMap M i)).toEquiv.subsingleton

end Suspension

section Tube

variable {W K : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [TopologicalSpace K] [T2Space K] [CompactSpace K] {m : ℕ}
  {j : K × EuclideanSpace ℝ (Fin m) → W} (hj : IsOpenEmbedding j)

include hj

/-- **The collapse onto a tube**: `Ȟⁱ((K × ℝᵐ)⁺, ∞; M) ≅ Ȟⁱ(W, W - U; M)` for an open set
`U ≅ K × ℝᵐ`, `U ≠ W`, of a compact Hausdorff space `W`. -/
theorem nonempty_cohomology_compl_equiv {R : Type} [CommRing R] (M : ModuleCat.{0} R)
    (hne : (range j)ᶜ.Nonempty) (i : ℕ) :
    Nonempty (cohomology PUnit.{1} (OnePoint (K × EuclideanSpace ℝ (Fin m))) {∞} M i ≃ₗ[R]
      cohomology PUnit.{1} W (range j)ᶜ M i) := by
  have hAB : openCollapse j ⁻¹' {∞} = (range j)ᶜ := by
    ext w
    by_cases hw : w ∈ range j
    · obtain ⟨a, rfl⟩ := hw
      simp [openCollapse_apply hj.injective]
    · simp [openCollapse_of_notMem hw, hw]
  refine ⟨LinearEquiv.ofBijective _ (bijective_cohomologyMap_of_relHomeomorph M i
    (continuous_openCollapse hj) (fun z => ?_) hAB ?_)⟩
  · induction z using OnePoint.rec with
    | infty => exact ⟨_, openCollapse_of_notMem hne.some_mem⟩
    | coe a => exact ⟨_, openCollapse_apply hj.injective a⟩
  · intro x hx y hy hxy
    rw [compl_compl] at hx hy
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    rw [openCollapse_apply hj.injective, openCollapse_apply hj.injective, OnePoint.coe_eq_coe]
      at hxy
    rw [hxy]

/-- **The complement of an open tube of a cohomology circle**: let `W` be a compact Hausdorff,
second countable space that is locally Euclidean of dimension `m + 1`, `m ≥ 2`, and an integral
cohomology sphere, `K` a compact connected Hausdorff space with the integral cohomology of the
circle and `U ≅ K × ℝᵐ` an open subset of `W`, `U ≠ W`. Then `W - U` is an integral cohomology
`(m - 1)`-sphere. -/
theorem isIntCohomologySphere_compl_tube [SecondCountableTopology W] [ConnectedSpace K]
    (hW : IsLocallyEuclidean (m + 1) W) (hm : 2 ≤ m) (hS : IsIntCohomologySphere W (m + 1))
    (hK : IsIntCohomologySphere K 1) (hne : (range j)ᶜ.Nonempty) :
    IsIntCohomologySphere ((range j)ᶜ : Set W) (m - 1) := by
  set T : Set W := (range j)ᶜ
  have hT : IsClosed T := hj.isOpen_range.isClosed_compl
  have := hS.preconnectedSpace (by omega)
  have hTu : T ≠ univ := by
    obtain ⟨x⟩ := (inferInstance : Nonempty K)
    exact fun h => absurd (h ▸ mem_univ (j (x, 0)) : j (x, 0) ∈ T) fun h => h ⟨_, rfl⟩
  -- the groups of `(W, T)`
  have hlow : ∀ i, i < m → Subsingleton (cohomology PUnit.{1} W T intCoeff.{0} i) := fun i hi => by
    obtain ⟨e⟩ := nonempty_cohomology_compl_equiv hj intCoeff.{0} hne i
    have := subsingleton_cohomology_prodEuclidean K intCoeff.{0} hi
    exact e.symm.toEquiv.subsingleton
  have hrel : ∀ i, Nonempty (cohomology PUnit.{1} W T intCoeff.{0} (i + m) ≃ₗ[ℤ]
      cohomology PUnit.{1} K ∅ intCoeff.{0} i) := fun i => by
    obtain ⟨e⟩ := nonempty_cohomology_compl_equiv hj intCoeff.{0} hne (i + m)
    obtain ⟨f⟩ := nonempty_cohomology_prodEuclidean K intCoeff.{0} m i
    exact ⟨e.symm.trans f⟩
  have hhigh : ∀ i, m + 1 < i → Subsingleton (cohomology PUnit.{1} W T intCoeff.{0} i) :=
    fun i hi => by
      obtain ⟨k, rfl⟩ : ∃ k, i = k + m := ⟨i - m, by omega⟩
      obtain ⟨e⟩ := hrel k
      have := hK.subsingleton (i := k) (by omega) (by omega)
      exact e.toEquiv.subsingleton
  -- the sequence of the pair
  set f := fun i => (cohomologyMapOfSubset PUnit.{1} .rel (empty_subset T) intCoeff.{0} i).hom
  set res := fun i => (cohomologyRestriction T intCoeff.{0} i).hom
  set δ := fun i => (closedConnecting T intCoeff.{0} i hT).hom
  have ex₁ : ∀ i, Function.Exact (f i) (res i) := fun i => exact_closedPair₁ T intCoeff.{0} i hT
  have ex₂ : ∀ i, Function.Exact (res i) (δ i) := fun i => exact_closedPair₂ T intCoeff.{0} i hT
  have ex₃ : ∀ i, Function.Exact (δ i) (f (i + 1)) := fun i =>
    exact_closedPair₃ T intCoeff.{0} i hT
  -- `Ȟᵐ⁺¹(W, T) → Ȟᵐ⁺¹(W)` is a surjection of infinite cyclic groups
  have hinj : Function.Injective (f (m + 1)) := by
    obtain ⟨eA⟩ := hrel 1
    obtain ⟨eA'⟩ := hK 1
    obtain ⟨eB⟩ := hS (m + 1)
    rw [ite_eq_right one_ne_zero, ite_eq_left rfl, zero_add] at eA'
    rw [ite_eq_right (Nat.succ_ne_zero m), ite_eq_left rfl, zero_add] at eB
    have eA : cohomology PUnit.{1} W T intCoeff.{0} (m + 1) ≃ₗ[ℤ] (Fin 1 → ℤ) := by
      rw [Nat.add_comm m 1]
      exact eA.trans eA'
    refine injective_of_surjective_of_linearEquiv eA eB _ fun y => ?_
    refine ((ex₁ (m + 1)) y).1 ?_
    change (cohomologyRestriction T intCoeff.{0} (m + 1)).hom y = 0
    rw [cohomologyRestriction_eq_zero_of_ne_univ intCoeff.{0} hW hT hTu]
    rfl
  refine isIntCohomologySphere_of_groups (by omega) ?_ (fun i h0 hi => ?_) ?_
  · -- degree `0`
    have := hlow 0 (by omega)
    have := hlow (0 + 1) (by omega)
    have hb : Function.Bijective (res 0) :=
      ⟨(injective_iff_map_eq_zero _).2 fun c hc => by
        obtain ⟨x, rfl⟩ := ((ex₁ 0) c).1 hc
        rw [Subsingleton.elim x 0, map_zero],
        fun c => ((ex₂ 0) c).1 (Subsingleton.elim _ _)⟩
    exact ⟨((LinearEquiv.ofBijective _ hb).symm.trans ((hS.zeroEquiv (by omega)).trans
      (LinearEquiv.funUnique (Fin 1) ℤ ℤ))).toAddEquiv⟩
  · -- the other degrees
    refine subsingleton_of_forall_eq 0 fun c => ?_
    have hδ : δ i c = 0 := by
      by_cases h1 : i = m
      · subst h1
        refine hinj ?_
        rw [map_zero]
        exact ((ex₃ i) _).2 ⟨c, rfl⟩
      · have : Subsingleton (cohomology PUnit.{1} W T intCoeff.{0} (i + 1)) := by
          rcases lt_or_ge (i + 1) m with h | h
          · exact hlow _ h
          · exact hhigh _ (by omega)
        exact Subsingleton.elim _ _
    obtain ⟨x, rfl⟩ := ((ex₂ i) c).1 hδ
    by_cases h1 : i = m + 1
    · subst h1
      change (cohomologyRestriction T intCoeff.{0} (m + 1)).hom x = 0
      rw [cohomologyRestriction_eq_zero_of_ne_univ intCoeff.{0} hW hT hTu]
      rfl
    · have := hS.subsingleton h0 h1
      rw [Subsingleton.elim x 0, map_zero]
  · -- degree `m - 1`
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have h1 := hS.subsingleton (i := k) (by omega) (by omega)
    have h2 := hS.subsingleton (i := k + 1) (by omega) (by omega)
    have hb : Function.Bijective (δ k) :=
      ⟨(injective_iff_map_eq_zero _).2 fun c hc => by
        obtain ⟨x, rfl⟩ := ((ex₂ k) c).1 hc
        rw [Subsingleton.elim x 0, map_zero],
        fun c => ((ex₃ k) c).1 (Subsingleton.elim _ _)⟩
    obtain ⟨e⟩ := hrel 0
    rw [Nat.zero_add] at e
    exact ⟨((LinearEquiv.ofBijective _ hb).trans (e.trans ((hK.zeroEquiv one_ne_zero).trans
      (LinearEquiv.funUnique (Fin 1) ℤ ℤ)))).toAddEquiv⟩

end Tube

end TopComb.Cech
