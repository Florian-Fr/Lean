module

public import TopComb.Cech.PuncturedManifold
public import TopComb.Cech.TripleExcision

/-!
# Excision of an acyclic pair, and complements of balls in every positive dimension

Two facts of Čech cohomology for the proof of Theorem V.2.1(c) of G. E. Bredon, *Introduction to
Compact Transformation Groups* (Academic Press, 1972), p. 230.

## Main results

* `TopComb.Cech.isAcyclic_compl_ball_of_ne_zero`: the complement of an open ball in a compact
  manifold which is an integral Čech cohomology `n`-sphere, `n ≥ 1`, is acyclic. In the sequence of
  the pair `(X, C)` the map `Ȟⁿ(X, C) → Ȟⁿ(X)` is onto, hence bijective, so all connecting maps
  vanish; this includes the case `n = 1`, which `TopComb.Cech.isAcyclic_compl_ball` leaves out.
* `TopComb.Cech.bijective_restrictMap_union`: if `C` and `B ∩ C` are acyclic, the map
  `Ȟⁱ(X, B ∪ C; ℤ) → Ȟⁱ(X, B; ℤ)` is bijective in every degree.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Limits Metric Topology

namespace TopComb.Cech

universe u

attribute [local instance 2000] ModuleCat.instLinear

section Ball

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X] [SecondCountableTopology X]
  {n : ℕ}

/-- **Acyclicity from the relative cohomology** (Bredon, *Introduction to Compact Transformation
Groups*, the proof of Theorem V.2.1, p. 230): let `X` be a compact Hausdorff, second countable
space that is locally Euclidean of dimension `n ≥ 1` and an integral Čech cohomology `n`-sphere,
and `C ≠ X` a nonempty closed set with `Ȟⁱ(X, C; ℤ) ≅ ℤ` for `i = n` and `Ȟⁱ(X, C; ℤ) = 0`
otherwise. Then `C` is acyclic. -/
theorem isAcyclic_of_cohomology_rel_of_ne_zero (hX : IsLocallyEuclidean n X) (hn0 : n ≠ 0)
    (hS : IsIntCohomologySphere X n) {C : Set X} (hC : IsClosed C) (hCu : C ≠ univ)
    (hCne : C.Nonempty)
    (hrel : ∀ i, Nonempty (cohomology PUnit.{1} X C intCoeff.{u} i ≃ₗ[ℤ]
      (Fin (if i = n then 1 else 0) → ℤ))) :
    IsAcyclic C := by
  have := hS.preconnectedSpace hn0
  have hsub : ∀ i, i ≠ n → Subsingleton (cohomology PUnit.{1} X C intCoeff.{u} i) := fun i hi => by
    obtain ⟨e⟩ := hrel i
    have : Subsingleton (Fin (if i = n then 1 else 0) → ℤ) := by
      rw [ite_eq_right hi]
      infer_instance
    exact e.toEquiv.subsingleton
  -- the maps of the sequence of the pair
  set j := fun i => (cohomologyMapOfSubset PUnit.{1} .rel (empty_subset C) intCoeff.{u} i).hom
  set res := fun i => (cohomologyRestriction C intCoeff.{u} i).hom
  set δ := fun i => (closedConnecting C intCoeff.{u} i hC).hom
  have ex₁ : ∀ i, Function.Exact (j i) (res i) := fun i => exact_closedPair₁ C intCoeff.{u} i hC
  have ex₂ : ∀ i, Function.Exact (res i) (δ i) := fun i => exact_closedPair₂ C intCoeff.{u} i hC
  have ex₃ : ∀ i, Function.Exact (δ i) (j (i + 1)) := fun i =>
    exact_closedPair₃ C intCoeff.{u} i hC
  have hres0 : ∀ c, res n c = 0 := fun c => by
    change (cohomologyRestriction C intCoeff.{u} n).hom c = 0
    rw [cohomologyRestriction_eq_zero_of_ne_univ intCoeff.{u} hX hC hCu]
    rfl
  -- `Ȟⁿ(X, C) → Ȟⁿ(X)` is bijective
  have hjn : Function.Injective (j n) := by
    obtain ⟨eA⟩ := hrel n
    obtain ⟨eB⟩ := hS n
    rw [ite_eq_left rfl] at eA
    rw [ite_eq_right hn0, ite_eq_left rfl, zero_add] at eB
    refine injective_of_surjective_of_linearEquiv eA eB _ fun y => ?_
    obtain ⟨x, hx⟩ := ((ex₁ n) y).1 (hres0 y)
    exact ⟨x, hx⟩
  -- the connecting maps vanish
  have hδ0 : ∀ i c, δ i c = 0 := fun i c => by
    by_cases hin : i + 1 = n
    · subst hin
      refine hjn ?_
      rw [map_zero]
      exact ((ex₃ i) _).2 ⟨c, rfl⟩
    · have := hsub (i + 1) hin
      exact Subsingleton.elim _ _
  -- the positive degrees of `C`
  have hpos : ∀ i, Subsingleton (cohomology PUnit.{1} C ∅ intCoeff.{u} (i + 1)) := fun i => by
    refine ⟨fun c c' => ?_⟩
    suffices h : ∀ c : cohomology PUnit.{1} C ∅ intCoeff.{u} (i + 1), c = 0 by rw [h c, h c']
    intro c
    obtain ⟨m, rfl⟩ := ((ex₂ (i + 1)) c).1 (hδ0 (i + 1) c)
    by_cases hin : i + 1 = n
    · subst hin
      exact hres0 m
    · have := hS.subsingleton (Nat.succ_ne_zero i) hin
      rw [Subsingleton.elim m 0, map_zero]
  refine ⟨hCne.to_subtype, fun i => ?_⟩
  rcases i with _ | m
  · -- degree `0`: the restriction `Ȟ⁰(X) → Ȟ⁰(C)` is bijective
    have hb : Function.Bijective (res 0) := by
      constructor
      · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro c hc
        obtain ⟨x, rfl⟩ := ((ex₁ 0) c).1 hc
        have := hsub 0 (Ne.symm hn0)
        rw [Subsingleton.elim x 0, map_zero]
      · intro c
        exact ((ex₂ 0) c).1 (hδ0 0 c)
    have : Nonempty X := ⟨hCne.some⟩
    have hX0 := isIso_pointCohomologyMap_zero (hS.zeroEquiv hn0)
    have hcomp : pointCohomologyMap X intCoeff.{u} 0 ≫ cohomologyRestriction C intCoeff.{u} 0 =
        pointCohomologyMap C intCoeff.{u} 0 :=
      (cohomologyMap_comp (G := PUnit.{1}) (k := .rel) (M := intCoeff.{u}) (n := 0)
        (f := (Subtype.val : C → X)) (g := fun _ : X => PUnit.unit.{u + 1})
        continuous_subtype_val (fun _ _ => rfl) continuous_const (fun _ _ => rfl)
        continuous_const (fun _ _ => rfl) (empty_subset _) (empty_subset _)
        (empty_subset _)).symm
    have : IsIso (cohomologyRestriction C intCoeff.{u} 0) :=
      (ConcreteCategory.isIso_iff_bijective _).2 hb
    rw [← hcomp]
    infer_instance
  · have := hpos m
    exact isIso_of_source_target_iso_zero _ (isZero_cohomology_point intCoeff.{u} m).isoZero
      (ModuleCat.isZero_of_subsingleton _).isoZero

/-- **The complement of a ball is acyclic** (Bredon, *Introduction to Compact Transformation
Groups*, the proof of Theorem V.2.1, p. 230): let `X` be a compact Hausdorff, second countable
space that is locally Euclidean of dimension `n ≥ 1` and an integral Čech cohomology `n`-sphere,
and `φ : ℝⁿ → X` an open embedding. Then the complement of `φ(B(0, 1))` is acyclic. -/
theorem isAcyclic_compl_ball_of_ne_zero (hX : IsLocallyEuclidean n X) (hn0 : n ≠ 0)
    (hS : IsIntCohomologySphere X n) {φ : EuclideanLift.{u} n → X} (hφ : IsOpenEmbedding φ) :
    IsAcyclic ((φ '' ball 0 1)ᶜ : Set X) := by
  set C : Set X := (φ '' ball 0 1)ᶜ
  have hC : IsClosed C :=
    (hφ.isOpenMap (ball (0 : EuclideanLift.{u} n) 1) isOpen_ball).isClosed_compl
  -- the closed embedding of the unit disk
  set ι : UnitDisk (EuclideanLift.{u} n) → X := fun v => φ v
  have hι : IsClosedEmbedding ι :=
    (hφ.continuous.comp continuous_subtype_val).isClosedEmbedding
      (hφ.injective.comp Subtype.val_injective)
  have hcov : range ι ∪ C = univ := by
    refine eq_univ_of_forall fun y => ?_
    by_cases hy : y ∈ C
    · exact Or.inr hy
    · simp only [C, mem_compl_iff, not_not] at hy
      obtain ⟨v, hv, rfl⟩ := hy
      exact Or.inl ⟨⟨v, ball_subset_closedBall hv⟩, rfl⟩
  have hpre : ι ⁻¹' C = unitDiskBoundary (EuclideanLift.{u} n) := by
    ext v
    simp only [C, ι, mem_preimage, mem_compl_iff, mem_image, hφ.injective.eq_iff,
      exists_eq_right, mem_ball_zero_iff, not_lt, unitDiskBoundary, mem_ofPred_eq]
    exact ⟨fun h => le_antisymm (norm_le_one_of_unitDisk v) h, fun h => h.ge⟩
  have hb : ∀ i, Function.Bijective (cohomologyMap .rel intCoeff.{u} i hι.continuous
      (punit_equivariant ι) hpre.ge).hom := fun i =>
    bijective_cohomologyMap_of_isClosedEmbedding intCoeff.{u} i hι hC hcov hpre
  have hV : Module.finrank ℝ (EuclideanLift.{u} n) = n := finrank_euclideanLift n
  have hrel : ∀ i, Nonempty (cohomology PUnit.{1} X C intCoeff.{u} i ≃ₗ[ℤ]
      (Fin (if i = n then 1 else 0) → ℤ)) := fun i => by
    let e₁ : cohomology PUnit.{1} X C intCoeff.{u} i ≃ₗ[ℤ] cohomology PUnit.{1}
        (UnitDisk (EuclideanLift.{u} n)) (unitDiskBoundary (EuclideanLift.{u} n)) intCoeff.{u} i :=
      LinearEquiv.ofBijective _ (hb i)
    refine ⟨e₁.trans (?_ : _ ≃ₗ[ℤ] (Fin (if i = n then 1 else 0) → ℤ))⟩
    by_cases hi : i = n
    · subst hi
      rw [ite_eq_left rfl]
      exact ((unitDiskTopEquiv intCoeff.{u} i (EuclideanLift.{u} i) hV).trans
        ULift.moduleEquiv).trans (LinearEquiv.funUnique (Fin 1) ℤ ℤ).symm
    · rw [ite_eq_right hi]
      have := subsingleton_cohomology_unitDisk intCoeff.{u} (EuclideanLift.{u} n) hV hi
      exact LinearEquiv.ofSubsingleton _ _
  obtain ⟨w, hw⟩ : ∃ w : EuclideanLift.{u} n, ‖w‖ = 2 := by
    have : Nontrivial (EuclideanLift.{u} n) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hV]; omega)
    obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanLift.{u} n)
    exact ⟨(2 / ‖v‖) • v, by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _
        (norm_ne_zero_iff.2 hv)]⟩
  have hwC : φ w ∈ C := by
    simp only [C, mem_compl_iff, mem_image, hφ.injective.eq_iff, exists_eq_right,
      mem_ball_zero_iff, hw]
    norm_num
  have hCu : C ≠ univ := fun h => by
    have : φ 0 ∈ C := h ▸ mem_univ _
    exact this ⟨0, mem_ball_self one_pos, rfl⟩
  exact isAcyclic_of_cohomology_rel_of_ne_zero hX hn0 hS hC hCu ⟨_, hwC⟩ hrel

end Ball

section Union

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]

omit [T2Space X] [CompactSpace X] in
/-- **The restriction between acyclic spaces is bijective**: if `X` and its subset `S` are acyclic,
the restriction `Ȟⁱ(X; ℤ) → Ȟⁱ(S; ℤ)` is bijective. -/
theorem bijective_cohomologyRestriction_of_isAcyclic (hX : IsAcyclic X) {S : Set X}
    (hS : IsAcyclic S) (i : ℕ) :
    Function.Bijective (cohomologyRestriction S intCoeff.{u} i).hom := by
  have hcomp : pointCohomologyMap X intCoeff.{u} i ≫ cohomologyRestriction S intCoeff.{u} i =
      pointCohomologyMap S intCoeff.{u} i :=
    (cohomologyMap_comp (G := PUnit.{1}) (k := .rel) (M := intCoeff.{u}) (n := i)
      (f := (Subtype.val : S → X)) (g := fun _ : X => PUnit.unit.{u + 1})
      continuous_subtype_val (fun _ _ => rfl) continuous_const (fun _ _ => rfl)
      continuous_const (fun _ _ => rfl) (empty_subset _) (empty_subset _) (empty_subset _)).symm
  have h₁ := hX.2 i
  have h₂ : IsIso (pointCohomologyMap X intCoeff.{u} i ≫ cohomologyRestriction S intCoeff.{u} i) :=
    hcomp ▸ hS.2 i
  exact (ConcreteCategory.isIso_iff_bijective _).1
    (IsIso.of_isIso_comp_left (pointCohomologyMap X intCoeff.{u} i) _)

omit [CompactSpace X] in
/-- **The groups of an acyclic pair vanish**: `Ȟⁱ(X, S; ℤ) = 0` if `X` and its closed subset `S` are
acyclic. -/
theorem subsingleton_cohomology_of_isAcyclic (hX : IsAcyclic X) {S : Set X} (hSc : IsClosed S)
    (hS : IsAcyclic S) (i : ℕ) : Subsingleton (cohomology PUnit.{1} X S intCoeff.{u} i) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have hr := bijective_cohomologyRestriction_of_isAcyclic hX hS
  have hx : (cohomologyMapOfSubset PUnit.{1} .rel (empty_subset S) intCoeff.{u} i).hom x = 0 := by
    apply (hr i).1
    rw [map_zero]
    exact (exact_closedPair₁ S intCoeff.{u} i hSc _).2 ⟨x, rfl⟩
  rcases i with _ | i
  · exact injective_restrictMap_zero intCoeff.{u} (empty_subset S) (hx.trans (map_zero _).symm)
  · obtain ⟨y, rfl⟩ := (exact_closedPair₃ S intCoeff.{u} i hSc x).1 hx
    exact (exact_closedPair₂ S intCoeff.{u} i hSc y).2 ((hr i).2 y)

/-- **Excision of an acyclic pair**: if `B`, `C` are closed in the compact Hausdorff space `X` and
`C` and `B ∩ C` are acyclic, then `Ȟⁱ(X, B ∪ C; ℤ) → Ȟⁱ(X, B; ℤ)` is bijective in every degree. -/
theorem bijective_restrictMap_union {B C : Set X} (hB : IsClosed B) (hC : IsClosed C)
    (hCa : IsAcyclic C) (hBC : IsAcyclic (Subtype.val ⁻¹' B : Set C)) (i : ℕ) :
    Function.Bijective (restrictMap intCoeff.{u} i (subset_union_left : B ⊆ B ∪ C)).hom := by
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC.isCompact
  -- the groups of the pair `(B ∪ C, B)` in `X` vanish
  have h0 : ∀ i, Subsingleton (cohomologyIn PUnit.{1} X (subset_union_left : B ⊆ B ∪ C)
      intCoeff.{u} i) := fun i => by
    have hb := bijective_cohomologyInMap_of_isClosedEmbedding_of_subset intCoeff.{u} i
      hC.isClosedEmbedding_subtypeVal (A := B ∪ C) hB subset_union_left
      (by rw [Subtype.range_coe]; exact subset_union_right)
      (by rw [Subtype.range_coe, union_comm]) (B' := Subtype.val ⁻¹' B) rfl
    have := subsingleton_cohomology_of_isAcyclic hCa (hB.preimage continuous_subtype_val) hBC i
    have := isIso_cohomologyToIn_univ PUnit.{1} .rel intCoeff.{u} i (Subtype.val ⁻¹' B : Set C)
    have hs : Subsingleton (cohomologyIn PUnit.{1} C
        (subset_univ (Subtype.val ⁻¹' B : Set C)) intCoeff.{u} i) :=
      (asIso (cohomologyToIn PUnit.{1} .rel (subset_univ (Subtype.val ⁻¹' B : Set C))
        intCoeff.{u} i)).toLinearEquiv.symm.toEquiv.subsingleton
    exact hb.1.subsingleton
  constructor
  · rcases i with _ | i
    · exact injective_restrictMap_zero intCoeff.{u} subset_union_left
    · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
      obtain ⟨y, rfl⟩ := (exact_connecting_cohomologyMapOfSubset PUnit.{1} .rel
        (subset_union_left : B ⊆ B ∪ C) intCoeff.{u} i x).1 hx
      have := h0 i
      rw [Subsingleton.elim y 0, map_zero]
  · intro x
    have := h0 i
    exact (exact_cohomologyMapOfSubset_cohomologyToIn PUnit.{1} .rel
      (subset_union_left : B ⊆ B ∪ C) intCoeff.{u} i x).1 (Subsingleton.elim _ _)

end Union

end TopComb.Cech
