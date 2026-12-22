module

public import TopComb.Cech.SphereHalves
public import TopComb.Cech.TopDegreeBalls
public import TopComb.Cech.Homotopy

/-!
# Punctured cohomology-sphere manifolds are acyclic

A step of the proof of Theorem V.2.1 of G. E. Bredon, *Introduction to Compact Transformation
Groups* (Academic Press, 1972), p. 230, where Theorem IV.7.2 is applied to `M − {x}`. Let `X` be
a compact Hausdorff, second countable space that is locally Euclidean of dimension `n ≥ 2` and an
integral Čech cohomology `n`-sphere. Then `X − {x}` is acyclic over the integers for every point
`x` (`Cech.isAcyclic_compl_singleton`).

* `Cech.radialPush`: the maps `v ↦ (1 + t max(0, ‖v‖⁻¹ − 1)) v` of a normed space, which push
  the punctured unit ball onto the unit sphere and fix the complement of the unit ball;
* `Cech.isAcyclic_of_cohomology_rel`: a closed set `C ≠ X` with `Ȟⁱ(X, C; ℤ) ≅ ℤ` for `i = n`
  and `0` otherwise is acyclic. In the exact sequence of the pair `(X, C)` the map
  `Ȟⁿ(X; ℤ) → Ȟⁿ(C; ℤ)` vanishes (`Cech.cohomologyRestriction_eq_zero_of_ne_univ`), so
  `Ȟⁿ(X, C; ℤ) → Ȟⁿ(X; ℤ)` is onto, hence bijective (both are `ℤ`), and the remaining groups of
  `C` vanish;
* `Cech.isAcyclic_compl_ball`: the complement `C` of the image of the open unit ball under an
  open embedding `φ : ℝⁿ → X` is acyclic, since `Ȟⁱ(X, C) ≅ Ȟⁱ(Dⁿ, Sⁿ⁻¹)` by closed excision;
* `Cech.isAcyclic_compl_singleton`: `X − {φ(0)}` deforms onto `C` by the radial push, and Čech
  cohomology is homotopy invariant on the paracompact space `X − {φ(0)}`.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Limits Metric Topology

namespace TopComb.Cech

universe u

attribute [local instance 2000] ModuleCat.instLinear

/-! ### The radial push -/

section Push

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The radial push** `v ↦ (1 + t max(0, ‖v‖⁻¹ − 1)) v`: for `t = 1` it sends `v ≠ 0` to
`max(1, ‖v‖⁻¹) v`, on the unit sphere if `‖v‖ ≤ 1`; it fixes every `v` with `‖v‖ ≥ 1`. -/
def radialPush (t : ℝ) (v : V) : V :=
  (1 + t * max 0 (‖v‖⁻¹ - 1)) • v

theorem radialPush_zero_left (v : V) : radialPush 0 v = v := by
  simp [radialPush]

theorem radialPush_of_one_le_norm (t : ℝ) {v : V} (hv : 1 ≤ ‖v‖) : radialPush t v = v := by
  have h : ‖v‖⁻¹ - 1 ≤ 0 := by
    have := inv_le_one_of_one_le₀ hv
    linarith
  simp [radialPush, max_eq_left h]

omit [NormedSpace ℝ V] in
theorem one_le_radialPush_coeff {t : ℝ} (ht : 0 ≤ t) (v : V) :
    1 ≤ 1 + t * max 0 (‖v‖⁻¹ - 1) := by
  have := mul_nonneg ht (le_max_left 0 (‖v‖⁻¹ - 1))
  linarith

theorem radialPush_ne_zero {t : ℝ} (ht : 0 ≤ t) {v : V} (hv : v ≠ 0) : radialPush t v ≠ 0 :=
  smul_ne_zero (by linarith [one_le_radialPush_coeff ht v]) hv

theorem one_le_norm_radialPush_one {v : V} (hv : v ≠ 0) : 1 ≤ ‖radialPush 1 v‖ := by
  have hs : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hc := one_le_radialPush_coeff zero_le_one v
  rw [radialPush, norm_smul, Real.norm_of_nonneg (by linarith), one_mul]
  calc (1 : ℝ) = (1 + (‖v‖⁻¹ - 1)) * ‖v‖ := by field_simp; ring
    _ ≤ (1 + max 0 (‖v‖⁻¹ - 1)) * ‖v‖ := by gcongr; exact le_max_right _ _

theorem continuousOn_radialPush :
    ContinuousOn (fun p : ℝ × V => radialPush p.1 p.2) {p | p.2 ≠ 0} := by
  refine ContinuousOn.smul (continuousOn_const.add (continuous_fst.continuousOn.mul
    (continuousOn_const.sup ((ContinuousOn.inv₀ (continuous_norm.comp
      continuous_snd).continuousOn fun p hp => norm_ne_zero_iff.2 hp).sub continuousOn_const))))
    continuous_snd.continuousOn

end Push

/-! ### Acyclicity from the relative cohomology -/

section Relative

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X] [SecondCountableTopology X]
  {n : ℕ}

/-- A surjective linear map between two modules isomorphic to `ℤ¹` is injective. -/
theorem injective_of_surjective_of_linearEquiv {A B : Type*} [AddCommGroup A] [Module ℤ A]
    [AddCommGroup B] [Module ℤ B] (eA : A ≃ₗ[ℤ] (Fin 1 → ℤ)) (eB : B ≃ₗ[ℤ] (Fin 1 → ℤ))
    (f : A →ₗ[ℤ] B) (hf : Function.Surjective f) : Function.Injective f := by
  set g : (Fin 1 → ℤ) →ₗ[ℤ] (Fin 1 → ℤ) := eB.toLinearMap ∘ₗ f ∘ₗ eA.symm.toLinearMap
  have hg : Function.Surjective g := eB.surjective.comp (hf.comp eA.symm.surjective)
  have hgi := OrzechProperty.injective_of_surjective_endomorphism g hg
  intro a b hab
  have : g (eA a) = g (eA b) := by
    simp only [g, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, hab]
  exact eA.injective (hgi this)

/-- **Acyclicity from the relative cohomology** (Bredon, *Introduction to Compact Transformation
Groups*, the proof of Theorem V.2.1, p. 230): let `X` be a compact Hausdorff, second countable
space that is locally Euclidean of dimension `n ≥ 2` and an integral Čech cohomology `n`-sphere,
and `C ≠ X` a nonempty closed set with `Ȟⁱ(X, C; ℤ) ≅ ℤ` for `i = n` and `Ȟⁱ(X, C; ℤ) = 0`
otherwise. Then `C` is acyclic. -/
theorem isAcyclic_of_cohomology_rel (hX : IsLocallyEuclidean n X) (hn : 2 ≤ n)
    (hS : IsIntCohomologySphere X n) {C : Set X} (hC : IsClosed C) (hCu : C ≠ univ)
    (hCne : C.Nonempty)
    (hrel : ∀ i, Nonempty (cohomology PUnit.{1} X C intCoeff.{u} i ≃ₗ[ℤ]
      (Fin (if i = n then 1 else 0) → ℤ))) :
    IsAcyclic C := by
  have hn0 : n ≠ 0 := by omega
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
  -- the positive degrees of `C`
  have hpos : ∀ i, Subsingleton (cohomology PUnit.{1} C ∅ intCoeff.{u} (i + 1)) := fun i => by
    refine ⟨fun c c' => ?_⟩
    suffices h : ∀ c : cohomology PUnit.{1} C ∅ intCoeff.{u} (i + 1), c = 0 by rw [h c, h c']
    intro c
    have hδ : δ (i + 1) c = 0 := by
      by_cases hin : i + 1 + 1 = n
      · subst hin
        refine hjn ?_
        rw [map_zero]
        exact ((ex₃ (i + 1)) _).2 ⟨c, rfl⟩
      · have := hsub (i + 1 + 1) hin
        exact Subsingleton.elim _ _
    obtain ⟨m, rfl⟩ := ((ex₂ (i + 1)) c).1 hδ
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
        have := hsub (0 + 1) (by omega)
        exact ((ex₂ 0) c).1 (Subsingleton.elim _ _)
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

end Relative

/-! ### The complement of a ball -/

section Ball

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X] [SecondCountableTopology X]
  {n : ℕ}

/-- **The complement of a ball is acyclic** (Bredon, *Introduction to Compact Transformation
Groups*, the proof of Theorem V.2.1, p. 230): let `X` be a compact Hausdorff, second countable
space that is locally Euclidean of dimension `n ≥ 2` and an integral Čech cohomology `n`-sphere,
and `φ : ℝⁿ → X` an open embedding. Then the complement of `φ(B(0, 1))` is acyclic. -/
theorem isAcyclic_compl_ball (hX : IsLocallyEuclidean n X) (hn : 2 ≤ n)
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
  have hn1 : 1 ≤ n := by omega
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
  exact isAcyclic_of_cohomology_rel hX hn hS hC hCu ⟨_, hwC⟩ hrel

end Ball

/-! ### The punctured sphere -/

section Punctured

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Acyclicity along a cohomology isomorphism**: if `f : X → Y` induces isomorphisms in integral
Čech cohomology, `X` is acyclic and `Y` is nonempty, then `Y` is acyclic. -/
theorem IsAcyclic.of_isIso_cohomologyMap (hX : IsAcyclic X) [Nonempty Y] {f : X → Y}
    (hf : Continuous f)
    (hiso : ∀ i, IsIso (cohomologyMap (G := PUnit.{1}) .rel intCoeff.{u} i hf (fun _ _ => rfl)
      (empty_subset (f ⁻¹' ∅)))) :
    IsAcyclic Y := by
  refine ⟨‹_›, fun i => ?_⟩
  have hcomp : pointCohomologyMap Y intCoeff.{u} i ≫ cohomologyMap (G := PUnit.{1}) .rel
      intCoeff.{u} i hf (fun _ _ => rfl) (empty_subset (f ⁻¹' ∅)) =
        pointCohomologyMap X intCoeff.{u} i :=
    (cohomologyMap_comp (G := PUnit.{1}) (k := .rel) (M := intCoeff.{u}) (n := i)
      (g := fun _ : Y => PUnit.unit.{u + 1}) hf (fun _ _ => rfl) continuous_const
      (fun _ _ => rfl) continuous_const (fun _ _ => rfl) (empty_subset _) (empty_subset _)
      (empty_subset _)).symm
  have := hX.2 i
  have := hiso i
  have : IsIso (pointCohomologyMap Y intCoeff.{u} i ≫ cohomologyMap (G := PUnit.{1}) .rel
      intCoeff.{u} i hf (fun _ _ => rfl) (empty_subset (f ⁻¹' ∅))) := by
    rw [hcomp]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (cohomologyMap (G := PUnit.{1}) .rel intCoeff.{u} i hf
    (fun _ _ => rfl) (empty_subset (f ⁻¹' ∅)))

/-- **Acyclicity is invariant under homeomorphisms.** -/
theorem IsAcyclic.of_homeomorph (hX : IsAcyclic X) (e : X ≃ₜ Y) : IsAcyclic Y := by
  have : Nonempty Y := ⟨e hX.1.some⟩
  refine hX.of_isIso_cohomologyMap e.continuous fun i => ?_
  exact (cohomologyIsoOfHomeomorph .rel intCoeff.{u} i e preimage_empty).isIso_hom

/-- **The radial push in `X`** along an open embedding `φ : V → X`: `φ(v) ↦ φ(radialPush t v)`
on the range of `φ`, the identity elsewhere. -/
def pushAlong {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {φ : V → X}
    (hφ : IsOpenEmbedding φ) (t : ℝ) (y : X) : X :=
  open Classical in
  if hy : y ∈ range φ then φ (radialPush t ((hφ.isEmbedding.toHomeomorph).symm ⟨y, hy⟩)) else y

section PushAlong

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {φ : V → X}
  (hφ : IsOpenEmbedding φ)

theorem pushAlong_apply (t : ℝ) (v : V) : pushAlong hφ t (φ v) = φ (radialPush t v) := by
  rw [pushAlong, dite_eq_left (mem_range_self v)]
  congr 2
  exact (hφ.isEmbedding.toHomeomorph).symm_apply_eq.2 rfl

theorem pushAlong_of_notMem (t : ℝ) {y : X} (hy : y ∉ range φ) : pushAlong hφ t y = y := by
  rw [pushAlong, dite_eq_right hy]

end PushAlong

variable [T2Space X] [CompactSpace X] [SecondCountableTopology X] {n : ℕ}

/-- **The punctured sphere is acyclic** (Bredon, *Introduction to Compact Transformation Groups*,
the proof of Theorem V.2.1, p. 230): let `X` be a compact Hausdorff, second countable space that
is locally Euclidean of dimension `n ≥ 2` and an integral Čech cohomology `n`-sphere. Then
`X − {x}` is acyclic for every `x ∈ X`. -/
theorem isAcyclic_compl_singleton (hX : IsLocallyEuclidean n X) (hn : 2 ≤ n)
    (hS : IsIntCohomologySphere X n) (x : X) : IsAcyclic ({x}ᶜ : Set X) := by
  set V := EuclideanLift.{u} n
  -- an open embedding `φ : ℝⁿ → X` with `φ(0) = x`
  obtain ⟨U, hU, hxU⟩ := hX x
  obtain ⟨ψ⟩ := hU.nonempty_homeomorph
  set φ : V → X := fun v => (ψ.symm (v + ψ ⟨x, hxU⟩) : X)
  have hφ : IsOpenEmbedding φ :=
    hU.isOpen.isOpenEmbedding_subtypeVal.comp
      (ψ.symm.isOpenEmbedding.comp (Homeomorph.addRight (ψ ⟨x, hxU⟩)).isOpenEmbedding)
  have hφ0 : φ 0 = x := by simp [φ]
  set C : Set X := (φ '' ball 0 1)ᶜ
  have hCac : IsAcyclic C := isAcyclic_compl_ball hX hn hS hφ
  -- paracompactness of `X − {x}`
  obtain ⟨hXm, -⟩ := metrizableSpace_of_compactSpace_of_forall_isLocallyEuclideanAt
    (X := X) fun y => by
      obtain ⟨W, hW, hyW⟩ := hX y
      obtain ⟨φ', hφ', hr⟩ := hW.exists_isOpenEmbedding
      exact ⟨n, φ', hφ', hr ▸ hyW⟩
  have : ParacompactSpace ({x}ᶜ : Set X) := by
    let := TopologicalSpace.metrizableSpaceMetric X
    infer_instance
  -- the deformation
  set Ω := ({x}ᶜ : Set X)
  have hxC : x ∉ C := fun h => h ⟨0, mem_ball_self one_pos, hφ0⟩
  have hpush : ∀ {t : ℝ}, 0 ≤ t → ∀ y : X, y ≠ x → pushAlong hφ t y ≠ x := by
    intro t ht y hy
    by_cases hyr : y ∈ range φ
    · obtain ⟨v, rfl⟩ := hyr
      rw [pushAlong_apply, ← hφ0, hφ.injective.ne_iff]
      exact radialPush_ne_zero ht fun h => hy (by rw [h, hφ0])
    · rwa [pushAlong_of_notMem hφ t hyr]
  have hpushC : ∀ y : X, y ≠ x → pushAlong hφ 1 y ∈ C := by
    intro y hy
    by_cases hyr : y ∈ range φ
    · obtain ⟨v, rfl⟩ := hyr
      rw [pushAlong_apply]
      rintro ⟨w, hw, hwv⟩
      rw [hφ.injective.eq_iff] at hwv
      rw [mem_ball_zero_iff, hwv] at hw
      exact (one_le_norm_radialPush_one fun h => hy (by rw [h, hφ0])).not_gt hw
    · rw [pushAlong_of_notMem hφ 1 hyr]
      rintro ⟨w, -, rfl⟩
      exact hyr ⟨w, rfl⟩
  have hfixC : ∀ (t : ℝ) (y : X), y ∈ C → pushAlong hφ t y = y := by
    intro t y hy
    by_cases hyr : y ∈ range φ
    · obtain ⟨v, rfl⟩ := hyr
      rw [pushAlong_apply, radialPush_of_one_le_norm]
      by_contra hv
      exact hy ⟨v, mem_ball_zero_iff.2 (not_le.1 hv), rfl⟩
    · exact pushAlong_of_notMem hφ t hyr
  have hcont : ContinuousOn (fun p : ℝ × X => pushAlong hφ p.1 p.2) {p | p.2 ≠ x} := by
    intro p hp
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hpr : p.2 ∈ range φ
    · -- inside the range of `φ`
      set e := hφ.isEmbedding.toHomeomorph
      have hopen : IsOpen (Prod.snd ⁻¹' range φ : Set (ℝ × X)) :=
        hφ.isOpen_range.preimage continuous_snd
      set g : ℝ × X → X := fun q => φ (radialPush q.1 (Function.invFun φ q.2))
      have hinv : ∀ y ∈ range φ, φ (Function.invFun φ y) = y := fun y hy =>
        Function.invFun_eq hy
      have hinv' : ∀ v, Function.invFun φ (φ v) = v := Function.leftInverse_invFun hφ.injective
      have heq : (fun q : ℝ × X => pushAlong hφ q.1 q.2) =ᶠ[𝓝 p] g := by
        filter_upwards [hopen.mem_nhds hpr] with q hq
        obtain ⟨v, hv⟩ := hq
        simp only [g, ← hv, pushAlong_apply, hinv']
      refine (continuousAt_congr heq).2 ?_
      obtain ⟨v, hv⟩ := hpr
      have hv0 : v ≠ 0 := fun h => hp (by rw [← hv, h, hφ0])
      have hinvc : ContinuousAt (Function.invFun φ) p.2 := by
        have hc : ContinuousOn (Function.invFun φ) (range φ) := by
          rw [continuousOn_iff_continuous_domRestrict]
          have : (range φ).domRestrict (Function.invFun φ) = e.symm := by
            funext y
            apply hφ.injective
            rw [domRestrict_apply, hinv _ y.2]
            exact congrArg Subtype.val (e.apply_symm_apply y).symm
          rw [this]
          exact e.symm.continuous
        exact hc.continuousAt (hφ.isOpen_range.mem_nhds ⟨v, hv⟩)
      refine hφ.continuous.continuousAt.comp (f := fun q : ℝ × X =>
        radialPush q.1 (Function.invFun φ q.2)) ?_
      have h1 : ContinuousAt (fun q : ℝ × X => (q.1, Function.invFun φ q.2)) p :=
        continuousAt_fst.prodMk (hinvc.comp continuousAt_snd)
      have h2 : ContinuousAt (fun q : ℝ × V => radialPush q.1 q.2)
          (p.1, Function.invFun φ p.2) := by
        refine continuousOn_radialPush.continuousAt ?_
        refine (isOpen_ne.preimage continuous_snd).mem_nhds ?_
        change Function.invFun φ p.2 ≠ 0
        rw [← hv, hinv']
        exact hv0
      exact ContinuousAt.comp (x := p) (g := fun q : ℝ × V => radialPush q.1 q.2)
        (f := fun q : ℝ × X => (q.1, Function.invFun φ q.2)) h2 h1
    · -- outside the range of `φ`
      have hK : IsClosed (φ '' closedBall 0 1) :=
        ((isCompact_closedBall 0 1).image hφ.continuous).isClosed
      have hpK : p.2 ∉ φ '' closedBall 0 1 := fun ⟨w, _, hw⟩ => hpr ⟨w, hw⟩
      have heq : (fun q : ℝ × X => pushAlong hφ q.1 q.2) =ᶠ[𝓝 p] Prod.snd := by
        filter_upwards [(hK.isOpen_compl.preimage continuous_snd).mem_nhds hpK] with q hq
        refine hfixC q.1 q.2 fun ⟨w, hw, hwq⟩ => hq ⟨w, ball_subset_closedBall hw, hwq⟩
      exact (continuousAt_congr heq).2 continuousAt_snd
  -- the retraction and the homotopy on `Ω`
  set Z : Set Ω := Subtype.val ⁻¹' C
  have hcI : ∀ f : ℝ → ℝ, Continuous f → Continuous fun q : unitInterval × Ω =>
      pushAlong hφ (f q.1) (q.2 : X) := fun f hf =>
    hcont.comp_continuous ((hf.comp (continuous_subtype_val.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp continuous_snd)) fun q => q.2.2
  let r : C(Ω, Z) := ⟨fun ω => ⟨⟨pushAlong hφ 1 ω, hpush zero_le_one ω ω.2⟩,
      hpushC ω ω.2⟩, by
    have := (hcI (fun _ => 1) continuous_const).comp (continuous_const.prodMk continuous_id
      (f := fun _ : Ω => (0 : unitInterval)))
    exact (this.subtype_mk _).subtype_mk _⟩
  have hr : ∀ z : Z, r z = z := fun z =>
    Subtype.ext (Subtype.ext (hfixC 1 z z.2))
  let F : ((⟨Subtype.val, continuous_subtype_val⟩ : C(Z, Ω)).comp r).Homotopy
      (ContinuousMap.id Ω) :=
    { toFun := fun q => ⟨pushAlong hφ (1 - (q.1 : ℝ)) q.2,
        hpush (sub_nonneg.2 q.1.2.2) q.2 q.2.2⟩
      continuous_toFun := (hcI (fun s => 1 - s) (continuous_const.sub continuous_id)).subtype_mk _
      map_zero_left := fun ω => by simp [r]
      map_one_left := fun ω => Subtype.ext (by
        change pushAlong hφ (1 - ((1 : unitInterval) : ℝ)) ω = ω
        rw [Set.Icc.coe_one, sub_self]
        by_cases hω : (ω : X) ∈ range φ
        · obtain ⟨v, hv⟩ := hω
          rw [← hv, pushAlong_apply, radialPush_zero_left]
        · exact pushAlong_of_notMem hφ 0 hω) }
  have hiso := fun i => isIso_cohomologyMap_of_deformationRetract (A := (∅ : Set Ω)) .rel
    intCoeff.{u} i r hr F (fun _ h => h.elim) fun _ _ h => h.elim
  -- `Z ≃ₜ C`
  let e : C ≃ₜ Z :=
    { toFun := fun c => ⟨⟨c, fun h => hxC (h ▸ c.2)⟩, c.2⟩
      invFun := fun z => ⟨z, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  have hZ : IsAcyclic Z := hCac.of_homeomorph e
  have : Nonempty Ω := ⟨(hZ.1.some : Ω)⟩
  exact hZ.of_isIso_cohomologyMap continuous_subtype_val hiso

end Punctured

end TopComb.Cech
