module

public import TopComb.SerrePages.SecondPage
public import TopComb.SerrePages.FibreClasses
public import TopComb.EquivariantHomotopy.Suspension.DiskPair
public import TopComb.Volovikov.Borel

/-!
# The part of a fibration over a skeleton

Let `p : E → B` be a Serre fibration and `S ⊆ B`. If the inclusion `S → B` is `n`-connected, so is
the inclusion `p⁻¹(S) → E` (`TopComb.SerrePages.isNConnected_of_range_eq_preimage`). Consequently
the restriction `Hⁿ(F_G, A_G; k) → Hⁿ((F_G, A_G)|_{B_j}; k)` to the part over the `j`-skeleton of
`BG` is bijective for `n < j` and every commutative ring `k`
(`TopComb.SerrePages.bijective_restrict_skeletonStage`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set TopCat Topology TauCeti RelCWComplex AlgebraicTopology unitInterval

namespace TopComb.SerrePages

section Fibration

variable {E B P : TopCat.{0}} {p : E ⟶ B} {S : Set B}

/-- **Disk lifting over a subset of the base.** Let `p : E → B` be a Serre fibration and `j` an
embedding with image `p⁻¹(S)`. If the inclusion `S → B` has the disk lifting property in
dimension `q`, so has `j`. -/
theorem hasDiskLifting_of_range_eq_preimage (hp : TopCat.serreFibrations p) {j : C(P, E)}
    (hj : IsEmbedding j) (hr : range j = p ⁻¹' S) {q : ℕ}
    (hS : HasDiskLifting (ContinuousMap.subtypeVal S) q) : HasDiskLifting j q := by
  refine HasDiskLifting.of_pair (IsDiskPair.cube q) fun a b hab ↦ ?_
  have hmem (x : P) : p (j x) ∈ S := (Set.ext_iff.1 hr (j x)).1 ⟨x, rfl⟩
  obtain ⟨a', ha', L, hL0, hL1, hLs⟩ := hS.exists_lift_pair (IsDiskPair.cube q)
    ⟨fun x ↦ ⟨p (j (a x)), hmem _⟩, by fun_prop⟩ (p.hom.comp b) fun x ↦ congrArg p (hab x)
  obtain ⟨H, hH, hHb⟩ := TopCat.exists_lift_openBox_of_mem_serreFibrations hp (Fin q)
    ⟨fun y ↦ b y.1.2, by fun_prop⟩ L (by
      rintro ⟨⟨t, x⟩, h⟩
      rcases mem_cylinderExtensionDomain_iff.1 h with ht | hx
      · obtain rfl : t = 0 := ht
        exact (hL0 x).symm
      · exact (hLs t ⟨x, hx⟩).symm)
  have hH₁ (x) : H (1, x) ∈ range j := by
    rw [hr, mem_preimage, show p (H (1, x)) = L (1, x) from congrFun hH (1, x), hL1]
    exact (a' x).2
  have hHs (t) (x : Cube.boundary (Fin q)) : H (t, x) = b x :=
    hHb ⟨(t, x), mem_cylinderExtensionDomain_iff.2 (Or.inr x.2)⟩
  let r : range j → P := hj.toHomeomorph.symm
  have hjr (y : range j) : j (r y) = y := congrArg Subtype.val (hj.toHomeomorph.apply_symm_apply y)
  refine ⟨⟨fun x ↦ r ⟨H (1, x), hH₁ x⟩, hj.toHomeomorph.symm.continuous.comp (by fun_prop)⟩,
    fun x ↦ hj.injective ?_, H, fun x ↦
      hHb ⟨(0, x), mem_cylinderExtensionDomain_iff.2 (Or.inl rfl)⟩,
      fun x ↦ (hjr ⟨H (1, x), hH₁ x⟩).symm, hHs⟩
  exact (hjr _).trans ((hHs 1 x).trans (hab x))

/-- Let `p : E → B` be a Serre fibration and `j` an embedding with image `p⁻¹(S)`. If the inclusion
`S → B` is `n`-connected, so is `j`. -/
theorem isNConnected_of_range_eq_preimage (hp : TopCat.serreFibrations p) {j : C(P, E)}
    (hj : IsEmbedding j) (hr : range j = p ⁻¹' S) {n : ℕ}
    (hS : (ContinuousMap.subtypeVal S).IsNConnected n) : j.IsNConnected n :=
  isNConnected_of_hasDiskLifting fun _ hq ↦
    hasDiskLifting_of_range_eq_preimage hp hj hr (hS.hasDiskLifting hq)

end Fibration

/-- The inclusion of the `j`-skeleton of a CW complex is `j`-connected. -/
theorem isNConnected_skeletonStage (Y : TopCat.{0}) [T2Space Y] [CWComplex (univ : Set Y)]
    (j : ℕ) : (ContinuousMap.subtypeVal (skeletonStage Y j)).IsNConnected j := by
  have hA : (skeletonLT (univ : Set Y) ((j : ℕ) + 1) : Set Y) = skeletonStage Y j := by
    rw [skeletonStage, show ((j : ℤ) + 1).toNat = j + 1 by lia, Nat.cast_add, Nat.cast_one]
  have h₁ := isNConnected_inclusion_skeletonLT hA (subset_univ _)
  have h₂ : (Homeomorph.Set.univ Y).toHomotopyEquiv.toFun.IsNConnected j :=
    ((Homeomorph.Set.univ Y).toHomotopyEquiv.isWeakHomotopyEquivalence).isNConnected j
  exact h₂.comp h₁

section Borel

variable {G : Type} [Group G] {F : Type} [TopologicalSpace F] [MulAction G F]
  [ContinuousConstSMul G F] (A : SubMulAction G F) (k : Type) [CommRing k]

variable (G F) in
/-- The projection of the Borel construction is a Serre fibration. -/
theorem serreFibrations_borelProjHom : TopCat.serreFibrations (borelProjHom G F) :=
  (isQuotientCoveringMap_classifyingSpaceProj G).mem_serreFibrations_balancedProductProj F

/-- **Restriction to the skeleta.** The restriction of `Hⁿ(F_G, A_G; k)` to the part over the
`j`-skeleton of `BG` is bijective for `n < j`. -/
theorem bijective_restrict_skeletonStage {n j : ℕ} (hn : n < j) :
    Function.Bijective (TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (restrictPreimagePairMap (borelProjHom G F) (borelRange A)
        (skeletonStage (of (classifyingSpace G)) j)) n) := by
  let f := restrictPreimagePairMap (borelProjHom G F) (borelRange A)
    (skeletonStage (of (classifyingSpace G)) j)
  have hS := isNConnected_skeletonStage (of (classifyingSpace G)) j
  have h₁ : (TopPair.Hom.fst f).hom.IsNConnected j := by
    refine isNConnected_of_range_eq_preimage (serreFibrations_borelProjHom G F)
      (isEmbedding_fst_restrictPreimagePairMap (borelProjHom G F) _ _) ?_ hS
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact (congrArg (· ∈ borelProjHom G F ⁻¹' _)
        (restrictPreimagePairMap_fst_apply (borelProjHom G F) _ _ y)).mpr y.2
    · exact fun hx ↦ ⟨⟨x, hx⟩, restrictPreimagePairMap_fst_apply (borelProjHom G F) _ _ _⟩
  -- the projection of `A_G`
  let φ : of (borelSpace G A) ⟶ of ↥(borelRange A) := TopPair.Hom.snd (borelRangeIso A).hom
  let pA : of ↥(borelRange A) ⟶ of (classifyingSpace G) :=
    ofHom ((borelBaseProj G F).comp (ContinuousMap.subtypeVal _))
  have hpA : TopCat.serreFibrations pA := by
    have : IsIso φ := ⟨TopPair.Hom.snd (borelRangeIso A).inv, by
      constructor
      · exact congrArg TopPair.Hom.snd (borelRangeIso A).hom_inv_id
      · exact congrArg TopPair.Hom.snd (borelRangeIso A).inv_hom_id⟩
    refine (TopCat.serreFibrations.cancel_left_of_respectsIso φ pA).1 ?_
    convert serreFibrations_borelProjHom G A using 1
    refine TopCat.ext fun x ↦ ?_
    obtain ⟨⟨e, a⟩, rfl⟩ := (isOpenQuotientMap_borelMk (G := G) (Y := A)).surjective x
    have h : (φ (borelMk G e a)).1 = borelMk G e a.1 := by
      refine (ConcreteCategory.congr_hom (TopPair.Hom.w (borelRangeIso A).hom)
        (borelMk G e a)).trans ?_
      rw [borelRangeIso, TopPair.isoOfSubsetRange_hom_fst]
      exact borelMap_mk (Volovikov.subMulActionIncl A) e a
    exact (congrArg (borelBaseProj G F) h).trans
      ((borelBaseProj_mk (G := G) e a.1).trans (borelBaseProj_mk (G := G) e a).symm)
  have hval (y) : (TopPair.Hom.snd f y : ↥(borelRange A)).1 = y.1 :=
    (ConcreteCategory.congr_hom (TopPair.Hom.w f) y).trans
      (restrictPreimagePairMap_fst_apply (borelProjHom G F) _ _ _)
  have h₂ : (TopPair.Hom.snd f).hom.IsNConnected j := by
    refine isNConnected_of_range_eq_preimage hpA (IsEmbedding.of_comp
      (TopPair.Hom.snd f).hom.continuous continuous_subtype_val ?_) ?_ hS
    · refine (congrArg IsEmbedding (funext hval)).mpr ?_
      exact IsEmbedding.subtypeVal
    · ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact (congrArg (· ∈ borelProjHom G F ⁻¹' _) (hval y)).mpr y.2.1
      · exact fun hx ↦ ⟨⟨x.1, hx, x.2⟩, Subtype.ext (hval _)⟩
  exact (ConcreteCategory.isIso_iff_bijective _).1
    (TopPair.isIso_singularCohomologyMap_of_isNConnected f k k _ (n := j) h₁
      (h₂.mono (Nat.sub_le _ _)) hn)

end Borel

end TopComb.SerrePages
