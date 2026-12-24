module

public import TopComb.SerrePages.Connectivity
public import TopComb.SerrePages.LerayHirschBasis

/-!
# Pairs that are totally non-homologous to zero, coefficients in a ring

Let `G` be a discrete group, `F` a `G`-space, `A ⊆ F` an invariant subset and `k` a commutative
ring. The pair `(F, A)` is *totally non-homologous to zero* in `(F_G, A_G)` if the restriction
`H*(F_G, A_G; k) → H*(F, A; k)` to the fibre is surjective. The Serre spectral sequence of
`(F_G, A_G) → BG` is the one of the tower `TopComb.SerrePages.borelTower` of restrictions to the
skeleta.

* `TopComb.SerrePages.exists_secondPageEquiv_borelTower`: `E₂^{0,n}` is the module of the invariant
  classes of `Hⁿ(F, A; k)`.
* `TopComb.SerrePages.surjective_fiber_iff_columnDegenerates`: the pair is totally non-homologous to
  zero if and only if `G` acts trivially on `H*(F, A; k)` and `E₂^{0,*}` consists of permanent
  cocycles. There is no finiteness condition and no condition on `k`.
* `TopComb.SerrePages.surjective_fiber_iff_degenerates`: let `k` be a principal ideal domain, let
  `H_*(F, A; k)` be finitely generated in every degree and `H*(F, A; k)` free. The pair is totally
  non-homologous to zero if and only if `G` acts trivially on `H*(F, A; k)` and the spectral
  sequence degenerates.
* `TopComb.SerrePages.exists_basis_borelPair_of_surjective`: in this case `H*(F_G, A_G; k)` has a
  basis over `H*(BG; k)` that restricts to a basis of `H*(F, A; k)`.

References: T. tom Dieck, *Transformation Groups*, III.(1.16)–(1.18), p. 182.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set TopCat Topology TauCeti RelCWComplex AlgebraicTopology Module

namespace TopComb.SerrePages

section Skeleton

variable {k : Type} [CommRing k] [IsDomain k] [IsPrincipalIdealRing k]
  (Y : TopCat.{0}) [T2Space Y] [CWComplex (univ : Set Y)]

/-- The cohomology of the `q`-skeleton vanishes above degree `q`. -/
theorem isZero_singularCohomology_skeletonStage (q : ℤ) (n : ℕ) (hn : q < n) :
    IsZero ((of ↥(skeletonStage Y q)).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k)
      n) := by
  rcases n with _ | n
  · have : IsEmpty ↥(skeletonStage Y q) := by
      rw [skeletonStage_eq_empty Y (by simpa using hn)]
      infer_instance
    exact isZero_singularCohomology_of_isEmpty _ _ _ _ _
  · have : IsEmpty (cell (skeletonLT (univ : Set Y) ((q + 1).toNat : ℕ∞) : Set Y) (n + 1)) := by
      refine ⟨fun e ↦ ?_⟩
      have h := e.2
      simp only [skeletonLT_I, mem_ofPred_eq, Nat.cast_lt] at h
      lia
    exact isZero_singularCohomology_succ_of_isEmpty_cell _ _ _ n

/-- **Classes on skeleta.** Every cohomology class of the `j`-skeleton of a CW complex `Y` has the
same restriction to the `i`-skeleton, `i < j`, as a class of `Y`. -/
theorem exists_extension_skeleton {i j : ℤ} (hij : i < j) (q : ℕ)
    (a : (of ↥(skeletonStage Y j)).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) q) :
    ∃ b : Y.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) q,
      TopCat.singularCohomologyMap (ofHom (ContinuousMap.subtypeVal (skeletonStage Y i))) q b =
        TopCat.singularCohomologyMap
          (ofHom (ContinuousMap.inclusion (monotone_skeletonStage Y hij.le))) q a := by
  rcases lt_or_ge (q : ℤ) j with hq | hq
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j by lia)
    obtain ⟨b, rfl⟩ := ((ConcreteCategory.isIso_iff_bijective _).1
      ((isNConnected_skeletonStage Y j).isIso_singularCohomologyMap k k (ModuleCat.of k k)
        (m := q) (by exact_mod_cast hq))).2 a
    refine ⟨b, ?_⟩
    rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp]
    rfl
  · have := ModuleCat.subsingleton_of_isZero
      (isZero_singularCohomology_skeletonStage (k := k) Y i q (by lia))
    exact ⟨0, Subsingleton.elim _ _⟩

end Skeleton

section Borel

variable {G : Type} [Group G] {F : Type} [TopologicalSpace F] [MulAction G F]
  [ContinuousConstSMul G F] (A : SubMulAction G F) {k : Type} [CommRing k] {n : ℕ}

theorem mem_skeletonStage_basepoint :
    classifyingSpaceProj G (universalGSpaceBasepoint G) ∈
      skeletonStage (of (classifyingSpace G)) 0 := by
  refine (classifyingSpaceProj_mem_skeletonStage_iff _ 0).2 ?_
  rw [universalGSpaceBasepoint_val, Finsupp.support_single _ one_ne_zero, Finset.card_singleton]
  norm_num

/-- Restrictions of classes of `(F_G, A_G)` to the fibre are invariant under `G`. -/
theorem isInvariantClass_fiber (e : universalGSpace G)
    (w : (borelPair A).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) :
    IsInvariantClass A (TopPair.singularCohomologyMap (borelPairFiberInclAt A e) n w) := by
  intro g
  rw [← TopPair.singularCohomologyMap_comp_apply, smulPairMap_borelPairFiberInclAt,
    IntegralLerayHirsch.singularCohomologyMap_fiber_eq A (g⁻¹ • e) e]

variable (k) in
/-- **The tower of the Borel pair** over the skeleta of `BG`; its spectral sequence is the Serre
spectral sequence of `(F_G, A_G) → BG` for cohomology with coefficients in `k`. For a field it is
`TopComb.borelTower`. -/
abbrev borelTower := preimageTower (borelProjHom G F) (borelRange A) (ModuleCat.of k k)
  (ModuleCat.of k k) (monotone_skeletonStage (of (classifyingSpace G)))

/-! ### The column `p = 0` -/

variable (k n) in
/-- The invariant classes of `Hⁿ(F, A; k)`. -/
def invariantClasses : Submodule k ((TopPair.ofSubset (X := of F) (A : Set F)).singularCohomology
    (ModuleCat.of k k) k (ModuleCat.of k k) n) where
  carrier := {u | IsInvariantClass A u}
  add_mem' hu hv g := by rw [map_add, hu g, hv g]
  zero_mem' g := map_zero _
  smul_mem' r u hu g := by rw [map_smul, hu g]

theorem mem_invariantClasses_iff
    {u : (TopPair.ofSubset (X := of F) (A : Set F)).singularCohomology (ModuleCat.of k k) k
      (ModuleCat.of k k) n} : u ∈ invariantClasses A k n ↔ ∀ g : G,
        TopPair.singularCohomologyMap (smulPairMap A g) n u = u := Iff.rfl

variable (k n) in
/-- The restriction of the classes over the one-skeleton of `BG` to the fibre over the base
point. -/
def fiberRestriction : (overPair (borelProjHom G F) (borelRange A)
    (skeletonStage (of (classifyingSpace G)) 1)).singularCohomology (ModuleCat.of k k) k
      (ModuleCat.of k k) n →ₗ[k] invariantClasses A k n :=
  (TopPair.singularCohomologyMap (fiberOver A (universalGSpaceBasepoint G)
    (monotone_skeletonStage (of (classifyingSpace G)) zero_le_one
      mem_skeletonStage_basepoint)) n).hom.codRestrict _ fun c ↦
        isInvariantClass_of_joinedIn A joinedIn_oneSkeleton _ _ c

theorem surjective_fiberRestriction : Function.Surjective (fiberRestriction A k n) := by
  rintro ⟨u, hu⟩
  obtain ⟨c, hc⟩ := exists_extension_oneSkeleton A hu
  refine ⟨c, Subtype.ext ?_⟩
  have h := hc _ mem_skeletonStage_basepoint
  exact h

/-- The restriction to the zero-skeleton of a class over the one-skeleton is zero if and only if its
restriction to the fibre is zero. -/
theorem restrict_eq_zero_iff_fiberRestriction (c : (overPair (borelProjHom G F) (borelRange A)
    (skeletonStage (of (classifyingSpace G)) 1)).singularCohomology (ModuleCat.of k k) k
      (ModuleCat.of k k) n) :
    TopPair.singularCohomologyMap (overPairMap (Z := borelRange A) (borelProjHom G F)
      (monotone_skeletonStage (of (classifyingSpace G)) zero_le_one)) n c = 0 ↔
        fiberRestriction A k n c = 0 := by
  constructor
  · intro h
    refine Subtype.ext ?_
    have h₁ := congrArg (TopPair.singularCohomologyMap (fiberOver A (universalGSpaceBasepoint G)
      mem_skeletonStage_basepoint) n) h
    rwa [← TopPair.singularCohomologyMap_comp_apply, fiberOver_overPairMap, map_zero] at h₁
  · exact fun h ↦ restrict_zeroSkeleton_eq_zero A _ _ c (congrArg Subtype.val h)

omit [ContinuousConstSMul G F] in
theorem isZero_borelTower : IsZero ((borelTower A k).obj (-1)) :=
  isZero_preimageTower_obj _ _ _ _ _ (skeletonStage_eq_empty _ neg_one_lt_zero)

/-- **The column `p = 0` of the second page.** `E₂^{0,n}` is isomorphic to the module of the
invariant classes of `Hⁿ(F, A; k)`. The element of `E₂^{0,n}` given by a relative cochain `x` of
`(F_G, A_G)` whose coboundary vanishes over the one-skeleton of `BG` corresponds to the restriction
of the class of `x` over the one-skeleton to the fibre. -/
theorem exists_secondPageEquiv_borelTower (n : ℕ) :
    ∃ (φ : (borelTower A k).edgeCochains n →ₗ[k]
        ((borelTower A k).spectralSequence.page 2).X (0, (n : ℤ)))
      (e : ((borelTower A k).spectralSequence.page 2).X (0, (n : ℤ)) ≃ₗ[k] invariantClasses A k n),
      Function.Surjective φ ∧
        ∀ x, e (φ x) = fiberRestriction A k n ((borelTower A k).edgeClass n x) := by
  obtain ⟨φ, hφ, hφ₀⟩ := (borelTower A k).exists_secondPageHom (isZero_borelTower A) n
  let ψ := fiberRestriction A k n ∘ₗ (borelTower A k).edgeClass n
  have hψ : Function.Surjective ψ :=
    (surjective_fiberRestriction A).comp ((borelTower A k).surjective_edgeClass n)
  have hker : LinearMap.ker φ = LinearMap.ker ψ := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, hφ₀,
      ← (borelTower A k).restrict_edgeClass_eq_zero_iff]
    exact restrict_eq_zero_iff_fiberRestriction A _
  let e := (φ.quotKerEquivOfSurjective hφ).symm ≪≫ₗ Submodule.quotEquivOfEq _ _ hker ≪≫ₗ
    ψ.quotKerEquivOfSurjective hψ
  refine ⟨φ, e, hφ, fun x ↦ ?_⟩
  have h : (φ.quotKerEquivOfSurjective hφ).symm (φ x) = Submodule.Quotient.mk x :=
    (LinearEquiv.symm_apply_eq _).2 rfl
  change ψ.quotKerEquivOfSurjective hψ (Submodule.quotEquivOfEq _ _ hker
    ((φ.quotKerEquivOfSurjective hφ).symm (φ x))) = _
  rw [h]
  rfl

/-! ### Extension of classes of the fibre -/

/-- **Extension of invariant classes from degeneration.** If the differentials `d_r`, `r ≥ 2`, of
the spectral sequence of `(F_G, A_G) → BG` vanish on the column `0`, every invariant class of
`(F, A)` is the restriction of a class of `(F_G, A_G)` to the fibre. -/
theorem exists_extension_of_columnDegenerates (hT : (borelTower A k).ColumnDegenerates 0)
    (e : universalGSpace G) {u : (TopPair.ofSubset (X := of F) (A : Set F)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k k) n} (hu : IsInvariantClass A u) :
    ∃ w : (borelPair A).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n,
      TopPair.singularCohomologyMap (borelPairFiberInclAt A e) n w = u := by
  obtain ⟨c, hc⟩ := exists_extension_oneSkeleton A hu
  have hB := monotone_skeletonStage (of (classifyingSpace G))
  obtain ⟨β, hβ⟩ := RestrictionTower.exists_lift_of_degenerates _ hT (isZero_borelTower A) c (n + 1)
  obtain ⟨w, rfl⟩ := (bijective_restrict_skeletonStage A k (Nat.lt_succ_self n)).2 β
  refine ⟨TopPair.singularCohomologyMap (borelRangeIso A).hom n w, ?_⟩
  have he := mem_skeletonStage_basepoint (G := G)
  have hβ' : TopPair.singularCohomologyMap (overPairMap (Z := borelRange A) (borelProjHom G F)
      (hB (Int.natCast_nonneg (n + 1)))) n (TopPair.singularCohomologyMap (restrictPreimagePairMap
        (borelProjHom G F) (borelRange A) _) n w) =
      TopPair.singularCohomologyMap (overPairMap (borelProjHom G F) (hB zero_le_one)) n c := hβ
  have h₁ := congrArg (TopPair.singularCohomologyMap
    (fiberOver A (universalGSpaceBasepoint G) he) n) hβ'
  rw [← TopPair.singularCohomologyMap_comp_apply, ← TopPair.singularCohomologyMap_comp_apply,
    ← TopPair.singularCohomologyMap_comp_apply, fiberOver_overPairMap, fiberOver_overPairMap,
    fiberOver_restrictPreimagePairMap, hc _ he] at h₁
  rwa [IntegralLerayHirsch.singularCohomologyMap_fiber_eq A e (universalGSpaceBasepoint G) n,
    ← TopPair.singularCohomologyMap_comp_apply]

/-- If `(F, A)` is totally non-homologous to zero, `E₂^{0,*}` consists of permanent cocycles. -/
theorem columnDegenerates_of_surjective (e : universalGSpace G)
    (h : ∀ p, Function.Surjective (TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (borelPairFiberInclAt A e) p)) :
    (borelTower A k).ColumnDegenerates 0 := by
  refine RestrictionTower.columnDegenerates_zero_of_lifts _ fun n ↦ ?_
  change ∀ α : (overPair (borelProjHom G F) (borelRange A)
    (skeletonStage (of (classifyingSpace G)) 1)).singularCohomology (ModuleCat.of k k) k
      (ModuleCat.of k k) n, _
  intro α
  have hB := monotone_skeletonStage (of (classifyingSpace G))
  have he := hB zero_le_one (mem_skeletonStage_basepoint (G := G))
  obtain ⟨w, hw⟩ := h n (TopPair.singularCohomologyMap
    (fiberOver A (universalGSpaceBasepoint G) he) n α)
  let β := TopPair.singularCohomologyMap (borelRangeIso A).inv n w
  refine ⟨β, ?_⟩
  let r₁ := TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k)
    (restrictPreimagePairMap (borelProjHom G F) (borelRange A)
      (skeletonStage (of (classifyingSpace G)) 1)) n
  have h₁ : TopPair.singularCohomologyMap (fiberOver A (universalGSpaceBasepoint G) he) n
      (r₁ β - α) = 0 := by
    rw [map_sub, ← hw, sub_eq_zero, ← TopPair.singularCohomologyMap_comp_apply,
      ← TopPair.singularCohomologyMap_comp_apply, fiberOver_restrictPreimagePairMap, Category.assoc,
      Iso.hom_inv_id, Category.comp_id,
      IntegralLerayHirsch.singularCohomologyMap_fiber_eq A (universalGSpaceBasepoint G) e n]
  have h₂ := restrict_zeroSkeleton_eq_zero A _ he _ h₁
  rw [map_sub, sub_eq_zero] at h₂
  refine Eq.trans ?_ h₂
  refine Eq.trans ?_ (TopPair.singularCohomologyMap_comp_apply _ _ n β)
  rw [ofInclusionMap_inclusion_comp_restrictPreimagePairMap (h := hB zero_le_one)]
  rfl

/-- **Totally non-homologous to zero and the column `E₂^{0,*}`**, for every commutative ring of
coefficients: the restriction `H*(F_G, A_G; k) → H*(F, A; k)` to the fibre is surjective if and only
if `G` acts trivially on `H*(F, A; k)` and `E₂^{0,*}` consists of permanent cocycles. -/
theorem surjective_fiber_iff_columnDegenerates (e : universalGSpace G) :
    (∀ p, Function.Surjective (TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (borelPairFiberInclAt A e) p)) ↔
    (∀ p (u : (TopPair.ofSubset (X := of F) (A : Set F)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k k) p), IsInvariantClass A u) ∧
        (borelTower A k).ColumnDegenerates 0 := by
  refine ⟨fun h ↦ ⟨fun p u ↦ ?_, columnDegenerates_of_surjective A e h⟩,
    fun h p u ↦ exists_extension_of_columnDegenerates A h.2 e (h.1 p u)⟩
  obtain ⟨w, rfl⟩ := h p u
  exact isInvariantClass_fiber A e w

/-! ### Principal ideal domains -/

section Principal

open IntegralLerayHirsch BorelDimension

variable [IsDomain k] [IsPrincipalIdealRing k] {ι : ℕ → Type} [∀ p, Fintype (ι p)]

/-- **The Leray–Hirsch map over an arbitrary subset `S` of `BG`** is bijective for classes of
`(F_G, A_G)` that restrict to a basis of `H*(F, A; k)`. -/
theorem bijective_lerayHirschRestrict_borel
    (hA : HasFiniteHomology (F := TopCat.of F) k (A : Set F))
    (c : ∀ p, ι p → (borelPair A).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p)
    (e : universalGSpace G)
    (hc : ∀ p : ℕ,
      LinearIndependent k
          (fun i ↦ TopPair.singularCohomologyMap (borelPairFiberInclAt A e) p (c p i)) ∧
        ⊤ ≤ Submodule.span k (range fun i ↦
          TopPair.singularCohomologyMap (borelPairFiberInclAt A e) p (c p i)))
    (S : Set (classifyingSpace G)) (m : ℕ) :
    Function.Bijective (lerayHirschRestrict (ModuleCat.of k k) (borelProjHom G F) (borelRange A) S
      (fun p i ↦ TopPair.singularCohomologyMap (borelRangeIso A).inv p (c p i)) m) := by
  obtain ⟨f, hf, hf₀, hfD⟩ := exists_classifyingSpace_numeration G
  let π := borelProjHom G F
  let Z := borelRange A
  let c' : ∀ p, ι p → (TopPair.ofSubset Z).singularCohomology (ModuleCat.of k k) k
    (ModuleCat.of k k) p := fun p i ↦ TopPair.singularCohomologyMap (borelRangeIso A).inv p (c p i)
  have key := bijective_pairLerayHirsch_of_numerationCover (X := of ↥(π ⁻¹' S)) (Y := of S)
    (M := ModuleCat.of k k) (ofHom (π.hom.restrictPreimage S))
    (Subtype.val ⁻¹' (π ⁻¹' S ∩ Z) : Set ↥(π ⁻¹' S)) (restrictClasses π Z S c')
    (f := fun b ↦ f b.1) (hf.comp continuous_subtype_val) (fun _ ↦ hf₀ _)
    (D := fun i ↦ Subtype.val ⁻¹' columnSet G i)
    (fun i ↦ (isOpen_columnSet i).preimage continuous_subtype_val) (fun N y ↦ hfD N _)
    (fun T _ ⟨i, hT⟩ q ↦ by
      have hT' : Subtype.val '' T ⊆ columnSet G i := image_subset_iff.2 hT
      have := (bijective_lerayHirschRestrict_restrict_iff (ModuleCat.of k k) π Z
        (show Subtype.val '' T ⊆ S from Subtype.coe_image_subset S T) c' q).2 (by
          refine bijective_chart (F := TopCat.of F)
            ((columnChart A i subset_rfl (isOpen_columnSet i)).restrict hT') hA c' (fun x p ↦ ?_) q
          rw [PairChart.restrict_fiber]
          have hx : (columnChart A i subset_rfl (isOpen_columnSet i)).fiber x.1 ≫
              (borelRangeIso A).inv = borelPairFiberInclAt A x.1.1 :=
            TopPair.hom_ext_of_fst _ (TopCat.ext fun f ↦ by
              rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
              exact (TopPair.isoOfSubsetRange_inv_fst_apply _ _).trans
                (TopPair.ofSubsetMap_fst_apply _ _ f))
          have h₁ : (fun j ↦ TopPair.singularCohomologyMap
              ((columnChart A i subset_rfl (isOpen_columnSet i)).fiber x.1) p (c' p j)) = _ :=
            funext fun j ↦ by rw [← TopPair.singularCohomologyMap_comp_apply, hx,
              singularCohomologyMap_fiber_eq A x.1.1 e p]
          rw [h₁]
          exact hc p)
      rwa [preimage_image_eq _ Subtype.val_injective] at this) m
  exact (bijective_pairLerayHirsch_iff_of_isIso (TopPair.ofSubsetPreimageValIso
    (inter_subset_left : π ⁻¹' S ∩ Z ⊆ π ⁻¹' S)).hom (𝟙 _)
    (g := ofHom (π.hom.restrictPreimage S))
    (by rw [TopPair.ofSubsetPreimageValIso_hom_fst]; exact TopCat.ext fun _ ↦ rfl) _ m).1 key

/-- **Degeneration, principal ideal domains.** Let `H_*(F, A; k)` be finitely generated in every
degree and suppose that classes of `(F_G, A_G)`, finitely many in every degree, restrict to a basis
of `H*(F, A; k)`. Then the spectral sequence of `(F_G, A_G) → BG` degenerates. -/
theorem degenerates_borelTower_of_basis
    (hA : HasFiniteHomology (F := TopCat.of F) k (A : Set F))
    (c : ∀ p, ι p → (borelPair A).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p)
    (e : universalGSpace G)
    (hc : ∀ p : ℕ,
      LinearIndependent k
          (fun i ↦ TopPair.singularCohomologyMap (borelPairFiberInclAt A e) p (c p i)) ∧
        ⊤ ≤ Submodule.span k (range fun i ↦
          TopPair.singularCohomologyMap (borelPairFiberInclAt A e) p (c p i))) :
    (borelTower A k).Degenerates := by
  refine RestrictionTower.degenerates_of_lifts _ fun i j hij n α ↦ ?_
  let π := borelProjHom G F
  let Z := borelRange A
  let c' : ∀ p, ι p → (TopPair.ofSubset Z).singularCohomology (ModuleCat.of k k) k
    (ModuleCat.of k k) p := fun p i ↦ TopPair.singularCohomologyMap (borelRangeIso A).inv p (c p i)
  have hB := monotone_skeletonStage (of (classifyingSpace G))
  obtain ⟨a, rfl⟩ := (bijective_lerayHirschRestrict_borel A hA c e hc
    (skeletonStage (of (classifyingSpace G)) j) n).2 α
  choose b hb using fun l : LHIndex ι n ↦
    exists_extension_skeleton (of (classifyingSpace G)) hij _ (a l)
  refine ⟨pairLerayHirsch (ModuleCat.of k k) (TopPair.ofSubset Z) π c' n b, ?_⟩
  change TopPair.singularCohomologyMap (restrictPreimagePairMap π Z
      (skeletonStage (of (classifyingSpace G)) i)) n _ =
    TopPair.singularCohomologyMap (overPairMap π (hB hij.le)) n _
  refine (pairLerayHirsch_naturality (restrictPreimagePairMap π Z _)
    (restrictPreimageHom π Z _) π (ofHom (ContinuousMap.subtypeVal _))
    (TopCat.ext fun x ↦ congrArg π (restrictPreimagePairMap_fst_apply π Z _ x))
      c' n b).symm.trans ?_
  refine Eq.trans ?_ (lerayHirschRestrict_naturality π Z (hB hij.le) c' n a)
  exact congrArg _ (funext hb)

omit [IsPrincipalIdealRing k] in
/-- If the restriction to the fibre is surjective and `Hᵖ(F, A; k)` is free and finitely generated,
there are classes of `(F_G, A_G)` that restrict to a basis. -/
theorem exists_classes_of_surjective
    (hfree : ∀ p, Module.Free k (PairCohomology.Group k
      (TopPair.ofSubset (X := TopCat.of F) (A : Set F)) p))
    (hfin : ∀ p, Module.Finite k (PairCohomology.Group k
      (TopPair.ofSubset (X := TopCat.of F) (A : Set F)) p)) (e : universalGSpace G)
    (h : ∀ p, Function.Surjective (TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (borelPairFiberInclAt A e) p)) :
    ∃ (c : ∀ p, Fin (finrank k (PairCohomology.Group k
          (TopPair.ofSubset (X := TopCat.of F) (A : Set F)) p)) →
            PairCohomology.Group k (borelPair A) p),
      ∀ p, ∃ β : Basis (Fin (finrank k (PairCohomology.Group k
          (TopPair.ofSubset (X := TopCat.of F) (A : Set F)) p))) k
            (PairCohomology.Group k (TopPair.ofSubset (X := TopCat.of F) (A : Set F)) p),
        ∀ i, β i = TopPair.singularCohomologyMap (borelPairFiberInclAt A e) p (c p i) := by
  let β := fun p ↦ Module.finBasis k (PairCohomology.Group k
    (TopPair.ofSubset (X := TopCat.of F) (A : Set F)) p)
  choose r hr using h
  exact ⟨fun p i ↦ r p (β p i), fun p ↦ ⟨β p, fun i ↦ (hr p (β p i)).symm⟩⟩

/-- **Totally non-homologous to zero and degeneration, principal ideal domains.** Let `H_*(F, A; k)`
be finitely generated in every degree and let `H*(F, A; k)` be free and finitely generated in every
degree. The restriction `H*(F_G, A_G; k) → H*(F, A; k)` to the fibre is surjective if and only if
`G` acts trivially on `H*(F, A; k)` and the Serre spectral sequence of `(F_G, A_G) → BG`
degenerates. -/
theorem surjective_fiber_iff_degenerates
    (hA : HasFiniteHomology (F := TopCat.of F) k (A : Set F))
    (hfree : ∀ p, Module.Free k (PairCohomology.Group k
      (TopPair.ofSubset (X := TopCat.of F) (A : Set F)) p))
    (hfin : ∀ p, Module.Finite k (PairCohomology.Group k
      (TopPair.ofSubset (X := TopCat.of F) (A : Set F)) p)) (e : universalGSpace G) :
    (∀ p, Function.Surjective (TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (borelPairFiberInclAt A e) p)) ↔
    (∀ p (u : (TopPair.ofSubset (X := of F) (A : Set F)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k k) p), IsInvariantClass A u) ∧
        (borelTower A k).Degenerates := by
  refine ⟨fun h ↦ ⟨((surjective_fiber_iff_columnDegenerates A e).1 h).1, ?_⟩,
    fun h ↦ (surjective_fiber_iff_columnDegenerates A e).2 ⟨h.1, h.2.column 0⟩⟩
  obtain ⟨c, hc⟩ := exists_classes_of_surjective A hfree hfin e h
  refine degenerates_borelTower_of_basis A hA c e fun p ↦ ?_
  obtain ⟨β, hβ⟩ := hc p
  rw [← funext hβ]
  exact ⟨β.linearIndependent, β.span_eq.ge⟩

/-- Under the assumptions of `TopComb.SerrePages.surjective_fiber_iff_degenerates`, if the
restriction to the fibre is surjective, there are classes `c p i ∈ Hᵖ(F_G, A_G; k)`,
`i < rank Hᵖ(F, A; k)`, that restrict to a basis of `H*(F, A; k)` and form a basis of
`H*(F_G, A_G; k)` over `H*(BG; k)`. -/
theorem exists_basis_borelPair_of_surjective
    (hA : HasFiniteHomology (F := TopCat.of F) k (A : Set F))
    (hfree : ∀ p, Module.Free k (PairCohomology.Group k
      (TopPair.ofSubset (X := TopCat.of F) (A : Set F)) p))
    (hfin : ∀ p, Module.Finite k (PairCohomology.Group k
      (TopPair.ofSubset (X := TopCat.of F) (A : Set F)) p)) (e : universalGSpace G)
    (h : ∀ p, Function.Surjective (TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (borelPairFiberInclAt A e) p)) :
    letI := pairPullbackModule (K := k) (P := borelPair A) (Y := of (classifyingSpace G))
      (ofHom (borelBaseProj G F))
    ∃ (c : ∀ p, Fin (finrank k (PairCohomology.Group k
          (TopPair.ofSubset (X := TopCat.of F) (A : Set F)) p)) →
            PairCohomology.Group k (borelPair A) p)
      (b : Basis (Σ p, Fin (finrank k (PairCohomology.Group k
          (TopPair.ofSubset (X := TopCat.of F) (A : Set F)) p)))
        (CohomologyRing k (of (classifyingSpace G))) (PairCohomology.Total k (borelPair A))),
      (∀ s, b s = PairCohomology.of s.1 (c s.1 s.2)) ∧ ∀ p, ∃ β : Basis
        (Fin (finrank k (PairCohomology.Group k
          (TopPair.ofSubset (X := TopCat.of F) (A : Set F)) p))) k
            (PairCohomology.Group k (TopPair.ofSubset (X := TopCat.of F) (A : Set F)) p),
        ∀ i, β i = TopPair.singularCohomologyMap (borelPairFiberInclAt A e) p (c p i) := by
  obtain ⟨c, hc⟩ := exists_classes_of_surjective A hfree hfin e h
  obtain ⟨b, hb⟩ := exists_basis_borelPair A hA c e fun p ↦ by
    obtain ⟨β, hβ⟩ := hc p
    rw [← funext hβ]
    exact ⟨β.linearIndependent, β.span_eq.ge⟩
  exact ⟨c, b, hb, hc⟩

end Principal

end Borel

end TopComb.SerrePages
