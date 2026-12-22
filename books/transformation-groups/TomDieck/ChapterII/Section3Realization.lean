module

public import TopComb.GCW.RealizationSequence

/-!
# Chapter II, Section 3. Realization, exactness and classification

T. tom Dieck, *Transformation Groups*, pp. 114–120. For the obstruction results let `G` be discrete,
`n = m + 2` and `Y` nonempty and (n−1)-connected. We use the integral homology
representation `Hₙ(Y; ℤ)`. On a characteristic disk, the Hurewicz theorem realizes
any relative difference against the constant map. Homotopy extension transports
this construction to an arbitrary disk map while retaining the boundary. Gluing
on free cells proves the realization assertion of (3.13), and hence exactness in
(3.10) for arbitrary cellular boundary.

In (3.16), `gammaBase` takes the prescribed base homotopy and `gammaExtended`
computes it using any continuation to the lower skeleton. For (3.17) we give both
the n-dimensional statement and the form with higher cells, where the relative
classes on the n-skeleton are taken among maps extending over the next skeleton.
-/

@[expose] public section

noncomputable section

namespace TomDieck

open CategoryTheory TopComb TopComb.RelGCWComplex unitInterval
open TopComb.RelGCWComplex.SkeletonGMap

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [T2Space X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  (K : RelGCWComplex.{0, 0} G C D) {Y : Type} [TopologicalSpace Y]
  [MulAction G Y] [ContinuousSMul G Y] {m : ℕ}

/-- **Display II(3.9)** (p. 114). The isomorphism induced by suspension of cochains,
including the initial degree where the relative cylinder has no zero-cells. -/
def display_II_3_9_iso (R : Type) [CommRing R] (M : Rep R G) (n : ℕ) :
    K.cellularCohomology R M n ≅ K.cylinder.cellularCohomology R M (n + 1) :=
  CochainSuspension.iso (K.cellularCochainsSuspensionIso R M)
    (K.cellularCochainsSuspensionIso_d R M) (K.isZero_cylinder_cellularCochains_zero R M) n

/-- **Display II(3.9)**. The cochain map defining the isomorphism precomposes
with the inverse of signed cellular suspension. -/
theorem display_II_3_9_cochain (R : Type) [CommRing R] (M : Rep R G) (n : ℕ)
    (f : (K.cellularChains R).X n ⟶ M) :
    (K.cellularCochainsSuspensionIso R M n).hom f =
      (K.signedCellularSuspensionIso R n).inv ≫ f :=
  K.cellularCochainsSuspensionIso_apply R M n f

/-- **Difference on a cell, p. 117.** The value at the identity coset is the
relative difference on the characteristic disk with its cellular generator. -/
theorem difference_II_3_cell {n : ℕ} {a b : SkeletonGMap K (Y := Y) n}
    (e : a.EqOnBelow b) (j : K.cell n) :
    (K.differenceCochain ℤ a b e).hom (K.cellularBasis ℤ n (K.representativeCell n j)) =
      PairDifference.diskValue (a.onDisk j) (b.onDisk j) (e.onDisk j) :=
  differenceCochain_onDisk e j

/-- **Theorem II(3.10), evaluation.** On the range of restriction on equivariant
homotopy classes, use any lift to the n-skeleton to compute the obstruction. -/
theorem theorem_II_3_10_apply {i : ℕ} (a : SkeletonGMap K (Y := Y) (i + 1)) :
    K.obstructionOnRange Y i
      ⟨Quotient.mk _ a.restrictSucc, Quotient.mk _ a, rfl⟩ = K.obstructionClass ℤ a :=
  K.obstructionOnRange_restriction Y a

section Obstruction

variable [Nonempty Y]
  (hY : ∀ k < m + 2, ∀ y : Y, Subsingleton (HomotopyGroup (Fin k) Y y))

include hY

/-- **Theorem II(3.10), exactness.** An element in the image of restriction from
`Xₙ` to `Xₙ₋₁` has zero obstruction precisely when represented by the restriction of
a map on `Xₙ₊₁`. The n-cells and (n+1)-cells are free. -/
theorem theorem_II_3_10 (hn : ∀ j, K.isotropy (m + 2) j = ⊥)
    (hs : ∀ j, K.isotropy (m + 3) j = ⊥) (q : K.RestrictionImage Y (m + 2)) :
    K.obstructionOnImage ℤ Y (m + 2) q = 0 ↔
      ∃ b : SkeletonGMap K (Y := Y) (m + 3), K.restrictClass b = q :=
  obstructionOnImage_exact hY hn hs q

/-- **Theorem II(3.10), homotopy classes.** In the range of the map
`[Xₙ,Y] → [Xₙ₋₁,Y]`, the kernel of the obstruction equals the range of restriction
from `[Xₙ₊₁,Y]`, with equivariant maps and homotopies throughout. -/
theorem theorem_II_3_10_classes (hn : ∀ j, K.isotropy (m + 2) j = ⊥)
    (hs : ∀ j, K.isotropy (m + 3) j = ⊥)
    (q : Set.range (K.skeletalRestriction Y (m + 1))) :
    K.obstructionOnRange Y (m + 1) q = 0 ↔ q ∈ Set.range (K.restrictionToRange Y (m + 1)) :=
  K.obstructionOnRange_exact Y hY hn hs q

/-- **Theorem II(3.10), representatives.** The extension can be chosen to
agree pointwise on `Xₙ₋₁`. -/
theorem theorem_II_3_10_representative (hn : ∀ j, K.isotropy (m + 2) j = ⊥)
    (hs : ∀ j, K.isotropy (m + 3) j = ⊥) (a : SkeletonGMap K (Y := Y) (m + 2)) :
    K.obstructionClass ℤ a = 0 ↔
      ∃ b : SkeletonGMap K (Y := Y) (m + 3), a.EqOnBelow b.restrictSucc :=
  obstructionClass_eq_zero_iff_exists_extension hY hn hs a

/-- **Proposition II(3.13)(iv).** Any cochain is obtained by changing the
second endpoint on the free n-cells. The entire lower homotopy stays fixed. -/
theorem proposition_II_3_13_realization (hn : ∀ j, K.isotropy (m + 2) j = ⊥)
    {a b : SkeletonGMap K (Y := Y) (m + 2)} (k : a.BelowHomotopy b)
    (c : (K.cellularChains ℤ).X (m + 2) ⟶ homologyRep G ℤ Y (m + 2)) :
    ∃ b' : SkeletonGMap K (Y := Y) (m + 2), b'.EqOnBelow b ∧
      ∃ k' : a.BelowHomotopy b', (∀ z, k'.homotopy z = k.homotopy z) ∧ k'.difference ℤ = c :=
  realize_difference hY hn k c

/-- **Proposition II(3.13)(iv), constant homotopy.** A prescribed first map
can be kept fixed and any cochain realized against it. -/
theorem proposition_II_3_13_constant (hn : ∀ j, K.isotropy (m + 2) j = ⊥)
    (a : SkeletonGMap K (Y := Y) (m + 2))
    (c : (K.cellularChains ℤ).X (m + 2) ⟶ homologyRep G ℤ Y (m + 2)) :
    ∃ b : SkeletonGMap K (Y := Y) (m + 2), ∃ e : a.EqOnBelow b,
      K.differenceCochain ℤ a b e = c :=
  realize_difference_right hY hn a c

/-- **The primary obstruction sequence, p. 119.** Vanishing is necessary and
sufficient for extension of the prescribed map on the base. -/
theorem primary_II_3_exact (hfree : ∀ x ∈ C, x ∉ D → MulAction.stabilizer G x = ⊥)
    (f : C(D, Y)) (hf : ∀ (γ : G) (x : D), f ⟨γ • x.1, K.smul_mem_base γ x.2⟩ = γ • f x) :
    K.primaryObstruction hfree hY ℤ f hf = 0 ↔
      ∃ b : SkeletonGMap K (Y := Y) (m + 3), b.baseMap = f :=
  primaryObstruction_exact hY hfree f hf

end Obstruction

section Relative

variable {n : ℕ} {a b c : SkeletonGMap K (Y := Y) n}

/-- **Proposition II(3.16), identity.** The constant homotopy has zero class. -/
theorem proposition_II_3_16_refl (ha : a.Extendable) :
    (BelowHomotopy.constant (a := a) (b := a) (fun _ _ ↦ rfl)).gammaExtended ha ha = 0 :=
  BelowHomotopy.gammaExtended_refl ha

/-- **Proposition II(3.16), additivity.** Concatenating homotopies adds the classes. -/
theorem proposition_II_3_16_trans (k : a.BelowHomotopy b) (l : b.BelowHomotopy c)
    (ha : a.Extendable) (hb : b.Extendable) (hc : c.Extendable) :
    (k.trans l).gammaExtended ha hc = k.gammaExtended ha hb + l.gammaExtended hb hc :=
  k.gammaExtended_trans l ha hb hc

/-- **Proposition II(3.16), reversal.** -/
theorem proposition_II_3_16_symm (k : a.BelowHomotopy b) (ha : a.Extendable) (hb : b.Extendable) :
    k.symm.gammaExtended hb ha = -k.gammaExtended ha hb :=
  k.gammaExtended_symm ha hb

/-- **Proposition II(3.16), naturality in the source.** -/
theorem proposition_II_3_16_precomp {X' : Type} [TopologicalSpace X'] [T2Space X']
    [MulAction G X'] [ContinuousSMul G X'] {C' D' : Set X'} {K' : RelGCWComplex G C' D'}
    (k : a.BelowHomotopy b) (ha : a.Extendable) (hb : b.Extendable) (f : CellularGMap K' K) :
    cellularCohomologyMap ℤ f (homologyRep G ℤ Y n) n (k.gammaExtended ha hb) =
      (k.precomp f).gammaExtended (ha.precomp f) (hb.precomp f) :=
  k.gammaExtended_precomp ha hb f

/-- **Proposition II(3.16), naturality in the target.** -/
theorem proposition_II_3_16_postcomp {Y' : Type} [TopologicalSpace Y'] [MulAction G Y']
    [ContinuousSMul G Y'] (k : a.BelowHomotopy b) (ha : a.Extendable) (hb : b.Extendable)
    (f : C(Y, Y')) (hf : ∀ (γ : G) y, f (γ • y) = γ • f y) :
    BelowHomotopy.coefficientMap f hf ℤ K n (k.gammaExtended ha hb) =
      (k.postcomp f hf).gammaExtended (ha.postcomp f hf) (hb.postcomp f hf) :=
  k.gammaExtended_postcomp ha hb f hf

end Relative

section Classification

variable [Nonempty Y]
  (hY : ∀ k < m + 2, ∀ y : Y, Subsingleton (HomotopyGroup (Fin k) Y y))
  (hfree : ∀ x ∈ C, x ∉ D → MulAction.stabilizer G x = ⊥)
  {a b : SkeletonGMap K (Y := Y) (m + 2)}

include hY hfree

/-- **Proposition II(3.16), independence.** A continuation of a base homotopy to
the lower skeleton computes the relative obstruction. -/
theorem proposition_II_3_16_base (ha : a.Extendable) (hb : b.Extendable)
    (H : a.baseMap.Homotopy b.baseMap)
    (hH : ∀ (γ : G) (t : I) (x : D), H (t, ⟨γ • x.1, K.smul_mem_base γ x.2⟩) = γ • H (t, x))
    (k : a.BelowHomotopy b) (hk : ∀ t x, k.atBase t x = H (t, x)) :
    gammaBase hY hfree ha hb H hH = k.gammaExtended ha hb :=
  gammaBase_eq hY hfree ha hb H hH k hk

/-- **Proposition II(3.16), vanishing.** The class vanishes exactly when
the base homotopy extends between the prescribed endpoints on `Xₙ`. -/
theorem proposition_II_3_16_zero (ha : a.Extendable) (hb : b.Extendable)
    (H : a.baseMap.Homotopy b.baseMap)
    (hH : ∀ (γ : G) (t : I) (x : D), H (t, ⟨γ • x.1, K.smul_mem_base γ x.2⟩) = γ • H (t, x)) :
    gammaBase hY hfree ha hb H hH = 0 ↔ ∃ F : a.toFun.Homotopy b.toFun,
      a.IsEquivariant b F ∧ ∀ (t : I) (x : D),
        F (t, ⟨x.1, K.base_subset_skeletonLT _ x.2⟩) = H (t, x) :=
  gammaBase_zero_iff hY hfree ha hb H hH

/-- **Proposition II(3.16), realization.** Any class occurs against the fixed
extendable map, with the lower homotopy retained. -/
theorem proposition_II_3_16_realization (k : a.BelowHomotopy b) (ha : a.Extendable)
    (v : K.cellularCohomology ℤ (homologyRep G ℤ Y (m + 2)) (m + 2)) :
    ∃ b' : SkeletonGMap K (Y := Y) (m + 2), b'.EqOnBelow b ∧
      ∃ (k' : a.BelowHomotopy b') (hb' : b'.Extendable),
        (∀ z, k'.homotopy z = k.homotopy z) ∧ k'.gammaExtended ha hb' = v :=
  k.realize_gammaExtended hY hfree ha v

/-- **Theorem II(3.17).** On a relative complex of dimension at most n, taking
the difference against a fixed map classifies equivariant homotopy classes
relative to the base with that restriction. -/
theorem theorem_II_3_17 (hX : C ⊆ K.skeletonLT (m + 3))
    (a : SkeletonGMap K (Y := Y) (m + 2)) :
    Function.Bijective (classification hY hfree hX a) :=
  classification_bijective hY hfree hX a

/-- **Theorem II(3.17), evaluation on representatives.** -/
theorem theorem_II_3_17_apply (hX : C ⊆ K.skeletonLT (m + 3))
    (e : a.baseMap = b.baseMap) :
    classification hY hfree hX a (a.relativeClass b e) = gammaRel hY hfree hX e :=
  classification_apply hY hfree hX e

/-- **Theorem II(3.17), form for a complex with higher cells.** The relative
classes represented by maps on `Xₙ` extending to `Xₙ₊₁` are in bijection with
degree-n equivariant cohomology of the original complex. -/
theorem theorem_II_3_17_image (ha : a.Extendable) :
    Function.Bijective (imageClassification hY hfree ha) :=
  imageClassification_bijective hY hfree ha

end Classification

end TomDieck
