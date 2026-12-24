module

public import TopComb.GCW.ObstructionLie.BaseMaps
public import PaperLib.Topology.LocallyCompactGroupLie.Basic

/-!
# Chapter II, Section 3. Obstruction theory for compact Lie groups

T. tom Dieck, *Transformation Groups*, II(3.8)–(3.17), pp. 113–120, for a compact Lie group `G` of
any dimension with identity component `G₀`. The cellular chain groups `Hₙ(Xₙ, Xₙ₋₁)` of a relative
`G`-complex `(X, A)` are modules over the group ring of `G/G₀`
(`TopComb.RelGCWComplex.componentChains`), and `𝔥ⁿ_G(X, A; M)` is the cohomology of the complex of
`G/G₀`-homomorphisms into `M` (`TopComb.RelGCWComplex.componentCohomology`). Only two properties of
a compact Lie group are used: `G` is a topological group, and it is locally path connected, so that
`G₀` is open and path connected (`lieGroup_II_3_lie`). The spaces `X` and `Y` need not be Hausdorff.

The group `G₀` acts trivially on the homotopy groups of an `n`-simple `G`-space `Y`, so `πₙ(Y)` is a
module over the group ring of `G/G₀`. The statements appear in two forms.

* Coefficients `πₙ(Y)`, for a path connected `n`-simple `Y` and `n = d + 2 ≥ 2`. The theory is
  `TopComb.SimpleTarget.obstructionTheory`; no connectivity of `Y` below `n` is assumed in
  (3.10)–(3.14).
* Coefficients `Hₙ(Y; ℤ)`, with the suffix `_homology`, for `n = m + 1 ≥ 1` and a space `Y` with the
  property `TopComb.HurewiczTarget Y n`. By the Hurewicz theorem it holds for `(n - 1)`-connected
  spaces if `n ≥ 2` (`TopComb.HurewiczTarget.of_connected`), and for path connected spaces with
  commutative fundamental group if `n = 1` (`TopComb.HurewiczTarget.one`). The last case is the case
  `n = 1` of the book, because a path connected space is `1`-simple exactly if its fundamental group
  is commutative, and `π₁(Y) = H₁(Y; ℤ)` in this case.

A `G`-map `a : Xₙ → Y` is an element of `TopComb.RelGCWComplex.SkeletonGMap K n`, a `G`-homotopy `k`
between the restrictions of `a` and `b` to `Xₙ₋₁` is an element of `a.BelowHomotopy b`. The action
is free on `X ∖ A` where this is needed.

The sign conventions are those of the statements for discrete groups. The class of `(I, ∂I)` has the
boundary `[1] - [0]`, the difference cochain satisfies (3.14) as printed, and it is the negative of
the composite of the obstruction cocycle on the relative cylinder with the suspension.

For a discrete group the obstruction cocycles, difference cochains and classes are those of the
theorems for discrete groups (`TopComb.GCW.ObstructionLie.Discrete`), which follow from the ones for
topological groups (`TopComb.GCW.ObstructionLie.DiscreteTheorems`).

The items (3.18)–(3.20) concern spaces without group action. They are the case of the trivial group,
in `TomDieck.ChapterII.Section3Fundamental`.
-/

@[expose] public section

noncomputable section

namespace TomDieck

open CategoryTheory Limits Topology Set TopComb TopComb.RelGCWComplex unitInterval
open TopComb.OrbitProjection TopComb.RelGCWComplex.SkeletonGMap

attribute [local instance] discrete_components pathConnected_component

/-- A finite-dimensional real Lie group is locally path connected. This is the only property of the
manifold structure which is used below. -/
theorem lieGroup_II_3_lie {G : Type} [Group G] [TopologicalSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) : LocallyPathConnectedSpace G := by
  obtain ⟨-, d, cs, -⟩ := hG
  exact ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin d)) G

variable {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyPathConnectedSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  {C D : Set X} (K : RelGCWComplex.{0, 0} G C D)

local notation "G₀" => Subgroup.connectedComponentOfOne G

/-! ### Suspension -/

section Suspension

/-- **Display II(3.8)** (p. 114). The signed suspensions `(-1)ⁿ i_* σ` are isomorphisms
`Cₙ(X, A) ≅ Cₙ₊₁(X*, A*)` of modules over the group ring of `G/G₀`, for the relative cylinder
`(X*, A*) = (I, ∂I) × (X, A)`, and they commute with the differentials. -/
theorem display_II_3_8_lie (n : ℕ) :
    (K.signedComponentSuspensionIso ℤ G₀ (n + 1)).hom ≫
        (K.cylinder.componentChains ℤ G₀).d (n + 2) (n + 1) =
      (K.componentChains ℤ G₀).d (n + 1) n ≫ (K.signedComponentSuspensionIso ℤ G₀ n).hom :=
  K.signedComponentSuspensionIso_d ℤ G₀ n

/-- **Display II(3.9)** (p. 114). The suspension isomorphism `𝔥ⁿ_G(X, A; M) ≅ 𝔥ⁿ⁺¹_G(X*, A*; M)` in
every degree. -/
def display_II_3_9_lie (M : Rep.{0} ℤ (G ⧸ Subgroup.connectedComponentOfOne G)) (n : ℕ) :
    K.componentCohomology ℤ G₀ M n ≅ K.cylinder.componentCohomology ℤ G₀ M (n + 1) :=
  K.componentCohomologySuspensionIso ℤ G₀ M n

/-- **Display II(3.9), cochains.** The isomorphism is composition with the inverse of the suspension
of chains. -/
theorem display_II_3_9_cochains_lie (M : Rep.{0} ℤ (G ⧸ Subgroup.connectedComponentOfOne G))
    (n : ℕ) (f : (K.componentChains ℤ G₀).X n ⟶ M) :
    (K.componentCochainsSuspensionIso ℤ G₀ M n).hom f =
      (K.signedComponentSuspensionIso ℤ G₀ n).inv ≫ f :=
  K.componentCochainsSuspensionIso_apply ℤ G₀ M n f

end Suspension

variable {Y : Type} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]

/-! ### Proposition II(3.15) -/

section Extension

variable [Nonempty Y] {n : ℕ} (hfree : ∀ x ∈ C, x ∉ D → MulAction.stabilizer G x = ⊥)
  (hY : ∀ i < n, ∀ y : Y, Subsingleton (HomotopyGroup (Fin i) Y y))

include hfree hY

omit [IsTopologicalGroup G] [LocallyPathConnectedSpace G] in
/-- **Proposition II(3.15)(i)** (p. 118). Every `G`-map `A → Y` into an `(n - 1)`-connected space
extends to `Xₙ`. -/
theorem proposition_II_3_15_extension_lie (f : C(D, Y))
    (hf : ∀ (γ : G) (x : D), f ⟨γ • x.1, K.smul_mem_base γ x.2⟩ = γ • f x) :
    ∃ a : SkeletonGMap K (Y := Y) n, a.baseMap = f :=
  K.exists_skeletal_extension hfree hY f hf

omit [IsTopologicalGroup G] [LocallyPathConnectedSpace G] in
/-- **Proposition II(3.15)(ii)** (p. 118). A `G`-homotopy between the restrictions to `A` of two
`G`-maps on `Xₙ` extends to a `G`-homotopy between their restrictions to `Xₙ₋₁`. -/
theorem proposition_II_3_15_homotopy_lie (a b : SkeletonGMap K (Y := Y) n)
    (H : a.baseMap.Homotopy b.baseMap) (hG : ∀ (γ : G) (t : I) (x : D),
      H (t, ⟨γ • x.1, K.smul_mem_base γ x.2⟩) = γ • H (t, x)) :
    ∃ k : a.BelowHomotopy b, ∀ (t : I) (x : D), k.atBase t x = H (t, x) :=
  K.exists_belowHomotopy hfree hY a b H hG

end Extension

/-! ### The two obstruction theories -/

variable (G) in
/-- The obstruction theory with coefficients `πₙ(Y)` over the group ring of `G/G₀`, for a path
connected `n`-simple `G`-space `Y`, `n = d + 2`: the obstruction cocycle `c(a)` of a `G`-map
`a : Xₙ → Y`, the difference cochain `d(a, k, b)`, and their properties. -/
abbrev homotopyTheory [PathConnectedSpace Y] {d : ℕ} (hY : TopologicalSpace.IsNSimple (d + 2) Y)
    (y₀ : Y) : ObstructionTheory G₀ Y (d + 2) :=
  SimpleTarget.obstructionTheory G₀ hY y₀

variable (G) in
/-- The obstruction theory with coefficients `Hₙ(Y; ℤ)` over the group ring of `G/G₀`, for
`n = m + 1 ≥ 1`. -/
abbrev homologyTheory {m : ℕ} (hY : HurewiczTarget Y (m + 1)) :
    ObstructionTheory G₀ Y (m + 1) :=
  HurewiczTarget.obstructionTheory G₀ hY

/-! ### Coefficients in homotopy groups -/

section Homotopy

variable {K} [PathConnectedSpace Y] {d : ℕ} (hY : TopologicalSpace.IsNSimple (d + 2) Y) (y₀ : Y)
  (hfree : ∀ x ∈ C, x ∉ D → MulAction.stabilizer G x = ⊥)
  {a b c : SkeletonGMap K (Y := Y) (d + 2)}

/-- **The coefficients** (p. 115). The group `πₙ(Y)`, on which the coset of `g` acts by the map
induced by the translation `y ↦ g y`. -/
theorem coefficients_II_3_10_lie (g : G) :
    (homotopyTheory G hY y₀).coeff.ρ (g : G ⧸ G₀) = (SimpleTarget.homotopyRep G hY y₀).ρ g :=
  homotopyCoefficients_ρ G₀ hY y₀ g

/-- **The obstruction cochain** (p. 116). On the class of a map of pairs
`ς : (Dⁿ⁺¹, Sⁿ) → (Xₙ₊₁, Xₙ)`, in particular of a characteristic map, the value of `c(a)` is the
class of `a ∘ ς` on `Sⁿ`. -/
theorem display_II_3_11_value_lie (a : SkeletonGMap K (Y := Y) (d + 2))
    (ς : TauCeti.diskBoundaryPair.{0} (d + 3) ⟶ K.filteredPair (d + 3)) :
    ((homotopyTheory G hY y₀).cochain a).hom.toLinearMap (K.classOfDisk ς) =
      HomotopyObstruction.rimValue hY y₀ (P := K.filteredPair (d + 3)) a.toFun ς :=
  HomotopyObstruction.cochain_classOfDisk G₀ hY y₀ a ς

/-- **The difference cochain, cellular description** (p. 117). On the class of a map of pairs
`ς : (Dⁿ, Sⁿ⁻¹) → (Xₙ, Xₙ₋₁)`, in particular of a characteristic map, the value of `d(a, k, b)` is
the class of the map given by `a ∘ ς`, `k ∘ (id × ς)` and `b ∘ ς` on `∂I × Dⁿ ∪ I × Sⁿ⁻¹`, read on
`Sⁿ`. -/
theorem difference_II_3_value_lie (k : a.BelowHomotopy b)
    (ς : TauCeti.diskBoundaryPair.{0} (d + 2) ⟶ K.filteredPair (d + 2)) :
    ((homotopyTheory G hY y₀).difference k).hom.toLinearMap (K.classOfDisk ς) =
      HomotopyObstruction.prismValue hY y₀
        (HomotopyObstruction.alongDisk (HomotopyObstruction.prismMap k) ς) :=
  HomotopyObstruction.difference_disk hY y₀ G₀ k ς

/-- **Theorem II(3.10), the class** (p. 115). The class of the obstruction cocycle depends only on
the `G`-homotopy class of the restriction of the map to `Xₙ₋₁`. -/
theorem theorem_II_3_10_wellDefined_lie (k : a.BelowHomotopy b) :
    (homotopyTheory G hY y₀).obstructionClass a = (homotopyTheory G hY y₀).obstructionClass b :=
  (homotopyTheory G hY y₀).obstructionClass_eq_of_belowHomotopy k

/-- **Theorem II(3.10), evaluation**. The obstruction map on the image of `[Xₙ, Y]_G` in
`[Xₙ₋₁, Y]_G` is computed by any `G`-map on `Xₙ`. -/
theorem theorem_II_3_10_apply_lie (a : SkeletonGMap K (Y := Y) (d + 2)) :
    (homotopyTheory G hY y₀).onRange (m := d + 1)
      ⟨Quotient.mk (K.skeletalSetoid Y (d + 1)) (restrictSucc (n := d + 1) a),
      Quotient.mk (K.skeletalSetoid Y (d + 2)) a, rfl⟩ =
        (homotopyTheory G hY y₀).obstructionClass a :=
  (homotopyTheory G hY y₀).onRange_restriction (m := d + 1) a

include hfree in
/-- **Theorem II(3.10)** (p. 115). For free action on `X ∖ A` the sequence
`[Xₙ₊₁, Y]_G → Im([Xₙ, Y]_G → [Xₙ₋₁, Y]_G) → 𝔥ⁿ⁺¹_G(X, A; πₙ Y)` is exact. -/
theorem theorem_II_3_10_lie (q : Set.range (K.skeletalRestriction Y (d + 1))) :
    (homotopyTheory G hY y₀).onRange (m := d + 1) q = 0 ↔
      q ∈ Set.range (K.restrictionToRange Y (d + 1)) :=
  (homotopyTheory G hY y₀).onRange_exact (m := d + 1) (K.isotropy_eq_bot_of_free hfree _)
    (K.isotropy_eq_bot_of_free hfree _) q

include hfree in
/-- **Theorem II(3.10), representatives**. The class of `a` vanishes if and only if the restriction
of `a` to `Xₙ₋₁` extends to a `G`-map on `Xₙ₊₁`. -/
theorem theorem_II_3_10_representative_lie (a : SkeletonGMap K (Y := Y) (d + 2)) :
    (homotopyTheory G hY y₀).obstructionClass a = 0 ↔
      ∃ b : SkeletonGMap K (Y := Y) (d + 2 + 1), a.EqOnBelow b.restrictSucc :=
  (homotopyTheory G hY y₀).obstructionClass_eq_zero_iff (K.isotropy_eq_bot_of_free hfree _)
    (K.isotropy_eq_bot_of_free hfree _) a

/-- **Theorem II(3.10), naturality in the complex**. -/
theorem theorem_II_3_10_precomp_lie {X' : Type} [TopologicalSpace X'] [MulAction G X']
    [ContinuousSMul G X'] {C' D' : Set X'} {K' : RelGCWComplex.{0, 0} G C' D'}
    (a : SkeletonGMap K (Y := Y) (d + 2)) (f : CellularGMap K' K) :
    f.componentCohomologyMap ℤ G₀ (homotopyTheory G hY y₀).coeff (d + 2 + 1)
      ((homotopyTheory G hY y₀).obstructionClass a) =
      (homotopyTheory G hY y₀).obstructionClass (a.precomp f) :=
  (homotopyTheory G hY y₀).obstructionClass_precomp a f

/-- **Theorem II(3.10), naturality in the target**. -/
theorem theorem_II_3_10_postcomp_lie {Y' : Type} [TopologicalSpace Y'] [PathConnectedSpace Y']
    [MulAction G Y'] [ContinuousSMul G Y'] (hY' : TopologicalSpace.IsNSimple (d + 2) Y') (y₁ : Y')
    (f : C(Y, Y')) (hf : ∀ (g : G) y, f (g • y) = g • f y)
    (a : SkeletonGMap K (Y := Y) (d + 2)) :
    K.componentCoefficientMap ℤ (SimpleTarget.obstructionTheoryMorphism (N := G₀) hY y₀ hY' y₁ f
      hf).map (d + 2 + 1)
        ((homotopyTheory G hY y₀).obstructionClass a) =
      (homotopyTheory G hY' y₁).obstructionClass (SkeletonGMap.postcomp K a f hf) :=
  (SimpleTarget.obstructionTheoryMorphism (N := G₀) hY y₀ hY' y₁ f hf).obstructionClass_postcomp a

include hfree in
/-- **Display II(3.11)** (pp. 115–116). For free action on `X ∖ A` a `G`-map on `Xₙ` extends to
`Xₙ₊₁` if and only if its obstruction cocycle vanishes. -/
theorem display_II_3_11_lie (a : SkeletonGMap K (Y := Y) (d + 2)) :
    (homotopyTheory G hY y₀).cochain a = 0 ↔ a.Extendable :=
  (homotopyTheory G hY y₀).cochain_eq_zero_iff (K.isotropy_eq_bot_of_free hfree _) a

/-- **Display II(3.11), homotopy invariance** (p. 115). The obstruction cochain depends only on the
`G`-homotopy class of a map on `Xₙ`. -/
theorem display_II_3_11_homotopy_lie (F : a.toFun.Homotopy b.toFun) (hF : a.IsEquivariant b F) :
    (homotopyTheory G hY y₀).cochain a = (homotopyTheory G hY y₀).cochain b :=
  (homotopyTheory G hY y₀).cochain_eq_of_homotopy F hF

/-- **Display II(3.11), naturality in the complex**. -/
theorem display_II_3_11_precomp_lie {X' : Type} [TopologicalSpace X'] [MulAction G X']
    [ContinuousSMul G X'] {C' D' : Set X'} {K' : RelGCWComplex.{0, 0} G C' D'}
    (a : SkeletonGMap K (Y := Y) (d + 2)) (f : CellularGMap K' K) :
    (homotopyTheory G hY y₀).cochain (a.precomp f) = f.componentMapApp ℤ G₀ (d + 2 + 1) ≫
      (homotopyTheory G hY y₀).cochain a :=
  (homotopyTheory G hY y₀).cochain_precomp a f

/-- **Lemma II(3.12)** (p. 116). The obstruction cochain is a cocycle. -/
theorem lemma_II_3_12_lie (a : SkeletonGMap K (Y := Y) (d + 2)) :
    (K.componentCochains ℤ G₀ (homotopyTheory G hY y₀).coeff).d (d + 2 + 1) (d + 2 + 2)
      ((homotopyTheory G hY y₀).cochain a) = 0 :=
  (homotopyTheory G hY y₀).d_cochain a

/-- **The difference cochain** (p. 117). It is the obstruction cocycle of the map on the relative
cylinder given by `a`, `b` and `k`, carried back by the suspension of chains. -/
theorem difference_II_3_suspension_lie (k : a.BelowHomotopy b)
    (f : SkeletonGMap K.cylinder (Y := Y) (d + 2)) (hf : k.Traces f) :
    (homotopyTheory G hY y₀).difference k =
      -((K.componentSuspensionIso ℤ G₀ (d + 2)).hom ≫ (homotopyTheory G hY y₀).cochain f) :=
  (homotopyTheory G hY y₀).difference_cylinder k f hf

/-- **Proposition II(3.13)(i)** (p. 117). The difference cochain vanishes if the homotopy on `Xₙ₋₁`
extends to a `G`-homotopy from `a` to `b`, in particular for a constant homotopy. -/
theorem proposition_II_3_13_refl_lie (k : a.BelowHomotopy b) (F : a.toFun.Homotopy b.toFun)
    (hG : a.IsEquivariant b F) (hF : k.Extends F) : (homotopyTheory G hY y₀).difference k = 0 :=
  (homotopyTheory G hY y₀).difference_eq_zero k F hG hF

/-- **Proposition II(3.13)(ii)** (p. 117). Concatenation of homotopies. -/
theorem proposition_II_3_13_trans_lie (k : a.BelowHomotopy b) (l : b.BelowHomotopy c) :
    (homotopyTheory G hY y₀).difference (k.trans l) =
      (homotopyTheory G hY y₀).difference k + (homotopyTheory G hY y₀).difference l :=
  (homotopyTheory G hY y₀).difference_trans k l

/-- **Proposition II(3.13)(iii)** (p. 117). Reversal of a homotopy. -/
theorem proposition_II_3_13_symm_lie (k : a.BelowHomotopy b) :
    (homotopyTheory G hY y₀).difference k.symm = -(homotopyTheory G hY y₀).difference k :=
  (homotopyTheory G hY y₀).difference_symm k

include hfree in
/-- **Proposition II(3.13)(iv)** (p. 117). Given `a`, the homotopy `k` on `Xₙ₋₁` and a cochain `e`,
there is a `G`-map `b'` which agrees with `b` on `Xₙ₋₁` such that `d(a, k, b') = e`. -/
theorem proposition_II_3_13_realization_lie (k : a.BelowHomotopy b)
    (e : (K.componentChains ℤ G₀).X (d + 2) ⟶ (homotopyTheory G hY y₀).coeff) :
    ∃ b' : SkeletonGMap K (Y := Y) (d + 2), b'.EqOnBelow b ∧
      ∃ k' : a.BelowHomotopy b', (∀ z, k'.homotopy z = k.homotopy z) ∧
        (homotopyTheory G hY y₀).difference k' = e :=
  (homotopyTheory G hY y₀).realize (K.isotropy_eq_bot_of_free hfree _) k e

/-- **Lemma II(3.14)** (p. 118). `δ d(a, k, b) = c(a) - c(b)`. -/
theorem lemma_II_3_14_lie (k : a.BelowHomotopy b) :
    (K.componentCochains ℤ G₀ (homotopyTheory G hY y₀).coeff).d (d + 2) (d + 2 + 1)
      ((homotopyTheory G hY y₀).difference k) =
      (homotopyTheory G hY y₀).cochain a - (homotopyTheory G hY y₀).cochain b :=
  (homotopyTheory G hY y₀).d_difference k

/-- **The element** `γ(a, k, b)` (p. 120). The suspension isomorphism (3.9) carries it to the
obstruction class of the map on the relative cylinder given by `a`, `b` and `k`, up to the sign
`(-1)ⁿ⁺¹`. The sign is the one of the chain map in (3.8) together with the one in the difference
cochain. -/
theorem display_II_3_16_suspension_lie (k : a.BelowHomotopy b) (ha : a.Extendable)
    (hb : b.Extendable) (f : SkeletonGMap K.cylinder (Y := Y) (d + 2)) (hf : k.Traces f) :
    (display_II_3_9_lie K (homotopyTheory G hY y₀).coeff (d + 2)).hom
      ((homotopyTheory G hY y₀).gamma k ha hb) =
      if (d + 1) % 2 = 0 then (homotopyTheory G hY y₀).obstructionClass f else
        -(homotopyTheory G hY y₀).obstructionClass f :=
  (homotopyTheory G hY y₀).suspension_gamma (m := d + 1) k ha hb f hf

/-- **Proposition II(3.16)(i)** (p. 120). -/
theorem proposition_II_3_16_refl_lie (ha : a.Extendable) :
    (homotopyTheory G hY y₀).gamma (BelowHomotopy.constant (a := a) (b := a) fun _ _ ↦ rfl)
      ha ha = 0 :=
  (homotopyTheory G hY y₀).gamma_refl ha

/-- **Proposition II(3.16)(ii)** (p. 120). -/
theorem proposition_II_3_16_trans_lie (k : a.BelowHomotopy b) (l : b.BelowHomotopy c)
    (ha : a.Extendable) (hb : b.Extendable) (hc : c.Extendable) :
    (homotopyTheory G hY y₀).gamma (k.trans l) ha hc =
      (homotopyTheory G hY y₀).gamma k ha hb + (homotopyTheory G hY y₀).gamma l hb hc :=
  (homotopyTheory G hY y₀).gamma_trans k l ha hb hc

/-- **Proposition II(3.16)(iii)** (p. 120). -/
theorem proposition_II_3_16_symm_lie (k : a.BelowHomotopy b) (ha : a.Extendable)
    (hb : b.Extendable) : (homotopyTheory G hY y₀).gamma k.symm hb ha =
      -(homotopyTheory G hY y₀).gamma k ha hb :=
  (homotopyTheory G hY y₀).gamma_symm k ha hb

include hfree in
/-- **Proposition II(3.16)(iv), homotopies on** `Xₙ₋₁` (p. 120). Every class is realized against a
fixed extendable map, with the prescribed homotopy on `Xₙ₋₁`. -/
theorem proposition_II_3_16_realization_lower_lie (k : a.BelowHomotopy b) (ha : a.Extendable)
    (v : K.componentCohomology ℤ G₀ (homotopyTheory G hY y₀).coeff (d + 2)) :
    ∃ b' : SkeletonGMap K (Y := Y) (d + 2), b'.EqOnBelow b ∧
      ∃ (k' : a.BelowHomotopy b') (hb' : b'.Extendable),
        (∀ z, k'.homotopy z = k.homotopy z) ∧ (homotopyTheory G hY y₀).gamma k' ha hb' = v :=
  (homotopyTheory G hY y₀).exists_gamma_eq (K.isotropy_eq_bot_of_free hfree _)
    (K.isotropy_eq_bot_of_free hfree _) k ha v

/-- **Proposition II(3.16)(v)** (p. 120). Naturality in the target. -/
theorem proposition_II_3_16_postcomp_lie {Y' : Type} [TopologicalSpace Y'] [PathConnectedSpace Y']
    [MulAction G Y'] [ContinuousSMul G Y'] (hY' : TopologicalSpace.IsNSimple (d + 2) Y') (y₁ : Y')
    (f : C(Y, Y')) (hf : ∀ (g : G) y, f (g • y) = g • f y)
    (k : a.BelowHomotopy b) (ha : a.Extendable) (hb : b.Extendable) :
    K.componentCoefficientMap ℤ (SimpleTarget.obstructionTheoryMorphism (N := G₀) hY y₀ hY' y₁ f
      hf).map (d + 2)
        ((homotopyTheory G hY y₀).gamma k ha hb) =
      (homotopyTheory G hY' y₁).gamma (k.postcomp f hf)
        (ha.postcomp f hf) (hb.postcomp f hf) :=
  (SimpleTarget.obstructionTheoryMorphism (N := G₀) hY y₀ hY' y₁ f hf).gamma_postcomp k ha hb

/-- **Proposition II(3.16)(vi)** (p. 120). Naturality in the complex. -/
theorem proposition_II_3_16_precomp_lie {X' : Type} [TopologicalSpace X'] [MulAction G X']
    [ContinuousSMul G X'] {C' D' : Set X'} {K' : RelGCWComplex.{0, 0} G C' D'}
    (k : a.BelowHomotopy b) (ha : a.Extendable) (hb : b.Extendable) (f : CellularGMap K' K) :
    f.componentCohomologyMap ℤ G₀ (homotopyTheory G hY y₀).coeff (d + 2)
      ((homotopyTheory G hY y₀).gamma k ha hb) =
      (homotopyTheory G hY y₀).gamma (k.precomp f) (ha.precomp f) (hb.precomp f) :=
  (homotopyTheory G hY y₀).gamma_precomp k ha hb f

section Connected

variable (hc : ∀ k < d + 2, ∀ y : Y, Subsingleton (HomotopyGroup (Fin k) Y y))

include hfree hc

/-- **The primary obstruction** (p. 119). For free action on `X ∖ A` and an `(n - 1)`-connected `Y`
the obstruction class of an extension of `f : A → Y` to `Xₙ` depends only on the `G`-homotopy class
of `f`. -/
theorem primary_II_3_homotopy_lie (f g : C(D, Y))
    (hf : ∀ (γ : G) (x : D), f ⟨γ • x.1, K.smul_mem_base γ x.2⟩ = γ • f x)
    (hg : ∀ (γ : G) (x : D), g ⟨γ • x.1, K.smul_mem_base γ x.2⟩ = γ • g x)
    (H : f.Homotopy g) (hG : ∀ (γ : G) (t : I) (x : D),
      H (t, ⟨γ • x.1, K.smul_mem_base γ x.2⟩) = γ • H (t, x)) :
    (homotopyTheory G hY y₀).primaryObstruction K hfree hc f hf =
      (homotopyTheory G hY y₀).primaryObstruction K hfree hc g hg :=
  (homotopyTheory G hY y₀).primaryObstruction_eq_of_homotopy hfree hc f g hf hg H hG

/-- **The primary obstruction, exactness** (pp. 119–120). A `G`-map `A → Y` extends to `Xₙ₊₁` if and
only if its primary obstruction vanishes, that is, `[Xₙ₊₁, Y]_G → [A, Y]_G → 𝔥ⁿ⁺¹_G(X, A; πₙ Y)` is
exact. -/
theorem primary_II_3_exact_lie (f : C(D, Y))
    (hf : ∀ (γ : G) (x : D), f ⟨γ • x.1, K.smul_mem_base γ x.2⟩ = γ • f x) :
    (homotopyTheory G hY y₀).primaryObstruction K hfree hc f hf = 0 ↔
      ∃ b : SkeletonGMap K (Y := Y) (d + 2 + 1), b.baseMap = f :=
  (homotopyTheory G hY y₀).primaryObstruction_eq_zero_iff hfree hc f hf

/-- **The primary obstruction, naturality in the complex** (p. 120). For a cellular `G`-map
`f : (X', A') → (X, A)` one has `f^* γ[φ] = γ[φ ∘ f|A']`. -/
theorem primary_II_3_precomp_lie {X' : Type} [TopologicalSpace X'] [MulAction G X']
    [ContinuousSMul G X'] {C' D' : Set X'} {K' : RelGCWComplex.{0, 0} G C' D'}
    (hfree' : ∀ x ∈ C', x ∉ D' → MulAction.stabilizer G x = ⊥) (f : CellularGMap K' K)
    (φ : C(D, Y)) (hφ : ∀ (γ : G) (x : D), φ ⟨γ • x.1, K.smul_mem_base γ x.2⟩ = γ • φ x)
    (ψ : C(D', Y)) (hψ : ∀ (γ : G) (x : D'), ψ ⟨γ • x.1, K'.smul_mem_base γ x.2⟩ = γ • ψ x)
    (hb : ∀ (x : D') (hx : x.1 ∈ C'), (f.toFun ⟨x.1, hx⟩ : X) ∈ D)
    (h : ∀ (x : D') (hx : x.1 ∈ C'), ψ x = φ ⟨f.toFun ⟨x.1, hx⟩, hb x hx⟩) :
    f.componentCohomologyMap ℤ G₀ (homotopyTheory G hY y₀).coeff (d + 2 + 1)
        ((homotopyTheory G hY y₀).primaryObstruction K hfree hc φ hφ) =
      (homotopyTheory G hY y₀).primaryObstruction K' hfree' hc ψ hψ :=
  (homotopyTheory G hY y₀).primaryObstruction_precomp hfree hc hfree' f φ hφ ψ hψ hb h

/-- **The primary obstruction, naturality in the target** (p. 120). For a `G`-map `f : Y → Y'` one
has `f_* γ[φ] = γ[f ∘ φ]`. -/
theorem primary_II_3_postcomp_lie {Y' : Type} [TopologicalSpace Y'] [PathConnectedSpace Y']
    [MulAction G Y'] [ContinuousSMul G Y'] (hY' : TopologicalSpace.IsNSimple (d + 2) Y') (y₁ : Y')
    (f : C(Y, Y')) (hf : ∀ (g : G) y, f (g • y) = g • f y)
    (hc' : ∀ k < d + 2, ∀ y : Y', Subsingleton (HomotopyGroup (Fin k) Y' y))
    (φ : C(D, Y)) (hφ : ∀ (γ : G) (x : D), φ ⟨γ • x.1, K.smul_mem_base γ x.2⟩ = γ • φ x) :
    K.componentCoefficientMap ℤ (SimpleTarget.obstructionTheoryMorphism (N := G₀) hY y₀ hY' y₁ f
      hf).map (d + 2 + 1)
        ((homotopyTheory G hY y₀).primaryObstruction K hfree hc φ hφ) =
      (homotopyTheory G hY' y₁).primaryObstruction K hfree hc' (f.comp φ)
        (fun γ x ↦ (congrArg f (hφ γ x)).trans (hf γ _)) :=
  (SimpleTarget.obstructionTheoryMorphism (N := G₀) hY y₀ hY' y₁ f hf).primaryObstruction_postcomp
    hfree hc hc' φ hφ

/-- **Proposition II(3.16)(iv)** (p. 120). Given an extendable `a` on `Xₙ`, a `G`-homotopy `H` on
`A` from the restriction of `a` to `φ`, and a class `v`, there is a `G`-map `b` on `Xₙ` with
restriction `φ` such that `γ(a, H, b) = v`. -/
theorem proposition_II_3_16_realization_lie (ha : a.Extendable) (φ : C(D, Y))
    (hφ : ∀ (γ : G) (x : D), φ ⟨γ • x.1, K.smul_mem_base γ x.2⟩ = γ • φ x)
    (H : a.baseMap.Homotopy φ) (hG : ∀ (γ : G) (t : I) (x : D),
      H (t, ⟨γ • x.1, K.smul_mem_base γ x.2⟩) = γ • H (t, x))
    (v : K.componentCohomology ℤ G₀ (homotopyTheory G hY y₀).coeff (d + 2)) :
    ∃ b : SkeletonGMap K (Y := Y) (d + 2), b.baseMap = φ ∧
      ∃ (k : a.BelowHomotopy b) (hb : b.Extendable),
        (∀ t x, k.atBase t x = H (t, x)) ∧ (homotopyTheory G hY y₀).gamma k ha hb = v :=
  (homotopyTheory G hY y₀).exists_gamma_eq_of_base hfree hc ha φ hφ H hG v

/-- **The element** `γ(a, k, b)` (p. 120). It depends only on the restriction of the homotopy `k` to
`A`. -/
theorem proposition_II_3_16_base_lie (k l : a.BelowHomotopy b) (ha : a.Extendable)
    (hb : b.Extendable) (h : ∀ t x, k.atBase t x = l.atBase t x) :
    (homotopyTheory G hY y₀).gamma k ha hb = (homotopyTheory G hY y₀).gamma l ha hb :=
  (homotopyTheory G hY y₀).gamma_eq_of_atBase hfree hc k l ha hb h

/-- **Proposition II(3.16), vanishing** (p. 120). `γ(a, k, b) = 0` if and only if the restriction of
`k` to `A` extends to a `G`-homotopy from `a` to `b` on `Xₙ`. -/
theorem proposition_II_3_16_zero_lie (k : a.BelowHomotopy b) (ha : a.Extendable)
    (hb : b.Extendable) :
    (homotopyTheory G hY y₀).gamma k ha hb = 0 ↔
      ∃ F : a.toFun.Homotopy b.toFun, a.IsEquivariant b F ∧
      ∀ (t : I) (x : D), F (t, ⟨x.1, K.base_subset_skeletonLT _ x.2⟩) = k.atBase t x :=
  (homotopyTheory G hY y₀).gamma_eq_zero_iff hfree hc k ha hb

/-- **Theorem II(3.17)** (p. 120). Let `(X, A)` have dimension at most `n`, let `Y` be
`(n - 1)`-connected and let `G` act freely on `X ∖ A`. For a fixed `G`-map `a` on `X = Xₙ` the
assignment `[b] ↦ γ(a, b)` is a bijection from the set of `G`-homotopy classes relative to `A` of
`G`-maps which agree with `a` on `A` onto `𝔥ⁿ_G(X, A; πₙ Y)`. The element `γ(a, b)` is computed by
any `G`-homotopy on `Xₙ₋₁` which is constant on `A`. -/
theorem theorem_II_3_17_lie (hX : C ⊆ K.skeletonLT (d + 2 + 1))
    (a : SkeletonGMap K (Y := Y) (d + 2)) :
    ∃ Φ : a.RelativeClasses ≃ K.componentCohomology ℤ G₀ (homotopyTheory G hY y₀).coeff (d + 2),
      ∀ (b : SkeletonGMap K (Y := Y) (d + 2)) (e : a.baseMap = b.baseMap)
        (k : a.BelowHomotopy b), (∀ t x, k.atBase t x = a.baseMap x) →
        Φ (a.relativeClass b e) =
          (homotopyTheory G hY y₀).gamma k (extendable_of_subset hX a)
            (extendable_of_subset hX b) := by
  obtain ⟨Φ, hΦ⟩ := (homotopyTheory G hY y₀).exists_relativeClassification hfree hc hX a
  exact ⟨Φ, fun b e k hk ↦ (hΦ b e).trans ((homotopyTheory G hY y₀).relativeGamma_eq hfree hc _ _
    e k hk)⟩

/-- **Theorem II(3.17), complexes with cells of higher dimension**. The classes relative to `A` of
the `G`-maps on `Xₙ` which extend to `Xₙ₊₁` and agree with `a` on `A` correspond to
`𝔥ⁿ_G(X, A; πₙ Y)`. -/
theorem theorem_II_3_17_image_lie (ha : a.Extendable) :
    ∃ Φ : a.ExtendableClasses ≃ K.componentCohomology ℤ G₀ (homotopyTheory G hY y₀).coeff (d + 2),
      ∀ b : {b : SkeletonGMap K (Y := Y) (d + 2) // b.baseMap = a.baseMap ∧ b.Extendable},
        Φ (Quotient.mk a.extendableSetoid b) =
          (homotopyTheory G hY y₀).relativeGamma hfree hc ha b.2.2 b.2.1.symm :=
  (homotopyTheory G hY y₀).exists_classification hfree hc ha

end Connected

end Homotopy

/-! ### Coefficients in homology groups -/

section Homology

variable {K} {m : ℕ} (hY : HurewiczTarget Y (m + 1))
  (hfree : ∀ x ∈ C, x ∉ D → MulAction.stabilizer G x = ⊥)
  {a b c : SkeletonGMap K (Y := Y) (m + 1)}

/-- **The obstruction cochain** (p. 116), homology coefficients. The value on the class of the
characteristic map of a cell is the class of the attaching map followed by `a`. -/
theorem display_II_3_11_value_lie_homology (a : SkeletonGMap K (Y := Y) (m + 1))
    (j : K.cell (m + 2)) :
    ((homologyTheory G hY).cochain a).hom.toLinearMap
      (K.classOfDisk (K.translatedDisk (m + 2) j 1)) =
      TopComb.sphereValue (a.onAttachingSphere j) :=
  HomologyObstruction.cochainHom_classOfDisk a j

/-- **Theorem II(3.10), the class** (p. 115), homology coefficients. The class of the obstruction
cocycle depends only on the `G`-homotopy class of the restriction of the map to `Xₙ₋₁`. -/
theorem theorem_II_3_10_wellDefined_lie_homology (k : a.BelowHomotopy b) :
    (homologyTheory G hY).obstructionClass a = (homologyTheory G hY).obstructionClass b :=
  (homologyTheory G hY).obstructionClass_eq_of_belowHomotopy k

/-- **Theorem II(3.10), evaluation**, homology coefficients. The obstruction map on the image of
`[Xₙ, Y]_G` in `[Xₙ₋₁, Y]_G` is computed by any `G`-map on `Xₙ`. -/
theorem theorem_II_3_10_apply_lie_homology (a : SkeletonGMap K (Y := Y) (m + 1)) :
    (homologyTheory G hY).onRange (m := m) ⟨Quotient.mk (K.skeletalSetoid Y m)
      (restrictSucc (n := m) a),
      Quotient.mk (K.skeletalSetoid Y (m + 1)) a, rfl⟩ = (homologyTheory G hY).obstructionClass a :=
  (homologyTheory G hY).onRange_restriction (m := m) a

include hfree in
/-- **Theorem II(3.10)** (p. 115), homology coefficients. For free action on `X ∖ A` the sequence
`[Xₙ₊₁, Y]_G → Im([Xₙ, Y]_G → [Xₙ₋₁, Y]_G) → 𝔥ⁿ⁺¹_G(X, A; Hₙ Y)` is exact. -/
theorem theorem_II_3_10_lie_homology [Nonempty Y] (q : Set.range (K.skeletalRestriction Y m)) :
    (homologyTheory G hY).onRange (m := m) q = 0 ↔ q ∈ Set.range (K.restrictionToRange Y m) :=
  (homologyTheory G hY).onRange_exact (m := m) (K.isotropy_eq_bot_of_free hfree _)
    (K.isotropy_eq_bot_of_free hfree _) q

include hfree in
/-- **Theorem II(3.10), representatives**, homology coefficients. The class of `a` vanishes if and
only if the restriction of `a` to `Xₙ₋₁` extends to a `G`-map on `Xₙ₊₁`. -/
theorem theorem_II_3_10_representative_lie_homology [Nonempty Y]
    (a : SkeletonGMap K (Y := Y) (m + 1)) :
    (homologyTheory G hY).obstructionClass a = 0 ↔
      ∃ b : SkeletonGMap K (Y := Y) (m + 1 + 1), a.EqOnBelow b.restrictSucc :=
  (homologyTheory G hY).obstructionClass_eq_zero_iff (K.isotropy_eq_bot_of_free hfree _)
    (K.isotropy_eq_bot_of_free hfree _) a

/-- **Theorem II(3.10), naturality in the complex**, homology coefficients. -/
theorem theorem_II_3_10_precomp_lie_homology {X' : Type} [TopologicalSpace X'] [MulAction G X']
    [ContinuousSMul G X'] {C' D' : Set X'} {K' : RelGCWComplex.{0, 0} G C' D'}
    (a : SkeletonGMap K (Y := Y) (m + 1)) (f : CellularGMap K' K) :
    f.componentCohomologyMap ℤ G₀ (homologyTheory G hY).coeff (m + 1 + 1)
      ((homologyTheory G hY).obstructionClass a) =
      (homologyTheory G hY).obstructionClass (a.precomp f) :=
  (homologyTheory G hY).obstructionClass_precomp a f

/-- **Theorem II(3.10), naturality in the target**, homology coefficients. -/
theorem theorem_II_3_10_postcomp_lie_homology {Y' : Type} [TopologicalSpace Y'] [MulAction G Y']
    [ContinuousSMul G Y'] (hY' : HurewiczTarget Y' (m + 1)) (f : C(Y, Y'))
    (hf : ∀ (g : G) y, f (g • y) = g • f y)
    (a : SkeletonGMap K (Y := Y) (m + 1)) :
    K.componentCoefficientMap ℤ (HurewiczTarget.obstructionTheoryMorphism (N := G₀) hY hY' f
      hf).map (m + 1 + 1)
        ((homologyTheory G hY).obstructionClass a) =
      (homologyTheory G hY').obstructionClass (SkeletonGMap.postcomp K a f hf) :=
  (HurewiczTarget.obstructionTheoryMorphism (N := G₀) hY hY' f hf).obstructionClass_postcomp a

include hfree in
/-- **Display II(3.11)** (pp. 115–116), homology coefficients. For free action on `X ∖ A` a `G`-map
on `Xₙ` extends to `Xₙ₊₁` if and only if its obstruction cocycle vanishes. -/
theorem display_II_3_11_lie_homology (a : SkeletonGMap K (Y := Y) (m + 1)) :
    (homologyTheory G hY).cochain a = 0 ↔ a.Extendable :=
  (homologyTheory G hY).cochain_eq_zero_iff (K.isotropy_eq_bot_of_free hfree _) a

/-- **Display II(3.11), homotopy invariance** (p. 115), homology coefficients. The obstruction
cochain depends only on the `G`-homotopy class of a map on `Xₙ`. -/
theorem display_II_3_11_homotopy_lie_homology (F : a.toFun.Homotopy b.toFun)
    (hF : a.IsEquivariant b F) :
    (homologyTheory G hY).cochain a = (homologyTheory G hY).cochain b :=
  (homologyTheory G hY).cochain_eq_of_homotopy F hF

/-- **Display II(3.11), naturality in the complex**, homology coefficients. -/
theorem display_II_3_11_precomp_lie_homology {X' : Type} [TopologicalSpace X'] [MulAction G X']
    [ContinuousSMul G X'] {C' D' : Set X'} {K' : RelGCWComplex.{0, 0} G C' D'}
    (a : SkeletonGMap K (Y := Y) (m + 1)) (f : CellularGMap K' K) :
    (homologyTheory G hY).cochain (a.precomp f) = f.componentMapApp ℤ G₀ (m + 1 + 1) ≫
      (homologyTheory G hY).cochain a :=
  (homologyTheory G hY).cochain_precomp a f

/-- **Lemma II(3.12)** (p. 116), homology coefficients. The obstruction cochain is a cocycle. -/
theorem lemma_II_3_12_lie_homology (a : SkeletonGMap K (Y := Y) (m + 1)) :
    (K.componentCochains ℤ G₀ (homologyTheory G hY).coeff).d (m + 1 + 1) (m + 1 + 2)
      ((homologyTheory G hY).cochain a) = 0 :=
  (homologyTheory G hY).d_cochain a

/-- **The difference cochain** (p. 117), homology coefficients. It is the obstruction cocycle of the
map on the relative cylinder given by `a`, `b` and `k`, carried back by the suspension of chains. -/
theorem difference_II_3_suspension_lie_homology (k : a.BelowHomotopy b)
    (f : SkeletonGMap K.cylinder (Y := Y) (m + 1)) (hf : k.Traces f) :
    (homologyTheory G hY).difference k =
      -((K.componentSuspensionIso ℤ G₀ (m + 1)).hom ≫ (homologyTheory G hY).cochain f) :=
  (homologyTheory G hY).difference_cylinder k f hf

/-- **Proposition II(3.13)(i)** (p. 117), homology coefficients. The difference cochain vanishes if
the homotopy on `Xₙ₋₁` extends to a `G`-homotopy from `a` to `b`, in particular for a constant
homotopy. -/
theorem proposition_II_3_13_refl_lie_homology (k : a.BelowHomotopy b) (F : a.toFun.Homotopy b.toFun)
    (hG : a.IsEquivariant b F) (hF : k.Extends F) : (homologyTheory G hY).difference k = 0 :=
  (homologyTheory G hY).difference_eq_zero k F hG hF

/-- **Proposition II(3.13)(ii)** (p. 117), homology coefficients. Concatenation of homotopies. -/
theorem proposition_II_3_13_trans_lie_homology (k : a.BelowHomotopy b) (l : b.BelowHomotopy c) :
    (homologyTheory G hY).difference (k.trans l) =
      (homologyTheory G hY).difference k + (homologyTheory G hY).difference l :=
  (homologyTheory G hY).difference_trans k l

/-- **Proposition II(3.13)(iii)** (p. 117), homology coefficients. Reversal of a homotopy. -/
theorem proposition_II_3_13_symm_lie_homology (k : a.BelowHomotopy b) :
    (homologyTheory G hY).difference k.symm = -(homologyTheory G hY).difference k :=
  (homologyTheory G hY).difference_symm k

include hfree in
/-- **Proposition II(3.13)(iv)** (p. 117), homology coefficients. Given `a`, the homotopy `k` on
`Xₙ₋₁` and a cochain `e`, there is a `G`-map `b'` which agrees with `b` on `Xₙ₋₁` such that
`d(a, k, b') = e`. -/
theorem proposition_II_3_13_realization_lie_homology [Nonempty Y] (k : a.BelowHomotopy b)
    (e : (K.componentChains ℤ G₀).X (m + 1) ⟶ (homologyTheory G hY).coeff) :
    ∃ b' : SkeletonGMap K (Y := Y) (m + 1), b'.EqOnBelow b ∧
      ∃ k' : a.BelowHomotopy b', (∀ z, k'.homotopy z = k.homotopy z) ∧
        (homologyTheory G hY).difference k' = e :=
  (homologyTheory G hY).realize (K.isotropy_eq_bot_of_free hfree _) k e

/-- **Lemma II(3.14)** (p. 118), homology coefficients. `δ d(a, k, b) = c(a) - c(b)`. -/
theorem lemma_II_3_14_lie_homology (k : a.BelowHomotopy b) :
    (K.componentCochains ℤ G₀ (homologyTheory G hY).coeff).d (m + 1) (m + 1 + 1)
      ((homologyTheory G hY).difference k) =
      (homologyTheory G hY).cochain a - (homologyTheory G hY).cochain b :=
  (homologyTheory G hY).d_difference k

/-- **The element** `γ(a, k, b)` (p. 120), homology coefficients. The suspension isomorphism (3.9)
carries it to the obstruction class of the map on the relative cylinder given by `a`, `b` and `k`,
up to the sign `(-1)ⁿ⁺¹`. The sign is the one of the chain map in (3.8) together with the one in the
difference cochain. -/
theorem display_II_3_16_suspension_lie_homology (k : a.BelowHomotopy b) (ha : a.Extendable)
    (hb : b.Extendable) (f : SkeletonGMap K.cylinder (Y := Y) (m + 1)) (hf : k.Traces f) :
    (display_II_3_9_lie K (homologyTheory G hY).coeff (m + 1)).hom
      ((homologyTheory G hY).gamma k ha hb) =
      if (m) % 2 = 0 then (homologyTheory G hY).obstructionClass f else
        -(homologyTheory G hY).obstructionClass f :=
  (homologyTheory G hY).suspension_gamma (m := m) k ha hb f hf

/-- **Proposition II(3.16)(i)** (p. 120), homology coefficients. -/
theorem proposition_II_3_16_refl_lie_homology (ha : a.Extendable) :
    (homologyTheory G hY).gamma (BelowHomotopy.constant (a := a) (b := a) fun _ _ ↦ rfl) ha ha =
      0 :=
  (homologyTheory G hY).gamma_refl ha

/-- **Proposition II(3.16)(ii)** (p. 120), homology coefficients. -/
theorem proposition_II_3_16_trans_lie_homology (k : a.BelowHomotopy b) (l : b.BelowHomotopy c)
    (ha : a.Extendable) (hb : b.Extendable) (hc : c.Extendable) :
    (homologyTheory G hY).gamma (k.trans l) ha hc =
      (homologyTheory G hY).gamma k ha hb + (homologyTheory G hY).gamma l hb hc :=
  (homologyTheory G hY).gamma_trans k l ha hb hc

/-- **Proposition II(3.16)(iii)** (p. 120), homology coefficients. -/
theorem proposition_II_3_16_symm_lie_homology (k : a.BelowHomotopy b) (ha : a.Extendable)
    (hb : b.Extendable) : (homologyTheory G hY).gamma k.symm hb ha =
      -(homologyTheory G hY).gamma k ha hb :=
  (homologyTheory G hY).gamma_symm k ha hb

include hfree in
/-- **Proposition II(3.16)(iv), homotopies on** `Xₙ₋₁` (p. 120), homology coefficients. Every class
is realized against a fixed extendable map, with the prescribed homotopy on `Xₙ₋₁`. -/
theorem proposition_II_3_16_realization_lower_lie_homology [Nonempty Y] (k : a.BelowHomotopy b)
    (ha : a.Extendable)
    (v : K.componentCohomology ℤ G₀ (homologyTheory G hY).coeff (m + 1)) :
    ∃ b' : SkeletonGMap K (Y := Y) (m + 1), b'.EqOnBelow b ∧
      ∃ (k' : a.BelowHomotopy b') (hb' : b'.Extendable),
        (∀ z, k'.homotopy z = k.homotopy z) ∧ (homologyTheory G hY).gamma k' ha hb' = v :=
  (homologyTheory G hY).exists_gamma_eq (K.isotropy_eq_bot_of_free hfree _)
    (K.isotropy_eq_bot_of_free hfree _) k ha v

/-- **Proposition II(3.16)(v)** (p. 120), homology coefficients. Naturality in the target. -/
theorem proposition_II_3_16_postcomp_lie_homology {Y' : Type} [TopologicalSpace Y'] [MulAction G Y']
    [ContinuousSMul G Y'] (hY' : HurewiczTarget Y' (m + 1)) (f : C(Y, Y'))
    (hf : ∀ (g : G) y, f (g • y) = g • f y)
    (k : a.BelowHomotopy b) (ha : a.Extendable) (hb : b.Extendable) :
    K.componentCoefficientMap ℤ (HurewiczTarget.obstructionTheoryMorphism (N := G₀) hY hY' f
      hf).map (m + 1)
        ((homologyTheory G hY).gamma k ha hb) =
      (homologyTheory G hY').gamma (k.postcomp f hf)
        (ha.postcomp f hf) (hb.postcomp f hf) :=
  (HurewiczTarget.obstructionTheoryMorphism (N := G₀) hY hY' f hf).gamma_postcomp k ha hb

/-- **Proposition II(3.16)(vi)** (p. 120), homology coefficients. Naturality in the complex. -/
theorem proposition_II_3_16_precomp_lie_homology {X' : Type} [TopologicalSpace X'] [MulAction G X']
    [ContinuousSMul G X'] {C' D' : Set X'} {K' : RelGCWComplex.{0, 0} G C' D'}
    (k : a.BelowHomotopy b) (ha : a.Extendable) (hb : b.Extendable) (f : CellularGMap K' K) :
    f.componentCohomologyMap ℤ G₀ (homologyTheory G hY).coeff (m + 1)
      ((homologyTheory G hY).gamma k ha hb) =
      (homologyTheory G hY).gamma (k.precomp f) (ha.precomp f) (hb.precomp f) :=
  (homologyTheory G hY).gamma_precomp k ha hb f

section Connected

variable [Nonempty Y]

include hfree

/-- **The primary obstruction** (p. 119), homology coefficients. For free action on `X ∖ A` and an
`(n - 1)`-connected `Y` the obstruction class of an extension of `f : A → Y` to `Xₙ` depends only on
the `G`-homotopy class of `f`. -/
theorem primary_II_3_homotopy_lie_homology (f g : C(D, Y))
    (hf : ∀ (γ : G) (x : D), f ⟨γ • x.1, K.smul_mem_base γ x.2⟩ = γ • f x)
    (hg : ∀ (γ : G) (x : D), g ⟨γ • x.1, K.smul_mem_base γ x.2⟩ = γ • g x)
    (H : f.Homotopy g) (hG : ∀ (γ : G) (t : I) (x : D),
      H (t, ⟨γ • x.1, K.smul_mem_base γ x.2⟩) = γ • H (t, x)) :
    (homologyTheory G hY).primaryObstruction K hfree hY.connected f hf =
      (homologyTheory G hY).primaryObstruction K hfree hY.connected g hg :=
  (homologyTheory G hY).primaryObstruction_eq_of_homotopy hfree hY.connected f g hf hg H hG

/-- **The primary obstruction, exactness** (pp. 119–120), homology coefficients. A `G`-map `A → Y`
extends to `Xₙ₊₁` if and only if its primary obstruction vanishes, that is,
`[Xₙ₊₁, Y]_G → [A, Y]_G → 𝔥ⁿ⁺¹_G(X, A; Hₙ Y)` is exact. -/
theorem primary_II_3_exact_lie_homology (f : C(D, Y))
    (hf : ∀ (γ : G) (x : D), f ⟨γ • x.1, K.smul_mem_base γ x.2⟩ = γ • f x) :
    (homologyTheory G hY).primaryObstruction K hfree hY.connected f hf = 0 ↔
      ∃ b : SkeletonGMap K (Y := Y) (m + 1 + 1), b.baseMap = f :=
  (homologyTheory G hY).primaryObstruction_eq_zero_iff hfree hY.connected f hf

/-- **The primary obstruction, naturality in the complex** (p. 120), homology coefficients. For a
cellular `G`-map `f : (X', A') → (X, A)` one has `f^* γ[φ] = γ[φ ∘ f|A']`. -/
theorem primary_II_3_precomp_lie_homology {X' : Type} [TopologicalSpace X'] [MulAction G X']
    [ContinuousSMul G X'] {C' D' : Set X'} {K' : RelGCWComplex.{0, 0} G C' D'}
    (hfree' : ∀ x ∈ C', x ∉ D' → MulAction.stabilizer G x = ⊥) (f : CellularGMap K' K)
    (φ : C(D, Y)) (hφ : ∀ (γ : G) (x : D), φ ⟨γ • x.1, K.smul_mem_base γ x.2⟩ = γ • φ x)
    (ψ : C(D', Y)) (hψ : ∀ (γ : G) (x : D'), ψ ⟨γ • x.1, K'.smul_mem_base γ x.2⟩ = γ • ψ x)
    (hb : ∀ (x : D') (hx : x.1 ∈ C'), (f.toFun ⟨x.1, hx⟩ : X) ∈ D)
    (h : ∀ (x : D') (hx : x.1 ∈ C'), ψ x = φ ⟨f.toFun ⟨x.1, hx⟩, hb x hx⟩) :
    f.componentCohomologyMap ℤ G₀ (homologyTheory G hY).coeff (m + 1 + 1)
        ((homologyTheory G hY).primaryObstruction K hfree hY.connected φ hφ) =
      (homologyTheory G hY).primaryObstruction K' hfree' hY.connected ψ hψ :=
  (homologyTheory G hY).primaryObstruction_precomp hfree hY.connected hfree' f φ hφ ψ hψ hb h

/-- **The primary obstruction, naturality in the target** (p. 120), homology coefficients. For a
`G`-map `f : Y → Y'` one has `f_* γ[φ] = γ[f ∘ φ]`. -/
theorem primary_II_3_postcomp_lie_homology {Y' : Type} [TopologicalSpace Y'] [Nonempty Y']
    [MulAction G Y'] [ContinuousSMul G Y'] (hY' : HurewiczTarget Y' (m + 1)) (f : C(Y, Y'))
    (hf : ∀ (g : G) y, f (g • y) = g • f y)
    (φ : C(D, Y)) (hφ : ∀ (γ : G) (x : D), φ ⟨γ • x.1, K.smul_mem_base γ x.2⟩ = γ • φ x) :
    K.componentCoefficientMap ℤ (HurewiczTarget.obstructionTheoryMorphism (N := G₀) hY hY' f
      hf).map (m + 1 + 1)
        ((homologyTheory G hY).primaryObstruction K hfree hY.connected φ hφ) =
      (homologyTheory G hY').primaryObstruction K hfree hY'.connected (f.comp φ)
        (fun γ x ↦ (congrArg f (hφ γ x)).trans (hf γ _)) :=
  (HurewiczTarget.obstructionTheoryMorphism (N := G₀) hY hY' f hf).primaryObstruction_postcomp
    hfree hY.connected hY'.connected φ hφ

/-- **Proposition II(3.16)(iv)** (p. 120), homology coefficients. Given an extendable `a` on `Xₙ`, a
`G`-homotopy `H` on `A` from the restriction of `a` to `φ`, and a class `v`, there is a `G`-map `b`
on `Xₙ` with restriction `φ` such that `γ(a, H, b) = v`. -/
theorem proposition_II_3_16_realization_lie_homology (ha : a.Extendable) (φ : C(D, Y))
    (hφ : ∀ (γ : G) (x : D), φ ⟨γ • x.1, K.smul_mem_base γ x.2⟩ = γ • φ x)
    (H : a.baseMap.Homotopy φ) (hG : ∀ (γ : G) (t : I) (x : D),
      H (t, ⟨γ • x.1, K.smul_mem_base γ x.2⟩) = γ • H (t, x))
    (v : K.componentCohomology ℤ G₀ (homologyTheory G hY).coeff (m + 1)) :
    ∃ b : SkeletonGMap K (Y := Y) (m + 1), b.baseMap = φ ∧
      ∃ (k : a.BelowHomotopy b) (hb : b.Extendable),
        (∀ t x, k.atBase t x = H (t, x)) ∧ (homologyTheory G hY).gamma k ha hb = v :=
  (homologyTheory G hY).exists_gamma_eq_of_base hfree hY.connected ha φ hφ H hG v

/-- **The element** `γ(a, k, b)` (p. 120), homology coefficients. It depends only on the restriction
of the homotopy `k` to `A`. -/
theorem proposition_II_3_16_base_lie_homology (k l : a.BelowHomotopy b) (ha : a.Extendable)
    (hb : b.Extendable) (h : ∀ t x, k.atBase t x = l.atBase t x) :
    (homologyTheory G hY).gamma k ha hb = (homologyTheory G hY).gamma l ha hb :=
  (homologyTheory G hY).gamma_eq_of_atBase hfree hY.connected k l ha hb h

/-- **Proposition II(3.16), vanishing** (p. 120), homology coefficients. `γ(a, k, b) = 0` if and
only if the restriction of `k` to `A` extends to a `G`-homotopy from `a` to `b` on `Xₙ`. -/
theorem proposition_II_3_16_zero_lie_homology (k : a.BelowHomotopy b) (ha : a.Extendable)
    (hb : b.Extendable) :
    (homologyTheory G hY).gamma k ha hb = 0 ↔ ∃ F : a.toFun.Homotopy b.toFun, a.IsEquivariant b F ∧
      ∀ (t : I) (x : D), F (t, ⟨x.1, K.base_subset_skeletonLT _ x.2⟩) = k.atBase t x :=
  (homologyTheory G hY).gamma_eq_zero_iff hfree hY.connected k ha hb

/-- **Theorem II(3.17)** (p. 120), homology coefficients. Let `(X, A)` have dimension at most `n`,
let `Y` be `(n - 1)`-connected and let `G` act freely on `X ∖ A`. For a fixed `G`-map `a` on
`X = Xₙ` the assignment `[b] ↦ γ(a, b)` is a bijection from the set of `G`-homotopy classes relative
to `A` of `G`-maps which agree with `a` on `A` onto `𝔥ⁿ_G(X, A; Hₙ Y)`. The element `γ(a, b)` is
computed by any `G`-homotopy on `Xₙ₋₁` which is constant on `A`. -/
theorem theorem_II_3_17_lie_homology (hX : C ⊆ K.skeletonLT (m + 1 + 1))
    (a : SkeletonGMap K (Y := Y) (m + 1)) :
    ∃ Φ : a.RelativeClasses ≃ K.componentCohomology ℤ G₀ (homologyTheory G hY).coeff (m + 1),
      ∀ (b : SkeletonGMap K (Y := Y) (m + 1)) (e : a.baseMap = b.baseMap)
        (k : a.BelowHomotopy b), (∀ t x, k.atBase t x = a.baseMap x) →
        Φ (a.relativeClass b e) =
          (homologyTheory G hY).gamma k (extendable_of_subset hX a)
            (extendable_of_subset hX b) := by
  obtain ⟨Φ, hΦ⟩ := (homologyTheory G hY).exists_relativeClassification hfree hY.connected hX a
  exact ⟨Φ, fun b e k hk ↦ (hΦ b e).trans ((homologyTheory G hY).relativeGamma_eq hfree
    hY.connected _ _ e k hk)⟩

/-- **Theorem II(3.17), complexes with cells of higher dimension**, homology coefficients. The
classes relative to `A` of the `G`-maps on `Xₙ` which extend to `Xₙ₊₁` and agree with `a` on `A`
correspond to `𝔥ⁿ_G(X, A; Hₙ Y)`. -/
theorem theorem_II_3_17_image_lie_homology (ha : a.Extendable) :
    ∃ Φ : a.ExtendableClasses ≃ K.componentCohomology ℤ G₀ (homologyTheory G hY).coeff (m + 1),
      ∀ b : {b : SkeletonGMap K (Y := Y) (m + 1) // b.baseMap = a.baseMap ∧ b.Extendable},
        Φ (Quotient.mk a.extendableSetoid b) =
          (homologyTheory G hY).relativeGamma hfree hY.connected ha b.2.2 b.2.1.symm :=
  (homologyTheory G hY).exists_classification hfree hY.connected ha

end Connected

end Homology

end TomDieck
