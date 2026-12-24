module

public import TopComb.TransformationGroups.ExercisesVOneMaps

/-!
# Exercise V.1: the `O(n)`-spaces over `D³ × S¹` with trivial regular bundle

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
Exercise V.1 (p. 293): `O(n)`-spaces over `X = D³ × S¹` with orbit type `O(n)/O(n - 1)` over
`B = S² × S¹` and `O(n)/O(n - 2)` over the interior.

* `TopComb.trivialBundleSpaceOver`: the product `G/J × Z = G/J ×_{N(J)/J} (N(J)/J × Z)` over `Z`;
  `TopComb.RegularBundleTrivial`, `TopComb.SingularBundleTrivial`: the regular bundle `ρ` over
  `X₁` and the singular bundle `σ` over `B` are trivial, that is, equivalent to products;
* `TopComb.isProper_solidTorus`: every Hausdorff `O(n)`-space over `X` with these orbit types is
  proper (Bredon, p. 255), since `(O(n)/O(n - 1))^{O(n - 2)}` is connected;
* `TopComb.secondClassInvariants_solidTorus_eq`: for the trivial principal `N`-bundle over `X₁`,
  the set `π₀Γ(η|B₁)/Φ₀` of Theorem V.6.1 has at most the two elements of the sections
  `z ↦ [R(1)]` and `z ↦ [R(√z)]` (in `N ⧸ S ≅ S¹`, the maps of degree `0` and `1`): the
  automorphisms of `P` by rotations `R(zᵐ)` change the degree by `2m`;
* `TopComb.equivalent_or_of_regularBundleTrivial`: a space with trivial regular bundle is
  equivalent over `X` to one of the two models `Y(ρ, τ₀)`, `Y(ρ, τ₁)`.
-/

@[expose] public section

noncomputable section

open Set Function MulAction Metric Topology Matrix unitInterval TauCeti

namespace TopComb

attribute [local instance] balancedProductSMulLeft

/-! ### Products -/

section Product

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (J : Subgroup G)
  {Z : Type*} [TopologicalSpace Z]

/-- **The product `G/J × Z` over `Z`**, as the bundle `G/J ×_{N(J)/J} (N(J)/J × Z)` associated
with the trivial principal `N(J)/J`-bundle (Bredon, *Introduction to Compact Transformation
Groups*, Section II.5): the trivial bundle with fiber `G/J` and structure group `N(J)/J`. -/
def trivialBundleSpaceOver (ω : Z → OrbitType G) (hω : ∀ z, ω z = OrbitType.mk J) :
    SpaceOver ω (BalancedProduct (NormalizerQuotient J) (G ⧸ J)
      (TrivialPrincipal (NormalizerQuotient J) Z)) :=
  balancedSpaceOver TrivialPrincipal.hasEquivariantCharts ω hω

theorem trivialBundleSpaceOver_proj (ω : Z → OrbitType G) (hω : ∀ z, ω z = OrbitType.mk J)
    (a : G ⧸ J) (p : TrivialPrincipal (NormalizerQuotient J) Z) :
    (trivialBundleSpaceOver J ω hω).proj (BalancedProduct.mk _ a p) = TrivialPrincipal.proj p :=
  balancedSpaceOver_proj _ _ _ a p

end Product

/-! ### The regular and singular bundles over `D³ × S¹` -/

variable {n : ℕ} (hn : 2 ≤ n)

local notation "Gn" => orthogonalGroup (Fin n) ℝ
local notation "Hn" => orthogonalStabilizer n 2
local notation "Kn" => orthogonalStabilizer n 1
local notation "Nn" => NormalizerQuotient (orthogonalStabilizer n 2)
local notation "Sn" => normalizerInfQuotient (orthogonalStabilizer_two_le_one hn)
local notation "Xr" => solidTorusCollar.regular

theorem solidTorusOrbitType_regular (x : Xr) :
    solidTorusOrbitType n x = OrbitType.mk (orthogonalStabilizer n 2) :=
  orbitType_regular_of_forall_ne solidTorusCollar (solidTorusOrbitType_interior (n := n)) x

variable {W : Type} [TopologicalSpace W] [MulAction (orthogonalGroup (Fin n) ℝ) W]
  [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W] [T2Space W]

/-- **The regular bundle `ρ` is trivial**: the part of `W` over `X₁ = {‖y‖ ≤ 3/4} × S¹` is
equivalent over `X₁` to the product `O(n)/O(n - 2) × X₁`. -/
def RegularBundleTrivial (s : SpaceOver (solidTorusOrbitType n) W) : Prop :=
  (s.restrict Xr).Equivalent
    (trivialBundleSpaceOver (orthogonalStabilizer n 2) _ (solidTorusOrbitType_regular (n := n)))

/-- **The singular bundle `σ` is trivial**: the part of `W` over `B = S² × S¹` is equivalent
over `B` to the product `O(n)/O(n - 1) × B`. -/
def SingularBundleTrivial (s : SpaceOver (solidTorusOrbitType n) W) : Prop :=
  (s.singularPart solidTorusCollar).Equivalent
    (trivialBundleSpaceOver (orthogonalStabilizer n 1) _ (solidTorusOrbitType_boundary (n := n)))

/-! ### Properness -/

include hn in
/-- **Every `O(n)`-space over `D³ × S¹` with these orbit types is proper** (Bredon, *Introduction
to Compact Transformation Groups*, p. 255): `(O(n)/O(n - 1))^{O(n - 2)}` is connected. -/
theorem isProper_solidTorus (s : SpaceOver (solidTorusOrbitType n) W) :
    IsProper.{0, 0, 0, 0} (orthogonalStabilizer_two_le_one hn) solidTorusCollar s := by
  have hHK := orthogonalStabilizer_two_le_one hn
  have hG := isFiniteDimRealLieGroup_orthogonalGroup n
  have hBp : HereditarilyParacompact (I × SolidTorusBoundary) :=
    HereditarilyParacompact.of_metrizableSpace
  have hH := isClosed_orthogonalStabilizer_two hn
  have hK := isClosed_orthogonalStabilizer_one hn
  have hc := isPreconnected_fixedPointsNormalizer_orthogonal hn
  have hset : ((s.part (range solidTorusCollar.collarMap) : Set W)) =
      s.proj ⁻¹' range solidTorusCollar.onI := by
    ext w
    change s.proj w ∈ range solidTorusCollar.collarMap ↔ _
    rw [BoundaryCollar.range_collarMap]
    rfl
  refine isProper_of_isProperTube hHK solidTorusCollar s (s.collarPart solidTorusCollar)
    (Homeomorph.setCongr hset) (fun g w => rfl)
    (fun w => (s.onI_collarPart_proj solidTorusCollar w).symm) ?_
  refine isProperTube_of_isPreconnected hHK _ hG hBp hH hK hc
    (fun u => solidTorusOrbitType_boundary n u) fun z hz => solidTorusOrbitType_interior n _ ?_
  intro b hb
  exact hz (congrArg Prod.snd (solidTorusCollar.injective_onI hb))

/-! ### Automorphisms of the trivial principal bundle -/

section MapAut

variable {N Y : Type*} [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [TopologicalSpace Y]

/-- **The automorphism `(k, y) ↦ (k h(y), y)`** of the trivial principal bundle `N × Y → Y` for a
map `h : Y → N`. -/
def TrivialPrincipal.mapAutHomeomorph (h : C(Y, N)) :
    TrivialPrincipal N Y ≃ₜ TrivialPrincipal N Y where
  toFun p := homeomorph ((homeomorph.symm p).1 * h (homeomorph.symm p).2, (homeomorph.symm p).2)
  invFun p :=
    homeomorph ((homeomorph.symm p).1 * (h (homeomorph.symm p).2)⁻¹, (homeomorph.symm p).2)
  left_inv p := by
    simp only [Homeomorph.symm_apply_apply, mul_inv_cancel_right]
    exact homeomorph.apply_symm_apply p
  right_inv p := by
    simp only [Homeomorph.symm_apply_apply, inv_mul_cancel_right]
    exact homeomorph.apply_symm_apply p
  continuous_toFun := homeomorph.continuous.comp
    (((continuous_fst.comp homeomorph.symm.continuous).mul
      (h.continuous.comp (continuous_snd.comp homeomorph.symm.continuous))).prodMk
      (continuous_snd.comp homeomorph.symm.continuous))
  continuous_invFun := homeomorph.continuous.comp
    (((continuous_fst.comp homeomorph.symm.continuous).mul
      (h.continuous.comp (continuous_snd.comp homeomorph.symm.continuous)).inv).prodMk
      (continuous_snd.comp homeomorph.symm.continuous))

theorem TrivialPrincipal.mapAutHomeomorph_apply (h : C(Y, N)) (k : N) (y : Y) :
    mapAutHomeomorph h (homeomorph (k, y)) = homeomorph (k * h y, y) := by
  change homeomorph ((homeomorph.symm (homeomorph (k, y))).1 * _, _) = _
  rw [Homeomorph.symm_apply_apply]

theorem TrivialPrincipal.mapAutHomeomorph_mem (h : C(Y, N)) :
    mapAutHomeomorph h ∈ bundleAutGroup N (proj : TrivialPrincipal N Y → Y) := by
  refine ⟨fun t p => ?_, fun p => ?_⟩
  · obtain ⟨⟨k, y⟩, rfl⟩ := homeomorph.surjective p
    rw [← homeomorph_mul, mapAutHomeomorph_apply, mapAutHomeomorph_apply, ← homeomorph_mul,
      mul_assoc]
  · obtain ⟨⟨k, y⟩, rfl⟩ := homeomorph.surjective p
    rw [mapAutHomeomorph_apply, proj_homeomorph, proj_homeomorph]

/-- The automorphism `(k, y) ↦ (k h(y), y)` as an element of the automorphism group. -/
def TrivialPrincipal.mapAut (h : C(Y, N)) : bundleAutGroup N (proj : TrivialPrincipal N Y → Y) :=
  ⟨mapAutHomeomorph h, mapAutHomeomorph_mem h⟩

end MapAut

/-! ### `π₀Γ(η|B₁)/Φ₀` for the trivial regular bundle -/

variable (n) in
theorem hasEquivariantCharts_trivialRegular :
    HasEquivariantCharts (NormalizerQuotient (orthogonalStabilizer n 2))
      (TrivialPrincipal.proj : TrivialPrincipal (NormalizerQuotient (orthogonalStabilizer n 2))
        solidTorusCollar.regular → solidTorusCollar.regular) :=
  TrivialPrincipal.hasEquivariantCharts

/-- **The sections `τᵣ` of `η|B₁`** for the trivial principal `N`-bundle over `X₁`: in the
coordinate `N ⧸ S ≅ S¹`, the map `(y, z) ↦ zʳ`. -/
def solidTorusSection (r : ℤ) :
    RegularSections (orthogonalStabilizer_two_le_one hn) solidTorusCollar
      (hasEquivariantCharts_trivialRegular n) :=
  (sectionMapEquiv (orthogonalStabilizer_two_le_one hn) TrivialPrincipal.homeomorph
    TrivialPrincipal.homeomorph_mul TrivialPrincipal.proj_homeomorph).symm
      ((modelLineInv hn).comp (boundaryPow r))

theorem snd_coe_top_solidTorusCollar (b : SolidTorusBoundary) :
    (solidTorusCollar.top b : SolidTorus).2 = b.2 := by
  rw [BoundaryCollar.coe_top_apply, solidTorusCollar_onI]

theorem planeLineCoord_inv_rotationClass_smul (w : Circle) (q : Nn ⧸ Sn) :
    planeLineCoord hn ((rotationClass hn w)⁻¹⁻¹ • q) = w ^ 2 * planeLineCoord hn q := by
  rw [inv_inv, planeLineCoord_rotation_smul]

/-- **`π₀Γ(η|B₁)/Φ₀` has at most two elements** for the trivial regular bundle over `D³ × S¹`:
every class is the class of `τ₀` or of `τ₁`. In `N ⧸ S ≅ S¹`, sections of `η|B₁` are maps
`S² × S¹ → S¹`, classified up to homotopy by their degree `d` along `y₀ × S¹`; the automorphism
`(k, x) ↦ (k R(zᵐ)⁻¹, x)` of `N × X₁` (`z` the `S¹`-coordinate of `x`) changes it to `d - 2m`. -/
theorem secondClassInvariants_solidTorus_eq
    (x : SecondClassInvariants (orthogonalStabilizer_two_le_one hn) solidTorusCollar
      (hasEquivariantCharts_trivialRegular n)) :
    x = Quotient.mk _ (Quotient.mk _ (solidTorusSection hn 0)) ∨
      x = Quotient.mk _ (Quotient.mk _ (solidTorusSection hn 1)) := by
  obtain ⟨y, rfl⟩ := Quotient.exists_rep x
  obtain ⟨s, rfl⟩ := Quotient.exists_rep y
  have hHK := orthogonalStabilizer_two_le_one hn
  set E := sectionMapEquiv hHK (c := solidTorusCollar) (hP := hasEquivariantCharts_trivialRegular n)
    TrivialPrincipal.homeomorph TrivialPrincipal.homeomorph_mul TrivialPrincipal.proj_homeomorph
  let L : C(Nn ⧸ Sn, Circle) := ⟨planeLineCoord hn, continuous_planeLineCoord hn⟩
  let u : C(SolidTorusBoundary, Circle) := L.comp (E s)
  set d := (u.comp boundaryCircle).circleDegree
  set m := d / 2
  let h : C(solidTorusCollar.regular, Nn) :=
    ⟨fun x => (rotationClass hn ((x : SolidTorus).2 ^ (-m)))⁻¹,
      ((continuous_rotationClass hn).comp ((continuous_zpow (-m)).comp
        (continuous_snd.comp continuous_subtype_val))).inv⟩
  let φ := TrivialPrincipal.mapAut h
  let s' := (sectionAction (normalizerInfQuotient hHK)
    (hasEquivariantCharts_regularTop solidTorusCollar
      (hasEquivariantCharts_trivialRegular n)).proj_smul).smul
      (regularTopAut solidTorusCollar (hasEquivariantCharts_trivialRegular n) φ) s
  have hu' : L.comp (E s') =
      boundaryPow (-2 * m) * u := by
    ext1 b
    change planeLineCoord hn (E s' b) = (boundaryPow (-2 * m) * u) b
    rw [sectionMapEquiv_smul hHK _ TrivialPrincipal.homeomorph_mul TrivialPrincipal.proj_homeomorph]
    have ha : autCoord TrivialPrincipal.homeomorph φ (solidTorusCollar.top b) =
        (rotationClass hn (b.2 ^ (-m)))⁻¹ := by
      change (TrivialPrincipal.homeomorph.symm (TrivialPrincipal.mapAutHomeomorph h
        (TrivialPrincipal.homeomorph (1, _)))).1 = _
      rw [TrivialPrincipal.mapAutHomeomorph_apply, Homeomorph.symm_apply_apply, one_mul]
      change (rotationClass hn ((solidTorusCollar.top b : SolidTorus).2 ^ (-m)))⁻¹ = _
      rw [snd_coe_top_solidTorusCollar]
    rw [ha, planeLineCoord_inv_rotationClass_smul, ContinuousMap.mul_apply, boundaryPow_apply,
      ← zpow_natCast, ← _root_.zpow_mul]
    congr 2
    push_cast
    ring
  have hdeg : ((L.comp (E s')).comp
      boundaryCircle).circleDegree = d % 2 := by
    rw [hu', circleDegree_comp_boundaryCircle_mul, circleDegree_boundaryPow]
    omega
  have hrel : ∀ r : ℤ, d % 2 = r →
      (Quotient.mk _ (Quotient.mk _ s) : SecondClassInvariants hHK solidTorusCollar
        (hasEquivariantCharts_trivialRegular n)) =
        Quotient.mk _ (Quotient.mk _ (solidTorusSection hn r)) := by
    intro r hr
    have hhom : (L.comp (E s')).Homotopic
        (boundaryPow r) :=
      homotopic_of_circleDegree_eq (by rw [hdeg, hr, circleDegree_boundaryPow])
    have hE : E s' = (modelLineInv hn).comp (L.comp (E s')) := by
      ext1 b
      exact (modelLineInv_lineCoord hn _).symm
    have hsec : sectionSetoid (normalizerInfQuotient hHK) _ s' (solidTorusSection hn r) := by
      rw [sectionSetoid_iff hHK _ TrivialPrincipal.homeomorph_mul TrivialPrincipal.proj_homeomorph]
      change (E s').Homotopic (E ((sectionMapEquiv hHK _ TrivialPrincipal.homeomorph_mul
        TrivialPrincipal.proj_homeomorph).symm ((modelLineInv hn).comp (boundaryPow r))))
      rw [Equiv.apply_symm_apply, hE]
      exact (ContinuousMap.Homotopic.refl (modelLineInv hn)).comp hhom
    let := regularAutSectionAction hHK solidTorusCollar (hasEquivariantCharts_trivialRegular n)
    exact (Quotient.sound (MulAction.orbitRel_apply.2 ⟨φ, Quotient.sound hsec⟩)).symm
  rcases Int.emod_two_eq_zero_or_one d with h0 | h1
  · exact Or.inl (hrel 0 h0)
  · exact Or.inr (hrel 1 h1)

/-! ### The models with trivial regular bundle -/

/-- **A space with trivial regular bundle** as a proper `O(n)`-space over `D³ × S¹` whose regular
bundle is the trivial `N × X₁` (Theorem V.6.1). -/
def RegularBundleTrivial.properSpaceOver {s : SpaceOver (solidTorusOrbitType n) W}
    (h : RegularBundleTrivial s) :
    ProperSpaceOver (orthogonalStabilizer_two_le_one hn) solidTorusCollar
      (hasEquivariantCharts_trivialRegular n) (solidTorusOrbitType_interior n) :=
  ⟨W, s, isProper_solidTorus hn s, h⟩

/-- **The model `Y(ρ, τᵣ)`** of Theorem V.6.1 for the trivial regular bundle `ρ` and the section
`τᵣ` of `η|B₁` (Bredon, *Introduction to Compact Transformation Groups*, pp. 255–257). -/
def solidTorusModel (r : ℤ) :
    ProperSpaceOver (orthogonalStabilizer_two_le_one hn) solidTorusCollar
      (hasEquivariantCharts_trivialRegular n) (solidTorusOrbitType_interior n) :=
  haveI := t2Space_normalizerQuotient (isClosed_orthogonalStabilizer_two hn)
  sectionSpace (orthogonalStabilizer_two_le_one hn) solidTorusCollar
    (hasEquivariantCharts_trivialRegular n) (isFiniteDimRealLieGroup_orthogonalGroup n)
    (isClosed_orthogonalStabilizer_two hn) (isClosed_orthogonalStabilizer_one hn)
    (solidTorusOrbitType_boundary n) (solidTorusOrbitType_interior n) (solidTorusSection hn r)

theorem regularBundleTrivial_solidTorusModel (r : ℤ) :
    RegularBundleTrivial (solidTorusModel hn r).space :=
  (solidTorusModel hn r).regular

/-- **A space with trivial regular bundle is equivalent to `Y(ρ, τ₀)` or to `Y(ρ, τ₁)`** over
`D³ × S¹` (Theorem V.6.1 with `secondClassInvariants_solidTorus_eq`). -/
theorem equivalent_or_of_regularBundleTrivial {s : SpaceOver (solidTorusOrbitType n) W}
    (h : RegularBundleTrivial s) :
    s.Equivalent (solidTorusModel hn 0).space ∨ s.Equivalent (solidTorusModel hn 1).space := by
  have := t2Space_normalizerQuotient (isClosed_orthogonalStabilizer_two hn)
  obtain ⟨x, hx⟩ := surjective_secondClassMap (hHK := orthogonalStabilizer_two_le_one hn)
    (c := solidTorusCollar) (hP := hasEquivariantCharts_trivialRegular n)
    (hG := isFiniteDimRealLieGroup_orthogonalGroup n) (hH := isClosed_orthogonalStabilizer_two hn)
    (hK := isClosed_orthogonalStabilizer_one hn) (hτK := solidTorusOrbitType_boundary n)
    (hτH := solidTorusOrbitType_interior n) hereditarilyParacompact_solidTorus
    (Quotient.mk _ (h.properSpaceOver hn))
  rcases secondClassInvariants_solidTorus_eq hn x with rfl | rfl
  · exact Or.inl (Quotient.exact hx).symm
  · exact Or.inr (Quotient.exact hx).symm

end TopComb
