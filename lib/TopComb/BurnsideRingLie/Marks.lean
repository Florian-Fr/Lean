module

public import TopComb.EulerCharacteristic.NilpotentOrbits
public import TopComb.EulerCharacteristic.TrivialFactor
public import TopComb.TransformationGroups.SubgroupSpace.FixedPoints

/-!
# The Euler characteristics of the fixed point sets

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Sections IV.2 and IV.3. Let `G` be a
compact Lie group and `X` a compact `G`-ENR.

* `fixedEulerChar H X`: the number `χ(X^H)`, in integral Čech cohomology;
* `fixedEulerChar_conj`: `χ(X^H)` depends only on the conjugacy class of `H`;
* `fixedEulerChar_prod`: `χ((X × Y)^H) = χ(X^H) χ(Y^H)`;
* `fixedOrbitEulerChar_prod_quotient`: `(X × G/H)^H/NH ≅ X^H`;
* `EulerClassGroup.fixedHom`: consequently there is a homomorphism `U'(G) → ℤ` with
  `u'(Y) ↦ χ(Y^H)` for finite `G`-complexes `Y`;
* `IsGENR.isLocallyConstant_fixedEulerChar` (Proposition (3.5)): the map `ψ(G) → ℤ`,
  `(H) ↦ χ(X^H)`, is continuous.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Pointwise

universe u

namespace TopComb

open Cech

section Basic

variable {G : Type u} [Group G]

/-- **The Euler characteristic `χ(X^H)`** of the fixed point set of a subgroup `H`, in integral Čech
cohomology. -/
def fixedEulerChar (H : Subgroup G) (X : Type u) [TopologicalSpace X] [MulAction G X] : ℤ :=
  eulerChar (fixedSubMulAction H X) ∅

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y]

/-- An equivariant homeomorphism `X ≅ Y` restricts to `X^H ≅ Y^H`. -/
def fixedSubMulActionCongr (H : Subgroup G) (e : X ≃ₜ Y) (he : ∀ (g : G) x, e (g • x) = g • e x) :
    fixedSubMulAction H X ≃ₜ fixedSubMulAction H Y :=
  e.subtype fun x => forall₂_congr fun h _ => by rw [← he, e.injective.eq_iff]

/-- `χ(X^H) = χ(Y^H)` if `X` and `Y` are `G`-homeomorphic. -/
theorem fixedEulerChar_congr (H : Subgroup G) (e : X ≃ₜ Y)
    (he : ∀ (g : G) x, e (g • x) = g • e x) : fixedEulerChar H X = fixedEulerChar H Y :=
  eulerChar_eq_of_homeomorph (fixedSubMulActionCongr H e he) preimage_empty

/-- `χ(X^H)` depends only on the set `X^H`. -/
theorem fixedEulerChar_eq_of_fixedPoints_eq {H K : Subgroup G}
    (h : fixedPoints H X = fixedPoints K X) : fixedEulerChar H X = fixedEulerChar K X := by
  have h' : ((fixedSubMulAction H X : Set X)) = (fixedSubMulAction K X : Set X) := by
    ext x
    have := Set.ext_iff.1 h x
    simp only [mem_fixedPoints, Subtype.forall] at this
    exact this
  exact eulerChar_eq_of_homeomorph (Homeomorph.setCongr h') preimage_empty

/-- `χ(X^H) = 0` if `X` is empty. -/
theorem fixedEulerChar_of_isEmpty (H : Subgroup G) [IsEmpty X] : fixedEulerChar H X = 0 :=
  have : IsEmpty (fixedSubMulAction H X) := ⟨fun x => isEmptyElim (x : X)⟩
  eulerChar_of_isEmpty _ _

/-- **`X^{gHg⁻¹} = g X^H`**, hence `χ(X^H)` depends only on the conjugacy class of `H`. -/
theorem fixedEulerChar_conj [ContinuousConstSMul G X] (g : G) (H : Subgroup G) :
    fixedEulerChar (H.map (MulAut.conj g).toMonoidHom) X = fixedEulerChar H X := by
  refine (eulerChar_eq_of_homeomorph (Homeomorph.subtype (Homeomorph.smul g) fun x => ?_)
    (B := ∅) preimage_empty).symm
  change (∀ h ∈ H, h • x = x) ↔
    ∀ k ∈ H.map (MulAut.conj g).toMonoidHom, k • g • x = g • x
  constructor
  · rintro hx _ ⟨h, hh, rfl⟩
    change (g * h * g⁻¹) • g • x = g • x
    rw [← mul_smul, inv_mul_cancel_right, mul_smul, hx h hh]
  · intro hx h hh
    have := hx (g * h * g⁻¹) ⟨h, hh, rfl⟩
    rw [← mul_smul, inv_mul_cancel_right, mul_smul] at this
    exact smul_left_cancel g this

/-- If `X^H` is finite, then `χ(X^H)` is its number of elements. -/
theorem fixedEulerChar_eq_card [T2Space X] (H : Subgroup G) [Finite (fixedSubMulAction H X)] :
    fixedEulerChar H X = Nat.card (fixedSubMulAction H X) :=
  (eulerChar_of_finite _).2

end Basic

/-! ### Products -/

section Prod

/-- **`χ((X × Y)^H) = χ(X^H) χ(Y^H)`** for compact `G`-ENRs. -/
theorem fixedEulerChar_prod {G : Type} [Group G] [TopologicalSpace G] {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y] [CompactSpace X]
    [CompactSpace Y] (hX : IsGENR G X) (hY : IsGENR G Y) (H : Subgroup G) :
    fixedEulerChar H (X × Y) = fixedEulerChar H X * fixedEulerChar H Y := by
  have := hX.continuousSMul
  have := hY.continuousSMul
  have := hX.isENR.metrizableSpace
  have := hY.isENR.metrizableSpace
  have : CompactSpace (fixedSubMulAction H X) :=
    isCompact_iff_compactSpace.1 (isClosed_fixedSubMulAction (H := H) (X := X)).isCompact
  have : CompactSpace (fixedSubMulAction H Y) :=
    isCompact_iff_compactSpace.1 (isClosed_fixedSubMulAction (H := H) (X := Y)).isCompact
  rw [fixedEulerChar, fixedEulerChar, fixedEulerChar,
    ← IsENR.eulerChar_prod (hX.fixedPoints H).isENR (hY.fixedPoints H).isENR]
  refine eulerChar_eq_of_homeomorph (B := ∅)
    { toFun := fun z => (⟨z.1.1, fun h hh => congrArg Prod.fst (z.2 h hh)⟩,
        ⟨z.1.2, fun h hh => congrArg Prod.snd (z.2 h hh)⟩)
      invFun := fun z => ⟨(z.1, z.2), fun h hh => Prod.ext (z.1.2 h hh) (z.2.2 h hh)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop } preimage_empty

variable {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]

/-- **`(X × G/L)^L/NL ≃ₜ X^L`**: every class has exactly one representative `(x, L)`. -/
theorem fixedOrbitEulerChar_prod_quotient (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {X : Type u} [TopologicalSpace X] [MulAction G X] [CompactSpace X] (h : IsGENR G X)
    {L : Subgroup G} (hL : IsClosed (L : Set G)) :
    fixedOrbitEulerChar L (X × (G ⧸ L)) = fixedEulerChar L X := by
  have := hG.isTopologicalGroup
  have : IsClosed (L : Set G) := hL
  have := h.continuousSMul
  have := h.isENR.metrizableSpace
  have : CompactSpace (fixedSubMulAction L X) :=
    isCompact_iff_compactSpace.1 (isClosed_fixedSubMulAction (H := L) (X := X)).isCompact
  have hX : IsGENR G (X × (G ⧸ L)) := h.prod hG (isGENR_of_isPretransitive hG)
  have := (hX.isENR_fixedOrbitSpace hG hL).1.metrizableSpace
  let f : fixedSubMulAction L X → FixedOrbitSpace L (X × (G ⧸ L)) := fun q =>
    Quotient.mk _ ⟨((q : X), ((1 : G) : G ⧸ L)), fun l hl => Prod.ext (q.2 l hl)
      ((QuotientGroup.eq.2 (by simpa using hl)) : ((l * 1 : G) : G ⧸ L) = ((1 : G) : G ⧸ L))⟩
  have hf : Continuous f :=
    continuous_quotient_mk'.comp ((continuous_subtype_val.prodMk continuous_const).subtype_mk _)
  have hbij : Function.Bijective f := by
    constructor
    · intro q q' h
      obtain ⟨n, hn⟩ : ∃ n : Subgroup.normalizer (L : Set G), n • (_ : fixedSubMulAction L _) = _ :=
        Quotient.exact h
      have h₁ : (n : G) • (q' : X) = q := congrArg (fun z => z.1.1) hn
      have h₂ : (((n : G) * 1 : G) : G ⧸ L) = ((1 : G) : G ⧸ L) := congrArg (fun z => z.1.2) hn
      have hnL : (n : G) ∈ L := by simpa using QuotientGroup.eq.1 h₂.symm
      exact Subtype.ext (h₁.symm.trans (q'.2 n hnL))
    · intro x
      induction x using Quotient.inductionOn with | h x => ?_
      obtain ⟨⟨q, r⟩, hx⟩ := x
      induction r using QuotientGroup.induction_on with | H g => ?_
      have hg : ∀ l ∈ L, g⁻¹ * l * g ∈ L := fun l hl => by
        have h := QuotientGroup.eq.1 (congrArg Prod.snd (hx l hl) : ((l * g : G) : G ⧸ L) = g)
        have h' := inv_mem h
        rw [mul_inv_rev, inv_inv] at h'
        simpa [mul_assoc] using h'
      have hgN : g⁻¹ ∈ Subgroup.normalizer (L : Set G) :=
        (mem_normalizer_iff_forall_conj_mem hL).2 fun l hl => by simpa using hg l hl
      refine ⟨⟨g⁻¹ • q, fun l hl => ?_⟩, Quotient.sound ⟨⟨g⁻¹, hgN⟩, Subtype.ext (Prod.ext rfl ?_)⟩⟩
      · have h := congrArg Prod.fst (hx _ (by simpa using
          (Subgroup.mem_normalizer_iff.1 (inv_mem hgN) l).1 hl : g * l * g⁻¹ ∈ L))
        have h : (g * l * g⁻¹) • q = q := h
        rw [← mul_smul, eq_inv_smul_iff, ← mul_smul, ← mul_assoc, h]
      · change ((g⁻¹ * g : G) : G ⧸ L) = ((1 : G) : G ⧸ L)
        rw [inv_mul_cancel]
  exact (eulerChar_eq_of_homeomorph (Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective f hbij) hf) (B := ∅) preimage_empty).symm

end Prod

/-! ### The homomorphism `u'(Y) ↦ χ(Y^H)` -/

namespace EulerClassGroup

variable {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
  [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]
  [IsTopologicalGroup G] [T2Space G] [FiniteFixedOrbits G]

/-- **The homomorphism `U'(G) → ℤ` with `u'(Y) ↦ χ(Y^L)`** for finite `G`-complexes `Y` and a closed
subgroup `L`; see `fixedHom_ofComplex`. -/
def fixedHom {L : Subgroup G} (hL : IsClosed (L : Set G)) : EulerClassGroup G →+ ℤ :=
  (eulerHom hL).comp ((mulHom G).flip (ofComplex (FiniteGComplex.orbit L hL)))

/-- The value of `fixedHom` on the class of a finite `G`-complex `Y` is `χ(Y^L)`. -/
theorem fixedHom_ofComplex {L : Subgroup G} (hL : IsClosed (L : Set G)) (Y : FiniteGComplex G) :
    fixedHom hL (ofComplex Y) = fixedEulerChar L Y.space := by
  have h := (CompactGENR.ofFiniteGComplex hG.out Y).isGENR
  have : CompactSpace Y.space := (CompactGENR.ofFiniteGComplex hG.out Y).compact
  change eulerHom hL (mulHom G (ofComplex Y) (ofComplex (FiniteGComplex.orbit L hL))) = _
  rw [mulHom_ofComplex]
  exact fixedOrbitEulerChar_prod_quotient hG.out h hL

/-- The value of `fixedHom` on the class of `G/H` is `χ((G/H)^L)`. -/
theorem fixedHom_orbit {L : Subgroup G} (hL : IsClosed (L : Set G)) {H : Subgroup G}
    (hH : IsClosed (H : Set G)) :
    fixedHom hL (of (CompactGENR.orbit hG.out H hH)) = fixedEulerChar L (G ⧸ H) :=
  fixedHom_ofComplex hL (FiniteGComplex.orbit H hH)

end EulerClassGroup

/-! ### Continuity on the space of conjugacy classes -/

section Continuity

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The function `ψ(G) → ℤ`, `(H) ↦ χ(X^H)`. -/
def classEulerChar (X : Type u) [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (c : SubgroupClassSpace G) : ℤ :=
  Quotient.liftOn c (fun H => fixedEulerChar H.toSubgroup X) fun H K h => by
    obtain ⟨g, rfl⟩ := SubgroupClassSpace.mk_eq_mk_iff.1 (Quotient.sound h)
    exact fixedEulerChar_conj g K.toSubgroup

/-- The value of `classEulerChar X` at `(H)` is `χ(X^H)`. -/
@[simp]
theorem classEulerChar_mk (X : Type u) [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (H : SubgroupSpace G) :
    classEulerChar X (SubgroupClassSpace.mk H) = fixedEulerChar H.toSubgroup X := rfl

variable [CompactSpace G] {X : Type u} [TopologicalSpace X] [MulAction G X]

/-- **Continuity of the Euler characteristics of fixed point sets** (tom Dieck, *Transformation
Groups*, Proposition IV.(3.5) (p. 250)): for a `G`-ENR `X`, the map `ψ(G) → ℤ`, `(H) ↦ χ(X^H)`, is
continuous for the discrete topology on `ℤ`. -/
theorem IsGENR.isLocallyConstant_fixedEulerChar
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (h : IsGENR G X)
    [ContinuousConstSMul G X] : IsLocallyConstant (classEulerChar (G := G) X) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro c
  induction c using SubgroupClassSpace.ind with | h H => ?_
  have := h.continuousSMul
  have := h.isENR.metrizableSpace
  have : CompactSpace H.toSubgroup := isCompact_iff_compactSpace.1 H.isClosed.isCompact
  have hH : IsGENR H.toSubgroup X :=
    h.of_monoidHom H.toSubgroup.subtype continuous_subtype_val fun _ _ => rfl
  filter_upwards [SubgroupClassSpace.eventually_exists_fixedPoints_eq (H.subconjugateNear hG)
    (hH.finite_range_orbitTypeOf (isFiniteDimRealLieGroup_subgroup_of_isClosed hG _ H.isClosed))]
  rintro _ ⟨K, -, rfl, hK⟩
  exact fixedEulerChar_eq_of_fixedPoints_eq hK

end Continuity

end TopComb
