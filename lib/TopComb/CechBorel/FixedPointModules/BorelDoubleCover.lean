module

public import TopComb.CechBorel.FixedPointModules.CentralEvaluation
public import TopComb.Cohomology.DoubleCover.Transfer
public import TopComb.Cohomology.QuaternionCenter

/-!
# Double covers of a Borel construction

Let `G` be a discrete group and `c : Y → X` an equivariant map of `G`-spaces that is a principal
double cover, whose involution commutes with the action of `G`. Then `EG ×_G Y → EG ×_G X` is a
principal double cover (`TopComb.FixedPointModules.isQuotientCoveringMap_borelMap`) with a
characteristic class in `H¹_G(X; 𝔽₂)`.

Let moreover `ι : C → G` be a homomorphism from the group of order two such that the generator acts
on `Y` as the involution. Then `C` acts trivially on `X`, and for every point `x` of `X` the
restriction of the characteristic class along `BC → EG ×_G X`, `[e] ↦ [ι(e), x]`, is not zero
(`TopComb.FixedPointModules.exists_pointRestriction_ne_zero`).
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti AlgebraicTopology Set Topology

namespace TopComb.FixedPointModules

open Volovikov.Periodicity (Cg Fp BG)
open Height.DoubleCover (w₁ w₁_natural w₁_ne_zero_of_joined)

section Cover

variable {G : Type} [Group G] {Y X : Type} [TopologicalSpace Y] [TopologicalSpace X]
  [MulAction G Y] [MulAction G X] [MulAction ℤˣ Y]
  (hcomm : ∀ (g : G) (ε : ℤˣ) (y : Y), g • ε • y = ε • g • y)

/-- The Borel construction of a space with an involution that commutes with the action. -/
def BorelTotalSpace (G Y : Type) [Group G] [MulAction G Y] : Type :=
  borelSpace G Y

instance : TopologicalSpace (BorelTotalSpace G Y) := inferInstanceAs (TopologicalSpace
  (borelSpace G Y))

/-- The class of a point of `EG × Y`. -/
def totalMk (e : universalGSpace G) (y : Y) : BorelTotalSpace G Y := borelMk G e y

/-- The involution on the Borel construction. -/
def borelInvolution [ContinuousConstSMul ℤˣ Y] (ε : ℤˣ) : C(borelSpace G Y, borelSpace G Y) :=
  borelMap (G := G) (X := Y) (Y := Y)
    { toFun := fun y ↦ ε • y
      continuous_toFun := continuous_const_smul ε
      map_smul' := fun g y ↦ (hcomm g ε y).symm }

/-- The involution on the class of a point. -/
theorem borelInvolution_mk [ContinuousConstSMul ℤˣ Y] (ε : ℤˣ) (e : universalGSpace G) (y : Y) :
    borelInvolution hcomm ε (borelMk G e y) = borelMk G e (ε • y) := borelMap_mk _ e y

/-- The action of the group of order two on the Borel construction. -/
@[instance_reducible]
def borelInvolutionAction [ContinuousConstSMul ℤˣ Y] : MulAction ℤˣ (BorelTotalSpace G Y) where
  smul ε z := borelInvolution hcomm ε z
  one_smul z := by
    obtain ⟨⟨e, y⟩, rfl⟩ := borelMk_surjective z
    exact (borelInvolution_mk hcomm 1 e y).trans (congrArg (borelMk G e) (one_smul ℤˣ y))
  mul_smul ε ε' z := by
    obtain ⟨⟨e, y⟩, rfl⟩ := borelMk_surjective z
    refine (borelInvolution_mk hcomm _ e y).trans
      ((congrArg (borelMk G e) (mul_smul ε ε' y)).trans ?_)
    exact ((congrArg (borelInvolution hcomm ε) (borelInvolution_mk hcomm ε' e y)).trans
      (borelInvolution_mk hcomm ε e _)).symm

variable [ContinuousConstSMul G Y] [ContinuousConstSMul G X] {c : EquivariantMap G Y X}
  (hc : IsQuotientCoveringMap c ℤˣ)

/-- **The Borel construction of a principal double cover** is a principal double cover. -/
theorem isQuotientCoveringMap_borelMap :
    letI := hc.toContinuousConstSMul
    letI := borelInvolutionAction hcomm
    IsQuotientCoveringMap (E := BorelTotalSpace G Y)
      (⟨borelMap c, (borelMap c).continuous⟩ : C(BorelTotalSpace G Y, borelSpace G X)) ℤˣ := by
  let := hc.toContinuousConstSMul
  let := borelInvolutionAction hcomm
  have hq := isOpenQuotientMap_borelMk (G := G) (Y := Y)
  have hr := isOpenQuotientMap_borelMk (G := G) (Y := X)
  have hsq (e : universalGSpace G) (y : Y) : borelMap c (borelMk G e y) = borelMk G e (c y) :=
    borelMap_mk c e y
  have hopen : IsOpenQuotientMap (borelMap c) := by
    have h₁ : IsOpenQuotientMap ((borelMap c) ∘ fun z : universalGSpace G × Y ↦
        borelMk G z.1 z.2) := by
      have h₂ := hr.comp ((IsOpenQuotientMap.id (X := universalGSpace G)).prodMap
        hc.isOpenQuotientMap)
      have h₃ : (borelMap c) ∘ (fun z : universalGSpace G × Y ↦ borelMk G z.1 z.2) =
          (fun z : universalGSpace G × X ↦ borelMk G z.1 z.2) ∘ Prod.map id c :=
        funext fun z ↦ hsq z.1 z.2
      rwa [h₃]
    refine ⟨h₁.surjective.of_comp, (borelMap c).continuous, fun U hU ↦ ?_⟩
    rw [← image_preimage_eq U hq.surjective, ← image_comp]
    exact h₁.isOpenMap _ (hU.preimage hq.continuous)
  refine { hopen.isQuotientMap, (⟨fun ε ↦ (borelInvolution hcomm ε).continuous⟩ :
      @ContinuousConstSMul ℤˣ (BorelTotalSpace G Y) _ (borelInvolutionAction hcomm).toSMul) with
    apply_eq_iff_mem_orbit := ?_
    disjoint := ?_ }
  · intro z z'
    obtain ⟨⟨e, y⟩, rfl⟩ := borelMk_surjective z
    obtain ⟨⟨e', y'⟩, rfl⟩ := borelMk_surjective z'
    constructor
    · intro h
      obtain ⟨g, hg, hg'⟩ := borelMk_eq_borelMk_iff.1 ((hsq e y).symm.trans (h.trans (hsq e' y')))
      have h₁ : c y = c (g • y') := hg'.symm.trans (c.map_smul' g y').symm
      obtain ⟨ε, hε⟩ := hc.apply_eq_iff_mem_orbit.1 h₁
      have hε' : g • ε • y' = y := (hcomm g ε y').trans hε
      refine ⟨ε, (borelInvolution_mk hcomm ε e' y').trans ?_⟩
      exact ((borelMk_smul_diag g e' (ε • y')).symm.trans (congrArg₂ (borelMk G) hg hε'))
    · rintro ⟨ε, h⟩
      have h₁ : borelMk G e' (ε • y') = borelMk G e y :=
        (borelInvolution_mk hcomm ε e' y').symm.trans h
      change borelMap c (borelMk G e y) = borelMap c (borelMk G e' y')
      rw [← h₁, hsq, hsq]
      exact congrArg (borelMk G e') (hc.apply_eq_iff_mem_orbit.2 ⟨ε, rfl⟩)
  · intro z
    obtain ⟨⟨e, y⟩, rfl⟩ := borelMk_surjective z
    obtain ⟨V, hV, hVd⟩ := (isQuotientCoveringMap_classifyingSpaceProj G).disjoint e
    obtain ⟨U, hU, hUd⟩ := hc.disjoint y
    refine ⟨(fun z : universalGSpace G × Y ↦ borelMk G z.1 z.2) '' (V ×ˢ U),
      hq.isOpenMap.image_mem_nhds (prod_mem_nhds hV hU), fun ε hε ↦ hUd ε ?_⟩
    obtain ⟨_, ⟨_, ⟨⟨e₁, y₁⟩, h₁, rfl⟩, rfl⟩, ⟨⟨e₂, y₂⟩, h₂, h⟩⟩ := hε
    have h' : borelMk G e₂ y₂ = borelMk G e₁ (ε • y₁) := h.trans (borelInvolution_mk hcomm ε e₁ y₁)
    obtain ⟨g, hg, hg'⟩ := borelMk_eq_borelMk_iff.1 h'
    have hg₁ : g = 1 := hVd g ⟨e₂, ⟨e₁, h₁.1, hg⟩, h₂.1⟩
    rw [hg₁, one_smul] at hg'
    exact ⟨y₂, ⟨y₁, h₁.2, hg'⟩, h₂.2⟩

end Cover

/-! ### The restriction to a point -/

section Point

/-- The universal space of the group of order two with the action of the units of `ℤ`. -/
def SignUniversal : Type := universalGSpace (Cg 2)

instance : TopologicalSpace SignUniversal := inferInstanceAs (TopologicalSpace
  (universalGSpace (Cg 2)))

instance : ContractibleSpace SignUniversal := inferInstanceAs (ContractibleSpace
  (universalGSpace (Cg 2)))

/-- The isomorphism of the units of `ℤ` with the group of order two. -/
def unitsEquiv : ℤˣ ≃* Cg 2 where
  toFun ε := if ε = 1 then 1 else QuaternionAction.generator
  invFun a := if a = 1 then 1 else -1
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide

instance : MulAction ℤˣ SignUniversal := MulAction.compHom (universalGSpace (Cg 2))
  unitsEquiv.toMonoidHom

/-- `EC → BC` is a principal double cover. -/
theorem isQuotientCoveringMap_signUniversal : IsQuotientCoveringMap (E := SignUniversal)
    (⟨classifyingSpaceProj (Cg 2), (isQuotientCoveringMap_classifyingSpaceProj (Cg 2)).continuous⟩ :
      C(SignUniversal, classifyingSpace (Cg 2))) ℤˣ := by
  have h := isQuotientCoveringMap_classifyingSpaceProj (Cg 2)
  refine { h.toIsQuotientMap, (⟨fun ε ↦ continuous_const_smul (T := universalGSpace (Cg 2))
      (unitsEquiv ε)⟩ : ContinuousConstSMul ℤˣ SignUniversal) with
    apply_eq_iff_mem_orbit := ?_
    disjoint := ?_ }
  · intro e e'
    refine h.apply_eq_iff_mem_orbit.trans ⟨?_, ?_⟩
    · rintro ⟨a, ha⟩
      refine ⟨unitsEquiv.symm a, Eq.trans ?_ ha⟩
      exact congrArg (· • (show universalGSpace (Cg 2) from e')) (unitsEquiv.apply_symm_apply a)
    · rintro ⟨ε, hε⟩
      exact ⟨unitsEquiv ε, hε⟩
  · intro e
    obtain ⟨U, hU, hd⟩ := h.disjoint e
    exact ⟨U, hU, fun ε hε ↦ unitsEquiv.injective ((hd (unitsEquiv ε) hε).trans
      (map_one unitsEquiv).symm)⟩

variable {G : Type} [Group G] (ι : Cg 2 →* G) {X : Type} [TopologicalSpace X] [MulAction G X]

/-- **The map** `BC → EG ×_G X`, `[e] ↦ [ι(e), x]`, for a point `x` that is fixed by `C`. -/
def pointInclusion (x : X) (hx : ∀ a : Cg 2, ι a • x = x) :
    C(classifyingSpace (Cg 2), borelSpace G X) :=
  classifyingSpaceLift ⟨fun e ↦ borelMk G (ι.universalGSpaceMap e) x,
    continuous_quotient_mk'.comp (by fun_prop)⟩ fun a e ↦ by
      have h := borelMk_smul_diag (ι a) (ι.universalGSpaceMap e) x
      rw [hx, ← ι.universalGSpaceMap_smul] at h
      exact h

/-- The map on the class of a point. -/
theorem pointInclusion_mk (x : X) (hx : ∀ a : Cg 2, ι a • x = x) (e : universalGSpace (Cg 2)) :
    pointInclusion ι x hx (classifyingSpaceProj (Cg 2) e) =
      borelMk G (ι.universalGSpaceMap e) x :=
  classifyingSpaceLift_apply _ _ e

/-- **The characteristic class of a double cover and the subgroup of order two**: let `c : Y → X` be
an equivariant principal double cover whose involution commutes with the action of `G`, and let the
generator of `C` act on `Y` as the involution. There is a class in `H¹_G(X; 𝔽₂)` whose restriction
along `BC → EG ×_G X`, `[e] ↦ [ι(e), x]`, is not zero, for every `x ∈ X`. -/
theorem exists_pointRestriction_ne_zero [ContinuousConstSMul G X] {Y : Type} [TopologicalSpace Y]
    [MulAction G Y] [ContinuousConstSMul G Y] [MulAction ℤˣ Y]
    (hcomm : ∀ (g : G) (ε : ℤˣ) (y : Y), g • ε • y = ε • g • y)
    (hgen : ∀ y : Y, ι QuaternionAction.generator • y = (-1 : ℤˣ) • y) {c : EquivariantMap G Y X}
    (hc : IsQuotientCoveringMap c ℤˣ) :
    ∃ w : CohomologyGroup (ZMod 2) (TopCat.of (borelSpace G X)) 1,
      ∀ (x : X) (hx : ∀ a : Cg 2, ι a • x = x),
        cohomologyMap (TopCat.ofHom (pointInclusion ι x hx)) 1 w ≠ 0 := by
  let := hc.toContinuousConstSMul
  let := borelInvolutionAction hcomm
  refine ⟨w₁ (isQuotientCoveringMap_borelMap hcomm hc), fun x hx ↦ ?_⟩
  obtain ⟨y, rfl⟩ := hc.surjective x
  let f : C(SignUniversal, BorelTotalSpace G Y) :=
    ⟨fun e ↦ borelMk G (ι.universalGSpaceMap e) y,
      (isOpenQuotientMap_borelMk (G := G) (Y := Y)).continuous.comp
        (ι.universalGSpaceMap.continuous.prodMk continuous_const)⟩
  have h := w₁_natural isQuotientCoveringMap_signUniversal
    (isQuotientCoveringMap_borelMap hcomm hc) f (pointInclusion ι (c y) hx)
    (fun e ↦ (borelMap_mk c _ y).trans (pointInclusion_mk ι (c y) hx e).symm) (fun e ↦ ?_)
  · refine fun h₀ ↦ w₁_ne_zero_of_joined isQuotientCoveringMap_signUniversal
      (PathConnectedSpace.joined (universalGSpaceBasepoint (Cg 2)) _) (h.symm.trans h₀)
  · have h₁ : unitsEquiv (-1) = QuaternionAction.generator := by decide
    have h₂ : ι.universalGSpaceMap (unitsEquiv (-1) • (show universalGSpace (Cg 2) from e)) =
        ι QuaternionAction.generator • ι.universalGSpaceMap e := by
      rw [h₁]
      exact ι.universalGSpaceMap_smul _ e
    refine (congrArg (borelMk G · y) h₂).trans (Eq.trans ?_
      (borelInvolution_mk hcomm (-1) (ι.universalGSpaceMap e) y).symm)
    rw [← hgen]
    have h₃ : ι QuaternionAction.generator • ι QuaternionAction.generator • y = y := by
      rw [hgen, hgen, smul_smul]
      exact one_smul ℤˣ y
    refine Eq.trans ?_ (borelMk_smul_diag (ι QuaternionAction.generator) (ι.universalGSpaceMap e)
      (ι QuaternionAction.generator • y))
    rw [h₃]

end Point

end TopComb.FixedPointModules
