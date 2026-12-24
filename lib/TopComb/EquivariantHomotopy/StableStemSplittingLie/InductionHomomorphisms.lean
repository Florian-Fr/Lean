module

public import TopComb.BurnsideRingLie.Restriction.RetractPushforward
public import TopComb.EquivariantHomotopy.StableStemSplittingLie.DegreeDetection

/-!
# The homomorphism from `U(G; X)` to `ω₀ᴳ(X⁺)`

Let `G` be a compact Lie group and `X` a Hausdorff `G`-space such that the path components of the
fixed point sets are open. The group `U(G; X)` of compact `G`-ENRs over `X`
(`TopComb.RetractClassGroupOver`) is the free abelian group on the classes of the `G`-maps
`f : G/H → X`, up to isomorphism in the component category (T. tom Dieck, *Transformation Groups*,
de Gruyter, 1987, IV.(1.16), p. 233).

* `TopComb.RetractClassGroupOver.toLieClasses`: the homomorphism `U(G; X) → ω₀ᴳ(X⁺)` which maps the
  class of `f : G/H → X` to the element `x(f) = f_* tr_H(1)` of II.(8.13), Exercise 7. It is
  surjective (`TopComb.RetractClassGroupOver.surjective_toLieClasses`).
* `TopComb.RetractClassGroupOver.lieDegree_toLieClasses`: the degree `d_{H,C}` of the image of the
  class of `f : Z → X` is `χ({z ∈ Z^H | f(z) ∈ C})`.
* `TopComb.RetractClassGroupOver.lieTransfer_toLieClasses`: the homomorphisms are compatible with
  the induction `[Y → X] ↦ [G ×_H Y → X]` and the transfer.
-/

@[expose] public section

noncomputable section

attribute [-instance] PUnit.instMulAction PUnit.instSMul_mathlib

open Set Topology CategoryTheory MulAction

namespace TopComb

attribute [local instance] finiteFixedOrbits_of_fact

/-- The orbit space of the product of a one-point space with `Y` under a group which acts trivially
is `Y`. -/
def orbitProdHomeomorph {L E Y : Type*} [Group L] [Subsingleton L] [TopologicalSpace E] [Unique E]
    [MulAction L E] [TopologicalSpace Y] [MulAction L Y] :
    orbitRel.Quotient L (E × Y) ≃ₜ Y where
  toFun := Quotient.lift (fun p : E × Y ↦ p.2) (by
    rintro _ p ⟨l, rfl⟩
    change l • p.2 = p.2
    rw [Subsingleton.elim l 1, one_smul])
  invFun y := Quotient.mk _ (default, y)
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h p => exact congrArg (Quotient.mk _) (Prod.ext (Subsingleton.elim _ _) rfl)
  right_inv y := rfl
  continuous_toFun := continuous_snd.quotient_lift _
  continuous_invFun := continuous_quotient_mk'.comp (by fun_prop)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)] {X : GSpaceCat.{0} G}

namespace RetractClassGroupOver

omit [CompactSpace G] [T2Space G] hG in
/-- Spaces over `X` which are related by an equivariant homeomorphism over `X` define the same class
in `U(G; X)`. -/
theorem of_eq_of_bijective {Z W : CompactGENROver X} (e : Z.space ⟶ W.space)
    (he : Function.Bijective e.toFun) (h : ∀ z, W.map.toFun (e.toFun z) = Z.map.toFun z) :
    of Z = of W := by
  refine of_eq_of_iff.2 fun α ↦ ?_
  have := W.isGENR.isENR.metrizableSpace
  let e₁ : Z.space ≃ₜ W.space :=
    (Continuous.isClosedEmbedding e.toFun.continuous he.1).isEmbedding.toHomeomorphOfSurjective he.2
  have hf (z : Z.space) : z ∈ α.fiber Z.map ↔ e₁ z ∈ α.fiber W.map := by
    refine and_congr (forall₂_congr fun k _ ↦ ?_) (by
      rw [show W.map.toFun (e₁ z) = Z.map.toFun z from h z])
    exact he.1.eq_iff.symm.trans (Eq.congr_left (e.map_smul k z))
  let e₂ : α.fiber Z.map ≃ₜ α.fiber W.map := e₁.subtype hf
  refine eulerChar_orbitSpace_congr e₂ fun a a' ↦ exists_congr fun n ↦ ?_
  refine Subtype.ext_iff.trans ((he.1.eq_iff.symm.trans ?_).trans Subtype.ext_iff.symm)
  exact Eq.congr_left (e.map_smul (n : G) a'.1)

variable (X) in
/-- **The homomorphism** `U(G; X) → ω₀ᴳ(X⁺)`: the class of `f : G/H → X` is mapped to the element
`x(f) = f_* tr_H(1)`. -/
def toLieClasses : RetractClassGroupOver X →+ LiePlusClasses G X :=
  ((basis X).constr ℤ ComponentClass.lieTransferElement).toAddMonoidHom

theorem toLieClasses_orbitClass (c : ComponentClass G X) :
    toLieClasses X (orbitClass X c) = c.lieTransferElement := by
  rw [← basis_apply]
  exact (basis X).constr_basis ℤ _ c

theorem toLieClasses_of_orbit {H : Subgroup G} (hH : IsClosed (H : Set G)) {x : X}
    (hx : x ∈ fixedSet H X) :
    toLieClasses X (of (.orbit hG.out hH hx)) = LiePlusClasses.pointClass H hH x hx := by
  rw [of_orbit, toLieClasses_orbitClass, ComponentClass.lieTransferElement_ofPoint]

/-- The homomorphism `U(G; X) → ω₀ᴳ(X⁺)` is surjective, if the path components of the fixed point
sets of `X` are open. -/
theorem surjective_toLieClasses [T2Space X] (hX : HasOpenFixedComponents G X) :
    Function.Surjective (toLieClasses X) := by
  let b := lieComponentBasis (G := G) (X := X) hX
  intro z
  rw [← b.linearCombination_repr z, Finsupp.linearCombination_apply]
  refine AddSubgroup.sum_mem (toLieClasses X).range fun c _ ↦ AddSubgroup.zsmul_mem _ ?_ _
  exact ⟨orbitClass X c.1, (toLieClasses_orbitClass c.1).trans (lieComponentBasis_apply hX c).symm⟩

/-- The Euler characteristic of `{z ∈ Z^H | f(z) ∈ C}`, for a path component `C` of `X^H`, in terms
of the coordinates of the class of `f` with respect to the basis of the classes of orbits. -/
theorem eulerChar_fiber_eq (α : OrbitComponent G X) (Z : CompactGENROver X) :
    Cech.eulerChar (α.fiber Z.map) ∅ = (basis X).constr ℤ (fun c : ComponentClass G X ↦
      Cech.eulerChar (α.fiber (cosetHom (c.out.component_subset c.basePoint_mem))) ∅) (of Z) := by
  classical
  let _ : TopologicalSpace OneGroup := ⊥
  have : DiscreteTopology OneGroup := ⟨rfl⟩
  have : Finite OneGroup := inferInstanceAs (Finite Unit)
  have hL := isFiniteDimRealLieGroup_of_finite (G := OneGroup)
  let θ : OneGroup →* α.stabilizer := 1
  let E := OneGroup ⧸ (⊤ : Subgroup OneGroup)
  have hE : IsGENR OneGroup E := (CompactGENR.orbit hL ⊤ isClosed_univ).isGENR
  let _ : Unique E := ⟨⟨((1 : OneGroup) : E)⟩, fun a ↦ by
    induction a using QuotientGroup.induction_on with | H g =>
      exact congrArg _ (Subsingleton.elim g 1)⟩
  have h1 {W : GSpaceCat.{0} G} (f : W ⟶ X) :
      Cech.eulerChar (TwistedOrbit θ E f) ∅ = Cech.eulerChar (α.fiber f) ∅ :=
    Cech.eulerChar_eq_of_homeomorph (orbitProdHomeomorph (Y := PulledFiber θ f)) rfl
  have := Z.isGENR.isENR.metrizableSpace
  have hfin := Z.isGENR.finite_range_pointComponentClass hG.out Z.map
  refine (h1 Z.map).symm.trans ((IsGENR.eulerChar_twistedOrbit θ E hG.out hL continuous_const
    Z.isGENR hE Z.map).trans ?_)
  rw [Module.Basis.constr_apply, Finsupp.sum_of_support_subset (s := hfin.toFinset)]
  · refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [basis_repr_of, smul_eq_mul, twistedNumber, h1]
  · intro c hc
    by_contra h
    refine Finsupp.mem_support_iff.1 hc ?_
    rw [basis_repr_of]
    exact componentEulerChar_eq_zero Z.map fun h' ↦ h (hfin.mem_toFinset.2 h')
  · exact fun c _ ↦ zero_smul ℤ _

/-- The space `{z ∈ Z^H | f(z) ∈ C}` for a `G`-map `f : Z → X` and the path component `C` of `x` in
`X^H`. -/
def fixedFiberOver {G : Type} [Group G] [TopologicalSpace G] {X Z : GSpaceCat.{0} G}
    (H : Subgroup G) (x : X) (f : Z ⟶ X) : Set (FixedCopy H Z) :=
  {z | JoinedIn (fixedSet H X) x (f.toFun z.1)}

omit [CompactSpace G] [T2Space G] hG in
/-- The space `{z ∈ Z^H | f(z) ∈ C}` for the path component `C` of `x` in `X^H`. -/
theorem eulerChar_fixedPathComponent_eq {H : Subgroup G} (hH : IsClosed (H : Set G)) {x : X}
    (hx : x ∈ fixedSet H X) {Z : GSpaceCat.{0} G} (f : Z ⟶ X) :
    Cech.eulerChar (fixedFiberOver H x f) ∅ =
      Cech.eulerChar ((OrbitComponent.ofPoint H hH hx).fiber f) ∅ := by
  have hm (y : X) : y ∈ (OrbitComponent.ofPoint H hH hx).component ↔
      JoinedIn (fixedSet H X) x y := by
    rw [OrbitComponent.component_ofPoint]
    exact Iff.rfl
  have c1 : Continuous fun z : FixedCopy H Z ↦ (z.1 : Z) :=
    (continuous_subtype_val : Continuous (Subtype.val : fixedPoints H Z → Z))
  have c2 : Continuous fun z : fixedFiberOver H x f ↦ (z.1 : FixedCopy H Z) :=
    continuous_subtype_val
  have c3 : Continuous fun z : (OrbitComponent.ofPoint H hH hx).fiber f ↦
      (⟨z.1, fun h ↦ z.2.1 h h.2⟩ : FixedCopy H Z) :=
    (continuous_subtype_val.subtype_mk _ : Continuous fun z : (OrbitComponent.ofPoint H hH hx).fiber
      f ↦ (⟨z.1, fun h ↦ z.2.1 h h.2⟩ : fixedPoints H Z))
  refine Cech.eulerChar_eq_of_homeomorph
    { toFun := fun z ↦ ⟨z.1.1, fun h hh ↦ z.1.2 ⟨h, hh⟩, (hm _).2 z.2⟩
      invFun := fun z ↦ ⟨⟨z.1, fun h ↦ z.2.1 h h.2⟩, (hm _).1 z.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (c1.comp c2).subtype_mk _
      continuous_invFun := c3.subtype_mk _ } rfl

/-- **The degrees of the image**: for a compact `G`-ENR `f : Z → X`, a closed subgroup `H` and the
path component `C` of a point `x ∈ X^H`, the degree `d_{H,C}` of the image of the class of `f` in
`ω₀ᴳ(X⁺)` is the Euler characteristic of `{z ∈ Z^H | f(z) ∈ C}`. -/
theorem lieDegree_toLieClasses [T2Space X] (hX : HasOpenFixedComponents G X) {H : Subgroup G}
    (hH : IsClosed (H : Set G)) {x : X} (hx : x ∈ fixedSet H X) (Z : CompactGENROver X) :
    LiePlusClasses.lieDegree (isClopen_fixedPathComponent hX hx) (toLieClasses X (of Z)) =
      Cech.eulerChar (fixedFiberOver H x Z.map) ∅ := by
  rw [eulerChar_fixedPathComponent_eq hH hx, eulerChar_fiber_eq]
  have h1 : ((LiePlusClasses.lieDegree (isClopen_fixedPathComponent hX hx)).comp
      (toLieClasses X)).toIntLinearMap = (basis X).constr ℤ (fun c : ComponentClass G X ↦
        Cech.eulerChar ((OrbitComponent.ofPoint H hH hx).fiber
          (cosetHom (c.out.component_subset c.basePoint_mem))) ∅) := by
    refine (basis X).ext fun c ↦ ?_
    rw [Module.Basis.constr_basis, basis_apply]
    change LiePlusClasses.lieDegree _ (toLieClasses X (orbitClass X c)) = _
    rw [toLieClasses_orbitClass, ← eulerChar_fixedPathComponent_eq hH hx]
    have h2 : c.lieTransferElement = LiePlusClasses.pointClass c.out.sub c.out.isClosed_sub
        c.basePoint (c.out.component_subset c.basePoint_mem) := by
      rw [← ComponentClass.lieTransferElement_ofPoint]
      refine congrArg _ (c.mk_out.symm.trans ?_)
      exact congrArg ComponentClass.mk (OrbitComponent.eq_ofPoint c.basePoint_mem)
    rw [h2, LiePlusClasses.lieDegree_pointClass]
    rfl
  exact DFunLike.congr_fun h1 (of Z)

/-! ### Induction and transfer -/

section Induction

variable {H : Subgroup G}

/-- The inclusion of a subgroup as a continuous homomorphism. -/
def _root_.TopComb.subgroupInclusionHom {G : Type*} [Group G] [TopologicalSpace G]
    (H : Subgroup G) : H →ₜ* G := ⟨H.subtype, continuous_subtype_val⟩

variable (X H) in
/-- The `G`-map `G ×_H X → X`, `[g, x] ↦ g x`, for a `G`-space `X`. -/
def _root_.TopComb.GSpaceCat.inducedAction :
    GSpaceCat.induce H (GSpaceCat.res (subgroupInclusionHom H) X) ⟶ X where
  toFun :=
    (TwistedProduct.extendInduction (G := G) (H := H) (EquivariantMap.id H X)).toContinuousMap
  map_smul g x := (TwistedProduct.extendInduction (G := G) (H := H)
    (EquivariantMap.id H X)).map_smul g x

omit [CompactSpace G] [T2Space G] hG in
theorem _root_.TopComb.GSpaceCat.inducedAction_mk (g : G) (x : X) :
    (GSpaceCat.inducedAction X H).toFun (TwistedProduct.mk g x) = g • x :=
  TwistedProduct.extendInduction_mk (G := G) (H := H) (EquivariantMap.id H X) g x

variable [CompactSpace H] [hHL : Fact (TopologicalGroup.IsFiniteDimRealLieGroup H)]

/-- **Induction and transfer**: for a closed subgroup `H` of `G`, a `G`-space `X` and a compact
`H`-ENR `f : Y → X` the transfer `ω₀ᴴ(X⁺) → ω₀ᴳ(X⁺)` maps the image of the class of `f` to the image
of the class of `G ×_H Y → X`, `[g, y] ↦ g f(y)`. -/
theorem lieTransfer_toLieClasses [T2Space X] (hX : HasOpenFixedComponents G X)
    (hH : IsClosed (H : Set G)) (Y : CompactGENROver (GSpaceCat.res (subgroupInclusionHom H) X)) :
    LiePlusClasses.lieTransfer (X := X) H hH (toLieClasses _ (of Y)) =
      toLieClasses X (of ((Y.induce hH).comp (GSpaceCat.inducedAction X H))) := by
  let X' := GSpaceCat.res (subgroupInclusionHom H) X
  let T : LiePlusClasses H X' →+ LiePlusClasses G X := LiePlusClasses.lieTransfer (X := X) H hH
  let R : RetractClassGroupOver X' →+ LiePlusClasses G X := (toLieClasses X).comp
    ((map (GSpaceCat.inducedAction X H)).comp (induceEquiv X' hH).toAddMonoidHom)
  have hR (Z : CompactGENROver X') : R (of Z) =
      toLieClasses X (of ((Z.induce hH).comp (GSpaceCat.inducedAction X H))) := by
    change toLieClasses X (map _ (induceEquiv X' hH (of Z))) = _
    rw [induceEquiv_of, map_of]
  have h1 : (T.comp (toLieClasses X')).toIntLinearMap = R.toIntLinearMap := by
    refine (basis X').ext fun c ↦ ?_
    obtain ⟨J, hJ, x, hx, rfl⟩ := c.exists_eq_ofPoint
    rw [basis_apply, ← of_orbit hJ hx]
    change T (toLieClasses X' (of _)) = R (of _)
    rw [toLieClasses_of_orbit, hR]
    have hJ' : IsClosed ((J.map H.subtype : Subgroup G) : Set G) := isClosed_map_subtype hH hJ
    have hx' : (x : X) ∈ fixedSet (J.map H.subtype) X := by
      rintro _ ⟨h, hh, rfl⟩
      exact hx h hh
    refine (LiePlusClasses.lieTransfer_pointClass hX hH hJ hJ' hx hx').trans ?_
    refine (toLieClasses_of_orbit (X := X) hJ' hx').symm.trans (congrArg (toLieClasses X) ?_)
    let y : GSpaceCat.induce H (cosetSpace J) := TwistedProduct.mk (1 : G) ((1 : H) : H ⧸ J)
    have hy : y ∈ fixedSet (J.map H.subtype) (GSpaceCat.induce H (cosetSpace J)) := by
      rintro _ ⟨h, hh, rfl⟩
      refine (TwistedProduct.smul_mk h.1 (1 : G) ((1 : H) : H ⧸ J)).trans ?_
      refine (TwistedProduct.mk_eq_mk_iff.2 ⟨h, by rw [mul_one, one_mul], ?_⟩).symm
      exact (unitCoset_mem_fixedSet J h hh).symm
    have he (g : G) : (cosetHom hy).toFun (g : G ⧸ J.map H.subtype) =
        TwistedProduct.mk g ((1 : H) : H ⧸ J) :=
      (TwistedProduct.smul_mk g (1 : G) ((1 : H) : H ⧸ J)).trans (by rw [mul_one])
    refine of_eq_of_bijective (cosetHom hy) ⟨fun a b h ↦ ?_, fun z ↦ ?_⟩ fun q ↦ ?_
    · induction a using QuotientGroup.induction_on with | H a => ?_
      induction b using QuotientGroup.induction_on with | H b => ?_
      obtain ⟨k, hk, h'⟩ := TwistedProduct.mk_eq_mk_iff.1 ((he a).symm.trans (h.trans (he b)))
      have h3 : ((1 : H) : H ⧸ J) = ((k * 1 : H) : H ⧸ J) := h'
      refine QuotientGroup.eq.2 ⟨k, ?_, by rw [hk, inv_mul_cancel_left]; rfl⟩
      have h4 := QuotientGroup.eq.1 h3
      rwa [inv_one, one_mul, mul_one] at h4
    · obtain ⟨g, a, rfl⟩ := TwistedProduct.mk_surjective z
      induction a using QuotientGroup.induction_on with | H h => ?_
      refine ⟨((g * h : G) : G ⧸ J.map H.subtype), (he _).trans ?_⟩
      refine TwistedProduct.mk_eq_mk_iff.2 ⟨h⁻¹, by simp, ?_⟩
      change ((1 : H) : H ⧸ J) = ((h⁻¹ * h : H) : H ⧸ J)
      rw [inv_mul_cancel]
    · induction q using QuotientGroup.induction_on with | H g => ?_
      refine (congrArg _ (he g)).trans ?_
      refine (congrArg (GSpaceCat.inducedAction X H).toFun
        (GSpaceCat.induceHom_mk (cosetHom hx) g ((1 : H) : H ⧸ J))).trans ?_
      refine (GSpaceCat.inducedAction_mk g _).trans ?_
      exact congrArg (g • ·) (one_smul H _)
  exact (DFunLike.congr_fun h1 (of Y)).trans (hR Y)

end Induction

end RetractClassGroupOver

end TopComb
