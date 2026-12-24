module

public import TopComb.ClassifyingSpaces.CircleActions.TorusLocalization
public import TopComb.ClassifyingSpaces.CircleActions.TorusProducts

/-!
# Fixed points of torus actions

Let `T` be a torus. If `T` acts trivially on `F`, then `H^*(F_T; K) ≅ H^*(BT; K) ⊗ H^*(F; K)`. For a
`T`-complex `X` of bounded dimension with finitely many isotropy groups the localization theorem
therefore gives `S⁻¹ H^*(X_T; K) ≅ S⁻¹ (H^*(BT; K) ⊗ H^*(X^T; K))`. In characteristic zero `X` has a
fixed point if and only if `X_T → BT` has a section, and if and only if `H^*(BT; K) → H^*(X_T; K)`
is injective. See T. tom Dieck, *Transformation Groups*, de Gruyter 1987, III.(3.13), (3.14).

* `TopComb.TorusBorel.trivialHomeomorph`: `F_T ≅ BT × F` for a trivial action;
* `TopComb.TorusBorel.exists_trivialTensorEquiv`: the cohomology of `F_T`;
* `TopComb.TorusBorel.IsLocalIso.exists_localizedTensorEquiv`: the localized cohomology of `X_T`;
* `TopComb.TorusBorel.fixedPoint_section_injective`: the criterion for fixed points.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology MulAction TauCeti DirectSum TensorProduct

namespace TopComb.TorusBorel

variable {k : ℕ}

/-! ### Trivial actions -/

section Trivial

variable {F : Type} [TopologicalSpace F] [MulAction (Fin k → Circle) F]
  (hF : ∀ (g : Fin k → Circle) (x : F), g • x = x)

/-- For a trivial action the Borel construction `F_T` is the product `BT × F`. -/
def trivialHomeomorph :
    JoinBorel.Space (Fin k → Circle) F ≃ₜ MilnorJoin.Base (Fin k → Circle) × F :=
  let q : MilnorJoin (Fin k → Circle) × F → MilnorJoin.Base (Fin k → Circle) × F :=
    Prod.map (Quotient.mk _) id
  have hq : IsOpenQuotientMap q :=
    MulAction.isOpenQuotientMap_quotientMk.prodMap IsOpenQuotientMap.id
  have hr {x y} : q x = q y ↔
      orbitRel (Fin k → Circle) (MilnorJoin (Fin k → Circle) × F) x y := by
    constructor
    · intro h
      obtain ⟨g, hg⟩ := Quotient.exact (congrArg Prod.fst h)
      exact ⟨g, Prod.ext hg ((hF g _).trans (congrArg Prod.snd h).symm)⟩
    · rintro ⟨g, rfl⟩
      exact Prod.ext (Quotient.sound ⟨g, rfl⟩) (hF g _)
  (Equiv.ofBijective (Quotient.lift q fun _ _ h ↦ hr.2 h)
    ⟨fun a b ↦ Quotient.inductionOn₂ a b fun _ _ h ↦ Quotient.sound (hr.1 h),
      fun y ↦ (hq.surjective y).imp' (Quotient.mk _) fun _ h ↦ h⟩).toHomeomorphOfContinuousOpen
    (hq.continuous.quotient_lift _)
    (IsOpenMap.of_comp (f := Quotient.mk (orbitRel (Fin k → Circle)
      (MilnorJoin (Fin k → Circle) × F))) continuous_quotient_mk' Quotient.mk_surjective
        hq.isOpenMap)

/-- The projection `F_T → F` for a trivial action. -/
def trivialProjection : C(JoinBorel.Space (Fin k → Circle) F, F) :=
  ContinuousMap.snd.comp (trivialHomeomorph hF : C(_, MilnorJoin.Base (Fin k → Circle) × F))

/-- **The Borel cohomology of a trivial action**: there is an isomorphism of `H^*(BT; K)`-algebras
`H^*(BT; K) ⊗ H^*(F; K) ≅ H^*(F_T; K)` that maps `r ⊗ x` to the product of the pullbacks of `r` and
`x`. -/
theorem exists_trivialTensorEquiv (K : Type) [CommRing K] :
    ∃ e : (BaseRing K k ⊗[K] CohomologyRing K (TopCat.of F)) ≃ₐ[BaseRing K k] BorelRing K k F,
      ∀ r x, e (r ⊗ₜ x) = baseMap K k F r *
        cohomologyRingMap (TopCat.ofHom (trivialProjection hF)) x := by
  obtain ⟨e, h₁, h₂⟩ := hasTensorCohomology_torus (K := K) (F := F) k
  let a : C(JoinBorel.Space (Fin k → Circle) F, MilnorJoin.Base (Fin k → Circle) × F) :=
    trivialHomeomorph hF
  obtain ⟨ea, hea⟩ : ∃ ea :
      CohomologyRing K (TopCat.of (MilnorJoin.Base (Fin k → Circle) × F)) ≃ₐ[K] BorelRing K k F, ∀ z, ea z = cohomologyRingMap (TopCat.ofHom a) z :=
    ⟨cohomologyRingEquiv (TopCat.ofHom a)
      (bijective_cohomologyMap_homeomorph K (trivialHomeomorph hF)), fun _ ↦ rfl⟩
  have hproj : TopCat.ofHom a ≫ TopCat.ofHom
      (ContinuousMap.fst : C(MilnorJoin.Base (Fin k → Circle) × F, _)) =
        TopCat.ofHom (JoinBorel.proj (Fin k → Circle) F) :=
    TopCat.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl
  let c := (Algebra.TensorProduct.comm K (BaseRing K k) (CohomologyRing K (TopCat.of F))).trans
    (e.trans ea)
  have h₁' (r : BaseRing K k) : c (r ⊗ₜ 1) = baseMap K k F r := by
    refine (congrArg ea (h₂ r)).trans ?_
    rw [hea, ← cohomologyRingMap_comp, hproj]
  have h₂' (x : CohomologyRing K (TopCat.of F)) : c (1 ⊗ₜ x) =
      cohomologyRingMap (TopCat.ofHom (trivialProjection hF)) x := by
    refine (congrArg ea (h₁ x)).trans ?_
    rw [hea, ← cohomologyRingMap_comp]
    rfl
  refine ⟨AlgEquiv.ofRingEquiv (f := c.toRingEquiv) h₁', fun r x ↦ ?_⟩
  have h : r ⊗ₜ[K] x = (r ⊗ₜ 1) * (1 ⊗ₜ x) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  change c (r ⊗ₜ[K] x) = _
  rw [h, map_mul, h₁', h₂']

end Trivial

/-- The torus acts trivially on the fixed point set. -/
theorem fixedSet_smul (X : Type) [MulAction (Fin k → Circle) X] (g : Fin k → Circle)
    (x : fixedSetSubMulAction (Fin k → Circle) X) : g • x = x := Subtype.ext (x.2 g)

section Fixed

variable {X : Type} [TopologicalSpace X] [MulAction (Fin k → Circle) X]

/-- **The localized Borel cohomology in terms of the fixed point set** (T. tom Dieck,
*Transformation Groups*, III.(3.13)). If the localization property holds for `X^T`, there is an
isomorphism of `S⁻¹ H^*(BT; K)`-modules
`S⁻¹ H^*(X_T; K) ≅ S⁻¹ (H^*(BT; K) ⊗ H^*(X^T; K))` that maps `x / s` to `z / s` whenever the
restriction of `x` to `X^T` is the class of `z`. -/
theorem IsLocalIso.exists_localizedTensorEquiv {K : Type} [CommRing K]
    (h : IsLocalIso K (fixedSetSubMulAction (Fin k → Circle) X)) :
    ∃ Φ : LocalizedModule (characterDenominators K k) (BorelRing K k X)
        ≃ₗ[Localization (characterDenominators K k)]
          LocalizedModule (characterDenominators K k) (BaseRing K k ⊗[K]
            CohomologyRing K (TopCat.of (fixedSetSubMulAction (Fin k → Circle) X))),
      ∀ (e : (BaseRing K k ⊗[K]
          CohomologyRing K (TopCat.of (fixedSetSubMulAction (Fin k → Circle) X)))
            ≃ₐ[BaseRing K k] BorelRing K k (fixedSetSubMulAction (Fin k → Circle) X)),
        (∀ r x, e (r ⊗ₜ x) = baseMap K k _ r *
          cohomologyRingMap (TopCat.ofHom (trivialProjection (fixedSet_smul X))) x) →
        ∀ x z s, restriction K (fixedSetSubMulAction (Fin k → Circle) X) x = e z →
          Φ (LocalizedModule.mk x s) = LocalizedModule.mk z s := by
  obtain ⟨e, he⟩ := exists_trivialTensorEquiv
    (F := fixedSetSubMulAction (Fin k → Circle) X) (fixedSet_smul X) K
  let ψ := LocalizedModule.map (characterDenominators K k) e.toLinearMap
  have hψ : Function.Bijective ψ := by
    constructor
    · exact LocalizedModule.map_injective _ _ e.injective
    · exact LocalizedModule.map_surjective _ _ e.surjective
  let Ψ := LinearEquiv.ofBijective ψ hψ
  refine ⟨(LinearEquiv.ofBijective _ h.bijective_map).trans Ψ.symm, fun e' he' x z s hx ↦ ?_⟩
  have hee : ∀ w, e' w = e w := by
    intro w
    induction w using TensorProduct.inductionOn with
    | add y z hy hz => rw [map_add, map_add, hy, hz]
    | tmul r x => exact (he' r x).trans (he r x).symm
  refine Ψ.symm_apply_eq.2 ?_
  change LocalizedModule.map _ _ _ = LocalizedModule.map _ _ _
  rw [LocalizedModule.map_mk, LocalizedModule.map_mk]
  exact congrArg (LocalizedModule.mk · s) (hx.trans (hee z))

/-- A fixed point gives a section of the projection `X_T → BT`. -/
theorem exists_section_of_fixedPoint (h : (fixedPoints (Fin k → Circle) X).Nonempty) :
    ∃ σ : C(MilnorJoin.Base (Fin k → Circle), JoinBorel.Space (Fin k → Circle) X),
      (JoinBorel.proj (Fin k → Circle) X).comp σ = ContinuousMap.id _ := by
  obtain ⟨x, hx⟩ := h
  exact ⟨MilnorJoin.onOrbits (⟨fun e ↦ (e, x), by fun_prop⟩ : C(MilnorJoin (Fin k → Circle),
    MilnorJoin (Fin k → Circle) × X)) fun g e ↦ Prod.ext rfl (hx g).symm,
      ContinuousMap.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl⟩

/-- If the projection `X_T → BT` has a section, the pullback on cohomology is injective. -/
theorem injective_basePull_of_section (K : Type) [CommRing K]
    {σ : C(MilnorJoin.Base (Fin k → Circle), JoinBorel.Space (Fin k → Circle) X)}
    (hσ : (JoinBorel.proj (Fin k → Circle) X).comp σ = ContinuousMap.id _) (n : ℕ) :
    Function.Injective (JoinBorel.basePull (G := Fin k → Circle) K X n) := by
  refine Function.LeftInverse.injective (g := cohomologyMap (TopCat.ofHom σ) n) fun w ↦ ?_
  refine (cohomologyMap_comp (TopCat.ofHom σ)
    (TopCat.ofHom (JoinBorel.proj (Fin k → Circle) X)) n w).symm.trans ?_
  have h : TopCat.ofHom σ ≫ TopCat.ofHom (JoinBorel.proj (Fin k → Circle) X) = 𝟙 _ :=
    congrArg TopCat.ofHom hσ
  rw [h]
  exact cohomologyMap_id n w

variable [ContinuousSMul (Fin k → Circle) X]

/-- **The criterion for fixed points** (T. tom Dieck, *Transformation Groups*, III.(3.14)). Let `X`
be a `T`-complex of bounded dimension with finitely many isotropy groups and `K` a field of
characteristic zero. Then the following are equivalent: `X` has a fixed point; the projection
`X_T → BT` has a section; the pullback `H^n(BT; K) → H^n(X_T; K)` is injective for every `n`. -/
theorem fixedPoint_section_injective (K : Type) [Field K] [CharZero K]
    (L : GCWComplex (Fin k → Circle) (univ : Set X)) {d : ℕ} (hd : L.skeletonLT d = univ)
    (hfin : (range (stabilizer (Fin k → Circle) : X → Subgroup (Fin k → Circle))).Finite) :
    List.TFAE [(fixedPoints (Fin k → Circle) X).Nonempty,
      ∃ σ : C(MilnorJoin.Base (Fin k → Circle), JoinBorel.Space (Fin k → Circle) X),
        (JoinBorel.proj (Fin k → Circle) X).comp σ = ContinuousMap.id _,
      ∀ n, Function.Injective (JoinBorel.basePull (G := Fin k → Circle) K X n)] := by
  tfae_have 1 → 2 := exists_section_of_fixedPoint
  tfae_have 2 → 3 := fun ⟨_, hσ⟩ ↦ injective_basePull_of_section K hσ
  tfae_have 3 → 1 := by
    intro hinj
    by_contra he
    obtain ⟨m, s, hs, h⟩ := exists_denominator_eq_zero_of_complex L K hd hfin
    let i : EquivariantMap (Fin k → Circle) X
        (subMulActionCompl (fixedSetSubMulAction (Fin k → Circle) X)) :=
      ⟨⟨fun x ↦ ⟨x, fun hx ↦ he ⟨x, hx⟩⟩, continuous_id.subtype_mk _⟩, fun _ _ ↦ rfl⟩
    have h₀ : JoinBorel.basePull K X m s = 0 := by
      rw [← JoinBorel.pull_basePull i, h, map_zero]
    have hs₀ : s = 0 := hinj m (h₀.trans (map_zero _).symm)
    exact ne_zero_of_mem_characterDenominators hs (by rw [hs₀, map_zero])
  tfae_finish

end Fixed

end TopComb.TorusBorel
