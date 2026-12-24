module

public import TopComb.CechBorel.FixedPointModules.EvaluationDegrees

/-!
# Restriction to a subspace fixed by a cyclic group, and evaluation

Let `G` be a discrete group, `ι : C → G` a homomorphism from a cyclic group of prime order `p`,
`(X, A)` a pair of `G`-spaces and `F ⊂ X` a `G`-invariant subspace on which `C` acts trivially. The
restriction to `(F, F ∩ A)` followed by the homomorphism `Θ` of
`TopComb.CechBorel.FixedPointModules.CentralEvaluation` is a homomorphism

`Θ_F : H*_G(X, A; 𝔽_p) → H*(F, F ∩ A; 𝔽_p)`

(`TopComb.FixedPointModules.fixedPairEvaluation`). It satisfies `Θ_F(b x) = η(b) Θ_F(x)` for classes
`b` of `BG`, is compatible with products and with the connecting homomorphisms, and is natural.

Suppose that the restrictions from `X` to `F` and from `A` to `F ∩ A` are isomorphisms after
inverting a class `u` of even degree with `η(u) = 1`. If the restriction to the fibre
`H*_G(F, F ∩ A; 𝔽_p) → H*(F, F ∩ A; 𝔽_p)` is surjective and the groups `Hⁿ(F, F ∩ A; 𝔽_p)` are
finite dimensional, then `Θ_F` induces an isomorphism

`H*_G(X, A; 𝔽_p) ⊗_{H*(BG; 𝔽_p)} (𝔽_p)_η ≅ H*(F, F ∩ A; 𝔽_p)`

(`TopComb.FixedPointModules.bijective_specializedFixed`). If `G` acts trivially on `F`, it respects
the grading by the residue classes of the degrees
(`TopComb.FixedPointModules.specializedFixed_part_of_trivial`); in general there is an isomorphism
with this property (`TopComb.FixedPointModules.exists_gradedEquiv_of_surjective`).

This is a part of T. tom Dieck, *Transformation Groups* (de Gruyter 1987), III.(4.34).
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti AlgebraicTopology Set
open scoped DirectSum

namespace TopComb.FixedPointModules

open Volovikov.Periodicity (Cg Fp BG)
open CyclicCohomologyRing (Coh)
open CyclicPairs RelativeDouble

/-! ### Graded isomorphisms -/

section Graded

/-- A surjective linear map between internal direct sums that maps the summands to the summands with
the same index maps them onto these summands. -/
theorem map_eq_of_isInternal {K V W I : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [DecidableEq I] {P : I → Submodule K V}
    {Q : I → Submodule K W} (f : V →ₗ[K] W) (hf : Function.Surjective f)
    (hP : DirectSum.IsInternal P) (hQ : DirectSum.IsInternal Q)
    (h : ∀ i, ∀ x ∈ P i, f x ∈ Q i) (i : I) : (P i).map f = Q i := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 (h i)) fun q hq ↦ ?_
  obtain ⟨z, rfl⟩ := hf q
  obtain ⟨w, rfl⟩ := hP.2 z
  let g : (⨁ j, P j) →ₗ[K] ⨁ j, Q j := DirectSum.toModule K I _ fun j ↦
    DirectSum.lof K I (fun j ↦ Q j) j ∘ₗ (f ∘ₗ (P j).subtype).codRestrict (Q j)
      fun x ↦ h j x.1 x.2
  have hg (v : ⨁ j, P j) (j : I) : ((g v) j : W) = f (v j) := by
    induction v using DirectSum.induction_on with
    | zero => rw [map_zero]; exact (map_zero f).symm
    | add v v' hv hv' =>
      rw [map_add]
      exact (congrArg₂ (· + ·) hv hv').trans (map_add f _ _).symm
    | of k x =>
      have hk : g (DirectSum.of (fun j ↦ P j) k x) =
          DirectSum.of (fun j ↦ Q j) k ⟨f x, h k x.1 x.2⟩ := by
        change g (DirectSum.lof K I (fun j ↦ P j) k x) = _
        exact DirectSum.toModule_lof (M := fun j ↦ P j) K k x
      rw [hk]
      by_cases hkj : k = j
      · subst hkj
        refine (congrArg Subtype.val (DirectSum.of_eq_same (β := fun j ↦ Q j) k _)).trans ?_
        exact congrArg f (congrArg Subtype.val (DirectSum.of_eq_same (β := fun j ↦ P j) k x)).symm
      · refine (congrArg Subtype.val
          (DirectSum.of_eq_of_ne (β := fun j ↦ Q j) k j _ (Ne.symm hkj))).trans ?_
        exact ((congrArg f (congrArg Subtype.val
          (DirectSum.of_eq_of_ne (β := fun j ↦ P j) k j x (Ne.symm hkj)))).trans (map_zero f)).symm
  have hs : DirectSum.coeAddMonoidHom Q (g w) = f (DirectSum.coeAddMonoidHom P w) := by
    refine DFunLike.congr_fun (f := (DirectSum.coeAddMonoidHom Q).comp g.toAddMonoidHom)
      (g := f.toAddMonoidHom.comp (DirectSum.coeAddMonoidHom P))
      (DirectSum.addHom_ext fun k x ↦ ?_) w
    have hk : g (DirectSum.of (fun j ↦ P j) k x) =
        DirectSum.of (fun j ↦ Q j) k ⟨f x, h k x.1 x.2⟩ := by
      change g (DirectSum.lof K I (fun j ↦ P j) k x) = _
      exact DirectSum.toModule_lof (M := fun j ↦ P j) K k x
    refine (congrArg (DirectSum.coeAddMonoidHom Q) hk).trans
      ((DirectSum.coeAddMonoidHom_of Q k _).trans ?_)
    exact (congrArg f (DirectSum.coeAddMonoidHom_of P k x)).symm
  have hw : g w = DirectSum.of (fun j ↦ Q j) i ⟨_, hq⟩ :=
    hQ.1 (hs.trans (DirectSum.coeAddMonoidHom_of Q i ⟨_, hq⟩).symm)
  refine ⟨w i, (w i).2, (hg w i).symm.trans ?_⟩
  rw [hw]
  exact congrArg Subtype.val (DirectSum.of_eq_same (β := fun j ↦ Q j) i ⟨_, hq⟩)

variable {K : Type} [Field K] {G X Y : Type} [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]
  {A : SubMulAction G X} {B : SubMulAction G Y} {η : BaseRing K G →ₗ[K] K}

/-- A bijective map of the extensions of scalars that is induced by an equivariant map maps the part
in a residue class onto the part in the same residue class. -/
theorem PairSpecialized.map_part_eq {m : ℕ} [NeZero m]
    (hη : ∀ a, ¬ m ∣ a → ∀ b, η (cohomologyOf a b) = 0) (f : EquivariantMap G Y X)
    (h : ∀ y ∈ B, f y ∈ A) (hf : Function.Bijective (PairSpecialized.map K (η := η) f h))
    (d : ZMod m) :
    (PairSpecialized.part K (A := A) (η := η) m d).map (PairSpecialized.map K f h) =
      PairSpecialized.part K (A := B) m d := by
  exact map_eq_of_isInternal _ hf.2 (PairSpecialized.isInternal K hη)
    (PairSpecialized.isInternal K hη) (fun d q hq ↦ map_mem_part K m f h d hq) d

end Graded

/-- The action of `C` on an invariant subspace of points fixed by `C`. -/
theorem smul_subspace {p : ℕ} {G X : Type} [Group G] [MulAction G X] (ι : Cg p →* G)
    {F : SubMulAction G X} (hF : ∀ (a : Cg p), ∀ x ∈ F, ι a • x = x) (a : Cg p)
    (x : F) : ι a • x = x := Subtype.ext (hF a x.1 x.2)

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] (ι : Cg p →* G)
  {t : Coh p 2} (ht : t ≠ 0) {s : Coh p 1} (hs : s ≠ 0)
  {X : Type} [TopologicalSpace X] [MulAction G X] (A F : SubMulAction G X)

variable (hF : ∀ (a : Cg p), ∀ x ∈ F, ι a • x = x)

/-- **Restriction to `F` and evaluation for single spaces**, `Θ_F : H*_G(X; K) → H*(F; K)`. -/
def fixedEvaluation : CohomologyRing (ZMod p) (TopCat.of (borelSpace G X)) →ₐ[ZMod p]
    CohomologyRing (ZMod p) (TopCat.of F) :=
  (centralEvaluation ι ht hs (smul_subspace ι hF)).comp
    (cohomologyRingMap (TopCat.ofHom (borelMap (Volovikov.subMulActionIncl F))))

variable [ContinuousConstSMul G X]

/-- **Restriction to `F` and evaluation**, `Θ_F : H*_G(X, A; K) → H*(F, F ∩ A; K)`. -/
def fixedPairEvaluation : PairTotal (ZMod p) A →ₗ[ZMod p] PlainTotal p (partIn A F) :=
  centralPairEvaluation ι ht hs (smul_subspace ι hF) (partIn A F) ∘ₗ
    pairPullback (ZMod p) (Volovikov.subMulActionIncl F) fun _ h ↦ h

/-- `Θ_F(b x) = η(b) Θ_F(x)` for a class `b` of `BG`. -/
theorem fixedPairEvaluation_pairAction (b : BaseRing (ZMod p) G) (x : PairTotal (ZMod p) A) :
    fixedPairEvaluation ι ht hs A F hF (pairAction (ZMod p) A b x) =
      centralEta ι ht hs b • fixedPairEvaluation ι ht hs A F hF x := by
  have h₁ := pairPullback_pairAction (ZMod p) (A := A) (B := partIn A F)
    (Volovikov.subMulActionIncl F) (fun _ h ↦ h) b x
  rw [fixedPairEvaluation, LinearMap.comp_apply, h₁, centralPairEvaluation_pairAction]
  rfl

/-- The restriction to `(F, F ∩ A)` of a product `a x` with `a ∈ H*_G(X; K)` and
`x ∈ H*_G(X, A; K)`. -/
theorem restrictPair_smul (a : CohomologyRing (ZMod p) (TopCat.of (borelSpace G X)))
    (x : PairTotal (ZMod p) A) :
    pairPullback (ZMod p) (B := partIn A F) (Volovikov.subMulActionIncl F) (fun _ h ↦ h)
        ((show CohomologyRing (ZMod p) (borelPair A).fst from a) • x) =
      (show CohomologyRing (ZMod p) (borelPair (partIn A F)).fst from
        cohomologyRingMap (TopCat.ofHom (borelMap (Volovikov.subMulActionIncl F))) a) •
          pairPullback (ZMod p) (B := partIn A F) (Volovikov.subMulActionIncl F)
            (fun _ h ↦ h) x :=
  PairCohomology.map_smul_along
    (inducedPairMap (B := partIn A F) (Volovikov.subMulActionIncl F) fun _ h ↦ h) a x

/-- **Products**: `Θ_F(a x) = Θ_F(a) Θ_F(x)` for `a ∈ H*_G(X; K)` and `x ∈ H*_G(X, A; K)`. -/
theorem fixedPairEvaluation_smul (a : CohomologyRing (ZMod p) (TopCat.of (borelSpace G X)))
    (x : PairTotal (ZMod p) A) :
    fixedPairEvaluation ι ht hs A F hF
        ((show CohomologyRing (ZMod p) (borelPair A).fst from a) • x) =
      (show CohomologyRing (ZMod p) (pair (partIn A F : Set F)).fst from
        fixedEvaluation ι ht hs F hF a) • fixedPairEvaluation ι ht hs A F hF x := by
  have h₁ := restrictPair_smul A F a x
  have h₂ := centralPairEvaluation_smul ι ht hs (smul_subspace ι hF) (partIn A F)
    (cohomologyRingMap (TopCat.ofHom (borelMap (Volovikov.subMulActionIncl F))) a)
    (pairPullback (ZMod p) (B := partIn A F) (Volovikov.subMulActionIncl F) (fun _ h ↦ h) x)
  rw [fixedPairEvaluation, LinearMap.comp_apply, h₁, h₂]
  rfl

/-- `Θ_F` is compatible with the maps `H*(X, A) → H*(X)`. -/
theorem forget_fixedPairEvaluation (x : PairTotal (ZMod p) A) :
    PairCohomology.forget (ZMod p) (pair (partIn A F : Set F))
        (fixedPairEvaluation ι ht hs A F hF x) =
      fixedEvaluation ι ht hs F hF (PairCohomology.forget (ZMod p) (borelPair A) x) :=
  (forget_centralPairEvaluation ι ht hs (smul_subspace ι hF) (partIn A F) _).trans
    (congrArg (centralEvaluation ι ht hs (smul_subspace ι hF))
      (PairCohomology.forget_map
        (inducedPairMap (B := partIn A F) (Volovikov.subMulActionIncl F) fun _ h ↦ h) x))

/-- `Θ_F` is compatible with the products of relative classes. -/
theorem fixedPairEvaluation_relative_product (x y : PairTotal (ZMod p) A) :
    fixedPairEvaluation ι ht hs A F hF (PairCohomology.forget (ZMod p) (borelPair A) x • y) =
      PairCohomology.forget (ZMod p) (pair (partIn A F : Set F))
        (fixedPairEvaluation ι ht hs A F hF x) • fixedPairEvaluation ι ht hs A F hF y := by
  rw [forget_fixedPairEvaluation]
  exact fixedPairEvaluation_smul ι ht hs A F hF _ y

/-- `Θ_F` is compatible with the connecting homomorphisms: `Θ_F(δ y) = δ(Θ(y|_{F ∩ A}))` for
`y ∈ H*_G(A; K)`. -/
theorem fixedPairEvaluation_delta
    (y : CohomologyRing (ZMod p) (TopCat.of (borelSpace G A))) :
    fixedPairEvaluation ι ht hs A F hF (PairCohomology.delta (ZMod p) (borelPair A) y) =
      PairCohomology.delta (ZMod p) (pair (partIn A F : Set F))
        (centralEvaluation ι ht hs (F := partIn A F)
          (fun a x ↦ Subtype.ext (smul_subspace ι hF a x.1))
          (cohomologyRingMap (TopCat.ofHom (borelMap (subsetMap (A := A) (B := partIn A F)
            (Volovikov.subMulActionIncl F) fun _ h ↦ h))) y)) :=
  (congrArg _ (PairCohomology.map_delta
      (inducedPairMap (B := partIn A F) (Volovikov.subMulActionIncl F) fun _ h ↦ h) y)).trans
    (centralPairEvaluation_delta ι ht hs (smul_subspace ι hF) (partIn A F) _)

/-- The restriction of an equivariant map to invariant subspaces. -/
def restrictSubspace {X' : Type} [TopologicalSpace X'] [MulAction G X'] {F' : SubMulAction G X'}
    {F : SubMulAction G X} (f : EquivariantMap G X' X) (hf : ∀ x ∈ F', f x ∈ F) :
    EquivariantMap G F' F where
  toFun x := ⟨f x.1, hf x.1 x.2⟩
  continuous_toFun := by fun_prop
  map_smul' g x := Subtype.ext (f.map_smul' g x.1)

/-- **Naturality** of `Θ_F` for an equivariant map `f : (X', A') → (X, A)` with `f(F') ⊂ F`. -/
theorem fixedPairEvaluation_natural {X' : Type} [TopologicalSpace X'] [MulAction G X']
    [ContinuousConstSMul G X'] {A' F' : SubMulAction G X'}
    (hF' : ∀ (a : Cg p), ∀ x ∈ F', ι a • x = x) (f : EquivariantMap G X' X)
    (hA : ∀ x ∈ A', f x ∈ A) (hf : ∀ x ∈ F', f x ∈ F) (x : PairTotal (ZMod p) A) :
    fixedPairEvaluation ι ht hs A' F' hF' (pairPullback (ZMod p) f hA x) =
      PairCohomology.map (pairMap (B := (partIn A' F' : Set F')) (B' := (partIn A F : Set F))
          (restrictSubspace f hf).toContinuousMap fun x hx ↦ hA x.1 hx)
        (fixedPairEvaluation ι ht hs A F hF x) := by
  let k : EquivariantMap G F' X :=
    { toFun := fun x ↦ f x.1
      continuous_toFun := by fun_prop
      map_smul' := fun g x ↦ f.map_smul' g x.1 }
  have h₁ := pairPullback_comp (ZMod p) (C := partIn A' F') f hA (Volovikov.subMulActionIncl F')
    (fun _ h ↦ h) k (fun _ ↦ rfl) x
  have h₂ := pairPullback_comp (ZMod p) (B := partIn A F) (C := partIn A' F')
    (Volovikov.subMulActionIncl F) (fun _ h ↦ h) (restrictSubspace f hf)
    (fun x hx ↦ hA x.1 hx) k (fun _ ↦ rfl) x
  have h₃ := centralPairEvaluation_natural ι ht hs (smul_subspace ι hF) (smul_subspace ι hF')
    (B' := partIn A' F') (B := partIn A F) (restrictSubspace f hf) (fun x hx ↦ hA x.1 hx)
    (pairPullback (ZMod p) (Volovikov.subMulActionIncl F) (fun _ h ↦ h) x)
  rw [fixedPairEvaluation, LinearMap.comp_apply, h₁, ← h₂, h₃]
  rfl

/-! ### The isomorphisms -/

/-- **The homomorphism of III.(4.34)**: `Θ_F` on the extension of scalars,
`H*_G(X, A; K) ⊗_{H*(BG; K)} K_η → H*(F, F ∩ A; K)`. -/
def specializedFixed :
    PairSpecialized (ZMod p) A (centralEta ι ht hs) →ₗ[ZMod p] PlainTotal p (partIn A F) :=
  specializedEvaluation ι ht hs (smul_subspace ι hF) (partIn A F) ∘ₗ
    PairSpecialized.map (ZMod p) (Volovikov.subMulActionIncl F) fun _ h ↦ h

/-- The homomorphism on the class of `x`. -/
theorem specializedFixed_mk (x : PairTotal (ZMod p) A) :
    specializedFixed ι ht hs A F hF (Submodule.Quotient.mk x) =
      fixedPairEvaluation ι ht hs A F hF x := rfl

variable {A F} (hres : Function.Bijective (PairSpecialized.map (ZMod p) (η := centralEta ι ht hs)
    (A := A) (B := partIn A F) (Volovikov.subMulActionIncl F) fun _ h ↦ h))
  (hfin : ∀ n, Module.Finite (ZMod p) (PlainGroup (ZMod p) (partIn A F) n))

include hres hfin

/-- **III.(4.34) if the cohomology of the fixed pair lifts**: if restriction to `F` is an
isomorphism after extension of scalars, and `H*_G(F, F ∩ A; K) → H*(F, F ∩ A; K)` is surjective with
finite dimensional groups on the right, then
`Θ_F : H*_G(X, A; K) ⊗_{H*(BG; K)} K_η → H*(F, F ∩ A; K)` is an isomorphism. -/
theorem bijective_specializedFixed
    (h : ∀ n, Function.Surjective (fibreRestriction (ZMod p) (partIn A F) n)) :
    Function.Bijective (specializedFixed ι ht hs A F hF) :=
  (bijective_specializedEvaluation ι ht hs (smul_subspace ι hF) (partIn A F) hfin h).comp hres

include hF in
/-- **The grading of III.(4.34) if the cohomology of the fixed pair lifts**: let moreover `η` vanish
in the degrees that are not divisible by `m`. There is an isomorphism of the extension of scalars
with `H*(F, F ∩ A; K)` that maps the part in a residue class `d` modulo `m` onto the sum of the
groups in the degrees belonging to `d`. -/
theorem exists_gradedEquiv_of_surjective {m : ℕ} [NeZero m]
    (hη : ∀ a, ¬ m ∣ a → ∀ b, centralEta ι ht hs (cohomologyOf a b) = 0)
    (h : ∀ n, Function.Surjective (fibreRestriction (ZMod p) (partIn A F) n)) :
    ∃ E : PairSpecialized (ZMod p) A (centralEta ι ht hs) ≃ₗ[ZMod p] PlainTotal p (partIn A F),
      ∀ d : ZMod m, (PairSpecialized.part (ZMod p) (A := A) m d).map E.toLinearMap =
        LinearMap.range
          (residueProjection (K := ZMod p) m (PlainGroup (ZMod p) (partIn A F)) d) := by
  choose l hl using fun n ↦ exists_rightInverse_of_surjective_projective _ (h n)
  have hl' : ∀ n y, fibreRestriction (ZMod p) (partIn A F) n (l n y) = y :=
    fun n y ↦ LinearMap.congr_fun (hl n) y
  let R := LinearEquiv.ofBijective _ hres
  let L := LinearEquiv.ofBijective _
    (bijective_liftSpecialized ι ht hs (smul_subspace ι hF) (partIn A F) hfin l hl')
  refine ⟨R.trans L.symm, fun d ↦ ?_⟩
  have h₁ := PairSpecialized.map_part_eq hη _ (fun _ h ↦ h) hres d
  have h₂ := map_liftSpecialized l (centralEta ι ht hs) hl' hfin hη d
  rw [LinearEquiv.coe_trans, Submodule.map_comp]
  refine (congrArg (Submodule.map L.symm.toLinearMap) (h₁.trans h₂.symm)).trans ?_
  rw [← Submodule.map_comp]
  have h₃ : L.symm.toLinearMap ∘ₗ liftSpecialized l (centralEta ι ht hs) = LinearMap.id :=
    LinearMap.ext fun y ↦ L.symm_apply_apply y
  rw [h₃, Submodule.map_id]

/-- **III.(4.34) for a trivial action on the fixed pair**: if `G` acts trivially on `F` then
`Θ_F : H*_G(X, A; K) ⊗_{H*(BG; K)} K_η → H*(F, F ∩ A; K)` is an isomorphism. -/
theorem bijective_specializedFixed_of_trivial (hG : ∀ (g : G) (x : F), g • x = x) :
    Function.Bijective (specializedFixed ι ht hs A F hF) :=
  (bijective_specializedEvaluation_of_trivial hG (partIn A F) ι ht hs hfin).comp hres

/-- **The grading of III.(4.34) for a trivial action on the fixed pair**: let `η` vanish in the
degrees that are not divisible by `m`. If `G` acts trivially on `F`, then `Θ_F` maps the part of the
extension of scalars in a residue class `d` modulo `m` onto the sum of the groups `Hⁿ(F, F ∩ A; K)`
with `n` in `d`. -/
theorem specializedFixed_part_of_trivial {m : ℕ} [NeZero m]
    (hη : ∀ a, ¬ m ∣ a → ∀ b, centralEta ι ht hs (cohomologyOf a b) = 0)
    (hG : ∀ (g : G) (x : F), g • x = x) (d : ZMod m) :
    (PairSpecialized.part (ZMod p) m d).map (specializedFixed ι ht hs A F hF) =
      LinearMap.range
        (residueProjection (K := ZMod p) m (PlainGroup (ZMod p) (partIn A F)) d) := by
  rw [specializedFixed, Submodule.map_comp, PairSpecialized.map_part_eq hη _ _ hres d]
  exact specializedEvaluation_part_of_trivial hG (partIn A F) ι ht hs hfin hη d

end TopComb.FixedPointModules
