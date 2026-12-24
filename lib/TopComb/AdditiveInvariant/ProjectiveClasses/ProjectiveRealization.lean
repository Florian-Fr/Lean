module

public import TopComb.AdditiveInvariant.PointedClasses.DeltaHomology
public import TopComb.AdditiveInvariant.ProjectiveClasses.FreeWedges
public import TopComb.AdditiveInvariant.ProjectiveClasses.ProjectiveInvariant
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Realization of projective modules by free `G`-complexes

Let `G` be a finite group. If the reduced integral homology of a free pointed `G`-complex `X` of
finite type is concentrated in degree `n`, where it is a finitely generated projective
`ℤ[G]`-module `P`, then the class of `X` in `K₀(ℤ[G])` is `(-1)ⁿ [P]`
(`projectiveClass_eq_of_concentrated`). Every finitely generated projective module `P` occurs in
degree `2` (`exists_isFreeFiniteTypeGComplex_of_projective`): `P` is the cokernel of an injective
endomorphism of a free module of countable rank (`exists_injective_exact_of_projective`); this
endomorphism is realized by a map of a wedge of free `G`-spheres, and its mapping cone is the
complex. It follows that the homomorphism `K(𝔄_G(1)) → K₀(ℤ[G])` is surjective
(`ConeGroup.surjective_toProjectiveClassGroup`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Pretriangulated DerivedCategory MonoidAlgebra TauCeti
  TauCeti.DerivedDeRham Function Topology Set TopComb.PointedGSpace TopComb.GTopPair
  TopComb.GHomologyTheory

universe w u

namespace TopComb

/-! ### Projective modules as cokernels -/

section Cokernel

variable {R : Type u} [Ring R]

/-- If `p : M → P` has the section `i`, then `P` is the cokernel of an injective endomorphism of the
direct sum of countably many copies of `M`. -/
theorem exists_injective_exact_of_section {M P : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup P] [Module R P] (p : M →ₗ[R] P) (i : P →ₗ[R] M) (h : p ∘ₗ i = .id) :
    ∃ ψ : (ℕ →₀ M) →ₗ[R] (ℕ →₀ M), Injective ψ ∧ Exact ψ (p ∘ₗ Finsupp.lapply 0) := by
  have hp (x : P) : p (i x) = x := LinearMap.congr_fun h x
  let ε : (ℕ →₀ M) →ₗ[R] (ℕ →₀ M) := Finsupp.mapRange.linearMap (i ∘ₗ p)
  have hε (x : ℕ →₀ M) (k : ℕ) : ε x k = i (p (x k)) := rfl
  let σ : (ℕ →₀ M) →ₗ[R] (ℕ →₀ M) := Finsupp.lmapDomain M R Nat.succ
  have hσ (x : ℕ →₀ M) (k : ℕ) : σ x (k + 1) = x k :=
    Finsupp.mapDomain_apply_of_injective Nat.succ_injective x k
  have hσ0 (x : ℕ →₀ M) : σ x 0 = 0 :=
    Finsupp.mapDomain_of_notMem_range x 0 (by simp)
  let ψ := LinearMap.id - ε + σ ∘ₗ ε
  have h0 (x : ℕ →₀ M) : ψ x 0 = x 0 - i (p (x 0)) := by
    change (x - ε x + σ (ε x)) 0 = _
    rw [Finsupp.add_apply, Finsupp.sub_apply, hσ0, hε, add_zero]
  have h1 (x : ℕ →₀ M) (k : ℕ) : ψ x (k + 1) = x (k + 1) - i (p (x (k + 1))) + i (p (x k)) := by
    change (x - ε x + σ (ε x)) (k + 1) = _
    rw [Finsupp.add_apply, Finsupp.sub_apply, hσ, hε, hε]
  refine ⟨ψ, ?_, fun y ↦ ⟨fun hy ↦ ?_, ?_⟩⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have hx0 (k : ℕ) : p (x k) = 0 := by
      have := congrArg p (h1 x k)
      rw [hx] at this
      simpa [hp] using this.symm
    ext k
    rcases k with _ | k
    · simpa [hx, hx0] using (h0 x).symm
    · simpa [hx, hx0] using (h1 x k).symm
  · have hy' : p (y 0) = 0 := hy
    let τ : ℕ →₀ M := (ε y).comapDomain Nat.succ Nat.succ_injective.injOn
    have hτ (k : ℕ) : τ k = i (p (y (k + 1))) := rfl
    refine ⟨y - ε y + τ, ?_⟩
    have hx (k : ℕ) : (y - ε y + τ) k = y k - i (p (y k)) + i (p (y (k + 1))) := rfl
    ext k
    rcases k with _ | k
    · rw [h0, hx]
      simp [hp, hy']
    · rw [h1, hx, hx]
      simp [hp]
  · rintro ⟨x, rfl⟩
    change p (ψ x 0) = 0
    rw [h0, map_sub, hp, sub_self]

/-- **Projective modules as cokernels**: a finitely generated projective module is the cokernel of
an injective endomorphism of every module with a basis indexed by `ℕ × Fin n`, for some `n`. -/
theorem exists_injective_exact_of_projective (P : Type u) [AddCommGroup P] [Module R P]
    [Module.Finite R P] [Module.Projective R P] :
    ∃ n : ℕ, ∀ (V : Type u) [AddCommGroup V] [Module R V], Module.Basis (ℕ × Fin n) R V →
      ∃ (ψ : V →ₗ[R] V) (π : V →ₗ[R] P), Injective ψ ∧ Exact ψ π ∧ Surjective π := by
  obtain ⟨n, p', hp'⟩ := Module.Finite.exists_fin' R P
  let p : (Fin n →₀ R) →ₗ[R] P := p' ∘ₗ (Finsupp.linearEquivFunOnFinite R R (Fin n)).toLinearMap
  have hp : Surjective p := hp'.comp (Finsupp.linearEquivFunOnFinite R R (Fin n)).surjective
  obtain ⟨i, hi⟩ := Module.projective_lifting_property p .id hp
  obtain ⟨ψ, h₁, h₂⟩ := exists_injective_exact_of_section p i hi
  refine ⟨n, fun V _ _ b ↦ ?_⟩
  let e : V ≃ₗ[R] (ℕ →₀ Fin n →₀ R) := b.repr.trans (Finsupp.curryLinearEquiv R)
  refine ⟨e.symm.toLinearMap ∘ₗ ψ ∘ₗ e.toLinearMap, p ∘ₗ Finsupp.lapply 0 ∘ₗ e.toLinearMap,
    e.symm.injective.comp (h₁.comp e.injective), fun y ↦ (h₂ (e y)).trans ⟨?_, ?_⟩,
    hp.comp fun y ↦ ⟨e.symm (Finsupp.single 0 y), by simp⟩⟩
  · rintro ⟨x, hx⟩
    exact ⟨e.symm x, by simp [hx]⟩
  · rintro ⟨x, rfl⟩
    exact ⟨e x, by simp⟩

/-- The class of a projective module in degree `n` of the derived category. -/
theorem perfectClass_singleFunctor [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    (P : (finiteProjectiveModules R).FullSubcategory) (n : ℤ) :
    perfectClass ((singleFunctor (ModuleCat.{u} R) n).obj P.obj) =
      (n.negOnePow : ℤ) • (SplitK0.of.{u} P : ProjectiveClassGroup R) := by
  let K := (HomologicalComplex.single (finiteProjectiveModules R).FullSubcategory (.up ℤ) n).obj P
  have hs : ∀ m ∉ ({n} : Finset ℤ), IsZero (K.X m) := fun m hm ↦
    HomologicalComplex.isZero_single_obj_X _ _ _ _ (by simpa using hm)
  let e : Q.obj (forgetProjective.obj K) ≅ (singleFunctor (ModuleCat.{u} R) n).obj P.obj :=
    Q.mapIso ((HomologicalComplex.singleMapHomologicalComplex
      (finiteProjectiveModules R).ι (.up ℤ) n).app P) ≪≫
        ((singleFunctorIsoCompQ (ModuleCat.{u} R) n).app P.obj).symm
  rw [perfectClass_eq hs e, SplitK0.eulerChar_def, Finset.sum_singleton]
  exact congrArg _ (SplitK0.of_congr (HomologicalComplex.singleObjXSelf _ n P))

end Cokernel

variable {G : Type} [Group G]

/-- The homology in degree `-n` of the complex over the group ring. -/
def homologyGroupRingComplexIso (C : ChainComplex (Rep ℤ G) ℕ) (n : ℕ) :
    ((groupRingComplex G).obj C).homology (-(n : ℤ)) ≅
      Rep.toModuleMonoidAlgebra.obj (C.homology n) :=
  ((Rep.toModuleMonoidAlgebra.mapHomologicalComplex _).obj C).extendHomologyIso
      ComplexShape.embeddingDownNat rfl ≪≫
    (C.sc n).mapHomologyIso Rep.toModuleMonoidAlgebra

theorem isZero_homology_groupRingComplex (C : ChainComplex (Rep ℤ G) ℕ) (i : ℤ)
    (hi : ∀ n : ℕ, -(n : ℤ) ≠ i) : IsZero (((groupRingComplex G).obj C).homology i) :=
  (HomologicalComplex.extend_exactAt _ _ _ hi).isZero_homology

namespace PointedGSpace

variable [TopologicalSpace G]

section Derived

variable [HasDerivedCategory.{w} (ModuleCat.{0} ℤ[G])]

/-- The homology of the chains of a pointed `G`-space is its reduced homology. -/
def homologyChainsIso (X : PointedGSpace.{0} G) [ContinuousSMul G X] (n : ℕ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{0} ℤ[G]) (-(n : ℤ))).obj (chains X) ≅
      reducedHomology X n :=
  (DerivedCategory.homologyFunctorFactors _ (-(n : ℤ))).app _ ≪≫ homologyGroupRingComplexIso _ n

/-- If the reduced homology of `X` is concentrated in degree `n`, then the chains of `X` are
isomorphic to the homology module in degree `n`. -/
theorem nonempty_chains_iso_single (X : PointedGSpace.{0} G) [ContinuousSMul G X] (n : ℕ)
    (h : ∀ q ≠ n, Subsingleton (reducedHomology X q)) :
    Nonempty (chains X ≅ (singleFunctor (ModuleCat.{0} ℤ[G]) (-(n : ℤ))).obj
      (reducedHomology X n)) := by
  have hz (i : ℤ) (hi : i ≠ -(n : ℤ)) :
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{0} ℤ[G]) i).obj (chains X)) := by
    by_cases hq : ∃ q : ℕ, -(q : ℤ) = i
    · obtain ⟨q, rfl⟩ := hq
      have := h q (by lia)
      exact (ModuleCat.isZero_of_subsingleton _).of_iso (homologyChainsIso X q)
    · exact (isZero_homology_groupRingComplex _ i fun q hq' ↦ hq ⟨q, hq'⟩).of_iso
        ((DerivedCategory.homologyFunctorFactors _ i).app _)
  have h₁ : (chains X).IsGE (-(n : ℤ)) := (isGE_iff _ _).2 fun i hi ↦ hz i hi.ne
  have h₂ : (chains X).IsLE (-(n : ℤ)) := (isLE_iff _ _).2 fun i hi ↦ hz i hi.ne'
  obtain ⟨M, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE (chains X) (-(n : ℤ))
  let e' : M ≅ reducedHomology X n :=
    ((singleFunctorCompHomologyFunctorIso (ModuleCat.{0} ℤ[G]) (-(n : ℤ))).app M).symm ≪≫
      (DerivedCategory.homologyFunctor (ModuleCat.{0} ℤ[G]) (-(n : ℤ))).mapIso e.symm ≪≫
        homologyChainsIso X n
  exact ⟨e ≪≫ (singleFunctor (ModuleCat.{0} ℤ[G]) (-(n : ℤ))).mapIso e'⟩

end Derived

end PointedGSpace

/-- **Complexes with homology in one degree**: if the reduced homology of `X` is concentrated in
degree `n` and isomorphic to the finitely generated projective module `P`, then the class of `X` in
`K₀(ℤ[G])` is `(-1)ⁿ [P]`. -/
theorem projectiveClass_eq_of_concentrated [TopologicalSpace G]
    (X : (IsFreeFiniteTypeGComplex (G := G)).FullSubcategory) [ContinuousSMul G X.obj] (n : ℕ)
    (h : ∀ q ≠ n, Subsingleton (reducedHomology X.obj q))
    (P : (finiteProjectiveModules ℤ[G]).FullSubcategory)
    (e : reducedHomology X.obj n ≃ₗ[ℤ[G]] P.obj) :
    projectiveClass X = (-1) ^ n • (SplitK0.of.{0} P : ProjectiveClassGroup ℤ[G]) := by
  let := HasDerivedCategory.standard (ModuleCat.{0} ℤ[G])
  obtain ⟨i⟩ := nonempty_chains_iso_single X.obj n h
  refine (perfectClass_congr (i ≪≫ (singleFunctor (ModuleCat.{0} ℤ[G]) (-(n : ℤ))).mapIso
    e.toModuleIso)).trans ((perfectClass_singleFunctor P _).trans ?_)
  congr 1
  simp [Int.negOnePow_def]

/-! ### Realization -/

variable [TopologicalSpace G] [DiscreteTopology G]

omit [TopologicalSpace G] [DiscreteTopology G] in
/-- The stabilizers of a mapping cone are trivial away from the base point if those of the two
spaces are. -/
theorem PointedGSpace.stabilizer_cone {X Y : PointedGSpace.{0} G} (f : X ⟶ Y)
    (hX : ∀ x : X, x ≠ X.pt → MulAction.stabilizer G x = ⊥)
    (hY : ∀ y : Y, y ≠ Y.pt → MulAction.stabilizer G y = ⊥) (z : cone f)
    (hz : z ≠ (cone f).pt) : MulAction.stabilizer G z = ⊥ := by
  rw [← orbitTypeOf_eq_iff]
  rcases orbitTypes_cone_subset f ⟨z, hz, rfl⟩ with ⟨x, hx, h⟩ | ⟨y, hy, h⟩
  · exact h.symm.trans (orbitTypeOf_eq_iff.2 (hX x hx))
  · exact h.symm.trans (orbitTypeOf_eq_iff.2 (hY y hy))

omit [TopologicalSpace G] [DiscreteTopology G] in
/-- Homotopic maps have homotopy equivalent mapping cones. -/
theorem PointedGSpace.homotopyEquivalent_cone_of_homotopic {X Y : PointedGSpace.{0} G}
    {f f' : X ⟶ Y} (h : Homotopic f f') : HomotopyEquivalent (cone f) (cone f') := by
  refine .cone (isHomotopyEquivalence_of_iso (Iso.refl X)) (isHomotopyEquivalence_of_iso
    (Iso.refl Y)) ?_
  simpa using h

variable [Finite G]

omit [DiscreteTopology G] in
/-- **A criterion for free complexes of finite type**: a finite-dimensional pointed `G`-complex
which is free away from the base point is an object of `𝔄_G(1)` if its reduced homology groups are
finitely generated over the group ring. -/
theorem isFreeFiniteTypeGComplex_of_finite {X : PointedGSpace.{0} G} [ContinuousSMul G X]
    (K : RelGCWComplex G (univ : Set X) {X.pt}) {N : ℕ} (hK : K.skeletonLT N = univ)
    (hfree : ∀ x : X, x ≠ X.pt → MulAction.stabilizer G x = ⊥)
    (hfin : ∀ q, Module.Finite ℤ[G] (reducedHomology X q)) : IsFreeFiniteTypeGComplex X := by
  refine ⟨⟨inferInstance, ⟨K, N, hK⟩, ?_, fun H _ ↦ ?_⟩, fun x hx ↦
    orbitTypeOf_eq_iff.2 (hfree x hx)⟩
  · exact (finite_singleton (OrbitType.mk (⊥ : Subgroup G))).subset fun _ ⟨x, hx, h⟩ ↦
      h ▸ orbitTypeOf_eq_iff.2 (hfree x hx)
  · by_cases hH : H = ⊥
    · subst hH
      refine (isFinitelyGeneratedOn_integralFixedPointHomology_iff ⊥ X).1 ?_
      refine IsFinitelyGenerated.space (P := (⟨X, ptSub X⟩ : GTopPair G)) ?_ ?_
      · have : Subsingleton (ptSub X) := ⟨fun x y ↦ Subtype.ext (x.2.trans y.2.symm)⟩
        exact (isFinitelyGenerated_integralFixedPointHomology_iff ⊥ (ptSub X)).2
          fun n ↦ finite_singH_of_finite _ n
      · rintro (q | q)
        · have : Module.Finite ℤ (reducedHomology X q) := Module.Finite.trans ℤ[G] _
          exact (Module.Finite.congr_int (theoryEquiv (⟨X, ptSub X⟩ : GTopPair G) q)).1 this
        · have : Subsingleton (((integralFixedPointHomology (⊥ : Subgroup G)).h (Int.negSucc q)).obj
              (⟨X, ptSub X⟩ : GTopPair G)) := inferInstanceAs (Subsingleton PUnit)
          infer_instance
    · have hs : Subsingleton (MulAction.fixedPoints H X) := by
        have key (x : MulAction.fixedPoints H X) : x.1 = X.pt := by
          by_contra hx
          refine hH (eq_bot_iff.2 fun g hg ↦ ?_)
          rw [← hfree x.1 hx]
          exact x.2 ⟨g, hg⟩
        exact ⟨fun x y ↦ Subtype.ext ((key x).trans (key y).symm)⟩
      exact fun n ↦ finite_singH_of_finite _ n

/-- **Realization of projective modules**: every finitely generated projective `ℤ[G]`-module is the
reduced homology in degree `2` of an object of `𝔄_G(1)` whose other homology groups vanish. -/
theorem exists_isFreeFiniteTypeGComplex_of_projective (P : Type) [AddCommGroup P] [Module ℤ[G] P]
    [Module.Finite ℤ[G] P] [Module.Projective ℤ[G] P] :
    ∃ (X : PointedGSpace.{0} G) (_ : ContinuousSMul G X), IsFreeFiniteTypeGComplex X ∧
      (∀ q ≠ 2, Subsingleton (reducedHomology X q)) ∧
        Nonempty (reducedHomology X 2 ≃ₗ[ℤ[G]] P) := by
  obtain ⟨n, h⟩ := exists_injective_exact_of_projective (R := ℤ[G]) P
  let W := freeWedge G (ℕ × Fin n) 0
  let b := freeWedgeBasis G (ℕ × Fin n) 0
  obtain ⟨ψ, π, h₁, h₂, h₃⟩ := h (reducedHomology W 2) b
  obtain ⟨f, hf⟩ := exists_freeWedge_hom (X := W) (m := 0) (J := ℕ × Fin n)
    (fun k hk ↦ subsingleton_homotopyGroup_wedgeSpace hk) fun j ↦ ψ (freeWedgeClass j)
  have hψ : reducedHomologyMap f 2 = ψ := b.ext fun j ↦ by
    rw [freeWedgeBasis_apply]
    exact hf j
  obtain ⟨K, hK⟩ := exists_freeWedgeComplex G (ℕ × Fin n) 0
  obtain ⟨f', hff', hc⟩ := exists_cellular K K f
  have : ContinuousSMul G (cone f) := continuousSMul_cone f
  have : ContinuousSMul G (cone f') := continuousSMul_cone f'
  have : ContinuousSMul G (ConeCylinder W) := ⟨(continuous_smul.comp
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd)⟩
  have hcof := (coneCylinderComplex K).isGCofibration
  have hW (q : ℕ) (hq : q ≠ 2) : Subsingleton (reducedHomology W q) :=
    subsingleton_reducedHomology_freeWedge hq
  have hz (q : ℕ) (hq : q ≠ 2) : Subsingleton (reducedHomology (cone f) q) := by
    rcases q with _ | q
    · have := hW 0 (by lia)
      exact (surjective_reducedHomologyMap_coneIncl_zero f hcof).subsingleton
    · have := hW (q + 1) hq
      refine subsingleton_reducedHomology_cone f hcof q (surjective_to_subsingleton _) ?_
      by_cases hq2 : q = 2
      · subst hq2
        exact hψ ▸ h₁
      · have := hW q hq2
        exact injective_of_subsingleton _
  have hs : Surjective (reducedHomologyMap (coneIncl f) 2) :=
    have := hW 1 (by lia)
    surjective_reducedHomologyMap_coneIncl f hcof 1 (injective_of_subsingleton _)
  have hex := exact_reducedHomologyMap_coneIncl f hcof 2
  rw [hψ] at hex
  let e : reducedHomology (cone f) 2 ≃ₗ[ℤ[G]] P :=
    (hex.linearEquivOfSurjective hs).symm ≪≫ₗ h₂.linearEquivOfSurjective h₃
  obtain ⟨a, ha⟩ := homotopyEquivalent_cone_of_homotopic hff'
  let e' (q : ℕ) : reducedHomology (cone f) q ≃ₗ[ℤ[G]] reducedHomology (cone f') q :=
    LinearEquiv.ofBijective _ (bijective_reducedHomologyMap ha q)
  have hz' (q : ℕ) (hq : q ≠ 2) : Subsingleton (reducedHomology (cone f') q) :=
    have := hz q hq
    (e' q).symm.injective.subsingleton
  let e₂ := (e' 2).symm ≪≫ₗ e
  refine ⟨cone f', inferInstance, isFreeFiniteTypeGComplex_of_finite (coneComplex K K hc)
    (coneComplex_skeletonLT_eq_univ hc hK hK) (stabilizer_cone f' stabilizer_freeWedge
      stabilizer_freeWedge) fun q ↦ ?_, hz', ⟨e₂⟩⟩
  by_cases hq : q = 2
  · subst hq
    exact (Module.Finite.equiv_iff e₂).2 inferInstance
  · have := hz' q hq
    infer_instance

/-- **Every finitely generated projective module is the class of a free complex.** -/
theorem exists_projectiveClass_eq (P : (finiteProjectiveModules ℤ[G]).FullSubcategory) :
    ∃ X : (IsFreeFiniteTypeGComplex (G := G)).FullSubcategory,
      projectiveClass X = SplitK0.of.{0} P := by
  obtain ⟨h₁, h₂⟩ := finiteProjectiveModules_iff.1 P.property
  obtain ⟨X, _, hX, hz, ⟨e⟩⟩ := exists_isFreeFiniteTypeGComplex_of_projective (G := G) P.obj
  exact ⟨⟨X, hX⟩, (projectiveClass_eq_of_concentrated ⟨X, hX⟩ 2 hz P e).trans (by simp)⟩

/-- **The homomorphism `K(𝔄_G(1)) → K₀(ℤ[G])` is surjective** for a finite group `G`. -/
theorem ConeGroup.surjective_toProjectiveClassGroup :
    Surjective (ConeGroup.toProjectiveClassGroup (G := G)) :=
  SplitK0.surjective_of_forall_of_mem_range fun P ↦ by
    obtain ⟨X, hX⟩ := exists_projectiveClass_eq P
    exact ⟨_, (ConeGroup.toProjectiveClassGroup_univ X).trans hX⟩

end TopComb
