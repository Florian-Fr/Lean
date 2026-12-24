module

public import TopComb.Cohomology.PeriodicExtensions.CocycleClass
public import Mathlib.CategoryTheory.Abelian.Projective.Ext

/-!
# Extension groups of the trivial representation and group cohomology

For a representation `M` of `G` the group `Extⁿ⁺¹(k, M)` of the abelian category of representations
is identified with the group cohomology `Hⁿ⁺¹(G; M)`. The class of a cocycle on any projective
resolution of `k` in the first group corresponds to its class in the second, without a sign.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex Abelian

namespace TopComb.PeriodicExtensions

universe w

variable {k G : Type} [CommRing k] [Group G] {M : Rep.{0} k G} {n : ℕ}

/-- Precomposition with a map of complexes, on classes of cocycles. -/
theorem precomp_cocycleClass {P Q : ChainComplex (Rep.{0} k G) ℕ} (φ : Q ⟶ P)
    (f : P.X n ⟶ M) (hf : P.d (n + 1) n ≫ f = 0) :
    homologyMap (K := P.linearYonedaObj k M) (L := Q.linearYonedaObj k M)
      ((TauCeti.ChainComplex.linearYonedaFunctor k M).map φ.op) n (cocycleClass P f hf) =
      cocycleClass Q (φ.f n ≫ f) (by rw [← φ.comm_assoc, hf, comp_zero]) := by
  refine (TauCeti.ChainComplex.homologyMap_linearYonedaFunctor_map_homologyπ_apply φ n _).trans ?_
  refine congrArg _ (cyclesMk_unique Q _ _ _ ?_).symm
  exact (TauCeti.ChainComplex.iCycles_cyclesMap_linearYonedaFunctor_map_apply φ n _).trans
    (congrArg (φ.f n ≫ ·) (iCycles_cyclesMk P f hf))

variable (P Q : ProjectiveResolution (Rep.trivial k G k))

private theorem groupClass_bar (φ : (Rep.barResolution k G).complex ⟶ P.complex)
    (hφ : φ.f 0 ≫ P.π.f 0 = (Rep.barResolution k G).π.f 0)
    (f : P.complex.X n ⟶ M) (hf : P.complex.d (n + 1) n ≫ f = 0) :
    groupClass P f hf = homologyMap (groupCohomology.inhomogeneousCochainsIso M).inv n
      (cocycleClass (Rep.barResolution k G).complex (φ.f n ≫ f)
        (by rw [← φ.comm_assoc, hf, comp_zero])) := by
  rw [← precomp_cocycleClass φ f hf]
  change (groupCohomologyIso M n P).inv _ = _
  rw [TauCeti.Rep.groupCohomologyIso_inv_eq_homologyMap M P φ hφ n]
  have h := ConcreteCategory.congr_hom (homologyMap_comp
    (K := P.complex.linearYonedaObj k M)
    (L := (Rep.barResolution k G).complex.linearYonedaObj k M)
    ((TauCeti.ChainComplex.linearYonedaFunctor k M).map φ.op)
    (groupCohomology.inhomogeneousCochainsIso M).inv n) (cocycleClass P.complex f hf)
  exact h

/-- The class of a cocycle in group cohomology does not depend on the resolution. -/
theorem groupClass_comp (φ : Q.complex ⟶ P.complex) (hφ : φ.f 0 ≫ P.π.f 0 = Q.π.f 0)
    (f : P.complex.X n ⟶ M) (hf : P.complex.d (n + 1) n ≫ f = 0) :
    groupClass Q (φ.f n ≫ f) (by rw [← φ.comm_assoc, hf, comp_zero]) = groupClass P f hf := by
  let ψ := ProjectiveResolution.lift (𝟙 _) (Rep.barResolution k G) Q
  have hψ : ψ.f 0 ≫ Q.π.f 0 = (Rep.barResolution k G).π.f 0 :=
    (ProjectiveResolution.lift_commutes_zero (𝟙 _) (Rep.barResolution k G) Q).trans
      (Category.comp_id _)
  rw [groupClass_bar P (ψ ≫ φ) (by rw [comp_f, Category.assoc, hφ, hψ]),
    groupClass_bar Q ψ hψ]
  simp only [comp_f, Category.assoc]

theorem groupClass_eq_zero_iff (f : P.complex.X (n + 1) ⟶ M)
    (hf : P.complex.d (n + 2) (n + 1) ≫ f = 0) :
    groupClass P f hf = 0 ↔ ∃ g : P.complex.X n ⟶ M, P.complex.d (n + 1) n ≫ g = f := by
  rw [← cocycleClass_eq_zero_iff P.complex f hf]
  exact map_eq_zero_iff (groupCohomologyIso M (n + 1) P).inv.hom
    ((ModuleCat.mono_iff_injective _).mp inferInstance)

theorem groupClass_add (f g : P.complex.X n ⟶ M) (hf : P.complex.d (n + 1) n ≫ f = 0)
    (hg : P.complex.d (n + 1) n ≫ g = 0) :
    groupClass P (f + g) (by rw [Preadditive.comp_add, hf, hg, add_zero]) =
      groupClass P f hf + groupClass P g hg :=
  (congrArg _ (cocycleClass_add P.complex f g hf hg)).trans (map_add _ _ _)

theorem groupClass_surjective (x : groupCohomology M n) :
    ∃ (f : P.complex.X n ⟶ M) (hf : P.complex.d (n + 1) n ≫ f = 0), groupClass P f hf = x := by
  obtain ⟨f, hf, h⟩ := cocycleClass_surjective P.complex ((groupCohomologyIso M n P).hom x)
  refine ⟨f, hf, (congrArg _ h).trans ?_⟩
  exact ConcreteCategory.congr_hom (groupCohomologyIso M n P).hom_inv_id x

variable [HasExt.{w} (Rep.{0} k G)]

private theorem groupClass_eq_iff (f g : P.complex.X (n + 1) ⟶ M)
    (hf : P.complex.d (n + 2) (n + 1) ≫ f = 0) (hg : P.complex.d (n + 2) (n + 1) ≫ g = 0) :
    groupClass P f hf = groupClass P g hg ↔
      P.extMk f (n + 2) rfl hf = P.extMk g (n + 2) rfl hg := by
  have hs : P.complex.d (n + 2) (n + 1) ≫ (f - g) = 0 := by
    rw [Preadditive.comp_sub, hf, hg, sub_zero]
  have h1 : groupClass P f hf = groupClass P (f - g) hs + groupClass P g hg := by
    rw [← groupClass_add P (f - g) g hs hg]
    simp only [sub_add_cancel]
  rw [h1, add_eq_right, groupClass_eq_zero_iff, ← sub_eq_zero (a := P.extMk f _ _ _),
    P.sub_extMk, P.extMk_eq_zero_iff _ _ _ _ n rfl]

variable (M n) in
/-- The isomorphism `Extⁿ⁺¹(k, M) ≅ Hⁿ⁺¹(G; M)`; see `extGroupCohomology_extMk`. -/
def extGroupCohomology :
    Ext (Rep.trivial k G k) M (n + 1) ≃+ groupCohomology M (n + 1) :=
  let P := Rep.barResolution k G
  let f (x : Ext (Rep.trivial k G k) M (n + 1)) := (P.extMk_surjective x (n + 2) rfl).choose
  have hf (x) : P.complex.d (n + 2) (n + 1) ≫ f x = 0 :=
    (P.extMk_surjective x (n + 2) rfl).choose_spec.choose
  have he (x) : P.extMk (f x) (n + 2) rfl (hf x) = x :=
    (P.extMk_surjective x (n + 2) rfl).choose_spec.choose_spec
  AddEquiv.ofBijective
    (AddMonoidHom.mk' (fun x => groupClass P (f x) (hf x)) fun x y => by
      rw [← groupClass_add, groupClass_eq_iff, ← P.add_extMk _ _ _ _ (hf x) (hf y), he, he, he])
    ⟨fun x y h => by
      have := (groupClass_eq_iff P _ _ (hf x) (hf y)).mp h
      rwa [he, he] at this, fun x => by
      obtain ⟨g, hg, rfl⟩ := groupClass_surjective P x
      exact ⟨P.extMk g (n + 2) rfl hg, (groupClass_eq_iff P _ _ _ _).mpr (he _)⟩⟩

/-- The isomorphism between extension groups and group cohomology preserves the classes of
cocycles, for every projective resolution. -/
theorem extGroupCohomology_extMk (f : P.complex.X (n + 1) ⟶ M)
    (hf : P.complex.d (n + 2) (n + 1) ≫ f = 0) :
    extGroupCohomology M n (P.extMk f (n + 2) rfl hf) = groupClass P f hf := by
  let B := Rep.barResolution k G
  let φ : ProjectiveResolution.Hom B P (𝟙 _) := ⟨ProjectiveResolution.lift (𝟙 _) B P,
    ProjectiveResolution.lift_commutes_zero (𝟙 _) B P⟩
  have hφ : φ.hom.f 0 ≫ P.π.f 0 = B.π.f 0 :=
    (ProjectiveResolution.lift_commutes_zero (𝟙 _) B P).trans (Category.comp_id _)
  have hg : B.complex.d (n + 2) (n + 1) ≫ φ.hom.f (n + 1) ≫ f = 0 := by
    rw [← φ.hom.comm_assoc, hf, comp_zero]
  have h1 : P.extMk f (n + 2) rfl hf = B.extMk (φ.hom.f (n + 1) ≫ f) (n + 2) rfl hg := by
    have h := P.mk₀_comp_extMk f (n + 2) rfl hf φ
    rwa [Ext.mk₀_id_comp] at h
  rw [h1, ← groupClass_comp P B φ.hom hφ f hf]
  exact (groupClass_eq_iff B _ _ _ _).mpr
    (B.extMk_surjective (B.extMk (φ.hom.f (n + 1) ≫ f) (n + 2) rfl hg)
      (n + 2) rfl).choose_spec.choose_spec

end TopComb.PeriodicExtensions
