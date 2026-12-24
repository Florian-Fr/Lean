module

public import TopComb.Cohomology.PeriodicExtensions.ExtGroupCohomology
public import TopComb.Cohomology.PeriodicExtensions.YonedaClass
public import TopComb.Cohomology.SpherePeriod

/-!
# The extension class of a free sphere and its Euler class

Let a finite group `G` act freely and cellularly on a finite-dimensional complex `X` which is an
integral homology `n`-sphere with trivial action on `Hₙ(X; ℤ)`. The cellular chain complex of `X`
gives a class in `Extⁿ⁺¹(ℤ, ℤ) ≅ Hⁿ⁺¹(BG; ℤ)`. For `N = n + 1` it is `(-1)^(N(N+1)/2)` times the
Euler class, if the class of an exact sequence is the product of the classes of its short exact
pieces in Mathlib's conventions. The cocycle obtained by lifting a projective resolution of `ℤ`
to the chain complex represents the Euler class itself.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex Abelian Set TopComb.SpherePeriod

namespace TopComb.PeriodicExtensions

universe w

variable {G : Type} [Group G]

section Classifying

variable [HasExt.{w} (Rep.{0} ℤ G)]

/-- The isomorphism `Extⁿ⁺¹(ℤ, ℤ) ≅ Hⁿ⁺¹(BG; ℤ)` through group cohomology. -/
def extClassifying (G : Type) [Group G] [HasExt.{w} (Rep.{0} ℤ G)] (n : ℕ) :
    Ext (Rep.trivial ℤ G ℤ) (Rep.trivial ℤ G ℤ) (n + 1) ≃+
      Coh (TopCat.of (TauCeti.classifyingSpace G)) (n + 1) :=
  (extGroupCohomology (Rep.trivial ℤ G ℤ) n).trans
    (TauCeti.classifyingSpaceSingularCohomologyIsoGroupCohomology ℤ G ℤ
      (n + 1)).symm.toLinearEquiv.toAddEquiv

theorem extMk_units_smul (P : ProjectiveResolution (Rep.trivial ℤ G ℤ)) {n : ℕ} {M : Rep.{0} ℤ G}
    {c : P.complex.X n ⟶ M} (hc : P.complex.d (n + 1) n ≫ c = 0) (s : ℤˣ) :
    P.extMk (s • c) (n + 1) rfl (PartialMap.d_smul hc s) = (s : ℤ) • P.extMk c (n + 1) rfl hc := by
  obtain rfl | rfl := Int.units_eq_one_or s
  · simp only [one_smul, Units.val_one]
  · simp only [Units.neg_smul, one_smul, Units.val_neg, Units.val_one, neg_smul, P.neg_extMk]

variable [Fintype G]

theorem toBase_tateClass (P : ProjectiveResolution (Rep.trivial ℤ G ℤ)) {n : ℕ}
    (f : P.complex.X (n + 1) ⟶ Rep.trivial ℤ G ℤ)
    (hf : P.complex.d (n + 2) (n + 1) ≫ f = 0) :
    toBase G (n + 1) (tateClass P f hf) = extClassifying G n (P.extMk f (n + 2) rfl hf) := by
  rw [extClassifying, AddEquiv.trans_apply, extGroupCohomology_extMk, tateClass,
    Rep.fromGroupCohomology_succ]
  refine congrArg (TauCeti.classifyingSpaceSingularCohomologyIsoGroupCohomology ℤ G ℤ
    (n + 1)).inv ?_
  exact ConcreteCategory.congr_hom
    ((TateCohomology.isoGroupCohomology (R := ℤ) (G := G) (n + 1)).inv_hom_id_app
      (Rep.trivial ℤ G ℤ)) _

/-- The class of the iterated extension given by an oriented spherical complex is its periodicity
class up to the sign `(-1)^(N(N+1)/2)`, `N = n + 1`. -/
theorem extClassifying_extensionClass {n : ℕ} {K : ChainComplex (Rep ℤ G) ℕ} (h : Oriented K n) :
    extClassifying G n (extensionClass h) =
      (-1 : ℤ) ^ ((n + 1) * (n + 2) / 2) • toBase G (n + 1) h.euler := by
  obtain ⟨φ⟩ := PartialMap.nonempty (Rep.barResolution ℤ G) h
  rw [φ.extensionClass_eq, extMk_units_smul _ φ.d_topCocycle, map_zsmul, ← toBase_tateClass,
    ← φ.euler_eq]
  congr 1

/-- The lifted cocycle represents the periodicity class exactly. -/
theorem extClassifying_topCocycle {n : ℕ} {K : ChainComplex (Rep ℤ G) ℕ} {h : Oriented K n}
    {P : ProjectiveResolution (Rep.trivial ℤ G ℤ)} (φ : PartialMap P h) :
    extClassifying G n (P.extMk φ.topCocycle (n + 2) rfl φ.d_topCocycle) =
      toBase G (n + 1) h.euler := by
  rw [← toBase_tateClass, ← φ.euler_eq]

end Classifying

section Exact

variable {n : ℕ} {K : ChainComplex (Rep ℤ G) ℕ} (h : Oriented K n) (hz : IsZero (K.X (n + 1)))

/-- The inclusion of `ℤ` as the cycles in the top degree of a spherical complex. -/
def fundamentalCycle : Rep.trivial ℤ G ℤ ⟶ K.X n :=
  h.orientation.inv ≫ (K.isoHomologyπ (n + 1) n (by simp) (hz.eq_of_src _ _)).inv ≫ K.iCycles n

theorem fundamentalCycle_d (j : ℕ) : fundamentalCycle h hz ≫ K.d n j = 0 := by
  rw [fundamentalCycle, Category.assoc, Category.assoc, K.iCycles_d, comp_zero, comp_zero]

theorem d_augment : K.d 1 0 ≫ augment h (𝟙 (K.X 0)) = 0 := by
  have h1 : K.d 1 0 ≫ K.liftCycles (𝟙 (K.X 0)) 0 (by simp) (by simp) = K.toCycles 1 0 := by
    rw [← cancel_mono (K.iCycles 0), Category.assoc, K.liftCycles_i, Category.comp_id,
      K.toCycles_i]
  rw [augment, reassoc_of% h1]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ h.augmentation.hom) (K.toCycles_comp_homologyπ 1 0)).trans zero_comp)

/-- A spherical complex which ends in degree `n` is an exact sequence
`0 → ℤ → Kₙ → ⋯ → K₀ → ℤ → 0`. -/
theorem exact_sequence :
    Mono (fundamentalCycle h hz) ∧ Epi (augment h (𝟙 (K.X 0))) ∧
      (∀ (j : ℕ) (w : fundamentalCycle h hz ≫ K.d n j = 0), j + 1 = n →
        (ShortComplex.mk _ _ w).Exact) ∧
      (∀ i, i + 1 < n → (ShortComplex.mk _ _ (K.d_comp_d (i + 2) (i + 1) i)).Exact) ∧
      ∀ w : K.d 1 0 ≫ augment h (𝟙 (K.X 0)) = 0, (ShortComplex.mk _ _ w).Exact := by
  have hl : K.iCycles 0 ≫ K.liftCycles (𝟙 (K.X 0)) 0 (by simp) (by simp) = 𝟙 _ := by
    rw [← cancel_mono (K.iCycles 0), Category.assoc, K.liftCycles_i, Category.comp_id,
      Category.id_comp]
  have hl' : K.liftCycles (𝟙 (K.X 0)) 0 (by simp) (by simp) ≫ K.iCycles 0 = 𝟙 _ :=
    K.liftCycles_i _ _ _ _
  refine ⟨?_, ?_, fun j w hj => ?_, fun i hi => ?_, fun w => ?_⟩
  · exact mono_comp _ _
  · have : Epi (K.liftCycles (𝟙 (K.X 0)) 0 (by simp) (by simp)) := epi_of_epi_fac hl
    exact epi_comp _ _
  · have hk : (ShortComplex.mk (K.iCycles n) (K.d n j) (K.iCycles_d n j)).Exact :=
      ShortComplex.exact_of_f_is_kernel _ (K.cyclesIsKernel n j (by subst hj; simp))
    let e : (Rep.trivial ℤ G ℤ) ≅ K.cycles n :=
      h.orientation.symm ≪≫ (K.isoHomologyπ (n + 1) n (by simp) (hz.eq_of_src _ _)).symm
    refine (ShortComplex.exact_iff_of_iso (S₁ := ShortComplex.mk _ _ w)
      (S₂ := ShortComplex.mk _ _ (K.iCycles_d n j))
      (ShortComplex.isoMk e (Iso.refl _) (Iso.refl _) ?_ ?_)).mpr hk
    · simp [fundamentalCycle, e]
    · simp
  · exact (K.exactAt_iff' (i + 2) (i + 1) i (by simp) (by simp)).mp
      ((K.exactAt_iff_isZero_homology _).mpr (h.vanish (i + 1) (by lia) (by lia)))
  · have hk : (ShortComplex.mk (K.toCycles 1 0) (K.homologyπ 0) (by simp)).Exact :=
      ShortComplex.exact_of_g_is_cokernel _ (K.homologyIsCokernel 1 0 (by simp))
    refine (ShortComplex.exact_iff_of_iso
      (S₁ := ShortComplex.mk _ _ (K.toCycles_comp_homologyπ 1 0))
      (S₂ := ShortComplex.mk _ _ w) (ShortComplex.isoMk (Iso.refl _)
        ⟨K.iCycles 0, K.liftCycles (𝟙 (K.X 0)) 0 (by simp) (by simp), hl, hl'⟩
        h.augmentation ?_ ?_)).mp hk
    · simp
    · change K.iCycles 0 ≫ K.liftCycles (𝟙 (K.X 0)) 0 _ _ ≫ K.homologyπ 0 ≫ _ = _
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ K.homologyπ 0 ≫ h.augmentation.hom) hl).trans (Category.id_comp _))

/-- The lifted cocycle followed by the inclusion of `ℤ` in the top degree. -/
theorem PartialMap.topCocycle_comp {P : ProjectiveResolution (Rep.trivial ℤ G ℤ)}
    (φ : PartialMap P h) :
    φ.topCocycle ≫ fundamentalCycle h hz = P.complex.d (n + 1) n ≫ φ.f n := by
  have h2 : K.homologyπ n ≫ (K.isoHomologyπ (n + 1) n (by simp) (hz.eq_of_src _ _)).inv = 𝟙 _ :=
    K.isoHomologyπ_hom_inv_id (n + 1) n (by simp) (hz.eq_of_src _ _)
  rw [topCocycle, fundamentalCycle, ← φ.cycle_i n le_rfl, Category.assoc, Category.assoc]
  refine congrArg (φ.cycle n le_rfl ≫ ·) ?_
  refine (congrArg (K.homologyπ n ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h.orientation.hom_inv_id).trans (Category.id_comp _)))).trans ?_
  rw [reassoc_of% h2]

/-- The lifted cocycle is determined by `Pₙ₊₁ → ℤ → Kₙ` being the composite of the differential
of `P` with the chain map. -/
theorem PartialMap.topCocycle_unique {P : ProjectiveResolution (Rep.trivial ℤ G ℤ)}
    (φ : PartialMap P h) (g : P.complex.X (n + 1) ⟶ Rep.trivial ℤ G ℤ)
    (hg : g ≫ fundamentalCycle h hz = P.complex.d (n + 1) n ≫ φ.f n) : g = φ.topCocycle := by
  have h1 : g ≫ h.orientation.inv ≫ (K.isoHomologyπ (n + 1) n (by simp)
      (hz.eq_of_src _ _)).inv = φ.cycle n le_rfl := by
    rw [← cancel_mono (K.iCycles n), φ.cycle_i, ← hg, fundamentalCycle]
    simp only [Category.assoc]
  have h2 := K.isoHomologyπ_inv_hom_id (n + 1) n (by simp) (hz.eq_of_src _ _)
  rw [topCocycle, ← h1, Category.assoc, Category.assoc, reassoc_of% h2]
  exact ((congrArg (g ≫ ·) h.orientation.inv_hom_id).trans (Category.comp_id g)).symm

end Exact

section Space

variable {X : Type} [TopologicalSpace X] [MulAction G X]

/-- A `G`-space homotopy equivalent to `Sⁿ⁺¹`, with trivial action on the integral homology in
degree `n + 1`, together with the generator transported from the standard one. -/
def homotopySphere [ContinuousConstSMul G X] {n : ℕ}
    (e : ContinuousMap.HomotopyEquiv X (TopCat.sphere.{0} (n + 1)))
    (ho : ∀ (g : G) x, (homologyRep G ℤ X (n + 1)).ρ g x = x) : Sphere G X (n + 1) where
  positive := n.succ_pos
  connected := by
    have : PathConnectedSpace (TopCat.sphere.{0} (n + 1)) :=
      TauCeti.TopCat.pathConnectedSpace_diskBoundary (by lia)
    exact e.symm.pathConnectedSpace
  generator := (e.singularHomologyIso (ModuleCat.of ℤ ℤ) (n + 1) ≪≫
    ((TauCeti.reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) n).app _).symm ≪≫
      TauCeti.reducedSingularHomologyTopCatSphereIso (ModuleCat.of ℤ ℤ) (n + 1)).toLinearEquiv
  preserves := ho
  vanish i hi hj := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    have hz := (TauCeti.isZero_singularHomologyFunctor_topCatSphere_of_ne
      (ModuleCat.of ℤ ℤ) hj).of_iso (e.singularHomologyIso (ModuleCat.of ℤ ℤ) (i + 1))
    have hs := ModuleCat.subsingleton_of_isZero hz
    exact (Rep.isZero_iff _).mpr hs

variable [TopologicalSpace G] [DiscreteTopology G] [T2Space X] [ContinuousSMul G X]
  (K : GCWComplex G (univ : Set X)) (hfree : ∀ x : X, MulAction.stabilizer G x = ⊥)
  (hb : ∃ m : ℕ, ∀ i > m, IsEmpty (K.cell i)) {n : ℕ} (h : Sphere G X n)

/-- The class in `Extⁿ⁺¹(ℤ, ℤ)` of the iterated extension given by the cellular chains of an
oriented free homology sphere. -/
def cellularExtension [HasExt.{w} (Rep.{0} ℤ G)] :
    Ext (Rep.trivial ℤ G ℤ) (Rep.trivial ℤ G ℤ) (n + 1) :=
  extensionClass (resolution K hfree hb h)

/-- The class of the cellular extension is the Euler class of the action up to the sign
`(-1)^(N(N+1)/2)`, `N = n + 1`. -/
theorem extClassifying_cellularExtension [Fintype G] [HasExt.{w} (Rep.{0} ℤ G)] :
    extClassifying G n (cellularExtension K hfree hb h) =
      (-1 : ℤ) ^ ((n + 1) * (n + 2) / 2) • baseEuler K hfree hb h :=
  extClassifying_extensionClass _

end Space

end TopComb.PeriodicExtensions
