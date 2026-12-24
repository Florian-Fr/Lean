module

public import TopComb.GCW.HopfTheorem.WeylPair
public import TauCeti.AlgebraicTopology.Cohomology.Point

/-!
# Equivariant and ordinary cohomology in the top degree

Let `W` be a finite group and `(U, B)` a relative `W`-complex of dimension at most `n = m + 1 ≥ 1`,
and let `M` be a `ℤW`-module. As `U = Uₙ`, the pair `(U, B)` is the pair `(Uₙ, B)` of the skeletal
filtration (`TopComb.Fundamental.isIso_skeletonBasePairToComplex`), and we use the latter. We prove
the statements of T. tom Dieck, *Transformation Groups*, pp. 123–125 about the groups
`𝔥ⁿ_W(U, B; M)` and `Hⁿ(U, B; M)`.

* `TopComb.RelGCWComplex.topClass`: the projection `Hom_W(Hₙ(Uₙ, Uₙ₋₁), M) → 𝔥ⁿ_W(U, B; M)`, onto
  with kernel the coboundaries; `TopComb.Fundamental.onSkeletonHom` is the ordinary analogue.
* `TopComb.RelGCWComplex.topForget`: the map `t : 𝔥ⁿ_W(U, B; M) → Hⁿ(U, B; M)`.
* `TopComb.RelGCWComplex.topNorm`: the map `N : Hⁿ(U, B; M) → 𝔥ⁿ_W(U, B; M)`, with `N t = |W|`; it
  is onto if the `n`-cells are free.
* `TopComb.Fundamental.range_eq_ker_cellularDifferential`,
  `TopComb.Fundamental.injective_basePair_to_skeletonPair`: the sequence
  `0 → Hₙ(U, B) → Hₙ(Uₙ, Uₙ₋₁) → Hₙ₋₁(Uₙ₋₁, Uₙ₋₂)`.
* `TopComb.TopDegreePair`: the hypotheses (4.4), and for such a pair:
  * `TopComb.TopDegreePair.range_absolute`: if `dim B ≤ n - 1`, the image of `𝔥ⁿ_W(U, B; M)` in
    `Hⁿ(U; ℤ) ≅ ℤ` consists of the multiples of `|W|`;
  * `TopComb.TopDegreePair.nonempty_equiv`: if `dim B ≤ n - 2`, `𝔥ⁿ_W(U, B; M) ≅ ℤ`;
  * `TopComb.TopDegreePair.exists_boundary_of_comp_eq_zero`: if `dim B ≤ n - 2` and
    `Hₙ(U; ℤ) ≅ ℤ`, an equivariant cochain that vanishes on `Hₙ(U, B)` is an equivariant
    coboundary.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Set Topology

namespace TopComb

/-- A homomorphism out of the target of a surjection `f`, from one that kills the kernel. -/
theorem exists_descend {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {f : A →+ B} (hf : Function.Surjective f) (g : A →+ C) (h : ∀ a, f a = 0 → g a = 0) :
    ∃ φ : B →+ C, ∀ a, φ (f a) = g a := by
  let F := AddMonoidHom.liftOfSurjective f hf ⟨g, fun a ha ↦ h a ha⟩
  exact ⟨F, fun a ↦ f.liftOfRightInverse_comp_apply _ _ ⟨g, fun a ha ↦ h a ha⟩ a⟩

namespace Fundamental

attribute [local instance 2000] ModuleCat.instLinear

section Pairs

variable {X : Type} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]

/-- If the `n`-skeleton is all of `C`, the pair `(Xₙ, D)` is the pair `(C, D)`. -/
theorem isIso_skeletonBasePairToComplex (n : ℕ)
    (h : C ⊆ (RelCWComplex.skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X)) :
    IsIso (skeletonBasePairToComplex C n) := by
  let g : complexBasePair C ⟶ skeletonBasePair C n :=
    TopPair.ofInclusionMap _ _ (ContinuousMap.inclusion h) fun _ hx ↦ hx
  have hg (x : C) : TopPair.Hom.fst g x = ContinuousMap.inclusion h x :=
    TopPair.ofInclusionMap_fst_apply (X := TopCat.of X) (Y := TopCat.of X)
      (ContinuousMap.inclusion h) (fun _ hx ↦ hx) x
  refine ⟨g, ?_, ?_⟩
  · apply TopPair.hom_ext_of_fst
    rw [TopPair.Hom.fst_comp, skeletonBasePairToComplex_fst]
    ext x
    exact hg ⟨x.1, (RelCWComplex.skeletonLT C _).subset_complex x.2⟩
  · apply TopPair.hom_ext_of_fst
    rw [TopPair.Hom.fst_comp, skeletonBasePairToComplex_fst]
    ext x
    exact congrArg (ContinuousMap.inclusion (RelCWComplex.skeletonLT C _).subset_complex) (hg x)

/-- **tom Dieck II(4.7), injectivity.** The map `Hₙ(Xₙ, D) → Hₙ(Xₙ, Xₙ₋₁)` is injective. -/
theorem injective_basePair_to_skeletonPair (R : ModuleCat.{0} ℤ) (n : ℕ) :
    Function.Injective
      ((skeletonBasePair C n).singularHomologyMap (skeletonBasePairToSkeletonPair C n) R n).hom :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

/-- **tom Dieck II(4.7), exactness.** A chain in `Hₙ(Xₙ, Xₙ₋₁)` is in the image of `Hₙ(Xₙ, D)` if
and only if its boundary is zero. Here `n = m + 1`. -/
theorem range_eq_ker_cellularDifferential (R : ModuleCat.{0} ℤ) (m : ℕ)
    (x : (cellularChainGroup C R (m + 1) : ModuleCat.{0} ℤ)) :
    (cellularDifferential C R m).hom x = 0 ↔
      ∃ y, ((skeletonBasePair C (m + 1)).singularHomologyMap
        (skeletonBasePairToSkeletonPair C (m + 1)) R (m + 1)).hom y = x := by
  have hd := cellularDifferential_eq_skeletonBaseTripleδ_comp_singularHomologyMap C R m
  have h1 : (cellularDifferential C R m).hom x = 0 ↔ (skeletonBaseTripleδ C R m).hom x = 0 := by
    rw [hd, ModuleCat.hom_comp, LinearMap.comp_apply]
    exact (injective_iff_map_eq_zero' _).1 (injective_basePair_to_skeletonPair C R m) _
  rw [h1]
  have h2 := skeletonBaseTriple_singularHomology_exact_outer C R m
  refine ⟨(ShortComplex.moduleCat_exact_iff _).1 h2 x, ?_⟩
  rintro ⟨y, rfl⟩
  exact ConcreteCategory.congr_hom
    (singularHomologyMap_skeletonBasePairToSkeletonPair_comp_skeletonBaseTripleδ C R m) y

end Pairs

section Cochains

variable {X : Type} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]
  (R M : ModuleCat.{0} ℤ) [Module.Projective ℤ R]

/-- The projection `Hom(Hₙ(Xₙ, Xₙ₋₁), M) → Hⁿ(Xₙ, D; M)`, `n = m + 1`. -/
def onSkeletonHom (m : ℕ) : (cellularChainGroup C R (m + 1) ⟶ M) →+
    (skeletonBasePair C (m + 1)).singularCohomology R ℤ M (m + 1) :=
  AddMonoidHom.mk' (onSkeleton C R M m) (onSkeleton_add C R M m)

/-- **tom Dieck II(4.6), second sequence**: exactness at the cochains. -/
theorem onSkeletonHom_eq_zero_iff (m : ℕ) (a : cellularChainGroup C R (m + 1) ⟶ M) :
    onSkeletonHom C R M m a = 0 ↔
      ∃ b : cellularChainGroup C R m ⟶ M, cellularDifferential C R m ≫ b = a := by
  refine ⟨boundary_of_onSkeleton_zero C R M m a, ?_⟩
  rintro ⟨b, rfl⟩
  change onSkeleton C R M m _ = 0
  cases m with
  | succ m => exact onSkeleton_boundary C R M m b
  | zero =>
    let T := skeletonBaseTriple C 0
    obtain ⟨v, hv⟩ :=
      ((skeletonBasePair C 0).singularKronecker_bijective_of_projective_homology_lt
        (k := ℤ) R M 0 fun j hj ↦ absurd hj (Nat.not_lt_zero j)).2
        (TopPair.singularHomologyMap (skeletonBasePairToSkeletonPair C 0) R 0 ≫ b)
    have h : (evaluation C R M 0).symm (cellularDifferential C R 0 ≫ b) =
        T.singularCohomologyδ R ℤ M 0 1 rfl v := by
      apply (evaluation C R M 0).injective
      erw [LinearEquiv.apply_symm_apply, evaluation_apply]
      erw [triple_δ R M T 0 v, hv,
        cellularDifferential_eq_skeletonBaseTripleδ_comp_singularHomologyMap,
        skeletonBaseTripleδ_def, Category.assoc]
    unfold onSkeleton
    rw [h, skeletonBasePairToSkeletonPair_succ]
    exact ConcreteCategory.congr_hom (T.singularCohomologyδ_comp R ℤ M 0 1 rfl) v

/-- The class of a cochain `a` evaluates on `Hₙ(Xₙ, D)` as `a` does. -/
theorem singularKronecker_onSkeleton (m : ℕ) (a : cellularChainGroup C R (m + 1) ⟶ M) :
    (skeletonBasePair C (m + 1)).singularKronecker ℤ (m + 1) (onSkeleton C R M m a) =
      TopPair.singularHomologyMap (skeletonBasePairToSkeletonPair C (m + 1)) R (m + 1) ≫ a := by
  unfold onSkeleton
  rw [TopPair.singularKronecker_naturality, ← evaluation_apply, LinearEquiv.apply_symm_apply]

/-- An isomorphism of the coefficients induces an isomorphism of the groups `Hⁿ(Xₙ, D; M)`. -/
theorem nonempty_coefficientEquiv (m : ℕ) {N : ModuleCat.{0} ℤ} (e : M ≅ N) :
    Nonempty ((skeletonBasePair C (m + 1)).singularCohomology R ℤ M (m + 1) ≃+
      (skeletonBasePair C (m + 1)).singularCohomology R ℤ N (m + 1)) := by
  have hd {M N : ModuleCat.{0} ℤ} (e : M ≅ N) :
      ∃ φ : (skeletonBasePair C (m + 1)).singularCohomology R ℤ M (m + 1) →+
        (skeletonBasePair C (m + 1)).singularCohomology R ℤ N (m + 1),
        ∀ a, φ (onSkeletonHom C R M m a) = onSkeletonHom C R N m (a ≫ e.hom) := by
    refine exists_descend (onSkeleton_surjective C R M m)
      (AddMonoidHom.mk' (fun a ↦ onSkeletonHom C R N m (a ≫ e.hom)) fun a b ↦ by
        rw [Preadditive.add_comp, map_add]) fun a ha ↦ ?_
    obtain ⟨b, rfl⟩ := (onSkeletonHom_eq_zero_iff C R M m a).1 ha
    exact (onSkeletonHom_eq_zero_iff C R N m _).2 ⟨b ≫ e.hom, (Category.assoc _ _ _).symm⟩
  obtain ⟨φ, hφ⟩ := hd e
  obtain ⟨ψ, hψ⟩ := hd e.symm
  refine ⟨⟨⟨φ, ψ, fun u ↦ ?_, fun u ↦ ?_⟩, φ.map_add⟩⟩
  · obtain ⟨a, rfl⟩ := onSkeleton_surjective C R M m u
    refine (congrArg ψ (hφ a)).trans ((hψ _).trans ?_)
    rw [Category.assoc, Iso.symm_hom, Iso.hom_inv_id, Category.comp_id]
    rfl
  · obtain ⟨a, rfl⟩ := onSkeleton_surjective C R N m u
    refine (congrArg φ (hψ a)).trans ((hφ _).trans ?_)
    rw [Category.assoc, Iso.symm_hom, Iso.inv_hom_id, Category.comp_id]
    rfl

end Cochains

end Fundamental

namespace RelGCWComplex

open Fundamental

attribute [local instance 2000] ModuleCat.instLinear

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  {C D : Set X} (K : RelGCWComplex.{0, 0} G C D) (M : Rep.{0} ℤ G) (m : ℕ)

section TopClass

variable [IsEmpty (K.cell (m + 2))]

theorem cellularChains_d_comp_eq_zero (φ : (K.cellularChains ℤ).X (m + 1) ⟶ M) :
    (K.cellularChains ℤ).d (m + 2) (m + 1) ≫ φ = 0 :=
  (K.isZero_cellularChains_X_of_isEmpty ℤ (m + 2)).eq_of_src _ _

/-- The projection `Hom_W(Hₙ(Uₙ, Uₙ₋₁), M) → 𝔥ⁿ_W(U, B; M)`, `n = m + 1`, for a relative complex
without `(n + 1)`-cells. -/
def topClass : ((K.cellularChains ℤ).X (m + 1) ⟶ M) →+ K.cellularCohomology ℤ M (m + 1) :=
  let L := K.cellularCochains ℤ M
  AddMonoidHom.mk' (fun φ ↦ L.homologyπ (m + 1) (L.moduleCatCyclesMk (n := m + 1) φ (m + 2)
    (by simp) (K.cellularChains_d_comp_eq_zero M m φ))) fun φ ψ ↦ by
      erw [← map_add (L.homologyπ (m + 1)).hom]
      congr 1
      apply L.moduleCat_iCycles_injective
      erw [map_add, L.iCycles_moduleCatCyclesMk, L.iCycles_moduleCatCyclesMk,
        L.iCycles_moduleCatCyclesMk]
      rfl

/-- **tom Dieck II(4.6), first sequence**: the projection is onto. -/
theorem topClass_surjective : Function.Surjective (K.topClass M m) := by
  intro v
  let L := K.cellularCochains ℤ M
  obtain ⟨z, rfl⟩ := L.moduleCat_homologyπ_surjective (m + 1) v
  refine ⟨L.iCycles (m + 1) z, congrArg (L.homologyπ (m + 1)) ?_⟩
  apply L.moduleCat_iCycles_injective
  exact L.iCycles_moduleCatCyclesMk _ _ _ _ _

/-- **tom Dieck II(4.6), first sequence**: exactness at the cochains. -/
theorem topClass_eq_zero_iff (φ : (K.cellularChains ℤ).X (m + 1) ⟶ M) :
    K.topClass M m φ = 0 ↔
      ∃ b : (K.cellularChains ℤ).X m ⟶ M, (K.cellularChains ℤ).d (m + 1) m ≫ b = φ := by
  let L := K.cellularCochains ℤ M
  change L.homologyπ (m + 1) _ = 0 ↔ _
  erw [← map_zero (L.homologyπ (m + 1)).hom, L.moduleCat_homologyπ_eq_iff
    (CochainComplex.prev_nat_succ m), L.iCycles_moduleCatCyclesMk, map_zero, sub_zero]
  rfl

variable {M} {N : ModuleCat.{0} ℤ} (e : ModuleCat.of ℤ M ⟶ N)

theorem exists_topForget :
    letI := K.toRelCWComplex
    ∃ t : K.cellularCohomology ℤ M (m + 1) →+
        (skeletonBasePair C (m + 1)).singularCohomology Z ℤ N (m + 1),
      ∀ φ, t (K.topClass M m φ) = onSkeletonHom C Z N m (K.forgetCochain φ ≫ e) := by
  let := K.toRelCWComplex
  let g : ((K.cellularChains ℤ).X (m + 1) ⟶ M) →+
      (skeletonBasePair C (m + 1)).singularCohomology Z ℤ N (m + 1) :=
    AddMonoidHom.mk' (fun φ ↦ onSkeletonHom C Z N m (K.forgetCochain φ ≫ e)) fun φ ψ ↦ by
      rw [show K.forgetCochain (φ + ψ) = K.forgetCochain φ + K.forgetCochain ψ from rfl,
        Preadditive.add_comp, map_add]
  refine exists_descend (K.topClass_surjective M m) g fun φ hφ ↦ ?_
  obtain ⟨b, rfl⟩ := (K.topClass_eq_zero_iff M m φ).1 hφ
  refine (onSkeletonHom_eq_zero_iff C Z N m _).2 ⟨K.forgetCochain b ≫ e, ?_⟩
  rw [K.forgetCochain_d, Category.assoc]

/-- **The map `t : 𝔥ⁿ_W(U, B; M) → Hⁿ(U, B; N)`** which forgets the action (tom Dieck, p. 123),
followed by the map of the coefficients `e : M → N`; here `n = m + 1` and `U = Uₙ`. -/
def topForget :
    letI := K.toRelCWComplex
    K.cellularCohomology ℤ M (m + 1) →+
      (skeletonBasePair C (m + 1)).singularCohomology Z ℤ N (m + 1) :=
  (K.exists_topForget m e).choose

/-- On cochains, `t` forgets the equivariance. -/
theorem topForget_topClass (φ : (K.cellularChains ℤ).X (m + 1) ⟶ M) :
    letI := K.toRelCWComplex
    K.topForget m e (K.topClass M m φ) = onSkeletonHom C Z N m (K.forgetCochain φ ≫ e) :=
  (K.exists_topForget m e).choose_spec φ

omit [IsEmpty (K.cell (m + 2))] in
/-- From degree two on, `t` is the comparison map with singular cohomology of
`TopComb.RelGCWComplex.cellularComparison`, which appears in tom Dieck II(3.19). -/
theorem topForget_eq_cellularComparison [IsEmpty (K.cell (m + 1 + 2))]
    (v : K.cellularCohomology ℤ M (m + 2)) :
    K.topForget (m + 1) e v = K.cellularComparison e m v := by
  let := K.toRelCWComplex
  obtain ⟨φ, rfl⟩ := K.topClass_surjective M (m + 1) v
  refine (K.topForget_topClass (m + 1) e φ).trans ((K.cellularComparison_apply e _).trans ?_).symm
  refine congrArg (fun ψ ↦ onSkeleton C Z N (m + 1) (K.forgetCochain ψ ≫ e)) ?_
  exact (K.cellularCochains ℤ M).iCycles_moduleCatCyclesMk _ _ _ _ _

variable (M) [Fintype G]

theorem exists_topNorm :
    letI := K.toRelCWComplex
    ∃ ν : (skeletonBasePair C (m + 1)).singularCohomology Z ℤ (ModuleCat.of ℤ M) (m + 1) →+
        K.cellularCohomology ℤ M (m + 1),
      ∀ a, ν (onSkeletonHom C Z (ModuleCat.of ℤ M) m a) = K.topClass M m (K.cochainNorm a) := by
  let := K.toRelCWComplex
  let g : (cellularChainGroup C Z (m + 1) ⟶ ModuleCat.of ℤ M) →+
      K.cellularCohomology ℤ M (m + 1) :=
    AddMonoidHom.mk' (fun a ↦ K.topClass M m (K.cochainNorm a)) fun a b ↦ by
      rw [K.cochainNorm_add, map_add]
  refine exists_descend (onSkeleton_surjective C Z (ModuleCat.of ℤ M) m) g fun a ha ↦ ?_
  obtain ⟨b, rfl⟩ := (onSkeletonHom_eq_zero_iff C Z (ModuleCat.of ℤ M) m a).1 ha
  exact (K.topClass_eq_zero_iff M m _).2 ⟨K.cochainNorm b, (K.cochainNorm_boundary b).symm⟩

/-- **The map `N : Hⁿ(U, B; M) → 𝔥ⁿ_W(U, B; M)`** induced by the norm (tom Dieck, p. 124); here
`n = m + 1` and `U = Uₙ`. -/
def topNorm :
    letI := K.toRelCWComplex
    (skeletonBasePair C (m + 1)).singularCohomology Z ℤ (ModuleCat.of ℤ M) (m + 1) →+
      K.cellularCohomology ℤ M (m + 1) :=
  (K.exists_topNorm M m).choose

/-- On cochains, `N` is the norm homomorphism. -/
theorem topNorm_onSkeletonHom
    (a : letI := K.toRelCWComplex
      cellularChainGroup C Z (m + 1) ⟶ ModuleCat.of ℤ M) :
    letI := K.toRelCWComplex
    K.topNorm M m (onSkeletonHom C Z (ModuleCat.of ℤ M) m a) =
      K.topClass M m (K.cochainNorm a) :=
  (K.exists_topNorm M m).choose_spec a

/-- If the `n`-cells are free, `N : Hⁿ(U, B; M) → 𝔥ⁿ_W(U, B; M)` is onto. -/
theorem topNorm_surjective (hfree : ∀ j, K.isotropy (m + 1) j = ⊥) :
    Function.Surjective (K.topNorm M m) := by
  let := K.toRelCWComplex
  intro v
  obtain ⟨φ, rfl⟩ := K.topClass_surjective M m v
  obtain ⟨a, rfl⟩ := K.cochainNorm_surjective hfree φ
  exact ⟨_, K.topNorm_onSkeletonHom M m a⟩

/-- The composition `N t` is multiplication by `|W|`. -/
theorem topNorm_topForget (v : K.cellularCohomology ℤ M (m + 1)) :
    K.topNorm M m (K.topForget m (𝟙 (ModuleCat.of ℤ M)) v) = Fintype.card G • v := by
  let := K.toRelCWComplex
  obtain ⟨φ, rfl⟩ := K.topClass_surjective M m v
  rw [K.topForget_topClass, Category.comp_id, K.topNorm_onSkeletonHom,
    K.cochainNorm_forgetCochain, map_nsmul]

end TopClass

/-- The integral cohomology of a subcomplex `B` vanishes above its dimension: `H^q(B; ℤ) = 0` if
`B` lies in the skeleton of dimension `n - 1` and `q ≥ n`. For `n = 0` the space `B` is empty. -/
theorem IsSubcomplex.isZero_integralCohomology_of_subset {K : RelGCWComplex.{0, 0} G C ∅}
    {B : Set X} (hB : K.IsSubcomplex B ∅) {n q : ℕ} (hn : B ⊆ K.skeletonLT n) (hq : n ≤ q) :
    IsZero (integralCohomology B q) := by
  rcases Nat.eq_zero_or_pos q with rfl | h0
  · have : IsEmpty B := ⟨fun x ↦ by
      have h1 := hn x.2
      rw [Nat.le_zero.1 hq, K.skeletonLT_zero] at h1
      exact h1⟩
    exact isZero_singularCohomology_of_isEmpty Z ℤ Z (TopCat.of B) 0
  · exact RelGCWComplex.isZero_integralCohomology hB.toRelGCWComplex (n := n)
      (fun x hx ↦ ⟨hx, hn hx⟩) hq h0

end RelGCWComplex

open Fundamental RelGCWComplex

attribute [local instance 2000] ModuleCat.instLinear

variable {W U : Type} [Group W] [TopologicalSpace W] [DiscreteTopology W]
  [TopologicalSpace U] [T2Space U] [MulAction W U] [ContinuousSMul W U] {B : Set U}

/-- **The hypotheses II(4.4)** on a relative `W`-complex `(U, B)` and a `ℤW`-module `M`, for
`n = m + 1`: the dimension of `U` is at most `n`; `W` acts freely on `U ∖ B`; `P = Hⁿ(U; ℤ)` and `M`
are isomorphic to `ℤ`; and `W` acts on `P` and `M` by the same signs, `e_P = e_M`. The data are
isomorphisms `P ≅ ℤ` and `M ≅ ℤ`. -/
structure TopDegreePair (K : RelGCWComplex.{0, 0} W (univ : Set U) B) (M : Rep.{0} ℤ W)
    (m : ℕ) where
  dim_le : (univ : Set U) ⊆ K.skeletonLT (m + 2)
  free : ∀ u ∉ B, MulAction.stabilizer W u = ⊥
  /-- The isomorphism `Hⁿ(U; ℤ) ≅ ℤ`. -/
  orientation : CohomologyOrientation U (m + 1)
  /-- The isomorphism `M ≅ ℤ`. -/
  coefficient : ModuleCat.of ℤ M ≅ Z
  sign_eq : ∀ w : W, ModuleCat.ofHom (M.ρ w) ≫ coefficient.hom =
    ((orientationSign orientation w : ℤˣ) : ℤ) • coefficient.hom

namespace TopDegreePair

variable {K : RelGCWComplex.{0, 0} W (univ : Set U) B} {M : Rep.{0} ℤ W} {m : ℕ}
  (P : TopDegreePair K M m)

omit [DiscreteTopology W] [T2Space U] in
include P in
theorem isEmpty_cell : IsEmpty (K.cell (m + 2)) :=
  ⟨fun j ↦ (K.charMap_center_mem (m + 2) j).2 (P.dim_le (mem_univ _))⟩

theorem sameSigns : K.SameSigns P.coefficient.hom (orientationSign (G := W) P.orientation) m where
  coefficient := P.sign_eq
  cohomology w u := K.skeletonMap_smul P.dim_le P.orientation w u

/-- Restriction to the top skeleton, `Hⁿ(U; ℤ) ≅ Hⁿ(Uₙ; ℤ)`. -/
def restriction :
    letI := K.toRelCWComplex
    integralCohomology U (m + 1) ≃+
      (skeletonObj (univ : Set U) (m + 2)).singularCohomology Z ℤ Z (m + 1) :=
  letI := K.toRelCWComplex
  AddEquiv.ofBijective (TopCat.singularCohomologyMap (R := Z) (k := ℤ) (M := Z)
    (K.skeletonIncl (m + 2)) (m + 1)).hom.toAddMonoidHom
    (K.skeletonIncl_bijective P.dim_le Z (m + 1))

/-- The composition `Hⁿ(U, B; ℤ) → Hⁿ(U; ℤ)`, with the pair `(U, B)` written as `(Uₙ, B)`. -/
def toAbsolute :
    letI := K.toRelCWComplex
    (skeletonBasePair (univ : Set U) (m + 1)).singularCohomology Z ℤ Z (m + 1) →+
      integralCohomology U (m + 1) :=
  letI := K.toRelCWComplex
  P.restriction.symm.toAddMonoidHom.comp
    ((skeletonBasePair (univ : Set U) (m + 1)).singularCohomologyπ Z ℤ Z
      (m + 1)).hom.toAddMonoidHom

/-- The composition `𝔥ⁿ_W(U, B; M) → Hⁿ(U, B; M) → Hⁿ(U; M) ≅ Hⁿ(U; ℤ)` of II(4.9)(i). -/
def absolute : K.cellularCohomology ℤ M (m + 1) →+ integralCohomology U (m + 1) :=
  have := P.isEmpty_cell
  P.toAbsolute.comp (K.topForget m P.coefficient.hom)

theorem restriction_absolute (φ : (K.cellularChains ℤ).X (m + 1) ⟶ M) :
    haveI := P.isEmpty_cell
    P.restriction (P.absolute (K.topClass M m φ)) =
      K.equivariantClass P.coefficient.hom φ := by
  have := P.isEmpty_cell
  let := K.toRelCWComplex
  refine (P.restriction.apply_symm_apply _).trans ?_
  exact congrArg _ (K.topForget_topClass m P.coefficient.hom φ)

variable [Fintype W]

/-- **Proposition II(4.9)(i).** If `Hⁿ(B; ℤ) = 0`, for example if `dim B ≤ n - 1`, the image of
`𝔥ⁿ_W(U, B; M) → Hⁿ(U, B; M) → Hⁿ(U; M) ≅ ℤ` consists of the multiples of `|W|`. -/
theorem range_absolute (hB : IsZero (integralCohomology B (m + 1))) :
    P.absolute.range = AddSubgroup.zmultiples ((Fintype.card W : ℤ) • P.orientation.generator) := by
  have := P.isEmpty_cell
  let := K.toRelCWComplex
  ext u
  rw [AddMonoidHom.mem_range, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨v, rfl⟩
    obtain ⟨φ, rfl⟩ := K.topClass_surjective M m v
    obtain ⟨u, hu⟩ := P.sameSigns.equivariantClass_dvd
      (K.isotropy_eq_bot_of_free (fun u _ ↦ P.free u) _) φ
    refine ⟨P.orientation (P.restriction.symm u), P.restriction.injective ?_⟩
    rw [P.restriction_absolute, hu, smul_comm, ← P.orientation.eq_smul_generator, map_zsmul,
      AddEquiv.apply_symm_apply]
  · rintro ⟨c, rfl⟩
    obtain ⟨φ, hφ⟩ := P.sameSigns.exists_equivariantClass_eq (K.isZero_skeletonObj_zero hB)
      (P.restriction (c • P.orientation.generator))
    refine ⟨K.topClass M m φ, P.restriction.injective ?_⟩
    rw [P.restriction_absolute, hφ, ← map_zsmul, smul_comm]

/-- **Proposition II(4.9)(ii), first step**: if `Hⁿ⁻¹(B; ℤ) = 0`, the map from `𝔥ⁿ_W(U, B; M)` to
`Hⁿ(U; ℤ)` is injective. -/
theorem absolute_injective (hB : IsZero (integralCohomology B m)) :
    Function.Injective P.absolute := by
  have := P.isEmpty_cell
  let := K.toRelCWComplex
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  obtain ⟨φ, rfl⟩ := K.topClass_surjective M m v
  refine (K.topClass_eq_zero_iff M m φ).2 ?_
  refine P.sameSigns.exists_boundary_of_equivariantClass_eq_zero
    (K.isotropy_eq_bot_of_free (fun u _ ↦ P.free u) _) (K.isZero_skeletonObj_zero hB)
    (fun u hu ↦ ?_) φ ?_
  · obtain ⟨u, rfl⟩ := P.restriction.surjective u
    rw [← map_zsmul] at hu
    have h1 := P.restriction.injective (hu.trans (map_zero _).symm)
    have h2 := congrArg P.orientation h1
    rw [map_zsmul, map_zero, smul_eq_mul, mul_eq_zero] at h2
    have h3 := h2.resolve_left (Int.natCast_ne_zero.2 Fintype.card_ne_zero)
    rw [P.orientation.injective (h3.trans (map_zero _).symm), map_zero]
  · rw [← P.restriction_absolute, hv, map_zero]

include P in
/-- **Proposition II(4.9)(ii), equivariant part.** If `Hⁿ⁻¹(B; ℤ) = 0 = Hⁿ(B; ℤ)`, for example if
`dim B ≤ n - 2`, then `𝔥ⁿ_W(U, B; M) ≅ ℤ`. -/
theorem nonempty_equiv (hB : IsZero (integralCohomology B m))
    (hB' : IsZero (integralCohomology B (m + 1))) :
    Nonempty (K.cellularCohomology ℤ M (m + 1) ≃+ ℤ) := by
  have h0 : (Fintype.card W : ℤ) ≠ 0 := Int.natCast_ne_zero.2 Fintype.card_ne_zero
  let g : ℤ →+ integralCohomology U (m + 1) :=
    zmultiplesHom _ ((Fintype.card W : ℤ) • P.orientation.generator)
  have hg : Function.Injective g := by
    refine (injective_iff_map_eq_zero _).2 fun c hc ↦ ?_
    have h1 : c • (Fintype.card W : ℤ) • P.orientation.generator = 0 := hc
    have h2 := congrArg P.orientation h1
    rw [map_zsmul, map_zsmul, CohomologyOrientation.generator, LinearEquiv.apply_symm_apply,
      map_zero, smul_eq_mul, smul_eq_mul, mul_one, mul_eq_zero] at h2
    exact h2.resolve_right h0
  have hr : P.absolute.range = g.range := (P.range_absolute hB').trans rfl
  exact ⟨((AddMonoidHom.ofInjective (P.absolute_injective hB)).trans
    (AddEquiv.addSubgroupCongr hr)).trans (AddMonoidHom.ofInjective hg).symm⟩

omit [Fintype W] in
/-- **Proposition II(4.9)(ii), ordinary part.** If `Hⁿ⁻¹(B; ℤ) = 0 = Hⁿ(B; ℤ)`, then
`Hⁿ(U, B; ℤ) → Hⁿ(U; ℤ) ≅ ℤ` is bijective. -/
theorem toAbsolute_bijective (hB : IsZero (integralCohomology B m))
    (hB' : IsZero (integralCohomology B (m + 1))) : Function.Bijective P.toAbsolute := by
  let := K.toRelCWComplex
  let Q := skeletonBasePair (univ : Set U) (m + 1)
  have hm : Mono (Q.singularCohomologyπ Z ℤ Z (m + 1)) :=
    (Q.singularCohomology_exact_relative Z ℤ Z m (m + 1)).mono_g
      ((K.isZero_skeletonObj_zero hB).eq_of_src _ _)
  have he : Epi (Q.singularCohomologyπ Z ℤ Z (m + 1)) :=
    (Q.singularCohomology_exact_space Z ℤ Z (m + 1)).epi_f
      ((K.isZero_skeletonObj_zero hB').eq_of_tgt _ _)
  exact P.restriction.symm.bijective.comp
    ⟨(ModuleCat.mono_iff_injective _).1 hm, (ModuleCat.epi_iff_surjective _).1 he⟩

include P in
/-- **tom Dieck II(4.8), exactness.** Let `Hⁿ⁻¹(B; ℤ) = 0` and `Hₙ(U; ℤ) ≅ ℤ`. An equivariant
cochain `φ : Hₙ(Uₙ, Uₙ₋₁) → M` which vanishes on `Hₙ(U, B)` is the coboundary of an equivariant
cochain. -/
theorem exists_boundary_of_comp_eq_zero (hB : IsZero (integralCohomology B m))
    (hU : homology Z (TopCat.of U) (m + 1) ≅ Z) (φ : (K.cellularChains ℤ).X (m + 1) ⟶ M)
    (hφ : letI := K.toRelCWComplex
      (skeletonBasePair (univ : Set U) (m + 1)).singularHomologyMap
        (skeletonBasePairToSkeletonPair (univ : Set U) (m + 1)) Z (m + 1) ≫
          K.forgetCochain φ = 0) :
    ∃ b : (K.cellularChains ℤ).X m ⟶ M, (K.cellularChains ℤ).d (m + 1) m ≫ b = φ := by
  have := P.isEmpty_cell
  let := K.toRelCWComplex
  refine (K.topClass_eq_zero_iff M m φ).1 (P.absolute_injective hB ?_)
  rw [map_zero]
  let u := P.absolute (K.topClass M m φ)
  let κ := (TopCat.of U).singularKronecker (R := Z) (M := Z) ℤ (m + 1)
  have hκ : Function.Injective κ := by
    obtain ⟨u₀, hu₀⟩ := (TopCat.of U).singularKronecker_surjective (k := ℤ) Z Z (m + 1) hU.hom
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    have h1 : κ (P.orientation v • u₀) = 0 := by
      rw [P.orientation.eq_smul_generator u₀, smul_comm, ← P.orientation.eq_smul_generator v,
        map_zsmul, hv, smul_zero]
    rw [map_zsmul, hu₀] at h1
    have h2 := ConcreteCategory.congr_hom (congrArg (fun ψ ↦ hU.inv ≫ ψ) h1) (1 : ℤ)
    have h3 : hU.inv ≫ (P.orientation v • hU.hom) = P.orientation v • 𝟙 Z := by
      rw [Preadditive.comp_zsmul, Iso.inv_hom_id]
    have h4 : P.orientation v • (1 : ℤ) = 0 := by
      have h5 := ConcreteCategory.congr_hom h3 (1 : ℤ)
      refine Eq.trans ?_ (h5.symm.trans (h2.trans ?_))
      · rfl
      · dsimp only
        rw [comp_zero]
        rfl
    rw [smul_eq_mul, mul_one] at h4
    exact P.orientation.injective (h4.trans (map_zero _).symm)
  refine hκ (Eq.trans ?_ (map_zero κ).symm)
  have hi := K.isIso_skeletonIncl P.dim_le
  have hn := TopCat.singularKronecker_naturality (R := Z) (k := ℤ) (M := Z)
    (K.skeletonIncl (m + 2)) (m + 1) u
  have h1 : TopCat.singularCohomologyMap (R := Z) (k := ℤ) (M := Z) (K.skeletonIncl (m + 2))
      (m + 1) u = K.equivariantClass P.coefficient.hom φ := P.restriction_absolute φ
  have h2 : (skeletonObj (univ : Set U) (m + 2)).singularKronecker ℤ (m + 1)
      (K.equivariantClass P.coefficient.hom φ) = 0 := by
    refine ((skeletonBasePair (univ : Set U) (m + 1)).singularKronecker_singularCohomologyπ ℤ
      (m + 1) (onSkeleton univ Z Z m (K.forgetCochain φ ≫ P.coefficient.hom))).trans ?_
    rw [singularKronecker_onSkeleton, ← Category.assoc (TopPair.singularHomologyMap _ _ _), hφ,
      zero_comp, comp_zero]
    rfl
  rw [h1, h2] at hn
  exact (cancel_epi _).1 (hn.symm.trans comp_zero.symm)

end TopDegreePair

end TopComb
