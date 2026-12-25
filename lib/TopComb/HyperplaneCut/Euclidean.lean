module

public import TopComb.HyperplaneCut.Sheets
public import TopComb.ConfigurationCells.Bound

@[expose] public section

/-!
# Unordered configurations in Euclidean space that are not contained in one hyperplane

Let `O ⊆ F(ℝ^{d+1}, n)/𝔖_n` be the open set `notInHyperplane d n` of the configurations whose first
coordinates are not all equal, that is, that are not contained in a hyperplane `{x₀ = c}`, and
let `n ≥ 2`. With coefficients in `𝔽₂`:

* `pairEquiv`: `Hᵖ(F(ℝ^d, n)/𝔖_n) ≅ Hᵖ⁺ⁿ⁻¹(F(ℝ^{d+1}, n)/𝔖_n, O)`;
* `ker_restrictConfigurations`, `ker_gysinMap`, `ker_residueMap`: the exact sequence
  `⋯ → Hᵖ(F(ℝ^d, n)/𝔖_n) → Hᵖ⁺ⁿ⁻¹(F(ℝ^{d+1}, n)/𝔖_n) → Hᵖ⁺ⁿ⁻¹(O) → Hᵖ⁺¹(F(ℝ^d, n)/𝔖_n) → ⋯`;
* `restrict_plane_injective`: for the plane and `n` not a power of `2` the restriction
  `H^*(F(ℝ², n)/𝔖_n) → H^*(O)` is injective;
* `restrictConfigurations_injective_codim`: for all `d` and `n` not a power of `2` it is injective
  in the degree `n - 1`;
* `restrict_plane_injective_of_ne`, `finrank_ker_restrictConfigurations_le`: for the plane and
  arbitrary `n ≥ 2` its kernel is concentrated in the degree `n - 1` and has dimension at most one.

For restrictions of the cohomology of `F(ℝ^d, 2^m)/𝔖_{2^m}` to a subspace compare Section 4 of
P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück, G. M. Ziegler, arXiv:2004.12350.
-/

noncomputable section

open CategoryTheory Set Topology TopCat TauCeti Module

namespace TopComb.HyperplaneCut

open TopComb.Geometry (Vec UnorderedEuclidean)
open TopComb.Height (F R H)
open Pattern

variable {n q : ℕ} {V : Type} [TopologicalSpace V]

/-! ### Unordered configurations as orbit spaces of patterns -/

/-- Ordered configurations of `n` distinct points as families of the pattern `full (Fin n)`. -/
def orderedHomeomorph (n : ℕ) (φ : V ≃ₜ Vec q) :
    (full (Fin n)).Conf (ContinuousMap.id V) ≃ₜ Geometry.Conf q n where
  toFun x := ⟨fun i ↦ φ (x i), fun i j h ↦ by
    by_contra hij
    exact x.2 i j hij (φ.injective h)⟩
  invFun x := ⟨fun i ↦ φ.symm (x.1 i), fun _ _ hij h ↦ hij (x.2 (φ.symm.injective h))⟩
  left_inv x := Conf.ext fun i ↦ φ.symm_apply_apply _
  right_inv x := Subtype.ext (funext fun i ↦ φ.apply_symm_apply _)
  continuous_toFun := (continuous_pi fun i ↦
    φ.continuous.comp (Conf.continuous_eval i)).subtype_mk _
  continuous_invFun := Conf.continuous_mk fun i ↦
    φ.symm.continuous.comp ((continuous_apply i).comp continuous_subtype_val)

/-- The orbit space of the pattern `full (Fin n)` is the space of unordered configurations. -/
def unorderedHomeomorph (n : ℕ) (φ : V ≃ₜ Vec q) :
    (full (Fin n)).Space (ContinuousMap.id V) ≃ₜ UnorderedEuclidean q n where
  toFun := Quotient.map (orderedHomeomorph n φ) fun _ _ ⟨g, h⟩ ↦ ⟨g.1, by rw [← h]; rfl⟩
  invFun := Quotient.map (orderedHomeomorph n φ).symm fun _ _ ⟨g, h⟩ ↦
    ⟨⟨g, trivial⟩, by rw [← h]; rfl⟩
  left_inv z := by
    obtain ⟨x, rfl⟩ := proj_surjective _ z
    exact congrArg ((full (Fin n)).proj _) ((orderedHomeomorph n φ).symm_apply_apply x)
  right_inv z := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep z
    exact congrArg (Quotient.mk _) ((orderedHomeomorph n φ).apply_symm_apply x)
  continuous_toFun :=
    (continuous_quot_mk.comp (orderedHomeomorph n φ).continuous).quotient_lift _
  continuous_invFun :=
    (continuous_quot_mk.comp (orderedHomeomorph n φ).symm.continuous).quotient_lift _

/-- Separation of the first coordinate. -/
def splitFirst (d : ℕ) : ℝ × Vec d ≃ₜ Vec (d + 1) where
  toFun z := WithLp.toLp 2 (Fin.cons z.1 fun i ↦ z.2 i)
  invFun x := (x 0, WithLp.toLp 2 fun i ↦ x i.succ)
  left_inv z := Prod.ext rfl rfl
  right_inv x := by
    ext i
    refine Fin.cases rfl (fun _ ↦ rfl) i
  continuous_toFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact continuous_fst
    · exact (PiLp.continuous_apply 2 _ j).comp continuous_snd)
  continuous_invFun := (PiLp.continuous_apply 2 _ 0).prodMk
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ PiLp.continuous_apply 2 _ i.succ))

variable (d n : ℕ)

/-- The unordered configurations of `n` points of `ℝ^{d+1}` that are not contained in a hyperplane
on which the first coordinate is constant. -/
def notInHyperplane : Set (UnorderedEuclidean (d + 1) n) :=
  Quotient.mk _ '' {x : Geometry.Conf (d + 1) n | ∃ i j, x.1 i 0 ≠ x.1 j 0}

theorem mk_mem_notInHyperplane_iff (x : Geometry.Conf (d + 1) n) :
    (Quotient.mk _ x : UnorderedEuclidean (d + 1) n) ∈ notInHyperplane d n ↔
      ∃ i j, x.1 i 0 ≠ x.1 j 0 := by
  refine ⟨fun ⟨y, ⟨i, j, h⟩, hy⟩ ↦ ?_, fun h ↦ ⟨x, h, rfl⟩⟩
  obtain ⟨g, rfl⟩ := Quotient.exact hy
  exact ⟨g.symm i, g.symm j, h⟩

theorem mem_notLevel_iff (z : (full (Fin n)).Space (ContinuousMap.id (ℝ × Vec d))) :
    z ∈ (full (Fin n)).notLevel (ContinuousMap.id (ℝ × Vec d)) ↔
      unorderedHomeomorph n (splitFirst d) z ∈ notInHyperplane d n := by
  obtain ⟨x, rfl⟩ := proj_surjective _ z
  exact (mk_mem_notInHyperplane_iff d n (orderedHomeomorph n (splitFirst d) x)).symm

/-! ### The exact sequence -/

/-- The isomorphism in cohomology induced by a homeomorphism. -/
def cohEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (m : ℕ) :
    H Y m ≃ₗ[F] H X m :=
  LinearEquiv.ofBijective
    (TopCat.singularCohomologyMap (TopCat.ofHom e.toHomotopyEquiv.toFun) m).hom
    ((ConcreteCategory.isIso_iff_bijective _).1
      (e.toHomotopyEquiv.isIso_singularCohomologyMap R F R m))

/-- Homeomorphisms that are compatible with two maps are compatible with their pullbacks. -/
theorem cohEquiv_comm {X Y X' Y' : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace X'] [TopologicalSpace Y'] (e : X ≃ₜ Y) (e' : X' ≃ₜ Y') (f : C(X', X))
    (f' : C(Y', Y)) (h : ∀ x, e (f x) = f' (e' x)) (m : ℕ) (z : H Y m) :
    TopCat.singularCohomologyMap (R := R) (k := F) (M := R) (ofHom f) m (cohEquiv e m z) =
      cohEquiv e' m (TopCat.singularCohomologyMap (ofHom f') m z) := by
  have h₁ : ofHom f ≫ ofHom e.toHomotopyEquiv.toFun = ofHom e'.toHomotopyEquiv.toFun ≫ ofHom f' :=
    TopCat.ext h
  exact (ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp (R := R) (k := F) (M := R)
    (ofHom f) (ofHom e.toHomotopyEquiv.toFun) m) z).symm.trans
      ((congrArg (fun g ↦ TopCat.singularCohomologyMap (R := R) (k := F) (M := R) g m z) h₁).trans
        (ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp _ _ m) z))

/-- The homeomorphism of the set of the configurations that are not level with
`notInHyperplane d n`. -/
def notLevelHomeomorph : (full (Fin n)).notLevel (ContinuousMap.id (ℝ × Vec d)) ≃ₜ
    notInHyperplane d n :=
  (unorderedHomeomorph n (splitFirst d)).subtype (mem_notLevel_iff d n)

/-- The pair of the space of unordered configurations and the set of those that are not contained
in a hyperplane. -/
abbrev configurationPair : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of (UnorderedEuclidean (d + 1) n)) (notInHyperplane d n)

/-- The restriction of cohomology classes to `notInHyperplane d n`. -/
def restrictConfigurations (m : ℕ) :
    H (UnorderedEuclidean (d + 1) n) m →ₗ[F] H (notInHyperplane d n) m :=
  (TopCat.singularCohomologyMap (ofHom ⟨Subtype.val, continuous_subtype_val⟩) m).hom

theorem restrict_cohEquiv (m : ℕ) (z : H (UnorderedEuclidean (d + 1) n) m) :
    (full (Fin n)).restrict (Vec d) m (cohEquiv (unorderedHomeomorph n (splitFirst d)) m z) =
      cohEquiv (notLevelHomeomorph d n) m (restrictConfigurations d n m z) :=
  cohEquiv_comm (unorderedHomeomorph n (splitFirst d)) (notLevelHomeomorph d n)
    ⟨Subtype.val, continuous_subtype_val⟩ ⟨Subtype.val, continuous_subtype_val⟩ (fun _ ↦ rfl) m z

variable [Nontrivial (Fin n)] {d n} {p m k : ℕ}

/-- **The isomorphism** `Hᵖ(F(ℝ^d, n)/𝔖_n) ≅ Hᵐ(F(ℝ^{d+1}, n)/𝔖_n, O)`, `m = p + n - 1`, where `O`
is the set of the configurations that are not contained in a hyperplane `{x₀ = c}`. -/
def pairEquiv (h : p + codim (Fin n) = m) : H (UnorderedEuclidean d n) p ≃ₗ[F]
    (configurationPair d n).singularCohomology R F R m :=
  ((cohEquiv (unorderedHomeomorph n (.refl (Vec d))) p).trans
    ((full (Fin n)).shift (Vec d) h)).trans
    ((TopPair.singularCohomologyFunctor R F R m).mapIso
      (TopPair.ofSubsetIso (X := TopCat.of ((full (Fin n)).Space (ContinuousMap.id (ℝ × Vec d))))
        (Y := TopCat.of (UnorderedEuclidean (d + 1) n)) _
        (mem_notLevel_iff d n)).op).toLinearEquiv.symm

/-- The Gysin map `Hᵖ(F(ℝ^d, n)/𝔖_n) → Hᵐ(F(ℝ^{d+1}, n)/𝔖_n)`, `m = p + n - 1`. -/
def gysinMap (h : p + codim (Fin n) = m) :
    H (UnorderedEuclidean d n) p →ₗ[F] H (UnorderedEuclidean (d + 1) n) m :=
  (cohEquiv (unorderedHomeomorph n (splitFirst d)) m).symm.toLinearMap ∘ₗ
    (full (Fin n)).gysin (Vec d) h ∘ₗ
      (cohEquiv (unorderedHomeomorph n (.refl (Vec d))) p).toLinearMap

/-- The Gysin map is the composite of `pairEquiv` and the map from the relative to the absolute
cohomology. -/
theorem gysinMap_apply (h : p + codim (Fin n) = m) (a : H (UnorderedEuclidean d n) p) :
    gysinMap h a = (configurationPair d n).singularCohomologyπ R F R m (pairEquiv h a) := by
  let e := TopPair.ofSubsetIso
    (X := TopCat.of ((full (Fin n)).Space (ContinuousMap.id (ℝ × Vec d))))
    (Y := TopCat.of (UnorderedEuclidean (d + 1) n)) _ (mem_notLevel_iff d n)
  let ψ : (full (Fin n)).ambientPair (Vec d) ⟶ configurationPair d n :=
    TopPair.ofSubsetMap (ofHom (unorderedHomeomorph n (splitFirst d)).toHomotopyEquiv.toFun)
      fun z ↦ (mem_notLevel_iff d n z).1
  have hψ : ψ = e.hom := (TopPair.ofSubsetIso_hom _ _).symm
  have h₁ : TopPair.singularCohomologyMap ψ m (pairEquiv h a) = (full (Fin n)).shift (Vec d) h
      (cohEquiv (unorderedHomeomorph n (.refl (Vec d))) p a) := by
    rw [hψ]
    exact ((TopPair.singularCohomologyFunctor R F R m).mapIso e.op).toLinearEquiv.apply_symm_apply _
  have h₂ := ConcreteCategory.congr_hom (TopPair.singularCohomologyπ_naturality
    (R := R) (k := F) (M := R) ψ m) (pairEquiv h a)
  refine (cohEquiv (unorderedHomeomorph n (splitFirst d)) m).injective ?_
  refine ((cohEquiv (unorderedHomeomorph n (splitFirst d)) m).apply_symm_apply _).trans ?_
  refine Eq.trans ?_ (h₂.symm.trans ?_)
  · exact congrArg (((full (Fin n)).ambientPair (Vec d)).singularCohomologyπ R F R m) h₁.symm
  · have h₃ : TopPair.Hom.fst ψ =
        ofHom (unorderedHomeomorph n (splitFirst d)).toHomotopyEquiv.toFun :=
      TopPair.ofSubsetMap_fst _ _
    rw [h₃]
    rfl

/-- The connecting map `Hᵏ(O) → Hᵖ(F(ℝ^d, n)/𝔖_n)`, `k = p + n - 2`. -/
def residueMap (h : p + codim (Fin n) = m) (hk : k + 1 = m) :
    H (notInHyperplane d n) k →ₗ[F] H (UnorderedEuclidean d n) p :=
  (cohEquiv (unorderedHomeomorph n (.refl (Vec d))) p).symm.toLinearMap ∘ₗ
    (full (Fin n)).residue (Vec d) h hk ∘ₗ (cohEquiv (notLevelHomeomorph d n) k).toLinearMap

omit [Nontrivial (Fin n)] in
theorem mem_ker_restrictConfigurations_iff (z : H (UnorderedEuclidean (d + 1) n) m) :
    z ∈ LinearMap.ker (restrictConfigurations d n m) ↔
      cohEquiv (unorderedHomeomorph n (splitFirst d)) m z ∈
        LinearMap.ker ((full (Fin n)).restrict (Vec d) m) := by
  rw [LinearMap.mem_ker, LinearMap.mem_ker, restrict_cohEquiv, LinearEquiv.map_eq_zero_iff]

/-- **Exactness at the cohomology of the space of unordered configurations.** -/
theorem ker_restrictConfigurations (h : p + codim (Fin n) = m) :
    LinearMap.ker (restrictConfigurations d n m) = LinearMap.range (gysinMap (d := d) h) := by
  ext z
  rw [mem_ker_restrictConfigurations_iff, ker_restrict _ _ h]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨(cohEquiv (unorderedHomeomorph n (.refl (Vec d))) p).symm a, ?_⟩
    simp [gysinMap, ha]
  · rintro ⟨a, rfl⟩
    exact ⟨cohEquiv (unorderedHomeomorph n (.refl (Vec d))) p a, by simp [gysinMap]⟩

/-- **Exactness at the cohomology of the configurations in the hyperplane.** -/
theorem ker_gysinMap (h : p + codim (Fin n) = m) (hk : k + 1 = m) :
    LinearMap.ker (gysinMap (d := d) h) = LinearMap.range (residueMap h hk) := by
  ext a
  have h₁ : a ∈ LinearMap.ker (gysinMap (d := d) h) ↔
      cohEquiv (unorderedHomeomorph n (.refl (Vec d))) p a ∈
        LinearMap.ker ((full (Fin n)).gysin (Vec d) h) := by
    simp [gysinMap]
  rw [h₁, ker_gysin _ _ h hk]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨(cohEquiv (notLevelHomeomorph d n) k).symm x, ?_⟩
    simp [residueMap, hx]
  · rintro ⟨x, rfl⟩
    exact ⟨cohEquiv (notLevelHomeomorph d n) k x, by simp [residueMap]⟩

/-- **Exactness at the cohomology of the set `notInHyperplane d n`.** -/
theorem ker_residueMap (h : p + codim (Fin n) = m) (hk : k + 1 = m) :
    LinearMap.ker (residueMap (d := d) h hk) = LinearMap.range (restrictConfigurations d n k) := by
  ext x
  have h₁ : x ∈ LinearMap.ker (residueMap (d := d) h hk) ↔
      cohEquiv (notLevelHomeomorph d n) k x ∈
        LinearMap.ker ((full (Fin n)).residue (Vec d) h hk) := by
    simp [residueMap]
  rw [h₁, ker_residue]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨(cohEquiv (unorderedHomeomorph n (splitFirst d)) k).symm z, ?_⟩
    refine (cohEquiv (notLevelHomeomorph d n) k).injective ?_
    rw [← restrict_cohEquiv, LinearEquiv.apply_symm_apply, hz]
  · rintro ⟨z, rfl⟩
    exact ⟨cohEquiv (unorderedHomeomorph n (splitFirst d)) k z, restrict_cohEquiv d n k z⟩

/-- Below the degree `n - 1` the restriction to `notInHyperplane d n` is injective. -/
theorem restrictConfigurations_injective (hm : m < codim (Fin n)) :
    Function.Injective (restrictConfigurations d n m) := by
  refine LinearMap.ker_eq_bot.1 (eq_bot_iff.2 fun z hz ↦ ?_)
  rw [mem_ker_restrictConfigurations_iff, LinearMap.ker_eq_bot.2 (restrict_injective _ _ hm)] at hz
  exact (LinearEquiv.map_eq_zero_iff _).1 hz

/-! ### The Gysin map on the unit class -/

/-- If `n` is not a power of `2`, then the Gysin map vanishes on the class `1` of the unordered
configurations of `n` points in an arbitrary locally compact Hausdorff space. -/
theorem gysin_one_eq_zero {W : Type} [TopologicalSpace W] [T2Space W] [LocallyCompactSpace W]
    (hn : ∀ i, n ≠ 2 ^ i) (h : 0 + codim (Fin n) = m)
    (u : (full (Fin n)).Coh (ContinuousMap.id W) 0)
    (hu : ∀ x, singularCohomologyZeroEval (k := F) x u = 1) :
    (full (Fin n)).gysin W h u = 0 := by
  obtain ⟨a, h₀, h₁, ha⟩ := exists_odd_choose
    (Nat.ne_of_gt (Fin.pos (Classical.arbitrary (Fin n)))) hn
  obtain ⟨v, hv⟩ := exists_singularCohomologyZeroEval_eq (k := F)
    (X := TopCat.of ((block (splitColour n a)).Base W)) (fun _ ↦ 1) fun _ _ _ ↦ rfl
  refine gysin_eq_zero_of_odd W (exists_splitColour_ne h₀ h₁) ha (card_fiber_splitColour W h₀ h₁)
    h u v (singularCohomologyZero_ext (k := F) fun x ↦ ?_)
  exact (singularCohomologyZeroEval_naturality (k := F) _ x u).trans ((hu _).trans
    ((singularCohomologyZeroEval_naturality (k := F) _ x v).trans (hv _)).symm)

/-- The zeroth cohomology of the space of unordered configurations is at most one-dimensional. -/
theorem finrank_zero_le (d : ℕ) {n : ℕ} (hn : n ≠ 0) :
    finrank F (H (UnorderedEuclidean d n) 0) ≤ 1 := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  refine (ConfigurationCells.finrank_unordered_le d N 0).trans
    (Finset.card_le_one.2 fun l hl l' hl' ↦ funext fun i ↦ Fin.ext ?_)
  have h (l : Fin N → Fin d) (hl : l ∈ Finset.univ.filter fun l : Fin N → Fin d ↦
      ∑ k, (l k : ℕ) = 0) : (l i : ℕ) = 0 :=
    Finset.sum_eq_zero_iff.1 (Finset.mem_filter.1 hl).2 i (Finset.mem_univ i)
  rw [h l hl, h l' hl']

theorem ne_zero_of_nontrivial : n ≠ 0 := Nat.ne_of_gt (Fin.pos (Classical.arbitrary (Fin n)))

/-- If `n` is not a power of `2`, then the Gysin map vanishes in the degree `0`. -/
theorem gysinMap_zero (hn : ∀ i, n ≠ 2 ^ i) (h : 0 + codim (Fin n) = m)
    (a : H (UnorderedEuclidean d n) 0) : gysinMap (d := d) h a = 0 := by
  obtain ⟨u, hu⟩ := exists_singularCohomologyZeroEval_eq (k := F)
    (X := TopCat.of (UnorderedEuclidean d n)) (fun _ ↦ 1) fun _ _ _ ↦ rfl
  have h₁ : gysinMap (d := d) h u = 0 := by
    have := gysin_one_eq_zero (W := Vec d) hn h
      (cohEquiv (unorderedHomeomorph n (.refl (Vec d))) 0 u) fun x ↦
        (singularCohomologyZeroEval_naturality (k := F) _ x u).trans (hu _)
    exact (congrArg (cohEquiv (unorderedHomeomorph n (splitFirst d)) m).symm this).trans
      (map_zero _)
  have : Module.Finite F (H (UnorderedEuclidean d n) 0) := by
    obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_zero_of_nontrivial (n := n))
    infer_instance
  obtain ⟨v, hv⟩ := finrank_le_one_iff.1 (finrank_zero_le d (ne_zero_of_nontrivial (n := n)))
  obtain ⟨c, hc⟩ := hv u
  obtain ⟨c', rfl⟩ := hv a
  obtain rfl | rfl := Height.bit c
  · rw [zero_smul] at hc
    have ha : c' • v = 0 := singularCohomologyZero_ext (k := F) fun x ↦ by
      have h₂ := hu x
      rw [← hc, map_zero] at h₂
      exact absurd h₂ zero_ne_one
    rw [ha, map_zero]
  · rw [one_smul] at hc
    rw [hc, map_smul, h₁, smul_zero]

/-- If `n` is not a power of `2`, then the restriction to `notInHyperplane d n` is injective in the
degree `n - 1`. -/
theorem restrictConfigurations_injective_codim (hn : ∀ i, n ≠ 2 ^ i) :
    Function.Injective (restrictConfigurations d n (codim (Fin n))) := by
  refine LinearMap.ker_eq_bot.1 ((ker_restrictConfigurations (Nat.zero_add _)).trans ?_)
  exact LinearMap.range_eq_bot.2 (LinearMap.ext fun a ↦ gysinMap_zero hn _ a)

/-! ### The plane -/

/-- For `n ≥ 2` points of the plane the restriction to the configurations that are not contained in
a line `{x₀ = c}` is injective in all degrees except `n - 1`. -/
theorem restrict_plane_injective_of_ne (hm : m ≠ codim (Fin n)) :
    Function.Injective (restrictConfigurations 1 n m) := by
  obtain h | h := hm.lt_or_gt
  · exact restrictConfigurations_injective h
  · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt h
    refine LinearMap.ker_eq_bot.1 ((ker_restrictConfigurations (p := p + 1) (by omega)).trans ?_)
    have : Subsingleton (H (UnorderedEuclidean 1 n) (p + 1)) := by
      obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_zero_of_nontrivial (n := n))
      exact ConfigurationCells.subsingleton_unordered (by simp)
    exact LinearMap.range_eq_bot.2 (LinearMap.ext fun a ↦ by
      rw [Subsingleton.elim a 0, map_zero, map_zero])

/-- **Injectivity for the plane.** If `n ≥ 2` is not a power of `2`, then the restriction of the
cohomology mod 2 of the space of unordered configurations of `n` points of the plane to the
configurations that are not contained in a line `{x₀ = c}` is injective. -/
theorem restrict_plane_injective (hn : ∀ i, n ≠ 2 ^ i) (m : ℕ) :
    Function.Injective (restrictConfigurations 1 n m) := by
  by_cases hm : m = codim (Fin n)
  · exact hm ▸ restrictConfigurations_injective_codim hn
  · exact restrict_plane_injective_of_ne hm

/-- For every `n ≥ 2` the kernel of the restriction in the degree `n - 1` is at most
one-dimensional. -/
theorem finrank_ker_restrictConfigurations_le :
    finrank F (LinearMap.ker (restrictConfigurations d n (codim (Fin n)))) ≤ 1 := by
  have : Module.Finite F (H (UnorderedEuclidean d n) 0) := by
    obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_zero_of_nontrivial (n := n))
    infer_instance
  rw [ker_restrictConfigurations (Nat.zero_add _)]
  exact (LinearMap.finrank_range_le _).trans
    (finrank_zero_le d (ne_zero_of_nontrivial (n := n)))

end TopComb.HyperplaneCut
