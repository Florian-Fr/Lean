module

public import TopComb.Cohomology.BorelVectorBundle

/-!
# The Gysin sequence of a representation over the Borel construction

Let `G` be a discrete group acting on a space `X` and linearly on a complex vector space `V` of
dimension `d ≥ 1`, `r = 2d`, and let `k` be a field. The Thom isomorphism for the Borel construction
(`TopComb.exists_bijective_borelThom`) gives a class `t ∈ Hʳ_G(V × X, V₀ × X; k)`, `V₀ = V ∖ {0}`,
with `Hᵖ_G(X; M) ≅ Hᵖ⁺ʳ_G(V × X, V₀ × X; M)`, `a ↦ pr^*a ⌣ t`. Its restriction to the zero section
is the **Euler class** `e ∈ Hʳ_G(X; k)` (`TopComb.borelEuler`). Combined with the exact sequence of
the pair `((V × X)_G, (V₀ × X)_G)` and the homotopy equivalence `pr : (V × X)_G → X_G`, the Thom
isomorphism gives the **Gysin sequence**

`⋯ → Hᵖ_G(X; M) --(⌣ e)--> Hᵖ⁺ʳ_G(X; M) --pr^*--> Hᵖ⁺ʳ_G(V₀ × X; M) --ψ--> Hᵖ⁺¹_G(X; M) → ⋯`

(`TopComb.exact_borelEulerCup_borelGysinRestrict`, `TopComb.exact_borelGysinRestrict_borelGysinMap`,
`TopComb.exact_borelGysinMap_borelEulerCup`), where `ψ` is the connecting map of the pair followed
by the inverse of the Thom isomorphism.

This is T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), III.(4.4), p. 198, for discrete
`G`, any complex representation, `V₀` in place of the unit sphere `SV`, and coefficients a module
over a field.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Topology AlgebraicTopology TauCeti

namespace TopComb

variable {G X V : Type} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction G V]
  [SMulCommClass G ℂ V]

attribute [local instance] borelContinuousConstSMul

variable (G X V) in
/-- The zero section `X → V × X`, `x ↦ (0, x)`, a `G`-map. -/
def borelZeroSection : EquivariantMap G X (V × X) where
  toFun x := (0, x)
  continuous_toFun := by fun_prop
  map_smul' g x := by simp [Prod.smul_mk, smul_zero]

omit [ContinuousConstSMul G X] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [SMulCommClass G ℂ V] in
/-- The projection `V × X → X` after the zero section is the identity. -/
theorem borelVecProj_comp_borelZeroSection :
    (borelVecProj G X V).comp (borelZeroSection G X V) = EquivariantMap.id G X :=
  EquivariantMap.ext fun _ ↦ rfl

variable (G X V) in
/-- The radial homotopy `((s, (v, x)) ↦ (s v, x))` from `(v, x) ↦ (0, x)` to the identity of
`V × X`. -/
def borelRadialHomotopy :
    EquivariantHomotopy ((borelZeroSection G X V).comp (borelVecProj G X V))
      (EquivariantMap.id G (V × X)) where
  toFun p := (((p.1 : ℝ) : ℂ) • p.2.1, p.2.2)
  continuous_toFun := by fun_prop
  map_zero_left p := by
    rw [EquivariantMap.toContinuousMap_apply, EquivariantMap.comp_apply]
    change ((((0 : unitInterval) : ℝ) : ℂ) • p.1, p.2) = (0, p.2)
    rw [Set.Icc.coe_zero, Complex.ofReal_zero, zero_smul]
  map_one_left p := by
    rw [EquivariantMap.toContinuousMap_apply, EquivariantMap.id_apply]
    change ((((1 : unitInterval) : ℝ) : ℂ) • p.1, p.2) = p
    rw [Set.Icc.coe_one, Complex.ofReal_one, one_smul]
  prop' s g p := by
    change ((((s : ℝ) : ℂ) • (g • p.1), g • p.2)) = (g • (((s : ℝ) : ℂ) • p.1), g • p.2)
    exact congrArg (·, g • p.2) (smul_comm g _ p.1).symm

variable {k : Type} [Field k] (M : ModuleCat.{0} k)

omit [ContinuousConstSMul G X] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [SMulCommClass G ℂ V] in
/-- `pr^* : Hⁿ_G(X; M) → Hⁿ_G(V × X; M)` composed with the restriction to the zero section is the
identity. -/
theorem borelZero_borelProj (n : ℕ) (a : (TopCat.of (borelSpace G X)).singularCohomology
    (ModuleCat.of k k) k M n) :
    TopCat.singularCohomologyMap (TopCat.ofHom (borelMap (borelZeroSection G X V))) n
      (TopCat.singularCohomologyMap (TopCat.ofHom (borelMap (borelVecProj G X V))) n a) = a := by
  have h := borelCohomologyMap_comp (R := ModuleCat.of k k) (k := k) (M := M)
    (borelVecProj G X V) (borelZeroSection G X V) n
  rw [borelVecProj_comp_borelZeroSection, borelCohomologyMap_id] at h
  exact (ConcreteCategory.congr_hom h a).symm

omit [ContinuousConstSMul G X] [FiniteDimensional ℂ V] in
/-- The restriction to the zero section composed with `pr^*` is the identity: `(V × X)_G` retracts
onto the zero section by a homotopy. -/
theorem borelProj_borelZero (n : ℕ) (a : (TopCat.of (borelSpace G (V × X))).singularCohomology
    (ModuleCat.of k k) k M n) :
    TopCat.singularCohomologyMap (TopCat.ofHom (borelMap (borelVecProj G X V))) n
      (TopCat.singularCohomologyMap (TopCat.ofHom (borelMap (borelZeroSection G X V))) n a) =
        a := by
  have h := borelCohomologyMap_comp (R := ModuleCat.of k k) (k := k) (M := M)
    (borelZeroSection G X V) (borelVecProj G X V) n
  rw [EquivariantHomotopic.borelCohomologyMap_eq
    (⟨borelRadialHomotopy G X V⟩ : EquivariantHomotopic _ _), borelCohomologyMap_id] at h
  exact (ConcreteCategory.congr_hom h a).symm

variable {r : ℕ}
  (t : (borelPair (borelNonzero G X V)).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k)
    r)

/-- **The Euler class** `e ∈ Hʳ_G(X; k)` of a class `t ∈ Hʳ_G(V × X, V₀ × X; k)`: the restriction
of `t` to `(V × X)_G` and then to the zero section. -/
def borelEuler : (TopCat.of (borelSpace G X)).singularCohomology (ModuleCat.of k k) k
    (ModuleCat.of k k) r :=
  TopCat.singularCohomologyMap (TopCat.ofHom (borelMap (borelZeroSection G X V))) r
    ((borelPair (borelNonzero G X V)).singularCohomologyπ _ k _ r t)

/-- The cup product with the Euler class, `Hᵖ_G(X; M) → Hᵐ_G(X; M)`, `a ↦ a ⌣ e`, `p + r = m`. -/
def borelEulerCup (p m : ℕ) (h : p + r = m) :
    (TopCat.of (borelSpace G X)).singularCohomology (ModuleCat.of k k) k M p →ₗ[k]
      (TopCat.of (borelSpace G X)).singularCohomology (ModuleCat.of k k) k M m :=
  ((TopCat.of (borelSpace G X)).singularCup k (λ_ (𝟙_ (ModuleCat.{0} k))).inv (ρ_ M).hom p r m
    h).flip (borelEuler t)

/-- The Thom map `Hᵖ_G(X; M) → Hᵐ_G(V × X, V₀ × X; M)`, `a ↦ pr^*a ⌣ t`, `p + r = m`. -/
abbrev borelThomMap (p m : ℕ) (h : p + r = m) :
    (TopCat.of (borelSpace G X)).singularCohomology (ModuleCat.of k k) k M p →ₗ[k]
      (borelPair (borelNonzero G X V)).singularCohomology (ModuleCat.of k k) k M m :=
  (borelPair (borelNonzero G X V)).pullbackCup M
    (TopCat.ofHom (borelMap (borelVecProj G X V))) r p m h t

/-- The restriction `Hᵐ_G(X; M) → Hᵐ_G(V₀ × X; M)` along `V₀ × X → X`. -/
def borelGysinRestrict (m : ℕ) :
    (TopCat.of (borelSpace G X)).singularCohomology (ModuleCat.of k k) k M m →ₗ[k]
      (TopCat.of (borelSpace G (borelNonzero G X V))).singularCohomology (ModuleCat.of k k) k M
        m :=
  (TopCat.singularCohomologyMap (TopCat.ofHom (borelMap (Volovikov.subMulActionIncl
    (borelNonzero G X V)))) m).hom ∘ₗ
      (TopCat.singularCohomologyMap (TopCat.ofHom (borelMap (borelVecProj G X V))) m).hom

/-- The image in `Hᵐ_G(V × X; M)` of the Thom map of `a` is `pr^*(a ⌣ e)`. -/
theorem singularCohomologyπ_borelThomMap (p m : ℕ) (h : p + r = m)
    (a : (TopCat.of (borelSpace G X)).singularCohomology (ModuleCat.of k k) k M p) :
    (borelPair (borelNonzero G X V)).singularCohomologyπ _ k M m (borelThomMap M t p m h a) =
      TopCat.singularCohomologyMap (TopCat.ofHom (borelMap (borelVecProj G X V))) m
        (borelEulerCup M t p m h a) := by
  have he : TopCat.singularCohomologyMap (TopCat.ofHom (borelMap (borelVecProj G X V))) r
      (borelEuler t) = (borelPair (borelNonzero G X V)).singularCohomologyπ _ k _ r t :=
    borelProj_borelZero (ModuleCat.of k k) r _
  refine (congrArg (fun x ↦ (borelPair (borelNonzero G X V)).singularCohomologyπ
    (ModuleCat.of k k) k M m x) (TopPair.pullbackCup_apply (borelPair (borelNonzero G X V))
      (TopCat.ofHom (borelMap (borelVecProj G X V))) h t a)).trans ?_
  refine Eq.trans (TopPair.singularCohomologyπ_singularCup k (borelPair (borelNonzero G X V))
    (λ_ (𝟙_ (ModuleCat.{0} k))).inv (ρ_ M).hom p r m h
    (TopCat.singularCohomologyMap (TopCat.ofHom (borelMap (borelVecProj G X V))) p a) t) ?_
  refine (congrArg _ he.symm).trans ?_
  exact TopCat.singularCup_naturality ..

/-- Exactness of `Hᵐ_G(V × X, V₀ × X) → Hᵐ_G(V × X) → Hᵐ_G(V₀ × X)`. -/
theorem borelPair_function_exact_space (m : ℕ) :
    Function.Exact
      ((borelPair (borelNonzero G X V)).singularCohomologyπ (ModuleCat.of k k) k M m).hom
      (TopCat.singularCohomologyMap (TopCat.ofHom (borelMap (Volovikov.subMulActionIncl
        (borelNonzero G X V)))) m).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((borelPair (borelNonzero G X V)).singularCohomology_exact_space (ModuleCat.of k k) k M m)

/-- Exactness of `Hᵐ_G(V × X) → Hᵐ_G(V₀ × X) → Hᵐ⁺¹_G(V × X, V₀ × X)`. -/
theorem borelPair_function_exact_subspace (m : ℕ) :
    Function.Exact (TopCat.singularCohomologyMap (TopCat.ofHom (borelMap
        (Volovikov.subMulActionIncl (borelNonzero G X V)))) m).hom
      ((borelPair (borelNonzero G X V)).singularCohomologyδ (ModuleCat.of k k) k M m (m + 1)
        rfl).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((borelPair (borelNonzero G X V)).singularCohomology_exact_subspace (ModuleCat.of k k) k M m
      (m + 1))

/-- Exactness of `Hⁿ_G(V₀ × X) → Hⁿ⁺¹_G(V × X, V₀ × X) → Hⁿ⁺¹_G(V × X)`. -/
theorem borelPair_function_exact_relative (n : ℕ) :
    Function.Exact ((borelPair (borelNonzero G X V)).singularCohomologyδ (ModuleCat.of k k) k M n
        (n + 1) rfl).hom
      ((borelPair (borelNonzero G X V)).singularCohomologyπ (ModuleCat.of k k) k M (n + 1)).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((borelPair (borelNonzero G X V)).singularCohomology_exact_relative (ModuleCat.of k k) k M n
      (n + 1))

variable {t}
  (ht : ∀ p m (h : p + r = m), Function.Bijective (borelThomMap M t p m h))

/-- **The Gysin map** `ψ : Hⁿ_G(V₀ × X; M) → Hᵖ_G(X; M)`, `n + 1 = p + r`: the connecting map of the
pair `((V × X)_G, (V₀ × X)_G)` followed by the inverse of the Thom isomorphism. -/
def borelGysinMap (n p : ℕ) (h : n + 1 = p + r) :
    (TopCat.of (borelSpace G (borelNonzero G X V))).singularCohomology (ModuleCat.of k k) k M
        n →ₗ[k]
      (TopCat.of (borelSpace G X)).singularCohomology (ModuleCat.of k k) k M p :=
  (LinearEquiv.ofBijective _ (ht p (n + 1) h.symm)).symm.toLinearMap ∘ₗ
    ((borelPair (borelNonzero G X V)).singularCohomologyδ _ k M n (n + 1) rfl).hom

theorem borelGysinMap_apply (n p : ℕ) (h : n + 1 = p + r)
    (c : (TopCat.of (borelSpace G (borelNonzero G X V))).singularCohomology (ModuleCat.of k k) k
      M n) :
    borelGysinMap M ht n p h c = (LinearEquiv.ofBijective _ (ht p (n + 1) h.symm)).symm
      ((borelPair (borelNonzero G X V)).singularCohomologyδ _ k M n (n + 1) rfl c) :=
  rfl

include ht in
/-- **Exactness of the Gysin sequence at `Hᵐ_G(X)`**: `Hᵖ_G(X) --(⌣ e)--> Hᵐ_G(X) --pr^*-->
Hᵐ_G(V₀ × X)`, `p + r = m`. -/
theorem exact_borelEulerCup_borelGysinRestrict (p m : ℕ) (h : p + r = m) :
    Function.Exact (borelEulerCup M t p m h) (borelGysinRestrict (V := V) M m) := by
  have hex := borelPair_function_exact_space (G := G) (X := X) (V := V) M m
  intro b
  constructor
  · intro hb
    obtain ⟨y, hy⟩ := (hex (TopCat.singularCohomologyMap
      (TopCat.ofHom (borelMap (borelVecProj G X V))) m b)).1 hb
    obtain ⟨a, rfl⟩ := (ht p m h).2 y
    refine ⟨a, ?_⟩
    have hy' : (borelPair (borelNonzero G X V)).singularCohomologyπ (ModuleCat.of k k) k M m
        (borelThomMap M t p m h a) =
          TopCat.singularCohomologyMap (TopCat.ofHom (borelMap (borelVecProj G X V))) m b := hy
    rw [singularCohomologyπ_borelThomMap] at hy'
    have := congrArg (TopCat.singularCohomologyMap
      (TopCat.ofHom (borelMap (borelZeroSection G X V))) m) hy'
    rwa [borelZero_borelProj, borelZero_borelProj] at this
  · rintro ⟨a, rfl⟩
    have := (hex ((borelPair (borelNonzero G X V)).singularCohomologyπ (ModuleCat.of k k) k M m
      (borelThomMap M t p m h a))).2 ⟨_, rfl⟩
    rw [singularCohomologyπ_borelThomMap] at this
    exact this

include ht in
/-- **Exactness of the Gysin sequence at `Hᵐ_G(V₀ × X)`**: `Hᵐ_G(X) --pr^*--> Hᵐ_G(V₀ × X)
--ψ--> Hᵖ_G(X)`, `m + 1 = p + r`. -/
theorem exact_borelGysinRestrict_borelGysinMap (m p : ℕ) (h : m + 1 = p + r) :
    Function.Exact (borelGysinRestrict (V := V) M m) (borelGysinMap M ht m p h) := by
  have hex := borelPair_function_exact_subspace (G := G) (X := X) (V := V) M m
  intro c
  rw [borelGysinMap_apply, LinearEquiv.map_eq_zero_iff]
  refine (hex c).trans ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨b, hb⟩ ↦ ⟨_, hb⟩⟩
  refine ⟨TopCat.singularCohomologyMap (TopCat.ofHom (borelMap (borelZeroSection G X V))) m y, ?_⟩
  rw [borelGysinRestrict, LinearMap.comp_apply]
  change (TopCat.singularCohomologyMap _ m).hom
    ((TopCat.singularCohomologyMap _ m).hom _) = c
  rw [borelProj_borelZero]
  exact hy

include ht in
/-- **Exactness of the Gysin sequence at `Hᵖ_G(X)`**: `Hⁿ_G(V₀ × X) --ψ--> Hᵖ_G(X) --(⌣ e)-->
Hⁿ⁺¹_G(X)`, `n + 1 = p + r`. -/
theorem exact_borelGysinMap_borelEulerCup (n p : ℕ) (hn : n + 1 = p + r) :
    Function.Exact (borelGysinMap M ht n p hn) (borelEulerCup M t p (n + 1) hn.symm) := by
  have hex := borelPair_function_exact_relative (G := G) (X := X) (V := V) M n
  intro a
  have hinj : Function.Injective (TopCat.singularCohomologyMap
      (TopCat.ofHom (borelMap (borelVecProj G X V))) (n + 1)) := fun x y hxy ↦ by
    rw [← borelZero_borelProj (V := V) M _ x, hxy, borelZero_borelProj]
  rw [← (injective_iff_map_eq_zero' _).1 hinj, ← singularCohomologyπ_borelThomMap]
  refine (hex _).trans ⟨fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩⟩
  · exact (borelGysinMap_apply M ht n p hn c).trans ((LinearEquiv.symm_apply_eq _).2 hc)
  · exact (LinearEquiv.symm_apply_eq _).1 ((borelGysinMap_apply M ht n p hn c).symm.trans hc)

end TopComb
