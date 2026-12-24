module

public import TopComb.CechBorel.CayleyPlane.HopfInvariantRing
public import TopComb.CechBorel.CayleyPlane.HopfSpaceChart

/-!
# The cohomology ring of the mapping cone of the Hopf construction

Let `V` be a real inner product space of dimension `n ≥ 2`, `B : V × V → V` a continuous map with
`|B(a, b)| = |a| |b|` that is positively homogeneous in each variable, and `X` the mapping cone of
the Hopf construction of `B` (`TopComb.KTheory.HopfSpace`). Let `R` be a commutative ring and let
the maps `b ↦ B(s, b)` and `a ↦ B(a, s)`, `|s| = 1`, act on `Ȟⁿ(D, ∂D; R) ≅ R` as the
multiplication by `d₁` and `d₂`, where `D` is the unit disk of `V`.

* `TopComb.KTheory.HopfSpace.hasHopfRing`: `Ȟ^*(X; R)` is free with a basis `1, x, y` in the
  degrees `0, n, 2n`, and `x² = d₁ d₂ y`.
* `TopComb.KTheory.HopfSpace.isCohomologyProjectiveSpace`: if both maps act bijectively, then
  `X ∼_R P²(n)`.

**Proof.** Let `S = S(V ⊕ ℝ) ⊆ X`, with hemispheres `D₊` and `D₋`. The class `x` lifts to
`x₁ ∈ Ȟⁿ(X, D₊)` and `x₂ ∈ Ȟⁿ(X, D₋)`, so `x²` is the image of `x₁ x₂ ∈ Ȟ²ⁿ(X, S)`. The
characteristic map `D × D → X` induces an isomorphism of `Ȟ²ⁿ(X, S)` onto
`Ȟ²ⁿ(D × D, D × ∂D ∪ ∂D × D)`. It takes `D × ∂D` to `D₊` and `∂D × D` to `D₋`. Hence `x₁` is mapped
to `pr₂^*e₁`, where `e₁` is the restriction to `{s} × D`, and there the characteristic map is
`b ↦ B(s, b)`, followed by the embedding of `D` onto `D₋`. In the same way `x₂` is mapped to
`pr₁^*e₂`. The class `pr₂^*e ∪ pr₁^*e'` is a generator if `e` and `e'` are
(`TopComb.Cech.isModuleGenerator_diskCross`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology Metric Module TopComb.Cech unitInterval
open scoped OnePoint

namespace TopComb.KTheory

section Homotopy

variable {R : Type} [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem relPull_eq_of_homotopy [T2Space X] [ParacompactSpace X] {f₀ f₁ : X → Y}
    (h₀ : Continuous f₀) (h₁ : Continuous f₁) (F : I × X → Y) (hF : Continuous F)
    (e₀ : ∀ x, F (0, x) = f₀ x) (e₁ : ∀ x, F (1, x) = f₁ x) {A : Set X} {B : Set Y}
    (hA : ∀ t, ∀ x ∈ A, F (t, x) ∈ B) (hA₀ : A ⊆ f₀ ⁻¹' B) (hA₁ : A ⊆ f₁ ⁻¹' B) {n : ℕ}
    (x : RelCohomology R Y B n) : relPull R h₀ hA₀ n x = relPull R h₁ hA₁ n x := by
  let G : (⟨f₀, h₀⟩ : C(X, Y)).Homotopy ⟨f₁, h₁⟩ :=
    { toFun := F
      continuous_toFun := hF
      map_zero_left := e₀
      map_one_left := e₁ }
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (cohomologyMap_eq_of_homotopy (k := .rel) (M := Smith.fieldCoeff.{0, 0} R) (n := n) G hA
      hA₀ hA₁)) x

/-- The map of the pair `(X, A)` and of the space `X` commute with `Ȟⁿ(X, A) → Ȟⁿ(X, A')`. -/
abbrev relForget {A A' : Set X} (h : A' ⊆ A) (n : ℕ) :
    RelCohomology R X A n →ₗ[R] RelCohomology R X A' n :=
  relPull R continuous_id h n

theorem relForget_eq {A : Set X} (n : ℕ) : relForget (R := R) (empty_subset A) n =
    (cohomologyMapOfSubset PUnit.{1} .rel (empty_subset A) (Smith.fieldCoeff.{0, 0} R) n).hom :=
  congrArg ModuleCat.Hom.hom (cohomologyMap_id_eq_cohomologyMapOfSubset _ n _ _)

end Homotopy

section Sphere

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {R : Type} [CommRing R] {n : ℕ}

theorem subsingleton_onePoint (hV : finrank ℝ V = n) {i : ℕ} (h0 : i ≠ 0) (hi : i ≠ n) :
    Subsingleton (RelCohomology R (OnePoint V) ∅ i) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have := subsingleton_cohomology_onePoint (Smith.fieldCoeff.{0, 0} R) hV hi
  exact (bijective_restrictMap_singleton (Smith.fieldCoeff.{0, 0} R)
    (∞ : OnePoint V) j).2.subsingleton

theorem isModuleGenerator_one_onePoint (hV : finrank ℝ V = n) (hn : n ≠ 0) :
    IsModuleGenerator R (one PUnit.{1} (OnePoint V) R) := by
  have := subsingleton_cohomology_onePoint (Smith.fieldCoeff.{0, 0} R) hV hn.symm
  have h1 := bijective_cohomologyRestriction_singleton_zero (Smith.fieldCoeff.{0, 0} R)
    (∞ : OnePoint V) this
  have : Unique ↥({∞} : Set (OnePoint V)) := Set.uniqueSingleton _
  have h2 := bijective_pointCohomologyMap (Y := ↥({∞} : Set (OnePoint V)))
    (Smith.fieldCoeff.{0, 0} R) 0
  exact bijective_smul_one (((LinearEquiv.ofBijective _ h1).trans
    (LinearEquiv.ofBijective _ h2).symm).trans ((pointEquiv _).trans ULift.moduleEquiv))

/-- The restriction `Ȟⁱ(S^V, S^V - int D) → Ȟⁱ(S^V)` is bijective in positive degrees. -/
theorem bijective_relForget_ballCompl {i : ℕ} (hi : i ≠ 0) : Function.Bijective
    (relForget (R := R) (empty_subset (onePointBallCompl (0 : V) 1)) i) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  have h1 := bijective_restrictMap_onePointBallCompl (Smith.fieldCoeff.{0, 0} R) (0 : V) one_pos
    (j + 1)
  have h2 := bijective_restrictMap_singleton (Smith.fieldCoeff.{0, 0} R) (∞ : OnePoint V) j
  have e := congrArg ModuleCat.Hom.hom (restrictMap_comp (Smith.fieldCoeff.{0, 0} R) (j + 1)
    (empty_subset ({∞} : Set (OnePoint V)))
    (singleton_infty_subset_onePointBallCompl (0 : V) 1) (empty_subset _))
  rw [ModuleCat.hom_comp] at e
  have h3 := h2.comp h1
  rw [← LinearMap.coe_comp] at h3
  rw [relForget_eq]
  exact (congrArg (fun f : _ →ₗ[R] _ => Function.Bijective f) e).mp h3

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem coe_boundary_subset : unitDiskBoundary V ⊆
    (fun b : UnitDisk V => ((b : V) : OnePoint V)) ⁻¹' onePointBallCompl (0 : V) 1 := fun b hb => by
  refine coe_mem_onePointBallCompl.2 ?_
  rw [sub_zero]
  exact (show ‖(b : V)‖ = 1 from hb).ge

/-- **Excision of the disk**: `Ȟⁱ(S^V, S^V - int D) → Ȟⁱ(D, ∂D)` is bijective. -/
theorem bijective_relPull_coe (i : ℕ) : Function.Bijective (relPull R
    (OnePoint.continuous_coe.comp continuous_subtype_val :
      Continuous fun b : UnitDisk V => ((b : V) : OnePoint V)) coe_boundary_subset i) := by
  have h := (onePointBallEquiv (Smith.fieldCoeff.{0, 0} R) (0 : V) one_pos i).bijective
  convert h using 1
  funext x
  refine Eq.trans ?_ (onePointBallEquiv_apply (Smith.fieldCoeff.{0, 0} R) (0 : V) one_pos i x).symm
  have e : (fun b : UnitDisk V => ((b : V) : OnePoint V)) =
      Subtype.val ∘ unitDiskBallHomeomorph (0 : V) one_pos := funext fun b => by
    change _ = (((0 : V) + (1 : ℝ) • (b : V) : V) : OnePoint V)
    rw [zero_add, one_smul]
  congr 2

theorem exists_isModuleGenerator_onePoint (hV : finrank ℝ V = n) (hn : n ≠ 0) :
    ∃ g : RelCohomology R (OnePoint V) ∅ n, IsModuleGenerator R g := by
  obtain ⟨e, he⟩ := exists_isModuleGenerator ((unitDiskTopEquiv (Smith.fieldCoeff.{0, 0} R) n V
    hV).trans ULift.moduleEquiv)
  obtain ⟨z, rfl⟩ := (bijective_relPull_coe (R := R) (V := V) n).2 e
  exact ⟨_, (he.of_map (bijective_relPull_coe n)).map (bijective_relForget_ballCompl hn)⟩

end Sphere

namespace HopfSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (B : BiradialMap V) {R : Type} [CommRing R] {n : ℕ}

/-! ### The cohomology groups -/

theorem base_eq_range : base B = range (sphereIncl B) :=
  Set.ext fun x => proj_eq_infty_iff B x

omit [FiniteDimensional ℝ V] in
theorem injOn_proj : InjOn (proj B) (base B)ᶜ := fun x hx y hy h => by
  obtain ⟨a, b, rfl⟩ := (eq_cell_or_eq_infty B x).resolve_right hx
  obtain ⟨a', b', rfl⟩ := (eq_cell_or_eq_infty B y).resolve_right hy
  have h1 := (homPoint_one (pair a b)).symm.trans (Eq.trans h (homPoint_one (pair a' b')))
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (WithLp.toLp_injective 2 (OnePoint.coe_injective h1))
  rfl

theorem surjective_proj : Function.Surjective (proj B) := fun z => by
  induction z using OnePoint.rec with
  | infty => exact ⟨sphereIncl B ∞, rfl⟩
  | coe c => exact ⟨cell B c.fst c.snd, homPoint_one _⟩

/-- **The groups of the pair `(X, S)`** are those of `(S^{V ⊕ V}, ∞)`. -/
theorem bijective_relPull_proj (i : ℕ) : Function.Bijective
    (relPull R (A := base B) (B := {∞}) (proj B).continuous (fun _ h => h) i) :=
  bijective_cohomologyMap_of_isClosedMap _ i (proj B).continuous (proj B).continuous.isClosedMap
    (surjective_proj B) rfl (injOn_proj B)

theorem finrank_double (hV : finrank ℝ V = n) : finrank ℝ (Double V) = n + n := by
  rw [(WithLp.linearEquiv 2 ℝ (V × V)).finrank_eq, Module.finrank_prod, hV]

theorem subsingleton_base (hV : finrank ℝ V = n) {i : ℕ} (hi : i ≠ n + n) :
    Subsingleton (RelCohomology R (HopfSpace B) (base B) i) :=
  have := subsingleton_cohomology_onePoint (Smith.fieldCoeff.{0, 0} R) (finrank_double hV) hi
  (bijective_relPull_proj B i).2.subsingleton

omit [FiniteDimensional ℝ V] in
theorem diskChart_boundary : (Prod.snd ⁻¹' unitDiskBoundary V ∪ Prod.fst ⁻¹' unitDiskBoundary V :
    Set (UnitDisk V × UnitDisk V)) ⊆ diskChart B ⁻¹' base B :=
  fun p hp => (diskChart_mem_base_iff B p).2 hp

/-- **The characteristic map** `D × D → X` induces isomorphisms of the groups of the pairs
`(X, S)` and `(D × D, D × ∂D ∪ ∂D × D)`. -/
theorem bijective_relPull_diskChart [Nontrivial V] (i : ℕ) : Function.Bijective
    (relPull R (B := base B) (continuous_diskChart B) (diskChart_boundary B) i) := by
  have hc := (proj B).continuous.comp (continuous_diskChart B)
  have h := bijective_cohomologyMap_of_isClosedMap (Smith.fieldCoeff.{0, 0} R) i hc
    hc.isClosedMap (surjective_proj_diskChart B) (B := {∞})
    (Set.ext fun p => diskChart_mem_base_iff B p) (injOn_proj_diskChart B)
  refine (Function.Bijective.of_comp_iff _ (bijective_relPull_proj (R := R) B i)).1 ?_
  convert h using 1
  exact funext fun x => relPull_relPull _ _ _ (fun _ => rfl) _ _ _ x

/-- The restriction to the sphere `S^V`. -/
abbrev sphereRestrict (i : ℕ) :
    RelCohomology R (HopfSpace B) ∅ i →ₗ[R] RelCohomology R (OnePoint V) ∅ i :=
  relPull R (sphereIncl B).continuous (empty_subset _) i

/-- The homeomorphism of `S^V` with the sphere in `X`. -/
def baseHomeomorph : OnePoint V ≃ₜ base B :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
    (fun u => (⟨sphereIncl B u, rfl⟩ : base B))
    ⟨fun _ _ h => sphereIncl_injective B (congrArg Subtype.val h), fun x => by
      obtain ⟨u, hu⟩ := (proj_eq_infty_iff B x).1 x.2
      exact ⟨u, Subtype.ext hu⟩⟩) ((sphereIncl B).continuous.subtype_mk _)

theorem bijective_baseHomeomorph (i : ℕ) : Function.Bijective
    (relPull R (baseHomeomorph B).continuous (empty_subset _) i :
      RelCohomology R (base B) ∅ i →ₗ[R] RelCohomology R (OnePoint V) ∅ i) :=
  bijective_cohomologyMap_homeomorph (Smith.fieldCoeff.{0, 0} R) i (baseHomeomorph B)
    (A := ∅) (B := ∅) rfl

theorem sphereRestrict_eq (i : ℕ) (x : RelCohomology R (HopfSpace B) ∅ i) :
    sphereRestrict B i x = relPull R (baseHomeomorph B).continuous (empty_subset _) i
      ((cohomologyRestriction (base B) (Smith.fieldCoeff.{0, 0} R) i).hom x) :=
  (relPull_relPull (baseHomeomorph B).continuous continuous_subtype_val
    (sphereIncl B).continuous (fun _ => rfl) (B := (∅ : Set (base B))) (empty_subset _)
    (empty_subset _) (empty_subset _) x).symm

theorem sphereRestrict_eq_zero_iff (i : ℕ) (x : RelCohomology R (HopfSpace B) ∅ i) :
    sphereRestrict B i x = 0 ↔
      x ∈ LinearMap.range (relForget (R := R) (empty_subset (base B)) i) := by
  rw [sphereRestrict_eq, map_eq_zero_iff _ (bijective_baseHomeomorph B i).1,
    exact_closedPair₁ (base B) _ i (isClosed_base B) x, relForget_eq]
  rfl

theorem injective_sphereRestrict (hV : finrank ℝ V = n) {i : ℕ} (hi : i ≠ n + n) :
    Function.Injective (sphereRestrict (R := R) B i) :=
  (injective_iff_map_eq_zero _).2 fun x hx => by
    have := subsingleton_base (R := R) B hV hi
    obtain ⟨w, rfl⟩ := (sphereRestrict_eq_zero_iff B i x).1 hx
    rw [Subsingleton.elim w 0, map_zero]

theorem surjective_sphereRestrict (hV : finrank ℝ V = n) {i : ℕ} (hi : i + 1 ≠ n + n) :
    Function.Surjective (sphereRestrict (R := R) B i) := fun y => by
  obtain ⟨z, rfl⟩ := (bijective_baseHomeomorph B i).2 y
  have := subsingleton_base (R := R) B hV hi
  obtain ⟨x, rfl⟩ := (exact_closedPair₂ (base B) (Smith.fieldCoeff.{0, 0} R) i
    (isClosed_base B) z).1 (Subsingleton.elim _ _)
  exact ⟨x, sphereRestrict_eq B i x⟩

/-- `Ȟ²ⁿ(X, S) → Ȟ²ⁿ(X)` is bijective for `n ≥ 2`. -/
theorem bijective_relForget_base (hV : finrank ℝ V = n) (hn : 2 ≤ n) :
    Function.Bijective (relForget (R := R) (empty_subset (base B)) (n + n)) := by
  obtain ⟨m, hm⟩ : ∃ m, n + n = m + 1 := ⟨n + n - 1, by omega⟩
  have hs : ∀ i, i ≠ 0 → i ≠ n → Subsingleton (RelCohomology R (base B) ∅ i) := fun i h h' =>
    have := subsingleton_onePoint (R := R) hV h h'
    (bijective_baseHomeomorph B i).1.subsingleton
  rw [relForget_eq]
  refine ⟨?_, fun x => ?_⟩
  · rw [hm]
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨w, rfl⟩ := (exact_closedPair₃ (base B) (Smith.fieldCoeff.{0, 0} R) m
      (isClosed_base B) x).1 hx
    have := hs m (by omega) (by omega)
    rw [Subsingleton.elim w 0, map_zero]
  · have := hs (n + n) (by omega) (by omega)
    exact (exact_closedPair₁ (base B) _ (n + n) (isClosed_base B) x).1 (Subsingleton.elim _ _)

theorem sphereRestrict_one : sphereRestrict B 0 (one PUnit.{1} (HopfSpace B) R) =
    one PUnit.{1} (OnePoint V) R := groupMap_one (sphereIncl B).continuous

/-! ### The hemispheres -/

/-- The hemispheres are disks. -/
def halfSphereHomeomorph {ε : ℝ} (hε : ε * ε = 1) : halfSphere B ε ≃ₜ UnitDisk V where
  toFun x := ⟨x.1.1.2.fst, mem_closedBall_zero_iff.2 (norm_le_one_of_sq (by
    have := norm_sq_of_mem_base x.2.1
    nlinarith [sq_nonneg x.1.1.2.snd]))⟩
  invFun v := ⟨⟨(∞, WithLp.toLp 2 (v.1, ε * √(1 - ‖v.1‖ ^ 2))), Or.inr ⟨rfl, by
      have hs : 0 ≤ 1 - ‖v.1‖ ^ 2 := by
        nlinarith [norm_le_one_of_unitDisk v, norm_nonneg v.1]
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2]
      change ‖v.1‖ ^ 2 + ‖ε * √(1 - ‖v.1‖ ^ 2)‖ ^ 2 = 1 ^ 2
      rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hs, sq ε, hε]
      ring⟩⟩, rfl, by
      change 0 ≤ ε * (ε * √(1 - ‖v.1‖ ^ 2))
      rw [← mul_assoc, hε, one_mul]
      exact Real.sqrt_nonneg _⟩
  left_inv x := by
    have h1 := norm_sq_of_mem_base x.2.1
    have h2 : 0 ≤ ε * x.1.1.2.snd := x.2.2
    have h3 : √(1 - ‖x.1.1.2.fst‖ ^ 2) = ε * x.1.1.2.snd := by
      rw [← Real.sqrt_sq h2, mul_pow, sq ε, hε]
      congr 1
      linarith
    refine Subtype.ext (HopfSpace.ext x.2.1.symm (congrArg (WithLp.toLp 2) (Prod.ext rfl ?_)))
    change ε * √(1 - ‖x.1.1.2.fst‖ ^ 2) = x.1.1.2.snd
    rw [h3, ← mul_assoc, hε, one_mul]
  right_inv v := rfl
  continuous_toFun := by
    have h := (continuous_snd' (B := B)).comp (continuous_subtype_val (p := (· ∈ halfSphere B ε)))
    exact Continuous.subtype_mk (by fun_prop) _
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    fun_prop

theorem subsingleton_halfSphere {ε : ℝ} (hε : ε * ε = 1) {i : ℕ} (hi : i ≠ 0) :
    Subsingleton (RelCohomology R (halfSphere B ε) ∅ i) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  have : ContractibleSpace (UnitDisk V) :=
    (convex_closedBall (0 : V) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have := (halfSphereHomeomorph B hε).contractibleSpace
  have : CompactSpace (halfSphere B ε) :=
    isCompact_iff_compactSpace.1 (isClosed_halfSphere B ε).isCompact
  exact subsingleton_cohomology_of_contractibleSpace _ j

/-- Classes of positive degree lift to the cohomology relative to a hemisphere. -/
theorem exists_relForget_halfSphere {ε : ℝ} (hε : ε * ε = 1) {i : ℕ} (hi : i ≠ 0)
    (x : RelCohomology R (HopfSpace B) ∅ i) : ∃ x' : RelCohomology R (HopfSpace B)
      (halfSphere B ε) i, relForget (empty_subset _) i x' = x := by
  have := subsingleton_halfSphere (R := R) B hε hi
  obtain ⟨x', hx⟩ := (exact_closedPair₁ (halfSphere B ε) _ i (isClosed_halfSphere B ε) x).1
    (Subsingleton.elim _ _)
  exact ⟨x', by rw [relForget_eq]; exact hx⟩

variable {B} in
/-- Let `g : S^V → X` take the complement of the open unit disk to a hemisphere. If a class of
`(X, D_ε)` restricts to a generator of `Ȟⁿ(S^V)`, then it restricts to a generator of
`Ȟⁿ(D, ∂D)`. -/
theorem isModuleGenerator_disk {g : OnePoint V → HopfSpace B} (hg : Continuous g) {ε : ℝ}
    (hg' : onePointBallCompl (0 : V) 1 ⊆ g ⁻¹' halfSphere B ε) {i : ℕ} (hi : i ≠ 0)
    {f : UnitDisk V → HopfSpace B} (hf : Continuous f)
    (hfg : ∀ b : UnitDisk V, g ((b : V) : OnePoint V) = f b)
    (hf' : unitDiskBoundary V ⊆ f ⁻¹' halfSphere B ε)
    {x : RelCohomology R (HopfSpace B) (halfSphere B ε) i}
    (hx : IsModuleGenerator R (relPull R hg (empty_subset _) i
      (relForget (empty_subset _) i x) : RelCohomology R (OnePoint V) ∅ i)) :
    IsModuleGenerator R (relPull R hf hf' i x) := by
  have h1 : (relPull R hg (empty_subset _) i (relForget (empty_subset _) i x) :
      RelCohomology R (OnePoint V) ∅ i) = relForget (empty_subset _) i (relPull R hg hg' i x) :=
    (relPull_relPull hg continuous_id hg (fun _ => rfl) (B := ∅) (empty_subset _)
      (empty_subset _) (empty_subset _) x).trans (relPull_relPull continuous_id hg hg
        (fun _ => rfl) (empty_subset _) hg' (empty_subset _) x).symm
  rw [h1] at hx
  have h2 := (hx.of_map (bijective_relForget_ballCompl hi)).map (bijective_relPull_coe i)
  have h3 := relPull_relPull (OnePoint.continuous_coe.comp continuous_subtype_val :
    Continuous fun b : UnitDisk V => ((b : V) : OnePoint V)) hg hf hfg coe_boundary_subset hg' hf' x
  exact h3 ▸ h2

/-- **The reflection** `(v, t) ↦ (v, -t)` of the sphere `S^V ≅ S(V ⊕ ℝ)`. -/
def poleReflection : OnePoint V ≃ₜ OnePoint V :=
  ((poleHomeomorph V).trans
    { toFun := fun x => ⟨WithLp.toLp 2 (x.1.fst, -x.1.snd), mem_sphere_zero_iff_norm.2 (by
        have h := mem_sphere_zero_iff_norm.1 x.2
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2] at h ⊢
        change ‖x.1.fst‖ ^ 2 + ‖-x.1.snd‖ ^ 2 = 1 ^ 2
        rwa [norm_neg])⟩
      invFun := fun x => ⟨WithLp.toLp 2 (x.1.fst, -x.1.snd), mem_sphere_zero_iff_norm.2 (by
        have h := mem_sphere_zero_iff_norm.1 x.2
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2] at h ⊢
        change ‖x.1.fst‖ ^ 2 + ‖-x.1.snd‖ ^ 2 = 1 ^ 2
        rwa [norm_neg])⟩
      left_inv := fun x => Subtype.ext (congrArg (WithLp.toLp 2) (Prod.ext rfl (neg_neg _)))
      right_inv := fun x => Subtype.ext (congrArg (WithLp.toLp 2) (Prod.ext rfl (neg_neg _)))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }).trans (poleHomeomorph V).symm

theorem poleFun_poleReflection (u : OnePoint V) : poleFun (poleReflection u) =
    WithLp.toLp 2 ((poleFun u).fst, -(poleFun u).snd) :=
  congrArg Subtype.val ((poleHomeomorph V).apply_symm_apply _)

omit [FiniteDimensional ℝ V] in
theorem snd_poleFun_nonneg {u : OnePoint V} (hu : u ∈ onePointBallCompl (0 : V) 1) :
    0 ≤ (poleFun u).snd := by
  induction u using OnePoint.rec with
  | infty => exact zero_le_one
  | coe c =>
    have h := coe_mem_onePointBallCompl.1 hu
    rw [sub_zero] at h
    change 0 ≤ (‖c‖ ^ 2 - 1) / (‖c‖ ^ 2 + 1)
    exact div_nonneg (by nlinarith) (by positivity)

theorem sphereIncl_ballCompl :
    onePointBallCompl (0 : V) 1 ⊆ sphereIncl B ⁻¹' halfSphere B 1 := fun u hu =>
  ⟨rfl, by
    rw [one_mul]
    exact snd_poleFun_nonneg hu⟩

theorem sphereIncl_poleReflection_ballCompl : onePointBallCompl (0 : V) 1 ⊆
    (fun u => sphereIncl B (poleReflection u)) ⁻¹' halfSphere B (-1) := fun u hu =>
  ⟨rfl, by
    change 0 ≤ -1 * (poleFun (poleReflection u)).snd
    rw [poleFun_poleReflection]
    change 0 ≤ -1 * -(poleFun u).snd
    have := snd_poleFun_nonneg hu
    linarith⟩

/-- On `{s} × D` the characteristic map is `b ↦ B(s, b)`, followed by `D ⊆ S^V → X`. -/
theorem diskChart_left {s : V} (hs : ‖s‖ = 1) (b : UnitDisk V) :
    diskChart B (⟨s, mem_closedBall_zero_iff.2 hs.le⟩, b) =
      sphereIncl B ((B.diskLeft hs b : V) : OnePoint V) := by
  have h : (⟨s, mem_closedBall_zero_iff.2 hs.le⟩, b) ∈ (Prod.snd ⁻¹' unitDiskBoundary V ∪
      Prod.fst ⁻¹' unitDiskBoundary V : Set (UnitDisk V × UnitDisk V)) := Or.inr hs
  refine HopfSpace.ext ((diskChart_mem_base_iff B _).2 h) ?_
  change B.homValue s b (1 - max ‖s‖ ‖(b : V)‖) = poleFun ((B.toFun (s, b) : V) : OnePoint V)
  rw [hs, max_eq_left (norm_le_one_of_unitDisk b), sub_self, poleFun_coe, B.norm_map', hs, one_mul,
    BiradialMap.homValue, hs]
  refine congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_)
  · change (1 ^ 2 + ‖(b : V)‖ ^ 2 + 0 ^ 2)⁻¹ • (2 : ℝ) • B.toFun (s, b) = _
    rw [smul_smul]
    congr 1
    ring
  · change (1 ^ 2 + ‖(b : V)‖ ^ 2 + 0 ^ 2)⁻¹ * (‖(b : V)‖ ^ 2 - ‖s‖ ^ 2) = _
    rw [hs]
    ring

/-- On `D × {s}` the characteristic map is `a ↦ B(a, s)`, followed by `D ⊆ S^V → S^V → X` with the
reflection of `S^V`. -/
theorem diskChart_right {s : V} (hs : ‖s‖ = 1) (a : UnitDisk V) :
    diskChart B (a, ⟨s, mem_closedBall_zero_iff.2 hs.le⟩) =
      sphereIncl B (poleReflection ((B.diskRight hs a : V) : OnePoint V)) := by
  have h : (a, ⟨s, mem_closedBall_zero_iff.2 hs.le⟩) ∈ (Prod.snd ⁻¹' unitDiskBoundary V ∪
      Prod.fst ⁻¹' unitDiskBoundary V : Set (UnitDisk V × UnitDisk V)) := Or.inl hs
  refine HopfSpace.ext ((diskChart_mem_base_iff B _).2 h) ?_
  change B.homValue a s (1 - max ‖(a : V)‖ ‖s‖) =
    poleFun (poleReflection ((B.toFun (a, s) : V) : OnePoint V))
  rw [hs, max_eq_right (norm_le_one_of_unitDisk a), sub_self, poleFun_poleReflection, poleFun_coe,
    B.norm_map', hs, mul_one, BiradialMap.homValue, hs]
  refine congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_)
  · change (‖(a : V)‖ ^ 2 + 1 ^ 2 + 0 ^ 2)⁻¹ • (2 : ℝ) • B.toFun (a, s) =
      (2 / (‖(a : V)‖ ^ 2 + 1)) • B.toFun (a, s)
    rw [smul_smul]
    congr 1
    ring
  · change (‖(a : V)‖ ^ 2 + 1 ^ 2 + 0 ^ 2)⁻¹ * (‖s‖ ^ 2 - ‖(a : V)‖ ^ 2) =
      -((‖(a : V)‖ ^ 2 - 1) / (‖(a : V)‖ ^ 2 + 1))
    rw [hs]
    ring

/-! ### Classes of `D × (D, ∂D)` -/

/-- A class of `D × (D, ∂D)` is the pullback of its restriction to `{s} × (D, ∂D)`. -/
theorem eq_relPull_snd {i : ℕ} (s : UnitDisk V)
    (w : RelCohomology R (UnitDisk V × UnitDisk V) (Prod.snd ⁻¹' unitDiskBoundary V) i) :
    w = relPull R continuous_snd subset_rfl i
      (relPull R (A := unitDiskBoundary V) (B := Prod.snd ⁻¹' unitDiskBoundary V)
        (continuous_const.prodMk continuous_id :
        Continuous fun b : UnitDisk V => (s, b)) (fun _ h => h) i w) := by
  refine Eq.trans ?_ (relPull_relPull (h := fun p : UnitDisk V × UnitDisk V => (s, p.2))
    (B := unitDiskBoundary V) (C := Prod.snd ⁻¹' unitDiskBoundary V)
    continuous_snd _ (by fun_prop) (fun _ => rfl) subset_rfl _ (fun _ h => h) w).symm
  refine Eq.trans (relPull_eq_self continuous_id (fun _ => rfl) (fun _ h => h) w).symm ?_
  have hc : ∀ (t : I) (a : UnitDisk V), (1 - (t : ℝ)) • (a : V) + (t : ℝ) • (s : V) ∈
      closedBall (0 : V) 1 := fun t a =>
    (convex_closedBall (0 : V) 1) a.2 s.2 (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _)
  refine relPull_eq_of_homotopy continuous_id (by fun_prop)
    (fun q : I × (UnitDisk V × UnitDisk V) => (⟨_, hc q.1 q.2.1⟩, q.2.2))
    (Continuous.prodMk (Continuous.subtype_mk (by fun_prop) _) (by fun_prop)) (fun q => ?_)
    (fun q => ?_) (fun _ _ h => h) _ _ w
  · exact Prod.ext (Subtype.ext (by simp)) rfl
  · exact Prod.ext (Subtype.ext (by simp)) rfl

/-- A class of `(D, ∂D) × D` is the pullback of its restriction to `(D, ∂D) × {s}`. -/
theorem eq_relPull_fst {i : ℕ} (s : UnitDisk V)
    (w : RelCohomology R (UnitDisk V × UnitDisk V) (Prod.fst ⁻¹' unitDiskBoundary V) i) :
    w = relPull R continuous_fst subset_rfl i
      (relPull R (A := unitDiskBoundary V) (B := Prod.fst ⁻¹' unitDiskBoundary V)
        (continuous_id.prodMk continuous_const :
        Continuous fun a : UnitDisk V => (a, s)) (fun _ h => h) i w) := by
  refine Eq.trans ?_ (relPull_relPull (h := fun p : UnitDisk V × UnitDisk V => (p.1, s))
    (B := unitDiskBoundary V) (C := Prod.fst ⁻¹' unitDiskBoundary V)
    continuous_fst _ (by fun_prop) (fun _ => rfl) subset_rfl _ (fun _ h => h) w).symm
  refine Eq.trans (relPull_eq_self continuous_id (fun _ => rfl) (fun _ h => h) w).symm ?_
  have hc : ∀ (t : I) (a : UnitDisk V), (1 - (t : ℝ)) • (a : V) + (t : ℝ) • (s : V) ∈
      closedBall (0 : V) 1 := fun t a =>
    (convex_closedBall (0 : V) 1) a.2 s.2 (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _)
  refine relPull_eq_of_homotopy continuous_id (by fun_prop)
    (fun q : I × (UnitDisk V × UnitDisk V) => (q.2.1, ⟨_, hc q.1 q.2.2⟩))
    (Continuous.prodMk (by fun_prop) (Continuous.subtype_mk (by fun_prop) _)) (fun q => ?_)
    (fun q => ?_) (fun _ _ h => h) _ _ w
  · exact Prod.ext rfl (Subtype.ext (by simp))
  · exact Prod.ext rfl (Subtype.ext (by simp))

/-! ### The ring -/

/-- **The cohomology ring of the mapping cone of the Hopf construction.** Let `dim V = n ≥ 2` and
let `b ↦ B(s, b)` and `a ↦ B(a, s')`, `|s| = |s'| = 1`, act on `Ȟⁿ(D, ∂D; R)` as the multiplication
by `d₁` and `d₂`. Then `Ȟ^*(X; R)` is free with a basis `1, x, y` in the degrees `0, n, 2n`, and
`x² = d₁ d₂ y`. -/
theorem hasHopfRing (hV : finrank ℝ V = n) (hn : 2 ≤ n) {s s' : V} (hs : ‖s‖ = 1)
    (hs' : ‖s'‖ = 1) {d₁ d₂ : R}
    (h₁ : ∀ e : RelCohomology R (UnitDisk V) (unitDiskBoundary V) n,
      relPull R (B.continuous_diskLeft hs) (B.diskLeft_boundary hs) n e = d₁ • e)
    (h₂ : ∀ e : RelCohomology R (UnitDisk V) (unitDiskBoundary V) n,
      relPull R (B.continuous_diskRight hs') (B.diskRight_boundary hs') n e = d₂ • e) :
    HasHopfRing R (HopfSpace B) n (d₁ * d₂) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hn0 : n ≠ 0 := by omega
  have b0 : Function.Bijective (sphereRestrict (R := R) B 0) :=
    ⟨injective_sphereRestrict B hV (by omega), surjective_sphereRestrict B hV (by omega)⟩
  have bn : Function.Bijective (sphereRestrict (R := R) B n) :=
    ⟨injective_sphereRestrict B hV (by omega), surjective_sphereRestrict B hV (by omega)⟩
  refine ⟨.of_map b0 (by
      rw [sphereRestrict_one]
      exact isModuleGenerator_one_onePoint hV hn0), fun i h0 h1 h2 => ?_, ?_⟩
  · have := subsingleton_onePoint (R := R) hV h0 h1
    exact (injective_sphereRestrict (R := R) B hV h2).subsingleton
  -- the class `x` and its lifts
  obtain ⟨g, hg⟩ := exists_isModuleGenerator_onePoint (R := R) hV hn0
  obtain ⟨x, hx⟩ := bn.2 g
  have hxg : IsModuleGenerator R x := .of_map bn (hx ▸ hg)
  obtain ⟨x₁, hx₁⟩ := exists_relForget_halfSphere B (one_mul (1 : ℝ)) hn0 x
  obtain ⟨x₂, hx₂⟩ := exists_relForget_halfSphere B (neg_mul_neg (1 : ℝ) 1 |>.trans (one_mul 1))
    hn0 x
  have hq := bijective_relPull_diskChart (R := R) B (n + n)
  -- the restrictions to the disks
  let σ₁ : UnitDisk V → HopfSpace B := fun b => sphereIncl B ((b : V) : OnePoint V)
  let σ₂ : UnitDisk V → HopfSpace B := fun b => sphereIncl B (poleReflection ((b : V) : OnePoint V))
  have c₁ : Continuous σ₁ := by fun_prop
  have c₂ : Continuous σ₂ := by fun_prop
  have hσ₁ : unitDiskBoundary V ⊆ σ₁ ⁻¹' halfSphere B 1 := fun b hb =>
    sphereIncl_ballCompl B (coe_boundary_subset hb)
  have hσ₂ : unitDiskBoundary V ⊆ σ₂ ⁻¹' halfSphere B (-1) := fun b hb =>
    sphereIncl_poleReflection_ballCompl B (coe_boundary_subset hb)
  have he₁ : IsModuleGenerator R (relPull R c₁ hσ₁ n x₁) :=
    isModuleGenerator_disk (sphereIncl B).continuous (sphereIncl_ballCompl B) hn0 c₁
      (fun _ => rfl) hσ₁ (by rw [hx₁]; exact hx ▸ hg)
  have he₂ : IsModuleGenerator R (relPull R c₂ hσ₂ n x₂) := by
    refine isModuleGenerator_disk ((sphereIncl B).continuous.comp poleReflection.continuous)
      (sphereIncl_poleReflection_ballCompl B) hn0 c₂ (fun _ => rfl) hσ₂ ?_
    rw [hx₂]
    have h := (hx ▸ hg : IsModuleGenerator R (sphereRestrict B n x)).map
      (bijective_cohomologyMap_homeomorph (Smith.fieldCoeff.{0, 0} R) n
        (poleReflection (V := V)) (A := ∅) (B := ∅) rfl)
    have h' := relPull_relPull (poleReflection (V := V)).continuous (sphereIncl B).continuous
      ((sphereIncl B).continuous.comp poleReflection.continuous) (fun _ => rfl)
      (A := ∅) (B := ∅) (C := ∅) (empty_subset _) (empty_subset _) (empty_subset _) x
    exact h' ▸ h
  have hw₁ : relPull R (continuous_diskChart B) (diskChart_upper B) n x₁ =
      d₁ • relPull R continuous_snd subset_rfl n (relPull R c₁ hσ₁ n x₁) := by
    rw [← map_smul, ← h₁, relPull_relPull (B.continuous_diskLeft hs) c₁ (c₁.comp
      (B.continuous_diskLeft hs)) (fun _ => rfl) (B.diskLeft_boundary hs) hσ₁
      ((B.diskLeft_boundary hs).trans (preimage_mono hσ₁)),
      eq_relPull_snd ⟨s, mem_closedBall_zero_iff.2 hs.le⟩ (relPull R _ _ n x₁)]
    congr 1
    exact relPull_relPull _ _ _ (fun b => diskChart_left B hs b) _ _ _ x₁
  have hw₂ : relPull R (continuous_diskChart B) (diskChart_lower B) n x₂ =
      d₂ • relPull R continuous_fst subset_rfl n (relPull R c₂ hσ₂ n x₂) := by
    rw [← map_smul, ← h₂, relPull_relPull (B.continuous_diskRight hs') c₂ (c₂.comp
      (B.continuous_diskRight hs')) (fun _ => rfl) (B.diskRight_boundary hs') hσ₂
      ((B.diskRight_boundary hs').trans (preimage_mono hσ₂)),
      eq_relPull_fst ⟨s', mem_closedBall_zero_iff.2 hs'.le⟩ (relPull R _ _ n x₂)]
    congr 1
    exact relPull_relPull _ _ _ (fun b => diskChart_right B hs' b) _ _ _ x₂
  -- the class `y`
  obtain ⟨y', hy'⟩ := hq.2 (relProd (R := R)
      (subset_rfl : (Prod.snd ⁻¹' unitDiskBoundary V ∪ Prod.fst ⁻¹' unitDiskBoundary V :
        Set (UnitDisk V × UnitDisk V)) ⊆ _) (rfl : n + n = n + n)
      (relPull R continuous_snd subset_rfl n (relPull R c₁ hσ₁ n x₁))
      (relPull R continuous_fst subset_rfl n (relPull R c₂ hσ₂ n x₂)))
  have hy : IsModuleGenerator R y' := .of_map hq (hy' ▸ isModuleGenerator_diskCross hV rfl he₁ he₂)
  refine ⟨x, relForget (empty_subset _) (n + n) y', hxg, hy.map (bijective_relForget_base B hV hn),
    ?_⟩
  have h3 : relProd (R := R) (halfSphere_union B).ge (rfl : n + n = n + n) x₁ x₂ =
      (d₁ * d₂) • y' := by
    refine hq.1 ?_
    rw [relPull_relProd (continuous_diskChart B) (halfSphere_union B).ge subset_rfl
      (diskChart_upper B) (diskChart_lower B), hw₁, hw₂, map_smul, map_smul, LinearMap.smul_apply,
      smul_smul, map_smul, hy', mul_comm]
  rw [← map_smul, ← h3, relPull_relProd continuous_id (halfSphere_union B).ge (empty_subset _)
    (empty_subset _) (empty_subset _)]
  exact (congrArg₂ (fun a b => ringCup rfl a b) hx₁ hx₂).symm

/-- **The mapping cone of the Hopf construction as a cohomology projective plane**: if the maps
`b ↦ B(s, b)` and `a ↦ B(a, s')`, `|s| = |s'| = 1`, of the unit disk of `V`, `dim V = n ≥ 2`, act
bijectively on `Ȟⁿ(D, ∂D; R)`, then `X ∼_R P²(n)`. -/
theorem isCohomologyProjectiveSpace (hV : finrank ℝ V = n) (hn : 2 ≤ n) {s s' : V}
    (hs : ‖s‖ = 1) (hs' : ‖s'‖ = 1)
    (h₁ : Function.Bijective
      (relPull R (B.continuous_diskLeft hs) (B.diskLeft_boundary hs) n))
    (h₂ : Function.Bijective
      (relPull R (B.continuous_diskRight hs') (B.diskRight_boundary hs') n)) :
    IsCohomologyProjectiveSpace R (HopfSpace B) 2 n := by
  obtain ⟨e, he⟩ := exists_isModuleGenerator ((unitDiskTopEquiv (Smith.fieldCoeff.{0, 0} R) n V
    hV).trans ULift.moduleEquiv)
  have key : ∀ f : RelCohomology R (UnitDisk V) (unitDiskBoundary V) n →ₗ[R]
      RelCohomology R (UnitDisk V) (unitDiskBoundary V) n, Function.Bijective f →
        ∃ d : Rˣ, ∀ e, f e = (d : R) • e := fun f hf => by
    obtain ⟨d, hd⟩ := he.exists_unit (he.map hf)
    refine ⟨d, fun e' => ?_⟩
    obtain ⟨r, rfl⟩ := he.exists_eq e'
    rw [map_smul, hd, smul_comm]
  obtain ⟨d₁, hd₁⟩ := key _ h₁
  obtain ⟨d₂, hd₂⟩ := key _ h₂
  exact (hasHopfRing B hV hn hs hs' hd₁ hd₂).isCohomologyProjectiveSpace
    (d₁.isUnit.mul d₂.isUnit) (by omega)

end HopfSpace

end TopComb.KTheory
