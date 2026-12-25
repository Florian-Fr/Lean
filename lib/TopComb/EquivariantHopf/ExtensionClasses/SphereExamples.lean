module

public import TopComb.EquivariantHopf.ExtensionClasses.Classification
public import TopComb.EquivariantHomotopy.SphereDegreesLie.UnitSphereComplex
public import TopComb.LensSpace.MapDegree
public import TopComb.EquivariantHomotopy.HomotopyRepDegree.CohomologyDegree
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Maps of spheres invariant under the antipodal map or under a reflection

Let `τ` be an involution of a sphere `S`, and let `V` be a space with trivial action. The
equivariant maps `S → V` for the group of order two are the maps `f` with `f ∘ τ = f`, and the
element `ω` acts on cohomology by `ω · u = u + τ^* u`. The following examples explain the form of
Corollary 5.2 and of condition (5.25) in A. Kushkuley and Z. Balanov, *Geometric Methods in Degree
Theory for Equivariant Maps*, Lecture Notes in Math. 1632, Springer, 1996, pp. 105–106.

* `TopComb.card_antipodal_invariantMapClasses`: let `n ≥ 2` be even and let `V` be
  `(n - 1)`-connected with `πₙ V ≅ ℤ`. There are exactly two homotopy classes of even maps
  `Sⁿ → V`, that is, of maps `ℝPⁿ → V`. On the other hand, `ω · Hⁿ(Sⁿ; ℤ) = 0`
  (`TopComb.add_integralPullback_antipodal`), and all even maps induce zero on `Hⁿ`
  (`TopComb.integralPullback_eq_zero_of_antipodal_invariant`). Here the map
  `𝔥ⁿ_W(Sⁿ, ∅; Hₙ V) → Hⁿ(Sⁿ, ∅; ℤ)` is not injective, although `j^*` is injective.
* `TopComb.subsingleton_reflection_invariantMapClasses`: for a reflection `r` of a sphere, all maps
  `f : S → V` into a path connected space with `f ∘ r = f` are homotopic through such maps.
* `TopComb.exists_add_pairPullback_reflection_ne_zero`: for a reflection `r` of `Sⁿ`, `n ≥ 2`, with
  the fixed point set `B`, there is a class `u ∈ Hⁿ(Sⁿ, B; ℤ)` with `ω · u ≠ 0` and
  `j^*(ω · u) = 0`. So the classification of maps by their classes in `Hⁿ(Sⁿ; ℤ)` holds, while the
  kernel of `j^*` meets `ω · Hⁿ(Sⁿ, B; ℤ)` in more than `0`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Set Metric Module unitInterval

namespace TopComb

open Fundamental RelGCWComplex

/-! ### Invariant maps -/

section InvariantMaps

variable {U : Type} [TopologicalSpace U] (τ : U → U) (V : Type) [TopologicalSpace V]

/-- Homotopy through maps `f` with `f ∘ τ = f`, on the set of these maps. -/
def invariantMapSetoid : Setoid {f : C(U, V) // ∀ x, f (τ x) = f x} where
  r f g := ∃ F : f.1.Homotopy g.1, ∀ t x, F (t, τ x) = F (t, x)
  iseqv := by
    refine ⟨fun f ↦ ⟨.refl f.1, fun _ x ↦ f.2 x⟩, fun ⟨F, hF⟩ ↦ ⟨F.symm, fun t x ↦ ?_⟩,
      fun ⟨F, hF⟩ ⟨F', hF'⟩ ↦ ⟨F.trans F', fun t x ↦ ?_⟩⟩
    · rw [ContinuousMap.Homotopy.symm_apply, ContinuousMap.Homotopy.symm_apply, hF]
    · rw [ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.trans_apply]
      split_ifs
      · exact hF _ _
      · exact hF' _ _

/-- The homotopy classes of the maps `f : U → V` with `f ∘ τ = f`, through such maps. -/
abbrev InvariantMapClasses : Type := Quotient (invariantMapSetoid τ V)

end InvariantMaps

/-- A sphere of dimension `n + 2` as a target of the obstruction theory. -/
theorem cyclicTarget_sphere {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (hE : finrank ℝ E = n + 3) :
    CyclicTarget (sphere (0 : E) 1) (n + 1) :=
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have : Nonempty (sphere (0 : E) 1) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  .of_homotopy (fun _ hk x ↦ subsingleton_homotopyGroup_sphere_of_lt hE
      (Nat.lt_succ_iff.1 (by simpa using hk)) x)
    (nonempty_sphere_homotopyGroup_mulEquiv hE)

/-! ### The antipodal map -/

section Antipodal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ}

theorem integralPullback_antipodal (hE : finrank ℝ E = k + 3) (hk : Even k)
    (u : integralCohomology (sphere (0 : E) 1) (k + 2)) :
    integralPullback (ContinuousMap.sphereAntipodal E) (k + 2) u = -u := by
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have h : Odd (k + 3) := hk.add_odd (by decide)
  rw [integralPullback_eq_sphereDegree_smul hE, ContinuousMap.sphereDegree_sphereAntipodal, hE,
    h.neg_one_pow, neg_one_zsmul]

/-- For the antipodal action on a sphere of even dimension `n ≥ 2` and an action on the target that
preserves the orientation, `ω · u = u + (-1)^* u = 0` for all `u ∈ Hⁿ(Sⁿ; ℤ)`. -/
theorem add_integralPullback_antipodal (hE : finrank ℝ E = k + 3) (hk : Even k)
    (u : integralCohomology (sphere (0 : E) 1) (k + 2)) :
    u + integralPullback (ContinuousMap.sphereAntipodal E) (k + 2) u = 0 := by
  rw [integralPullback_antipodal hE hk, add_neg_cancel]

variable {V : Type} [TopologicalSpace V]

/-- An even map `f : Sⁿ → V`, `n ≥ 2` even, induces zero on `Hⁿ`. -/
theorem integralPullback_eq_zero_of_antipodal_invariant (hE : finrank ℝ E = k + 3) (hk : Even k)
    {f : C(sphere (0 : E) 1, V)} (hf : ∀ x, f (-x) = f x) (v : integralCohomology V (k + 2)) :
    integralPullback f (k + 2) v = 0 := by
  have h1 : f.comp (ContinuousMap.sphereAntipodal E) = f := ContinuousMap.ext fun x ↦
    (congrArg f (ContinuousMap.sphereAntipodal_apply x)).trans (hf x)
  have h2 := add_integralPullback_antipodal hE hk (integralPullback f (k + 2) v)
  rw [← integralPullback_comp, h1, ← two_zsmul] at h2
  obtain ⟨o⟩ := nonempty_sphere_cohomologyOrientation hE
  refine o.map_eq_zero_iff.1 ?_
  have h3 := congrArg o h2
  rw [map_zsmul, map_zero, smul_eq_mul] at h3
  omega

variable (E) in
/-- The action of the group `{1, -1}` on the unit sphere. -/
@[reducible] def signAction : MulAction ℤˣ (sphere (0 : E) 1) where
  smul e x := ⟨((e : ℤˣ) : ℤ) • (x : E), by
    rcases Int.units_eq_one_or e with rfl | rfl <;> simp⟩
  one_smul x := Subtype.ext (one_zsmul (x : E))
  mul_smul e e' x := Subtype.ext (by
    change ((e * e' : ℤˣ) : ℤ) • (x : E) = (e : ℤ) • (e' : ℤ) • (x : E)
    rw [Units.val_mul, mul_smul])

/-- **The antipodal example.** Let `n = k + 2 ≥ 2` be even and let `V` be an `(n - 1)`-connected
space with `πₙ V ≅ ℤ`, for example `V = Sⁿ`. There are exactly two homotopy classes of maps
`f : Sⁿ → V` with `f(-x) = f(x)`, through such maps. -/
theorem card_antipodal_invariantMapClasses (hE : finrank ℝ E = k + 3) (hk : Even k)
    [Nonempty V] (T : CyclicTarget V (k + 1)) (o : CohomologyOrientation V (k + 2)) :
    Nat.card (InvariantMapClasses (fun x : sphere (0 : E) 1 ↦ -x) V) = 2 := by
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let _ := signAction E
  let _ := identityMulAction ℤˣ V
  have hneg (x : sphere (0 : E) 1) : (-1 : ℤˣ) • x = -x :=
    Subtype.ext (neg_one_zsmul (x : E))
  have : ContinuousSMul ℤˣ V := ⟨continuous_snd⟩
  have : ContinuousConstSMul ℤˣ (sphere (0 : E) 1) := ⟨fun e ↦ by
    rcases Int.units_eq_one_or e with rfl | rfl
    · simpa only [one_smul] using continuous_id'
    · simpa only [hneg] using continuous_neg⟩
  have : ContinuousSMul ℤˣ (sphere (0 : E) 1) :=
    continuousSMul_of_discreteTopology ℤˣ _
  have hfree (x : sphere (0 : E) 1) (_ : x ∉ (∅ : Set (sphere (0 : E) 1))) :
      MulAction.stabilizer ℤˣ x = ⊥ := by
    refine (Subgroup.eq_bot_iff_forall _).2 fun e he ↦ ?_
    rcases Int.units_eq_one_or e with rfl | rfl
    · rfl
    · rw [MulAction.mem_stabilizer_iff, hneg] at he
      exact absurd he.symm (ne_neg_of_mem_unit_sphere ℝ x)
  obtain ⟨K, hdim, -⟩ := UnitSphere.exists_relGCWComplex (G := ℤˣ) (ι := Empty) (E := E)
    (X := sphere (0 : E) 1) (D := ∅)
    (fun e v ↦ by rcases Int.units_eq_one_or e with rfl | rfl <;> simp) (Homeomorph.refl _)
    (fun _ _ ↦ rfl) (fun i ↦ i.elim) isClosed_empty (fun _ _ h ↦ h) (fun _ _ _ h ↦ h)
  rw [hE] at hdim
  have hε (w : ℤˣ) : orientationSign (G := ℤˣ) o w = 1 := by
    refine Units.ext ((orientationSign_apply o w).trans ?_)
    rw [show translation V w = ContinuousMap.id V from rfl, mapDegree_id, Units.val_one]
  obtain ⟨v⟩ := ‹Nonempty V›
  let f : C((∅ : Set (sphere (0 : E) 1)), V) := .const _ v
  obtain ⟨Ψ, hs, -, hΨ, -⟩ := K.exists_coinvariants_classification (f := f)
    (f₁ := ContinuousMap.const _ v) hdim T o hfree (fun _ _ ↦ rfl) (fun _ ↦ rfl)
  -- the classes of equivariant extensions of the empty map are the classes of even maps
  let e : EquivariantExtensionClasses (U := sphere (0 : E) 1) ℤˣ f ≃
      InvariantMapClasses (fun x : sphere (0 : E) 1 ↦ -x) V :=
    Quotient.congr
      { toFun := fun g ↦ ⟨g.1, fun x ↦ (congrArg g.1 (hneg x)).symm.trans (g.2.1 (-1) x)⟩
        invFun := fun g ↦ ⟨g.1, fun w x ↦ by
          rcases Int.units_eq_one_or w with rfl | rfl
          · exact congrArg g.1 (one_smul _ x)
          · exact (congrArg g.1 (hneg x)).trans (g.2 x), fun b ↦ b.2.elim⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } (by
      intro g g'
      constructor
      · rintro ⟨F, hF, -⟩
        exact ⟨F, fun t x ↦ (congrArg (fun y ↦ F (t, y)) (hneg x)).symm.trans
          (hF (-1) t x)⟩
      · rintro ⟨F, hF⟩
        refine ⟨F, fun w t x ↦ ?_, fun t x hx ↦ hx.elim⟩
        rcases Int.units_eq_one_or w with rfl | rfl
        · exact congrArg (fun y ↦ F (t, y)) (one_smul _ x)
        · exact (congrArg (fun y ↦ F (t, y)) (hneg x)).trans (hF t x))
  rw [← Nat.card_congr e]
  -- `Hⁿ(Sⁿ, ∅; ℤ) ≅ ℤ`
  obtain ⟨o'⟩ := nonempty_sphere_cohomologyOrientation hE
  have hj : Function.Bijective (pairToSpace (∅ : Set (sphere (0 : E) 1)) (k + 2)) := by
    have : IsEmpty (TopPair.ofSubset (X := TopCat.of (sphere (0 : E) 1)) ∅).snd :=
      inferInstanceAs (IsEmpty (∅ : Set (sphere (0 : E) 1)))
    exact ConcreteCategory.bijective_of_isIso
      ((TopPair.ofSubset (X := TopCat.of (sphere (0 : E) 1)) ∅).singularCohomologyπ Z ℤ Z (k + 2))
  let φ : integralPairCohomology (∅ : Set (sphere (0 : E) 1)) (k + 2) ≃ₗ[ℤ] ℤ :=
    (LinearEquiv.ofBijective _ hj).trans o'
  have hφ (c : integralPairCohomology (∅ : Set (sphere (0 : E) 1)) (k + 2)) (w : ℤˣ)
      (hw : MapsTo (translation (sphere (0 : E) 1) w) ∅ ∅) :
      φ (pairPullback (translation (sphere (0 : E) 1) w) hw (k + 2) c) = (w : ℤ) * φ c := by
    change o' (pairToSpace ∅ (k + 2) _) = _ * o' (pairToSpace ∅ (k + 2) c)
    rw [pairToSpace_pairPullback]
    rcases Int.units_eq_one_or w with rfl | rfl
    · rw [show translation (sphere (0 : E) 1) (1 : ℤˣ) = .id _ from
        ContinuousMap.ext (one_smul ℤˣ), integralPullback_id, Units.val_one, one_mul]
    · rw [show translation (sphere (0 : E) 1) (-1 : ℤˣ) = ContinuousMap.sphereAntipodal E from
        ContinuousMap.ext fun x ↦ (hneg x).trans (ContinuousMap.sphereAntipodal_apply x).symm,
        integralPullback_antipodal hE hk, map_neg, Units.val_neg, Units.val_one, neg_one_mul]
  have key (u u' : integralPairCohomology (∅ : Set (sphere (0 : E) 1)) (k + 2)) :
      Ψ u = Ψ u' ↔ Even (φ u - φ u') := by
    rw [hΨ]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨φ (c (-1)), ?_⟩
      have := congrArg φ hc
      rw [map_sub, map_sum, UnitsInt.univ, Finset.sum_pair (by decide)] at this
      simp only [map_sub, hφ, hε, inv_one, Units.val_one, Units.val_neg, one_smul,
        one_mul, neg_mul, sub_self, zero_add, sub_neg_eq_add] at this
      exact this
    · rintro ⟨a, ha⟩
      refine ⟨fun _ ↦ φ.symm a, φ.injective ?_⟩
      rw [map_sub, map_sum, UnitsInt.univ, Finset.sum_pair (by decide)]
      simp only [map_sub, hφ, hε, inv_one, Units.val_one, Units.val_neg, one_smul,
        one_mul, neg_mul, sub_self, zero_add, sub_neg_eq_add, LinearEquiv.apply_symm_apply]
      exact ha
  refine Nat.card_eq_two_iff.2 ⟨Ψ (φ.symm 0), Ψ (φ.symm 1), fun h ↦ ?_, ?_⟩
  · rw [key, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h
    exact absurd h (by decide)
  · refine eq_univ_of_forall fun y ↦ ?_
    obtain ⟨u, rfl⟩ := hs y
    rw [mem_insert_iff, mem_singleton_iff, key, key, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, sub_zero, Int.even_sub_one]
    exact em _

end Antipodal

/-! ### The connecting homomorphism -/

section Connecting

variable {U : Type} [TopologicalSpace U] {q : ℕ}

/-- The connecting homomorphism `δ : H^q(B; ℤ) → H^{q+1}(U, B; ℤ)`. -/
def pairConnecting (B : Set U) (q : ℕ) :
    integralCohomology B q →ₗ[ℤ] integralPairCohomology B (q + 1) :=
  ((TopPair.ofSubset (X := TopCat.of U) B).singularCohomologyδ Z ℤ Z q (q + 1)).hom

variable {B : Set U}

theorem pairToSpace_pairConnecting (v : integralCohomology B q) :
    pairToSpace B (q + 1) (pairConnecting B q v) = 0 :=
  ConcreteCategory.congr_hom (((TopPair.ofSubset (X := TopCat.of U)
    B).shortExact_singularCochainComplexShortComplex Z ℤ Z).δ_comp q (q + 1) (by simp)) v

/-- If `H^q(U; ℤ) = 0`, then `δ : H^q(B; ℤ) → H^{q+1}(U, B; ℤ)` is injective. -/
theorem pairConnecting_injective (hz : ∀ w : integralCohomology U q, w = 0) :
    Function.Injective (pairConnecting B q) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  obtain ⟨w, hw⟩ := (ShortComplex.moduleCat_exact_iff _).1
    ((TopPair.ofSubset (X := TopCat.of U) B).singularCohomology_exact_subspace Z ℤ Z q (q + 1)) v hv
  rw [← hw, hz w]
  exact map_zero _

/-- A map of pairs `τ : (U, B) → (U, B)` which is the identity on `B` satisfies `τ^* δ = δ`. -/
theorem pairPullback_pairConnecting {τ : C(U, U)} (hτ : ∀ x ∈ B, τ x = x) (hr : MapsTo τ B B)
    (v : integralCohomology B q) :
    pairPullback τ hr (q + 1) (pairConnecting B q v) = pairConnecting B q v := by
  have h1 := TopPair.singularCohomologyδ_naturality (R := Z) (k := ℤ) (M := Z)
    (TopPair.ofSubsetMap (TopCat.ofHom τ) hr) q (q + 1)
  have h2 : TopPair.Hom.snd (TopPair.ofSubsetMap (TopCat.ofHom τ) hr) = 𝟙 _ := by
    ext x
    exact Subtype.ext ((TopPair.ofSubsetMap_snd_apply _ _ x).trans (hτ x.1 x.2))
  rw [h2, TopCat.singularCohomologyMap_id, Category.id_comp] at h1
  exact ConcreteCategory.congr_hom h1 v

/-- Let `τ : U → U` be the identity on `B`, let `H^q(U; ℤ) = 0` and let `v ∈ H^q(B; ℤ)` satisfy
`2 v ≠ 0`. The image `u` of `v` in `H^{q+1}(U, B; ℤ)` satisfies `u + τ^* u ≠ 0` and
`j^* (u + τ^* u) = 0`. -/
theorem exists_add_pairPullback_ne_zero {τ : C(U, U)} (hτ : ∀ x ∈ B, τ x = x) (hr : MapsTo τ B B)
    (hz : ∀ w : integralCohomology U q, w = 0) {v : integralCohomology B q} (hv : v + v ≠ 0) :
    ∃ u : integralPairCohomology B (q + 1), u + pairPullback τ hr (q + 1) u ≠ 0 ∧
      pairToSpace B (q + 1) (u + pairPullback τ hr (q + 1) u) = 0 := by
  refine ⟨pairConnecting B q v, fun h ↦ hv ?_, ?_⟩
  · rw [pairPullback_pairConnecting hτ, ← map_add] at h
    exact (map_eq_zero_iff _ (pairConnecting_injective hz)).1 h
  · rw [pairPullback_pairConnecting hτ, ← map_add, pairToSpace_pairConnecting]

end Connecting

/-! ### Reflections -/

section Reflection

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The reflection of the unit sphere in the hyperplane orthogonal to `e`. -/
def sphereReflectionMap (e : E) : C(sphere (0 : E) 1, sphere (0 : E) 1) where
  toFun x := ⟨(ℝ ∙ e)ᗮ.reflection x, by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, mem_sphere_zero_iff_norm.1 x.2]⟩
  continuous_toFun := by fun_prop

theorem coe_sphereReflectionMap {e : E} (he : ‖e‖ = 1) (x : sphere (0 : E) 1) :
    (sphereReflectionMap e x : E) = x - (2 * inner ℝ e (x : E)) • e := by
  change (ℝ ∙ e)ᗮ.reflection (x : E) = _
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, he]
  simp only [one_pow, div_one, two_smul, two_mul, add_smul, neg_sub, RCLike.ofReal_real_eq_id, id]

theorem inner_sphereReflectionMap {e : E} (he : ‖e‖ = 1) (x : sphere (0 : E) 1) :
    inner ℝ e (sphereReflectionMap e x : E) = -inner ℝ e (x : E) := by
  rw [coe_sphereReflectionMap he, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he]
  ring

/-- The fixed points of the reflection are the points of the sphere orthogonal to `e`. -/
theorem sphereReflectionMap_eq_self_iff {e : E} (he : ‖e‖ = 1) (x : sphere (0 : E) 1) :
    sphereReflectionMap e x = x ↔ inner ℝ e (x : E) = 0 := by
  constructor
  · intro h
    have h1 := inner_sphereReflectionMap he x
    rw [h] at h1
    linarith
  · intro h
    refine Subtype.ext ?_
    rw [coe_sphereReflectionMap he, h, mul_zero, zero_smul, sub_zero]

/-- **The reflection example, homotopy classes.** Any two maps `f : S → V` of the unit sphere to a
path connected space with `f ∘ r = f`, for the reflection `r` in the hyperplane orthogonal to `e`,
are homotopic through such maps. (The orbit space of the reflection is a disc.) -/
theorem subsingleton_reflection_invariantMapClasses {e : E} (he : ‖e‖ = 1) (V : Type)
    [TopologicalSpace V] [PathConnectedSpace V] :
    Subsingleton (InvariantMapClasses (sphereReflectionMap e) V) := by
  -- the point of the closed upper hemisphere in the orbit of `x`
  let p : sphere (0 : E) 1 → E := fun x ↦ x + (|inner ℝ e (x : E)| - inner ℝ e (x : E)) • e
  have hp (x : sphere (0 : E) 1) : p x = x ∨ p x = sphereReflectionMap e x := by
    rcases le_total 0 (inner ℝ e (x : E)) with h | h
    · left
      simp only [p, abs_of_nonneg h, sub_self, zero_smul, add_zero]
    · right
      rw [coe_sphereReflectionMap he]
      simp only [p, abs_of_nonpos h, sub_eq_add_neg, ← neg_smul]
      ring_nf
  have hpr (x : sphere (0 : E) 1) : p (sphereReflectionMap e x) = p x := by
    simp only [p, inner_sphereReflectionMap he, abs_neg]
    rw [coe_sphereReflectionMap he]
    module
  let G : I × sphere (0 : E) 1 → E := fun q ↦ (1 - (q.1 : ℝ)) • p q.2 + (q.1 : ℝ) • e
  have hGc : Continuous G := by fun_prop
  have hGi (q : I × sphere (0 : E) 1) :
      inner ℝ e (G q) = (1 - (q.1 : ℝ)) * |inner ℝ e (q.2 : E)| + q.1 := by
    simp only [G, p, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, he]
    ring
  have hG0 (q : I × sphere (0 : E) 1) : G q ≠ 0 := by
    intro h
    have h1 := hGi q
    rw [h, inner_zero_right] at h1
    have h2 := mul_nonneg (sub_nonneg.2 q.1.2.2) (abs_nonneg (inner ℝ e (q.2 : E)))
    have h3 : (q.1 : ℝ) = 0 := le_antisymm (by linarith) q.1.2.1
    have h4 : p q.2 = 0 := by simpa only [G, h3, sub_zero, one_smul, zero_smul, add_zero] using h
    rcases hp q.2 with h5 | h5 <;> rw [h5] at h4
    · exact ne_zero_of_mem_unit_sphere q.2 h4
    · exact ne_zero_of_mem_unit_sphere (sphereReflectionMap e q.2) h4
  let H := TauCeti.normalizeToSphere G hGc hG0
  have hH (t : I) (x : sphere (0 : E) 1) : H (t, sphereReflectionMap e x) = H (t, x) := by
    refine Subtype.ext ?_
    rw [TauCeti.coe_normalizeToSphere_apply, TauCeti.coe_normalizeToSphere_apply]
    exact congrArg (fun v ↦ NormedSpace.normalize ((1 - (t : ℝ)) • v + (t : ℝ) • e)) (hpr x)
  have hH0 (x : sphere (0 : E) 1) : H (0, x) = x ∨ H (0, x) = sphereReflectionMap e x := by
    have h (y : sphere (0 : E) 1) (hy : p x = y) : H (0, x) = y := by
      refine Subtype.ext ?_
      rw [TauCeti.coe_normalizeToSphere_apply]
      simp only [G, Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero, hy]
      exact NormedSpace.normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.1 y.2)
    exact (hp x).imp (h x) (h _)
  let e' : sphere (0 : E) 1 := ⟨e, mem_sphere_zero_iff_norm.2 he⟩
  have hH1 (x : sphere (0 : E) 1) : H (1, x) = e' := by
    refine Subtype.ext ?_
    rw [TauCeti.coe_normalizeToSphere_apply]
    simp only [G, Set.Icc.coe_one, sub_self, one_smul, zero_smul, zero_add]
    exact NormedSpace.normalize_eq_self_of_norm_eq_one he
  -- every invariant map is homotopic to a constant map
  have key (f : {f : C(sphere (0 : E) 1, V) // ∀ x, f (sphereReflectionMap e x) = f x}) (v : V) :
      invariantMapSetoid (sphereReflectionMap e) V f ⟨.const _ v, fun _ ↦ rfl⟩ := by
    refine (invariantMapSetoid (sphereReflectionMap e) V).trans
      (b := ⟨.const _ (f.1 e'), fun _ ↦ rfl⟩) ?_ ?_
    · refine ⟨⟨f.1.comp H, fun x ↦ ?_, fun x ↦ ?_⟩, fun t x ↦ ?_⟩
      · rcases hH0 x with h | h
        · exact congrArg f.1 h
        · exact (congrArg f.1 h).trans (f.2 x)
      · exact congrArg f.1 (hH1 x)
      · exact congrArg f.1 (hH t x)
    · let γ := PathConnectedSpace.somePath (f.1 e') v
      exact ⟨⟨⟨fun q ↦ γ q.1, by fun_prop⟩, fun _ ↦ γ.source, fun _ ↦ γ.target⟩, fun _ _ ↦ rfl⟩
  refine ⟨fun a b ↦ Quotient.inductionOn₂ a b fun f g ↦ ?_⟩
  exact (Quotient.sound (key f (f.1 e'))).trans (Quotient.sound (key g (f.1 e'))).symm

variable [FiniteDimensional ℝ E] {k : ℕ}

/-- **The reflection example, cohomology.** Let `B` be the set of fixed points of the reflection `r`
of `Sⁿ`, `n = k + 2 ≥ 2`. There is a class `u ∈ Hⁿ(Sⁿ, B; ℤ)` with `ω · u = u + r^* u ≠ 0` and
`j^*(ω · u) = 0` in `Hⁿ(Sⁿ; ℤ)`. -/
theorem exists_add_pairPullback_reflection_ne_zero (hE : finrank ℝ E = k + 3) {e : E}
    (he : ‖e‖ = 1) {B : Set (sphere (0 : E) 1)} (hB : B = {x | sphereReflectionMap e x = x})
    (hr : MapsTo (sphereReflectionMap e) B B) :
    ∃ u : integralPairCohomology B (k + 2),
      u + pairPullback (sphereReflectionMap e) hr (k + 2) u ≠ 0 ∧
        pairToSpace B (k + 2) (u + pairPullback (sphereReflectionMap e) hr (k + 2) u) = 0 := by
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  -- the fixed point set is a sphere of dimension `n - 1`
  have hB' (x : sphere (0 : E) 1) : x ∈ B ↔ (x : E) ∈ (ℝ ∙ e)ᗮ := by
    rw [hB, mem_ofPred_eq, sphereReflectionMap_eq_self_iff he,
      Submodule.mem_orthogonal_singleton_iff_inner_right]
  let c : sphere (0 : (ℝ ∙ e)ᗮ) 1 ≃ₜ B :=
    { toFun := fun y ↦ ⟨⟨y.1.1, mem_sphere_zero_iff_norm.2 (mem_sphere_zero_iff_norm.1 y.2)⟩,
        (hB' _).2 y.1.2⟩
      invFun := fun x ↦ ⟨⟨x.1.1, (hB' _).1 x.2⟩,
        mem_sphere_zero_iff_norm.2 (mem_sphere_zero_iff_norm.1 x.1.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hF : finrank ℝ (ℝ ∙ e)ᗮ = finrank ℝ (EuclideanSpace ℝ (Fin (k + 1 + 1))) := by
    have h1 := (ℝ ∙ e).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton (norm_ne_zero_iff.1 (he.symm ▸ one_ne_zero)), hE] at h1
    rw [finrank_euclideanSpace_fin]
    omega
  obtain ⟨s⟩ := HomotopySphere.nonempty_sphere_cohomologyOrientation k
  let o : CohomologyOrientation B (k + 1) := s.congr
    (Homeomorph.ulift.trans ((TauCeti.sphereHomeomorphOfFinrankEq hF).symm.trans c))
  -- `Hⁿ⁻¹(Sⁿ; ℤ) = 0`
  have hz (v : integralCohomology (sphere (0 : E) 1) (k + 1)) : v = 0 := by
    let h : sphere (0 : E) 1 ≃ₜ TopCat.sphere.{0} (k + 2) :=
      (TauCeti.sphereHomeomorphOfFinrankEq (hE.trans finrank_euclideanSpace_fin.symm)).trans
        Homeomorph.ulift.symm
    have := ModuleCat.subsingleton_of_isZero
      (TauCeti.isZero_singularCohomology_topCatSphere_of_ne ℤ Z (k + 2) k (by omega))
    let a : C(sphere (0 : E) 1, TopCat.sphere.{0} (k + 2)) := h
    let b : C(TopCat.sphere.{0} (k + 2), sphere (0 : E) 1) := h.symm
    have h1 : integralPullback a (k + 1) (integralPullback b (k + 1) v) = v := by
      rw [← integralPullback_comp, show b.comp a = .id _ from ContinuousMap.ext h.symm_apply_apply,
        integralPullback_id]
    rw [← h1, Subsingleton.elim (α := integralCohomology (TopCat.sphere.{0} (k + 2)) (k + 1))
      (integralPullback b (k + 1) v) 0, map_zero]
  refine exists_add_pairPullback_ne_zero (fun x hx ↦ by rwa [hB] at hx) hr hz (v := o.generator)
    fun h ↦ ?_
  have h1 := congrArg o h
  rw [map_add, map_zero, CohomologyOrientation.generator, LinearEquiv.apply_symm_apply] at h1
  exact absurd h1 (by decide)

end Reflection

end TopComb
