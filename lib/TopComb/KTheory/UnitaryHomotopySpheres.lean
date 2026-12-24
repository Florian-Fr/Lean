module

public import TopComb.KTheory.UnitaryHomotopyClasses
public import TopComb.KTheory.EquivariantPeriodicity.PairPeriodicity
public import TopComb.KTheory.EquivariantPairs.ComplexBundles
public import TopComb.KTheory.EquivariantPairs.CyclicDecomposition
public import TopComb.KTheory.LensSpaceKernelBundles
public import TopComb.EquivariantHomotopy.StableSplitting.Sources
public import TopComb.LinAlg.EquivariantIsomorphismHomotopy
public import TopComb.KTheory.UnitaryHomotopySuspension

@[expose] public section

/-!
# The complex K-theory of spheres of odd dimension

* `TopComb.KTheory.unitKEquiv`: `K_G(Y) ≅ K(Y)` for the trivial group `G` and a compact space `Y`;
* `TopComb.KTheory.exists_eq_intCast_onePoint`: every element of `K(S^{2n+1})` is a multiple of
  the unit, for the one-point compactification of `ℝ^{2n+1}`;
* `TopComb.isStablyTrivial_of_homeomorph_sphere`: every complex vector bundle over a sphere of odd
  dimension is stably trivial.

The groups are computed by Bott periodicity from `K(S¹)`, and `K(S¹)` by the clutching functions of
the bundles over the suspension of a finite set.

Reference: M. F. Atiyah, *K-theory*, Section 2.3.
-/

noncomputable section

open Bundle Set Topology CategoryTheory Function
open Algebra (GrothendieckAddGroup)
open scoped unitInterval
open Metric (sphere)

namespace TopComb

open LinearBundle KTheory

/-! ### The suspension of a finite set -/

section FiniteSet

/-- The sphere of dimension zero is finite. -/
theorem finite_sphere_real : Finite (sphere (0 : ℝ) 1) :=
  ((Set.toFinite {1, -1}).subset fun x hx => by
    rw [mem_sphere_zero_iff_norm, Real.norm_eq_abs] at hx
    exact (abs_eq zero_le_one).1 hx).to_subtype

/-- Two linear automorphisms of a complex vector space are joined by a continuous family. -/
theorem exists_linearEquiv_path {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (f₀ f₁ : V ≃ₗ[ℂ] V) :
    ∃ H : I → V ≃ₗ[ℂ] V, IsContinuousFamily H ∧ H 0 = f₀ ∧ H 1 = f₁ := by
  obtain ⟨H, h0, h1, h⟩ := exists_equivariant_linearEquiv_homotopy (G := Unit)
    (Representation.trivial ℂ Unit V) (Representation.trivial ℂ Unit V) f₀ f₁
      (fun _ _ => rfl) fun _ _ => rfl
  choose e he _ using h
  exact ⟨e, H.continuous.congr fun q => he q.1 q.2,
    LinearEquiv.ext fun v => (he 0 v).symm.trans (h0 v),
      LinearEquiv.ext fun v => (he 1 v).symm.trans (h1 v)⟩

/-- A trivial bundle is stably trivial. -/
theorem isStablyTrivial_product {𝕜 : Type} [RCLike 𝕜] {X : Type} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (V : Type) [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V] [T2Space V] [FiniteDimensional 𝕜 V] :
    (TopVectorBundle.product 𝕜 X V : TopVectorBundle.{0, 0, 0} 𝕜 X).IsStablyTrivial :=
  (TopVectorBundle.exists_of_eq_zsmul_iff _).1 ⟨Module.finrank 𝕜 V, by
    rw [TopVectorBundle.cls_product, map_nsmul, natCast_zsmul]⟩

/-- **Complex vector bundles over the suspension of a finite set are trivial.** -/
theorem nonempty_iso_product_of_finite {X : Type} [TopologicalSpace X] [T2Space X] [Finite X]
    [Nonempty X] (D : TopVectorBundle.{0, 0, 0} ℂ (Suspension X)) :
    ∃ n : ℕ, Nonempty (D ≅ TopVectorBundle.product ℂ (Suspension X) (Fin n → ℂ)) := by
  obtain ⟨n, f, -, h⟩ := exists_isClutching_of_bundle D
  choose H hH h0 h1 using fun x => exists_linearEquiv_path (.refl ℂ (Fin n → ℂ)) (f x)
  refine ⟨n, h.nonempty_iso_product (H := fun p => H p.1 p.2) ?_ (.refl ℂ _) h0 h1⟩
  have h2 : Continuous fun q : X × I × (Fin n → ℂ) => H q.1 q.2.1 q.2.2 :=
    continuous_prod_of_discrete_left.2 fun x => (hH x).continuous
  exact h2.comp (by fun_prop : Continuous fun q : (X × I) × (Fin n → ℂ) => (q.1.1, q.1.2, q.2))

end FiniteSet

/-! ### Multiples of the unit -/

namespace KTheory

section Unit

open TopVectorBundle

/-- The isomorphism of `K(X)` with the group of the isomorphism classes of vector bundles maps the
unit to the class of the trivial line bundle. -/
theorem kBundleEquiv_natCast {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] (n : ℕ) :
    kBundleEquiv X n = n • GrothendieckAddGroup.of (lineClass ℂ X) := by
  have h : (coordinateBundle X n).Splits (Proj.one X n).toFun :=
    ⟨𝟙 _, 𝟙 _, Category.comp_id _, coordinateHom_ext fun x v => by
      rw [coordinateMap_matrixHom]
      exact (Matrix.one_mulVec v).symm⟩
  rw [← Proj.toK_one, kBundleEquiv_toK h, cls_product, map_nsmul, Module.finrank_fin_fun]

theorem kBundleEquiv_intCast {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] (n : ℤ) :
    kBundleEquiv X n = n • GrothendieckAddGroup.of (lineClass ℂ X) := by
  have h := kBundleEquiv_natCast (X := X) 1
  rw [Nat.cast_one, one_smul] at h
  rw [← h, ← map_zsmul, zsmul_one]

/-- Every element of `K(X)` is a multiple of the unit if and only if every complex vector bundle
over `X` is stably trivial. -/
theorem forall_exists_eq_intCast_iff {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    (∀ a : K X, ∃ m : ℤ, a = m) ↔ ∀ D : TopVectorBundle.{0, 0, 0} ℂ X, D.IsStablyTrivial := by
  constructor
  · intro h D
    obtain ⟨m, hm⟩ := h ((kBundleEquiv X).symm (GrothendieckAddGroup.of D.cls))
    refine (exists_of_eq_zsmul_iff D).1 ⟨m, ?_⟩
    rw [← kBundleEquiv_intCast, ← hm, AddEquiv.apply_symm_apply]
  · intro h a
    obtain ⟨b, c, hb⟩ := GrothendieckAddGroup.exists_eq_sub_of (kBundleEquiv X a)
    obtain ⟨D, rfl⟩ := cls_surjective b
    obtain ⟨D', rfl⟩ := cls_surjective c
    obtain ⟨m, hm⟩ := (exists_of_eq_zsmul_iff D).2 (h D)
    obtain ⟨m', hm'⟩ := (exists_of_eq_zsmul_iff D').2 (h D')
    refine ⟨m - m', (kBundleEquiv X).injective ?_⟩
    rw [hb, hm, hm', Int.cast_sub, map_sub, kBundleEquiv_intCast, kBundleEquiv_intCast]

theorem exists_eq_intCast_of_homeomorph {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (h : ∀ a : K X, ∃ m : ℤ, a = m) (a : K Y) :
    ∃ m : ℤ, a = m := by
  obtain ⟨m, hm⟩ := h (pull ⟨e, e.continuous⟩ a)
  refine ⟨m, ?_⟩
  have h1 := congrArg (pull ⟨e.symm, e.symm.continuous⟩) hm
  rw [map_intCast, ← RingHom.comp_apply, ← pull_comp] at h1
  rw [← h1, show ContinuousMap.comp ⟨e, e.continuous⟩ ⟨e.symm, e.symm.continuous⟩ = .id Y from
    ContinuousMap.ext e.apply_symm_apply, pull_id, RingHom.id_apply]

end Unit

/-! ### The trivial group -/

section TrivialGroup

open BurnsideRing PointedGSpace

variable (G : Type) [Group G] [Subsingleton G] (Y : Type) [TopologicalSpace Y] [MulAction G Y]

omit [TopologicalSpace Y] in
theorem subsingleton_smul (g : G) (y : Y) : g • y = y := by
  rw [Subsingleton.elim g 1, one_smul]

/-- The identity as an equivariant map to a space with an action of the trivial group. -/
def unitMap : MulActionHom (1 : Unit →* G) (TrivialGSpace Unit Y) Y :=
  ⟨fun y => y, fun _ y => (subsingleton_smul G Y _ y).symm⟩

/-- The identity as an equivariant map from a space with an action of the trivial group. -/
def unitMapInv : MulActionHom (1 : G →* Unit) Y (TrivialGSpace Unit Y) :=
  ⟨fun y => y, fun g y => subsingleton_smul G Y g y⟩

/-- For the trivial group `G`, the group `K_G(Y)` is the group `K(Y)` of complex vector bundles. -/
def unitComplexK : ContinuousK G Y ≃+* ComplexK Y :=
  .ofBijective (resK (unitMap G Y) continuous_id) <| by
    refine bijective_iff_has_inverse.2 ⟨resK (unitMapInv G Y) continuous_id, fun x => ?_,
      fun x => ?_⟩
    · exact (resK_resK (unitMap G Y) continuous_id (unitMapInv G Y) continuous_id
        (χ := MonoidHom.id G) (MulActionHom.id G) continuous_id (fun _ => Subsingleton.elim _ _)
          (fun _ => rfl) x).trans (resK_eq_self _ _ (fun _ => rfl) x)
    · exact (resK_resK (unitMapInv G Y) continuous_id (unitMap G Y) continuous_id
        (χ := MonoidHom.id Unit) (trivialMap (MonoidHom.id Unit) fun y => y) continuous_id
          (fun _ => rfl) (fun _ => rfl) x).trans (resK_eq_self _ _ (fun _ => rfl) x)

theorem unitComplexK_apply (x : ContinuousK G Y) :
    unitComplexK G Y x = resK (unitMap G Y) continuous_id x := rfl

variable [CompactSpace Y]

/-- **K-theory for the trivial group**: `K_G(Y) ≅ K(Y)` for `G = 1` and a compact space `Y`. -/
def unitKEquiv : ContinuousK G Y ≃+* K Y := (unitComplexK G Y).trans (complexKEquiv Y)

variable {G Y} {Z : Type} [TopologicalSpace Z] [MulAction G Z] [CompactSpace Z]

/-- The isomorphism `K_G(Y) ≅ K(Y)` for `G = 1` is natural. -/
theorem unitKEquiv_pull (f : MulActionHom (@id G) Z Y) (hf : Continuous f) (x : ContinuousK G Y) :
    unitKEquiv G Z (pullContinuousK f hf x) = pull (ContinuousMap.mk f hf) (unitKEquiv G Y x) := by
  refine Eq.trans ?_ (complexKEquiv_natural (ContinuousMap.mk f hf) (unitComplexK G Y x))
  refine congrArg (complexKEquiv Z) ?_
  change resK (unitMap G Z) continuous_id (pullContinuousK f hf x) =
    complexKMap f hf (resK (unitMap G Y) continuous_id x)
  let k : MulActionHom (1 : Unit →* G) (TrivialGSpace Unit Z) Y :=
    ⟨fun z => f z, fun g z => (subsingleton_smul G Y _ (f z)).symm⟩
  refine (resK_pullContinuousK (unitMap G Z) continuous_id f hf k hf (fun _ => rfl) x).trans ?_
  exact (resK_resK (unitMap G Y) continuous_id (trivialMap (MonoidHom.id Unit) f) hf k hf
    (fun _ => rfl) (fun _ => rfl) x).symm

/-- The reduced group of a pointed compact space vanishes if and only if every element of the
K-theory is a multiple of the unit. -/
theorem forall_reducedContinuousK_eq_zero_iff (Y : PointedGSpace.{0} G) [CompactSpace Y] :
    (∀ y : reducedContinuousK Y, y = 0) ↔ ∀ a : K Y, ∃ m : ℤ, a = m := by
  have hb : ∀ x : ContinuousK G Y, pullContinuousK (baseMap Y) continuous_const x = 0 ↔
      pull (⟨baseMap Y, continuous_const⟩ : C(PUnit.{1}, Y)) (unitKEquiv G Y x) = 0 := fun x => by
    rw [← unitKEquiv_pull (baseMap Y) continuous_const, map_eq_zero_iff _ (RingEquiv.injective _)]
  constructor
  · intro h a
    obtain ⟨m, hm⟩ := K.exists_eq_intCast_of_contractible
      (pull (⟨baseMap Y, continuous_const⟩ : C(PUnit.{1}, Y)) a)
    refine ⟨m, ?_⟩
    have h1 := congrArg Subtype.val (h ⟨(unitKEquiv G Y).symm (a - m), mem_reducedContinuousK.2
      ((hb _).2 (by rw [RingEquiv.apply_symm_apply, map_sub, map_intCast, hm, sub_self]))⟩)
    exact sub_eq_zero.1 ((EmbeddingLike.map_eq_zero_iff (f := (unitKEquiv G Y).symm)).1 h1)
  · rintro h ⟨x, hx⟩
    obtain ⟨m, hm⟩ := h (unitKEquiv G Y x)
    refine Subtype.ext ((EmbeddingLike.map_eq_zero_iff (f := unitKEquiv G Y)).1 ?_)
    have h1 := (hb x).1 (mem_reducedContinuousK.1 hx)
    rw [hm, map_intCast] at h1
    have h2 := congrArg (pull (⟨fun _ => PUnit.unit, continuous_const⟩ : C(Y, PUnit.{1}))) h1
    rw [map_intCast, map_zero] at h2
    rw [hm, h2]

end TrivialGroup

/-! ### Spheres of odd dimension -/

section Spheres

open BurnsideRing PointedGSpace

/-- A group with one element. -/
abbrev OneElementGroup : Type := (⊥ : Subgroup (Multiplicative ℤ))

/-- The pointed space `S⁰` for the trivial group. -/
def unitZeroSphere : PointedGSpace.{0} OneElementGroup :=
  ⟨ZeroSphere, Sum.inr (), ZeroSphere.fix OneElementGroup⟩

theorem isCompactT2_unitSphere (n : ℕ) :
    IsCompactT2 ((suspension (TrivialRep OneElementGroup n)).obj unitZeroSphere) :=
  ⟨(smashZeroSphere OneElementGroup (TrivialRep OneElementGroup n)).compactSpace,
    (smashZeroSphere OneElementGroup (TrivialRep OneElementGroup n)).t2Space,
    ⟨fun g => continuous_id.congr fun z => (subsingleton_smul OneElementGroup _ g z).symm⟩⟩

/-- **The K-theory of the sphere `S^{2n+1}`**, as the one-point compactification of `ℝ^{2n+1}`:
every element is a multiple of the unit. -/
theorem exists_eq_intCast_onePoint (n : ℕ) :
    ∀ a : K (OnePoint (TrivialRep OneElementGroup (2 * n + 1))), ∃ m : ℤ, a = m := by
  have h : ∀ m : ℕ, (∀ a : K (OnePoint (TrivialRep OneElementGroup m)), ∃ m : ℤ, a = m) ↔
      ∀ y : reducedContinuousK
        ((suspension (TrivialRep OneElementGroup m)).obj unitZeroSphere), y = 0 :=
    fun m => by
      let e : OnePoint (TrivialRep OneElementGroup m) ≃ₜ
        (suspension (TrivialRep OneElementGroup m)).obj unitZeroSphere :=
          smashZeroSphere OneElementGroup (TrivialRep OneElementGroup m)
      have := (isCompactT2_unitSphere m).compactSpace
      rw [forall_reducedContinuousK_eq_zero_iff]
      exact ⟨exists_eq_intCast_of_homeomorph e, exists_eq_intCast_of_homeomorph e.symm⟩
  induction n with
  | zero =>
    have h1 : Module.finrank ℝ (TrivialRep OneElementGroup 1) = 1 :=
      Module.finrank_fin_fun ℝ (n := 1)
    let X : Type := sphere (0 : ℝ) 1
    have : Finite X := finite_sphere_real
    have : Nonempty X := ⟨⟨1, by simp⟩⟩
    have h2 : ∀ a : K (Suspension X), ∃ m : ℤ, a = m :=
      forall_exists_eq_intCast_iff.2 fun D => by
        obtain ⟨n, ⟨i⟩⟩ := nonempty_iso_product_of_finite D
        exact (isStablyTrivial_product _).of_iso i.symm
    obtain ⟨e⟩ := nonempty_onePoint_homeomorph_sphere (V := TrivialRep OneElementGroup 1)
      (E := WithLp 2 (ℝ × ℝ)) (by rw [h1, finrank_withLp_prod_real, Module.finrank_self])
    exact exists_eq_intCast_of_homeomorph ((Suspension.sphereHomeomorph ℝ).trans e.symm) h2
  | succ n ih =>
    rw [h] at ih ⊢
    intro y
    have h1 := ih ((bottEquiv (isCompactT2_unitSphere (2 * n + 1))).symm
      (planeSuspensionK (2 * n + 1) unitZeroSphere y))
    rwa [LinearEquiv.map_eq_zero_iff, LinearEquiv.map_eq_zero_iff] at h1

/-- Every element of the complex K-theory of a sphere of odd dimension `2n + 1` is a multiple of the
unit. -/
theorem exists_eq_intCast_sphere (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (hE : Module.finrank ℝ E = 2 * n + 2)
    (a : haveI := isCompact_iff_compactSpace.1 (isCompact_sphere (0 : E) 1)
      K (sphere (0 : E) 1)) : ∃ m : ℤ, a = m := by
  have := isCompact_iff_compactSpace.1 (isCompact_sphere (0 : E) 1)
  have h1 : Module.finrank ℝ (TrivialRep OneElementGroup (2 * n + 1)) = 2 * n + 1 :=
    Module.finrank_fin_fun ℝ (n := 2 * n + 1)
  obtain ⟨e⟩ := nonempty_onePoint_homeomorph_sphere (V := TrivialRep OneElementGroup (2 * n + 1))
    (E := E) (by rw [h1, hE])
  exact exists_eq_intCast_of_homeomorph e (exists_eq_intCast_onePoint n) a

end Spheres

end KTheory

/-! ### Stable triviality -/

section StablyTrivial

/-- **Complex vector bundles over a sphere of odd dimension are stably trivial.** -/
theorem isStablyTrivial_of_homeomorph_sphere {X : Type} [TopologicalSpace X] (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    (hE : Module.finrank ℝ E = 2 * n + 2) (e : X ≃ₜ sphere (0 : E) 1)
    (D : TopVectorBundle.{0, 0, 0} ℂ X) : D.IsStablyTrivial := by
  have := isCompact_iff_compactSpace.1 (isCompact_sphere (0 : E) 1)
  have := e.symm.compactSpace
  have := e.symm.t2Space
  exact forall_exists_eq_intCast_iff.1
    (exists_eq_intCast_of_homeomorph e.symm (exists_eq_intCast_sphere E hE)) D

/-- Complex vector bundles over the suspension of a sphere of even dimension `2n` are stably
trivial. -/
theorem isStablyTrivial_suspension_sphere (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ} (hE : Module.finrank ℝ E = 2 * n + 1)
    (D : TopVectorBundle.{0, 0, 0} ℂ (Suspension (sphere (0 : E) 1))) : D.IsStablyTrivial :=
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  isStablyTrivial_of_homeomorph_sphere (WithLp 2 (E × ℝ)) (n := n)
    (by rw [finrank_withLp_prod_real, hE]) (Suspension.sphereHomeomorph E) D

/-- Complex vector bundles over the double suspension of the unit sphere of `ℂⁿ`, `n ≥ 0`, are
stably trivial. -/
theorem isStablyTrivial_suspension_suspension_complexSphere (n : ℕ)
    (D : TopVectorBundle.{0, 0, 0} ℂ (Suspension (Suspension
      (sphere (0 : EuclideanSpace ℂ (Fin n)) 1)))) :
    D.IsStablyTrivial := by
  obtain rfl | hn := eq_or_ne n 0
  · have : IsEmpty (sphere (0 : EuclideanSpace ℂ (Fin 0)) 1) := ⟨fun x => by
      have h1 := mem_sphere_zero_iff_norm.1 x.2
      rw [Subsingleton.elim (x : EuclideanSpace ℂ (Fin 0)) 0, norm_zero] at h1
      exact zero_ne_one h1⟩
    have : Finite (Suspension (sphere (0 : EuclideanSpace ℂ (Fin 0)) 1)) :=
      Finite.of_surjective _ Suspension.surjective_proj
    have : Nonempty (Suspension (sphere (0 : EuclideanSpace ℂ (Fin 0)) 1)) := ⟨.bot⟩
    obtain ⟨n, ⟨i⟩⟩ := nonempty_iso_product_of_finite D
    exact (isStablyTrivial_product _).of_iso i.symm
  · let _ : InnerProductSpace ℝ (EuclideanSpace ℂ (Fin n)) := .complexToReal
    have : NeZero n := ⟨hn⟩
    have : Nontrivial (EuclideanSpace ℂ (Fin n)) := ⟨EuclideanSpace.single 0 1, 0, by simp⟩
    have h : Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) = 2 * n := by
      rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin n)), Complex.finrank_real_complex,
        finrank_euclideanSpace_fin]
    have h2 : Module.finrank ℝ (WithLp 2 (EuclideanSpace ℂ (Fin n) × ℝ)) = 2 * n + 1 := by
      rw [finrank_withLp_prod_real, h]
    have : Nontrivial (WithLp 2 (EuclideanSpace ℂ (Fin n) × ℝ)) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    exact isStablyTrivial_of_homeomorph_sphere
      (WithLp 2 (WithLp 2 (EuclideanSpace ℂ (Fin n) × ℝ) × ℝ)) (n := n)
      (by rw [finrank_withLp_prod_real, h2])
      ((Suspension.congr (Suspension.sphereHomeomorph (EuclideanSpace ℂ (Fin n)))).trans
        (Suspension.sphereHomeomorph _)) D

end StablyTrivial

end TopComb
