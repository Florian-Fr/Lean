module

public import TopComb.Cohomology.ModTwo.BinomialCupPower
public import TopComb.Cohomology.ModTwo.CupProducts
public import TopComb.Index.Antipodal
public import TauCeti.AlgebraicTopology.Singular.Kunneth.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Sphere.Basic

@[expose] public section

/-!
# Degrees and dimensions of the mod-2 cohomology of a product

Consequences of the Künneth theorem over `𝔽₂` for the cohomology groups `Height.H X n = Hⁿ(X; 𝔽₂)`:

* `dualEquiv X n : Hⁿ(X) ≃ Hom(Hₙ(X), 𝔽₂)`; hence `Hⁿ(X)` is zero, or finite dimensional, if and
  only if the homology group `Hₙ(X)` is (`subsingleton_iff_homology`, `finite_iff_homology`).
* `subsingleton_prod`: if `Hⁱ(X) = 0` for `i > m` and `Hⁱ(Y) = 0` for `i > n`, then `Hⁱ(X × Y) = 0`
  for `i > m + n`. No finiteness is needed.
* `finite_prod`, `finrank_prod`: if the groups `Hⁱ(X)` and `Hⁱ(Y)` are finite dimensional, then so
  are the groups `Hⁱ(X × Y)`, and `dim Hⁿ(X × Y) = ∑_{p + q = n} dim Hᵖ(X) · dim H^q(Y)`.
* `subsingleton_sphere`, `finite_sphere`, `finrank_sphere`: the groups of the sphere `S^k`.
-/

noncomputable section

namespace TopComb.Height

open CategoryTheory MonoidalCategory Limits AlgebraicTopology TauCeti Module Topology
open TopComb.Postnikov (pull pull_comp pull_id)
open Examples (Sphere)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Homeomorphisms -/

/-- A homeomorphism induces isomorphisms in cohomology. -/
def pullEquiv (e : X ≃ₜ Y) (n : ℕ) : H Y n ≃ₗ[F] H X n :=
  LinearEquiv.ofLinearMap (pull (e : C(X, Y)) R n).hom (pull (e.symm : C(Y, X)) R n).hom
    (LinearMap.ext fun x ↦ by
      refine (pull_comp (e : C(X, Y)) (e.symm : C(Y, X)) R n x).symm.trans ?_
      rw [show (e.symm : C(Y, X)).comp (e : C(X, Y)) = .id X from
        ContinuousMap.ext e.symm_apply_apply]
      exact pull_id x)
    (LinearMap.ext fun y ↦ by
      refine (pull_comp (e.symm : C(Y, X)) (e : C(X, Y)) R n y).symm.trans ?_
      rw [show (e : C(X, Y)).comp (e.symm : C(Y, X)) = .id Y from
        ContinuousMap.ext e.apply_symm_apply]
      exact pull_id y)

@[simp] theorem pullEquiv_apply (e : X ≃ₜ Y) (n : ℕ) (y : H Y n) :
    pullEquiv e n y = pull (e : C(X, Y)) R n y := rfl

/-! ### Cohomology and homology -/

/-- The singular homology group `Hₙ(X; 𝔽₂)`. -/
abbrev HomologyGroup (X : Type) [TopologicalSpace X] (n : ℕ) : ModuleCat.{0} F :=
  ((singularHomologyFunctor (ModuleCat.{0} F) n).obj R).obj (TopCat.of X)

/-- The evaluation isomorphism `Hⁿ(X; 𝔽₂) ≅ Hom(Hₙ(X; 𝔽₂), 𝔽₂)`. -/
def dualEquiv (X : Type) [TopologicalSpace X] (n : ℕ) : H X n ≃ₗ[F] Dual F (HomologyGroup X n) :=
  ((TopCat.of X).singularKroneckerEquivOfProjectiveHomology R R n).trans ModuleCat.homLinearEquiv

theorem subsingleton_iff_homology (n : ℕ) :
    Subsingleton (H X n) ↔ Subsingleton (HomologyGroup X n) :=
  (dualEquiv X n).toEquiv.subsingleton_congr.trans (subsingleton_dual_iff F)

theorem finite_iff_homology (n : ℕ) :
    Module.Finite F (H X n) ↔ Module.Finite F (HomologyGroup X n) :=
  (Module.Finite.equiv_iff (dualEquiv X n)).trans (finite_dual_iff F)

theorem finrank_eq_homology (n : ℕ) : finrank F (H X n) = finrank F (HomologyGroup X n) :=
  (dualEquiv X n).finrank_eq.trans Subspace.dual_finrank_eq

/-! ### Products -/

private theorem isZero_tensor_left {A : ModuleCat.{0} F} (h : IsZero A) (B : ModuleCat.{0} F) :
    IsZero (A ⊗ B) := by
  rw [IsZero.iff_id_eq_zero, ← MonoidalCategory.id_whiskerRight, h.eq_of_src (𝟙 A) 0,
    MonoidalPreadditive.zero_whiskerRight]

private theorem isZero_tensor_right (A : ModuleCat.{0} F) {B : ModuleCat.{0} F} (h : IsZero B) :
    IsZero (A ⊗ B) := by
  rw [IsZero.iff_id_eq_zero, ← MonoidalCategory.whiskerLeft_id, h.eq_of_src (𝟙 B) 0,
    MonoidalPreadditive.whiskerLeft_zero]

/-- If `Hⁱ(X) = 0` for `i > m` and `Hⁱ(Y) = 0` for `i > n`, then `Hⁱ(X × Y) = 0` for `i > m + n`. -/
theorem subsingleton_prod {m n : ℕ} (hX : ∀ i, m < i → Subsingleton (H X i))
    (hY : ∀ i, n < i → Subsingleton (H Y i)) {i : ℕ} (hi : m + n < i) :
    Subsingleton (H (X × Y) i) := by
  rw [subsingleton_iff_homology]
  refine ModuleCat.subsingleton_of_isZero ?_
  refine IsZero.of_iso ?_
    (TopCat.singularHomologyKunnethUnitIso (TopCat.of X) (TopCat.of Y) i).symm
  rw [IsZero.iff_id_eq_zero]
  refine GradedObject.Monoidal.tensorObj_ext _ _ fun p q h ↦ IsZero.eq_of_src ?_ _ _
  rcases lt_or_ge m p with hp | hp
  · have h0 : IsZero (HomologyGroup X p) := ModuleCat.isZero_iff_subsingleton.mpr
      ((subsingleton_iff_homology p).mp (hX p hp))
    exact isZero_tensor_left h0 _
  · have h0 : IsZero (HomologyGroup Y q) := ModuleCat.isZero_iff_subsingleton.mpr
      ((subsingleton_iff_homology q).mp (hY q (by omega)))
    exact isZero_tensor_right _ h0

/-- The identification `Hₙ(X × Y; 𝔽₂ ⊗ 𝔽₂) ≅ Hₙ(X × Y; 𝔽₂)`. -/
private def coefficientEquiv (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{0} F) n).obj (R ⊗ R)).obj
      (TopCat.of X ⊗ TopCat.of Y) ≃ₗ[F] HomologyGroup (X × Y) n :=
  (((singularHomologyFunctor (ModuleCat.{0} F) n).mapIso (λ_ R)).app
    (TopCat.of X ⊗ TopCat.of Y)).toLinearEquiv

/-- If the groups `Hⁱ(X)` and `Hⁱ(Y)` are finite dimensional, then so are the groups `Hⁱ(X × Y)`. -/
theorem finite_prod (hX : ∀ i, Module.Finite F (H X i)) (hY : ∀ i, Module.Finite F (H Y i))
    (n : ℕ) : Module.Finite F (H (X × Y) n) := by
  have hX' (i : ℕ) : Module.Finite F (HomologyGroup X i) := (finite_iff_homology i).mp (hX i)
  have hY' (i : ℕ) : Module.Finite F (HomologyGroup Y i) := (finite_iff_homology i).mp (hY i)
  rw [finite_iff_homology]
  have := TopCat.finite_singularHomology_tensor (TopCat.of X) (TopCat.of Y) R R n
  exact Module.Finite.equiv (coefficientEquiv X Y n)

/-- **Künneth, dimensions**: `dim Hⁿ(X × Y) = ∑_{p + q = n} dim Hᵖ(X) · dim H^q(Y)` for spaces with
finite dimensional cohomology groups. -/
theorem finrank_prod (hX : ∀ i, Module.Finite F (H X i)) (hY : ∀ i, Module.Finite F (H Y i))
    (n : ℕ) : finrank F (H (X × Y) n) =
      ∑ x ∈ Finset.antidiagonal n, finrank F (H X x.1) * finrank F (H Y x.2) := by
  have hX' (i : ℕ) : Module.Finite F (HomologyGroup X i) := (finite_iff_homology i).mp (hX i)
  have hY' (i : ℕ) : Module.Finite F (HomologyGroup Y i) := (finite_iff_homology i).mp (hY i)
  rw [finrank_eq_homology, ← (coefficientEquiv X Y n).finrank_eq]
  refine (TopCat.finrank_singularHomology_tensor (TopCat.of X) (TopCat.of Y) R R n).trans ?_
  exact Finset.sum_congr rfl fun x _ ↦ by rw [finrank_eq_homology, finrank_eq_homology]

/-- The dimension in the sum of the top degrees: if `Hⁱ(X) = 0` for `i > m` and `Hⁱ(Y) = 0` for
`i > n`, then `dim H^{m+n}(X × Y) = dim H^m(X) · dim Hⁿ(Y)`. -/
theorem finrank_prod_top (hX : ∀ i, Module.Finite F (H X i)) (hY : ∀ i, Module.Finite F (H Y i))
    {m n : ℕ} (hX' : ∀ i, m < i → Subsingleton (H X i))
    (hY' : ∀ i, n < i → Subsingleton (H Y i)) :
    finrank F (H (X × Y) (m + n)) = finrank F (H X m) * finrank F (H Y n) := by
  rw [finrank_prod hX hY]
  refine Finset.sum_eq_single_of_mem (m, n) (Finset.mem_antidiagonal.mpr rfl) fun x hx hne ↦ ?_
  rw [Finset.mem_antidiagonal] at hx
  rcases lt_or_ge m x.1 with h | h
  · have := hX' _ h
    rw [finrank_zero_of_subsingleton, zero_mul]
  · have hlt : n < x.2 := by
      refine lt_of_le_of_ne (by omega) fun h2 ↦ hne (Prod.ext (by omega) h2.symm)
    have := hY' _ hlt
    rw [finrank_zero_of_subsingleton (M := H Y x.2), mul_zero]

/-! ### Spheres -/

/-- The homeomorphism of `S^k` with TauCeti's model of the sphere. -/
private def sphereModel (k : ℕ) : Sphere k ≃ₜ TopCat.sphere.{0} k := Homeomorph.ulift.symm

/-- `Hⁱ(S^k) = 0` for `i ≥ 1`, `i ≠ k`. -/
theorem subsingleton_sphere_of_ne {k i : ℕ} (hi : i ≠ 0) (hk : i ≠ k) :
    Subsingleton (H (Sphere k) i) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  have := ModuleCat.subsingleton_of_isZero
    (isZero_singularCohomology_topCatSphere_of_ne F R k q hk)
  exact (pullEquiv (Y := TopCat.sphere.{0} k) (sphereModel k) (q + 1)).symm.toEquiv.subsingleton

/-- `Hⁱ(S^k) = 0` for `i > k`. -/
theorem subsingleton_sphere {k i : ℕ} (hi : k < i) : Subsingleton (H (Sphere k) i) :=
  subsingleton_sphere_of_ne (by omega) (by omega)

/-- The cohomology groups of a sphere are finite dimensional. -/
theorem finite_sphere (k i : ℕ) : Module.Finite F (H (Sphere k) i) := by
  have h : Module.Finite F (H (TopCat.sphere.{0} k) i) :=
    (finite_iff_homology (X := TopCat.sphere.{0} k) i).mpr
      (ModuleCat.finite_singularHomology_sphere R k i)
  exact Module.Finite.equiv (pullEquiv (Y := TopCat.sphere.{0} k) (sphereModel k) i)

/-- `H^k(S^k)` has dimension one for `k ≥ 1`. -/
theorem finrank_sphere (k : ℕ) : finrank F (H (Sphere (k + 1)) (k + 1)) = 1 :=
  (pullEquiv (Y := TopCat.sphere.{0} (k + 1)) (sphereModel (k + 1)) (k + 1)).symm.finrank_eq.trans
    ((singularCohomologyTopCatSphereEquiv F R k).finrank_eq.trans (finrank_self F))

/-- `H^k(S^k)` is not zero. -/
instance nontrivial_sphere (k : ℕ) : Nontrivial (H (Sphere k) k) := by
  cases k with
  | zero =>
    have : Nonempty (Sphere 0) := sphere_nonempty 0
    exact ⟨one _, 0, one_ne_zero⟩
  | succ k => exact Module.nontrivial_of_finrank_pos (one_pos.trans_eq (finrank_sphere k).symm)

end TopComb.Height
