module

public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-!
# Finitely generated homology from a resolution of a chain complex

A resolution `⋯ → K₂ → K₁ → K₀ → B → 0` of a chain complex `B` by chain complexes `K_p` gives a
spectral sequence `H_q(K_p) ⇒ H_{p+q}(B)`. Its consequences for finite generation are proved here by
dimension shifting, one short exact sequence at a time.

* `TopComb.ChainResolution`: a resolution of a chain complex of modules by chain complexes.
* `TopComb.ChainResolution.finite_homology`: if `H_q(K_p)` is finitely generated for `p + q ≤ n`,
  then `Hₙ(B)` is finitely generated.
* `TopComb.ChainResolution.finite_homology_zero`: conversely, if `Hₙ(B)` and the image of
  `Hₙ(K₁) → Hₙ(K₀)` are finitely generated, and `H_q(K_p)` is finitely generated for `q < n`, then
  `Hₙ(K₀)` is finitely generated.
-/

@[expose] public section

open CategoryTheory Limits

universe u v

namespace TopComb

variable {R : Type u} [Ring R]

/-- In an exact sequence `M₁ → M₂ → M₃` over a noetherian ring, `M₂` is finitely generated if `M₁`
and `M₃` are. -/
theorem finite_middle_of_exact [IsNoetherianRing R] {S : ShortComplex (ModuleCat.{v} R)}
    (hS : S.Exact) (h₁ : Module.Finite R S.X₁) (h₃ : Module.Finite R S.X₃) :
    Module.Finite R S.X₂ := by
  have : Module.Finite R (LinearMap.range S.f.hom) := inferInstance
  have h : LinearMap.range S.f.hom = LinearMap.ker S.g.hom :=
    hS.moduleCat_range_eq_ker
  have : Module.Finite R (LinearMap.ker S.g.hom) := h ▸ this
  have : Module.Finite R (S.X₂ ⧸ LinearMap.ker S.g.hom) :=
    Module.Finite.equiv S.g.hom.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker S.g.hom)

/-- If `coker f` and the image of `h ∘ f` are finitely generated, then so is the image of `h`. -/
theorem finite_range_of_finite_quotient {A B D : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup D] [Module R A] [Module R B] [Module R D] (f : A →ₗ[R] B) (h : B →ₗ[R] D)
    (h₁ : Module.Finite R (B ⧸ LinearMap.range f))
    (h₂ : Module.Finite R (LinearMap.range (h ∘ₗ f))) : Module.Finite R (LinearMap.range h) := by
  have hle : LinearMap.range (h ∘ₗ f) ≤ LinearMap.range h := LinearMap.range_comp_le_range f h
  rw [Module.Finite.iff_fg]
  refine Submodule.fg_of_fg_map_of_fg_inf_ker (LinearMap.range (h ∘ₗ f)).mkQ ?_ ?_
  · have hk : LinearMap.range f ≤ LinearMap.ker ((LinearMap.range (h ∘ₗ f)).mkQ ∘ₗ h) := by
      rintro _ ⟨a, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨a, rfl⟩
    have h₃ : (LinearMap.range h).map (LinearMap.range (h ∘ₗ f)).mkQ =
        LinearMap.range ((LinearMap.range f).liftQ _ hk) := by
      rw [Submodule.range_liftQ]
      exact (LinearMap.range_comp h _).symm
    rw [h₃, ← Module.Finite.iff_fg]
    infer_instance
  · rw [Submodule.ker_mkQ, inf_eq_right.2 hle, ← Module.Finite.iff_fg]
    exact h₂

/-- A **resolution** `⋯ → K₂ → K₁ → K₀ → B → 0` of a chain complex `B` of modules by chain
complexes. -/
structure ChainResolution (B : ChainComplex (ModuleCat.{v} R) ℕ) where
  /-- The terms of the resolution. -/
  K : ℕ → ChainComplex (ModuleCat.{v} R) ℕ
  /-- The differentials. -/
  d (p : ℕ) : K (p + 1) ⟶ K p
  /-- The augmentation. -/
  ε : K 0 ⟶ B
  d_comp_ε : d 0 ≫ ε = 0
  d_comp_d (p : ℕ) : d (p + 1) ≫ d p = 0
  epi_ε : Epi ε
  exact_zero : (ShortComplex.mk (d 0) ε d_comp_ε).Exact
  exact_succ (p : ℕ) : (ShortComplex.mk (d (p + 1)) (d p) (d_comp_d p)).Exact

namespace ChainResolution

variable {B : ChainComplex (ModuleCat.{v} R) ℕ} (P : ChainResolution B)

/-- The kernel of the augmentation is resolved by the remaining terms. -/
noncomputable def tail : ChainResolution (kernel P.ε) where
  K p := P.K (p + 1)
  d p := P.d (p + 1)
  ε := kernel.lift P.ε (P.d 0) P.d_comp_ε
  d_comp_ε := by
    rw [← cancel_mono (kernel.ι P.ε), Category.assoc, kernel.lift_ι, P.d_comp_d, zero_comp]
  d_comp_d p := P.d_comp_d (p + 1)
  epi_ε := (ShortComplex.exact_iff_epi_kernel_lift _).1 P.exact_zero
  exact_zero := by
    let φ : ShortComplex.mk (P.d 1) (kernel.lift P.ε (P.d 0) P.d_comp_ε) (by
        rw [← cancel_mono (kernel.ι P.ε), Category.assoc, kernel.lift_ι, P.d_comp_d, zero_comp]) ⟶
        ShortComplex.mk (P.d 1) (P.d 0) (P.d_comp_d 0) :=
      { τ₁ := 𝟙 _
        τ₂ := 𝟙 _
        τ₃ := kernel.ι P.ε }
    have : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 _))
    have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
    have : Mono φ.τ₃ := inferInstanceAs (Mono (kernel.ι P.ε))
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 (P.exact_succ 0)
  exact_succ p := P.exact_succ (p + 1)

/-- The short exact sequence `0 → ker ε → K₀ → B → 0`. -/
theorem shortExact :
    (ShortComplex.mk (kernel.ι P.ε) P.ε (kernel.condition P.ε)).ShortExact :=
  have := P.epi_ε
  { exact := ShortComplex.exact_kernel P.ε
    mono_f := inferInstanceAs (Mono (kernel.ι P.ε))
    epi_g := P.epi_ε }

variable [IsNoetherianRing R]

/-- **Finite generation of the homology of a resolved chain complex.** If `H_q(K_p)` is finitely
generated for `p + q ≤ n`, then `Hₙ(B)` is finitely generated. -/
theorem finite_homology {n : ℕ} : ∀ {B : ChainComplex (ModuleCat.{v} R) ℕ} (P : ChainResolution B),
    (∀ p q, p + q ≤ n → Module.Finite R ((P.K p).homology q)) → Module.Finite R (B.homology n) := by
  induction n with
  | zero =>
    intro B P h
    have := P.epi_ε
    have h₀ := h 0 0 le_rfl
    exact Module.Finite.of_surjective _
      ((ModuleCat.epi_iff_surjective _).1
        (HomologicalComplex.epi_homologyMap_of_epi_of_not_rel P.ε 0 (by simp)))
  | succ n ih =>
    intro B P h
    have h₁ : Module.Finite R ((kernel P.ε).homology n) :=
      ih P.tail fun p q hpq ↦ h (p + 1) q (by omega)
    exact finite_middle_of_exact (P.shortExact.homology_exact₃ (n + 1) n rfl)
      (h 0 (n + 1) (by omega)) h₁

/-- **Finite generation of the homology of the first term of a resolution.** If `Hₙ(B)` and the
image of `Hₙ(K₁) → Hₙ(K₀)` are finitely generated, and if `H_q(K_p)` is finitely generated for all
`p` and all `q < n`, then `Hₙ(K₀)` is finitely generated. -/
theorem finite_homology_zero {n : ℕ} (hB : Module.Finite R (B.homology n))
    (hd : Module.Finite R
      (LinearMap.range (HomologicalComplex.homologyMap (P.d 0) n).hom))
    (h : ∀ p q, q < n → Module.Finite R ((P.K p).homology q)) :
    Module.Finite R ((P.K 0).homology n) := by
  let Q := P.tail
  -- `Hₙ(K₁) → Hₙ(ker ε)` has finitely generated cokernel.
  have h₁ : Module.Finite R ((kernel P.ε).homology n ⧸
      LinearMap.range (HomologicalComplex.homologyMap Q.ε n).hom) := by
    rcases n with _ | m
    · have := Q.epi_ε
      rw [LinearMap.range_eq_top.2 ((ModuleCat.epi_iff_surjective _).1
        (HomologicalComplex.epi_homologyMap_of_epi_of_not_rel Q.ε 0 (by simp)))]
      infer_instance
    · have : Module.Finite R ((kernel Q.ε).homology m) :=
        Q.tail.finite_homology fun p q hpq ↦ h (p + 2) q (by omega)
      have hS := Q.shortExact.homology_exact₃ (m + 1) m rfl
      have hr : LinearMap.range (HomologicalComplex.homologyMap Q.ε (m + 1)).hom = LinearMap.ker
        (Q.shortExact.δ (m + 1) m rfl).hom := hS.moduleCat_range_eq_ker
      rw [hr]
      exact Module.Finite.equiv
        (Q.shortExact.δ (m + 1) m rfl).hom.quotKerEquivRange.symm
  have h₂ : Module.Finite R
      (LinearMap.range (HomologicalComplex.homologyMap (kernel.ι P.ε) n).hom) := by
    refine finite_range_of_finite_quotient _ _ h₁ ?_
    rw [← ModuleCat.hom_comp, ← HomologicalComplex.homologyMap_comp]
    exact (show Q.ε ≫ kernel.ι P.ε = P.d 0 from kernel.lift_ι _ _ _) ▸ hd
  have hS := P.shortExact.homology_exact₂ n
  have hr : LinearMap.range (HomologicalComplex.homologyMap (kernel.ι P.ε) n).hom =
    LinearMap.ker (HomologicalComplex.homologyMap P.ε n).hom := hS.moduleCat_range_eq_ker
  have : Module.Finite R (LinearMap.ker (HomologicalComplex.homologyMap P.ε n).hom) := hr ▸ h₂
  have : Module.Finite R (((P.K 0).homology n) ⧸
      LinearMap.ker (HomologicalComplex.homologyMap P.ε n).hom) :=
    Module.Finite.equiv (HomologicalComplex.homologyMap P.ε n).hom.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient
    (LinearMap.ker (HomologicalComplex.homologyMap P.ε n).hom)

end ChainResolution

end TopComb
