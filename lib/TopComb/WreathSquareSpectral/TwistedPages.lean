module

public import TopComb.WreathSquareSpectral.CoverCochains
public import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# The second page for a double cover by a sphere

Let `π : W → B` be the bundle with fibre `F` associated with a principal double cover `p : E → B`,
let `t` be the operation of `-1` on `H^s(F; 𝔽₂)` and let `w` be the characteristic class of `p`. The
homomorphism `u ↦ wⁿ u` from the invariant classes to `E₂^{n,s}` of the Serre spectral sequence is
`TopComb.WreathSquareSpectral.IsAssociatedBundle.powerClass`.

* For `n = 0` it is an isomorphism.
* If `n ≥ 1` and `Hⁱ(E; 𝔽₂) = 0` for `1 ≤ i ≤ n`, it is surjective and its kernel is the image of
  `1 + t`.
* If `E` has the cohomology of a sphere of dimension `N + 1 ≥ 1` and `H^{N+2}(B; 𝔽₂) = 0`, the
  column `N + 1` is isomorphic to the column `0`, and the columns `n > N + 1` are zero.

If every invariant class of `F` is the restriction of a class of `W`, the spectral sequence
collapses in both cases (`TopComb.WreathSquareSpectral.IsAssociatedBundle.degenerates_of_acyclic`,
`TopComb.WreathSquareSpectral.IsAssociatedBundle.degenerates_of_sphere`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial SSet TauCeti Module

namespace TopComb.WreathSquareSpectral

open Steenrod (LabelledInvolution firstVertex)
open Height (H Sing)

local notation "𝔽" => ZMod 2

/-! ### Invariants and norms -/

section Algebra

variable {M : Type} [AddCommGroup M] [Module 𝔽 M] (t : M →ₗ[𝔽] M)

/-- The invariant elements of an involution. -/
def fixedPart : Submodule 𝔽 M := LinearMap.ker (LinearMap.id + t)

/-- The image of `1 + t`. -/
def normPart : Submodule 𝔽 M := LinearMap.range (LinearMap.id + t)

variable {t}

theorem mem_fixedPart {u : M} : u ∈ fixedPart t ↔ t u = u :=
  ⟨fun h ↦ (eq_of_add_eq_zero' h).symm, fun h ↦ by
    change u + t u = 0
    rw [h, add_self_eq_zero']⟩

theorem mem_normPart {u : M} : u ∈ normPart t ↔ ∃ m, u = m + t m :=
  ⟨fun ⟨m, hm⟩ ↦ ⟨m, hm.symm⟩, fun ⟨m, hm⟩ ↦ ⟨m, hm.symm⟩⟩

theorem normPart_le_fixedPart (ht : ∀ m, t (t m) = m) : normPart t ≤ fixedPart t := by
  intro u hu
  obtain ⟨m, rfl⟩ := mem_normPart.1 hu
  rw [mem_fixedPart, map_add, ht, add_comm]

/-- The quotient by the elements `m + t m` has the same dimension as the space of the invariant
elements. -/
theorem nonempty_quotient_equiv (ht : ∀ m, t (t m) = m) :
    Nonempty ((M ⧸ normPart t) ≃ₗ[𝔽] fixedPart t) := by
  refine nonempty_linearEquiv_of_rank_eq ?_
  let f : fixedPart t →ₗ[𝔽] M ⧸ normPart t := (normPart t).mkQ ∘ₗ (fixedPart t).subtype
  have hf : LinearMap.ker f = (normPart t).submoduleOf (fixedPart t) := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    rfl
  have hr : LinearMap.range f = (fixedPart t).map (normPart t).mkQ := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have h₁ := LinearMap.rank_range_add_rank_ker f
  rw [hf, hr, (Submodule.submoduleOfEquivOfLe (normPart_le_fixedPart ht)).rank_eq] at h₁
  have h₂ := Submodule.rank_quotient_add_rank ((fixedPart t).map (normPart t).mkQ)
  rw [(Submodule.quotientQuotientEquivQuotient _ _ (normPart_le_fixedPart ht)).rank_eq,
    show Module.rank 𝔽 (M ⧸ fixedPart t) = Module.rank 𝔽 (normPart t) from
      (LinearMap.id + t).quotKerEquivRange.rank_eq] at h₂
  rw [← h₂, ← h₁, add_comm]

end Algebra

namespace IsAssociatedBundle

variable {E B F W : Type} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace F]
  [TopologicalSpace W] [MulAction ℤˣ E] [MulAction ℤˣ F] [ContinuousConstSMul ℤˣ F]
  [PathConnectedSpace E]
  {p : C(E, B)} {q : C(E × F, W)} {π : C(W, B)} (h : IsAssociatedBundle ℤˣ p q π)

variable (π) in
/-- The term `E₂^{n,s}` of the Serre spectral sequence of `π` with coefficients in `𝔽₂`. -/
abbrev SecondPage (n s : ℕ) : ModuleCat 𝔽 :=
  ((serreTower 𝔽 π).spectralSequence.page 2).X ((n : ℤ), (s : ℤ))

/-- The equivariant cocycle `fⁿ · u` for an invariant class `u`. -/
def powerCocycle (n s : ℕ) : fixedPart (fibreInvolution F s) →ₗ[𝔽]
    equivariantCocycles h.sheetInvolution (fibreInvolution F s) n :=
  (powerSmul h.sheetInvolution n ∘ₗ Submodule.subtype _).codRestrict _ fun u ↦
    ⟨(twist_powerSmul _ n u.1).trans (congrArg _ (mem_fixedPart.1 u.2)),
      valueCobd_powerSmul _ n u.1⟩

/-- **The homomorphism `u ↦ wⁿ u`** from the invariant classes of the fibre to `E₂^{n,s}`, where `w`
is the characteristic class of the double cover. -/
def powerClass (n s : ℕ) : fixedPart (fibreInvolution F s) →ₗ[𝔽] SecondPage π n s :=
  (h.pageEquiv 𝔽 n s).symm.toLinearMap ∘ₗ h.equivariantClass s n ∘ₗ h.powerCocycle n s

theorem powerClass_eq_zero_iff {n s : ℕ} (u : fixedPart (fibreInvolution F s)) :
    h.powerClass n s u = 0 ↔ IsEquivariantCobd h.sheetInvolution (fibreInvolution F s)
      (powerSmul h.sheetInvolution n u.1) :=
  (LinearEquiv.map_eq_zero_iff (h.pageEquiv 𝔽 n s).symm).trans (h.equivariantClass_eq_zero_iff _)

theorem exists_power {n s : ℕ} (hE : ∀ i < n, Subsingleton (H E (i + 1))) :
    ∀ c ∈ equivariantCocycles h.sheetInvolution (fibreInvolution F s) n,
      ∃ u, fibreInvolution F s u = u ∧ IsEquivariantCobd h.sheetInvolution (fibreInvolution F s)
        (c + powerSmul h.sheetInvolution n u) := fun _ hc ↦
  have : Nonempty ((Sing E) _⦋0⦌) :=
    ⟨pointSimplex E (Classical.choice PathConnectedSpace.nonempty)⟩
  exists_power_smul (fibreInvolution_involutive s) (constantCocycles_sing _)
    (fun i hi ↦ acyclicAt_sing (hE i hi) _) le_rfl hc.1 hc.2

/-- If `Hⁱ(E; 𝔽₂) = 0` for `1 ≤ i ≤ n`, every element of `E₂^{n,s}` is of the form `wⁿ u`. -/
theorem surjective_powerClass {n s : ℕ} (hE : ∀ i < n, Subsingleton (H E (i + 1))) :
    Function.Surjective (h.powerClass n s) := by
  intro x
  obtain ⟨c, hc⟩ := h.surjective_equivariantClass s n (h.pageEquiv 𝔽 n s x)
  obtain ⟨u, hu, hcu⟩ := h.exists_power hE c.1 c.2
  refine ⟨⟨u, mem_fixedPart.2 hu⟩, (LinearEquiv.symm_apply_eq _).2 ?_⟩
  rw [← hc]
  refine (eq_of_add_eq_zero' ((map_add (h.equivariantClass s n) _ _).symm.trans ?_)).symm
  exact (h.equivariantClass_eq_zero_iff _).2 hcu

/-- **The column `0`**: `u ↦ w⁰ u` is an isomorphism of the invariant classes with `E₂^{0,s}`. -/
def columnZeroEquiv (s : ℕ) : fixedPart (fibreInvolution F s) ≃ₗ[𝔽] SecondPage π 0 s :=
  LinearEquiv.ofBijective (h.powerClass 0 s)
    ⟨(injective_iff_map_eq_zero _).2 fun u hu ↦ by
      have h₁ := (h.powerClass_eq_zero_iff u).1 hu
      rw [powerSmul_zero] at h₁
      exact Subtype.ext (congrFun h₁
        (pointSimplex E (Classical.choice PathConnectedSpace.nonempty))),
    h.surjective_powerClass fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩

/-- **The kernel** of `u ↦ wⁿ u` for `n ≥ 1`, if `Hⁱ(E; 𝔽₂) = 0` for `1 ≤ i < n`: the classes
`m + t m`. -/
theorem powerClass_succ_eq_zero_iff {n s : ℕ} (hE : ∀ i < n, Subsingleton (H E (i + 1)))
    (u : fixedPart (fibreInvolution F s)) :
    h.powerClass (n + 1) s u = 0 ↔ ∃ m, u.1 = m + fibreInvolution F s m :=
  have : Nonempty ((Sing E) _⦋0⦌) :=
    ⟨pointSimplex E (Classical.choice PathConnectedSpace.nonempty)⟩
  (h.powerClass_eq_zero_iff u).trans (isEquivariantCobd_power_smul_iff
    (fibreInvolution_involutive s) (constantCocycles_sing _)
    (fun i hi ↦ acyclicAt_sing (hE i hi) _) (mem_fixedPart.1 u.2))

/-- **The columns `n ≥ 1`**, if `Hⁱ(E; 𝔽₂) = 0` for `1 ≤ i ≤ n`: a surjection `φ` of the invariant
classes onto a vector space `N` with kernel the classes `m + t m` induces an isomorphism
`E₂^{n,s} ≅ N` that maps `wⁿ u` to `φ u`. -/
theorem exists_columnEquiv {n s : ℕ} (hn : n ≠ 0) (hE : ∀ i < n, Subsingleton (H E (i + 1)))
    {N : Type} [AddCommGroup N] [Module 𝔽 N] (φ : fixedPart (fibreInvolution F s) →ₗ[𝔽] N)
    (hφ : Function.Surjective φ)
    (hφ₀ : ∀ u, φ u = 0 ↔ ∃ m, u.1 = m + fibreInvolution F s m) :
    ∃ e : SecondPage π n s ≃ₗ[𝔽] N, ∀ u, e (h.powerClass n s u) = φ u := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact exists_linearEquiv_of_ker_eq _ _ (h.surjective_powerClass hE) hφ fun u ↦
    (h.powerClass_succ_eq_zero_iff (fun i hi ↦ hE i (by omega)) u).trans (hφ₀ u).symm

/-! ### Covers by a sphere -/

/-- The space `E` has the cohomology of a sphere of dimension `N + 1`, and the cohomology of `B`
vanishes in degree `N + 2`. -/
structure IsSphereCover (E B : Type) [TopologicalSpace E] [TopologicalSpace B] (N : ℕ) : Prop where
  low : ∀ i < N, Subsingleton (H E (i + 1))
  top : finrank 𝔽 (H E (N + 1)) = 1
  high : ∀ i > N, Subsingleton (H E (i + 1))
  base : Subsingleton (H B (N + 2))

omit [PathConnectedSpace E] in
/-- Equivariant cocycles of high degrees are coboundaries of equivariant cochains. -/
theorem isEquivariantCobd_of_sphere {N : ℕ} (hE : IsSphereCover E B N) {n s : ℕ} (hn : N + 1 < n) :
    ∀ c ∈ equivariantCocycles h.sheetInvolution (fibreInvolution F s) n,
      IsEquivariantCobd h.sheetInvolution (fibreInvolution F s) c := fun _ hc ↦ by
  obtain ⟨g, hg, hg'⟩ := h.exists_stepPower_eq_cobd hE.base
  exact isEquivariantCobd_of_lt (fibreInvolution_involutive s)
    (fun i hi ↦ acyclicAt_sing (hE.high i hi) _) hg hg' hn hc.1 hc.2

include h in
/-- **The columns `n > N + 1`** are zero. -/
theorem subsingleton_page {N : ℕ} (hE : IsSphereCover E B N) {n s : ℕ} (hn : N + 1 < n) :
    Subsingleton (SecondPage π n s) := by
  refine ⟨fun x y ↦ (h.pageEquiv 𝔽 n s).injective ?_⟩
  have key (x) : x = (0 : (h.fibreSystem 𝔽 s).cohomology n) := by
    obtain ⟨c, rfl⟩ := h.surjective_equivariantClass s n x
    exact (h.equivariantClass_eq_zero_iff c).2 (h.isEquivariantCobd_of_sphere hE hn c.1 c.2)
  exact (key _).trans (key _).symm

include h in
/-- **The column `N + 1`** is isomorphic to the space of the invariant classes. -/
theorem nonempty_topColumnEquiv {N : ℕ} (hE : IsSphereCover E B N) (s : ℕ) :
    Nonempty (SecondPage π (N + 1) s ≃ₗ[𝔽] fixedPart (fibreInvolution F s)) := by
  obtain ⟨V⟩ := nonempty_topEvaluation_sing h.sheetInvolution (fibreInvolution F s) hE.top
  have ht := fibreInvolution_involutive (F := F) s
  have hstep (c : (Sing E) _⦋N + 1⦌ → FibreCohomology F s)
      (hc : twist h.sheetInvolution (fibreInvolution F s) _ c = c)
      (hd : valueCobd _ _ _ c = 0) : IsEquivariantCobd h.sheetInvolution (fibreInvolution F s)
        (stepMul h.sheetInvolution _ c) :=
    h.isEquivariantCobd_of_sphere hE (Nat.lt_succ_self _) _
      ⟨(twist_stepMul _ _).trans (congrArg _ hc),
        (valueCobd_stepMul _ _).trans ((congrArg _ hd).trans (map_zero _))⟩
  let ψ : FibreCohomology F s →ₗ[𝔽]
      equivariantCocycles h.sheetInvolution (fibreInvolution F s) (N + 1) :=
    V.normCochain.codRestrict _ fun m ↦ ⟨V.twist_normCochain ht m, V.cobd_normCochain m⟩
  have hψ : Function.Surjective (h.equivariantClass s (N + 1) ∘ₗ ψ) := by
    intro x
    obtain ⟨c, rfl⟩ := h.surjective_equivariantClass s (N + 1) x
    obtain ⟨m, hm⟩ := V.exists_normCochain ht c.2.1 c.2.2 (hstep c.1 c.2.1 c.2.2)
    refine ⟨m, (eq_of_add_eq_zero' ?_).symm⟩
    rw [LinearMap.comp_apply, ← map_add]
    exact (h.equivariantClass_eq_zero_iff _).2 hm
  obtain ⟨e, -⟩ := exists_linearEquiv_of_ker_eq _ (normPart (fibreInvolution F s)).mkQ hψ
    (Submodule.mkQ_surjective _) fun m ↦ (h.equivariantClass_eq_zero_iff (ψ m)).trans
      ((V.isEquivariantCobd_normCochain_iff ht hstep m).trans
        (mem_normPart.symm.trans (Submodule.Quotient.mk_eq_zero _).symm))
  obtain ⟨e'⟩ := nonempty_quotient_equiv ht
  exact ⟨h.pageEquiv 𝔽 (N + 1) s ≪≫ₗ e ≪≫ₗ e'⟩

/-! ### Collapse -/

include h in
/-- **Collapse** for a double cover by a space with the cohomology of a point. -/
theorem degenerates_of_acyclic (e₀ : E) (hE : ∀ i, Subsingleton (H E (i + 1)))
    (hr : ∀ (s : ℕ) (u : FibreCohomology F s), fibreInvolution F s u = u →
      ∃ w, TopCat.singularCohomologyMap (R := ModuleCat.of 𝔽 𝔽) (k := 𝔽)
        (M := ModuleCat.of 𝔽 𝔽) (TopCat.ofHom (fibreMap q e₀)) s w = u) :
    (serreTower 𝔽 π).Degenerates :=
  degenerates_iff_columnDegenerates.2 fun n ↦
    h.columnDegenerates_of_power e₀ n hr fun _ ↦ h.exists_power fun i _ ↦ hE i

include h in
/-- **Collapse** for a double cover by a space with the cohomology of a sphere. -/
theorem degenerates_of_sphere (e₀ : E) {N : ℕ} (hE : IsSphereCover E B N)
    (hr : ∀ (s : ℕ) (u : FibreCohomology F s), fibreInvolution F s u = u →
      ∃ w, TopCat.singularCohomologyMap (R := ModuleCat.of 𝔽 𝔽) (k := 𝔽)
        (M := ModuleCat.of 𝔽 𝔽) (TopCat.ofHom (fibreMap q e₀)) s w = u) :
    (serreTower 𝔽 π).Degenerates :=
  degenerates_iff_columnDegenerates.2 fun n ↦ by
    rcases le_or_gt n N with hn | hn
    · exact h.columnDegenerates_of_power e₀ n hr fun _ ↦
        h.exists_power fun i hi ↦ hE.low i (by omega)
    · exact columnDegenerates_of_vanish π n fun m hm _ ↦ h.subsingleton_page hE (by omega)

end IsAssociatedBundle

end TopComb.WreathSquareSpectral
