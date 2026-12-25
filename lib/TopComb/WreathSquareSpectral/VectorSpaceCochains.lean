module

public import TopComb.WreathSquareSpectral.InvolutionPowers
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Cochains with values in a vector space

For cochains of a simplicial set with values in an `𝔽₂`-vector space `M`, possibly of infinite
dimension, the vanishing of the cohomology follows from the case `M = 𝔽₂`
(`TopComb.WreathSquareSpectral.acyclicAt_of_field`). If `H^{n+1}(K; 𝔽₂)` has dimension one, the
evaluation at a cycle is an isomorphism `H^{n+1}(K; M) ≅ M`
(`TopComb.WreathSquareSpectral.nonempty_topEvaluation`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite Simplicial SSet TauCeti

namespace TopComb.WreathSquareSpectral

open Steenrod (LabelledInvolution firstVertex)

local notation "𝔽" => ZMod 2

variable {K : SSet.{0}} {M : Type} [AddCommGroup M] [Module 𝔽 M]

variable (K) in
/-- The boundary of the simplicial chains with coefficients in `𝔽₂`. -/
def chainBoundary (n : ℕ) : (K _⦋n + 1⦌ →₀ 𝔽) →ₗ[𝔽] (K _⦋n⦌ →₀ 𝔽) :=
  Finsupp.linearCombination 𝔽 fun σ ↦ ∑ i : Fin (n + 2), Finsupp.single (K.δ i σ) 1

/-- The extension of a cochain to the chains. -/
abbrev extend {n : ℕ} (c : K _⦋n⦌ → M) : (K _⦋n⦌ →₀ 𝔽) →ₗ[𝔽] M := Finsupp.linearCombination 𝔽 c

theorem extend_single {n : ℕ} (c : K _⦋n⦌ → M) (σ : K _⦋n⦌) :
    extend c (Finsupp.single σ 1) = c σ := by
  rw [Finsupp.linearCombination_single, one_smul]

/-- Linear maps on the chains are equal if they agree on the simplices. -/
theorem chains_ext {N : Type} [AddCommGroup N] [Module 𝔽 N] {n : ℕ}
    {f g : (K _⦋n⦌ →₀ 𝔽) →ₗ[𝔽] N} (h : ∀ σ, f (Finsupp.single σ 1) = g (Finsupp.single σ 1)) :
    f = g := Finsupp.lhom_ext' fun σ ↦ LinearMap.ext_ring (h σ)

theorem extend_add {n : ℕ} (c d : K _⦋n⦌ → M) (z : K _⦋n⦌ →₀ 𝔽) :
    extend (c + d) z = extend c z + extend d z := by
  refine LinearMap.congr_fun (g := extend c + extend d) (chains_ext fun σ ↦ ?_) z
  rw [LinearMap.add_apply, extend_single, extend_single, extend_single]
  rfl

theorem extend_smul {n : ℕ} (r : 𝔽) (c : K _⦋n⦌ → M) (z : K _⦋n⦌ →₀ 𝔽) :
    extend (r • c) z = r • extend c z := by
  refine LinearMap.congr_fun (g := r • extend c) (chains_ext fun σ ↦ ?_) z
  rw [LinearMap.smul_apply, extend_single, extend_single]
  rfl

theorem extend_zero {n : ℕ} (z : K _⦋n⦌ →₀ 𝔽) : extend (0 : K _⦋n⦌ → M) z = 0 :=
  LinearMap.congr_fun (g := 0) (chains_ext fun σ ↦ extend_single _ σ) z

/-- The linear map on the chains with given values on the simplices. -/
theorem extend_eval {n : ℕ} (f : (K _⦋n⦌ →₀ 𝔽) →ₗ[𝔽] M) (z : K _⦋n⦌ →₀ 𝔽) :
    extend (fun σ ↦ f (Finsupp.single σ 1)) z = f z :=
  LinearMap.congr_fun (chains_ext fun σ ↦ extend_single _ σ) z

theorem extend_comp_linear {N : Type} [AddCommGroup N] [Module 𝔽 N] (f : M →ₗ[𝔽] N) {n : ℕ}
    (c : K _⦋n⦌ → M) (z : K _⦋n⦌ →₀ 𝔽) : extend (f ∘ c) z = f (extend c z) :=
  LinearMap.congr_fun (g := f ∘ₗ extend c) (chains_ext fun σ ↦ by
    rw [LinearMap.comp_apply, extend_single, extend_single]
    rfl) z

theorem chain_eq_zero {n : ℕ} {z : K _⦋n⦌ →₀ 𝔽} (h : ∀ c : K _⦋n⦌ → 𝔽, extend c z = 0) : z = 0 :=
  Finsupp.ext fun σ ↦ (extend_eval (Finsupp.lapply σ) z).symm.trans (h _)

theorem eq_zero_or_one (x : 𝔽) : x = 0 ∨ x = 1 := (by decide : ∀ x : 𝔽, x = 0 ∨ x = 1) x

theorem extend_chainBoundary {n : ℕ} (c : K _⦋n⦌ → M) (z : K _⦋n + 1⦌ →₀ 𝔽) :
    extend c (chainBoundary K n z) = extend (valueCobd K M n c) z := by
  refine LinearMap.congr_fun (f := extend c ∘ₗ chainBoundary K n) (chains_ext fun σ ↦ ?_) z
  change extend c (chainBoundary K n (Finsupp.single σ 1)) =
    extend (valueCobd K M n c) (Finsupp.single σ 1)
  rw [extend_single, chainBoundary, Finsupp.linearCombination_single, one_smul, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ extend_single c _

theorem eq_of_extend_eq {n : ℕ} {c d : K _⦋n⦌ → M} (h : ∀ z, extend c z = extend d z) : c = d :=
  funext fun σ ↦ by rw [← extend_single c, h, extend_single]

theorem extend_eq_zero {n : ℕ} {c : K _⦋n + 1⦌ → M} (hc : valueCobd K M _ c = 0)
    {z : K _⦋n + 1⦌ →₀ 𝔽} (hz : z ∈ LinearMap.range (chainBoundary K (n + 1))) :
    extend c z = 0 := by
  obtain ⟨y, rfl⟩ := hz
  rw [extend_chainBoundary, hc, extend_zero]

/-- A cochain that vanishes on the cycles is a coboundary. -/
theorem exists_cobd_of_vanish {n : ℕ} {c : K _⦋n + 1⦌ → M}
    (h : ∀ z, chainBoundary K n z = 0 → extend c z = 0) : ∃ w, valueCobd K M n w = c := by
  let g := chainBoundary K n
  let f₀ : LinearMap.range g →ₗ[𝔽] M :=
    (LinearMap.ker g).liftQ (extend c) (fun z hz ↦ h z hz) ∘ₗ g.quotKerEquivRange.symm.toLinearMap
  obtain ⟨f, hf⟩ := f₀.exists_extend
  have hf' (z : K _⦋n + 1⦌ →₀ 𝔽) : f (g z) = extend c z := by
    have h₁ : f (g z) = f₀ ⟨g z, z, rfl⟩ := LinearMap.congr_fun hf ⟨g z, z, rfl⟩
    have h₂ : g.quotKerEquivRange.symm ⟨g z, z, rfl⟩ = (LinearMap.ker g).mkQ z :=
      (LinearEquiv.symm_apply_eq _).2 rfl
    exact h₁.trans (congrArg ((LinearMap.ker g).liftQ (extend c) fun z hz ↦ h z hz) h₂)
  refine ⟨fun σ ↦ f (Finsupp.single σ 1), eq_of_extend_eq fun z ↦ ?_⟩
  rw [← extend_chainBoundary, ← hf', extend_eval]

/-- A cycle on which all cocycles with values in `𝔽₂` vanish is a boundary. -/
theorem mem_range_of_vanish {n : ℕ} {z : K _⦋n + 1⦌ →₀ 𝔽}
    (h : ∀ c : K _⦋n + 1⦌ → 𝔽, valueCobd K 𝔽 _ c = 0 → extend c z = 0) :
    z ∈ LinearMap.range (chainBoundary K (n + 1)) := by
  by_contra hz
  obtain ⟨f, hf, hf'⟩ := Submodule.exists_le_ker_of_notMem hz
  refine hf ((extend_eval f z).symm.trans (h _ (eq_of_extend_eq fun y ↦ ?_)))
  rw [← extend_chainBoundary, extend_eval, extend_zero]
  exact hf' ⟨y, rfl⟩

/-- **Vanishing of the cohomology with coefficients in a vector space.** -/
theorem acyclicAt_of_field {n : ℕ} (h : AcyclicAt K 𝔽 n) : AcyclicAt K M n := fun c hc ↦
  exists_cobd_of_vanish fun z hz ↦ extend_eq_zero hc (mem_range_of_vanish fun a ha ↦ by
    obtain ⟨b, rfl⟩ := h a ha
    rw [← extend_chainBoundary, hz, map_zero])

/-- **The top degree.** If every cocycle of degree `n + 1` with values in `𝔽₂` is a coboundary or
cohomologous to a cocycle `a` that is not a coboundary, there is an evaluation
`H^{n+1}(K; M) ≅ M`, for every vector space `M`. -/
theorem nonempty_topEvaluation (I : LabelledInvolution K) (t : M →ₗ[𝔽] M) {n : ℕ}
    {a : K _⦋n + 1⦌ → 𝔽} (ha : valueCobd K 𝔽 _ a = 0) (ha' : ¬∃ w, valueCobd K 𝔽 n w = a)
    (h : ∀ c, valueCobd K 𝔽 _ c = 0 →
      (∃ w, valueCobd K 𝔽 n w = c) ∨ ∃ w, valueCobd K 𝔽 n w = c + a) :
    Nonempty (TopEvaluation I t n) := by
  obtain ⟨z, hz, hz'⟩ : ∃ z, chainBoundary K n z = 0 ∧ extend a z = 1 := by
    by_contra! H
    refine ha' (exists_cobd_of_vanish fun z hz ↦ ?_)
    exact (eq_zero_or_one (extend a z)).resolve_right (H z hz)
  have hb {N : Type} [AddCommGroup N] [Module 𝔽 N] (w : K _⦋n⦌ → N) {y : K _⦋n + 1⦌ →₀ 𝔽}
      (hy : chainBoundary K n y = 0) : extend (valueCobd K N n w) y = 0 := by
    rw [← extend_chainBoundary, hy, map_zero]
  have key (y : K _⦋n + 1⦌ →₀ 𝔽) (hy : chainBoundary K n y = 0) :
      y + extend a y • z ∈ LinearMap.range (chainBoundary K (n + 1)) := by
    refine mem_range_of_vanish fun c hc ↦ ?_
    have hy' : chainBoundary K n (y + extend a y • z) = 0 := by
      rw [map_add, map_smul, hy, hz, smul_zero, add_zero]
    have h₀ : extend a (y + extend a y • z) = 0 := by
      rw [map_add, map_smul, hz', smul_eq_mul, mul_one]
      exact add_self_eq_zero' _
    rcases h c hc with ⟨w, rfl⟩ | ⟨w, hw⟩
    · exact hb w hy'
    · have h₁ := hb w hy'
      rw [hw] at h₁
      rwa [extend_add, h₀, add_zero] at h₁
  have hτ {N : Type} [AddCommGroup N] [Module 𝔽 N] {m : ℕ} (c : K _⦋m⦌ → N)
      (y : K _⦋m⦌ →₀ 𝔽) : extend c (Finsupp.lmapDomain 𝔽 𝔽 (I.map.app (op ⦋m⦌)) y) =
        extend (c ∘ I.map.app (op ⦋m⦌)) y :=
    Finsupp.linearCombination_mapDomain (v' := c) 𝔽 _ y
  have hz₁ : chainBoundary K n (Finsupp.lmapDomain 𝔽 𝔽 (I.map.app _) z) = 0 := by
    refine chain_eq_zero fun c ↦ ?_
    rw [extend_chainBoundary, hτ, ← valueCobd_comp_map, hb _ hz]
  have hz₂ : extend a (Finsupp.lmapDomain 𝔽 𝔽 (I.map.app _) z) = 1 := by
    rw [hτ]
    refine (eq_zero_or_one _).resolve_left fun h₁ ↦ ha' ?_
    have hc : valueCobd K 𝔽 _ (a ∘ I.map.app (op ⦋n + 1⦌)) = 0 := by
      rw [valueCobd_comp_map, ha]; rfl
    rcases h _ hc with ⟨w, hw⟩ | ⟨w, hw⟩
    · refine ⟨w ∘ I.map.app (op ⦋n⦌), ?_⟩
      rw [valueCobd_comp_map, hw]
      exact funext fun σ ↦ congrArg a (I.map_map_app σ)
    · have h₂ := hb w hz
      rw [hw] at h₂
      rw [extend_add, h₁, hz'] at h₂
      exact absurd h₂ (by decide)
  have hc {c : K _⦋n + 1⦌ → M} (hc : valueCobd K M _ c = 0) {y : K _⦋n + 1⦌ →₀ 𝔽}
      (hy : chainBoundary K n y = 0) : extend c y = extend a y • extend c z := by
    have h₁ := extend_eq_zero hc (key y hy)
    rw [map_add, map_smul] at h₁
    exact eq_of_add_eq_zero' h₁
  exact ⟨{
    eval :=
      { toFun c := extend c z
        map_add' c d := extend_add c d z
        map_smul' r c := extend_smul r c z }
    lift := LinearMap.pi fun σ ↦ LinearMap.lsmul 𝔽 M (a σ)
    cobd_lift m := (valueCobd_const (n + 1) a m).trans (by
      rw [ha]
      exact funext fun _ ↦ zero_smul 𝔽 m)
    eval_lift m := (extend_comp_linear (LinearMap.toSpanSingleton 𝔽 M m) a z).trans (by
      rw [hz', LinearMap.toSpanSingleton_apply_one])
    eval_cobd w := hb w hz
    eval_twist c hc' := by
      change extend (t ∘ (c ∘ I.map.app (op ⦋n + 1⦌))) z = t (extend c z)
      rw [extend_comp_linear, ← hτ, hc hc' hz₁, hz₂, one_smul]
    exists_cobd c hc' h₁ := exists_cobd_of_vanish fun y hy ↦ by
      rw [hc hc' hy]
      exact (congrArg _ h₁).trans (smul_zero _) }⟩

end TopComb.WreathSquareSpectral
