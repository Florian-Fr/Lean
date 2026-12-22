module

public import TopComb.Index.EquivHopf.ManifoldOpen
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# Smooth equivariant perturbation families with support control

A bump around a free point gives a family of equivariant translations,
linear in its parameters and zero outside a prescribed invariant open
set. Combining finitely many such translations gives the parameter
directions needed for transversality on a compact free set.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ContDiff Manifold

namespace TopComb.EquivHopf

variable {X E V : Type*} [TopologicalSpace X] [T2Space X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {G : Type*} [Group G] [Fintype G]
  (τ : G →* Equiv.Perm X) (hτ : ∀ g, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (τ g))
  (ρ : G →* (V ≃L[ℝ] V))

local notation "D" => 𝓘(ℝ, E)
local notation "T" => 𝓘(ℝ, V)

include hτ

/-- Interpolation on one free orbit. Each parameter acts by translation on
a neighbourhood of the specified point and makes no change outside W. -/
theorem exists_equivariant_linear_shift {x : X} (hx : ∀ g, τ g x = x → g = 1)
    {W : Set X} (hw : IsOpen W) (hW : ∀ g y, y ∈ W → τ g y ∈ W) (hxW : x ∈ W) :
    ∃ (U : Set X) (A : X → V →L[ℝ] V), IsOpen U ∧ x ∈ U ∧
      ContMDiff (ModelWithCorners.prod T D) T ∞ (fun p : V × X => A p.2 p.1) ∧
      (∀ v g y, A (τ g y) v = ρ g (A y v)) ∧
      (∀ v y, ‖A y v‖ ≤ ∑ g, ‖ρ g v‖) ∧
      (∀ v, ∀ y ∈ U, A y v = v) ∧ (∀ v, ∀ y ∉ W, A y v = 0) := by
  classical
  let B : Set X := (fun g => τ g⁻¹ x) '' {g | g ≠ 1}
  have hB : IsClosed B := ((Set.toFinite _).image _).isClosed
  have hbx : x ∈ Bᶜ := by
    rintro ⟨g, hg, he⟩
    exact inv_ne_one.mpr hg (hx _ he)
  obtain ⟨β, -, hβ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := D) x).mem_iff.mp
    ((hB.isOpen_compl.inter hw).mem_nhds ⟨hbx, hxW⟩)
  have h : ∀ᶠ y in 𝓝 x, ∀ g : G, g ≠ 1 → β (τ g⁻¹ y) = 0 := by
    refine eventually_all.mpr fun g => ?_
    by_cases hg : g = 1
    · exact Eventually.of_forall fun _ h' => (h' hg).elim
    have hn : τ g⁻¹ x ∉ tsupport β := fun h => (hβ h).1 ⟨g, hg, rfl⟩
    have hh := (hτ g⁻¹).continuous.continuousAt.eventually
      (p := fun z => β z = 0) (notMem_tsupport_iff_eventuallyEq.mp hn)
    exact hh.mono fun _ he _ => he
  obtain ⟨U, hu, ho, hxU⟩ := mem_nhds_iff.mp (β.eventuallyEq_one.and h)
  let A (y : X) : V →L[ℝ] V := ∑ g, β (τ g⁻¹ y) • (ρ g).toContinuousLinearMap
  have hA (y : X) (v : V) : A y v = ∑ g, β (τ g⁻¹ y) • ρ g v := by
    simp [A]
  refine ⟨U, A, ho, hxU, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hA]
    exact ContMDiff.sum fun g _ =>
      ((β.contMDiff.comp (hτ g⁻¹)).comp contMDiff_snd).smul
        ((ρ g).contDiff.contMDiff.comp contMDiff_fst)
  · intro v g y
    simp only [hA, map_sum, map_smul]
    symm
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun k => ?_
    have h1 : τ (g * k)⁻¹ (τ g y) = τ k⁻¹ y := by
      rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    have h2 : ρ (g * k) v = ρ g (ρ k v) := by rw [map_mul]; rfl
    simp only [Equiv.coe_mulLeft, h1, h2]
  · intro v y
    rw [hA]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ => ?_)
    rw [norm_smul, Real.norm_of_nonneg β.nonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) β.le_one
  · intro v y hy
    have hy₁ : β y = 1 := (hu hy).1
    rw [hA, Finset.sum_eq_single (1 : G)]
    · simp [hy₁]; rfl
    · intro g _ hg
      rw [(hu hy).2 g hg, zero_smul]
    · simp
  · intro v y hy
    rw [hA]
    refine Finset.sum_eq_zero fun g _ => ?_
    have hn : τ g⁻¹ y ∉ tsupport β := by
      intro h
      have hh := hW g _ (hβ h).2
      rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one] at hh
      exact hy hh
    rw [notMem_tsupport_iff_eventuallyEq.mp hn |>.eq_of_nhds, Pi.zero_apply, zero_smul]

/-- Localized equivariant shifts for a norm-preserving action.
The shift vanishes outside the given invariant open set. -/
theorem exists_equivariant_manifold_shift_supported (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖)
    {x : X} (hx : ∀ g, τ g x = x → g = 1)
    {W : Set X} (hw : IsOpen W) (hW : ∀ g y, y ∈ W → τ g y ∈ W) (hxW : x ∈ W) :
    ∃ (U : Set X) (L : V → X → V), IsOpen U ∧ x ∈ U ∧
      ContMDiff (ModelWithCorners.prod T D) T ∞ (Function.uncurry L) ∧
      (∀ v g y, L v (τ g y) = ρ g (L v y)) ∧
      (∀ v y, ‖L v y‖ ≤ Fintype.card G * ‖v‖) ∧
      (∀ v, ∀ y ∈ U, L v y = v) ∧ (∀ v, ∀ y ∉ W, L v y = 0) := by
  obtain ⟨U, A, ho, hxU, hA, he, hb, ht, hz⟩ :=
    exists_equivariant_linear_shift τ hτ ρ hx hw hW hxW
  exact ⟨U, fun v y => A y v, ho, hxU, hA, he, fun v y => by simpa [hρ] using hb v y, ht, hz⟩

/-- A compact set of free points admits a finite-dimensional smooth
equivariant perturbation family with surjective parameter derivative on
an open neighbourhood. The family agrees with f outside W. -/
theorem exists_equivariant_submersion_family_supported
    {f : X → V} (hf : ContMDiff D T ∞ f) (he : ∀ g x, f (τ g x) = ρ g (f x))
    {K : Set X} (hK : IsCompact K) (hfree : ∀ x ∈ K, ∀ g, τ g x = x → g = 1)
    {W : Set X} (hw : IsOpen W) (hW : ∀ g y, y ∈ W → τ g y ∈ W) (hKW : K ⊆ W) :
    ∃ n : ℕ, ∃ (F : (Fin n → V) × X → V) (U : Set X), IsOpen U ∧ K ⊆ U ∧ U ⊆ W ∧
      ContMDiff ((𝓘(ℝ, Fin n → V)).prod D) T ∞ F ∧
      (∀ p g x, F (p, τ g x) = ρ g (F (p, x))) ∧ (∀ x, F (0, x) = f x) ∧
      (∀ p x, x ∈ U → Function.Surjective (fderiv ℝ (fun q => F (q, x)) p)) ∧
      (∀ p, ∀ x ∉ W, F (p, x) = f x) ∧
      (∀ p x, ‖F (p, x) - f x‖ ≤ ∑ i, ∑ g, ‖ρ g (p i)‖) := by
  classical
  choose B A ho hx ha heq hb ht hz using fun x : K =>
    exists_equivariant_linear_shift τ hτ ρ (hfree x x.2) hw hW (hKW x.2)
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover B ho fun x h =>
    mem_iUnion.mpr ⟨⟨x, h⟩, hx ⟨x, h⟩⟩
  let j : Fin s.card → K := fun i => (s.equivFin.symm i).val
  let U := (⋃ i, B (j i)) ∩ W
  let L (x : X) : (Fin s.card → V) →L[ℝ] V :=
    ∑ i, (A (j i) x).comp (ContinuousLinearMap.proj i)
  have hL (x : X) (p : Fin s.card → V) : L x p = ∑ i, A (j i) x (p i) := by simp [L]
  let F (z : (Fin s.card → V) × X) := f z.2 + L z.2 z.1
  refine ⟨s.card, F, U, (isOpen_iUnion fun i => ho (j i)).inter hw, ?_, inter_subset_right,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x h
    obtain ⟨y, hy, hyx⟩ := mem_iUnion₂.mp (hs h)
    refine ⟨mem_iUnion.mpr ⟨s.equivFin ⟨y, hy⟩, ?_⟩, hKW h⟩
    simpa [j] using hyx
  · simp only [F, hL]
    refine (hf.comp contMDiff_snd).add (ContMDiff.sum fun i _ => ?_)
    let π : (Fin s.card → V) →L[ℝ] V := ContinuousLinearMap.proj i
    exact (ha (j i)).comp ((π.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  · intro p g x
    simp only [F, hL, he, heq, map_add, map_sum]
  · intro x
    simp [F]
  · intro p x h
    have hd : HasFDerivAt (fun q => F (q, x)) (L x) p := (L x).hasFDerivAt.const_add (f x)
    rw [hd.fderiv]
    obtain ⟨i, hi⟩ := mem_iUnion.mp h.1
    intro v
    refine ⟨Pi.single i v, ?_⟩
    rw [hL, Finset.sum_eq_single i]
    · rw [Pi.single_eq_same, ht _ _ _ hi]
    · intro k _ hk
      rw [Pi.single_eq_of_ne hk, map_zero]
    · simp
  · intro p x h
    simp [F, hL, hz _ _ _ h]
  · intro p x
    simp only [F, add_sub_cancel_left, hL]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hb _ _ _)

/-- Smooth equivariant perturbations with surjective parameter derivative
near a compact free set, for any continuous linear representation. -/
theorem exists_equivariant_submersion_family
    {f : X → V} (hf : ContMDiff D T ∞ f) (he : ∀ g x, f (τ g x) = ρ g (f x))
    {K : Set X} (hK : IsCompact K) (hfree : ∀ x ∈ K, ∀ g, τ g x = x → g = 1) :
    ∃ n : ℕ, ∃ (F : (Fin n → V) × X → V) (U : Set X), IsOpen U ∧ K ⊆ U ∧
      ContMDiff ((𝓘(ℝ, Fin n → V)).prod D) T ∞ F ∧
      (∀ p g x, F (p, τ g x) = ρ g (F (p, x))) ∧ (∀ x, F (0, x) = f x) ∧
      ∀ p x, x ∈ U → Function.Surjective (fderiv ℝ (fun q => F (q, x)) p) := by
  obtain ⟨n, F, U, ho, hu, -, hF, heq, h₀, hd, -⟩ :=
    exists_equivariant_submersion_family_supported τ hτ ρ hf he hK hfree isOpen_univ
      (fun _ _ _ => mem_univ _) (subset_univ _)
  exact ⟨n, F, U, ho, hu, hF, heq, h₀, hd⟩

end TopComb.EquivHopf
