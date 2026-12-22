module

public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel
public import TauCeti.Geometry.Manifold.Sard.Basic
import TauCeti.Geometry.Manifold.ChartedSpace
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Chapter 1. Cutting out a free manifold with boundary

The regular neighbourhood part of Lemma 1.18. For a finite smooth action, add
the translates of a smooth function separating the prescribed closed set from
the complement of an open set. A regular sublevel is a compact free manifold
with boundary. There is no triangulation assumption.
-/

@[expose] public section

open Module Set TauCeti
open scoped Manifold ContDiff

namespace KushkuleyBalanov

variable {E M G : Type*} [Group G] [Finite G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (τ : G →* Equiv.Perm M) (hτ : ∀ g, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (τ g))
  {K W : Set M} (hc : IsClosed K) (hK : ∀ g x, x ∈ K → τ g x ∈ K)
  (ho : IsOpen W) (hKW : K ⊆ W)

include hτ hc hK ho hKW in
/-- An invariant regular cut between K and the complement of W. The given
neighbourhood W need not be invariant. -/
theorem exists_invariant_regular_cut :
    ∃ (f : M → ℝ) (a : ℝ), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f ∧
      IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f a ∧ (∀ g x, f (τ g x) = f x) ∧
      (∀ x ∈ K, a < f x) ∧ (∀ x ∉ W, f x < a) := by
  classical
  let := Fintype.ofFinite G
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_lindelof E M
  obtain ⟨u, hu, hb, h0, h1⟩ := exists_contMDiff_zero_iff_one_iff_of_isClosed
    (n := ⊤) 𝓘(ℝ, E) ho.isClosed_compl hc (disjoint_compl_left.mono_right hKW)
  let f := fun x => ∑ g, u (τ g x)
  have hsm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f := ContMDiff.sum fun g _ => hu.comp (hτ g)
  let c : ℝ := Fintype.card G
  obtain ⟨a, ha, hra⟩ := (hsm.dense_isRegularValue (by simp)).inter_open_nonempty
    (Ioo (c - 1) c) isOpen_Ioo (nonempty_Ioo.mpr (by linarith))
  refine ⟨f, a, hsm, hra, ?_, ?_, ?_⟩
  · intro g x
    refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun b => ?_
    rw [Equiv.coe_mulRight, map_mul]
    rfl
  · intro x hx
    have hx' (g : G) : u (τ g x) = 1 := (h1 _).mp (hK g x hx)
    simpa [f, hx', c] using ha.2
  · intro x hx
    have hz : u (τ 1 x) = 0 := by rw [map_one]; exact (h0 x).mp hx
    have hle : f x + 1 ≤ c := by
      calc
        f x + 1 = ∑ g : G, (u (τ g x) + if g = 1 then (1 : ℝ) else 0) := by
          simp [Finset.sum_add_distrib, f]
        _ ≤ ∑ _ : G, (1 : ℝ) := by
          refine Finset.sum_le_sum fun g _ => ?_
          by_cases hg : g = 1
          · simp only [hg, hz, ite_true, zero_add, le_refl]
          · simpa only [ite_eq_right hg, add_zero] using (hb ⟨τ g x, rfl⟩).2
        _ = c := by simp [c]
    linarith [ha.1]


include hτ hc hK ho hKW in
/-- **Lemma 1.18, regular cut.** The free complement of an arbitrarily small
invariant open neighbourhood of K is a compact smooth manifold with boundary.
The boundary is the regular level, and the inclusion is smooth. -/
theorem lemma_1_18_regular_cut {n : ℕ} (hn : finrank ℝ E = n + 1)
    (hfree : ∀ x ∉ K, ∀ g, τ g x = x → g = 1) :
    ∃ (f : M → ℝ) (a : ℝ), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f ∧
      IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f a ∧ (∀ g x, f (τ g x) = f x) ∧
      IsOpen {x | a < f x} ∧ K ⊆ {x | a < f x} ∧ closure {x | a < f x} ⊆ W ∧
      IsCompact {x | f x ≤ a} ∧ (∀ x, f x ≤ a → ∀ g, τ g x = x → g = 1) ∧
      ∃ _ : ChartedSpace (EuclideanHalfSpace (n + 1)) {x | f x ≤ a},
        IsManifold (𝓡∂ (n + 1)) ∞ {x | f x ≤ a} ∧
        ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, E) ∞ (Subtype.val : {x | f x ≤ a} → M) ∧
        (𝓡∂ (n + 1)).boundary {x | f x ≤ a} = {x : {x | f x ≤ a} | f x = a} := by
  obtain ⟨f, a, hf, hr, he, hlt, hgt⟩ :=
    exists_invariant_regular_cut τ hτ hc hK ho hKW
  refine ⟨f, a, hf, hr, he, isOpen_lt continuous_const hf.continuous,
    fun x hx => hlt x hx, ?_, (isClosed_le hf.continuous continuous_const).isCompact,
    fun x hx => hfree x (fun h => hx.not_gt (hlt x h)), ?_⟩
  · have hsub : closure {x | a < f x} ⊆ {x | a ≤ f x} :=
      closure_minimal (fun x h => show a ≤ f x from le_of_lt (show a < f x from h))
        (isClosed_le continuous_const hf.continuous)
    exact fun x hx => Classical.byContradiction fun h => (hgt x h).not_ge (hsub hx)
  · have hm : 1 ≤ (∞ : ℕ∞ω) := by simp
    exact ⟨scalarRegularSublevelChartedSpace (hf.of_le hm) hr hn,
      isManifold_scalarRegularSublevel hr hn hm hf,
      contMDiff_subtypeVal_scalarRegularSublevel hr hn hm hf,
      boundary_scalarRegularSublevel hr hn hm hf⟩

end KushkuleyBalanov
