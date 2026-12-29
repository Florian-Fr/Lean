module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import TopComb.ColorfulHelly.Basic

/-!
# Colorful Helly numbers from linear algebra

Let `V` be a vector space of dimension `N`, let `Z x`, for `x ∈ X`, be subspaces of `V`, and let
`u ∈ V` be in none of them. For example, `V` can consist of functions on `X`, with
`Z x` the space of the functions that vanish at `x` and `u = 1`. For `f ∈ V` consider the set of the
points `x` with `f ∈ Z x`. The vectors of a comatching of these sets are linearly independent, and
if the sets have a common point `x`, then the vectors lie in `Z x ≠ V`. So `τ' ≤ N - 1`, and the
colorful Helly number is at most `N`, also for infinite subfamilies.

* `isNoetherianFamily_of_isNoetherian`: sets given by submodules of a Noetherian module.
* `IsLinearFamily.helly_numbers_le`: upper bounds; `IsLinearFamily.helly_numbers_eq`: exact values.
* `exists_dual_points`: comatchings from functionals that separate the points of `V`.
* `linearIndependent_of_triangular`: functions with a triangular matrix of values are independent.

## References

* C. Pohoata, K. Yang, S. Zhang, *Colorful Helly via induced matchings*, arXiv:2501.17149.
-/

@[expose] public section

open Finset Module TopComb.AbstractConvexity

namespace TopComb.ColorfulHelly

variable {X ι K V : Type*} [Field K] [AddCommGroup V] [Module K V] {𝓕 : Set (Set X)} {N : ℕ}

/-- **Noetherian families from Noetherian modules.** Let `M` be a Noetherian module and `Z x`, for
`x ∈ X`, submodules of `M`. The family of the sets `{x | S ⊆ Z x}`, for `S ⊆ M`, is Noetherian. -/
theorem isNoetherianFamily_of_isNoetherian {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [IsNoetherian R M] (Z : X → Submodule R M)
    (h : ∀ A ∈ 𝓕, ∃ S : Set M, A = {x | S ⊆ Z x}) : IsNoetherianFamily 𝓕 := by
  intro F hF
  choose S hS using fun n => h (F n) (hF n)
  let P : ℕ →o Submodule R M := ⟨fun n => Submodule.span R (⋃ i ≤ n, S i), fun _ _ hmn =>
    Submodule.span_mono (Set.iUnion₂_subset fun i hi =>
      Set.subset_iUnion₂_of_subset i (hi.trans hmn) subset_rfl)⟩
  obtain ⟨n₀, hn₀⟩ := monotone_stabilizes_iff_noetherian.2 ‹_› P
  have key (n : ℕ) : ⋂ i ≤ n, F i = {x | P n ≤ Z x} := by
    ext x
    simp only [hS, Set.mem_iInter, Set.mem_ofPred_eq]
    exact (Submodule.span_le.trans Set.iUnion₂_subset_iff).symm
  exact ⟨n₀, fun n hn => by rw [key, key, hn₀ n hn]⟩

/-- Every family of subsets of a finite set is Noetherian. -/
theorem isNoetherianFamily_of_finite [Finite X] (𝓕 : Set (Set X)) : IsNoetherianFamily 𝓕 :=
  isNoetherianFamily_of_isNoetherian (R := ZMod 2) (M := X → ZMod 2)
    (fun x => LinearMap.ker (LinearMap.proj x)) fun A _ => ⟨{Aᶜ.indicator 1}, by ext x; simp⟩

/-- Every member of the family `𝓕` is the set of the points `x` with `f ∈ Z x`, for some `f ∈ V`,
and some vector lies in none of the subspaces `Z x`. -/
def IsLinearFamily (Z : X → Submodule K V) (𝓕 : Set (Set X)) : Prop :=
  (∃ u, ∀ x, u ∉ Z x) ∧ ∀ A ∈ 𝓕, ∃ f, A = {x | f ∈ Z x}

variable [FiniteDimensional K V] {Z : X → Submodule K V}

/-- **Upper bounds from linear algebra** (Section 3 of arXiv:2501.17149): if `V` has dimension at
most `N`, then `τ' ≤ N - 1`, and hence `η = η^∞ ≤ N`. -/
theorem IsLinearFamily.helly_numbers_le (h : IsLinearFamily Z 𝓕) (hN : finrank K V ≤ N + 1) :
    comatchingNumberWithInter 𝓕 ≤ N ∧ colorfulHellyNumber 𝓕 ≤ (N + 1 : ℕ) ∧
      infiniteColorfulHellyNumber 𝓕 = colorfulHellyNumber 𝓕 := by
  have key : comatchingNumberWithInter 𝓕 ≤ N := comatchingNumberWithInter_le_iff.2 <| by
    rintro ⟨p, A, hA, hp, z, hz⟩
    choose f hfA using fun i => h.2 (A i) (hA i)
    simp only [hfA, Set.mem_ofPred_eq, Set.mem_iInter] at hp hz
    obtain ⟨u, hu⟩ := h.1
    have hli : LinearIndependent K fun i => (⟨f i, hz i⟩ : Z z) := by
      refine .of_comp (Z z).subtype (linearIndependent_iff_notMem_span.2 fun i hi => ?_)
      refine (hp i i).1 (Submodule.span_le.2 ?_ hi) rfl
      rintro _ ⟨j, hj, rfl⟩
      exact (hp i j).2 (Ne.symm hj.2)
    have h1 := hli.fintype_card_le_finrank
    have h2 := Submodule.finrank_lt (s := Z z) fun h => hu z (h ▸ Submodule.mem_top)
    rw [Fintype.card_fin] at h1
    omega
  refine ⟨key, colorfulHellyNumber_le_of_comatchingNumberWithInter_le key,
    (isNoetherianFamily_of_isNoetherian Z fun A hA => ?_).infiniteColorfulHellyNumber_eq⟩
  obtain ⟨f, rfl⟩ := h.2 A hA
  exact ⟨{f}, by simp⟩

/-- **Exact values from linear algebra**: if there is also a comatching of size `N`, then
`τ = η = η^∞ = h = N` and `τ' = N - 1`. -/
theorem IsLinearFamily.helly_numbers_eq (h : IsLinearFamily Z 𝓕) (hN : finrank K V ≤ N + 1)
    (hc : HasComatching 𝓕 (N + 1)) :
    comatchingNumber 𝓕 = (N + 1 : ℕ) ∧ comatchingNumberWithInter 𝓕 = N ∧
      colorfulHellyNumber 𝓕 = (N + 1 : ℕ) ∧ infiniteColorfulHellyNumber 𝓕 = (N + 1 : ℕ) ∧
      hellyNumber 𝓕 = (N + 1 : ℕ) := by
  obtain ⟨h1, -, h2⟩ := h.helly_numbers_le hN
  obtain ⟨h3, h4, h5, h6⟩ := helly_numbers_eq_of_hasComatching h1 hc
  exact ⟨h3, h4, h5, h2.trans h5, h6⟩

/-- **Dual bases.** If linear functionals `φ x`, for `x ∈ X`, separate the points of `V`, then
there are `dim V` points `y i` and vectors `v i` with `φ (y i) (v j) = 0` if and only if `i ≠ j`. -/
theorem exists_dual_points (φ : X → Dual K V) (h : ∀ v, (∀ x, φ x v = 0) → v = 0) :
    ∃ (y : Fin (finrank K V) → X) (v : Fin (finrank K V) → V),
      ∀ i j, φ (y i) (v j) = 0 ↔ i ≠ j := by
  classical
  obtain ⟨κ, y, -, hspan, hli⟩ := exists_linearIndependent' K φ
  let B := Basis.mk hli (by
    rw [hspan, ← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span K _),
      (Submodule.eq_bot_iff _).2 fun v hv => h v fun x =>
        (Submodule.mem_dualCoannihilator v).1 hv _ (Submodule.subset_span (Set.mem_range_self x)),
      Submodule.dualAnnihilator_bot])
  have := FiniteDimensional.fintypeBasisIndex B
  let e : Fin (finrank K V) ≃ κ := (Fintype.equivFinOfCardEq
    ((finrank_eq_card_basis B).symm.trans Subspace.dual_finrank_eq)).symm
  refine ⟨y ∘ e, fun j => (evalEquiv K V).symm (B.dualBasis (e j)), fun i j => ?_⟩
  rw [apply_evalEquiv_symm_apply, show φ ((y ∘ e) i) = B (e i) by simp [B],
    Basis.dualBasis_apply_self]
  simp [e.injective.eq_iff]

omit [FiniteDimensional K V] in
/-- Functions `f i` and points `y i` such that `f i (y i) ≠ 0`, and such that `f i (y j) ≠ 0` for
`i ≠ j` implies `φ i < φ j`. Then the functions are linearly independent. -/
theorem linearIndependent_of_triangular {β : Type*} [LinearOrder β] {f : ι → X → K} {y : ι → X}
    (φ : ι → β) (h1 : ∀ i, f i (y i) ≠ 0) (h2 : ∀ i j, f i (y j) ≠ 0 → i = j ∨ φ i < φ j) :
    LinearIndependent K f := by
  classical
  refine linearIndependent_iff'.2 fun s g hg => ?_
  by_contra! hcon
  obtain ⟨i₀, hi₀, hmin⟩ := exists_min_image {i ∈ s | g i ≠ 0} φ
    (hcon.imp fun i hi => mem_filter.2 hi)
  obtain ⟨hs, hg0⟩ := mem_filter.1 hi₀
  have h := congrFun hg (y i₀)
  rw [Finset.sum_apply, sum_eq_single i₀ (fun i hi hne => ?_) fun h => absurd hs h] at h
  · exact (mul_ne_zero hg0 (h1 i₀)) h
  · by_contra h0
    obtain ⟨h3, h4⟩ := mul_ne_zero_iff.1 h0
    exact ((h2 i i₀ h4).resolve_left hne).not_ge (hmin i (mem_filter.2 ⟨hi, h3⟩))

end TopComb.ColorfulHelly
