module

public import DimensionalHelly.Defs
public import TopComb.ColorfulHelly.SetDimension
public import TopComb.Leray.ToleranceLeray

/-!
# Preliminaries on complexes and matroids

The statements of Section 3 of arXiv:2609.36242, which are theorems of the library `TopComb`.

* `lemma_3_1`: links of links, Lemma 3.1.
* `lemma_3_2`: monotonicity of the link-Leray dimension, Lemma 3.2.
* `lemma_3_3`: the Helly property of `d`-Leray complexes, Lemma 3.3.
* `lemma_3_4`: the boundary lemma of M. Kim and A. Lew, Lemma 3.4.
* `observation_3_5`: dimensions of intersections, Observation 3.5.
* `proposition_3_7`: the rank function of the tolerance matroid, Proposition 3.7.
* `lemma_3_8`: independent sets that are not faces, Lemma 3.8.
-/

@[expose] public section

open Finset TopComb TopComb.Leray

namespace DimensionalHelly

variable {α : Type*} [LinearOrder α] [Fintype α] {R : Type*} [CommRing R] {X : Set (Finset α)}
  {d : ℕ}

omit [Fintype α] in
/-- **Lemma 3.1 of arXiv:2609.36242.** -/
theorem lemma_3_1 (X : Set (Finset α)) {σ τ : Finset α} (h : σ ⊆ τ) :
    link X τ = link (link X σ) (τ \ σ) :=
  (link_link_sdiff X h).symm

/-- **Lemma 3.2 of arXiv:2609.36242**: `δ_X(σ) ≥ δ_X(τ) ≥ ℓ_X(τ)` for `σ ⊆ τ ∈ X`. -/
theorem lemma_3_2 (hX : IsLowerSet X) {σ τ : Finset α} (h : σ ⊆ τ) (hτ : τ ∈ X) :
    linkLerayDim R X τ ≤ linkLerayDim R X σ ∧ homologyBound R X τ ≤ linkLerayDim R X τ :=
  ⟨linkLerayDim_anti hX h hτ, homologyBound_le_linkLerayDim hτ⟩

omit [Fintype α] in
/-- **Lemma 3.3 of arXiv:2609.36242**: if all subsets of `U` with at most `d + 1` elements are
faces of a `d`-Leray complex, then `U` is a face. -/
theorem lemma_3_3 [Nontrivial R] (hd : IsLeray R d X) {U : Finset α}
    (h : ∀ s ⊆ U, #s ≤ d + 1 → s ∈ X) : U ∈ X :=
  hd.mem_of_forall_card_le h

omit [Fintype α] in
/-- **Lemma 3.4 of arXiv:2609.36242** (M. Kim, A. Lew). Let `A` be a set of `d + 1` vertices that
is not a face of the `d`-Leray complex `X`, and let `U` be the set of all vertices `v ∉ A` such
that `σ ∪ {v}` is a face for all `d`-subsets `σ` of `A`. If `U` is not empty, then `U ∪ (A ∖ {a})`
is a face for every `a ∈ A`. -/
theorem lemma_3_4 [Nontrivial R] (hX : IsLowerSet X) (hd : IsLeray R d X) {A U : Finset α}
    (hA : #A = d + 1) (hAX : A ∉ X)
    (hU : ∀ v, v ∈ U ↔ v ∉ A ∧ ∀ σ ∈ powersetCard d A, σ ∪ {v} ∈ X) (hne : U.Nonempty) {a : α}
    (ha : a ∈ A) : U ∪ A.erase a ∈ X := by
  rw [union_comm]
  refine hd.erase_union_mem hX (by omega) hAX (disjoint_right.2 fun v hv => ((hU v).1 hv).1) hne
    (fun w hw b hb => ?_) ha
  have h := ((hU w).1 hw).2 (A.erase b)
    (mem_powersetCard.2 ⟨erase_subset _ _, by rw [card_erase_of_mem hb, hA, Nat.add_sub_cancel]⟩)
  rwa [union_comm, ← insert_eq] at h

omit [Fintype α] in
/-- **Observation 3.5 of arXiv:2609.36242.** In the nerve of a finite family of convex sets the
link-Leray dimension of a subfamily is at most the dimension of its intersection. -/
theorem observation_3_5 (R : Type*) [CommRing R] [Finite α] {E : Type*} [AddCommGroup E]
    [Module ℝ E] [FiniteDimensional ℝ E] {F : α → Set E} (hF : ∀ i, Convex ℝ (F i))
    (F' : Finset α) :
    linkLerayDim R (nerveFaces F) F' ≤ setDim (⋂ i ∈ F', F i) :=
  linkLerayDim_nerveFaces_le_setDim R hF F'

omit [LinearOrder α] in
/-- **Proposition 3.7 of arXiv:2609.36242** (M. Kim, A. Lew). The sets `σ` with `r(σ) ≥ |σ| - t`
are the independent sets of a matroid `M^t` with the rank function `min {|A|, r(A) + t}`. -/
theorem proposition_3_7 (M : Matroid α) (hE : M.E = Set.univ) (t : ℕ) :
    haveI : M.Finite := ⟨Set.toFinite _⟩
    (∀ σ : Set α, (toleranceMatroid M t).Indep σ ↔ σ.encard ≤ M.eRk σ + t) ∧
      ∀ A : Set α, (toleranceMatroid M t).eRk A = min A.encard (M.eRk A + t) := by
  have : M.Finite := ⟨Set.toFinite _⟩
  have h (A : Set α) : A ⊆ M.E := by rw [hE]; exact Set.subset_univ A
  exact ⟨fun σ => by rw [toleranceMatroid_indep_iff, and_iff_right (h σ)],
    fun A => toleranceMatroid_eRk M t (h A)⟩

/-- **Lemma 3.8 of arXiv:2609.36242** (G. Kalai, R. Meshulam). If `r(V ∖ σ) ≥ ℓ_X(σ) + 1` for every
face `σ` of `X`, then some independent set of `M` is not a face of `X`. -/
theorem lemma_3_8 [IsDomain R] (hX : IsLowerSet X) (M : Matroid α) (hE : M.E = Set.univ)
    (h : ∀ σ ∈ X, ∀ n : ℕ, M.eRk (σ : Set α)ᶜ = n → homologyBound R X σ + 1 ≤ n) :
    ∃ s : Finset α, M.Indep s ∧ s ∉ X := by
  refine exists_indep_notMem_of_homologyBound_lt hX M hE (fun σ hσ hσu => ?_)
    fun σ hσ _ => h σ hσ
  have h1 := h σ hσ 0 (by rw [hσu, Set.compl_univ, Matroid.eRk_empty]; rfl)
  have h2 : 0 ≤ homologyBound R X σ := homologyBound_nonneg_of_maximal hσ fun τ _ hτ =>
    (hτ.antisymm fun x _ => by rw [← mem_coe, hσu]; exact Set.mem_univ x).symm
  push_cast at h1
  omega

end DimensionalHelly
