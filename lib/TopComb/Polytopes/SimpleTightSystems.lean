module

public import TopComb.Polytopes.Associahedron
public import TopComb.Polytopes.Permutohedron
public import TopComb.Polytopes.SimpleForms

/-!
# Simple polytopes from systems of tight inequalities

If the sets of simultaneously tight inequalities of a polytope form a simplicial complex
(`TopComb.Polytopes.TightSystem` with a family of sets that is closed under subsets), then the
polytope is simple.

* `TopComb.Polytopes.TightSystem.isFacet_iff`: the facets are the faces of the single inequalities.
* `TopComb.Polytopes.TightSystem.isSimple`: **such a polytope is simple**: a vertex is the face of a
  set `N` of `dim P` inequalities, and the facets that contain it are those of the elements of `N`.
* `TopComb.Polytopes.isSimple_permutohedron`, `isSimple_nestohedron`, `isSimple_associahedron`:
  **permutohedra, nestohedra and associahedra are simple**.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Example 0.10 and Exercise 0.3.
-/

public section

open Set Convex

namespace TopComb.Polytopes

namespace TightSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {T : Type*} {P : Set E} {ℓ : T → E →ₗ[ℝ] ℝ} {g : T → ℝ} {𝒩 : Set (Finset T)}

/-- **The facets** are the faces of the single inequalities. -/
theorem isFacet_iff (h : TightSystem P ℓ g 𝒩) (hsub : ∀ N ∈ 𝒩, ∀ M ⊆ N, M ∈ 𝒩) {H : Set E} :
    IsFacet P H ↔ ∃ t, {t} ∈ 𝒩 ∧ H = tightFace P ℓ g {t} := by
  constructor
  · rintro ⟨h1, h2, -, h4⟩
    obtain ⟨N, hN, rfl⟩ := h.exists_tightFace_eq h1 h2
    have h5 := h.affineDim_add_card hsub hN
    obtain ⟨t, rfl⟩ := Finset.card_eq_one.1 (by omega : N.card = 1)
    exact ⟨t, hN, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    have h5 := h.affineDim_add_card hsub ht
    rw [Finset.card_singleton] at h5
    refine ⟨h.isFace_tightFace ht, h.nonempty _ ht, fun h6 => ?_, h5⟩
    rw [h6] at h5
    omega

/-- **A polytope is simple if the sets of its simultaneously tight inequalities form a simplicial
complex.** -/
theorem isSimple (h : TightSystem P ℓ g 𝒩) (hsub : ∀ N ∈ 𝒩, ∀ M ⊆ N, M ∈ 𝒩) : IsSimple P := by
  refine ((isSimple_tfae h.isPolytope).out 1 5).2 fun v hv => ?_
  obtain ⟨N, hN, hNv⟩ := h.exists_tightFace_eq ((isFace_singleton_iff h.isPolytope).2 hv)
    (singleton_nonempty v)
  have h1 : {H | IsFacet P H ∧ v ∈ H} = (fun t => tightFace P ℓ g {t}) '' (N : Set T) := by
    ext H
    simp only [mem_ofPred_eq, h.isFacet_iff hsub, mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hv'⟩
      refine ⟨t, ?_, rfl⟩
      rw [← Finset.singleton_subset_iff, ← h.tightFace_subset_iff hN, hNv]
      exact singleton_subset_iff.2 hv'
    · rintro ⟨t, ht, rfl⟩
      have ht' : {t} ⊆ N := Finset.singleton_subset_iff.2 ht
      refine ⟨⟨t, hsub N hN _ ht', rfl⟩, tightFace_anti ht' ?_⟩
      rw [hNv]
      rfl
  rw [h1, InjOn.ncard_image, ncard_coe_finset, ← (h.exists_eq_singleton_iff hsub hN).1 ⟨v, hNv⟩]
  intro s hs t ht hst
  exact Finset.singleton_injective (h.tightFace_injOn
    (hsub N hN _ (Finset.singleton_subset_iff.2 hs))
    (hsub N hN _ (Finset.singleton_subset_iff.2 ht)) hst)

end TightSystem

/-- **The permutohedron is simple.** -/
theorem isSimple_permutohedron (n : ℕ) : IsSimple (permutohedron n) :=
  (tightSystem_permutohedron n).isSimple isChain_of_subset

/-- **The nestohedron** of a building set that contains the set of all elements **is simple.** -/
theorem isSimple_nestohedron {ι : Type*} [Fintype ι] [DecidableEq ι] {ℬ : Finset (Finset ι)}
    (hℬ : IsBuildingSet ℬ) (huniv : Finset.univ ∈ ℬ) : IsSimple (nestohedron ℬ) :=
  (hℬ.tightSystem huniv).isSimple nestedSets_of_subset

/-- **The associahedron is simple.** -/
theorem isSimple_associahedron {m : ℕ} (hm : 1 ≤ m) : IsSimple (associahedron m) :=
  (tightSystem_associahedron hm).isSimple fun _ h _ hM => h.mono hM

end TopComb.Polytopes
