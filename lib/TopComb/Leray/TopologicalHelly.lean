module

public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import TopComb.Leray.ColorfulHelly
public import TopComb.Leray.Nerve

/-!
# Topological and colorful Helly theorems

Let `U i` be finitely many open sets in a real normed space of dimension `d`, all of whose nonempty
intersections are contractible (a *good cover* of the union). Then the nerve of the family is
`d`-Leray (`TopComb.Leray.isLeray_nerveFaces_of_contractibleSpace`). The Helly properties of Leray
complexes give:

* `TopComb.Leray.topological_helly`: **the topological Helly theorem**: if every `d + 1` or fewer of
  the sets have a common point, then all of them have a common point. A version for sets with
  intersections that are acyclic over a ring is
  `TopComb.Leray.topological_helly_of_isAcyclicFamily`, and a version for open sets in a space such
  that the unions of the sets have no homology in degrees `k ≥ d` is
  `TopComb.Leray.topological_helly_of_isZero`; it applies to open sets that do not cover a connected
  manifold (`TopComb.Leray.topological_helly_of_iUnion_ne_univ`);
* `TopComb.Leray.exists_eRk_compl_le_of_contractibleSpace`: **the matroid version**: if the sets
  with indices in an independent set of a matroid `M` always have a common point, then some of the
  sets have a common point such that the indices of the remaining sets have rank at most `d` in `M`;
* `TopComb.Leray.topological_colorful_helly`: **the topological colorful Helly theorem**: for more
  than `d` finite families, which together form a good cover, such that any choice of one set from
  each family has a common point, the members of one of the families have a common point;
* `TopComb.Leray.exists_eRk_compl_le_of_convex`: the matroid version of Helly's theorem for convex
  sets;
* `TopComb.Leray.colorful_helly_of_convex`: **the colorful Helly theorem** of L. Lovász and I.
  Bárány, for arbitrary convex sets in a real vector space of dimension `d`.

The results on convex sets use Wegner's theorem that the nerve of convex sets is `d`-collapsible
(`TopComb.Leray.isLeray_nerveFaces_of_convex`).

## References

* E. Helly, *Über Systeme von abgeschlossenen Mengen mit gemeinschaftlichen Punkten*, Monatsh. Math.
  Phys. 37 (1930), 281–302.
* I. Bárány, *A generalization of Carathéodory's theorem*, Discrete Math. 40 (1982), 141–152.
* G. Kalai, R. Meshulam, *A topological colorful Helly theorem*, Adv. Math. 191 (2005), 305–311.
-/

@[expose] public section

noncomputable section

open AlgebraicTopology CategoryTheory Limits Module TopologicalSpace TopComb.SetChain

namespace TopComb.Leray

/-! ### Acyclic families -/

section Acyclic

variable {R : Type} [CommRing R] {ι : Type} [Finite ι]

/-- **The topological Helly theorem**, for open sets in a general space. Let `U i` be finitely many
open subsets of a space whose nonempty intersections have no reduced homology with coefficients in a
nonzero ring `R`, and let `d ≥ 1`. Suppose that the homology of the union of any of the sets
vanishes in all degrees `k ≥ d`. If every `d + 1` or fewer of the sets have a common point, then all
of them have a common point. -/
theorem topological_helly_of_isZero [Nontrivial R] {X : Type} [TopologicalSpace X] {U : ι → Set X}
    (hU : ∀ i, IsOpen (U i)) (hac : IsAcyclicFamily R U) {d : ℕ} (hd : 0 < d)
    (h : ∀ (W : Finset ι) (k : ℕ), d ≤ k →
      IsZero (((singularHomologyFunctor (ModuleCat.{0} R) k).obj (ModuleCat.of R R)).obj
        (TopCat.of ↥(⋃ i ∈ W, U i))))
    (hmeet : ∀ s : Finset ι, s.card ≤ d + 1 → (⋂ i ∈ s, U i).Nonempty) : (⋂ i, U i).Nonempty := by
  have := Fintype.ofFinite ι
  let : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  have h1 := (isLeray_nerveFaces hU hac hd h).mem_of_forall_card_le (W := Finset.univ)
    fun s _ hs => hmeet s hs
  simpa [mem_nerveFaces] using h1

/-- **The topological Helly theorem**, for homology cells. Let `U i` be finitely many open sets in a
real normed space of dimension `d` whose nonempty intersections have no reduced homology with
coefficients in a nonzero ring `R`. If every `d + 1` or fewer of the sets have a common point, then
all of them have a common point. -/
theorem topological_helly_of_isAcyclicFamily [Nontrivial R] {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {U : ι → Set E} (hU : ∀ i, IsOpen (U i))
    (hac : IsAcyclicFamily R U)
    (hmeet : ∀ s : Finset ι, s.card ≤ finrank ℝ E + 1 → (⋂ i ∈ s, U i).Nonempty) :
    (⋂ i, U i).Nonempty := by
  have := Fintype.ofFinite ι
  let : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  have h1 := (isLeray_nerveFaces_of_finrank_eq hU hac rfl).mem_of_forall_card_le (W := Finset.univ)
    fun s _ hs => hmeet s hs
  simpa [mem_nerveFaces] using h1

/-- **The topological Helly theorem on manifolds.** Let `M` be a connected Hausdorff space modelled
on a real normed space of dimension `d ≥ 1`, and let `U i` be finitely many open subsets of `M` that
do not cover `M` and whose nonempty intersections have no reduced homology with coefficients in a
nonzero ring `R`. If every `d + 1` or fewer of the sets have a common point, then all of them have a
common point. -/
theorem topological_helly_of_iUnion_ne_univ [Nontrivial R] {M : Type} [TopologicalSpace M]
    [T2Space M] [ConnectedSpace M] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] (hE : 0 < finrank ℝ E) {U : ι → Set M}
    (hU : ∀ i, IsOpen (U i)) (hac : IsAcyclicFamily R U) (hne : ⋃ i, U i ≠ Set.univ)
    (hmeet : ∀ s : Finset ι, s.card ≤ finrank ℝ E + 1 → (⋂ i ∈ s, U i).Nonempty) :
    (⋂ i, U i).Nonempty := by
  refine topological_helly_of_isZero hU hac hE (fun W k hk => ?_) hmeet
  refine isZero_singularHomology_opens_of_ne_univ (E := E) (ModuleCat.of R R) rfl
    ⟨⋃ i ∈ W, U i, isOpen_biUnion fun i _ => hU i⟩ (fun h => hne ?_) hk
  exact Set.eq_univ_of_univ_subset (h ▸ Set.iUnion₂_subset_iUnion _ _)

end Acyclic

/-! ### Good covers -/

section Good

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type*}
  [Finite ι]

/-- **The nerve of a good cover in a real normed space of dimension `d` is `d`-Leray**, over every
commutative ring: here `U i` are finitely many open sets whose nonempty intersections are
contractible. -/
theorem isLeray_nerveFaces_of_contractibleSpace (R : Type) [CommRing R] [LinearOrder ι]
    {U : ι → Set E} (hU : ∀ i, IsOpen (U i))
    (hcon : ∀ s : Finset ι, s.Nonempty → (⋂ i ∈ s, U i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ s, U i)) :
    IsLeray R (finrank ℝ E) (nerveFaces U) := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let g : EuclideanSpace ℝ (Fin (finrank ℝ E)) ≃ₜ E := (toEuclidean (E := E)).symm.toHomeomorph
  let V : Fin n → Set (EuclideanSpace ℝ (Fin (finrank ℝ E))) := fun j => g ⁻¹' U (e.symm j)
  have hV : IsLeray R (finrank ℝ E) (nerveFaces V) := by
    refine isLeray_nerveFaces_of_finrank_eq (fun j => (hU _).preimage g.continuous)
      (isAcyclicFamily_of_contractibleSpace R fun s hs hne => ?_) (by simp)
    have h1 : ⋂ j ∈ s, V j = g ⁻¹' ⋂ i ∈ s.image e.symm, U i := by
      ext x
      simp [V]
    rw [h1] at hne ⊢
    have := hcon _ (hs.image e.symm) (let ⟨x, hx⟩ := hne; ⟨g x, hx⟩)
    exact (g.sets rfl).contractibleSpace
  have h2 : nerveFaces U = preimage e (nerveFaces V) := by
    have h3 : nerveFaces V = nerveFaces fun j => U (e.symm j) :=
      nerveFaces_preimage g.toEquiv fun j => U (e.symm j)
    have h4 := preimage_nerveFaces (fun j => U (e.symm j)) e
    simp only [Equiv.symm_apply_apply] at h4
    rw [h3, ← h4]
    ext s
    simp only [mem_preimage, Set.mem_ofPred_eq]
  rw [h2]
  exact hV.preimage e.injective

/-- **The topological Helly theorem.** Let `U i` be finitely many open sets in a real normed space
of dimension `d` whose nonempty intersections are contractible. If every `d + 1` or fewer of the
sets have a common point, then all of them have a common point. -/
theorem topological_helly {U : ι → Set E} (hU : ∀ i, IsOpen (U i))
    (hcon : ∀ s : Finset ι, s.Nonempty → (⋂ i ∈ s, U i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ s, U i))
    (hmeet : ∀ s : Finset ι, s.card ≤ finrank ℝ E + 1 → (⋂ i ∈ s, U i).Nonempty) :
    (⋂ i, U i).Nonempty := by
  have := Fintype.ofFinite ι
  let : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  have h1 := (isLeray_nerveFaces_of_contractibleSpace ℚ hU hcon).mem_of_forall_card_le
    (W := Finset.univ) fun s _ hs => hmeet s hs
  simpa [mem_nerveFaces] using h1

/-- **The matroid version of the topological Helly theorem** (G. Kalai, R. Meshulam, *A topological
colorful Helly theorem* (2005)). Let `U i` be finitely many open sets in a real normed space of
dimension `d` whose nonempty intersections are contractible, and let `M` be a matroid on the set of
indices. If the sets with indices in any independent set of `M` have a common point, then there is a
set `τ` of indices such that the sets `U i` with `i ∈ τ` have a common point and the indices outside
`τ` have rank at most `d`. -/
theorem exists_eRk_compl_le_of_contractibleSpace {U : ι → Set E} (hU : ∀ i, IsOpen (U i))
    (hcon : ∀ s : Finset ι, s.Nonempty → (⋂ i ∈ s, U i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ s, U i))
    (M : Matroid ι) (hM : ∀ s : Finset ι, M.Indep s → (⋂ i ∈ s, U i).Nonempty) :
    ∃ τ : Finset ι, (⋂ i ∈ τ, U i).Nonempty ∧ M.eRk (M.E \ τ) ≤ finrank ℝ E := by
  have := Fintype.ofFinite ι
  let : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  exact (isLeray_nerveFaces_of_contractibleSpace ℚ hU hcon).exists_eRk_compl_le
    (isLowerSet_nerveFaces U) M hM

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Finite ι] in
/-- The colorful Helly property for families of sets whose nerve is `d`-Leray over a field: for more
than `d` finite families such that any choice of one set from each family has a common point, the
members of one of the families have a common point. -/
theorem exists_iInter_nonempty_of_isLeray [Nonempty E] {K : Type*} [Field K] {κ : Type*} [Fintype κ]
    {ι : κ → Type*} [∀ k, Finite (ι k)] [LinearOrder (Σ k, ι k)] {d : ℕ} (hκ : d < Fintype.card κ)
    {F : ∀ k, ι k → Set E} (hF : IsLeray K d (nerveFaces fun p : Σ k, ι k => F p.1 p.2))
    (hmeet : ∀ f : ∀ k, ι k, (⋂ k, F k (f k)).Nonempty) : ∃ k, (⋂ i, F k i).Nonempty := by
  classical
  have := Fintype.ofFinite (Σ k, ι k)
  obtain ⟨k, x, hx⟩ := hF.exists_colorClass_mem (isLowerSet_nerveFaces _)
    ⟨∅, Classical.arbitrary E, by simp⟩ hκ Sigma.fst (by
      intro s hs
      choose f hfs hf using fun k => hs.surjOn (Set.mem_univ k)
      obtain ⟨x, hx⟩ := hmeet fun k => cast (congrArg ι (hf k)) (f k).2
      refine ⟨x, Set.mem_iInter₂.2 fun p hp => ?_⟩
      have h1 := Set.mem_iInter.1 hx p.1
      have h2 : ∀ (q : Σ k, ι k) (k : κ) (hq : q.1 = k),
          F k (cast (congrArg ι hq) q.2) = F q.1 q.2 := by
        rintro ⟨j, i⟩ _ rfl
        rfl
      rw [h2 (f p.1) p.1 (hf p.1), hs.injOn (hfs p.1) hp (hf p.1)] at h1
      exact h1)
  exact ⟨k, x, Set.mem_iInter.2 fun i =>
    Set.mem_iInter₂.1 hx ⟨k, i⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)⟩

/-- **The topological colorful Helly theorem** (G. Kalai, R. Meshulam, *A topological colorful Helly
theorem* (2005)). Let `F k` be finite families of open sets in a real normed space of dimension `d`,
indexed by a finite set of more than `d` indices `k`, such that all nonempty intersections of
members of the families are contractible. If any choice of one set from each family has a common
point, then the members of one of the families have a common point. -/
theorem topological_colorful_helly {κ : Type*} [Fintype κ] {ι : κ → Type*} [∀ k, Finite (ι k)]
    (hκ : finrank ℝ E < Fintype.card κ) {F : ∀ k, ι k → Set E} (hF : ∀ k i, IsOpen (F k i))
    (hcon : ∀ s : Finset (Σ k, ι k), s.Nonempty → (⋂ p ∈ s, F p.1 p.2).Nonempty →
      ContractibleSpace ↥(⋂ p ∈ s, F p.1 p.2))
    (hmeet : ∀ f : ∀ k, ι k, (⋂ k, F k (f k)).Nonempty) : ∃ k, (⋂ i, F k i).Nonempty := by
  have := Fintype.ofFinite (Σ k, ι k)
  let : LinearOrder (Σ k, ι k) := LinearOrder.lift' (Fintype.equivFin (Σ k, ι k))
    (Fintype.equivFin _).injective
  exact exists_iInter_nonempty_of_isLeray hκ (isLeray_nerveFaces_of_contractibleSpace ℚ
    (U := fun p : Σ k, ι k => F p.1 p.2) (fun p => hF p.1 p.2) hcon) hmeet

end Good

/-! ### Convex sets -/

/-- **The matroid version of Helly's theorem** (G. Kalai, R. Meshulam, *A topological colorful Helly
theorem* (2005)). Let `U i` be finitely many convex sets in a real vector space of dimension `d`,
and let `M` be a matroid on the set of indices. If the sets with indices in any independent set of
`M` have a common point, then there is a set `τ` of indices such that the sets `U i` with `i ∈ τ`
have a common point and the indices outside `τ` have rank at most `d`. -/
theorem exists_eRk_compl_le_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Finite ι] {U : ι → Set E} (hU : ∀ i, Convex ℝ (U i))
    (M : Matroid ι) (hM : ∀ s : Finset ι, M.Indep s → (⋂ i ∈ s, U i).Nonempty) :
    ∃ τ : Finset ι, (⋂ i ∈ τ, U i).Nonempty ∧ M.eRk (M.E \ τ) ≤ finrank ℝ E := by
  have := Fintype.ofFinite ι
  let : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  exact (isLeray_nerveFaces_of_convex ℚ hU).exists_eRk_compl_le (isLowerSet_nerveFaces U) M hM

/-- **The colorful Helly theorem** of L. Lovász, first published in I. Bárány, *A generalization of
Carathéodory's theorem* (1982). Let `F k` be finite families of convex sets in a real vector space
of dimension `d`, indexed by a finite set of more than `d` indices `k`. If any choice of one set
from each family has a common point, then the members of one of the families have a common point. -/
theorem colorful_helly_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {κ : Type*} [Fintype κ] {ι : κ → Type*} [∀ k, Finite (ι k)] (hκ : finrank ℝ E < Fintype.card κ)
    {F : ∀ k, ι k → Set E} (hF : ∀ k i, Convex ℝ (F k i))
    (hmeet : ∀ f : ∀ k, ι k, (⋂ k, F k (f k)).Nonempty) : ∃ k, (⋂ i, F k i).Nonempty := by
  have := Fintype.ofFinite (Σ k, ι k)
  let : LinearOrder (Σ k, ι k) := LinearOrder.lift' (Fintype.equivFin (Σ k, ι k))
    (Fintype.equivFin _).injective
  exact exists_iInter_nonempty_of_isLeray hκ (isLeray_nerveFaces_of_convex ℚ
    (U := fun p : Σ k, ι k => F p.1 p.2) fun p => hF p.1 p.2) hmeet

end TopComb.Leray
