module

public import TopComb.Expansion.RandomComplex.Basic
public import TopComb.Probability.RandomGraph.TorsionFacetSymmetry
public import TopComb.Probability.RandomGraph.TorsionHarris
public import TopComb.Simplicial.OrientedChains
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Integral homology of the random complexes of Linial and Meshulam

The random complex `Y_d(n, p)` has all sets with at most `d` vertices and contains each set with
`d + 1` vertices independently with probability `p`. Its law is `Expansion.linialMeshulam`, and its
faces are `Expansion.lmComplex`. This file provides the integral singular homology of its geometric
realization in degree `d - 1` and the events used in statements about torsion.

* `lmSimplicial d Y`: the complex as an abstract simplicial complex;
* `lmHomology d Y`: the group `H_{d-1}(|Y|; ℤ)`, in singular homology;
* `hasOrder_of_redHom`: a nonzero class of simplicial homology that is annihilated by a prime `ℓ`
  gives an element of order `ℓ` in `lmHomology d Y`;
* `linialMeshulam_real_eq`: the probability of an event as a finite sum of Bernoulli weights.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory TopComb.SetChain TopComb.Expansion
open scoped Classical

namespace TopComb.LinialMeshulam

open TopComb.RandomGraph

variable {V : Type}

/-- The random complex with the facets `Y` as an abstract simplicial complex: its nonempty faces are
all nonempty sets with at most `d` vertices and the sets with `d + 1` vertices in `Y`. For `d ≥ 1`
the condition on single vertices is contained in the other one (`mem_lmSimplicial`). -/
def lmSimplicial (d : ℕ) (Y : Set (Finset V)) : AbstractSimplicialComplex V where
  faces := {s | s.Nonempty ∧ (#s = 1 ∨ s ∈ lmComplex d Y)}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨hs.1, fun t ht hne => ⟨hne, ?_⟩⟩
    rcases hs.2 with h | h
    · left
      have h1 := Finset.card_le_card ht
      have h2 := hne.card_pos
      omega
    · exact Or.inr (lmComplex_down Y s h t ht)
  singleton_mem := fun v => ⟨Finset.singleton_nonempty v, Or.inl (Finset.card_singleton v)⟩

theorem mem_lmSimplicial {d : ℕ} (hd : 1 ≤ d) {Y : Set (Finset V)} {s : Finset V} :
    s ∈ lmSimplicial d Y ↔ s.Nonempty ∧ (#s ≤ d ∨ #s = d + 1 ∧ s ∈ Y) := by
  change s.Nonempty ∧ (#s = 1 ∨ s ∈ lmComplex d Y) ↔ _
  rw [mem_lmComplex]
  exact and_congr_right fun _ => or_iff_right_of_imp fun h => Or.inl (h ▸ hd)

theorem cxFaces_lmSimplicial {d : ℕ} (hd : 1 ≤ d) (Y : Set (Finset V)) :
    cxFaces (lmSimplicial d Y) = lmComplex d Y := by
  ext s
  change s = ∅ ∨ s ∈ lmSimplicial d Y ↔ _
  rw [mem_lmSimplicial hd, mem_lmComplex]
  constructor
  · rintro (rfl | h)
    · exact Or.inl (by simp)
    · exact h.2
  · intro h
    by_cases he : s = ∅
    · exact Or.inl he
    · exact Or.inr ⟨Finset.nonempty_iff_ne_empty.2 he, h⟩

/-- The group `H_{d-1}(|Y|; ℤ)`: integral singular homology, in degree `d - 1`, of the geometric
realization of the complex with complete `(d-1)`-skeleton and the facets `Y`. -/
abbrev lmHomology (d : ℕ) (Y : Set (Finset V)) : ModuleCat.{0} ℤ :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (d - 1)).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.of (lmSimplicial d Y).Realization)

/-- The event that `H_{d-1}(Y; ℤ)` has an element of order `ℓ`. -/
def hasOrder (V : Type) (d ℓ : ℕ) : Set (Set (Finset V)) :=
  {Y | ∃ u : lmHomology d Y, addOrderOf u = ℓ}

/-- The event that `H_{d-1}(Y; ℤ)` is torsion-free: no nonzero element has finite order. -/
def torsionFree (V : Type) (d : ℕ) : Set (Set (Finset V)) :=
  {Y | ∀ u : lmHomology d Y, IsOfFinAddOrder u → u = 0}

theorem disjoint_hasOrder_torsionFree (V : Type) (d : ℕ) {ℓ : ℕ} (hℓ : 1 < ℓ) :
    Disjoint (hasOrder V d ℓ) (torsionFree V d) := by
  rw [Set.disjoint_left]
  rintro Y ⟨u, hu⟩ h
  have h0 := h u (addOrderOf_pos_iff.1 (by omega))
  rw [h0, addOrderOf_zero] at hu
  omega

section Homology

variable [LinearOrder V]

/-- **Simplicial torsion gives singular torsion.** A nonzero class in the simplicial homology of the
complex that is annihilated by the prime `ℓ` gives an element of order `ℓ` of `H_{d-1}(|Y|; ℤ)`. -/
theorem hasOrder_of_redHom {d ℓ : ℕ} (hd : 2 ≤ d) [hℓ : Fact ℓ.Prime] (Y : Set (Finset V))
    (h : ∃ u : RedHom ℤ (lmComplex d Y) (d - 1), u ≠ 0 ∧ (ℓ : ℤ) • u = 0) :
    Y ∈ hasOrder V d ℓ := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  rw [← cxFaces_lmSimplicial (by omega)] at h
  obtain ⟨u, hu, ht⟩ := h
  let e := redHomSingularLinearEquiv (lmSimplicial (m + 2) Y) ℤ m
  refine ⟨e u, addOrderOf_eq_prime ?_ fun h0 => hu (e.injective (h0.trans e.map_zero.symm))⟩
  rw [← natCast_zsmul, ← map_zsmul e]
  exact (congrArg e ht).trans e.map_zero

end Homology

section Law

variable [DecidableEq V] [Fintype V]

/-- The set of facets given by a finite set of coordinates. -/
def facetSet {d : ℕ} (X : Finset (SizeFaces V (d + 1))) : Set (Finset V) :=
  {θ | ∃ t ∈ X, t.val = θ}

omit [DecidableEq V] [Fintype V] in
theorem mem_facetSet {d : ℕ} {X : Finset (SizeFaces V (d + 1))} (t : SizeFaces V (d + 1)) :
    t.val ∈ facetSet X ↔ t ∈ X :=
  ⟨fun ⟨_, hs, h⟩ => Subtype.ext h ▸ hs, fun h => ⟨t, h, rfl⟩⟩

omit [DecidableEq V] [Fintype V] in
theorem card_of_mem_facetSet {d : ℕ} {X : Finset (SizeFaces V (d + 1))} {θ : Finset V}
    (h : θ ∈ facetSet X) : #θ = d + 1 := by
  obtain ⟨t, _, rfl⟩ := h
  exact t.property

omit [DecidableEq V] [Fintype V] in
theorem facetSet_injective (d : ℕ) :
    Function.Injective (facetSet : Finset (SizeFaces V (d + 1)) → Set (Finset V)) := by
  intro X X' h
  ext t
  rw [← mem_facetSet, h, mem_facetSet]

omit [DecidableEq V] in
theorem linialMeshulam_real_facetSet {d : ℕ} (p : unitInterval) (X : Finset (SizeFaces V (d + 1))) :
    (linialMeshulam V d p).real {facetSet X} = bernoulliSubsetWeight (p : ℝ) X := by
  have hsub : facetSet X ⊆ {s : Finset V | #s = d + 1} := fun θ h => card_of_mem_facetSet h
  have hX : (facetSet X).ncard = #X := by
    have : facetSet X = Subtype.val '' (X : Set (SizeFaces V (d + 1))) := by
      ext θ; simp [facetSet]
    rw [this, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
  have hU : ({s : Finset V | #s = d + 1} : Set (Finset V)).ncard =
      Fintype.card (SizeFaces V (d + 1)) := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card]
    rfl
  rw [linialMeshulam, setBernoulli_real_singleton p hsub (Set.toFinite _),
    Set.ncard_sdiff hsub, hX, hU, bernoulliSubsetWeight]

omit [DecidableEq V] in
/-- **Probabilities as finite sums.** The probability of an event for the random complex is the sum
of the weights `p^k (1 - p)^(N - k)` of the sets of facets for which it holds. -/
theorem linialMeshulam_real_eq (d : ℕ) (p : unitInterval) (E : Set (Set (Finset V))) :
    (linialMeshulam V d p).real E =
      bernoulliEventProb (p : ℝ) {X : Finset (SizeFaces V (d + 1)) | facetSet X ∈ E} := by
  have h1 : (linialMeshulam V d p).real E = (linialMeshulam V d p).real
      (⋃ X ∈ univ.filter (fun X : Finset (SizeFaces V (d + 1)) => facetSet X ∈ E),
        {facetSet X}) := by
    rw [measureReal_def, measureReal_def, linialMeshulam, setBernoulli_apply_eq_apply_subsets,
      setBernoulli_apply_eq_apply_subsets _ _ (⋃ X ∈ _, _)]
    congr 2
    ext Y
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_filter, mem_univ, true_and,
      Set.mem_singleton_iff, exists_prop]
    refine and_congr_left fun hY => ⟨fun h => ?_, ?_⟩
    · have he : facetSet (univ.filter fun t : SizeFaces V (d + 1) => t.val ∈ Y) = Y := by
        ext θ
        constructor
        · rintro ⟨t, ht, rfl⟩
          exact (mem_filter.1 ht).2
        · exact fun hθ => ⟨⟨θ, hY hθ⟩, mem_filter.2 ⟨mem_univ _, hθ⟩, rfl⟩
      exact ⟨_, he.symm ▸ h, he.symm⟩
    · rintro ⟨X, hX, rfl⟩
      exact hX
  rw [h1, measureReal_biUnion_finset]
  · exact Finset.sum_congr rfl fun X _ => linialMeshulam_real_facetSet p X
  · exact fun X _ X' _ h => Set.disjoint_singleton.2 fun h' => h (facetSet_injective d h')
  · exact fun X _ => MeasurableSet.singleton _

end Law

end TopComb.LinialMeshulam
