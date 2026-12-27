module

public import TopComb.SelectionStructures.Expansion
public import TopComb.Carriers.SimplicialCarrier
public import TopComb.Nerve.PartitionNerve

/-!
# Maps into parallel expansions given by a partition of unity

Let `(K, L)` be a `d`-admissible selection structure on `W`, let `ρ` be a partition of unity on a
space `X` of which at most `d + 1` functions are nonzero at every point, and let every index `i`
carry finite sets of labels `D i w`, `w ∈ W`, such that the set of the `w` with `D i w ≠ ∅` belongs
to `L`.

* `IsSelectionStructure.exists_map_parallelExpansion`: there is a continuous map from `X` to the
  realization of the full simplex on `W × ℕ` that sends every point `x` to the parallel expansion
  of `K` by the sets `⋃ D i w`, the union over the indices `i` with `ρ i x ≠ 0`.
* `IsSelectionStructure.exists_weights`: the same in coordinates, for labels in a finite type: there
  are continuous weights `t v`, `v ∈ W × Λ`, on `X`, nonnegative and with sum `1`, such that the
  pairs of positive weight at `x` have distinct first components, which form a face of `K`, and the
  label of each of them belongs to an index `i` with `ρ i x ≠ 0`.

The barycentric map of `ρ` sends `X` to the nerve of `ρ`, a complex of dimension at most `d`. The
parallel expansions form a carrier on the nerve with `(d - 1)`-connected values, so the carrier
lemma gives a map on the nerve. These maps are constructed over the skeleta of a triangulation in
P. Soberón, *KKM theorems and discrete geometry beyond matroids*, arXiv:2606.16832, in the proofs
of Theorems 5, 10 and 17.
-/

@[expose] public section

noncomputable section

open Set TopologicalSpace AbstractSimplicialComplex TauCeti.SetLike

namespace TopComb.SelectionStructures

variable {W : Type*} [DecidableEq W] {K : PreAbstractSimplicialComplex W}

variable [Fintype W] {d : ℕ} {L : Set (Finset W)} {X : Type*} [TopologicalSpace X] {ι : Type*}

/-- **The map to a parallel expansion.** Let `(K, L)` be a `d`-admissible selection structure and
let `ρ` be a partition of unity with at most `d + 1` nonzero functions at every point. Let every
index `i` carry finite sets `D i w` such that the set of the `w` with `D i w ≠ ∅` belongs to `L`.
Then there is a continuous map from `X` to the full simplex on `W × ℕ` that sends every `x` to the
parallel expansion of `K` by the unions of the sets `D i w` over the indices `i` with
`ρ i x ≠ 0`. -/
theorem IsSelectionStructure.exists_map_parallelExpansion (h : IsSelectionStructure d K L)
    (ρ : PartitionOfUnity ι X) (hρ : ∀ x, (ρ.finsupport x).card ≤ d + 1)
    (D : ι → W → Finset ℕ) (hD : ∀ i, (Finset.univ.filter fun w => (D i w).Nonempty) ∈ L) :
    ∃ f : C(X, (⊤ : AbstractSimplicialComplex (W × ℕ)).Realization), ∀ x,
      (f x).1.support ∈ parallelExpansion K fun w => (ρ.finsupport x).biUnion fun i => D i w := by
  classical
  let Φ : Face (Nerve.partitionNerve ρ) →o
      Set (⊤ : AbstractSimplicialComplex (W × ℕ)).Realization :=
    { toFun := fun σ => poly ⊤ (parallelExpansion K fun w => σ.1.biUnion fun i => D i w)
      monotone' := fun σ τ hστ => poly_mono _ (parallelExpansion_mono le_rfl fun w =>
        Finset.biUnion_subset_biUnion_of_subset_left _ hστ) }
  obtain ⟨F, hF⟩ := Carriers.exists_carries (Φ := Φ) fun σ => by
    have hne : σ.1.Nonempty := ((Nerve.partitionNerve ρ).isRelLowerSet_faces σ.2).1
    have hcard : σ.1.card ≤ d + 1 := by
      rcases Nerve.exists_subset_finsupport_of_mem_partitionNerveOn ρ σ.2 with ⟨a, -, ha⟩ | h1
      · exact (Finset.card_le_card ha).trans (hρ a)
      · omega
    refine (h.isConnBelow (fun w => σ.1.biUnion fun i => D i w) ?_).mono
      (show σ.1.card - 1 ≤ d by omega)
    obtain ⟨i, hi⟩ := hne
    refine h.isUpperSet (fun w hw => ?_) (hD i)
    obtain ⟨a, ha⟩ := (Finset.mem_filter.1 hw).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, a, Finset.mem_biUnion.2 ⟨i, hi, ha⟩⟩
  refine ⟨F.comp (Nerve.partitionNerveMap ρ), fun x => ?_⟩
  have hx := hF (Nerve.partitionNerveMap ρ x)
  have hc : (carrier (Nerve.partitionNerve ρ) (Nerve.partitionNerveMap ρ x)).1 =
      ρ.finsupport x := by
    rw [carrier_val, Nerve.support_partitionNerveMap]
  change (F (Nerve.partitionNerveMap ρ x)).1.support ∈ parallelExpansion K
    (fun w => (carrier (Nerve.partitionNerve ρ) (Nerve.partitionNerveMap ρ x)).1.biUnion
      fun i => D i w) at hx
  rwa [hc] at hx

/-- **The map to a parallel expansion, in coordinates.** Let `(K, L)` be a `d`-admissible selection
structure and let `ρ` be a partition of unity with at most `d + 1` nonzero functions at every
point. Let every index `i` carry sets `D i w` of labels in a finite type `Λ` such that the set of
the `w` with `D i w ≠ ∅` belongs to `L`. Then there are continuous functions `t v ≥ 0`,
`v ∈ W × Λ`, with sum `1` such that for every `x` the pairs `v` with `t v x ≠ 0` have distinct first
components, these form a face of `K`, and every such pair `(w, a)` satisfies `a ∈ D i w` for an
index `i` with `ρ i x ≠ 0`. -/
theorem IsSelectionStructure.exists_weights (h : IsSelectionStructure d K L)
    (ρ : PartitionOfUnity ι X) (hρ : ∀ x, (ρ.finsupport x).card ≤ d + 1)
    {Λ : Type*} [Fintype Λ] (D : ι → W → Finset Λ)
    (hD : ∀ i, (Finset.univ.filter fun w => (D i w).Nonempty) ∈ L) :
    ∃ t : W × Λ → C(X, ℝ), (∀ v x, 0 ≤ t v x) ∧ (∀ x, ∑ v, t v x = 1) ∧
      ∀ x, ∃ I ∈ K, ∃ l : W → Λ,
        (∀ v, t v x ≠ 0 ↔ v.1 ∈ I ∧ v.2 = l v.1) ∧
        ∀ w ∈ I, ∃ i, ρ i x ≠ 0 ∧ l w ∈ D i w := by
  classical
  let e : Λ ↪ ℕ := (Fintype.equivFin Λ).toEmbedding.trans Fin.valEmbedding
  obtain ⟨f, hf⟩ := h.exists_map_parallelExpansion ρ hρ (fun i w => (D i w).map e) (by
    simpa only [Finset.map_nonempty] using hD)
  let E : W × Λ ↪ W × ℕ := (Function.Embedding.refl W).prodMap e
  have hE : ∀ v, E v = (v.1, e v.2) := fun v => rfl
  -- every vertex in the support is a pair with a label in `Λ`
  have hsupp : ∀ x, ∀ v ∈ (f x).1.support, ∃ a, v = E (v.1, a) ∧
      ∃ i, ρ i x ≠ 0 ∧ a ∈ D i v.1 := by
    intro x v hv
    obtain ⟨i, hi, hv'⟩ := Finset.mem_biUnion.1 ((hf x).2.2 v hv)
    obtain ⟨a, ha, hav⟩ := Finset.mem_map.1 hv'
    exact ⟨a, Prod.ext rfl hav.symm, i, (ρ.mem_finsupport x).1 hi, ha⟩
  have hsum : ∀ x, ∑ v, (f x).1 (E v) = 1 := by
    intro x
    rw [← Realization.sum_eq_one _ (f x), Finsupp.sum,
      ← Finset.sum_map Finset.univ E fun v => (f x).1 v]
    refine (Finset.sum_subset (fun v hv => ?_) fun v _ hv => by simpa using hv).symm
    obtain ⟨a, ha, -⟩ := hsupp x v hv
    exact Finset.mem_map.2 ⟨_, Finset.mem_univ _, ha.symm⟩
  refine ⟨fun v => ⟨fun x => (f x).1 (E v), ((continuous_apply (E v)).comp
      (continuous_realization_coe _)).comp f.continuous⟩,
    fun v x => Realization.nonneg _ _ _, hsum, fun x => ?_⟩
  obtain ⟨hK, hinj, -⟩ := hf x
  have hΛ : Nonempty Λ := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    simpa using hsum x
  have hl : ∀ w, ∃ a, w ∈ (f x).1.support.image Prod.fst →
      E (w, a) ∈ (f x).1.support ∧ ∃ i, ρ i x ≠ 0 ∧ a ∈ D i w := by
    intro w
    by_cases hw : w ∈ (f x).1.support.image Prod.fst
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
      obtain ⟨a, ha, hi⟩ := hsupp x v hv
      exact ⟨a, fun _ => ⟨ha ▸ hv, hi⟩⟩
    · exact ⟨Classical.arbitrary Λ, fun h => absurd h hw⟩
  choose l hl using hl
  refine ⟨_, hK, l, fun v => ⟨fun hv => ?_, fun hv => ?_⟩, fun w hw => (hl w hw).2⟩
  · have hv' : E v ∈ (f x).1.support := Finsupp.mem_support_iff.2 hv
    have hw : v.1 ∈ (f x).1.support.image Prod.fst := Finset.mem_image.2 ⟨_, hv', rfl⟩
    refine ⟨hw, ?_⟩
    have := hinj (Finset.mem_coe.2 hv') (Finset.mem_coe.2 (hl v.1 hw).1) rfl
    exact congrArg Prod.snd (E.injective this)
  · have := (hl v.1 hv.1).1
    rw [← hv.2] at this
    exact Finsupp.mem_support_iff.1 this

end TopComb.SelectionStructures
