module

public import TopComb.EquivariantHopf.ExtensionClasses.Difference
public import TopComb.GCW.HopfTheoremLie.TopologicalDimension

/-!
# Relative classes of equivariant maps for compact Lie groups of positive dimension

Let `W` be an infinite compact Lie group, `(U, B)` a relative `W`-complex with free cells such that
`U` has topological dimension at most `n ≥ 1`, and `V` an `(n - 1)`-connected `W`-space. Two
`W`-maps `f, g : U → V` that agree on `B` are `W`-homotopic relative to `B`. In particular their
relative class `ωⁿ(f, g) = (f - g)^* v ∈ Hⁿ(U, B; ℤ)` is zero for each `v ∈ Hⁿ(V; ℤ)`. This is the
form for infinite compact Lie groups of the Basic Lemma in A. Kushkuley and Z. Balanov, *Geometric
Methods in Degree Theory for Equivariant Maps*, Lecture Notes in Math. 1632, Springer, 1996,
Remark 5.5, p. 106: the cells `W × Dᵏ` satisfy `k + dim W ≤ n`, and there are no obstructions.

* `TopComb.RelGCWComplex.equivariantHomotopicRel_of_connected`: the statement for cells of dimension
  at most `q` and a `q`-connected space `V`.
* `TopComb.RelGCWComplex.subset_skeletonLT_of_infinite`: the cells have dimension less than `n`.
* `TopComb.RelGCWComplex.equivariantHomotopicRel_of_infinite`,
  `TopComb.RelGCWComplex.differenceClass_eq_zero_of_infinite`: the results for topological
  dimension.
-/

@[expose] public section

noncomputable section

open TauCeti Set unitInterval

namespace TopComb.RelGCWComplex

variable {W U V : Type} [Group W] [TopologicalSpace W] [TopologicalSpace U] [TopologicalSpace V]
  [MulAction W U] [ContinuousSMul W U] [MulAction W V] [ContinuousSMul W V] [Nonempty V] {B : Set U}
  (K : RelGCWComplex.{0, 0} W (univ : Set U) B) (hfree : ∀ u ∉ B, MulAction.stabilizer W u = ⊥)

include K hfree

/-- If the free cells of `(U, B)` have dimension at most `q` and `πₖ V = 0` for `k ≤ q`, two
`W`-maps `U → V` that agree on `B` are `W`-homotopic relative to `B`. -/
theorem equivariantHomotopicRel_of_connected {q : ℕ}
    (hdim : (univ : Set U) ⊆ K.skeletonLT (q + 1))
    (hV : ∀ k < q + 1, ∀ v : V, Subsingleton (HomotopyGroup (Fin k) V v)) {f g : C(U, V)}
    (hf : ∀ (w : W) u, f (w • u) = w • f u) (hg : ∀ (w : W) u, g (w • u) = w • g u)
    (h : EqOn f g B) : EquivariantHomotopicRel W f g B := by
  obtain ⟨F, hF, h0, h1, hb⟩ := RelGCWComplex.exists_homotopy_of_connected hdim hfree hV hf hg
    (fun p ↦ f p.2) (by fun_prop) (fun w _ b _ ↦ hf w b) (fun _ _ ↦ rfl) fun b hb ↦ h hb
  exact ⟨⟨F, h0, h1⟩, hF, hb⟩

variable [CompactSpace W] [IsTopologicalGroup W] [T2Space U] [Infinite W]
  (hW : TopologicalGroup.IsFiniteDimRealLieGroup W) {m : ℕ} (hdim : HasCoveringDimLE U (m + 1))

include hW hdim

/-- If an infinite compact Lie group acts freely outside `B` and `U` has topological dimension at
most `n = m + 1`, the cells of `(U, B)` have dimension less than `n`. -/
theorem subset_skeletonLT_of_infinite : (univ : Set U) ⊆ K.skeletonLT (m + 1) := fun u _ ↦ by
  have := hW.t2Space
  have hbot : IsClosed ((⊥ : Subgroup W) : Set W) := by
    rw [Subgroup.coe_bot]
    exact isClosed_singleton
  have hinf : Infinite (NormalizerQuotient (⊥ : Subgroup W)) := by
    let i : W → NormalizerQuotient (⊥ : Subgroup W) := fun w ↦
      QuotientGroup.mk ⟨w, (Subgroup.normalizer_eq_top _).ge (Subgroup.mem_top w)⟩
    refine Infinite.of_injective i fun w w' h ↦ ?_
    have h1 := QuotientGroup.eq.1 h
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_bot] at h1
    exact inv_mul_eq_one.1 h1
  obtain ⟨d, hd, hWd⟩ := exists_isLocallyEuclideanAt_normalizerQuotient hW hbot hinf
  have hcl : IsClosed (MulAction.fixedPoints (⊥ : Subgroup W) U) :=
    isClosed_fixedPoints_of_subgroup _
  have hdim' : HasCoveringDimLE (MulAction.fixedPoints (⊥ : Subgroup W) U) (m + 1) :=
    hcl.isClosedEmbedding_subtypeVal.hasCoveringDimLT hdim
  by_cases hu : u ∈ B
  · exact K.base_subset_skeletonLT _ hu
  obtain ⟨k, j, h⟩ := (K.mem_iff.1 (mem_univ u)).resolve_left hu
  have := K.add_le_of_hasCoveringDimLE h (hfree u hu) hWd hdim'
  exact K.skeletonLT_mono (by omega) (K.openCell_subset_skeletonLT k j h)

variable (hV : ∀ k < m + 1, ∀ v : V, Subsingleton (HomotopyGroup (Fin k) V v)) {f g : C(U, V)}
  (hf : ∀ (w : W) u, f (w • u) = w • f u) (hg : ∀ (w : W) u, g (w • u) = w • g u) (h : EqOn f g B)

include hV hf hg

/-- **Remark 5.5, p. 106, infinite groups.** Let `U` have topological dimension at most
`n = m + 1`, let the infinite compact Lie group `W` act freely outside `B`, and let `V` be
`(n - 1)`-connected. Two `W`-maps `U → V` that agree on `B` are `W`-homotopic relative to `B`. -/
theorem equivariantHomotopicRel_of_infinite (h : EqOn f g B) : EquivariantHomotopicRel W f g B :=
  K.equivariantHomotopicRel_of_connected hfree (K.subset_skeletonLT_of_infinite hfree hW hdim) hV
    hf hg h

/-- **Remark 5.5, p. 106, infinite groups.** Under the same assumptions the relative class
`ωⁿ(f, g) = (f - g)^* v` is zero. -/
theorem differenceClass_eq_zero_of_infinite (v : integralCohomology V (m + 1)) :
    differenceClass h v = 0 := by
  obtain ⟨F, -, hF⟩ := K.equivariantHomotopicRel_of_infinite hfree hW hdim hV hf hg h
  exact differenceClass_eq_zero_of_homotopicRel h ⟨⟨F, fun t x hx ↦ hF t x hx⟩⟩ v

end TopComb.RelGCWComplex
