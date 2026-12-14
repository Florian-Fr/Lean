module

public import EuclideanRips.Basic
public import TopComb.Nerve.NerveLemma
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Finite samples and covers

Finite samples can be chosen simultaneously dense in finitely many bounded subsets of a
proper metric space. A Lebesgue number for a relatively open cover ensures that every
sufficiently small Rips simplex lies in one member of that cover. These are the sampling
and covering steps of Theorem 5.4 of arXiv:1602.04131.
-/

@[expose] public section

noncomputable section

open Set Metric
open TopComb AbstractSimplicialComplex PreAbstractSimplicialComplex

namespace EuclideanRips

open scoped Classical

variable {E : Type*} [MetricSpace E]

/-- A finite sample of a bounded subset can be chosen inside that subset. -/
theorem exists_dense_sample [ProperSpace E] {F : Set E} (hF : Bornology.IsBounded F)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ X : Finset E, (X : Set E) ⊆ F ∧ ∀ y ∈ F, ∃ x ∈ X, dist x y < δ := by
  classical
  obtain ⟨X, hXF, hX, hd⟩ := exists_finite_cover_balls_of_isCompact_closure
    hF.isCompact_closure hδ
  refine ⟨hX.toFinset, by simpa using hXF, ?_⟩
  intro y hy
  obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.1 (hd hy)
  exact ⟨x, hX.mem_toFinset.2 hx, by simpa [dist_comm] using hyx⟩

/-- A single finite sample meets each of finitely many bounded sets densely. -/
theorem exists_simultaneous_samples [ProperSpace E] {ι : Type*} [Fintype ι]
    (F : ι → Set E) (δ : ι → ℝ) (hδ : ∀ i, 0 < δ i)
    (hF : ∀ i, Bornology.IsBounded (F i)) {S : Set E} (hFS : ∀ i, F i ⊆ S) :
    ∃ X : Finset E, (X : Set E) ⊆ S ∧
      ∀ i, ∀ y ∈ F i, ∃ x ∈ X, x ∈ F i ∧ dist x y < δ i := by
  classical
  choose X hXF hXd using fun i => exists_dense_sample (hF i) (hδ i)
  refine ⟨Finset.univ.biUnion X, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, -, hxi⟩ := Finset.mem_biUnion.1 hx
    exact hFS i (hXF i hxi)
  · intro i y hy
    obtain ⟨x, hx, hxy⟩ := hXd i y hy
    exact ⟨x, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hx⟩, hXF i hx, hxy⟩

/-- A Lebesgue number for a relative cover also covers every sufficiently small Rips face. -/
theorem exists_scale_for_cover {ι : Type*} {S : Set E} (hS : IsCompact S)
    (U : ι → Set E) (hU : ∀ i, IsOpen ((Subtype.val : S → E) ⁻¹' U i))
    (hcover : ∀ x ∈ S, ∃ i, x ∈ U i) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ X : Finset E, (X : Set E) ⊆ S →
      ∀ s ∈ Rips X ε, ∃ i, ∀ x ∈ s, x ∈ U i := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS
  obtain ⟨ε₀, hε₀, hc⟩ := lebesgue_number_lemma_of_metric (s := (Set.univ : Set S))
    isCompact_univ hU (by
      intro x _
      obtain ⟨i, hi⟩ := hcover x x.2
      exact Set.mem_iUnion.2 ⟨i, hi⟩)
  refine ⟨ε₀, hε₀, fun ε hε hεle X hXS s hs => ?_⟩
  obtain ⟨y, hy⟩ := hs.1
  obtain ⟨i, hi⟩ := hc ⟨y, hXS (hs.2.1 hy)⟩ (Set.mem_univ _)
  refine ⟨i, fun x hx => ?_⟩
  apply hi (show (⟨x, hXS (hs.2.1 hx)⟩ : S) ∈ ball ⟨y, hXS (hs.2.1 hy)⟩ ε₀ from ?_)
  exact lt_of_lt_of_le (((mem_Rips_iff hε).1 hs).2.2 x hx y hy) hεle

/-- Intersections of finite Rips subcomplexes are computed by intersecting their point sets. -/
theorem iInf_Rips_filter {ι : Type*} [DecidableEq E] (X : Finset E) (r : ℝ)
    (U : ι → Set E) (σ : Finset ι) (hσ : σ.Nonempty) :
    (⨅ i ∈ σ, Rips (X.filter (· ∈ U i)) r) =
      Rips (X.filter (fun x => ∀ i ∈ σ, x ∈ U i)) r := by
  classical
  apply SetLike.ext
  intro s
  rw [Nerve.mem_iInf_finset, mem_Rips]
  constructor
  · rintro ⟨hne, hs⟩
    obtain ⟨i, hi⟩ := hσ
    refine ⟨hne, ?_, (hs i hi).2.2⟩
    intro x hx
    refine Finset.mem_filter.2 ⟨(Finset.mem_filter.1 ((hs i hi).2.1 hx)).1, ?_⟩
    exact fun j hj => (Finset.mem_filter.1 ((hs j hj).2.1 hx)).2
  · rintro ⟨hne, hs, hp⟩
    refine ⟨hne, fun i hi => ⟨hne, ?_, hp⟩⟩
    intro x hx
    obtain ⟨hxX, hxU⟩ := Finset.mem_filter.1 (hs hx)
    exact Finset.mem_filter.2 ⟨hxX, hxU i hi⟩

end EuclideanRips
