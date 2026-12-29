module

public import TopComb.MetricThickening.Vietoris.Dugundji

@[expose] public section

/-!
# Absolute neighborhood retracts

A metrizable space `Y` is an absolute neighborhood retract for metrizable spaces (`TopComb.IsANR`)
if the image of every closed embedding of `Y` into a metrizable space `Z` is a retract of a
neighborhood of it in `Z`. It is an absolute neighborhood extensor (`TopComb.IsANE`) if every
continuous map from a closed subset of a metrizable space `Z` to `Y` extends to an open neighborhood
of this subset.

* A metrizable absolute neighborhood extensor is an absolute neighborhood retract
  (`IsANE.isANR`).
* The converse holds as well (`IsANR.isANE`). For a metric on `Y`, the Dirac measures form a closed
  subset of the space of finitely supported probability measures on `Y` that is isometric to `Y`
  (`FiniteProbability.isClosed_range_dirac`). By Dugundji's theorem a map from a closed subset of
  `Z` to `Y` extends to a map from `Z` to this space of measures, and a retraction of a neighborhood
  of `Y` in the space of measures gives the extension.

The definitions quantify over the spaces `Z` of one universe. A space that has the retraction
property for the spaces `Z` of its own universe has both properties for all universes
(`IsANR.isANE`, `IsANR.of_universe`).

Source: K. Borsuk, *Theory of Retracts*, and J. Dugundji, *An extension of Tietze's
theorem*, Pacific J. Math. 1 (1951), 353–367; the embedding by Dirac measures replaces the
embedding of M. Wojdysławski in a space of functions.
-/

open Set Metric Filter Topology Function TopologicalSpace

universe v u

namespace TopComb

/-- The space `Y` is an **absolute neighborhood retract** for metrizable spaces: it is metrizable,
and for every closed embedding `e` of `Y` into a metrizable space `Z` there are an open neighborhood
`N` of the image and a continuous map `ρ : N → Y` with `ρ (e y) = y` for all `y`. The spaces `Z` lie
in the universe `v`. -/
def IsANR (Y : Type u) [TopologicalSpace Y] : Prop :=
  MetrizableSpace Y ∧ ∀ (Z : Type v) [TopologicalSpace Z] [MetrizableSpace Z] (e : Y → Z),
    IsClosedEmbedding e → ∃ N : Set Z, IsOpen N ∧ range e ⊆ N ∧
      ∃ ρ : N → Y, Continuous ρ ∧ ∀ (y : Y) (h : e y ∈ N), ρ ⟨e y, h⟩ = y

/-- The space `Y` is an **absolute neighborhood extensor** for metrizable spaces: every continuous
map from a closed subset `A` of a metrizable space `Z` to `Y` extends to an open neighborhood of
`A`. The spaces `Z` lie in the universe `v`. -/
def IsANE (Y : Type u) [TopologicalSpace Y] : Prop :=
  ∀ (Z : Type v) [TopologicalSpace Z] [MetrizableSpace Z] (A : Set Z), IsClosed A →
    ∀ f : C(A, Y), ∃ (N : Set Z) (_ : IsOpen N) (hAN : A ⊆ N) (g : C(N, Y)),
      ∀ a : A, g ⟨a, hAN a.2⟩ = f a

variable {Y : Type u} [TopologicalSpace Y]

/-- A metrizable absolute neighborhood extensor is an absolute neighborhood retract. -/
theorem IsANE.isANR [MetrizableSpace Y] (hY : IsANE.{v} Y) : IsANR.{v} Y := by
  refine ⟨inferInstance, fun Z _ _ e he => ?_⟩
  let φ := he.isEmbedding.toHomeomorph
  obtain ⟨N, hN, hAN, g, hg⟩ := hY Z (range e) he.isClosed_range ⟨φ.symm, φ.symm.continuous⟩
  refine ⟨N, hN, hAN, g, g.continuous, fun y h => ?_⟩
  exact (hg ⟨e y, mem_range_self y⟩).trans (φ.symm_apply_apply y)

/-- The Dirac measures form a closed subset of the finitely supported probability measures on a
metric space. -/
theorem FiniteProbability.isClosed_range_dirac (X : Type u) [MetricSpace X] :
    IsClosed (range (dirac : X → FiniteProbability X)) := by
  refine isClosed_of_closure_subset fun μ hμ => ?_
  obtain ⟨x, hx⟩ := μ.support_nonempty
  have hpos : 0 < μ.weights x := lt_of_le_of_ne (μ.nonneg x) (Finsupp.mem_support_iff.1 hx).symm
  -- a Dirac measure near `μ` is near the Dirac measure of `x`
  have hdist (y : X) : μ.weights x * dist x y ≤ dist μ (dirac y) := by
    rw [dist_dirac_right]
    exact Finset.single_le_sum (f := fun z => μ.weights z * dist z y)
      (fun z _ => mul_nonneg (μ.nonneg z) dist_nonneg) hx
  refine ⟨x, (dist_le_zero.1 (le_of_forall_pos_le_add fun ε hε => ?_)).symm⟩
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := Metric.mem_closure_iff.1 hμ (min (ε / 2) (μ.weights x * (ε / 2)))
    (by positivity)
  have h1 : dist x y ≤ ε / 2 :=
    le_of_mul_le_mul_left ((hdist y).trans (hy.le.trans (min_le_right _ _))) hpos
  have h2 := dist_triangle_right μ (dirac x) (dirac y)
  rw [dist_dirac] at h2
  linarith [hy.le.trans (min_le_left _ _)]

/-- An absolute neighborhood retract is an absolute neighborhood extensor. It is enough to know the
retraction property for spaces in the universe of `Y`. -/
theorem IsANR.isANE (hY : IsANR.{u} Y) : IsANE.{v} Y := by
  intro Z _ _ A hA f
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, isOpen_empty, subset_rfl, f, fun a => a.2.elim⟩
  have := hY.1
  let := metrizableSpaceMetric Y
  obtain ⟨M, hM, hYM, ρ, hρ, hρe⟩ := hY.2 (FiniteProbability Y) FiniteProbability.dirac
    ⟨FiniteProbability.isometry_dirac.isEmbedding, FiniteProbability.isClosed_range_dirac Y⟩
  obtain ⟨F, hF⟩ := exists_continuous_extension_finiteProbability hA hne
    (FiniteProbability.isometry_dirac.continuous.comp f.continuous)
  have hAN : A ⊆ F ⁻¹' M := fun a ha => by
    rw [mem_preimage, hF ⟨a, ha⟩]
    exact hYM (mem_range_self _)
  refine ⟨F ⁻¹' M, hM.preimage F.continuous, hAN, ⟨fun z => ρ ⟨F z, z.2⟩,
    hρ.comp ((F.continuous.comp continuous_subtype_val).subtype_mk _)⟩, fun a => ?_⟩
  exact (congrArg ρ (Subtype.ext (hF a))).trans (hρe (f a) (hYM (mem_range_self _)))

/-- The absolute neighborhood retracts are the metrizable absolute neighborhood extensors. -/
theorem isANR_iff_isANE : IsANR.{u} Y ↔ MetrizableSpace Y ∧ IsANE.{u} Y :=
  ⟨fun h => ⟨h.1, h.isANE⟩, fun ⟨_, h⟩ => h.isANR⟩

/-- A space that is an absolute neighborhood retract with respect to the metrizable spaces of its
own universe is one with respect to the metrizable spaces of every universe. -/
theorem IsANR.of_universe (hY : IsANR.{u} Y) : IsANR.{v} Y :=
  have := hY.1
  hY.isANE.isANR

end TopComb
