module

public import CoupledEmbeddability.GenericConfigurations
public import TopComb.Manifold.Multijet.Interpolate
public import TopComb.Manifold.Multijet.Baire
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Manifold.ChartedSpace

/-!
# Theorem 3.1 of Coupled embeddability

Use the open rectangle domain inside the ambient product of ordered pairs. Both this
domain and the restricted total space are open, so their tangent spaces are the ambient
ones. The test submanifold has its subspace topology, and need not be closed.
-/

@[expose] public section

noncomputable section

open TopComb.Multijet ContMDiffMap Set
open scoped ContDiff Manifold

namespace CoupledEmbeddability

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

variable {M N V : Type*} {p q d : ℕ}

local notation "Rectangles" => (M × M) × (N × N)

/-- The four evaluation sites in the order of §3.1. -/
def corner : Fin 4 → Rectangles → M × N :=
  ![fun z => (z.1.1, z.2.1), fun z => (z.1.2, z.2.2),
    fun z => (z.1.1, z.2.2), fun z => (z.1.2, z.2.1)]

theorem corner_injective {z : Rectangles} (h : z ∈ rectangleDomain M N) :
    Function.Injective (fun i => corner i z) := by
  intro i j
  obtain ⟨hx, hy⟩ := h
  fin_cases i <;> fin_cases j <;> simp [corner, hx, hy, Ne.symm hx, Ne.symm hy]

/-- The total space J over nondegenerate rectangles, in ambient coordinates. -/
def rectangleJetSpace (M N V : Type*) : Set (((M × M) × (N × N)) × (Fin 4 → V)) :=
  Prod.fst ⁻¹' rectangleDomain M N

/-- The section ψ_f, extended by the same formula to the ambient product. -/
def rectangleSection (f : M × N → V) (z : Rectangles) : Rectangles × (Fin 4 → V) :=
  (z, sectionMap corner f z)

theorem rectangleSection_mem (f : M × N → V) (z : Rectangles) :
    rectangleSection f z ∈ rectangleJetSpace M N V ↔ z ∈ rectangleDomain M N := Iff.rfl

variable [TopologicalSpace M] [ChartedSpace (E p) M]
  [TopologicalSpace N] [ChartedSpace (E q) N]

local notation "XModel" => (ModelWithCorners.prod 𝓘(ℝ, E p) 𝓘(ℝ, E q))
local notation "RModel" =>
  (ModelWithCorners.prod (ModelWithCorners.prod 𝓘(ℝ, E p) 𝓘(ℝ, E p))
    (ModelWithCorners.prod 𝓘(ℝ, E q) 𝓘(ℝ, E q)))
local notation "JModel" => (ModelWithCorners.prod RModel 𝓘(ℝ, Fin 4 → E d))
local notation "Maps" => C^∞⟮XModel, M × N; 𝓘(ℝ, E d), E d⟯

theorem contMDiff_corner (i : Fin 4) :
    ContMDiff RModel XModel ∞ (corner i : Rectangles → M × N) := by
  fin_cases i
  · exact (contMDiff_fst.comp contMDiff_fst).prodMk (contMDiff_fst.comp contMDiff_snd)
  · exact (contMDiff_snd.comp contMDiff_fst).prodMk (contMDiff_snd.comp contMDiff_snd)
  · exact (contMDiff_fst.comp contMDiff_fst).prodMk (contMDiff_snd.comp contMDiff_snd)
  · exact (contMDiff_snd.comp contMDiff_fst).prodMk (contMDiff_fst.comp contMDiff_snd)

theorem contMDiff_rectangleSection (f : Maps) :
    ContMDiff RModel JModel ∞ (rectangleSection f) :=
  contMDiff_id.prodMk (contMDiff_sectionMap contMDiff_corner f.contMDiff)

variable {L G : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [TopologicalSpace G] {K : ModelWithCorners ℝ L G}
  {W : Set (((M × M) × (N × N)) × (Fin 4 → E d))} [ChartedSpace G W]

variable (K W) in
/-- At each intersection of the section with W, the two tangent images span the
ambient tangent space. Transport identifies the tangent spaces at equal points. -/
def TransverseMaps : Set Maps :=
  {f | ∀ w : W, sectionMap corner f w.val.1 = w.val.2 →
    (mfderiv RModel JModel (rectangleSection f) w.val.1).range ⊔
      ((tangentSpaceCast JModel w.val (rectangleSection f w.val.1)).toContinuousLinearMap.comp
        (mfderiv K JModel (Subtype.val : W → _) w)).range = ⊤}

variable [T2Space M] [T2Space N] [SecondCountableTopology M] [SecondCountableTopology N]
  [IsManifold 𝓘(ℝ, E p) ∞ M] [IsManifold 𝓘(ℝ, E q) ∞ N]
  [FiniteDimensional ℝ L] [K.Boundaryless] [IsManifold K ∞ W]

private theorem generic_transverseMaps
    [t : TopologicalSpace C^∞⟮ModelWithCorners.prod 𝓘(ℝ, E p) 𝓘(ℝ, E q), M × N; 𝓘(ℝ, E d), E d⟯]
    (hs : manifoldStrongWhitneyTopology ≤ t) (hw : t ≤ manifoldWeakWhitneyTopology)
    (hJ : W ⊆ rectangleJetSpace M N (E d))
    (he : Manifold.IsSmoothEmbedding K JModel ∞ (Subtype.val : W → _)) :
    ResidualGδ (TransverseMaps (p := p) (q := q) K W) ∧
      (IsCompact W → IsOpen (TransverseMaps (p := p) (q := q) K W)) := by
  have ha := contMDiff_fst.comp he.contMDiff
  have hb := contMDiff_snd.comp he.contMDiff
  have hc := contMDiff_corner (p := p) (q := q) (M := M) (N := N)
  have h := generic_graphTransverse hs hw hc ha hb (fun w => corner_injective (hJ w.property))
  have heq : TransverseMaps (p := p) (q := q) K W =
      {f : Maps | ∀ w : W, graphTransverseAt RModel K (sectionMap corner f)
        (Prod.fst ∘ Subtype.val) (Prod.snd ∘ Subtype.val) w} := by
    ext f
    exact forall_congr' fun w =>
      (graphTransverseAt_iff_range_sup (contMDiff_sectionMap hc f.contMDiff) ha hb w).symm
  rw [heq]
  exact ⟨h.1, fun hW => h.2 (isCompact_iff_compactSpace.mp hW)⟩

open scoped TauCeti.ManifoldStrongWhitney in
/-- **Theorem 3.1.** In the strong Whitney topology, the maps whose sections are
transverse to W form a countable intersection of open dense sets. For compact W the
set of these maps is open. -/
theorem theorem_3_1 (hJ : W ⊆ rectangleJetSpace M N (E d))
    (he : Manifold.IsSmoothEmbedding K JModel ∞ (Subtype.val : W → _)) :
    ResidualGδ (TransverseMaps (p := p) (q := q) K W) ∧
      (IsCompact W → IsOpen (TransverseMaps (p := p) (q := q) K W)) :=
  generic_transverseMaps le_rfl
    manifoldStrongWhitneyTopology_le_manifoldWeakWhitneyTopology hJ he

open scoped TauCeti.ManifoldStrongWhitney in
/-- Density in the strong Whitney topology, including for noncompact source manifolds. -/
theorem theorem_3_1_dense (hJ : W ⊆ rectangleJetSpace M N (E d))
    (he : Manifold.IsSmoothEmbedding K JModel ∞ (Subtype.val : W → _)) :
    Dense (TransverseMaps (p := p) (q := q) K W) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (E p) M
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (E q) N
  have : BaireSpace Maps := baireSpace_smoothMaps_strong
  exact (theorem_3_1 hJ he).1.dense

open scoped TauCeti.ManifoldWeakWhitney in
/-- The two conclusions of Theorem 3.1 for the weak Whitney topology. -/
theorem theorem_3_1_weak (hJ : W ⊆ rectangleJetSpace M N (E d))
    (he : Manifold.IsSmoothEmbedding K JModel ∞ (Subtype.val : W → _)) :
    ResidualGδ (TransverseMaps (p := p) (q := q) K W) ∧
      (IsCompact W → IsOpen (TransverseMaps (p := p) (q := q) K W)) :=
  generic_transverseMaps manifoldStrongWhitneyTopology_le_manifoldWeakWhitneyTopology
    le_rfl hJ he

end CoupledEmbeddability
