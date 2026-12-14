module

public import EuclideanRips.NerveModel
public import EuclideanRips.StarConvex
public import EuclideanRips.Scale
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Finite Euclidean Rips models of polyhedra

Theorem 5.4 and Theorem II of arXiv:1602.04131. Open stars give a finite good cover.
A sufficiently dense finite sample makes their Rips subcomplexes contractible, and a
Lebesgue number ensures that they cover the Rips complex of the sample. The nerve lemma
identifies its homotopy type; a homothety normalizes the scale to one.
-/

@[expose] public section

noncomputable section

open Set Geometry TopComb PreAbstractSimplicialComplex AbstractSimplicialComplex
open scoped Classical
open scoped ContinuousMap

namespace EuclideanRips

/-- A finite family of positive real numbers has a common positive lower bound. -/
private theorem common_positive_bound {ι : Type*} [Fintype ι]
    (d : ι → ℝ) (hd : ∀ i, 0 < d i) : ∃ δ > 0, ∀ i, δ ≤ d i := by
  classical
  let S := insert 1 (Finset.univ.image d)
  have hS : S.Nonempty := Finset.insert_nonempty _ _
  refine ⟨S.min' hS, ?_, fun i => Finset.min'_le S _ ?_⟩
  · apply (Finset.lt_min'_iff S hS).2
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · norm_num
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
      exact hd i
  · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem d (Finset.mem_univ i))

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One density threshold makes all sampled face stars contractible. -/
theorem uniform_star_contractibility (L : SimplicialComplex ℝ E) [Fintype L.vertices]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ X : Finset E,
      (∀ σ ∈ vertexComplex L, ∀ y ∈ openStar L σ,
        ∃ x ∈ X, x ∈ openStar L σ ∧ dist x y < δ) →
      ∀ σ ∈ vertexComplex L,
        ContractibleSpace (Nerve.Poly (Rips (X.filter (· ∈ openStar L σ)) ε)) := by
  classical
  let Faces := {σ : Finset L.vertices // σ ∈ vertexComplex L}
  let : Fintype Faces := Fintype.ofFinite Faces
  choose d hd hcontract using fun σ : Faces =>
    lemma_5_3_of_nonempty (starConvex_openStar L σ.2)
      ⟨faceBarycenter L σ.1, faceBarycenter_mem_openStar L σ.2⟩
      (isBounded_openStar L σ.1) hε
  obtain ⟨δ, hδ, hδle⟩ := common_positive_bound d hd
  refine ⟨δ, hδ, fun X hX σ hσ => ?_⟩
  apply hcontract (⟨σ, hσ⟩ : Faces) (X.filter (· ∈ openStar L σ))
  · exact fun x hx => (Finset.mem_filter.1 hx).2
  · intro y hy
    obtain ⟨x, hx, hxσ, hxy⟩ := hX σ hσ y hy
    exact ⟨x, Finset.mem_filter.2 ⟨hx, hxσ⟩, hxy.trans_le (hδle ⟨σ, hσ⟩)⟩

/-- Theorem 5.4 of arXiv:1602.04131, with the uniform scale and density thresholds
supplied by its proof. Every sample dense in each face star has the required homotopy type. -/
theorem theorem_5_4_forall (L : SimplicialComplex ℝ E) [Fintype L.vertices] :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ δ > 0, ∀ X : Finset E,
      (X : Set E) ⊆ L.space →
      (∀ σ ∈ vertexComplex L, ∀ y ∈ openStar L σ,
        ∃ x ∈ X, x ∈ openStar L σ ∧ dist x y < δ) →
      Nonempty (Nerve.Poly (Rips X ε) ≃ₕ Nerve.Poly (vertexComplex L)) := by
  obtain ⟨ε₀, hε₀, hcover⟩ := exists_scale_for_cover (isCompact_geometricSpace L)
    (fun v : L.vertices => openStar L {v})
    (fun v => isOpen_openStar L {v}) (fun _ hx => exists_mem_openStar_singleton L hx)
  refine ⟨ε₀, hε₀, fun ε hε hεle => ?_⟩
  obtain ⟨δ, hδ, hcontract⟩ := uniform_star_contractibility L hε
  refine ⟨δ, hδ, fun X hXS hXd => rips_model_of_stars L X ε
    (hcover ε hε hεle X hXS) ?_ (hcontract X hXd)⟩
  intro σ hσ
  obtain ⟨x, hx, hxσ, -⟩ := hXd σ hσ _ (faceBarycenter_mem_openStar L hσ)
  exact ⟨x, Finset.mem_filter.2 ⟨hx, hxσ⟩⟩

/-- Theorem 5.4 of arXiv:1602.04131. A finite geometric simplicial complex is homotopy
equivalent to a Rips complex on a finite subset of its geometric realization. -/
theorem theorem_5_4 [ProperSpace E] (L : SimplicialComplex ℝ E) (hL : L.faces.Finite) :
    ∃ ε > 0, ∃ X : Finset E, (X : Set E) ⊆ L.space ∧
      Nonempty (Nerve.Poly (Rips X ε) ≃ₕ Nerve.Poly (vertexComplex L)) := by
  classical
  let : Fintype L.vertices := (finite_vertices hL).fintype
  obtain ⟨ε, hε, h⟩ := theorem_5_4_forall L
  obtain ⟨δ, hδ, hmodel⟩ := h ε hε le_rfl
  let Faces := {σ : Finset L.vertices // σ ∈ vertexComplex L}
  let : Fintype Faces := Fintype.ofFinite Faces
  obtain ⟨X, hXS, hXd⟩ := exists_simultaneous_samples
    (fun σ : Faces => openStar L σ.1) (fun _ => δ) (fun _ => hδ)
    (fun σ => isBounded_openStar L σ.1) (fun σ => openStar_subset_space L σ.1)
  exact ⟨ε, hε, X, hXS, hmodel X hXS (fun σ hσ => hXd ⟨σ, hσ⟩)⟩

end InnerProduct

/-- Theorem II of arXiv:1602.04131. Every finite simplicial complex PL-embeddable in
Euclidean `n`-space is homotopy equivalent to the scale-one Rips complex of a finite
subset of that same Euclidean space. -/
theorem theorem_II {n : ℕ} {V : Type*} [Fintype V] (K : AbstractSimplicialComplex V)
    (hK : ∃ L : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)), L.faces.Finite ∧
      K.toPreAbstractSimplicialComplex.PLHomeomorphic (vertexComplex L)) :
    ∃ X : Finset (EuclideanSpace ℝ (Fin n)),
      Nonempty (Nerve.Poly (Rips X 1) ≃ₕ K.Realization) := by
  classical
  obtain ⟨L, hL, hPL⟩ := hK
  obtain ⟨ε, hε, X, -, e⟩ := theorem_5_4 L hL
  obtain ⟨e⟩ := e
  obtain ⟨p, -⟩ := plHomeomorphic_iff.1 hPL
  refine ⟨X.image (fun x => ε⁻¹ • x), ?_⟩
  exact ⟨(scaleHomeomorph X ε hε).symm.toHomotopyEquiv.trans
    (e.trans (p.symm.toHomotopyEquiv.trans (Nerve.realizationHomeomorph K).symm.toHomotopyEquiv))⟩

end EuclideanRips
