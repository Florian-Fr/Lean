module

public import EuclideanRips.OpenStars
public import EuclideanRips.Sampling

@[expose] public section

/-!
# The nerve of sampled vertex stars

The Rips subcomplexes supported in vertex stars have nerve equal to the underlying complex,
provided the sample meets every face star. Contractibility of their intersections and the
covering property then give the homotopy equivalence in Theorem 5.4 of arXiv:1602.04131.
-/

noncomputable section

open Set Geometry TopComb PreAbstractSimplicialComplex AbstractSimplicialComplex

namespace EuclideanRips

open scoped Classical ContinuousMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The nerve-lemma step of Theorem 5.4 of arXiv:1602.04131. -/
theorem rips_model_of_stars (L : SimplicialComplex ℝ E) [Fintype L.vertices]
    (X : Finset E) (ε : ℝ)
    (hcover : ∀ s ∈ Rips X ε,
      ∃ v : L.vertices, ∀ x ∈ s, x ∈ openStar L {v})
    (hne : ∀ σ ∈ vertexComplex L, (X.filter (· ∈ openStar L σ)).Nonempty)
    (hcontr : ∀ σ ∈ vertexComplex L,
      ContractibleSpace (Nerve.Poly (Rips (X.filter (· ∈ openStar L σ)) ε))) :
    Nonempty (Nerve.Poly (Rips X ε) ≃ₕ Nerve.Poly (vertexComplex L)) := by
  classical
  let U : L.vertices → PreAbstractSimplicialComplex E :=
    fun v => Rips (X.filter (· ∈ openStar L {v})) ε
  have hU : ∀ v, (U v).faces.Nonempty := by
    intro v
    have hv : ({v} : Finset L.vertices) ∈ vertexComplex L := by
      change ({v} : Finset L.vertices).map (Function.Embedding.subtype _) ∈ L.faces
      simpa only [Finset.map_singleton, Function.Embedding.subtype_apply] using
        SimplicialComplex.mem_vertices.mp v.property
    obtain ⟨x, hx⟩ := hne {v} hv
    exact ⟨{x}, singleton_mem_Rips.mpr hx⟩
  have hN : (nerve (fun v => (U v).faces) hU).toPreAbstractSimplicialComplex =
      vertexComplex L := by
    apply SetLike.ext
    intro σ
    change (σ.Nonempty ∧ (⋂ v ∈ σ, (U v).faces).Nonempty) ↔ σ ∈ vertexComplex L
    constructor
    · rintro ⟨hσ, s, hs⟩
      obtain ⟨v, hv⟩ := hσ
      have hσ : σ.Nonempty := ⟨v, hv⟩
      have hsv : s ∈ U v := Set.mem_iInter₂.mp hs v hv
      obtain ⟨x, hx⟩ := hsv.1
      apply (openStar_nonempty_iff L hσ).mp
      refine ⟨x, (mem_openStar_iff_forall L hσ x).mpr ?_⟩
      intro w hw
      have hsw : s ∈ U w := Set.mem_iInter₂.mp hs w hw
      exact (Finset.mem_filter.mp (hsw.2.1 hx)).2
    · intro hσ
      have hσne := ((vertexComplex L).isRelLowerSet_faces hσ).1
      obtain ⟨x, hx⟩ := hne σ hσ
      obtain ⟨hxX, hxσ⟩ := Finset.mem_filter.mp hx
      refine ⟨hσne, {x}, Set.mem_iInter₂.mpr fun v hv => ?_⟩
      apply singleton_mem_Rips.mpr
      exact Finset.mem_filter.mpr ⟨hxX, (mem_openStar_iff_forall L hσne x).mp hxσ v hv⟩
  have hUP : ∀ v, U v ≤ Rips X ε :=
    fun v => Rips_mono (Finset.filter_subset _ _) ε
  have hc : ∀ s ∈ Rips X ε, ∃ v, s ∈ U v := by
    intro s hs
    obtain ⟨v, hv⟩ := hcover s hs
    exact ⟨v, hs.1, fun x hx => Finset.mem_filter.mpr ⟨hs.2.1 hx, hv x hx⟩, hs.2.2⟩
  have hinter (σ : Finset L.vertices) (hσ : σ.Nonempty) :
      (⨅ v ∈ σ, U v) = Rips (X.filter (· ∈ openStar L σ)) ε := by
    rw [show (⨅ v ∈ σ, U v) =
        ⨅ v ∈ σ, Rips (X.filter (· ∈ openStar L {v})) ε from rfl,
      iInf_Rips_filter X ε (fun v => openStar L {v}) σ hσ]
    congr 1
    ext x
    simp only [Finset.mem_filter]
    exact and_congr_right fun _ => (mem_openStar_iff_forall L hσ x).symm
  have hcontract : ∀ σ ∈ nerve (fun v => (U v).faces) hU,
      ContractibleSpace (Nerve.Poly (⨅ v ∈ σ, U v)) := by
    intro σ hσ
    have hσK : σ ∈ vertexComplex L := by
      rw [← hN]
      exact hσ
    rw [hinter σ ((vertexComplex L).isRelLowerSet_faces hσK).1]
    exact hcontr σ hσK
  obtain ⟨e⟩ := Nerve.nonempty_homotopyEquiv_nerve (finite_faces_Rips X ε) hUP hc hU hcontract
  exact ⟨e.trans (Nerve.congrHomeomorph hN).toHomotopyEquiv⟩

end EuclideanRips
