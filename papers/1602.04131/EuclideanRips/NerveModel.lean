module

public import EuclideanRips.OpenStars
public import EuclideanRips.Sampling

@[expose] public section

/-!
# The nerve of sampled vertex stars

`RipsSet F r` is the strict Rips complex of an arbitrary, possibly infinite, subset `F` of a
pseudometric space, as a precomplex on the ambient space. The Rips subcomplexes of `F` supported
in vertex stars have nerve equal to the underlying complex, provided `F` meets every face star.
Contractibility of their intersections and the covering property then give the homotopy
equivalences in Theorems 5.2 and 5.4 of arXiv:1602.04131 (`ripsSet_model_of_stars`); for a finite
sample this is `rips_model_of_stars`.
-/

noncomputable section

open Set Geometry TopComb PreAbstractSimplicialComplex AbstractSimplicialComplex

namespace EuclideanRips

open scoped Classical ContinuousMap

section Metric

variable {E : Type*} [PseudoMetricSpace E]

/-- The strict Rips complex `R(F; r)` of an arbitrary subset `F` (Section 5 of arXiv:1602.04131):
its faces are the nonempty finite subsets of `F` whose distinct points have distance below `r`. -/
def RipsSet (F : Set E) (r : ℝ) : PreAbstractSimplicialComplex E where
  faces := {s | s.Nonempty ∧ (s : Set E) ⊆ F ∧ (s : Set E).Pairwise (fun x y => dist x y < r)}
  isRelLowerSet_faces := by
    intro s hs
    exact ⟨hs.1, fun t hts ht => ⟨ht, (Finset.coe_subset.2 hts).trans hs.2.1,
      hs.2.2.mono (Finset.coe_subset.2 hts)⟩⟩

@[simp] theorem mem_RipsSet {F : Set E} {r : ℝ} {s : Finset E} :
    s ∈ RipsSet F r ↔ s.Nonempty ∧ (s : Set E) ⊆ F ∧
      (s : Set E).Pairwise (fun x y => dist x y < r) := Iff.rfl

/-- For a finite set, `RipsSet` is the finite Rips complex of Definition 1.1. -/
theorem RipsSet_coe (X : Finset E) (r : ℝ) : RipsSet (X : Set E) r = Rips X r := by
  apply SetLike.ext
  intro s
  rw [mem_RipsSet, mem_Rips, Finset.coe_subset]

theorem RipsSet_mono {F G : Set E} (h : F ⊆ G) (r : ℝ) : RipsSet F r ≤ RipsSet G r :=
  fun _ hs => ⟨hs.1, hs.2.1.trans h, hs.2.2⟩

/-- Intersections of Rips subcomplexes are Rips complexes of the intersections. -/
theorem iInf_RipsSet {ι : Type*} (r : ℝ) (U : ι → Set E) (σ : Finset ι) (hσ : σ.Nonempty) :
    (⨅ i ∈ σ, RipsSet (U i) r) = RipsSet (⋂ i ∈ σ, U i) r := by
  classical
  apply SetLike.ext
  intro s
  rw [Nerve.mem_iInf_finset, mem_RipsSet]
  constructor
  · rintro ⟨hne, hs⟩
    obtain ⟨i, hi⟩ := hσ
    exact ⟨hne, fun x hx => mem_iInter₂.2 fun j hj => (hs j hj).2.1 hx, (hs i hi).2.2⟩
  · rintro ⟨hne, hs, hp⟩
    exact ⟨hne, fun i hi => ⟨hne, fun x hx => mem_iInter₂.1 (hs hx) i hi, hp⟩⟩

omit [PseudoMetricSpace E] in
/-- The finite set `X` filtered by a set `G`, as a set, is `X ∩ G`. -/
theorem coe_filter_mem (X : Finset E) (G : Set E) :
    ((X.filter (· ∈ G) : Finset E) : Set E) = (X : Set E) ∩ G := by
  ext x
  simp

end Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The nerve-lemma step of Theorems 5.2 and 5.4 of arXiv:1602.04131, for an arbitrary set `F` of
points: if the Rips complexes of `F` in the open vertex stars cover `R(F; ε)`, meet every face
star, and are contractible on every face star, then `R(F; ε) ≃ K`. -/
theorem ripsSet_model_of_stars (L : SimplicialComplex ℝ E) [Fintype L.vertices]
    (F : Set E) (ε : ℝ)
    (hcover : ∀ s ∈ RipsSet F ε, ∃ v : L.vertices, ∀ x ∈ s, x ∈ openStar L {v})
    (hne : ∀ σ ∈ vertexComplex L, (F ∩ openStar L σ).Nonempty)
    (hcontr : ∀ σ ∈ vertexComplex L,
      ContractibleSpace (Nerve.Poly (RipsSet (F ∩ openStar L σ) ε))) :
    Nonempty (Nerve.Poly (RipsSet F ε) ≃ₕ Nerve.Poly (vertexComplex L)) := by
  classical
  let U : L.vertices → PreAbstractSimplicialComplex E := fun v => RipsSet (F ∩ openStar L {v}) ε
  have hsingle : ∀ (G : Set E) {x : E}, x ∈ G → ({x} : Finset E) ∈ RipsSet G ε := fun G x hx =>
    ⟨Finset.singleton_nonempty x, by simpa using hx, by simp⟩
  have hvK : ∀ v : L.vertices, ({v} : Finset L.vertices) ∈ vertexComplex L := by
    intro v
    change ({v} : Finset L.vertices).map (Function.Embedding.subtype _) ∈ L.faces
    simpa only [Finset.map_singleton, Function.Embedding.subtype_apply] using
      SimplicialComplex.mem_vertices.mp v.property
  have hU : ∀ v, (U v).faces.Nonempty := fun v =>
    ⟨_, hsingle _ (hne {v} (hvK v)).some_mem⟩
  have hinter : ∀ σ : Finset L.vertices, σ.Nonempty →
      ⋂ v ∈ σ, (F ∩ openStar L {v}) = F ∩ openStar L σ := by
    intro σ hσ
    ext x
    simp only [mem_iInter₂, mem_inter_iff, mem_openStar_iff_forall L hσ x]
    obtain ⟨w, hw⟩ := hσ
    exact ⟨fun h => ⟨(h w hw).1, fun v hv => (h v hv).2⟩, fun h v hv => ⟨h.1, h.2 v hv⟩⟩
  -- Claim A: the nerve of the cover is `K`.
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
      refine ⟨x, (mem_openStar_iff_forall L hσ x).mpr fun w hw => ?_⟩
      exact ((Set.mem_iInter₂.mp hs w hw).2.1 hx).2
    · intro hσ
      have hσne := ((vertexComplex L).isRelLowerSet_faces hσ).1
      obtain ⟨x, hxF, hxσ⟩ := hne σ hσ
      refine ⟨hσne, _, Set.mem_iInter₂.mpr fun v hv => hsingle _
        ⟨hxF, (mem_openStar_iff_forall L hσne x).mp hxσ v hv⟩⟩
  have hUP : ∀ v, U v ≤ RipsSet F ε := fun v => RipsSet_mono inter_subset_left ε
  have hc : ∀ s ∈ RipsSet F ε, ∃ v, s ∈ U v := by
    intro s hs
    obtain ⟨v, hv⟩ := hcover s hs
    exact ⟨v, hs.1, fun x hx => ⟨hs.2.1 hx, hv x hx⟩, hs.2.2⟩
  -- Claim B: the intersections are the Rips complexes of `F` on the open stars of faces.
  have hcontract : ∀ σ ∈ nerve (fun v => (U v).faces) hU,
      ContractibleSpace (Nerve.Poly (⨅ v ∈ σ, U v)) := by
    intro σ hσ
    have hσK : σ ∈ vertexComplex L := by
      rw [← hN]
      exact hσ
    have hσne := ((vertexComplex L).isRelLowerSet_faces hσK).1
    rw [show (⨅ v ∈ σ, U v) = RipsSet (F ∩ openStar L σ) ε by
      rw [iInf_RipsSet ε (fun v => F ∩ openStar L {v}) σ hσne, hinter σ hσne]]
    exact hcontr σ hσK
  obtain ⟨e⟩ := Nerve.nonempty_homotopyEquiv_nerve_of_finite_cover hUP hc hU hcontract
  exact ⟨e.trans (Nerve.congrHomeomorph hN).toHomotopyEquiv⟩

/-- The nerve-lemma step of Theorem 5.4 of arXiv:1602.04131. -/
theorem rips_model_of_stars (L : SimplicialComplex ℝ E) [Fintype L.vertices]
    (X : Finset E) (ε : ℝ)
    (hcover : ∀ s ∈ Rips X ε,
      ∃ v : L.vertices, ∀ x ∈ s, x ∈ openStar L {v})
    (hne : ∀ σ ∈ vertexComplex L, (X.filter (· ∈ openStar L σ)).Nonempty)
    (hcontr : ∀ σ ∈ vertexComplex L,
      ContractibleSpace (Nerve.Poly (Rips (X.filter (· ∈ openStar L σ)) ε))) :
    Nonempty (Nerve.Poly (Rips X ε) ≃ₕ Nerve.Poly (vertexComplex L)) := by
  have hset : ∀ σ, RipsSet ((X : Set E) ∩ openStar L σ) ε = Rips (X.filter (· ∈ openStar L σ)) ε :=
    fun σ => by rw [← coe_filter_mem, RipsSet_coe]
  obtain ⟨e⟩ := ripsSet_model_of_stars L (X : Set E) ε
    (fun s hs => hcover s (by rwa [RipsSet_coe] at hs))
    (fun σ hσ => by
      rw [← coe_filter_mem]
      exact Finset.coe_nonempty.2 (hne σ hσ))
    (fun σ hσ => by
      rw [hset]
      exact hcontr σ hσ)
  exact ⟨(Nerve.congrHomeomorph (RipsSet_coe X ε)).symm.toHomotopyEquiv.trans e⟩

end EuclideanRips
