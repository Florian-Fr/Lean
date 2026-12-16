module

public import EuclideanRips.NerveModel
public import TopComb.Rips.Hausmann

/-!
# Rips complexes with infinite vertex sets

Lemma 5.1 and Theorem 5.2 of arXiv:1602.04131, on the Rips complexes `RipsSet F r` of possibly
infinite sets `F`. Their polyhedra `Nerve.Poly (RipsSet F r)` carry the weak topology.

* Lemma 5.1: the linear homotopy to the center of a star-shaped set is a crushing in the sense
  of Hausmann (`TopComb.Rips.IsCrushing`), and Hausmann's theorem, proved in the library as
  `TopComb.Rips.contractibleSpace_vietorisRipsComplex_of_isCrushing`, makes the Rips complex
  contractible.
* Theorem 5.2: the Rips complexes of the open vertex stars cover `R(|K|; ε)` for `ε` below a
  Lebesgue number of the cover of `|K|` by the open vertex stars (Claim C), their nerve is `K`
  (Claim A), and their intersections are Rips complexes of open stars of faces, contractible by
  Lemma 5.1 (Claim B). The nerve lemma for finite covers of complexes with infinitely many faces
  (`TopComb.Nerve.nonempty_homotopyEquiv_nerve_of_finite_cover`, through
  `ripsSet_model_of_stars`) concludes.
-/

@[expose] public section

noncomputable section

open Set Geometry TopComb PreAbstractSimplicialComplex AbstractSimplicialComplex
open scoped ContinuousMap

namespace EuclideanRips

section Metric

variable {E : Type*} [PseudoMetricSpace E]

/-- `R(F; r)` is the Vietoris–Rips complex of the metric subspace `F`, relabeled into the
ambient space. -/
theorem RipsSet_eq_map [DecidableEq E] (F : Set E) {r : ℝ} (hr : 0 < r) :
    RipsSet F r = (vietorisRipsComplex F r hr).toPreAbstractSimplicialComplex.map
      (Function.Embedding.subtype (· ∈ F)) := by
  classical
  apply SetLike.ext
  intro s
  rw [mem_RipsSet, mem_map_iff]
  constructor
  · rintro ⟨hne, hsF, hp⟩
    refine ⟨s.subtype (· ∈ F), ?_, ?_⟩
    · rw [mem_toPreAbstractSimplicialComplex, mem_vietorisRipsComplex_iff]
      obtain ⟨x, hx⟩ := hne
      refine ⟨⟨⟨x, hsF hx⟩, Finset.mem_subtype.2 hx⟩, fun a ha b hb => ?_⟩
      rw [Subtype.dist_eq]
      by_cases hab : (a : E) = b
      · rw [hab, dist_self]
        exact hr
      · exact hp (Finset.mem_subtype.1 ha) (Finset.mem_subtype.1 hb) hab
    · rw [← Finset.map_eq_image]
      exact Finset.subtype_map_of_mem fun x hx => hsF hx
  · rintro ⟨σ, hσ, rfl⟩
    rw [mem_toPreAbstractSimplicialComplex, mem_vietorisRipsComplex_iff] at hσ
    refine ⟨hσ.1.image _, ?_, ?_⟩
    · intro x hx
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
      exact a.2
    · intro x hx y hy _
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
      exact hσ.2 a ha b hb

/-- The polyhedron of `R(F; r)` is the realization of the Vietoris–Rips complex of `F`. -/
def ripsSetHomeomorph [DecidableEq E] (F : Set E) {r : ℝ} (hr : 0 < r) :
    Nerve.Poly (RipsSet F r) ≃ₜ Realization (vietorisRipsComplex F r hr) :=
  (Nerve.congrHomeomorph (RipsSet_eq_map F hr)).trans
    ((Nerve.relabelHomeomorph _ _).symm.trans (Nerve.realizationHomeomorph _).symm)

end Metric

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The linear homotopy `h(x, t) = t x + (1 - t) o` of a set star-shaped about `o`, which stays
in the set (proof of Lemma 5.1 of arXiv:1602.04131). -/
def starCrushing {F : Set E} {o : E} (hF : StarConvex ℝ o F) : C(F × unitInterval, F) where
  toFun p := ⟨o + (p.2 : ℝ) • ((p.1 : E) - o), by
    have h := hF p.1.2 (sub_nonneg.2 p.2.2.2) p.2.2.1 (sub_add_cancel 1 (p.2 : ℝ))
    convert h using 1
    rw [smul_sub, sub_smul, one_smul]
    abel⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_const.add ((continuous_subtype_val.comp continuous_snd).smul
      ((continuous_subtype_val.comp continuous_fst).sub continuous_const))

/-- The linear homotopy to the center is a crushing (proof of Lemma 5.1 of arXiv:1602.04131): it
scales distances by `t`. -/
theorem isCrushing_starCrushing {F : Set E} {o : E} (hF : StarConvex ℝ o F) (hne : F.Nonempty) :
    TopComb.Rips.IsCrushing (starCrushing hF) ⟨o, hF.mem hne⟩ where
  apply_one x := Subtype.ext (by simp [starCrushing])
  apply_zero x := Subtype.ext (by simp [starCrushing])
  dist_le x y s t hst := by
    have key : ∀ u : unitInterval,
        dist (starCrushing hF (x, u)) (starCrushing hF (y, u)) = (u : ℝ) * dist x y := by
      intro u
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      change ‖o + (u : ℝ) • ((x : E) - o) - (o + (u : ℝ) • ((y : E) - o))‖ = _
      rw [show o + (u : ℝ) • ((x : E) - o) - (o + (u : ℝ) • ((y : E) - o)) =
        (u : ℝ) • ((x : E) - y) by rw [smul_sub, smul_sub, smul_sub]; abel,
        norm_smul, Real.norm_of_nonneg u.2.1]
    rw [key, key]
    exact mul_le_mul_of_nonneg_right hst dist_nonneg

/-- Lemma 5.1 of arXiv:1602.04131: for a star-shaped set `F` and every `r > 0`, the Rips complex
`R(F; r)` is contractible. The paper assumes `F` bounded; the crushing argument does not use it. -/
theorem lemma_5_1 {F : Set E} {o : E} (hF : StarConvex ℝ o F) (hne : F.Nonempty)
    {r : ℝ} (hr : 0 < r) :
    ContractibleSpace (Nerve.Poly (RipsSet F r)) := by
  classical
  have := TopComb.Rips.contractibleSpace_vietorisRipsComplex_of_isCrushing
    (isCrushing_starCrushing hF hne) r hr
  exact (ripsSetHomeomorph F hr).contractibleSpace

/-- The nerve-lemma step of Theorem 5.2 of arXiv:1602.04131 (Claims A and B): if the Rips
complexes of the open vertex stars cover `R(|K|; ε)` (Claim C), then `R(|K|; ε) ≃ K`. -/
theorem rips_space_model_of_stars (L : SimplicialComplex ℝ E) [Fintype L.vertices]
    {ε : ℝ} (hε : 0 < ε)
    (hcover : ∀ s ∈ RipsSet L.space ε, ∃ v : L.vertices, ∀ x ∈ s, x ∈ openStar L {v}) :
    Nonempty (Nerve.Poly (RipsSet L.space ε) ≃ₕ Nerve.Poly (vertexComplex L)) := by
  classical
  have hstar : ∀ σ, L.space ∩ openStar L σ = openStar L σ :=
    fun σ => inter_eq_right.2 (openStar_subset_space L σ)
  refine ripsSet_model_of_stars L L.space ε hcover (fun σ hσ => ?_) (fun σ hσ => ?_)
  · rw [hstar]
    exact ⟨_, faceBarycenter_mem_openStar L hσ⟩
  · rw [hstar]
    exact lemma_5_1 (starConvex_openStar L hσ) ⟨_, faceBarycenter_mem_openStar L hσ⟩ hε

/-- Theorem 5.2 of arXiv:1602.04131: for every finite simplicial complex `K` linearly embedded in
a real normed space there is `ε₀ > 0` such that `R(|K|; ε) ≃ K` for all `0 < ε < ε₀`. -/
theorem theorem_5_2 (L : SimplicialComplex ℝ E) (hL : L.faces.Finite) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      Nonempty (Nerve.Poly (RipsSet L.space ε) ≃ₕ Nerve.Poly (vertexComplex L)) := by
  classical
  let : Fintype L.vertices := (finite_vertices hL).fintype
  -- Claim C, with a Lebesgue number of the cover of `|K|` by the open vertex stars.
  obtain ⟨ε₀, hε₀, hcover⟩ := exists_scale_for_cover (isCompact_geometricSpace L)
    (fun v : L.vertices => openStar L {v}) (fun v => isOpen_openStar L {v})
    (fun _ hx => exists_mem_openStar_singleton L hx)
  refine ⟨ε₀, hε₀, fun ε hε hεlt => rips_space_model_of_stars L hε fun s hs => ?_⟩
  exact hcover ε hε hεlt.le s hs.2.1 s ⟨hs.1, subset_rfl, hs.2.2⟩

end Normed

end EuclideanRips
