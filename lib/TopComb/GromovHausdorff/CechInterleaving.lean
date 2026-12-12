module

public import PaperLib.AlgebraicTopology.SimplicialComplex.MetricComplex

/-!
# Correspondences and ambient Čech complexes

Let `Z` be a pseudometric space and `X ⊆ Z` with `2 d_GH(X, Z) < r`. For every `ε > 0` there are
simplicial maps of ambient Čech complexes (balls in `Z`)
`h̄ : Č(Z; ε) → Č(X; r + ε)` and `ḡ : Č(X; r + ε) → Č(Z; 3 r + 2 ε)` whose composite is contiguous
to the inclusion `Č(Z; ε) → Č(Z; 3 r + 2 ε)`. This is Lemma 2.1 of arXiv:2309.16648
(H. Adams, F. Frick, S. Majhi, N. McBride), the Čech analogue of the Adams–Bush–Frick
interleaving `AbstractSimplicialComplex.exists_vietorisRips_interleaving_of_edistortion_lt`.
The maps come from a correspondence `C ⊆ X × Z` of distortion `< r`: `h̄` sends `z` to some `x`
with `(x, z) ∈ C`, and `ḡ` sends `x` to some `z` with `(x, z) ∈ C`.

## Main results

* `TopComb.exists_cech_interleaving_of_edistortion_lt`: the interleaving from a correspondence.
* `TopComb.exists_cech_interleaving_of_correspondenceEGHDist_lt`: the interleaving from the
  correspondence Gromov–Hausdorff distance (Lemma 2.1 of arXiv:2309.16648).
-/

@[expose] public section

open AbstractSimplicialComplex Metric
open PreAbstractSimplicialComplex (SimplicialMap AreContiguous)

namespace TopComb

variable {Z : Type*} [PseudoMetricSpace Z] [DecidableEq Z]

/-- **Correspondences and ambient Čech complexes** (arXiv:2309.16648, Lemma 2.1, from a
correspondence): from a correspondence `C ⊆ X × Z` with `edis(C) < r` and `ε > 0`, simplicial
maps `Č(Z; ε) → Č(X; r + ε) → Č(Z; 3 r + 2 ε)` of ambient Čech complexes whose composite is
contiguous to the inclusion. -/
theorem exists_cech_interleaving_of_edistortion_lt (X : Set Z) {C : Set (X × Z)}
    (hC : IsCorrespondence C) {r ε : ℝ} (hr : edistortion C < ENNReal.ofReal r) (hε : 0 < ε) :
    ∃ (hBar : SimplicialMap (cechComplex (Set.univ : Set Z) ε hε).toPreAbstractSimplicialComplex
        (cechComplex X (r + ε) (by
          linarith [ENNReal.ofReal_pos.mp (bot_le.trans_lt hr)])).toPreAbstractSimplicialComplex)
      (gBar : SimplicialMap
        (cechComplex X (r + ε) (by
          linarith [ENNReal.ofReal_pos.mp (bot_le.trans_lt hr)])).toPreAbstractSimplicialComplex
        (cechComplex (Set.univ : Set Z) (3 * r + 2 * ε) (by
          linarith [ENNReal.ofReal_pos.mp (bot_le.trans_lt hr)])).toPreAbstractSimplicialComplex),
      AreContiguous (gBar.comp hBar)
        (cechComplexInclusion (Set.univ : Set Z) (r₁ := ε) (r₂ := 3 * r + 2 * ε) hε
          (by linarith [ENNReal.ofReal_pos.mp (bot_le.trans_lt hr)])
          (by linarith [ENNReal.ofReal_pos.mp (bot_le.trans_lt hr)])) := by
  have hr_pos : 0 < r := ENNReal.ofReal_pos.mp (bot_le.trans_lt hr)
  have hdist_lt : ∀ {a₁ a₂ : X} {b₁ b₂ : Z}, (a₁, b₁) ∈ C → (a₂, b₂) ∈ C →
      |dist (a₁ : Z) a₂ - dist b₁ b₂| < r := fun {a₁ a₂ b₁ b₂} hp hq ↦
    (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp (calc
      ENNReal.ofReal |dist (a₁ : Z) a₂ - dist b₁ b₂|
        = edist (dist a₁ a₂) (dist b₁ b₂) := by rw [edist_dist, Real.dist_eq]; rfl
      _ ≤ edistortion C := edist_dist_le_edistortion hp hq
      _ < ENNReal.ofReal r := hr)
  let h : Z → X := fun z ↦ (hC.exists_left z).choose
  let g : X → Z := fun x ↦ (hC.exists_right x).choose
  have hh : ∀ z : Z, (h z, z) ∈ C := fun z ↦ (hC.exists_left z).choose_spec
  have hg : ∀ x : X, (x, g x) ∈ C := fun x ↦ (hC.exists_right x).choose_spec
  -- `h̄`: the centre `z` of a face of `Č(Z; ε)` gives the centre `h z` of its image.
  let hBar : SimplicialMap (cechComplex (Set.univ : Set Z) ε hε).toPreAbstractSimplicialComplex
      (cechComplex X (r + ε) (by linarith)).toPreAbstractSimplicialComplex :=
    ⟨fun z ↦ h z, fun σ hσ ↦ by
      obtain ⟨hne, z, hz⟩ := mem_cechComplex_iff.mp hσ
      refine mem_cechComplex_iff.mpr ⟨hne.image _, (h z : Z), fun x hx ↦ ?_⟩
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
      linarith [(abs_lt.mp (hdist_lt (hh z) (hh w))).2, hz w hw]⟩
  -- `ḡ`: a face of `Č(X; r + ε)` has diameter `< 2 r + 2 ε`; centre `g x₀` for a vertex `x₀`.
  let gBar : SimplicialMap (cechComplex X (r + ε) (by linarith)).toPreAbstractSimplicialComplex
      (cechComplex (Set.univ : Set Z) (3 * r + 2 * ε)
        (by linarith)).toPreAbstractSimplicialComplex :=
    ⟨fun x ↦ ⟨g x, Set.mem_univ _⟩, fun σ hσ ↦ by
      obtain ⟨⟨x₀, hx₀⟩, z, hz⟩ := mem_cechComplex_iff.mp hσ
      refine mem_cechComplex_iff.mpr ⟨⟨_, Finset.mem_image_of_mem _ hx₀⟩, g x₀, fun w hw ↦ ?_⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
      have h1 : dist (x₀ : Z) x < 2 * r + 2 * ε := by
        linarith [dist_triangle (x₀ : Z) z x, dist_comm (x₀ : Z) z, hz x₀ hx₀, hz x hx]
      linarith [(abs_lt.mp (hdist_lt (hg x₀) (hg x))).1]⟩
  refine ⟨hBar, gBar, fun σ hσ ↦ ?_⟩
  obtain ⟨hne, z, hz⟩ := mem_cechComplex_iff.mp hσ
  refine mem_cechComplex_iff.mpr ⟨(hne.image _).mono Finset.subset_union_left, z, fun u hu ↦ ?_⟩
  rcases Finset.mem_union.mp hu with hu | hu
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
    -- `d(z, g (h w)) < d(h z, h w) + r < d(z, w) + 2 r < 2 r + ε`.
    have hval : (((gBar.comp hBar) w : Set.univ) : Z) = g (h w) := by
      simp only [SimplicialMap.comp_apply, gBar, hBar, SimplicialMap.coe_mk]
    rw [hval]
    linarith [(abs_lt.mp (hdist_lt (hh z) (hg (h w)))).1, (abs_lt.mp (hdist_lt (hh z) (hh w))).2,
      hz w hw]
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
    have hval : ((cechComplexInclusion (Set.univ : Set Z) (r₁ := ε) (r₂ := 3 * r + 2 * ε) hε
        (by linarith) (by linarith) w : Set.univ) : Z) = w := by
      simp only [cechComplexInclusion_apply]
    rw [hval]
    linarith [hz w hw]

/-- **Correspondences and ambient Čech complexes** (Lemma 2.1 of arXiv:2309.16648): for
`X ⊆ Z` with `2 d_GH(X, Z) < r` and `ε > 0` there are simplicial maps
`h̄ : Č(Z; ε) → Č(X; r + ε)` and `ḡ : Č(X; r + ε) → Č(Z; 3 r + 2 ε)` of ambient Čech complexes
(balls in `Z`) with `ḡ ∘ h̄` contiguous to the inclusion `Č(Z; ε) → Č(Z; 3 r + 2 ε)`. Here
`d_GH` is the correspondence Gromov–Hausdorff distance `Metric.correspondenceEGHDist`. -/
theorem exists_cech_interleaving_of_correspondenceEGHDist_lt (X : Set Z) {r ε : ℝ}
    (hr : 2 * correspondenceEGHDist X Z < ENNReal.ofReal r) (hε : 0 < ε) :
    ∃ (hBar : SimplicialMap (cechComplex (Set.univ : Set Z) ε hε).toPreAbstractSimplicialComplex
        (cechComplex X (r + ε) (by
          linarith [ENNReal.ofReal_pos.mp (bot_le.trans_lt hr)])).toPreAbstractSimplicialComplex)
      (gBar : SimplicialMap
        (cechComplex X (r + ε) (by
          linarith [ENNReal.ofReal_pos.mp (bot_le.trans_lt hr)])).toPreAbstractSimplicialComplex
        (cechComplex (Set.univ : Set Z) (3 * r + 2 * ε) (by
          linarith [ENNReal.ofReal_pos.mp (bot_le.trans_lt hr)])).toPreAbstractSimplicialComplex),
      AreContiguous (gBar.comp hBar)
        (cechComplexInclusion (Set.univ : Set Z) (r₁ := ε) (r₂ := 3 * r + 2 * ε) hε
          (by linarith [ENNReal.ofReal_pos.mp (bot_le.trans_lt hr)])
          (by linarith [ENNReal.ofReal_pos.mp (bot_le.trans_lt hr)])) := by
  have hinf : (⨅ (C : Set (X × Z)) (_ : IsCorrespondence C), edistortion C) <
      ENNReal.ofReal r := by
    rwa [correspondenceEGHDist_def, mul_comm,
      ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top] at hr
  rw [iInf_lt_iff] at hinf; obtain ⟨C, hC'⟩ := hinf
  rw [iInf_lt_iff] at hC'; obtain ⟨hC, hdist⟩ := hC'
  exact exists_cech_interleaving_of_edistortion_lt X hC hdist hε

end TopComb
