module

public import PaperLib.AlgebraicTopology.SimplicialComplex.MetricComplex
public import TopComb.GromovHausdorff.CechInterleaving

/-!
# Interleavings of Čech and Vietoris–Rips complexes

Lemmas 2.1, 4.1, 4.3 and Remark 4.2 of arXiv:2309.16648 (H. Adams, F. Frick, S. Majhi,
N. McBride): correspondences of small distortion and Hausdorff approximations induce simplicial
maps between Čech or Vietoris–Rips complexes whose composites are contiguous to inclusions.

Lemma 2.1 is `TopComb.exists_cech_interleaving_of_correspondenceEGHDist_lt`. Lemmas 4.1 and 4.3
are the Adams–Bush–Frick interleavings of the vendored PaperLib,
`AbstractSimplicialComplex.exists_vietorisRips_interleaving_of_correspondenceEGHDist_lt` and
`AbstractSimplicialComplex.exists_vietorisRips_interleaving_of_hausdorffEDist_lt`, which write
the scales as `ν + r + ε` and `2 r + ν + ε`; the statements here use the paper's `r + ε + ν` and
`2 r + ε + ν`. The Gromov–Hausdorff distance is the correspondence distance
`Metric.correspondenceEGHDist` and the Hausdorff distance is `Metric.hausdorffEDist`, both with
values in `[0, ∞]`.
-/

@[expose] public section

open Metric AbstractSimplicialComplex
open PreAbstractSimplicialComplex (SimplicialMap AreContiguous)

namespace HausdorffGH

/-- If `x < ENNReal.ofReal r` for some `x : ℝ≥0∞`, then `0 < r`. -/
lemma pos_of_lt_ofReal {x : ENNReal} {r : ℝ} (h : x < ENNReal.ofReal r) : 0 < r :=
  ENNReal.ofReal_pos.mp (bot_le.trans_lt h)

/-- **Lemma 2.1 of arXiv:2309.16648** (correspondences and ambient Čech complexes). Let `Z` be a
metric space, `X ⊆ Z` and `r > 2 d_GH(X, Z)`. For every `ε > 0` there are simplicial maps
`h : Č(Z; ε) → Č(X; r + ε)` and `g : Č(X; r + ε) → Č(Z; 3r + 2ε)` such that `g ∘ h` is
contiguous to the inclusion `Č(Z; ε) → Č(Z; 3r + 2ε)`; all complexes are ambient Čech complexes
with balls in `Z`. -/
theorem lemma_2_1 {Z : Type*} [MetricSpace Z] [DecidableEq Z] (X : Set Z) {r ε : ℝ}
    (hr : 2 * correspondenceEGHDist X Z < ENNReal.ofReal r) (hε : 0 < ε) :
    ∃ (h : SimplicialMap (cechComplex (Set.univ : Set Z) ε hε).toPreAbstractSimplicialComplex
        (cechComplex X (r + ε) (by
          linarith [pos_of_lt_ofReal hr])).toPreAbstractSimplicialComplex)
      (g : SimplicialMap
        (cechComplex X (r + ε) (by
          linarith [pos_of_lt_ofReal hr])).toPreAbstractSimplicialComplex
        (cechComplex (Set.univ : Set Z) (3 * r + 2 * ε) (by
          linarith [pos_of_lt_ofReal hr])).toPreAbstractSimplicialComplex),
      AreContiguous (g.comp h)
        (cechComplexInclusion (Set.univ : Set Z) (r₁ := ε) (r₂ := 3 * r + 2 * ε) hε
          (by linarith [pos_of_lt_ofReal hr])
          (by linarith [pos_of_lt_ofReal hr])) :=
  TopComb.exists_cech_interleaving_of_correspondenceEGHDist_lt X hr hε

/-- The Vietoris–Rips interleaving of PaperLib with the three scales given as variables `a, b, c`
equal to `r + ε`, `ν + r + ε` and `2 r + ν + ε`. -/
lemma exists_vietorisRips_interleaving_of_eq {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [DecidableEq X] [DecidableEq Y] {r ε ν : ℝ}
    (hr : 2 * correspondenceEGHDist X Y < ENNReal.ofReal r) (hε : 0 < ε) (hν : 0 ≤ ν)
    {a b c : ℝ} (ha : a = r + ε) (hb : b = ν + r + ε) (hc : c = 2 * r + ν + ε) :
    ∃ (h : SimplicialMap (vietorisRipsComplex Y ε hε).toPreAbstractSimplicialComplex
        (vietorisRipsComplex X a (by
          rw [ha]; linarith [pos_of_lt_ofReal hr])).toPreAbstractSimplicialComplex)
      (g : SimplicialMap
        (vietorisRipsComplex X b (by
          rw [hb]; linarith [pos_of_lt_ofReal hr])).toPreAbstractSimplicialComplex
        (vietorisRipsComplex Y c (by
          rw [hc]; linarith [pos_of_lt_ofReal hr])).toPreAbstractSimplicialComplex),
      AreContiguous
        (g.comp ((vietorisRipsInclusion X (r₁ := a) (r₂ := b)
          (by rw [ha]; linarith [pos_of_lt_ofReal hr])
          (by rw [hb]; linarith [pos_of_lt_ofReal hr])
          (by rw [ha, hb]; linarith)).comp h))
        (vietorisRipsInclusion Y (r₁ := ε) (r₂ := c) hε
          (by rw [hc]; linarith [pos_of_lt_ofReal hr])
          (by rw [hc]; linarith [pos_of_lt_ofReal hr])) := by
  subst ha hb hc
  exact exists_vietorisRips_interleaving_of_correspondenceEGHDist_lt hr hε hν

/-- **Lemma 4.1 of arXiv:2309.16648** (correspondences and Vietoris–Rips complexes). Let `X`, `Y`
be metric spaces and `r > 2 d_GH(X, Y)`. For every `ε > 0` and `ν ≥ 0` there are simplicial maps
`h : VR(Y; ε) → VR(X; r + ε)` and `g : VR(X; r + ε + ν) → VR(Y; 2r + ε + ν)` such that
`g ∘ ι_ν ∘ h` is contiguous to the inclusion `VR(Y; ε) → VR(Y; 2r + ε + ν)`, where
`ι_ν : VR(X; r + ε) → VR(X; r + ε + ν)` is the inclusion. -/
theorem lemma_4_1 {X Y : Type*} [MetricSpace X] [MetricSpace Y] [DecidableEq X] [DecidableEq Y]
    {r ε ν : ℝ} (hr : 2 * correspondenceEGHDist X Y < ENNReal.ofReal r) (hε : 0 < ε)
    (hν : 0 ≤ ν) :
    ∃ (h : SimplicialMap (vietorisRipsComplex Y ε hε).toPreAbstractSimplicialComplex
        (vietorisRipsComplex X (r + ε) (by
          linarith [pos_of_lt_ofReal hr])).toPreAbstractSimplicialComplex)
      (g : SimplicialMap
        (vietorisRipsComplex X (r + ε + ν) (by
          linarith [pos_of_lt_ofReal hr])).toPreAbstractSimplicialComplex
        (vietorisRipsComplex Y (2 * r + ε + ν) (by
          linarith [pos_of_lt_ofReal hr])).toPreAbstractSimplicialComplex),
      AreContiguous
        (g.comp ((vietorisRipsInclusion X (r₁ := r + ε) (r₂ := r + ε + ν)
          (by linarith [pos_of_lt_ofReal hr])
          (by linarith [pos_of_lt_ofReal hr]) (by linarith)).comp h))
        (vietorisRipsInclusion Y (r₁ := ε) (r₂ := 2 * r + ε + ν) hε
          (by linarith [pos_of_lt_ofReal hr])
          (by linarith [pos_of_lt_ofReal hr])) :=
  exists_vietorisRips_interleaving_of_eq hr hε hν rfl (by ring) (by ring)

/-- **Remark 4.2 of arXiv:2309.16648**: Lemma 4.1 with `ν = 0`. There are simplicial maps
`h : VR(Y; ε) → VR(X; r + ε)` and `g : VR(X; r + ε) → VR(Y; 2r + ε)` with `g ∘ h` contiguous
to the inclusion `VR(Y; ε) → VR(Y; 2r + ε)`. -/
theorem remark_4_2 {X Y : Type*} [MetricSpace X] [MetricSpace Y] [DecidableEq X] [DecidableEq Y]
    {r ε : ℝ} (hr : 2 * correspondenceEGHDist X Y < ENNReal.ofReal r) (hε : 0 < ε) :
    ∃ (h : SimplicialMap (vietorisRipsComplex Y ε hε).toPreAbstractSimplicialComplex
        (vietorisRipsComplex X (r + ε) (by
          linarith [pos_of_lt_ofReal hr])).toPreAbstractSimplicialComplex)
      (g : SimplicialMap
        (vietorisRipsComplex X (r + ε) (by
          linarith [pos_of_lt_ofReal hr])).toPreAbstractSimplicialComplex
        (vietorisRipsComplex Y (2 * r + ε) (by
          linarith [pos_of_lt_ofReal hr])).toPreAbstractSimplicialComplex),
      AreContiguous (g.comp h)
        (vietorisRipsInclusion Y (r₁ := ε) (r₂ := 2 * r + ε) hε
          (by linarith [pos_of_lt_ofReal hr])
          (by linarith [pos_of_lt_ofReal hr])) := by
  obtain ⟨h, g, hc⟩ := exists_vietorisRips_interleaving_of_eq hr hε le_rfl (a := r + ε)
    (b := r + ε) (c := 2 * r + ε) rfl (by ring) (by ring)
  refine ⟨h, g, ?_⟩
  have hid : (vietorisRipsInclusion X (r₁ := r + ε) (r₂ := r + ε)
      (by linarith [pos_of_lt_ofReal hr])
      (by linarith [pos_of_lt_ofReal hr]) le_rfl).comp h = h :=
    DFunLike.ext _ _ fun x ↦ by simp
  rwa [hid] at hc

/-- The Hausdorff interleaving of PaperLib with the scales given as variables `a, b` equal to
`r + ε` and `r + ν + ε`. -/
lemma exists_vietorisRips_hausdorff_interleaving_of_eq {Z : Type*} [PseudoMetricSpace Z]
    [DecidableEq Z] (Y : Set Z) {r ε ν : ℝ}
    (hr : 2 * hausdorffEDist Y Set.univ < ENNReal.ofReal r) (hε : 0 < ε) (hν : 0 ≤ ν)
    {a b : ℝ} (ha : a = r + ε) (hb : b = r + ν + ε) :
    ∃ f : SimplicialMap (vietorisRipsComplex Z ε hε).toPreAbstractSimplicialComplex
      (vietorisRipsComplex Y a (by
        rw [ha]; linarith [pos_of_lt_ofReal hr])).toPreAbstractSimplicialComplex,
      AreContiguous
        ((vietorisRipsSubtypeInclusion Y b
          (by rw [hb]; linarith [pos_of_lt_ofReal hr])).comp
          ((vietorisRipsInclusion Y (r₁ := a) (r₂ := b)
            (by rw [ha]; linarith [pos_of_lt_ofReal hr])
            (by rw [hb]; linarith [pos_of_lt_ofReal hr])
            (by rw [ha, hb]; linarith)).comp f))
        (vietorisRipsInclusion Z (r₁ := ε) (r₂ := b) hε
          (by rw [hb]; linarith [pos_of_lt_ofReal hr])
          (by rw [hb]; linarith [pos_of_lt_ofReal hr])) := by
  subst ha hb
  exact exists_vietorisRips_interleaving_of_hausdorffEDist_lt Y hr hε hν

/-- **Lemma 4.3 of arXiv:2309.16648** (Hausdorff distance and Vietoris–Rips complexes). Let `Z`
be a metric space and `Y ⊆ Z` with `r > 2 d_H(Y, Z)`. For every `ε > 0` and `ν ≥ 0` there is a
simplicial map `f : VR(Z; ε) → VR(Y; r + ε)` such that `ι ∘ ι_ν ∘ f` is contiguous to the
inclusion `VR(Z; ε) → VR(Z; r + ε + ν)`, where `ι_ν : VR(Y; r + ε) → VR(Y; r + ε + ν)` and
`ι : VR(Y; r + ε + ν) → VR(Z; r + ε + ν)` are the inclusions. -/
theorem lemma_4_3 {Z : Type*} [MetricSpace Z] [DecidableEq Z] (Y : Set Z) {r ε ν : ℝ}
    (hr : 2 * hausdorffEDist Y Set.univ < ENNReal.ofReal r) (hε : 0 < ε) (hν : 0 ≤ ν) :
    ∃ f : SimplicialMap (vietorisRipsComplex Z ε hε).toPreAbstractSimplicialComplex
      (vietorisRipsComplex Y (r + ε) (by
        linarith [pos_of_lt_ofReal hr])).toPreAbstractSimplicialComplex,
      AreContiguous
        ((vietorisRipsSubtypeInclusion Y (r + ε + ν)
          (by linarith [pos_of_lt_ofReal hr])).comp
          ((vietorisRipsInclusion Y (r₁ := r + ε) (r₂ := r + ε + ν)
            (by linarith [pos_of_lt_ofReal hr])
            (by linarith [pos_of_lt_ofReal hr]) (by linarith)).comp f))
        (vietorisRipsInclusion Z (r₁ := ε) (r₂ := r + ε + ν) hε
          (by linarith [pos_of_lt_ofReal hr])
          (by linarith [pos_of_lt_ofReal hr])) :=
  exists_vietorisRips_hausdorff_interleaving_of_eq Y hr hε hν rfl (by ring)

end HausdorffGH
