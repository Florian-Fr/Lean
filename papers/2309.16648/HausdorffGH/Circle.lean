module

public import PaperLib.AlgebraicTopology.SimplicialComplex.NerveTheorem
public import TopComb.Circle.Arcs
public import TopComb.Circle.Homology
public import TopComb.GromovHausdorff.Hausdorff

/-!
# The circle: Theorem 2 and Lemma 4.4

Theorem 2 and Lemma 4.4 of arXiv:2309.16648 (H. Adams, F. Frick, S. Majhi, N. McBride), for the
circle `S¹ = AddCircle (2 * π)` of circumference `2π` with its geodesic metric.

The proof of Theorem 2 (b) is the paper's, with integer coefficients. If
`d_GH(X, Y) < π/6 - δ/2` for `δ = d_H(Y, S¹)`, choose `r > 2 d_GH(X, Y)` and `s > δ` with
`r + s < π/3`. The Vietoris–Rips interleaving (Lemma 4.1) gives simplicial maps
`VR(Y; 2s) → VR(X; r + 2s) → VR(Y; 2r + 2s)` whose composite is contiguous to the inclusion.
By Lemma 4.4 these complexes are the Čech complexes `Č(Y; s)`, `Č(X; r/2 + s)`, `Č(Y; r + s)`,
the nerves of covers by balls, which are good covers since ball intersections are arcs. The
balls around `Y` cover `S¹`, so by the natural homological nerve theorem the inclusion induces
an isomorphism on `H₁` between groups isomorphic to `H₁(S¹) ≠ 0`. If the balls of radius
`r/2 + s` around `X` missed a point, their union would be an open proper subset of `S¹`, with
`H₁ = 0` (Lemma 2.5), and so would be the nerve; the isomorphism would factor through zero.
Hence `d_H(X, S¹) ≤ r/2 + s`, and letting `r → 2 d_GH(X, Y)` and `s → δ` gives the bound.

## Main results

* `HausdorffGH.lemma_4_4`: `VR(X; r) = Č(X; r/2)` for `X ⊆ S¹` and `0 < r < 2π/3`.
* `HausdorffGH.theorem_2_b`, `HausdorffGH.theorem_2_a`: the two lower bounds.
* `HausdorffGH.theorem_2_a_eq`: `d_GH(X, S¹) = d_H(X, S¹)` when `d_GH(X, S¹) < π/6`.
* `HausdorffGH.theorem_2_b_toReal`, `HausdorffGH.theorem_2_a_toReal`,
  `HausdorffGH.theorem_2_a_eq_toReal`: the real-valued forms for nonempty sets.
-/

@[expose] public section

open Metric ENNReal AbstractSimplicialComplex CategoryTheory Limits AlgebraicTopology Real
open PreAbstractSimplicialComplex (SimplicialMap AreContiguous)

namespace HausdorffGH

/-- The circle `S¹` of circumference `2π`, with its geodesic metric. -/
scoped notation "S¹" => AddCircle (2 * π)

instance fact_two_pi_pos : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

/-- First singular homology with integer coefficients. -/
noncomputable abbrev H₁ : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)

/-! ### Lemma 4.4 -/

/-- **Lemma 4.4 of arXiv:2309.16648** (Čech–Rips equivalence). For `X ⊆ S¹` and
`0 < r < 2π/3`, the Vietoris–Rips complex `VR(X; r)` equals the ambient Čech complex
`Č(X; r/2)`. -/
theorem lemma_4_4 (X : Set S¹) {r : ℝ} (hr : 0 < r) (hr' : r < 2 * π / 3) :
    vietorisRipsComplex X r hr = cechComplex X (r / 2) (half_pos hr) :=
  TopComb.AddCircle.vietorisRipsComplex_eq_cechComplex X hr (by linarith)

/-! ### Good covers by balls and their nerves -/

/-- The open balls of radius `t` around the points of `A ⊆ S¹`. -/
noncomputable def ballFamily (A : Set S¹) (t : ℝ) : A → Set S¹ := fun x ↦ ball (x : S¹) t

lemma ballFamily_nonempty (A : Set S¹) {t : ℝ} (ht : 0 < t) :
    ∀ x, (ballFamily A t x).Nonempty := fun _ ↦ nonempty_ball.mpr ht

lemma ballFamily_isOpen (A : Set S¹) (t : ℝ) : ∀ x, IsOpen (ballFamily A t x) :=
  fun _ ↦ isOpen_ball

/-- Balls of radius at most `π/2` form a good cover: nonempty finite intersections are
contractible. -/
lemma ballFamily_good (A : Set S¹) {t : ℝ} (ht : t ≤ π / 2) :
    ∀ s : Finset A, s.Nonempty → (⋂ i ∈ s, ballFamily A t i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ s, ballFamily A t i) := fun s hs hne ↦
  TopComb.AddCircle.contractibleSpace_iInter_ball s hs (fun x : A ↦ (x : S¹))
    (by linarith) hne

/-- The Čech complex `Č(A; t)` is the nerve of the balls of radius `t`, and by Lemma 4.4 so is
`VR(A; 2t)` for `t < π/3`. -/
lemma vietorisRipsComplex_eq_nerve (A : Set S¹) {r : ℝ} (hr : 0 < r) (hr' : r < 2 * π / 3) :
    vietorisRipsComplex A r hr =
      nerve (ballFamily A (r / 2)) (ballFamily_nonempty A (half_pos hr)) :=
  (lemma_4_4 A hr hr').trans (cechComplex_eq_nerve A (r / 2) (half_pos hr))

/-- If the balls of radius `t ≤ π/2` around `A` do not cover `S¹`, the nerve has `H₁ = 0`. -/
lemma isZero_H₁_nerve (A : Set S¹) {t : ℝ} (ht : 0 < t) (ht' : t ≤ π / 2)
    (hcover : (⋃ i, ballFamily A t i) ≠ Set.univ) :
    IsZero (H₁.obj (TopCat.of (Realization (nerve (ballFamily A t) (ballFamily_nonempty A ht))))) :=
  isZero_singularHomology_nerve_of_isZero_union _ (ballFamily_isOpen A t)
    (ballFamily_nonempty A ht) (ballFamily_good A ht') ℤ 1
    (TopComb.AddCircle.isZero_singularHomology_one_of_isOpen_ne_univ _
      (isOpen_iUnion (ballFamily_isOpen A t)) hcover)

/-- If the balls of radius `t ≤ π/2` around `A` cover `S¹`, the nerve has `H₁ ≠ 0`. -/
lemma not_isZero_H₁_nerve (A : Set S¹) {t : ℝ} (ht : 0 < t) (ht' : t ≤ π / 2)
    (hcover : (⋃ i, ballFamily A t i) = Set.univ) :
    ¬ IsZero (H₁.obj
      (TopCat.of (Realization (nerve (ballFamily A t) (ballFamily_nonempty A ht))))) := by
  intro h
  have h' := h.of_iso (nerveHomologyIsoUnion _ (ballFamily_isOpen A t) (ballFamily_nonempty A ht)
    (ballFamily_good A ht') ℤ 1).symm
  refine TopComb.AddCircle.not_isZero_singularHomology_one ℤ (h'.of_iso ?_)
  exact H₁.mapIso
    (TopCat.isoOfHomeo ((Homeomorph.setCongr hcover).trans (Homeomorph.Set.univ S¹))).symm

/-- If the balls of radius `t ≤ t' ≤ π/2` around `A` cover `S¹`, the inclusion of nerves induces
an isomorphism on `H₁` (naturality of the nerve theorem). -/
lemma isIso_H₁_nerveInclusion (A : Set S¹) [DecidableEq A] {t t' : ℝ} (ht : 0 < t)
    (htt' : t ≤ t') (ht' : t' ≤ π / 2) (hcover : (⋃ i, ballFamily A t i) = Set.univ) :
    IsIso (H₁.map (TopCat.ofHom (SimplicialMap.inclusion (nerve_mono (ballFamily_nonempty A ht)
      (ballFamily_nonempty A (ht.trans_le htt'))
        (fun _ ↦ ball_subset_ball htt'))).realizationMap)) := by
  have ht'' : 0 < t' := ht.trans_le htt'
  have hUV : ∀ x, ballFamily A t x ⊆ ballFamily A t' x := fun x ↦ ball_subset_ball htt'
  have hcover' : (⋃ i, ballFamily A t' i) = Set.univ :=
    Set.eq_univ_of_univ_subset (hcover ▸ Set.iUnion_mono hUV)
  have nat := nerveHomologyIsoUnion_hom_naturality (ballFamily A t) (ballFamily_isOpen A t)
    (ballFamily_nonempty A ht) (ballFamily_good A (htt'.trans ht')) (ballFamily A t')
    (ballFamily_isOpen A t') (ballFamily_nonempty A ht'') (ballFamily_good A ht') hUV ℤ 1
  have e1 : TopCat.ofHom (SimplicialMap.inclusion (nerve_mono (ballFamily_nonempty A ht)
      (ballFamily_nonempty A ht'') hUV)).realizationMap =
      TopCat.ofHom ⟨AbstractSimplicialComplex.realizationMap (nerve_mono (ballFamily_nonempty A ht)
        (ballFamily_nonempty A ht'') hUV), continuous_realizationMap _⟩ :=
    congrArg TopCat.ofHom (ContinuousMap.ext fun x ↦
      congrFun (PreAbstractSimplicialComplex.SimplicialMap.realizationMap_inclusion _) x)
  have e2 : (TopCat.ofHom ⟨Set.inclusion (Set.iUnion_mono hUV),
      continuous_inclusion (Set.iUnion_mono hUV)⟩ :
        TopCat.of ↥(⋃ i, ballFamily A t i) ⟶ TopCat.of ↥(⋃ i, ballFamily A t' i)) =
      (TopCat.isoOfHomeo (Homeomorph.setCongr (hcover.trans hcover'.symm))).hom := by
    ext x
    rfl
  rw [e1]
  rw [e2] at nat
  have : IsIso (H₁.map (TopCat.ofHom ⟨AbstractSimplicialComplex.realizationMap
      (nerve_mono (ballFamily_nonempty A ht) (ballFamily_nonempty A ht'') hUV),
      continuous_realizationMap _⟩) ≫ (nerveHomologyIsoUnion (ballFamily A t')
        (ballFamily_isOpen A t') (ballFamily_nonempty A ht'') (ballFamily_good A ht') ℤ
          1).hom) := by
    rw [nat]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (nerveHomologyIsoUnion (ballFamily A t')
    (ballFamily_isOpen A t') (ballFamily_nonempty A ht'') (ballFamily_good A ht') ℤ 1).hom

/-- `isIso_H₁_nerveInclusion` for complexes equal to the nerves. -/
lemma isIso_H₁_inclusion_of_eq_nerve (A : Set S¹) [DecidableEq A]
    {K L : AbstractSimplicialComplex A}
    (hKL : K ≤ L) {t t' : ℝ} (ht : 0 < t) (htt' : t ≤ t') (ht' : t' ≤ π / 2)
    (hcover : (⋃ i, ballFamily A t i) = Set.univ)
    (hK : K = nerve (ballFamily A t) (ballFamily_nonempty A ht))
    (hL : L = nerve (ballFamily A t') (ballFamily_nonempty A (ht.trans_le htt'))) :
    IsIso (H₁.map (TopCat.ofHom (SimplicialMap.inclusion hKL).realizationMap)) := by
  subst hK hL
  exact isIso_H₁_nerveInclusion A ht htt' ht' hcover

/-- **The core of Theorem 2 (b) of arXiv:2309.16648**, in real numbers. If `2 d_GH(X, Y) < r`,
the balls of radius `s > 0` around `Y` cover `S¹`, and `r + s < π/3`, then the balls of radius
`(r + 2s)/2` around `X` cover `S¹`. -/
lemma forall_exists_dist_lt (X Y : Set S¹) {r s : ℝ} (hs : 0 < s)
    (hr : 2 * correspondenceEGHDist X Y < ENNReal.ofReal r) (hrs : r + s < π / 3)
    (hY : ∀ z : S¹, ∃ y ∈ Y, dist z y < s) :
    ∀ z : S¹, ∃ x ∈ X, dist z x < (r + 2 * s) / 2 := by
  classical
  have hr0 : 0 < r := ENNReal.ofReal_pos.mp (bot_le.trans_lt hr)
  have hpi : 0 < π := pi_pos
  by_contra hcon
  push Not at hcon
  obtain ⟨z, hz⟩ := hcon
  -- Lemma 4.1 (`ν = 0`): `VR(Y; 2s) → VR(X; r + 2s) → VR(Y; 2r + 2s)`.
  obtain ⟨hBar, gBar, hcont⟩ :=
    exists_vietorisRips_interleaving_of_correspondenceEGHDist_lt (A := ↥X) (B := ↥Y)
      (ε := 2 * s) (η := 0) hr (by positivity) le_rfl
  have heq := singularHomologyMap_realizationMap_eq_of_areContiguous (ModuleCat.{0} ℤ)
    (ModuleCat.of ℤ ℤ) 1 hcont
  -- `H₁(VR(X; r + 2s)) = H₁(Č(X; r/2 + s)) = 0`, since the balls around `X` miss `z`.
  have hM : IsZero (H₁.obj (TopCat.of (Realization
      (vietorisRipsComplex X (r + 2 * s) (by positivity))))) := by
    rw [vietorisRipsComplex_eq_nerve X _ (by linarith)]
    refine isZero_H₁_nerve X (by positivity) (by linarith) fun h ↦ ?_
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (h ▸ Set.mem_univ z)
    exact (not_lt.mpr (hz x x.2)) (mem_ball.mp hx)
  -- Hence the composite `ḡ ∘ ι ∘ h̄` induces zero on `H₁`.
  have hzero : H₁.map (TopCat.ofHom (gBar.comp ((vietorisRipsInclusion (↥X) (r₁ := r + 2 * s)
      (r₂ := 0 + r + 2 * s) (by positivity) (by positivity) (by linarith)).comp
        hBar)).realizationMap) = 0 := by
    rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp,
      PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp, TopCat.ofHom_comp,
      TopCat.ofHom_comp, Functor.map_comp, Functor.map_comp,
      hM.eq_of_tgt (H₁.map (TopCat.ofHom hBar.realizationMap)) 0, zero_comp, zero_comp]
  -- But the inclusion `VR(Y; 2s) → VR(Y; 2r + 2s)` induces an isomorphism onto `H₁ ≠ 0`.
  have hcoverY : (⋃ i, ballFamily Y (2 * s / 2) i) = Set.univ := by
    refine Set.eq_univ_of_forall fun w ↦ ?_
    obtain ⟨y, hy, hwy⟩ := hY w
    exact Set.mem_iUnion.mpr
      ⟨⟨y, hy⟩, mem_ball.mpr (by rw [mul_div_cancel_left₀ _ two_ne_zero]; exact hwy)⟩
  have hiso := isIso_H₁_inclusion_of_eq_nerve Y (vietorisRipsComplex_mono (↥Y)
      (r₁ := 2 * s) (r₂ := 2 * r + 0 + 2 * s) (by positivity) (by positivity) (by linarith))
    (t := 2 * s / 2) (t' := (2 * r + 0 + 2 * s) / 2) (by positivity) (by linarith) (by linarith)
    hcoverY (vietorisRipsComplex_eq_nerve Y _ (by linarith))
    (vietorisRipsComplex_eq_nerve Y _ (by linarith))
  have hnz : ¬ IsZero (H₁.obj (TopCat.of (Realization
      (vietorisRipsComplex Y (2 * s) (by positivity))))) := by
    rw [vietorisRipsComplex_eq_nerve Y _ (by linarith)]
    exact not_isZero_H₁_nerve Y (by positivity) (by linarith) hcoverY
  refine hnz ?_
  have h0 : H₁.map (TopCat.ofHom (vietorisRipsInclusion (↥Y) (r₁ := 2 * s)
      (r₂ := 2 * r + 0 + 2 * s) (by positivity) (by positivity)
        (by linarith)).realizationMap) = 0 :=
    heq.symm.trans hzero
  have : IsIso (H₁.map (TopCat.ofHom (vietorisRipsInclusion (↥Y) (r₁ := 2 * s)
      (r₂ := 2 * r + 0 + 2 * s) (by positivity) (by positivity) (by linarith)).realizationMap)) :=
    hiso
  rw [h0] at this
  exact ((isIsoZero_iff_source_target_isZero _ _).mp this).1

/-! ### Theorem 2 -/

/-- **Theorem 2 (b) of arXiv:2309.16648.** For all subsets `X, Y` of the circle `S¹` of
circumference `2π`,
`d_GH(X, Y) ≥ min {d_H(X, S¹) - d_H(Y, S¹), π/6 - d_H(Y, S¹)/2}`.
Distances take values in `[0, ∞]` and subtraction is truncated at `0`; `d_GH` is the
correspondence Gromov–Hausdorff distance `Metric.correspondenceEGHDist`. -/
theorem theorem_2_b (X Y : Set S¹) :
    min (hausdorffEDist X Set.univ - hausdorffEDist Y Set.univ)
        (ENNReal.ofReal (π / 6) - hausdorffEDist Y Set.univ / 2) ≤
      correspondenceEGHDist X Y := by
  by_contra hlt
  push Not at hlt
  set G := correspondenceEGHDist X Y with hGdef
  set δ := hausdorffEDist Y Set.univ with hδdef
  set D := hausdorffEDist X Set.univ with hDdef
  have h1 : G + δ < D := lt_tsub_iff_right.mp (lt_of_lt_of_le hlt (min_le_left _ _))
  have h2 : G + δ / 2 < ENNReal.ofReal (π / 6) :=
    lt_tsub_iff_right.mp (lt_of_lt_of_le hlt (min_le_right _ _))
  have hGtop : G ≠ ⊤ := (lt_of_le_of_lt le_self_add h2).ne_top
  have hδtop : δ ≠ ⊤ := by
    intro h
    rw [h, ENNReal.top_div_of_ne_top ENNReal.ofNat_ne_top, add_top] at h2
    exact not_top_lt h2
  set g := G.toReal
  set d := δ.toReal
  have hg : G = ENNReal.ofReal g := (ofReal_toReal hGtop).symm
  have hd : δ = ENNReal.ofReal d := (ofReal_toReal hδtop).symm
  have hg0 : 0 ≤ g := toReal_nonneg
  have hd0 : 0 ≤ d := toReal_nonneg
  have hpi : 0 < π := pi_pos
  -- The two slacks.
  have hslack2 : g + d / 2 < π / 6 := by
    have hd2 : ENNReal.ofReal d / 2 = ENNReal.ofReal (d / 2) := by
      rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat]
    rw [hg, hd, hd2, ← ENNReal.ofReal_add hg0 (by positivity),
      ENNReal.ofReal_lt_ofReal_iff (by positivity)] at h2
    exact h2
  rw [hg, hd, ← ENNReal.ofReal_add hg0 hd0] at h1
  obtain ⟨c, hc1, hc2⟩ := exists_between h1
  have hctop : c ≠ ⊤ := hc2.ne_top
  have hslack1 : g + d < c.toReal := by
    rw [← ofReal_toReal hctop, ENNReal.ofReal_lt_ofReal_iff'] at hc1
    exact hc1.1
  set η := min (c.toReal - (g + d)) (π / 6 - (g + d / 2)) / 4 with hηdef
  have hη : 0 < η := by
    rw [hηdef]
    exact div_pos (lt_min (by linarith) (by linarith)) (by norm_num)
  have hη1 : η ≤ (c.toReal - (g + d)) / 4 := by
    rw [hηdef]; gcongr; exact min_le_left _ _
  have hη2 : η ≤ (π / 6 - (g + d / 2)) / 4 := by
    rw [hηdef]; gcongr; exact min_le_right _ _
  -- Apply the core with `r = 2g + 2η` and `s = d + η`.
  have hcover := forall_exists_dist_lt X Y (r := 2 * g + 2 * η) (s := d + η) (by positivity)
    (by
      rw [← hGdef, hg, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two,
        ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      linarith)
    (by linarith)
    (fun z ↦ by
      have hδs : hausdorffEDist Set.univ Y < ENNReal.ofReal (d + η) := by
        rw [hausdorffEDist_comm, ← hδdef, hd, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
        linarith
      obtain ⟨y, hy, hzy⟩ := exists_edist_lt_of_hausdorffEDist_lt (Set.mem_univ z) hδs
      exact ⟨y, hy, edist_lt_ofReal.mp hzy⟩)
  have hDle : D ≤ ENNReal.ofReal ((2 * g + 2 * η + 2 * (d + η)) / 2) := by
    refine hausdorffEDist_le_of_mem_edist (fun x _ ↦ ⟨x, Set.mem_univ x, by simp⟩)
      (fun z _ ↦ ?_)
    obtain ⟨x, hx, hzx⟩ := hcover z
    exact ⟨x, hx, (edist_lt_ofReal.mpr hzx).le⟩
  have : ENNReal.ofReal ((2 * g + 2 * η + 2 * (d + η)) / 2) ≤ c := by
    rw [← ofReal_toReal hctop]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  exact absurd (hDle.trans this) (not_le.mpr hc2)

/-- The correspondence Gromov–Hausdorff distance between `X ⊆ S¹` and `S¹` is at most the
Hausdorff distance `d_H(X, S¹)`. -/
lemma correspondenceEGHDist_le_hausdorffEDist_univ (X : Set S¹) :
    correspondenceEGHDist X S¹ ≤ hausdorffEDist X Set.univ := by
  have h := TopComb.correspondenceEGHDist_le_hausdorffEDist_range
    (isometry_subtype_coe (s := X)) (isometry_id (α := S¹))
  rwa [Subtype.range_coe, Set.range_id] at h

/-- `S¹` and `Set.univ : Set S¹` are at correspondence Gromov–Hausdorff distance `0`. -/
lemma correspondenceEGHDist_univ (X : Set S¹) :
    correspondenceEGHDist X (Set.univ : Set S¹) = correspondenceEGHDist X S¹ := by
  have h0 : correspondenceEGHDist S¹ (Set.univ : Set S¹) = 0 := by
    have h := TopComb.correspondenceEGHDist_le_hausdorffEDist_range
      (isometry_id (α := S¹)) (isometry_subtype_coe (s := (Set.univ : Set S¹)))
    rwa [Subtype.range_coe, Set.range_id, hausdorffEDist_self, nonpos_iff_eq_zero] at h
  refine le_antisymm ?_ ?_
  · calc correspondenceEGHDist X (Set.univ : Set S¹)
        ≤ correspondenceEGHDist X S¹ + correspondenceEGHDist S¹ (Set.univ : Set S¹) :=
          correspondenceEGHDist_triangle _ _ _
      _ = correspondenceEGHDist X S¹ := by rw [h0, add_zero]
  · calc correspondenceEGHDist X S¹
        ≤ correspondenceEGHDist X (Set.univ : Set S¹) +
            correspondenceEGHDist (Set.univ : Set S¹) S¹ :=
          correspondenceEGHDist_triangle _ _ _
      _ = correspondenceEGHDist X (Set.univ : Set S¹) := by
          rw [correspondenceEGHDist_comm (↥(Set.univ : Set S¹)) S¹, h0, add_zero]

/-- **Theorem 2 (a) of arXiv:2309.16648.** For every subset `X` of the circle `S¹` of
circumference `2π`, `d_GH(X, S¹) ≥ min {d_H(X, S¹), π/6}`. -/
theorem theorem_2_a (X : Set S¹) :
    min (hausdorffEDist X Set.univ) (ENNReal.ofReal (π / 6)) ≤ correspondenceEGHDist X S¹ := by
  have h := theorem_2_b X Set.univ
  rwa [hausdorffEDist_self, tsub_zero, ENNReal.zero_div, tsub_zero,
    correspondenceEGHDist_univ] at h

/-- **Theorem 2 of arXiv:2309.16648, equality case.** If `d_GH(X, S¹) < π/6`, then
`d_GH(X, S¹) = d_H(X, S¹)`. -/
theorem theorem_2_a_eq (X : Set S¹) (h : correspondenceEGHDist X S¹ < ENNReal.ofReal (π / 6)) :
    correspondenceEGHDist X S¹ = hausdorffEDist X Set.univ := by
  refine le_antisymm (correspondenceEGHDist_le_hausdorffEDist_univ X) ?_
  rcases min_le_iff.mp (theorem_2_a X) with h' | h'
  · exact h'
  · exact absurd h' (not_le.mpr h)

/-! ### Real-valued forms for nonempty sets -/

lemma hausdorffEDist_univ_ne_top {X : Set S¹} (hX : X.Nonempty) :
    hausdorffEDist X Set.univ ≠ ⊤ :=
  hausdorffEDist_ne_top_of_nonempty_of_bounded hX Set.univ_nonempty
    (isCompact_univ.isBounded.subset (Set.subset_univ X)) isCompact_univ.isBounded

lemma correspondenceEGHDist_ne_top {X Y : Set S¹} (hX : X.Nonempty) (hY : Y.Nonempty) :
    correspondenceEGHDist X Y ≠ ⊤ :=
  ne_top_of_le_ne_top (hausdorffEDist_ne_top_of_nonempty_of_bounded hX hY
    (isCompact_univ.isBounded.subset (Set.subset_univ X))
    (isCompact_univ.isBounded.subset (Set.subset_univ Y)))
    (TopComb.correspondenceEGHDist_le_hausdorffEDist X Y)

/-- **Theorem 2 (b) of arXiv:2309.16648**, real-valued form: for nonempty subsets `X, Y` of the
circle `S¹`, `d_GH(X, Y) ≥ min {d_H(X, S¹) - d_H(Y, S¹), π/6 - d_H(Y, S¹)/2}`. -/
theorem theorem_2_b_toReal {X Y : Set S¹} (hX : X.Nonempty) (hY : Y.Nonempty) :
    min (hausdorffDist X Set.univ - hausdorffDist Y Set.univ)
        (π / 6 - hausdorffDist Y Set.univ / 2) ≤
      (correspondenceEGHDist X Y).toReal := by
  have hYt := hausdorffEDist_univ_ne_top hY
  have hb := theorem_2_b X Y
  refine le_trans ?_ (ENNReal.toReal_mono (correspondenceEGHDist_ne_top hX hY) hb)
  rw [ENNReal.toReal_min (ne_top_of_le_ne_top (hausdorffEDist_univ_ne_top hX) tsub_le_self)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top tsub_le_self)]
  refine min_le_min (ENNReal.le_toReal_sub hYt) ?_
  refine le_trans (le_of_eq ?_) (ENNReal.le_toReal_sub (ENNReal.div_ne_top hYt two_ne_zero))
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_div, ENNReal.toReal_ofNat]
  rfl

/-- **Theorem 2 (a) of arXiv:2309.16648**, real-valued form: for a nonempty subset `X` of the
circle `S¹`, `d_GH(X, S¹) ≥ min {d_H(X, S¹), π/6}`. -/
theorem theorem_2_a_toReal {X : Set S¹} (hX : X.Nonempty) :
    min (hausdorffDist X Set.univ) (π / 6) ≤ (correspondenceEGHDist X S¹).toReal := by
  have h := theorem_2_b_toReal hX (Set.univ_nonempty (α := S¹))
  rwa [hausdorffDist_self_zero, sub_zero, zero_div, sub_zero, correspondenceEGHDist_univ] at h

/-- **Theorem 2 of arXiv:2309.16648, equality case**, real-valued form: for a nonempty subset `X`
of the circle `S¹` with `d_GH(X, S¹) < π/6`, `d_GH(X, S¹) = d_H(X, S¹)`. -/
theorem theorem_2_a_eq_toReal {X : Set S¹} (hX : X.Nonempty)
    (h : (correspondenceEGHDist X S¹).toReal < π / 6) :
    (correspondenceEGHDist X S¹).toReal = hausdorffDist X Set.univ := by
  refine le_antisymm (ENNReal.toReal_mono (hausdorffEDist_univ_ne_top hX)
    (correspondenceEGHDist_le_hausdorffEDist_univ X)) ?_
  have h' := theorem_2_a_toReal hX
  rcases le_or_gt (hausdorffDist X Set.univ) (π / 6) with h₁ | h₁
  · rwa [min_eq_left h₁] at h'
  · rw [min_eq_right h₁.le] at h'
    exact absurd h' (not_le.mpr h)

end HausdorffGH
