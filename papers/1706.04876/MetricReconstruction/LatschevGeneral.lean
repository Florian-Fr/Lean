module

public import MetricReconstruction.LatschevGeneralSubdivision
public import MetricReconstruction.KarcherRipsReconstruction
public import TopComb.Nerve.PartitionNerve
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Segment

import Mathlib.Topology.EMetricSpace.Paracompact
import MetricReconstruction.KarcherHemisphereRips
import MetricReconstruction.LatschevHemisphere
import MetricReconstruction.LatschevHemisphereGeometry

@[expose] public section

/-!
# Rips realizations of approximations to compact Riemannian manifolds

The balls around corresponding manifold points provide a partition of unity.
Its barycentric map sends the manifold to the weak Rips realization of the
approximating space. The inverse uses centers of nested faces and a Karcher
barycenter. Small perturbations of a self-map of the manifold are homotopic
by short geodesics. For discrete approximating spaces the metric thickening
has the same homotopy type as the weak realization.
-/

noncomputable section

open Bundle Metric Real Set TopComb TopComb.Jung TauCeti TauCeti.Manifold
open AbstractSimplicialComplex TauCeti.SetLike TopComb.Nerve
open PreAbstractSimplicialComplex (SimplicialMap)
open scoped ContDiff ContinuousMap ENNReal Manifold

namespace MetricReconstruction

/-- A small-distortion correspondence gives a continuous partition-of-unity map from
the target to the weak Rips realization of the approximating space, with all its
atoms corresponding to points close to the target point. -/
theorem exists_ripsRealizationPartitionSection {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {ε r : ℝ} (hε : 0 < ε) (hr : 3 * ε ≤ r)
    {S : Set (X × Y)} (hS : IsCorrespondence S) (hdS : edistortion S < ENNReal.ofReal ε)
    (f : Y → X) (hf : ∀ y, (f y, y) ∈ S) :
    ∃ i : C(X, Realization (vietorisRipsLeComplex Y (show 0 ≤ r by linarith))),
      ∀ x y, y ∈ (i x).1.support → dist (f y) x < ε := by
  classical
  let U (y : Y) := ball (f y) ε
  have hb {x x' : X} {y y' : Y} (h₁ : (x, y) ∈ S) (h₂ : (x', y') ∈ S) :
      |dist x x' - dist y y'| < ε := by
    apply (ENNReal.ofReal_lt_ofReal_iff hε).mp
    rw [← Real.dist_eq, ← edist_dist]
    exact (edist_dist_le_edistortion h₁ h₂).trans_lt hdS
  have hU : (univ : Set X) ⊆ ⋃ y, U y := by
    intro x _
    obtain ⟨y, hy⟩ := hS.exists_right x
    have h := (abs_lt.mp (hb hy (hf y))).2
    rw [dist_self, sub_zero] at h
    exact mem_iUnion.mpr ⟨y, h⟩
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U
    (fun _ => isOpen_ball) hU
  have hr₀ : 0 ≤ r := by linarith
  let K := vietorisRipsLeComplex Y hr₀
  have hK : partitionNerve ρ ≤ K := by
    intro σ hσ
    change σ ∈ vietorisRipsLe Y r
    rcases exists_subset_finsupport_of_mem_partitionNerveOn ρ hσ with ⟨x, _, hx⟩ | hone
    · refine ⟨(partitionNerve ρ).isRelLowerSet_faces.prop_of_mem hσ, ?_⟩
      intro a ha b hbb
      have ha' := mem_of_isSubordinate ρ hρ ((ρ.mem_finsupport x).mp (hx ha))
      have hb' := mem_of_isSubordinate ρ hρ ((ρ.mem_finsupport x).mp (hx hbb))
      linarith [dist_triangle (f a) x (f b), dist_comm (f a) x,
        mem_ball.mp ha', mem_ball.mp hb', (abs_lt.mp (hb (hf a) (hf b))).1]
    · obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hone
      exact singleton_mem_vietorisRipsLe hr₀ y
  let j : C(Realization (partitionNerve ρ), Realization K) :=
    ⟨realizationMap hK, continuous_realizationMap hK⟩
  refine ⟨j.comp (partitionNerveMap ρ), fun x y hy => ?_⟩
  change y ∈ (realizationMap hK (partitionNerveMap ρ x)).1.support at hy
  rw [realizationMap_val, support_partitionNerveMap, ρ.mem_finsupport] at hy
  exact (dist_comm _ _).trans_lt (mem_of_isSubordinate ρ hρ hy)


/-- The partition-of-unity section followed by the canonical map to the Rips thickening. -/
theorem exists_ripsPartitionSection {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {ε r : ℝ} (hε : 0 < ε) (hr : 3 * ε ≤ r)
    {S : Set (X × Y)} (hS : IsCorrespondence S) (hdS : edistortion S < ENNReal.ofReal ε)
    (f : Y → X) (hf : ∀ y, (f y, y) ∈ S) :
    ∃ i : C(X, ComplexThickening (vietorisRipsLe Y r)),
      ∀ x y, y ∈ (i x).1.weights.support → dist (f y) x < ε := by
  obtain ⟨i, hi⟩ := exists_ripsRealizationPartitionSection hε hr hS hdS f hf
  exact ⟨(ComplexThickening.toThickening _).comp i, hi⟩

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

include I in
/-- Every sufficiently close continuous self-map of a compact Riemannian manifold
is homotopic to the identity by short geodesics. -/
theorem exists_pos_homotopic_id_of_dist_lt :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a : C(M, M), (∀ x, dist x (a x) < δ) →
      (ContinuousMap.id M).Homotopic a := by
  obtain ⟨δ, hδ, hnormal, hsmooth⟩ :=
    exists_pos_contMDiffAt_riemannianExp_smul_riemannianLog (I := I) (M := M)
  refine ⟨δ, hδ, fun a ha => ?_⟩
  let j (p : unitInterval × M) : (M × M) × ℝ := ((p.2, a p.2), p.1)
  have hj : Continuous j :=
    (continuous_snd.prodMk (a.continuous.comp continuous_snd)).prodMk
      (continuous_subtype_val.comp continuous_fst)
  exact ⟨{
    toFun := fun p => riemannianExp I M p.2
      ((p.1 : ℝ) • riemannianLog I M p.2 (ball 0 δ) (a p.2))
    continuous_toFun := by
      rw [continuous_iff_continuousAt]
      intro p
      have hd : edist p.2 (a p.2) < ENNReal.ofReal δ := by
        rw [edist_dist]
        exact (ENNReal.ofReal_lt_ofReal_iff hδ).mpr (ha p.2)
      have hh : ContinuousAt
          (fun q : (M × M) × ℝ => riemannianExp I M q.1.1
            (q.2 • riemannianLog I M q.1.1 (ball 0 δ) q.1.2)) (j p) :=
        (hsmooth p.2 (a p.2) hd p.1 p.1.property).continuousAt
      exact hh.comp hj.continuousAt
    map_zero_left := fun x => by simp
    map_one_left := fun x => by
      have hx : a x ∈ riemannianExp I M x '' ball 0 δ := by
        rw [(hnormal x).image_riemannianExp_ball_eq_ball subset_rfl, mem_ball, dist_comm]
        exact ha x
      change riemannianExp I M x ((1 : ℝ) • riemannianLog I M x (ball 0 δ) (a x)) = a x
      rw [one_smul, riemannianExp_riemannianLog hx] }⟩

private def ripsSubdivisionMap_lt {Y Z : Type*} [MetricSpace Y] [MetricSpace Z]
    [DecidableEq Z] {r t : ℝ} (f : Face (vietorisRipsLe Y r) → Z)
    (hf : ∀ σ τ, σ.val ⊆ τ.val → dist (f σ) (f τ) < t) :
    SimplicialMap (ripsFaceSubdivision Y r).toPreAbstractSimplicialComplex (vietorisRipsLt Z t)
    where
  toFun := f
  map_face' ρ hρ := by
    refine ⟨(ripsFaceSubdivision Y r).isRelLowerSet_faces.prop_of_mem hρ |>.image _, ?_⟩
    intro a ha b hb
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hb
    rcases TauCeti.PreAbstractSimplicialComplex.subset_or_subset_of_mem_barycentricSubdivision
      hρ hσ hτ with h | h
    · exact hf σ τ h
    · rw [dist_comm]
      exact hf τ σ h

variable [MeasurableSpace M] [BorelSpace M]

private theorem closedRips_realization_reconstruction_of_circumradius_bound
    {Y : Type*} [MetricSpace Y] {κ r ε δ s : ℝ} (hκ : 0 < κ)
    (hK : SectionalCurvatureLE I M κ) (hr : 0 < r) (hε : 0 < ε)
    (hεr : 3 * ε ≤ r) (hεδ : ε < δ) (hεs : ε ≤ s) (hsr : s + 2 * ε ≤ r)
    (hσρ : ENNReal.ofReal s ≤ convexityRadius M) (hsκ : √κ * s ≤ π / 2)
    (hbound : ∀ {A : Set M}, A.Finite → A.Nonempty → diam A ≤ r + ε → circumradius A < s)
    (hhom : ∀ a : C(M, M), (∀ x, dist x (a x) < δ) → (ContinuousMap.id M).Homotopic a)
    {S : Set (M × Y)} (hS : IsCorrespondence S) (hdS : edistortion S < ENNReal.ofReal ε) :
    ∃ e : Realization (vietorisRipsLeComplex Y hr.le) ≃ₕ M,
      ∀ x y, y ∈ (e.invFun x).1.support → ∃ z, (z, y) ∈ S ∧ dist z x < ε := by
  classical
  have hs₀ : 0 < s := hε.trans_le hεs
  have hερ := (ENNReal.ofReal_le_ofReal hεs).trans hσρ
  have hεκ := (mul_le_mul_of_nonneg_left hεs (sqrt_nonneg κ)).trans hsκ
  have hb {x x' : M} {y y' : Y} (h₁ : (x, y) ∈ S) (h₂ : (x', y') ∈ S) :
      |dist x x' - dist y y'| < ε := by
    apply (ENNReal.ofReal_lt_ofReal_iff hε).mp
    rw [← Real.dist_eq, ← edist_dist]
    exact (edist_dist_le_edistortion h₁ h₂).trans_lt hdS
  choose f hf using hS.exists_left
  obtain ⟨i, hi⟩ := exists_ripsRealizationPartitionSection (r := r) hε hεr hS hdS f hf
  obtain ⟨c, g, hgc, hcc, hcn, hgy, hgn⟩ :=
    exists_nested_rips_face_centers_of_circumradius_bound hκ hK hε hσρ hsκ hbound hS hdS f hf
  let K := vietorisRipsLeComplex Y hr.le
  let T := vietorisRipsLtComplex M hs₀
  let D := ripsFaceSubdivision Y r
  let e := barycentricSubdivisionRealizationHomeomorph K
  let toT := ComplexThickening.toThickening T
  let eC : C(Realization D, Realization K) := ⟨e, e.continuous⟩
  let eInv : C(Realization K, Realization D) :=
    ⟨e.symm, e.symm.continuous⟩
  let cMap := ripsSubdivisionMap_lt c hcn
  have hle : vietorisRipsLt Y (s + ε) ≤ vietorisRipsLe Y r := by
    intro σ hσ
    exact ⟨hσ.1, fun a ha b hb' => (hσ.2 a ha b hb').le.trans (by linarith)⟩
  let gMap := (ripsSubdivisionMap_lt g hgn).codomainExtend hle
  have hgMap : (gMap : Face (vietorisRipsLe Y r) → Y) = g :=
    (SimplicialMap.coe_codomainExtend (ripsSubdivisionMap_lt g hgn) hle).trans rfl
  let Q := toT.comp (cMap.realizationMap (K := D) (L := T))
  let G := gMap.realizationMap (K := D) (L := K)
  obtain ⟨eM, heM, _⟩ :=
    karcherHomotopyEquiv_riemannian_vietorisRipsLt_of_le_hemisphereRadius hκ hs₀ hK hσρ hsκ
  let p := eM.toFun.comp Q
  let P := p.comp eInv
  have hQ (u : Realization D) : (Q u).1.weights.support = u.1.support.image c :=
    TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap
      (K := D) (L := T) cMap u
  have hG (u : Realization D) : (G u).1.support = u.1.support.image g := by
    have hu := TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap
      (K := D) (L := K) gMap u
    exact hu.trans (congrArg (fun m : Face (vietorisRipsLe Y r) → Y =>
      u.1.support.image m) hgMap)
  have hPG (u : Realization D) : (i (p u)).1.support ∪ (G u).1.support ∈
      vietorisRipsLe Y r := by
    have hcross {a b : Y} (ha : a ∈ (i (p u)).1.support)
        (hb' : b ∈ (G u).1.support) : dist a b ≤ r := by
      rw [hG] at hb'
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hb'
      have hca : c σ ∈ (Q u).1.weights.support := by
        rw [hQ]
        exact Finset.mem_image_of_mem c hσ
      have hball (a : M) (ha : a ∈ (Q u).1.weights.support) : a ∈ ball (c σ) s :=
        mem_ball.mpr ((Q u).2.2 a ha (c σ) hca)
      have hdpc : dist (p u) (c σ) < s := mem_ball.mp
        ((unique_karcherMean_mem_openBall_of_le_hemisphereRadius hκ hK hσρ hsκ hball).2
          (p u) (heM (Q u)))
      linarith [dist_triangle (f a) (p u) (c σ), hi (p u) a ha,
        (abs_lt.mp (hb (hf a) (hgc σ))).1]
    refine ⟨(show (i (p u)).1.support ∈ vietorisRipsLe Y r from support_mem K (i (p u))).1.mono
      Finset.subset_union_left, ?_⟩
    intro a ha b hb'
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb' with hb' | hb'
    · exact (support_mem K (i (p u))).2 a ha b hb'
    · exact hcross ha hb'
    · rw [dist_comm]
      exact hcross hb' ha
    · exact (support_mem K (G u)).2 a ha b hb'
  have hsr' : s + ε ≤ r := by linarith
  have hGhom : G.Homotopic eC := by
    refine ripsSubdivision_centerMap_homotopic_realization hr.le gMap ?_ ?_
    · intro σ y hy
      rw [hgMap]
      exact (hgy σ y hy).le.trans hsr'
    · intro σ τ hστ
      rw [hgMap]
      exact (hgn σ τ hστ).le.trans hsr'
  have hleft : (i.comp P).Homotopic (ContinuousMap.id _) := by
    have hIG : (i.comp p).Homotopic G :=
      realization_homotopic_of_common_face (i.comp p) G fun u =>
        ⟨_, hPG u, Finset.subset_union_left, Finset.subset_union_right⟩
    have H := (hIG.trans hGhom).comp (ContinuousMap.Homotopic.refl eInv)
    have heq : eC.comp eInv = ContinuousMap.id _ := ContinuousMap.ext e.apply_symm_apply
    rw [heq] at H
    simpa only [ContinuousMap.comp_assoc, P] using H
  have hright : (P.comp i).Homotopic (ContinuousMap.id _) := by
    apply ContinuousMap.Homotopic.symm
    apply hhom
    intro x
    let u : Realization D := e.symm (i x)
    obtain ⟨τ, _, hτ, hB⟩ := exists_greatest_support_ripsSubdivision hr.le u
    have hτ' : τ.val = (i x).1.support := hB.symm.trans
      (congrArg (fun z : Realization K => z.1.support) (e.apply_symm_apply (i x)))
    have hloc (a : M) (ha : a ∈ (Q u).1.weights.support) : a ∈ ball x ε := by
      rw [hQ] at ha
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp ha
      have hA : (f '' (σ.val : Set Y)).Finite := σ.val.finite_toSet.image f
      have hne : (f '' (σ.val : Set Y)).Nonempty :=
        (Finset.coe_nonempty.mpr σ.property.1).image f
      refine mem_ball_of_isCircumcenter_of_le_hemisphereRadius hκ hK hερ hεκ
        hA.isCompact hne ?_ (hcc σ)
      rintro _ ⟨y, hy, rfl⟩
      exact hi x y (hτ' ▸ hτ σ hσ hy)
    rw [dist_comm]
    exact (mem_ball.mp ((unique_karcherMean_mem_openBall_of_le_hemisphereRadius
      hκ hK hερ hεκ hloc).2 (p u) (heM (Q u)))).trans hεδ
  exact ⟨⟨P, i, hleft, hright⟩, fun x y hy => ⟨f y, hf y, hi x y hy⟩⟩

/-- An arbitrary metric space sufficiently close to a compact Riemannian manifold
has a closed Rips realization homotopy equivalent to the manifold. The
distortion bound is uniform over the scale band. -/
theorem closedRips_realization_reconstruction {κ R : ℝ} (hκ : 0 < κ)
    (hK : SectionalCurvatureLE I M κ) (hR : 0 < R)
    (hρR : ENNReal.ofReal (3 * R) < convexityRadius M) (hsmallR : √κ * (2 * R) ≤ 1 / 2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {r : ℝ} (hrlow : R / 2 < r), r ≤ R →
      ∀ (Y : Type*) [MetricSpace Y],
      ∀ {S : Set (M × Y)}, IsCorrespondence S → edistortion S < ENNReal.ofReal ε →
        Nonempty (Realization (vietorisRipsLeComplex Y ((half_pos hR).trans hrlow).le) ≃ₕ M) := by
  classical
  obtain ⟨δ, hδ, hhom⟩ := exists_pos_homotopic_id_of_dist_lt (I := I) (M := M)
  let ε := min δ (R / 64) / 2
  have hε : 0 < ε := half_pos (lt_min hδ (by positivity))
  have hεδ : ε < δ := by
    have h := min_le_left δ (R / 64)
    dsimp [ε]
    linarith
  refine ⟨ε, hε, fun {r} hlow hupp Y _ S hS hdS => ?_⟩
  have hr : 0 < r := by linarith
  have hεr : ε < r / 32 := by
    have h := min_le_right δ (R / 64)
    dsimp [ε]
    linarith
  let s := 7 / 8 * r
  have hsle : s ≤ r := by dsimp [s]; linarith
  have hσρ : ENNReal.ofReal s ≤ convexityRadius M :=
    (ENNReal.ofReal_le_ofReal (by linarith)).trans hρR.le
  have hsκ : √κ * s ≤ π / 2 :=
    ((mul_le_mul_of_nonneg_left (by linarith) (sqrt_nonneg κ)).trans hsmallR).trans
      (by linarith [two_le_pi])
  refine (closedRips_realization_reconstruction_of_circumradius_bound hκ hK hr hε
    (by linarith) hεδ (by dsimp [s]; linarith) (by dsimp [s]; linarith)
    hσρ hsκ ?_ hhom hS hdS).nonempty
  intro A hA hne hAd
  have hR := circumradius_le_three_quarters_diam_of_small_curvature hκ hK hA.isCompact hne
    ((ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hρR)
    ((mul_le_mul_of_nonneg_left (by linarith) (sqrt_nonneg κ)).trans hsmallR)
  dsimp [s]
  linarith

/-- The inverse of the ordinary closed Rips reconstruction is supported on vertices
that correspond to manifold points within the distortion threshold of its argument. -/
theorem closedRips_realization_reconstruction_with_local_section_of_lt_hemisphereRadius
    {κ R : ℝ} (hκ : 0 < κ) (hK : SectionalCurvatureLE I M κ) (hR : 0 < R)
    (hρR : ENNReal.ofReal R < convexityRadius M) (hRκ : √κ * R < π / 2) :
    ∃ ε : ℝ, 0 < ε ∧ ε < R / 8 ∧ ∀ {r : ℝ} (hrlow : R / 2 < r), r ≤ R →
      ∀ (Y : Type*) [MetricSpace Y],
      ∀ {S : Set (M × Y)}, IsCorrespondence S → edistortion S < ENNReal.ofReal ε →
        ∃ e : Realization (vietorisRipsLeComplex Y ((half_pos hR).trans hrlow).le) ≃ₕ M,
          ∀ x y, y ∈ (e.invFun x).1.support → ∃ z, (z, y) ∈ S ∧ dist z x < ε := by
  have hk := sqrt_pos.mpr hκ
  obtain ⟨d₀, -, hRd₀, hd₀ρ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hρR
  let d := min d₀ (π / (2 * √κ))
  have hRd : R < d := lt_min (ENNReal.ofReal_lt_ofReal_iff'.mp hRd₀).1 (by
    apply (lt_div_iff₀ (show 0 < 2 * √κ by positivity)).2
    nlinarith)
  have hdρ : ENNReal.ofReal d < convexityRadius M :=
    (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_lt hd₀ρ
  have hdκ : √κ * d ≤ π / 2 := by
    calc
      √κ * d ≤ √κ * (π / (2 * √κ)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hk.le
      _ = π / 2 := by field_simp
  obtain ⟨q, hq, hJ⟩ :=
    exists_uniform_circumradius_factor_of_le_hemisphereDiameter hκ hK (hR.trans hRd).le hdκ
  obtain ⟨δ, hδ, hhom⟩ := exists_pos_homotopic_id_of_dist_lt (I := I) (M := M)
  let margin := min (d - R) ((1 - q) * R / 8)
  let cutoff := min δ (min (R / 8) margin)
  let ε := cutoff / 2
  have hcut : 0 < cutoff := by
    dsimp [cutoff, margin]
    have := sub_pos.mpr hRd
    have := sub_pos.mpr hq.2
    positivity
  have hε : 0 < ε := half_pos hcut
  have hεcut : ε < cutoff := half_lt_self hcut
  have hεδ : ε < δ := hεcut.trans_le (min_le_left _ _)
  have hεscale : ε < min (R / 8) margin := hεcut.trans_le (min_le_right _ _)
  have hεR : ε < R / 8 := hεscale.trans_le (min_le_left _ _)
  have hεmargin : ε < margin := hεscale.trans_le (min_le_right _ _)
  have hεd : ε < d - R := hεmargin.trans_le (min_le_left _ _)
  have hεq : ε < (1 - q) * R / 8 := hεmargin.trans_le (min_le_right _ _)
  refine ⟨ε, hε, hεR, fun {r} hlow hupp Y _ _ hS hdS => ?_⟩
  have hr : 0 < r := (half_pos hR).trans hlow
  let s := (q * r + r) / 2
  have hqr : q * r < r := by nlinarith [hq.2]
  have hsle : s ≤ r := by dsimp [s]; linarith
  have hδε : r + ε ≤ d := by linarith
  have hqmargin : 2 * ε < (1 - q) * r / 2 := by
    have h := mul_le_mul_of_nonneg_left hlow.le (sub_nonneg.mpr hq.2.le)
    nlinarith
  have hsr : s + 2 * ε ≤ r := by dsimp [s]; linarith
  have hσρ : ENNReal.ofReal s ≤ convexityRadius M :=
    (ENNReal.ofReal_le_ofReal (by linarith)).trans hρR.le
  have hsκ : √κ * s ≤ π / 2 :=
    ((mul_le_mul_of_nonneg_left (by linarith) hk.le).trans hRκ.le)
  refine closedRips_realization_reconstruction_of_circumradius_bound hκ hK hr hε
    (by linarith) hεδ (by dsimp [s]; nlinarith [mul_nonneg hq.1.le hr.le])
    hsr hσρ hsκ ?_ hhom hS hdS
  intro A hA hne hAd
  have hAd' := hAd.trans hδε
  have hR_A := hJ hA.isCompact hne ((ENNReal.ofReal_le_ofReal hAd').trans_lt hdρ) hAd'
  have hAq : q * diam A ≤ q * (r + ε) := mul_le_mul_of_nonneg_left hAd hq.1.le
  have hqε : q * ε ≤ ε := by nlinarith [mul_le_mul_of_nonneg_right hq.2.le hε.le]
  dsimp [s]
  linarith

/-- The ordinary closed Rips realization of a sufficiently close metric approximant
reconstructs the compact Riemannian manifold below the convexity and hemisphere radii.
A single distortion bound works on the scale band `(R / 2, R]`. -/
theorem closedRips_realization_reconstruction_of_lt_hemisphereRadius
    {κ R : ℝ} (hκ : 0 < κ) (hK : SectionalCurvatureLE I M κ) (hR : 0 < R)
    (hρR : ENNReal.ofReal R < convexityRadius M) (hRκ : √κ * R < π / 2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {r : ℝ} (hrlow : R / 2 < r), r ≤ R →
      ∀ (Y : Type*) [MetricSpace Y],
      ∀ {S : Set (M × Y)}, IsCorrespondence S → edistortion S < ENNReal.ofReal ε →
        Nonempty (Realization (vietorisRipsLeComplex Y ((half_pos hR).trans hrlow).le) ≃ₕ M) := by
  obtain ⟨ε, hε, -, hrec⟩ :=
    closedRips_realization_reconstruction_with_local_section_of_lt_hemisphereRadius hκ hK hR hρR hRκ
  exact ⟨ε, hε, fun hrlow hupp Y _ _ hS hdS => (hrec hrlow hupp Y hS hdS).nonempty⟩

/-- Sufficiently close approximants in extended Gromov–Hausdorff distance have
ordinary closed Rips realizations of the manifold's homotopy type throughout
the scale band `(R / 2, R]`. -/
theorem corollary_6_8_closedRealization_of_correspondenceEGHDist_of_lt_hemisphereRadius
    {κ R : ℝ} (hκ : 0 < κ) (hK : SectionalCurvatureLE I M κ) (hR : 0 < R)
    (hρR : ENNReal.ofReal R < convexityRadius M) (hRκ : √κ * R < π / 2) :
    ∃ η : ℝ, 0 < η ∧ ∀ {r : ℝ} (hrlow : R / 2 < r), r ≤ R →
      ∀ (Y : Type*) [MetricSpace Y], correspondenceEGHDist M Y < ENNReal.ofReal η →
        Nonempty (Realization (vietorisRipsLeComplex Y ((half_pos hR).trans hrlow).le) ≃ₕ M) := by
  obtain ⟨ε, hε, hrec⟩ :=
    closedRips_realization_reconstruction_of_lt_hemisphereRadius hκ hK hR hρR hRκ
  refine ⟨ε / 2, half_pos hε, fun {r} hlow hupp Y _ hGH => ?_⟩
  rw [correspondenceEGHDist_def,
    ENNReal.div_lt_iff (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (half_pos hε).le,
    div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hGH
  obtain ⟨S, hS⟩ := iInf_lt_iff.mp hGH
  obtain ⟨hS', hSd⟩ := iInf_lt_iff.mp hS
  exact hrec hlow hupp Y hS' hSd

/-- Nonempty compact approximants sufficiently close in Gromov–Hausdorff distance
reconstruct the compact Riemannian manifold by their ordinary closed Rips realizations
throughout the scale band `(R / 2, R]`. -/
theorem corollary_6_8_closedRealization_of_ghDist_of_lt_hemisphereRadius
    [Nonempty M] {κ R : ℝ} (hκ : 0 < κ) (hK : SectionalCurvatureLE I M κ) (hR : 0 < R)
    (hρR : ENNReal.ofReal R < convexityRadius M) (hRκ : √κ * R < π / 2) :
    ∃ η : ℝ, 0 < η ∧ ∀ {r : ℝ} (hrlow : R / 2 < r), r ≤ R →
      ∀ (Y : Type*) [MetricSpace Y] [CompactSpace Y] [Nonempty Y],
        GromovHausdorff.ghDist M Y < η →
        Nonempty (Realization (vietorisRipsLeComplex Y ((half_pos hR).trans hrlow).le) ≃ₕ M) := by
  obtain ⟨η, hη, hrec⟩ :=
    corollary_6_8_closedRealization_of_correspondenceEGHDist_of_lt_hemisphereRadius hκ hK hR hρR hRκ
  refine ⟨η, hη, fun {r} hlow hupp Y _ _ _ hGH => hrec hlow hupp Y ?_⟩
  rw [GromovHausdorff.correspondenceEGHDist_eq_ofReal_ghDist]
  exact (ENNReal.ofReal_lt_ofReal_iff hη).mpr hGH

/-- Small-distortion approximations by discrete metric spaces have metric Rips
thickenings homotopy equivalent to the compact Riemannian manifold. -/
theorem discreteApprox_closedRips_thickening_reconstruction {κ R : ℝ} (hκ : 0 < κ)
    (hK : SectionalCurvatureLE I M κ) (hR : 0 < R)
    (hρR : ENNReal.ofReal (3 * R) < convexityRadius M) (hsmallR : √κ * (2 * R) ≤ 1 / 2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {r : ℝ}, R / 2 < r → r ≤ R →
      ∀ (Y : Type*) [MetricSpace Y] [DiscreteTopology Y],
      ∀ {S : Set (M × Y)}, IsCorrespondence S → edistortion S < ENNReal.ofReal ε →
        Nonempty (ComplexThickening (vietorisRipsLe Y r) ≃ₕ M) := by
  obtain ⟨ε, hε, h⟩ := closedRips_realization_reconstruction hκ hK hR hρR hsmallR
  refine ⟨ε, hε, fun {r} hlow hupp Y _ _ S hS hdS => ?_⟩
  obtain ⟨e⟩ := h hlow hupp Y hS hdS
  obtain ⟨q, _⟩ := complexThickening_homotopyEquiv_of_isOpen_singleton
    (vietorisRipsLeComplex Y ((half_pos hR).trans hlow).le) fun _ => isOpen_discrete _
  exact ⟨q.symm.trans e⟩

end MetricReconstruction
