module

public import MetricReconstruction.KarcherHadamard
public import TopComb.MetricThickening.RealizationComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic

import MetricReconstruction.LatschevGeneralRealization
import TopComb.Rips.Hausmann
import TauCeti.AlgebraicTopology.SimplicialComplex.Restriction
import TauCeti.Topology.Homotopy.Contractible

@[expose] public section

/-!
# Closed realizations of CAT(0) spaces

On a finite vertex set, move a farthest vertex toward a fixed centre. A short
enough move preserves every face even when the distance bound is attained.
The sum of the rounded-up distances of the images decreases at each move.
-/

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex Set TopComb TauCeti
open scoped BigOperators ContinuousMap

namespace MetricReconstruction

variable {X : Type*} [MetricSpace X] [IsCATZeroSpace X]

attribute [local instance] Classical.decEq

private theorem exists_inward_point {p v : X} {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hsmall : ε * dist v p ≤ r ^ 2) (hd : 0 < dist v p) :
    ∃ z : X, dist z p = dist v p - min ε (dist v p) ∧
      ∀ x : X, dist x p ≤ dist v p → dist x v ≤ r → dist x z ≤ r := by
  let d := dist v p
  let ℓ := min ε d
  let t := ℓ / d
  have hℓ : 0 ≤ ℓ := le_min hε.le hd.le
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hℓ hd.le, (div_le_one hd).mpr (min_le_right _ _)⟩
  have htd : t * d = ℓ := div_mul_cancel₀ _ hd.ne'
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment v p
  refine ⟨γ t, ?_, fun x hxp hxv => ?_⟩
  · rw [hγ.dist_apply_target ht]
    change (1 - t) * d = d - ℓ
    linarith only [htd]
  have hmain := hγ.dist_sq_le x ht
  change dist x (γ t) ^ 2 ≤
    (1 - t) * dist x v ^ 2 + t * dist x p ^ 2 - t * (1 - t) * d ^ 2 at hmain
  have hxv2 : dist x v ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ dist_nonneg hxv 2
  have hxp2 : dist x p ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ dist_nonneg hxp 2
  have hℓd : ℓ * d ≤ r ^ 2 := (mul_le_mul_of_nonneg_right (min_le_left _ _) hd.le).trans hsmall
  have ht2 : t * ℓ * d ≤ t * r ^ 2 := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hℓd ht.1
  apply le_of_sq_le_sq _ hr.le
  nlinarith only [hmain, mul_le_mul_of_nonneg_left hxv2 (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left hxp2 ht.1, ht2, congrArg (fun a : ℝ => t * d * a) htd]

omit [IsCATZeroSpace X] in
private theorem nullhomotopic_of_inward_point {ι : Type*} [Fintype ι]
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex X} (p : X)
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {R ε : ℝ} (hε : 0 < ε) (hR : ∀ j, dist (f j) p ≤ R)
    (hmove : ∀ v : X, 0 < dist v p → dist v p ≤ R →
      ∃ z : X, dist z p = dist v p - min ε (dist v p) ∧
        ∀ σ : Finset X, σ ∈ L → v ∈ σ → (∀ x ∈ σ, dist x p ≤ dist v p) → insert z σ ∈ L) :
    f.realizationMap.Nullhomotopic := by
  classical
  let size (g : ι → X) := ∑ j : ι, ⌈dist (g j) p / ε⌉₊
  suffices ∀ n : ℕ, ∀ g : SimplicialMap K.toPreAbstractSimplicialComplex
      L.toPreAbstractSimplicialComplex, size g = n → (∀ j, dist (g j) p ≤ R) →
      g.realizationMap.Nullhomotopic from this (size f) f rfl hR
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro g hgn hgR
    by_cases hc : ∀ j, g j = p
    · refine ⟨vertex L p, ?_⟩
      have heq : g.realizationMap = ContinuousMap.const (Realization K) (vertex L p) := by
        ext x : 1
        apply Realization.eq_vertex_of_support_eq
        rw [TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap]
        have hne := (support_mem K x)
        have hn : x.1.support.Nonempty := K.isRelLowerSet_faces.prop_of_mem hne
        ext y
        simp only [Finset.mem_image, Finset.mem_singleton, hc]
        exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨hn.choose, hn.choose_spec, h.symm⟩⟩
      rw [heq]
    push Not at hc
    obtain ⟨k, hk⟩ := hc
    obtain ⟨i, -, hi⟩ := Finset.univ.exists_max_image (fun j => dist (g j) p)
      ⟨k, Finset.mem_univ _⟩
    have hd : 0 < dist (g i) p := (dist_pos.mpr hk).trans_le (hi k (Finset.mem_univ _))
    obtain ⟨z, hz, hface⟩ := hmove (g i) hd (hgR i)
    let g' : ι → X := Function.update g i z
    have himage (σ : Finset ι) : σ.image g' ⊆ insert z (σ.image g) := by
      rw [Finset.image_subset_iff]
      intro j hj
      by_cases hj' : j = i
      · subst j
        simp [g']
      · rw [show g' j = g j from Function.update_of_ne hj' _ _]
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hj)
    have hcommon (σ : Finset ι) (hσ : σ ∈ K) :
        σ.image g ∪ σ.image g' ∈ L := by
      have hσg : σ.image g ∈ L := g.map_face hσ
      by_cases hmem : i ∈ σ
      · have hm := hface _ hσg (Finset.mem_image_of_mem _ hmem) (by
          rw [Finset.forall_mem_image]
          exact fun {_} _ => hi _ (Finset.mem_univ _))
        exact L.isRelLowerSet_faces.mem_of_le hm (Finset.union_subset (Finset.subset_insert _ _) (himage σ))
          ((K.isRelLowerSet_faces.prop_of_mem hσ).image _ |>.mono Finset.subset_union_left)
      · have hsame : σ.image g' = σ.image g :=
          Finset.image_congr fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj hmem) _ _
        simpa only [hsame, Finset.union_self] using hσg
    let g₂ : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex :=
      ⟨g', fun σ hσ => L.isRelLowerSet_faces.mem_of_le (hcommon σ hσ) Finset.subset_union_right
        ((K.isRelLowerSet_faces.prop_of_mem hσ).image _)⟩
    have hbound : ∀ j, dist (g₂ j) p ≤ R := by
      intro j
      change dist (g' j) p ≤ R
      by_cases hj : j = i
      · subst j
        rw [show g' i = z from Function.update_self _ _ _, hz]
        exact (sub_le_self _ (le_min hε.le hd.le)).trans (hgR i)
      · rw [show g' j = g j from Function.update_of_ne hj _ _]
        exact hgR j
    have hsize : size g₂ < size g := by
      have hceil : 0 < ⌈dist (g i) p / ε⌉₊ := Nat.ceil_pos.mpr (div_pos hd hε)
      have hzceil : ⌈dist z p / ε⌉₊ < ⌈dist (g i) p / ε⌉₊ := by
        by_cases h : dist (g i) p ≤ ε
        · rwa [hz, min_eq_right h, sub_self, zero_div, Nat.ceil_zero]
        · rw [hz, min_eq_left (le_of_not_ge h), sub_div, div_self hε.ne', Nat.ceil_sub_one]
          omega
      apply Finset.sum_lt_sum
      · intro j _
        by_cases hj : j = i
        · subst j
          change ⌈dist (g' i) p / ε⌉₊ ≤ _
          rw [show g' i = z from Function.update_self _ _ _]
          exact hzceil.le
        · change ⌈dist (g' j) p / ε⌉₊ ≤ _
          rw [show g' j = g j from Function.update_of_ne hj _ _]
      · refine ⟨i, Finset.mem_univ _, ?_⟩
        change ⌈dist (g' i) p / ε⌉₊ < _
        rwa [show g' i = z from Function.update_self _ _ _]
    obtain ⟨q, hq⟩ := ih (size g₂) (hsize.trans_eq hgn) g₂ rfl hbound
    refine ⟨q, (realization_homotopic_of_common_face _ _ (fun x => ?_)).trans hq⟩
    rw [TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap,
      TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap]
    exact ⟨_, hcommon _ (support_mem K x), Finset.subset_union_left, Finset.subset_union_right⟩

omit [IsCATZeroSpace X] in
private theorem contractibleSpace_realization_of_inward_point
    (L : AbstractSimplicialComplex X) (p : X)
    (hmove : ∀ R : ℝ, 0 ≤ R → ∃ ε > 0, ∀ v : X, 0 < dist v p → dist v p ≤ R →
      ∃ z : X, dist z p = dist v p - min ε (dist v p) ∧
        ∀ σ : Finset X, σ ∈ L → v ∈ σ → (∀ x ∈ σ, dist x p ≤ dist v p) → insert z σ ∈ L) :
    ContractibleSpace L.Realization := by
  classical
  let : Nonempty X := ⟨p⟩
  refine TopComb.contractibleSpace_realization_of_nullhomotopic L fun V => ?_
  let R := ∑ v : (V : Set X), dist (v : X) p
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ => dist_nonneg
  obtain ⟨ε, hε, hm⟩ := hmove R hR
  exact nullhomotopic_of_inward_point p _ (R := R) hε
    (fun j => by
      rw [AbstractSimplicialComplex.coe_restrictInclusion]
      exact Finset.single_le_sum (f := fun v : (V : Set X) => dist (v : X) p)
        (fun _ _ => dist_nonneg) (Finset.mem_univ j)) hm

private theorem exists_uniform_inward_step {p : X} {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R) :
    ∃ ε > 0, ∀ v : X, 0 < dist v p → dist v p ≤ R →
      ∃ z : X, dist z p = dist v p - min ε (dist v p) ∧
        ∀ x : X, dist x p ≤ dist v p → dist x v ≤ r → dist x z ≤ r := by
  let ε := min r (r ^ 2 / (R + 1))
  have hRp : 0 < R + 1 := by linarith
  have hε : 0 < ε := lt_min hr (div_pos (pow_pos hr _) hRp)
  refine ⟨ε, hε, fun v hd hD => exists_inward_point hr hε ?_ hd⟩
  calc
    ε * dist v p ≤ ε * (R + 1) := mul_le_mul_of_nonneg_left (by linarith) hε.le
    _ ≤ r ^ 2 := (le_div_iff₀ hRp).mp (min_le_right _ _)

/-- The weak realization of the closed Vietoris–Rips complex of a nonempty
CAT(0) space is contractible at every positive scale. -/
theorem contractibleSpace_vietorisRipsLeRealization_of_catZero (p : X) {r : ℝ} (hr : 0 < r) :
    ContractibleSpace (vietorisRipsLeComplex X hr.le).Realization := by
  classical
  refine contractibleSpace_realization_of_inward_point _ p fun R hR => ?_
  obtain ⟨ε, hε, hstep⟩ := exists_uniform_inward_step (p := p) hr hR
  refine ⟨ε, hε, fun v hd hD => ?_⟩
  obtain ⟨z, hz, hs⟩ := hstep v hd hD
  refine ⟨z, hz, fun σ hσ hv hdist => ?_⟩
  rw [mem_vietorisRipsLeComplex, mem_vietorisRipsLe] at hσ ⊢
  refine ⟨Finset.insert_nonempty _ _, fun x hx y hy => ?_⟩
  rcases Finset.mem_insert.mp hx with hx | hx
  · subst x
    rcases Finset.mem_insert.mp hy with hy | hy
    · subst y
      simpa only [dist_self] using hr.le
    · rw [dist_comm]
      exact hs y (hdist y hy) (hσ.2 y hy v hv)
  · rcases Finset.mem_insert.mp hy with hy | hy
    · subst y
      exact hs x (hdist x hx) (hσ.2 x hx v hv)
    · exact hσ.2 x hx y hy


private theorem exists_radial_projection {p c : X} {d : ℝ} (hd : 0 ≤ d) :
    ∃ c' : X, dist c' p ≤ d ∧ ∀ x : X, dist x p ≤ d → dist x c' ≤ dist x c := by
  by_cases h : dist c p ≤ d
  · exact ⟨c, h, fun _ _ => le_rfl⟩
  let D := dist c p
  have hdD : d < D := lt_of_not_ge h
  have hD : 0 < D := hd.trans_lt hdD
  let t := (D - d) / D
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hdD.le) hD.le,
    (div_le_one hD).mpr (sub_le_self _ hd)⟩
  have htD : t * D = D - d := div_mul_cancel₀ _ hD.ne'
  have hcomp : (1 - t) * D = d := by linarith only [htD]
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment c p
  refine ⟨γ t, (hγ.dist_apply_target ht).trans_le hcomp.le, fun x hx => ?_⟩
  have hc := hγ.dist_sq_le x ht
  have hx2 : dist x p ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ dist_nonneg hx 2
  have hproj : d ^ 2 ≤ ((1 - t) * D) * D := by
    rw [hcomp, pow_two]
    exact mul_le_mul_of_nonneg_left hdD.le hd
  apply le_of_sq_le_sq _ dist_nonneg
  nlinarith only [hc, mul_le_mul_of_nonneg_left hx2 ht.1, mul_le_mul_of_nonneg_left hproj ht.1,
    mul_nonneg ht.1 (sq_nonneg (dist x c))]

/-- The weak realization of the closed Čech complex of a nonempty CAT(0)
space is contractible at every positive scale. -/
theorem contractibleSpace_cechLeRealization_of_catZero (p : X) {r : ℝ} (hr : 0 < r) :
    ContractibleSpace (cechLeComplex X hr).Realization := by
  classical
  refine contractibleSpace_realization_of_inward_point _ p fun R hR => ?_
  obtain ⟨ε, hε, hstep⟩ := exists_uniform_inward_step (p := p) hr hR
  refine ⟨ε, hε, fun v hd hD => ?_⟩
  obtain ⟨z, hz, hs⟩ := hstep v hd hD
  refine ⟨z, hz, fun σ hσ hv hdist => ?_⟩
  change σ ∈ cechLe X r at hσ
  obtain ⟨_, c, hc⟩ := mem_cechLe.mp hσ
  obtain ⟨c', hcp, hc'⟩ := exists_radial_projection (p := p) (c := c) hd.le
  have hnear (x : X) (hx : x ∈ σ) : dist c' x ≤ r := by
    rw [dist_comm c' x]
    refine (hc' x (hdist x hx)).trans ?_
    simpa only [Metric.mem_closedBall, dist_comm c x] using
      Metric.closure_ball_subset_closedBall (hc x hx)
  change insert z σ ∈ cechLe X r
  refine mem_cechLe.mpr ⟨Finset.insert_nonempty _ _, c', fun x hx => ?_⟩
  rw [closure_ball_eq_closedBall_of_isGeodesicSpace _ hr, Metric.mem_closedBall]
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact hs c' hcp (hnear v hv)
  · exact hnear x hx

private theorem exists_closed_comparison_homotopyEquiv {K : AbstractSimplicialComplex X}
    (p : X) (hK : ContractibleSpace K.Realization) (e : ComplexThickening K ≃ₕ X) :
    ∃ E : K.Realization ≃ₕ ComplexThickening K, E.toFun = ComplexThickening.toThickening K := by
  let := hK
  let := TopComb.contractibleSpace_of_catZero p
  let := e.contractibleSpace
  let f := ComplexThickening.toThickening K
  let g : C(ComplexThickening K, K.Realization) := ContinuousMap.const _ (vertex K p)
  exact ⟨⟨f, g, ContinuousMap.homotopic_of_contractibleSpace _ _,
    ContinuousMap.homotopic_of_contractibleSpace _ _⟩, rfl⟩

/-- The canonical closed Rips comparison is a homotopy equivalence at every
positive scale in a nonempty complete CAT(0) space. -/
theorem toThickening_closedRips_homotopyEquiv_of_complete_catZero [CompleteSpace X]
    (p : X) {r : ℝ} (hr : 0 < r) :
    ∃ E : (vietorisRipsLeComplex X hr.le).Realization ≃ₕ ComplexThickening (vietorisRipsLeComplex X hr.le),
      E.toFun = ComplexThickening.toThickening (vietorisRipsLeComplex X hr.le) :=
  exists_closed_comparison_homotopyEquiv p (contractibleSpace_vietorisRipsLeRealization_of_catZero p hr)
    (vietorisRipsLe_karcher_of_complete_catZero hr.le)

/-- The canonical closed Čech comparison is a homotopy equivalence at every
positive scale in a nonempty complete CAT(0) space. -/
theorem toThickening_closedCech_homotopyEquiv_of_complete_catZero [CompleteSpace X]
    (p : X) {r : ℝ} (hr : 0 < r) :
    ∃ E : (cechLeComplex X hr).Realization ≃ₕ ComplexThickening (cechLeComplex X hr),
      E.toFun = ComplexThickening.toThickening (cechLeComplex X hr) :=
  exists_closed_comparison_homotopyEquiv p (contractibleSpace_cechLeRealization_of_catZero p hr)
    (cechLe_karcher_of_complete_catZero hr)

end MetricReconstruction
