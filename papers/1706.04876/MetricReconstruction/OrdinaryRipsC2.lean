module

public import MetricReconstruction.CrushingExamples
public import MetricReconstruction.OrdinaryRipsMatching
public import Mathlib.Analysis.Real.Cardinality
public import TopComb.Rips.Hausmann
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Normed.Module.Convex

public section

/-!
# Ordinary Vietoris–Rips complexes in Example C.2

The two convex rectangles have contractible ordinary Rips complexes. A face of
the barycentric subdivision maps into the strict Rips complex by sending each
vertex to the center of its corresponding face. This map is homotopic to the
canonical subdivision homeomorphism after inclusion into the closed complex.

At radius one the mixed edges pair the points on the two nearest boundary
segments. Fixing the pair at height zero gives a free basis for first integral
homology indexed by the remaining heights.
-/

noncomputable section

open TopComb Set TauCeti TauCeti.SetLike
open AbstractSimplicialComplex PreAbstractSimplicialComplex
open scoped BigOperators ContinuousMap

namespace MetricReconstruction

section Convex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}

private def faceCenter (hS : Convex ℝ S) (σ : Finset S) (hσ : σ.Nonempty) : S :=
  ⟨σ.centerMass (fun _ => (1 : ℝ)) Subtype.val, hS.centerMass_mem
    (fun _ _ => zero_le_one)
    (by simpa using (Nat.cast_pos.mpr hσ.card_pos : 0 < (σ.card : ℝ)))
    (fun x _ => x.2)⟩

private theorem faceCenter_mem_convexHull (hS : Convex ℝ S) (σ : Finset S) (hσ : σ.Nonempty) :
    (faceCenter hS σ hσ : E) ∈ convexHull ℝ (Subtype.val '' (σ : Set S)) := by
  apply (convex_convexHull ℝ _).centerMass_mem
  · exact fun _ _ => zero_le_one
  · simpa using (Nat.cast_pos.mpr hσ.card_pos : 0 < (σ.card : ℝ))
  · exact fun x hx => subset_convexHull ℝ _ ⟨x, hx, rfl⟩

private theorem dist_faceCenter_lt (hS : Convex ℝ S) {r : ℝ} (hr : 0 < r)
    (σ : Finset S) (hσ : σ.Nonempty) (hd : ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ r)
    {x : S} (hx : x ∈ σ) :
    dist (faceCenter hS σ hσ) x < r := by
  have hc : 0 < (σ.card : ℝ) := Nat.cast_pos.mpr hσ.card_pos
  have hj := (convexOn_dist (x : E) convex_univ).map_centerMass_le
    (t := σ) (w := fun _ => (1 : ℝ)) (p := fun y : S => (y : E))
    (fun _ _ => zero_le_one) (by simpa using hc) (fun _ _ => mem_univ _)
  have hs : ∑ y ∈ σ, dist (y : E) (x : E) < ∑ _y ∈ σ, r := by
    exact Finset.sum_lt_sum (fun y hy => hd y hy x hx)
      ⟨x, hx, by simpa only [dist_self] using hr⟩
  have hj' : dist (faceCenter hS σ hσ) x ≤
      (σ.card : ℝ)⁻¹ * ∑ y ∈ σ, dist (y : E) (x : E) := by
    simpa only [faceCenter, Subtype.dist_eq, Finset.centerMass, Finset.sum_const,
      nsmul_one, smul_eq_mul, one_mul, Function.comp_apply] using hj
  refine hj'.trans_lt ?_
  rw [Finset.sum_const, nsmul_eq_mul] at hs
  rw [inv_mul_lt_iff₀ hc]
  exact hs

private theorem dist_centers_lt (hS : Convex ℝ S) {r : ℝ} (hr : 0 < r)
    {σ τ : Finset S} (hσ : σ.Nonempty) (hτ : τ.Nonempty)
    (hsub : σ ⊆ τ) (hd : ∀ x ∈ τ, ∀ y ∈ τ, dist x y ≤ r) :
    dist (faceCenter hS σ hσ) (faceCenter hS τ hτ) < r := by
  obtain ⟨_, ⟨x, hx, rfl⟩, hdist⟩ :=
    convexHull_exists_dist_ge (faceCenter_mem_convexHull hS σ hσ) (faceCenter hS τ hτ : E)
  exact hdist.trans_lt (by rw [dist_comm]; exact dist_faceCenter_lt hS hr τ hτ hd (hsub hx))

private def convexCrushing (hS : Convex ℝ S) (o : S) : C(S × unitInterval, S) :=
  ⟨fun p => ⟨(1 - (p.2 : ℝ)) • (o : E) + (p.2 : ℝ) • (p.1 : E),
    hS o.2 p.1.2 (sub_nonneg.mpr p.2.2.2) p.2.2.1 (by ring)⟩, by fun_prop⟩

private theorem convexCrushing_isCrushing (hS : Convex ℝ S) (o : S) :
    Rips.IsCrushing (convexCrushing hS o) o where
  apply_one x := Subtype.ext (by simp [convexCrushing])
  apply_zero x := Subtype.ext (by simp [convexCrushing])
  dist_le x y s t hst := by
    simp only [convexCrushing, ContinuousMap.coe_mk, Subtype.dist_eq, dist_eq_norm,
      add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg s.2.1, abs_of_nonneg t.2.1]
    exact mul_le_mul_of_nonneg_right hst (norm_nonneg _)

/-- A nonempty convex set has contractible weak realizations of its closed Rips complexes
at positive scales. -/
theorem contractibleSpace_closedRips_of_convex (hS : Convex ℝ S) (hne : S.Nonempty)
    {r : ℝ} (hr : 0 < r) :
    ContractibleSpace (Realization (vietorisRipsLeComplex S hr.le)) := by
  classical
  let K := vietorisRipsLeComplex S hr.le
  let L := vietorisRipsComplex S r hr
  let Sd := barycentricSubdivision K.toPreAbstractSimplicialComplex
  have hface (σ : Face K) :
      σ.1.Nonempty ∧ ∀ x ∈ σ.1, ∀ y ∈ σ.1, dist x y ≤ r := σ.2
  let f : SimplicialMap Sd.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex :=
    { toFun := fun σ => faceCenter hS σ.1 (hface σ).1
      map_face' := by
        intro ρ hρ
        have hρ' := mem_barycentricSubdivision_iff'.mp (show ρ ∈ Sd from hρ)
        refine ⟨hρ'.1.image _, fun x hx y hy => ?_⟩
        obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hy
        rcases hρ'.2 σ hσ τ hτ with h | h
        · exact dist_centers_lt hS hr _ _ h (hface τ).2
        · rw [dist_comm]
          exact dist_centers_lt hS hr _ _ h (hface σ).2 }
  let incl : SimplicialMap L.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex :=
    { toFun := id
      map_face' := by
        intro σ hσ
        rw [Finset.image_id]
        have h' : σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, dist x y < r := hσ
        exact ⟨h'.1, fun x hx y hy => (h'.2 x hx y hy).le⟩ }
  let g := incl.realizationMap.comp f.realizationMap
  let e := barycentricSubdivisionRealizationHomeomorph K
  have hh : (e : C(Realization Sd, Realization K)).Homotopic g := by
    refine TopComb.Nerve.homotopic_of_forall_support_subset _ _ fun ρ => ?_
    have hρ := mem_barycentricSubdivision_iff.mp (show ρ.1 ∈ Sd from ρ.2)
    obtain ⟨τ, hτ, hmax⟩ := hρ.2.exists_isGreatest ρ.1.finite_toSet hρ.1
    let T := τ.1 ∪ ρ.1.image f
    have hT (x : S) (hx : x ∈ T) :
        (x : E) ∈ convexHull ℝ (Subtype.val '' (τ.1 : Set S)) := by
      rcases Finset.mem_union.mp hx with hx | hx
      · exact subset_convexHull ℝ _ ⟨x, hx, rfl⟩
      · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hx
        exact convexHull_mono (Set.image_mono (hmax hσ))
          (faceCenter_mem_convexHull hS σ.1 (hface σ).1)
    refine ⟨T, ⟨(hface τ).1.mono Finset.subset_union_left, fun x hx y hy => ?_⟩,
      fun z => ?_⟩
    · obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, huv⟩ :=
        convexHull_exists_dist_ge2 (hT x hx) (hT y hy)
      exact huv.trans ((hface τ).2 u hu v hv)
    · constructor
      · apply Finset.Subset.trans _ (Finset.subset_union_left (s₁ := τ.1))
        intro v hv
        by_contra hnv
        have hv' := Finsupp.mem_support_iff.mp hv
        apply hv'
        change (e (faceInclusion Sd ρ z)).1 v = 0
        rw [barycentricSubdivisionRealizationHomeomorph_apply,
          barycentricSubdivisionRealizationMap_val, barycentricSubdivisionLinearMap_apply]
        refine Finset.sum_eq_zero fun σ hσ => ?_
        have hσz : σ ∈ z.1.support := by simpa only [faceInclusion_val] using hσ
        have hz : σ ∈ ρ.1 := StandardSimplex.support_subset z hσz
        have hnv' : v ∉ σ.1 := fun hv => hnv (hmax hz hv)
        simp [hnv']
      · change (incl.realizationMap (f.realizationMap (faceInclusion Sd ρ z))).1.support ⊆ T
        rw [SimplicialMap.realizationMap_val, SimplicialMap.realizationMap_val, faceInclusion_val]
        change ((z.1.mapDomain f).mapDomain id).support ⊆ T
        rw [Finsupp.mapDomain_id]
        exact Finsupp.mapDomain_support.trans <|
          (Finset.image_subset_image (StandardSimplex.support_subset z)).trans
            Finset.subset_union_right
  let o : S := ⟨hne.choose, hne.choose_spec⟩
  have : ContractibleSpace (Realization L) :=
    Rips.contractibleSpace_vietorisRipsComplex_of_isCrushing (convexCrushing_isCrushing hS o) r hr
  have hg : g.Nullhomotopic := ((id_nullhomotopic (Realization L)).comp_left
    f.realizationMap).comp_right incl.realizationMap
  obtain ⟨p, hp⟩ := hg
  refine (contractible_iff_id_nullhomotopic _).2 ⟨p, ?_⟩
  have h := (hh.trans hp).comp (ContinuousMap.Homotopic.refl
    (e.symm : C(Realization K, Realization Sd)))
  have he : (e : C(Realization Sd, Realization K)).comp e.symm = ContinuousMap.id _ :=
    ContinuousMap.ext e.apply_symm_apply
  simpa only [he, ContinuousMap.const_comp] using h

end Convex

section Rectangles

private abbrev RectAmbient := PiLp 1 (fun _ : Fin 3 => ℝ)

/-- The lower rectangle has label `false` and the upper rectangle label `true`. -/
def exampleC2Side (x : ExampleC2) : Bool := decide ((x : RectAmbient) 1 ≠ 0)

private theorem exampleC2Side_false (x : ExampleC2) :
    exampleC2Side x = false ↔ (x : RectAmbient) 1 = 0 := by
  simp [exampleC2Side]

private theorem exampleC2Side_true (x : ExampleC2) :
    exampleC2Side x = true ↔ (x : RectAmbient) 1 = 1 + (x : RectAmbient) 0 / 2 := by
  have hx : 0 ≤ (x : RectAmbient) 0 := x.2.1.1
  rw [exampleC2Side, decide_eq_true_eq]
  rcases x.2.2.2 with h | h
  · rw [h]
    simp only [ne_eq, not_true_eq_false, false_iff]
    linarith
  · rw [h]
    simp only [ne_eq, iff_true]
    linarith

private abbrev BoundaryIndex := Set.Icc (0 : ℝ) 1

private def c2Lower (z : BoundaryIndex) : ExampleC2 :=
  ⟨WithLp.toLp 1 ![0, 0, (z : ℝ)], by
    exact ⟨⟨le_rfl, by norm_num⟩, z.2, Or.inl rfl⟩⟩

private def c2Upper (z : BoundaryIndex) : ExampleC2 :=
  ⟨WithLp.toLp 1 ![0, 1, (z : ℝ)], by
    refine ⟨⟨le_rfl, by norm_num⟩, z.2, Or.inr ?_⟩
    norm_num⟩

private theorem exampleC2_dist (x y : ExampleC2) :
    dist x y = |(x : RectAmbient) 0 - (y : RectAmbient) 0| +
      |(x : RectAmbient) 1 - (y : RectAmbient) 1| +
      |(x : RectAmbient) 2 - (y : RectAmbient) 2| := by
  rw [Subtype.dist_eq, PiLp.dist_eq_of_L1, Fin.sum_univ_three]
  simp only [Real.dist_eq, add_assoc]

private theorem exampleC2_cross_endpoints {x y : ExampleC2} (hx : exampleC2Side x = false)
    (hy : exampleC2Side y = true) (hd : dist x y ≤ 1) :
    ∃ z : BoundaryIndex, x = c2Lower z ∧ y = c2Upper z := by
  have hx1 := (exampleC2Side_false x).mp hx
  have hy1 := (exampleC2Side_true y).mp hy
  have hx0 := x.2.1.1
  have hy0 := y.2.1.1
  have hpositive : 0 ≤ 1 + (y : RectAmbient) 0 / 2 := by linarith
  rw [exampleC2_dist, hx1, hy1, zero_sub, abs_neg, abs_of_nonneg hpositive] at hd
  have ha := abs_nonneg ((x : RectAmbient) 0 - (y : RectAmbient) 0)
  have hb := abs_nonneg ((x : RectAmbient) 2 - (y : RectAmbient) 2)
  have h0y : (y : RectAmbient) 0 = 0 := by linarith
  have hax := le_abs_self ((x : RectAmbient) 0 - (y : RectAmbient) 0)
  have h0x : (x : RectAmbient) 0 = 0 := by linarith
  have h2 : (x : RectAmbient) 2 = (y : RectAmbient) 2 :=
    sub_eq_zero.mp (abs_eq_zero.mp (by linarith))
  refine ⟨⟨(x : RectAmbient) 2, x.2.2.1⟩, Subtype.ext (PiLp.ext fun i => ?_),
    Subtype.ext (PiLp.ext fun i => ?_)⟩
  · fin_cases i <;> simp [c2Lower, h0x, hx1]
  · fin_cases i <;> simp [c2Upper, h0y, hy1, ← h2]

private abbrev C2Rips := vietorisRipsLeComplex ExampleC2 (r := 1) zero_le_one

private theorem exampleC2_mixed_face [DecidableEq ExampleC2] {σ : Finset ExampleC2}
    (hσ : σ ∈ C2Rips) (h₀ : ∃ x ∈ σ, exampleC2Side x = false)
    (h₁ : ∃ y ∈ σ, exampleC2Side y = true) :
    ∃ z : BoundaryIndex, σ = {c2Lower z, c2Upper z} := by
  obtain ⟨x, hx, hx0⟩ := h₀
  obtain ⟨y, hy, hy1⟩ := h₁
  have hdist : ∀ a ∈ σ, ∀ b ∈ σ, dist a b ≤ 1 :=
    (show σ.Nonempty ∧ ∀ a ∈ σ, ∀ b ∈ σ, dist a b ≤ 1 from hσ).2
  obtain ⟨z, hzx, hzy⟩ := exampleC2_cross_endpoints hx0 hy1 (hdist x hx y hy)
  refine ⟨z, Finset.Subset.antisymm (fun u hu => ?_) ?_⟩
  · cases hu0 : exampleC2Side u
    · obtain ⟨w, huw, hyw⟩ := exampleC2_cross_endpoints hu0 hy1 (hdist u hu y hy)
      have hwz : w = z := Subtype.ext (by
        have hEq := congrArg (fun v : ExampleC2 => (v : RectAmbient) 2) (hyw.symm.trans hzy)
        simpa [c2Upper] using hEq)
      simp [huw, hwz]
    · obtain ⟨w, hxw, huw⟩ := exampleC2_cross_endpoints hx0 hu0 (hdist x hx u hu)
      have hwz : w = z := Subtype.ext (by
        have hEq := congrArg (fun v : ExampleC2 => (v : RectAmbient) 2) (hxw.symm.trans hzx)
        simpa [c2Lower] using hEq)
      simp [huw, hwz]
  · intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · simpa [← hzx] using hx
    · simpa [← hzy] using hy

private def convexRectangle (v : Bool) : Set RectAmbient :=
  {p | p 0 ∈ Icc (0 : ℝ) 2 ∧ p 2 ∈ Icc (0 : ℝ) 1 ∧ p 1 = if v then 1 + p 0 / 2 else 0}

private theorem convex_convexRectangle (v : Bool) : Convex ℝ (convexRectangle v) := by
  intro p hp q hq a b ha hb hab
  rcases hp with ⟨⟨hp0, hp0'⟩, ⟨hp2, hp2'⟩, hp1⟩
  rcases hq with ⟨⟨hq0, hq0'⟩, ⟨hq2, hq2'⟩, hq1⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · simp [smul_eq_mul]; positivity
  · simp [smul_eq_mul]
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hp0'), mul_nonneg hb (sub_nonneg.mpr hq0')]
  · simp [smul_eq_mul]; positivity
  · simp [smul_eq_mul]
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hp2'), mul_nonneg hb (sub_nonneg.mpr hq2')]
  · cases v <;> simp [smul_eq_mul] at hp1 hq1 ⊢
    · simp [hp1, hq1]
    · rw [hp1, hq1]
      nlinarith

private def exampleC2RectangleEquiv (v : Bool) :
    {x : ExampleC2 // exampleC2Side x = v} ≃ᵢ convexRectangle v where
  toFun x := ⟨(x.1 : RectAmbient), x.1.2.1, x.1.2.2.1, by
    cases v
    · exact (exampleC2Side_false x.1).mp x.2
    · exact (exampleC2Side_true x.1).mp x.2⟩
  invFun x := by
    have hx : (x : RectAmbient) ∈ exampleC2Set := by
      refine ⟨x.2.1, x.2.2.1, ?_⟩
      cases v
      · exact Or.inl x.2.2.2
      · exact Or.inr x.2.2.2
    refine ⟨⟨x, hx⟩, ?_⟩
    cases v
    · exact (exampleC2Side_false _).mpr x.2.2.2
    · exact (exampleC2Side_true _).mpr x.2.2.2
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun := Isometry.of_dist_eq fun _ _ => rfl

private theorem exampleC2_side_restrict_face (v : Bool)
    (σ : Finset {x : ExampleC2 // exampleC2Side x = v}) :
    σ ∈ C2Rips.restrict {x | exampleC2Side x = v} ↔
      σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ 1 := by
  classical
  rw [← mem_toPreAbstractSimplicialComplex, restrict_toPreAbstractSimplicialComplex,
    mem_restrict_iff_map, mem_toPreAbstractSimplicialComplex]
  change (_ ∧ ∀ x ∈ σ.map _, ∀ y ∈ σ.map _, dist x y ≤ 1) ↔ _
  rw [Finset.map_nonempty]
  refine and_congr_right fun _ => ⟨fun h x hx y hy =>
    h _ (Finset.mem_map_of_mem _ hx) _ (Finset.mem_map_of_mem _ hy), fun h x hx y hy => ?_⟩
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hy
  exact h u hu w hw

private theorem exampleC2_pure_contractible (v : Bool) :
    ContractibleSpace (C2Rips.restrict {x | exampleC2Side x = v}).Realization := by
  classical
  let K := C2Rips.restrict {x | exampleC2Side x = v}
  let L := vietorisRipsLeComplex (convexRectangle v) (r := 1) zero_le_one
  let e := exampleC2RectangleEquiv v
  let f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex :=
    { toFun := e
      map_face' := by
        intro σ hσ
        obtain ⟨hne, hd⟩ := (exampleC2_side_restrict_face v σ).mp hσ
        refine ⟨hne.image _, fun x hx y hy => ?_⟩
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
        exact (e.dist_eq u w).trans_le (hd u hu w hw) }
  let g : SimplicialMap L.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex :=
    { toFun := e.symm
      map_face' := by
        intro σ hσ
        have h : σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ 1 := hσ
        apply (exampleC2_side_restrict_face v _).mpr
        refine ⟨h.1.image _, fun x hx y hy => ?_⟩
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
        exact (e.symm.dist_eq u w).trans_le (h.2 u hu w hw) }
  have hgf : g.comp f = SimplicialMap.id K.toPreAbstractSimplicialComplex := by
    apply SimplicialMap.ext
    funext x
    change (g.comp f) x = SimplicialMap.id K.toPreAbstractSimplicialComplex x
    rw [SimplicialMap.comp_apply, SimplicialMap.id_apply]
    exact e.symm_apply_apply x
  have hfg : f.comp g = SimplicialMap.id L.toPreAbstractSimplicialComplex := by
    apply SimplicialMap.ext
    funext x
    change (f.comp g) x = SimplicialMap.id L.toPreAbstractSimplicialComplex x
    rw [SimplicialMap.comp_apply, SimplicialMap.id_apply]
    exact e.apply_symm_apply x
  have hne : (convexRectangle v).Nonempty := by
    cases v
    · exact ⟨_, (e ⟨c2Lower ⟨0, ⟨le_rfl, zero_le_one⟩⟩,
        (exampleC2Side_false _).mpr rfl⟩).2⟩
    · exact ⟨_, (e ⟨c2Upper ⟨0, ⟨le_rfl, zero_le_one⟩⟩,
        (exampleC2Side_true _).mpr (by norm_num [c2Upper])⟩).2⟩
  have : ContractibleSpace L.Realization :=
    contractibleSpace_closedRips_of_convex (convex_convexRectangle v) hne one_pos
  exact (f.realizationHomeomorph g hgf hfg).contractibleSpace

private theorem exampleC2_rips_edge [DecidableEq ExampleC2] {x y : ExampleC2} (h : dist x y ≤ 1) :
    ({x, y} : Finset ExampleC2) ∈ C2Rips := by
  classical
  refine ⟨Finset.insert_nonempty _ _, fun a ha b hb => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rw [dist_self]; exact zero_le_one
  · exact h
  · rwa [dist_comm]
  · rw [dist_self]; exact zero_le_one

private theorem exampleC2_pure_face_of_three_le {σ : Finset ExampleC2}
    (hσ : σ ∈ C2Rips) (hcard : 3 ≤ σ.card) :
    (∀ x ∈ σ, exampleC2Side x = false) ∨ (∀ x ∈ σ, exampleC2Side x = true) := by
  classical
  by_cases h₀ : ∀ x ∈ σ, exampleC2Side x = false
  · exact Or.inl h₀
  by_cases h₁ : ∀ x ∈ σ, exampleC2Side x = true
  · exact Or.inr h₁
  exfalso
  obtain ⟨x, hx⟩ := not_forall.mp h₁
  obtain ⟨y, hy⟩ := not_forall.mp h₀
  obtain ⟨z, hz⟩ := exampleC2_mixed_face hσ
    ⟨x, (not_imp.mp hx).1, by simpa using (not_imp.mp hx).2⟩
    ⟨y, (not_imp.mp hy).1, by simpa using (not_imp.mp hy).2⟩
  rw [hz] at hcard
  have hbound := Finset.card_insert_le (c2Lower z) {c2Upper z}
  rw [Finset.card_singleton] at hbound
  omega

private abbrev boundaryZero : BoundaryIndex := ⟨0, le_rfl, zero_le_one⟩

/-- **Example C.2** of arXiv:1706.04876. The ordinary closed Rips complex at scale one
has first integral homology freely generated by its matching edges indexed by `(0, 1]`. -/
def exampleC2OrdinaryRipsFirstHomology :
    ((singularChains ℤ).obj (TopCat.of
      (vietorisRipsLeComplex ExampleC2 (r := 1) zero_le_one).Realization)).homology 1 ≃ₗ[ℤ]
        (Ioc (0 : ℝ) 1 →₀ ℤ) := by
  classical
  letI order : LinearOrder ExampleC2 := IsWellOrder.linearOrder WellOrderingRel
  refine (ordinaryRipsMatchingH1 C2Rips exampleC2Side c2Lower c2Upper boundaryZero
    (fun z => (exampleC2Side_false _).mpr rfl)
    (fun z => (exampleC2Side_true _).mpr (by norm_num [c2Upper]))
    ?_ ?_ ?_ ?_ (fun _ hs => @exampleC2_mixed_face order.toDecidableEq _ hs) ?_).trans
    (Finsupp.domLCongr nonzeroIccEquivIoc)
  · intro z w h
    apply Subtype.ext
    have hw := congrArg (fun z : ExampleC2 => (z : RectAmbient) 2) h
    simpa [c2Lower] using hw
  · intro z
    apply @exampleC2_rips_edge order.toDecidableEq
    norm_num [exampleC2_dist, c2Lower, c2Upper]
  · intro z _
    apply @exampleC2_rips_edge order.toDecidableEq
    simpa [exampleC2_dist, c2Lower, boundaryZero, abs_of_nonneg z.2.1] using z.2.2
  · intro z _
    apply @exampleC2_rips_edge order.toDecidableEq
    simpa [exampleC2_dist, c2Upper, boundaryZero, abs_of_nonneg z.2.1] using z.2.2
  · intro v
    have : ContractibleSpace (C2Rips.restrict {x | exampleC2Side x = v}).Realization :=
      exampleC2_pure_contractible v
    exact ordinaryRipsSideFaces_hZero_of_contractible C2Rips exampleC2Side v

/-- At scale one in Example C.2, the first ordinary Rips homology group has continuum rank. -/
theorem exampleC2OrdinaryRipsFirstHomology_rank :
    Module.rank ℤ (((singularChains ℤ).obj
      (TopCat.of (vietorisRipsLeComplex ExampleC2 (r := 1) zero_le_one).Realization)).homology 1)
      = Cardinal.continuum := by
  rw [exampleC2OrdinaryRipsFirstHomology.rank_eq, rank_finsupp_self',
    Cardinal.mk_Ioc_real zero_lt_one]

/-- The ordinary closed Rips complex in Example C.2 at scale one has zero integral
homology in degrees at least two. -/
theorem isZero_exampleC2OrdinaryRipsHigherHomology (n : ℕ) :
    CategoryTheory.Limits.IsZero
      (((singularChains ℤ).obj (TopCat.of
        (vietorisRipsLeComplex ExampleC2 (r := 1) zero_le_one).Realization)).homology (n + 2)) := by
  let : LinearOrder ExampleC2 := IsWellOrder.linearOrder WellOrderingRel
  refine ordinaryRipsMatchingHigherHomology C2Rips exampleC2Side n ?_ fun v => ?_
  · intro σ hσ hc
    exact exampleC2_pure_face_of_three_le hσ (by omega)
  · have : ContractibleSpace (C2Rips.restrict {x | exampleC2Side x = v}).Realization :=
      exampleC2_pure_contractible v
    exact ordinaryRipsSideFaces_hZero_succ_of_contractible C2Rips exampleC2Side v (n + 1)

end Rectangles

end MetricReconstruction
