module

public import TopComb.MetricThickening.RealizationComplex
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence

import MetricReconstruction.Reweight
public import Mathlib.Topology.Homotopy.LocallyContractible
import Mathlib.Topology.UrysohnsLemma
import TopComb.Nerve.LevelN
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Homotopy

@[expose] public section

/-!
# Weak homotopy comparison for simplicial complexes locally spanned by open sets

Suppose every face lies in an open set whose nonempty finite subsets are faces,
and face diameters have a uniform bound. Cover the metric thickening by laws
assigning most of their mass to such open sets. With a threshold chosen for a
given bound on the number of cover members in an intersection, every law in the
intersection has an atom in their common open set. Reweighting onto that set
and mixing toward a Dirac mass gives contractions in the metric thickening
and in the weak realization.
-/

noncomputable section

open TopComb AbstractSimplicialComplex TauCeti.SetLike CategoryTheory AlgebraicTopology
open Set Metric Filter
open scoped ContinuousMap Topology Classical

namespace MetricReconstruction

universe u

variable {X : Type u} [MetricSpace X]

private def lawMass (U : Set X) (μ : FiniteProbability X) : ℝ :=
  μ.linearExt (U.indicator fun _ => 1)

omit [MetricSpace X] in
private theorem lawMass_eq_one {U : Set X} {μ : FiniteProbability X}
    (h : ∀ x ∈ μ.weights.support, x ∈ U) : lawMass U μ = 1 := by
  unfold lawMass FiniteProbability.linearExt Finsupp.sum
  calc
    _ = ∑ x ∈ μ.weights.support, μ.weights x := by
      apply Finset.sum_congr rfl
      intro x hx
      simp [Set.indicator_of_mem (h x hx)]
    _ = 1 := μ.total

private theorem isOpen_lt_lawMass {U : Set X} (hU : IsOpen U) (p : ℝ) :
    IsOpen {μ : FiniteProbability X | p < lawMass U μ} := by
  rw [isOpen_iff_mem_nhds]
  intro μ hμ
  let S : Set X := (μ.weights.support : Set X) ∩ U
  have hS : IsClosed S := (μ.weights.support.finite_toSet.inter_of_left U).isClosed
  have hd : Disjoint Uᶜ S := disjoint_left.mpr fun x hx hy => hx hy.2
  obtain ⟨f, hzero, hone, hf⟩ :=
    exists_continuous_zero_one_of_isClosed hU.isClosed_compl hS hd
  have hfeq : μ.linearExt f = lawMass U μ := by
    unfold lawMass FiniteProbability.linearExt Finsupp.sum
    apply Finset.sum_congr rfl
    intro x hx
    change μ.weights x * f x = μ.weights x * U.indicator (fun _ => 1) x
    by_cases hxU : x ∈ U
    · rw [hone (show x ∈ S from ⟨hx, hxU⟩), Set.indicator_of_mem hxU]
      rfl
    · rw [hzero (show x ∈ Uᶜ from hxU), Set.indicator_of_notMem hxU]
      rfl
  have hcont : Continuous (FiniteProbability.linearExt (f : X → ℝ)) :=
    FiniteProbability.continuous_linearExt f.continuous ⟨1, fun x => by
      rw [abs_of_nonneg (hf x).1]
      exact (hf x).2⟩
  change p < lawMass U μ at hμ
  have hp : μ ∈ {ν : FiniteProbability X | p < ν.linearExt f} := by
    change p < μ.linearExt f
    rwa [hfeq]
  refine Filter.mem_of_superset ((isOpen_lt continuous_const hcont).mem_nhds hp) ?_
  intro ν hν
  change p < ν.linearExt f at hν
  change p < lawMass U ν
  refine hν.trans_le (FiniteProbability.linearExt_mono _ fun x _ => ?_)
  by_cases hxU : x ∈ U
  · rw [Set.indicator_of_mem hxU]
    exact (hf x).2
  · rw [Set.indicator_of_notMem hxU, hzero (show x ∈ Uᶜ from hxU)]
    rfl

private def massThreshold (m : ℕ) : ℝ := 1 - 1 / ((m : ℝ) + 1)

private theorem massThreshold_lt_one (m : ℕ) : massThreshold m < 1 :=
  sub_lt_self _ (by positivity)

omit [MetricSpace X] in
private theorem exists_mem_support_of_large_mass {ι : Type*} (U : ι → Set X)
    {τ : Finset ι} {ℓ : ι → ℝ} (hτ : τ.Nonempty)
    (hbudget : ∑ i ∈ τ, (1 - ℓ i) ≤ 1)
    (μ : FiniteProbability X) (h : ∀ i ∈ τ, ℓ i < lawMass (U i) μ) :
    ∃ x ∈ μ.weights.support, ∀ i ∈ τ, x ∈ U i := by
  by_contra! hn
  let miss (i : ι) (x : X) : ℝ := if x ∈ U i then 0 else 1
  have hpoint (x : X) (hx : x ∈ μ.weights.support) : 1 ≤ ∑ i ∈ τ, miss i x := by
    obtain ⟨i, hi, hxi⟩ := hn x hx
    exact (show 1 = miss i x by simp [miss, hxi]).le.trans
      (Finset.single_le_sum (f := fun j => miss j x)
        (fun j _ => by dsimp [miss]; split_ifs <;> norm_num) hi)
  have he (i : ι) : ∑ x ∈ μ.weights.support, μ.weights x * miss i x = 1 - lawMass (U i) μ := by
    rw [← μ.total]
    unfold lawMass FiniteProbability.linearExt Finsupp.sum
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x ∈ U i <;> simp [miss, hx]
  have hlo : 1 ≤ ∑ i ∈ τ, (1 - lawMass (U i) μ) := by
    calc
      1 = ∑ x ∈ μ.weights.support, μ.weights x := μ.total.symm
      _ ≤ ∑ x ∈ μ.weights.support, μ.weights x * ∑ i ∈ τ, miss i x :=
        Finset.sum_le_sum fun x hx => by
          simpa only [mul_one] using (mul_le_mul_of_nonneg_left (hpoint x hx) (μ.nonneg x))
      _ = ∑ i ∈ τ, (1 - lawMass (U i) μ) := by
        simp_rw [← he, Finset.mul_sum]
        exact Finset.sum_comm
  have hu : ∑ i ∈ τ, (1 - lawMass (U i) μ) < ∑ i ∈ τ, (1 - ℓ i) :=
    Finset.sum_lt_sum_of_nonempty hτ fun i hi => sub_lt_sub_left (h i hi) 1
  exact (hlo.trans_lt hu).not_ge hbudget

private structure OpenFaceSet (K : AbstractSimplicialComplex X) where
  carrier : Set X
  isOpen : IsOpen carrier
  nonempty : carrier.Nonempty
  face_of_subset : ∀ σ : Finset X, σ.Nonempty → (↑σ : Set X) ⊆ carrier → σ ∈ K

private def massCover (ℓ : ℝ) {K : AbstractSimplicialComplex X} (U : OpenFaceSet K) :
    Set (ComplexThickening K) := {μ | ℓ < lawMass U.carrier μ.1}

private theorem isOpen_massCover {K : AbstractSimplicialComplex X} (ℓ : ℝ) (U : OpenFaceSet K) :
    IsOpen (massCover ℓ U) :=
  (isOpen_lt_lawMass U.isOpen _).preimage continuous_subtype_val

private theorem dirac_mem_massCover {K : AbstractSimplicialComplex X} {ℓ : ℝ} {U : OpenFaceSet K}
     (hℓ : ℓ < 1) {x : X} (hx : x ∈ U.carrier) :
    ComplexThickening.diracMap K.singleton_mem x ∈ massCover ℓ U := by
  change ℓ < lawMass U.carrier (FiniteProbability.dirac x)
  rwa [lawMass, FiniteProbability.linearExt_dirac, Set.indicator_of_mem hx]

private abbrev CoverIntersection {K : AbstractSimplicialComplex X} {ι : Type*}
    (U : ι → OpenFaceSet K) (ℓ : ι → ℝ) (τ : Finset ι) :
    Set (ComplexThickening K) := ⋂ i ∈ τ, massCover (ℓ i) (U i)

private abbrev CommonSet {K : AbstractSimplicialComplex X} {ι : Type*}
    (U : ι → OpenFaceSet K) (τ : Finset ι) : Set X :=
  ⋂ i ∈ τ, (U i).carrier

private theorem exists_openCutoff (S : Set X) (hS : IsOpen S) :
    ∃ w : X → ℝ, Continuous w ∧ (∀ x, 0 ≤ w x) ∧ (∀ x, w x ≤ 1) ∧
      ∀ x, 0 < w x ↔ x ∈ S := by
  by_cases hne : Sᶜ.Nonempty
  · refine ⟨fun x => min 1 (infDist x Sᶜ), continuous_const.min
      (continuous_infDist_pt Sᶜ), fun x => le_min zero_le_one infDist_nonneg,
      fun _ => min_le_left _ _, fun x => ?_⟩
    rw [lt_min_iff, and_iff_right zero_lt_one, ← hS.isClosed_compl.notMem_iff_infDist_pos hne]
    simp
  · have hS' : S = univ := by simpa using Set.not_nonempty_iff_eq_empty.mp hne
    exact ⟨fun _ => 1, continuous_const, fun _ => zero_le_one, fun _ => le_rfl,
      fun x => by simp [hS']⟩

private def massMix {K : AbstractSimplicialComplex X} {ι : Type*}
    {U : ι → OpenFaceSet K} {ℓ : ι → ℝ} {τ : Finset ι}
    {Z : Type*} (a b : Z → CoverIntersection U ℓ τ)
    (h : ∀ z, (a z).1.1.weights.support ∪ (b z).1.1.weights.support ∈ K)
    (p : unitInterval × Z) : CoverIntersection U ℓ τ := by
  let μ := FiniteProbability.mix p.1 (a p.2).1.1 (b p.2).1.1
  refine ⟨⟨μ, (K).isRelLowerSet_faces.mem_of_le (h p.2)
    (Finset.coe_subset.mp (by simpa only [Finset.coe_union] using
      FiniteProbability.support_mix_subset p.1 (a p.2).1.1 (b p.2).1.1))
    μ.support_nonempty⟩, mem_iInter₂.mpr fun i hi => ?_⟩
  have ha := mem_iInter₂.mp (a p.2).2 i hi
  have hb := mem_iInter₂.mp (b p.2).2 i hi
  change ℓ i < lawMass (U i).carrier (a p.2).1.1 at ha
  change ℓ i < lawMass (U i).carrier (b p.2).1.1 at hb
  change ℓ i < lawMass (U i).carrier μ
  unfold μ lawMass
  rw [FiniteProbability.linearExt_mix]
  change ℓ i < (1 - (p.1 : ℝ)) * lawMass (U i).carrier (a p.2).1.1 +
    (p.1 : ℝ) * lawMass (U i).carrier (b p.2).1.1
  have hp := p.1.2
  by_cases ht : (p.1 : ℝ) = 1
  · simpa [ht] using hb
  · have hlt : (p.1 : ℝ) < 1 := lt_of_le_of_ne hp.2 ht
    nlinarith [mul_pos (sub_pos.mpr hlt) (sub_pos.mpr ha),
      mul_nonneg hp.1 (sub_nonneg.mpr hb.le)]

private theorem continuous_massMix {K : AbstractSimplicialComplex X} {ι : Type*}
    {U : ι → OpenFaceSet K} {ℓ : ι → ℝ} {τ : Finset ι}
    {Z : Type*} [TopologicalSpace Z] {a b : Z → CoverIntersection U ℓ τ}
    (ha : Continuous a) (hb : Continuous b)
    (h : ∀ z, (a z).1.1.weights.support ∪ (b z).1.1.weights.support ∈ K) :
    Continuous (massMix a b h) := by
  apply Continuous.subtype_mk
  exact ComplexThickening.continuous_mix_of_continuous continuous_fst
    (continuous_subtype_val.comp (ha.comp continuous_snd))
    (continuous_subtype_val.comp (hb.comp continuous_snd)) _

private theorem massMix_zero {K : AbstractSimplicialComplex X} {ι : Type*}
    {U : ι → OpenFaceSet K} {ℓ : ι → ℝ} {τ : Finset ι}
    {Z : Type*} (a b : Z → CoverIntersection U ℓ τ)
    (h : ∀ z, (a z).1.1.weights.support ∪ (b z).1.1.weights.support ∈ K)
    (z : Z) : massMix a b h (0, z) = a z :=
  Subtype.ext (Subtype.ext (FiniteProbability.mix_zero _ _))

private theorem massMix_one {K : AbstractSimplicialComplex X} {ι : Type*}
    {U : ι → OpenFaceSet K} {ℓ : ι → ℝ} {τ : Finset ι}
    {Z : Type*} (a b : Z → CoverIntersection U ℓ τ)
    (h : ∀ z, (a z).1.1.weights.support ∪ (b z).1.1.weights.support ∈ K)
    (z : Z) : massMix a b h (1, z) = b z :=
  Subtype.ext (Subtype.ext (FiniteProbability.mix_one _ _))

private def weakPoint {K : AbstractSimplicialComplex X} (μ : ComplexThickening K) :
    K.Realization :=
  Nerve.realizationMk μ.1.weights μ.1.weights.support μ.2 μ.1.nonneg μ.1.total subset_rfl

private theorem toThickening_weakPoint {K : AbstractSimplicialComplex X} (μ : ComplexThickening K) :
    ComplexThickening.toThickening K (weakPoint μ) = μ :=
  Subtype.ext (FiniteProbability.ext rfl)

private theorem weakPoint_toThickening {K : AbstractSimplicialComplex X}
    (x : K.Realization) :
    weakPoint (ComplexThickening.toThickening K x) = x :=
  Subtype.ext rfl

private theorem contractible_massCover_intersections {K : AbstractSimplicialComplex X}
    {D : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ σ : Finset X, σ ∈ K → ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ D)
    {ι : Type*} {U : ι → OpenFaceSet K} {ℓ : ι → ℝ} {τ : Finset ι}
    (hτ : τ.Nonempty) (hℓ : ∀ i, ℓ i < 1)
    (hbudget : ∃ τ' ⊆ τ, τ'.Nonempty ∧ CommonSet U τ' ⊆ CommonSet U τ ∧
      ∑ i ∈ τ', (1 - ℓ i) ≤ 1)
    (hV : (CoverIntersection U ℓ τ).Nonempty) :
    ContractibleSpace (CoverIntersection U ℓ τ) ∧
      ContractibleSpace ↥((ComplexThickening.toThickening K) ⁻¹'
        (CoverIntersection U ℓ τ)) := by
  let V := CoverIntersection U ℓ τ
  let S := CommonSet U τ
  let f : C(K.Realization, ComplexThickening K) := ComplexThickening.toThickening K
  let W := f ⁻¹' V
  have hVo : IsOpen V := isOpen_biInter_finset fun _ _ => isOpen_massCover _ _
  have hit (μ : V) : ∃ x ∈ μ.1.1.weights.support, x ∈ S := by
    obtain ⟨τ', hsub, hτ', hcommon, hb⟩ := hbudget
    obtain ⟨x, hx, hall⟩ := exists_mem_support_of_large_mass
      (fun i => (U i).carrier) hτ' hb μ.1.1 fun i hi =>
        mem_iInter₂.mp μ.2 i (hsub hi)
    exact ⟨x, hx, hcommon (mem_iInter₂.mpr hall)⟩
  obtain ⟨μ₀, hμ₀⟩ := hV
  obtain ⟨anchor, _, hanchor⟩ := hit ⟨μ₀, hμ₀⟩
  let c : V := ⟨ComplexThickening.diracMap K.singleton_mem anchor, mem_iInter₂.mpr fun i hi =>
    dirac_mem_massCover (hℓ i) (mem_iInter₂.mp hanchor i hi)⟩
  obtain ⟨w, hwc, hw, hwb, hwS⟩ :=
    exists_openCutoff S (isOpen_biInter_finset fun i _ => (U i).isOpen)
  have hpos (μ : V) : 0 < μ.1.1.linearExt w := by
    obtain ⟨x, hx, hxS⟩ := hit μ
    have hxpos : 0 < μ.1.1.weights x :=
      lt_of_le_of_ne (μ.1.1.nonneg x) (Finsupp.mem_support_iff.mp hx).symm
    exact (mul_pos hxpos ((hwS x).2 hxS)).trans_le
      (Finset.single_le_sum (fun y _ => mul_nonneg (μ.1.1.nonneg y) (hw y)) hx)
  let t (μ : V) := μ.1.1.reweight w hw (hpos μ)
  have ht (μ : V) : (t μ).weights.support ⊆ μ.1.1.weights.support :=
    μ.1.1.support_reweight_subset _ _ _
  have htS (μ : V) {x : X} (hx : x ∈ (t μ).weights.support) : x ∈ S :=
    (hwS x).mp (FiniteProbability.pos_of_mem_support_reweight hx)
  let T (μ : V) : V := ⟨⟨t μ, K.isRelLowerSet_faces.mem_of_le μ.1.2 (ht μ)
    (t μ).support_nonempty⟩, mem_iInter₂.mpr fun i hi => by
      change ℓ i < lawMass (U i).carrier (t μ)
      rw [lawMass_eq_one fun x hx => mem_iInter₂.mp (htS μ hx) i hi]
      exact hℓ i⟩
  have hTc : Continuous T := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact FiniteProbability.continuous_reweight_of_uniformVariation
      (fun μ : V => μ.1.1) (continuous_subtype_val.comp continuous_subtype_val)
      hD zero_le_one (fun μ => hdiam _ μ.1.2)
      (fun _ => w) (fun _ => hw) (fun _ => hwb) (fun _ => hwc)
      (fun _ η hη => Filter.Eventually.of_forall fun _ _ => by simpa using hη.le) hpos
  have hfirst (μ : V) : μ.1.1.weights.support ∪ (T μ).1.1.weights.support ∈
      K := by
    change μ.1.1.weights.support ∪ (t μ).weights.support ∈ K
    rw [Finset.union_eq_left.mpr (ht μ)]
    exact μ.1.2
  have hsecond (μ : V) : (T μ).1.1.weights.support ∪ c.1.1.weights.support ∈
      K := by
    obtain ⟨i, hi⟩ := hτ
    apply (U i).face_of_subset _ ((t μ).support_nonempty.mono Finset.subset_union_left)
    have hsub (x : X) (hx : x ∈ (T μ).1.1.weights.support ∪ c.1.1.weights.support) :
        x ∈ (U i).carrier := by
      rcases Finset.mem_union.mp hx with hx | hx
      · exact mem_iInter₂.mp (htS μ hx) i hi
      · change x ∈ (FiniteProbability.dirac anchor).weights.support at hx
        rw [FiniteProbability.support_dirac, Finset.mem_singleton] at hx
        exact hx ▸ mem_iInter₂.mp hanchor i hi
    exact hsub
  constructor
  · let H₁ : (ContinuousMap.id V).Homotopy ⟨T, hTc⟩ :=
      ⟨⟨massMix id T hfirst, continuous_massMix continuous_id hTc hfirst⟩,
        massMix_zero id T hfirst, massMix_one id T hfirst⟩
    let H₂ : (⟨T, hTc⟩ : C(V, V)).Homotopy (ContinuousMap.const V c) :=
      ⟨⟨massMix T (fun _ => c) hsecond, continuous_massMix hTc continuous_const hsecond⟩,
        massMix_zero T (fun _ => c) hsecond, massMix_one T (fun _ => c) hsecond⟩
    exact (contractible_iff_id_nullhomotopic V).2 ⟨c, ⟨H₁.trans H₂⟩⟩
  -- On each closed simplex, both homotopies use only its vertices and the anchor.
  · let down (x : W) : V := ⟨f x, x.2⟩
    let up (μ : V) : W := ⟨weakPoint μ.1, by
      change ComplexThickening.toThickening K (weakPoint μ.1) ∈ V
      rw [toThickening_weakPoint]
      exact μ.2⟩
    have hup (x : W) : up (down x) = x :=
      Subtype.ext (weakPoint_toThickening x.1)
    have hweak {a b : V → V}
        (h : ∀ z, (a z).1.1.weights.support ∪ (b z).1.1.weights.support ∈ K)
        (hsub : ∀ x : W, (a (down x)).1.1.weights.support ∪ (b (down x)).1.1.weights.support ⊆
          x.1.1.support ∪ {anchor})
        (ha : ∀ i, Continuous fun x : W => (a (down x)).1.1.weights i)
        (hb : ∀ i, Continuous fun x : W => (b (down x)).1.1.weights i) :
        Continuous (fun p : unitInterval × W => up (massMix a b h (p.1, down p.2))) := by
      apply Continuous.subtype_mk
      refine (continuous_prod_subtype_iff_faceInclusion_of_isOpen (hVo.preimage f.continuous)).2
        fun σ => ?_
      let incl (x : faceInclusion K σ ⁻¹' W) : W := ⟨faceInclusion K σ x, x.2⟩
      have hc : Continuous incl := (continuous_faceInclusion K σ).restrictPreimage
      refine Nerve.continuous_realization_of_support_subset (σ.1 ∪ {anchor})
        (fun p => ?_) (fun i => ?_)
      · change (FiniteProbability.mix p.1 (a (down (incl p.2))).1.1
          (b (down (incl p.2))).1.1).weights.support ⊆ σ.1 ∪ {anchor}
        have hmix := FiniteProbability.support_mix_subset p.1 (a (down (incl p.2))).1.1
          (b (down (incl p.2))).1.1
        rw [← Finset.coe_union] at hmix
        refine (Finset.coe_subset.mp hmix).trans ((hsub (incl p.2)).trans ?_)
        apply Finset.union_subset_union _ subset_rfl
        change (faceInclusion K σ p.2.1).1.support ⊆ σ.1
        rw [faceInclusion_val]
        exact StandardSimplex.support_subset p.2.1
      · change Continuous (fun p : unitInterval × (faceInclusion K σ ⁻¹' W) =>
          (FiniteProbability.mix p.1 (a (down (incl p.2))).1.1 (b (down (incl p.2))).1.1).weights i)
        simp only [FiniteProbability.weights_mix, Finsupp.add_apply, Finsupp.smul_apply,
          smul_eq_mul]
        have ht' : Continuous fun p : unitInterval × (faceInclusion K σ ⁻¹' W) =>
            (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
        exact ((continuous_const.sub ht').mul ((ha i).comp (hc.comp continuous_snd))).add
          (ht'.mul ((hb i).comp (hc.comp continuous_snd)))
    have hid (i : X) : Continuous fun x : W => (down x).1.1.weights i :=
      (continuous_apply i).comp ((continuous_realization_coe K).comp continuous_subtype_val)
    have htrim (i : X) : Continuous fun x : W => (T (down x)).1.1.weights i := by
      change Continuous fun x : W => ((down x).1.1.reweight w hw (hpos (down x))).weights i
      simp only [FiniteProbability.weights_reweight]
      refine ((hid i).mul continuous_const).div
        ((FiniteProbability.continuous_linearExt hwc ⟨1, fun x => ?_⟩).comp
          (continuous_subtype_val.comp (f.continuous.comp continuous_subtype_val)))
        (fun x => (hpos (down x)).ne')
      simpa only [abs_of_nonneg (hw x)] using hwb x
    have hc₁ := hweak hfirst (fun x => (Finset.union_eq_left.mpr (ht (down x))).le.trans
      Finset.subset_union_left) hid htrim
    have hc₂ := hweak hsecond (fun x => by
      change (t (down x)).weights.support ∪ (FiniteProbability.dirac anchor).weights.support ⊆ _
      rw [FiniteProbability.support_dirac]
      exact Finset.union_subset_union (ht (down x)) subset_rfl) htrim (fun _ => continuous_const)
    let T' : C(W, W) := ⟨fun x => up (T (down x)), by
      have hc := hc₁.comp (continuous_const.prodMk continuous_id :
        Continuous (fun x : W => ((1 : unitInterval), x)))
      change Continuous (fun x : W => up (massMix id T hfirst (1, down x))) at hc
      simpa only [massMix_one] using hc⟩
    let H₁ : (ContinuousMap.id W).Homotopy T' :=
      ⟨⟨_, hc₁⟩, fun x => by
        change up (massMix id T hfirst (0, down x)) = x
        rw [massMix_zero]
        exact hup x,
        fun x => congrArg up (massMix_one id T hfirst (down x))⟩
    let H₂ : T'.Homotopy (ContinuousMap.const W (up c)) :=
      ⟨⟨_, hc₂⟩, fun x => congrArg up (massMix_zero T (fun _ => c) hsecond (down x)),
        fun x => congrArg up (massMix_one T (fun _ => c) hsecond (down x))⟩
    exact (contractible_iff_id_nullhomotopic W).2 ⟨up c, ⟨H₁.trans H₂⟩⟩

/-- The barycentric map from the weak realization is a weak homotopy equivalence
when all faces have uniformly bounded diameter and each lies in an open set
whose nonempty finite subsets are faces. -/
theorem toThickening_isWeakHomotopyEquivalence_of_open_face_cover
    (K : AbstractSimplicialComplex X) {D : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ σ : Finset X, σ ∈ K → ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ D)
    (hopen : ∀ σ : Finset X, σ ∈ K → ∃ U : Set X, IsOpen U ∧ (↑σ : Set X) ⊆ U ∧
      ∀ τ : Finset X, τ.Nonempty → (↑τ : Set X) ⊆ U → τ ∈ K) :
    (ComplexThickening.toThickening K).IsWeakHomotopyEquivalence := by
  let f : C(K.Realization, ComplexThickening K) := ComplexThickening.toThickening K
  have hsurj : Function.Surjective f := (ComplexThickening.ofRealization_bijective _).surjective
  refine ⟨fun y => ?_, fun n x => ?_⟩
  · obtain ⟨x, rfl⟩ := hsurj y
    exact ⟨x, Joined.refl _⟩
  · let m := 2 ^ n + 1
    have hne (i : OpenFaceSet K) : (massCover (massThreshold m) i).Nonempty := by
      obtain ⟨a, ha⟩ := i.nonempty
      exact ⟨_, dirac_mem_massCover (massThreshold_lt_one m) ha⟩
    have hcov (μ : ComplexThickening K) : ∃ i, μ ∈ massCover (massThreshold m) i := by
      obtain ⟨U, hU, hsub, hfaces⟩ := hopen _ μ.2
      let i : OpenFaceSet K := ⟨U, hU, μ.1.support_nonempty.to_set.mono hsub, hfaces⟩
      have hi : ∀ x ∈ μ.1.weights.support, x ∈ i.carrier := hsub
      exact ⟨i, by
        change massThreshold m < lawMass i.carrier μ.1
        rw [lawMass_eq_one hi]
        exact massThreshold_lt_one m⟩
    have hbudget (τ : Finset (OpenFaceSet K)) (hm : τ.card ≤ m) :
        ∑ _i ∈ τ, (1 - massThreshold m) ≤ 1 := by
      simp only [massThreshold, sub_sub_cancel]
      rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc', mul_one]
      exact (div_le_one (by positivity)).2 (by
        exact_mod_cast (show τ.card ≤ m + 1 by omega))
    have hgood (τ : Finset (OpenFaceSet K)) (hτ : τ.Nonempty) (hm : τ.card ≤ m)
        (hV : (CoverIntersection id (fun _ => massThreshold m) τ).Nonempty) :=
      contractible_massCover_intersections hD hdiam hτ (fun _ => massThreshold_lt_one m)
        ⟨τ, subset_rfl, hτ, subset_rfl, hbudget τ hm⟩ hV
    refine Nerve.bijective_homotopyGroupMap_of_levelN (hW := hne) (f := f)
      (isOpen_massCover (massThreshold m)) hcov hsurj (Fin n) (by simp [m])
      (fun τ hτ hm hne => (hgood τ hτ hm hne).1) ?_ x
    intro τ hτ hm hne
    have heq : (⋂ i ∈ τ, f ⁻¹' massCover (massThreshold m) i) = f ⁻¹' CoverIntersection id (fun _ => massThreshold m) τ := by
      ext y
      simp [CoverIntersection]
    change (⋂ i ∈ τ, f ⁻¹' massCover (massThreshold m) i).Nonempty at hne
    change ContractibleSpace ↥(⋂ i ∈ τ, f ⁻¹' massCover (massThreshold m) i)
    rw [heq] at hne ⊢
    obtain ⟨y, hy⟩ := hne
    exact (hgood τ hτ hm ⟨f y, hy⟩).2

private theorem exists_goodCover_thickening_of_mass_budget
    (K : AbstractSimplicialComplex X) {D : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ σ : Finset X, σ ∈ K → ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ D)
    {ι : Type u} (U : ι → Set X) (hopen : ∀ i, IsOpen (U i))
    (hne : ∀ i, (U i).Nonempty)
    (hface : ∀ i (τ : Finset X), τ.Nonempty → (↑τ : Set X) ⊆ U i → τ ∈ K)
    (hcover : ∀ σ : Finset X, σ ∈ K → ∃ i, (↑σ : Set X) ⊆ U i)
    (ℓ : ι → ℝ) (hlt : ∀ i, ℓ i < 1)
    (hbudget : ∀ (τ : Finset ι) (μ : ComplexThickening K), τ.Nonempty →
      (∀ i ∈ τ, ℓ i < lawMass (U i) μ.1) →
      ∃ τ' ⊆ τ, τ'.Nonempty ∧ (⋂ i ∈ τ', U i) ⊆ (⋂ i ∈ τ, U i) ∧
        ∑ i ∈ τ', (1 - ℓ i) ≤ 1) :
    ∃ V : ι → Set (ComplexThickening K),
      (∀ i, IsOpen (V i)) ∧ (∀ i, (V i).Nonempty) ∧ (⋃ i, V i = univ) ∧
        ∀ τ : Finset ι, τ.Nonempty → (⋂ i ∈ τ, V i).Nonempty →
          ContractibleSpace ↥(⋂ i ∈ τ, V i) := by
  let U' (i : ι) : OpenFaceSet K := ⟨U i, hopen i, hne i, hface i⟩
  let V (i : ι) := massCover (ℓ i) (U' i)
  refine ⟨V, fun i => isOpen_massCover _ _, fun i => ?_, ?_, fun τ hτ hV => ?_⟩
  · obtain ⟨x, hx⟩ := hne i
    exact ⟨_, dirac_mem_massCover (hlt i) hx⟩
  · refine Set.eq_univ_of_forall fun μ => mem_iUnion.mpr ?_
    obtain ⟨i, hi⟩ := hcover _ μ.2
    refine ⟨i, ?_⟩
    change ℓ i < lawMass (U i) μ.1
    rw [lawMass_eq_one hi]
    exact hlt i
  · obtain ⟨μ, hμ⟩ := hV
    have hb := hbudget τ μ hτ (fun i hi => mem_iInter₂.mp hμ i hi)
    exact (contractible_massCover_intersections (U := U') (ℓ := ℓ) hD hdiam hτ hlt
      hb ⟨μ, hμ⟩).1

/-- Open face sets give a good cover of the metric thickening when the mass deficits
have finite sums at most one. -/
theorem exists_goodCover_thickening_of_open_face_cover
    (K : AbstractSimplicialComplex X) {D : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ σ : Finset X, σ ∈ K → ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ D)
    {ι : Type u} (U : ι → Set X) (hopen : ∀ i, IsOpen (U i))
    (hne : ∀ i, (U i).Nonempty)
    (hface : ∀ i (τ : Finset X), τ.Nonempty → (↑τ : Set X) ⊆ U i → τ ∈ K)
    (hcover : ∀ σ : Finset X, σ ∈ K → ∃ i, (↑σ : Set X) ⊆ U i)
    (ℓ : ι → ℝ) (hlt : ∀ i, ℓ i < 1) (hbudget : ∀ τ : Finset ι, ∑ i ∈ τ, (1 - ℓ i) ≤ 1) :
    ∃ V : ι → Set (ComplexThickening K),
      (∀ i, IsOpen (V i)) ∧ (∀ i, (V i).Nonempty) ∧ (⋃ i, V i = univ) ∧
        ∀ τ : Finset ι, τ.Nonempty → (⋂ i ∈ τ, V i).Nonempty →
          ContractibleSpace ↥(⋂ i ∈ τ, V i) :=
  exists_goodCover_thickening_of_mass_budget K hD hdiam U hopen hne hface hcover ℓ hlt
    (fun τ _ hτ _ => ⟨τ, subset_rfl, hτ, subset_rfl, hbudget τ⟩)

/-- The mass deficit bound is only needed for families of open sets which all meet a
single face. -/
theorem exists_goodCover_thickening_of_jointly_met_open_faces
    (K : AbstractSimplicialComplex X) {D : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ σ : Finset X, σ ∈ K → ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ D)
    {ι : Type u} (U : ι → Set X) (hopen : ∀ i, IsOpen (U i))
    (hne : ∀ i, (U i).Nonempty)
    (hface : ∀ i (τ : Finset X), τ.Nonempty → (↑τ : Set X) ⊆ U i → τ ∈ K)
    (hcover : ∀ σ : Finset X, σ ∈ K → ∃ i, (↑σ : Set X) ⊆ U i)
    (ℓ : ι → ℝ) (hℓ : ∀ i, ℓ i ∈ Ico 0 1)
    (hbudget : ∀ (τ : Finset ι) (σ : Finset X), σ ∈ K →
      (∀ i ∈ τ, (↑σ ∩ U i).Nonempty) → ∑ i ∈ τ, (1 - ℓ i) ≤ 1) :
    ∃ V : ι → Set (ComplexThickening K),
      (∀ i, IsOpen (V i)) ∧ (∀ i, (V i).Nonempty) ∧ (⋃ i, V i = univ) ∧
        ∀ τ : Finset ι, τ.Nonempty → (⋂ i ∈ τ, V i).Nonempty →
          ContractibleSpace ↥(⋂ i ∈ τ, V i) := by
  refine exists_goodCover_thickening_of_mass_budget K hD hdiam U hopen hne hface hcover
    ℓ (fun i => (hℓ i).2) (fun τ μ hτ h =>
      ⟨τ, subset_rfl, hτ, subset_rfl, hbudget τ _ μ.2 fun i hi => ?_⟩)
  by_contra hn
  have hzero : lawMass (U i) μ.1 = 0 := by
    unfold lawMass FiniteProbability.linearExt Finsupp.sum
    refine Finset.sum_eq_zero fun x hx => ?_
    simp [Set.indicator_of_notMem (fun hxi => hn ⟨x, hx, hxi⟩)]
  exact ((hℓ i).1.trans_lt (h i hi)).ne' hzero

/-- A finite family of open face sets may use a smaller family with the same intersection to
bound its mass deficits. -/
theorem exists_goodCover_thickening_of_budgeted_subfamilies
    (K : AbstractSimplicialComplex X) {D : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ σ : Finset X, σ ∈ K → ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ D)
    {ι : Type u} (U : ι → Set X) (hopen : ∀ i, IsOpen (U i))
    (hne : ∀ i, (U i).Nonempty)
    (hface : ∀ i (τ : Finset X), τ.Nonempty → (↑τ : Set X) ⊆ U i → τ ∈ K)
    (hcover : ∀ σ : Finset X, σ ∈ K → ∃ i, (↑σ : Set X) ⊆ U i)
    (ℓ : ι → ℝ) (hlt : ∀ i, ℓ i < 1)
    (hbudget : ∀ τ : Finset ι, τ.Nonempty →
      ∃ τ' ⊆ τ, τ'.Nonempty ∧ (⋂ i ∈ τ', U i) ⊆ (⋂ i ∈ τ, U i) ∧
        ∑ i ∈ τ', (1 - ℓ i) ≤ 1) :
    ∃ V : ι → Set (ComplexThickening K),
      (∀ i, IsOpen (V i)) ∧ (∀ i, (V i).Nonempty) ∧ (⋃ i, V i = univ) ∧
        ∀ τ : Finset ι, τ.Nonempty → (⋂ i ∈ τ, V i).Nonempty →
          ContractibleSpace ↥(⋂ i ∈ τ, V i) :=
  exists_goodCover_thickening_of_mass_budget K hD hdiam U hopen hne hface hcover ℓ hlt
    (fun τ _ hτ _ => hbudget τ hτ)

private theorem homotopic_in_thickening_ball {K : AbstractSimplicialComplex X}
    {μ : ComplexThickening K} {r : ℝ} {Z : Type*} [TopologicalSpace Z]
    (a b : C(Z, ball μ r))
    (h : ∀ z, (a z).1.1.weights.support ∪ (b z).1.1.weights.support ∈ K) :
    a.Homotopic b := by
  let mixture (p : unitInterval × Z) := FiniteProbability.mix p.1 (a p.2).1.1 (b p.2).1.1
  have hface (p : unitInterval × Z) : (mixture p).weights.support ∈ K :=
    K.isRelLowerSet_faces.mem_of_le (h p.2) (Finset.coe_subset.mp (by
      simpa only [Finset.coe_union] using
        FiniteProbability.support_mix_subset p.1 (a p.2).1.1 (b p.2).1.1))
      (mixture p).support_nonempty
  have hball (p : unitInterval × Z) : (⟨mixture p, hface p⟩ : ComplexThickening K) ∈ ball μ r := by
    have he : FiniteProbability.mix p.1 μ.1 μ.1 = μ.1 := by
      apply FiniteProbability.ext
      ext x
      simp [FiniteProbability.weights_mix, smul_eq_mul]
      ring
    have hm := FiniteProbability.dist_mix_mix_le p.1 (a p.2).1.1 μ.1 (b p.2).1.1 μ.1
    rw [he] at hm
    have ha := mem_ball.mp (a p.2).2
    have hb := mem_ball.mp (b p.2).2
    change dist (a p.2).1.1 μ.1 < r at ha
    change dist (b p.2).1.1 μ.1 < r at hb
    have hp := p.1.2
    change dist (mixture p) μ.1 < r
    apply hm.trans_lt
    by_cases hp₁ : (p.1 : ℝ) = 1
    · simpa [hp₁] using hb
    · have hp' : (p.1 : ℝ) < 1 := lt_of_le_of_ne hp.2 hp₁
      nlinarith [mul_pos (sub_pos.mpr hp') (sub_pos.mpr ha),
        mul_nonneg hp.1 (sub_nonneg.mpr hb.le)]
  exact ⟨{
    toFun := fun p => ⟨⟨mixture p, hface p⟩, hball p⟩
    continuous_toFun := (ComplexThickening.continuous_mix_of_continuous continuous_fst
      (continuous_subtype_val.comp (a.continuous.comp continuous_snd))
      (continuous_subtype_val.comp (b.continuous.comp continuous_snd)) hface).subtype_mk _
    map_zero_left := fun z => Subtype.ext (Subtype.ext (FiniteProbability.mix_zero _ _))
    map_one_left := fun z => Subtype.ext (Subtype.ext (FiniteProbability.mix_one _ _)) }⟩

/-- A thickening is locally contractible when its faces have uniformly bounded diameter
and each is contained in an open set whose nonempty finite subsets are faces.
Every neighborhood contains a smaller neighborhood whose inclusion into it contracts. -/
theorem locallyContractibleSpace_thickening_of_open_face_cover
    (K : AbstractSimplicialComplex X) {D : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ σ : Finset X, σ ∈ K → ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ D)
    (hopen : ∀ σ : Finset X, σ ∈ K → ∃ U : Set X, IsOpen U ∧ (↑σ : Set X) ⊆ U ∧
      ∀ τ : Finset X, τ.Nonempty → (↑τ : Set X) ⊆ U → τ ∈ K) :
    LocallyContractibleSpace (ComplexThickening K) := by
  intro μ O hO
  obtain ⟨ε, hε, hsubO⟩ := Metric.mem_nhds_iff.mp hO
  let B := ball μ ε
  obtain ⟨U, hU, hA, hfaces⟩ := hopen _ μ.2
  let A : Set X := μ.1.weights.support
  have ha : IsClosed A := μ.1.weights.support.finite_toSet.isClosed
  have hd : Disjoint Uᶜ A := disjoint_left.mpr fun _ h h' => h (hA h')
  obtain ⟨w, hzero, hone, hw⟩ :=
    exists_continuous_zero_one_of_isClosed hU.isClosed_compl ha hd
  have hwb (x : X) : |w x| ≤ 1 := by rw [abs_of_nonneg (hw x).1]; exact (hw x).2
  have hpμ : μ.1.linearExt w = 1 := by
    simp only [FiniteProbability.linearExt, Finsupp.sum]
    calc
      _ = ∑ x ∈ μ.1.weights.support, μ.1.weights x := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [hone (show x ∈ A from hx)]
        exact mul_one _
      _ = 1 := μ.1.total
  let P : Set (ComplexThickening K) := {ν | 0 < ν.1.linearExt w}
  have hP : IsOpen P := isOpen_lt continuous_const
    ((FiniteProbability.continuous_linearExt w.continuous ⟨1, hwb⟩).comp continuous_subtype_val)
  let trimmed (ν : P) := ν.1.1.reweight w (fun x => (hw x).1) ν.2
  have htrim (ν : P) : (trimmed ν).weights.support ⊆ ν.1.1.weights.support :=
    ν.1.1.support_reweight_subset _ _ _
  let T : C(P, ComplexThickening K) := ⟨fun ν => ⟨trimmed ν,
    K.isRelLowerSet_faces.mem_of_le ν.1.2 (htrim ν) (trimmed ν).support_nonempty⟩, by
      apply Continuous.subtype_mk
      exact FiniteProbability.continuous_reweight_of_uniformVariation
        (fun ν : P => ν.1.1) (continuous_subtype_val.comp continuous_subtype_val)
        hD zero_le_one (fun ν => hdiam _ ν.1.2) (fun _ => w)
        (fun _ x => (hw x).1) (fun _ x => (hw x).2) (fun _ => w.continuous)
        (fun _ η hη => Filter.Eventually.of_forall fun _ _ => by simpa using hη.le)
        (fun ν => ν.2)⟩
  let μ' : P := ⟨μ, by change 0 < μ.1.linearExt w; rw [hpμ]; exact zero_lt_one⟩
  have hTμ : T μ' = μ := by
    apply Subtype.ext
    apply FiniteProbability.ext
    ext x
    change (trimmed μ').weights x = μ.1.weights x
    rw [FiniteProbability.weights_reweight]
    change μ.1.weights x * w x / μ.1.linearExt w = _
    rw [hpμ, div_one]
    by_cases hx : x ∈ μ.1.weights.support
    · rw [hone (show x ∈ A from hx)]
      exact mul_one _
    · rw [Finsupp.notMem_support_iff.mp hx, zero_mul]
  let W : Set P := Subtype.val ⁻¹' B ∩ T ⁻¹' B
  have hW : IsOpen W := (isOpen_ball.preimage continuous_subtype_val).inter
    (isOpen_ball.preimage T.continuous)
  let V : Set (ComplexThickening K) := Subtype.val '' W
  have hV : IsOpen V := hP.isOpenEmbedding_subtypeVal.isOpenMap _ hW
  have hμV : μ ∈ V := by
    refine ⟨μ', ⟨mem_ball_self hε, ?_⟩, rfl⟩
    change T μ' ∈ B
    rw [hTμ]
    exact mem_ball_self hε
  have hVB : V ⊆ B := by
    rintro _ ⟨ν, hν, rfl⟩
    exact hν.1
  let toP (ν : V) : P := ⟨ν.1, by
    obtain ⟨p, _, hp⟩ := ν.2
    exact hp ▸ p.2⟩
  have htoP : Continuous toP := continuous_subtype_val.subtype_mk _
  have htoW (ν : V) : toP ν ∈ W := by
    obtain ⟨p, hp, heq⟩ := ν.2
    have he : p = toP ν := Subtype.ext heq
    exact he ▸ hp
  let t : C(V, B) := ⟨fun ν => ⟨T (toP ν), (htoW ν).2⟩,
    (T.continuous.comp htoP).subtype_mk _⟩
  let base : B := ⟨μ, mem_ball_self hε⟩
  have h₁ : (ContinuousMap.inclusion hVB).Homotopic t :=
    homotopic_in_thickening_ball _ _ fun ν => by
      change ν.1.1.weights.support ∪ (trimmed (toP ν)).weights.support ∈ K
      rw [Finset.union_eq_left.mpr (htrim (toP ν))]
      exact ν.1.2
  have h₂ : t.Homotopic (ContinuousMap.const V base) := by
    apply homotopic_in_thickening_ball
    intro ν
    apply hfaces _ (μ.1.support_nonempty.mono Finset.subset_union_right)
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · by_contra hn
      have hpos := FiniteProbability.pos_of_mem_support_reweight
        (hw := fun y => (hw y).1) (hZ := (toP ν).2) hx
      exact hpos.ne' (hzero (show x ∈ Uᶜ from hn))
    · exact hA hx
  have hnull : (ContinuousMap.inclusion hVB).Nullhomotopic :=
    ⟨base, h₁.trans h₂⟩
  exact ⟨V, hVB.trans hsubO, hV.mem_nhds hμV,
    hnull.comp_right (ContinuousMap.inclusion hsubO)⟩

end MetricReconstruction
