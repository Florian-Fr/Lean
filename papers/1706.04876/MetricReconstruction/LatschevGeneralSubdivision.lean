module

public import MetricReconstruction.LatschevGeneralRealization

import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Homotopy

@[expose] public section

/-!
# The subdivision center homotopy for arbitrary vertex sets

A face with `n` vertices moves from its selected vertex to its center during
`[1 / (n + 1), 1 / n]`. Among nested faces, a strictly larger face has completed
its move before a smaller one begins. The homotopy is continuous on every
closed simplex cylinder because each cylinder uses only finitely many vertices.
-/

noncomputable section

open AbstractSimplicialComplex Filter Metric TopComb TopComb.Simplicial TauCeti.SetLike
open PreAbstractSimplicialComplex (SimplicialMap)
open scoped ContinuousMap

namespace MetricReconstruction

variable {Y : Type*} [MetricSpace Y] {r : ℝ}

private def switchWeight (n : ℕ) (t : unitInterval) : ℝ :=
  max 0 (min 1 ((n : ℝ) * (((n : ℝ) + 1) * (t : ℝ) - 1)))

private theorem switchWeight_nonneg (n : ℕ) (t : unitInterval) :
    0 ≤ switchWeight n t := le_max_left _ _

private theorem switchWeight_le_one (n : ℕ) (t : unitInterval) :
    switchWeight n t ≤ 1 := max_le (by norm_num) (min_le_left _ _)

private theorem continuous_switchWeight (n : ℕ) : Continuous (switchWeight n) :=
  continuous_const.max (continuous_const.min
    (continuous_const.mul ((continuous_const.mul continuous_subtype_val).sub continuous_const)))

private theorem switchWeight_zero (n : ℕ) : switchWeight n 0 = 0 := by
  change max 0 (min 1 ((n : ℝ) * (((n : ℝ) + 1) * 0 - 1))) = 0
  simp only [mul_zero, zero_sub, mul_neg, mul_one]
  exact max_eq_left ((min_le_right _ _).trans (neg_nonpos.mpr (Nat.cast_nonneg n)))

private theorem switchWeight_one {n : ℕ} (hn : 0 < n) : switchWeight n 1 = 1 := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  change max 0 (min 1 ((n : ℝ) * (((n : ℝ) + 1) * 1 - 1))) = 1
  simp only [mul_one, add_sub_cancel_right]
  rw [min_eq_left (by nlinarith), max_eq_right (by norm_num)]

private theorem switchWeight_larger {n m : ℕ} (h : n < m) {t : unitInterval}
    (ht : switchWeight n t ≠ 0) : switchWeight m t = 1 := by
  have ht' : 0 < switchWeight n t :=
    lt_of_le_of_ne (switchWeight_nonneg _ _) ht.symm
  have hpos : 0 < (n : ℝ) * (((n : ℝ) + 1) * (t : ℝ) - 1) := by
    have hmin : 0 < min 1 ((n : ℝ) * (((n : ℝ) + 1) * (t : ℝ) - 1)) :=
      (lt_max_iff.mp ht').resolve_left (lt_irrefl 0)
    exact hmin.trans_le (min_le_right _ _)
  have hn : 1 < ((n : ℝ) + 1) * (t : ℝ) :=
    sub_pos.mp (pos_of_mul_pos_right hpos (Nat.cast_nonneg _))
  have hnm : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h
  have hm := hn.trans_le (mul_le_mul_of_nonneg_right hnm t.2.1)
  have hmul : 0 < ((m : ℝ) + 1) * ((m : ℝ) * (t : ℝ) - 1) :=
    mul_pos (by positivity) (sub_pos.mpr hm)
  rw [switchWeight, min_eq_left (by linarith [show
    (m : ℝ) * (((m : ℝ) + 1) * (t : ℝ) - 1) - 1 =
      ((m : ℝ) + 1) * ((m : ℝ) * (t : ℝ) - 1) by ring]), max_eq_right (by norm_num)]

private def movingAtom (old center : Face (vietorisRipsLe Y r) → Y)
    (t : unitInterval) (σ : Face (vietorisRipsLe Y r)) (w : ℝ) : Y →₀ ℝ :=
  Finsupp.single (old σ) (w * (1 - switchWeight σ.val.card t)) +
    Finsupp.single (center σ) (w * switchWeight σ.val.card t)

private theorem movingAtom_support {old center : Face (vietorisRipsLe Y r) → Y}
    {t : unitInterval} {σ : Face (vietorisRipsLe Y r)} {w : ℝ} {y : Y}
    (hy : y ∈ (movingAtom old center t σ w).support) :
    (y = old σ ∧ switchWeight σ.val.card t ≠ 1) ∨
    (y = center σ ∧ switchWeight σ.val.card t ≠ 0) := by
  classical
  rcases Finset.mem_union.mp (Finsupp.support_add hy) with h | h
  · rw [Finsupp.mem_support_iff, Finsupp.single_apply] at h
    by_cases he : old σ = y
    · exact Or.inl ⟨he.symm, fun hs => h (by simp [he, hs])⟩
    · simp [he] at h
  · rw [Finsupp.mem_support_iff, Finsupp.single_apply] at h
    by_cases he : center σ = y
    · exact Or.inr ⟨he.symm, fun hs => h (by simp [he, hs])⟩
    · simp [he] at h

private theorem dist_movingAtom_le_of_nested
    {old center : Face (vietorisRipsLe Y r) → Y} (hold : ∀ σ, old σ ∈ σ.val)
    (hface : ∀ σ y, y ∈ σ.val → dist y (center σ) ≤ r)
    (hcenter : ∀ σ τ, σ.val ⊆ τ.val → dist (center σ) (center τ) ≤ r)
    {t : unitInterval} {σ τ : Face (vietorisRipsLe Y r)} (hστ : σ.val ⊆ τ.val)
    {w v : ℝ} {a b : Y} (ha : a ∈ (movingAtom old center t σ w).support)
    (hb : b ∈ (movingAtom old center t τ v).support) : dist a b ≤ r := by
  rcases movingAtom_support ha with ⟨rfl, _⟩ | ⟨rfl, ha'⟩ <;>
    rcases movingAtom_support hb with ⟨rfl, hb'⟩ | ⟨rfl, _⟩
  · exact τ.property.2 _ (hστ (hold σ)) _ (hold τ)
  · exact hface τ _ (hστ (hold σ))
  · have hcard : τ.val.card ≤ σ.val.card := le_of_not_gt fun h =>
      hb' (switchWeight_larger h ha')
    have he : σ = τ := Subtype.ext (Finset.eq_of_subset_of_card_le hστ hcard)
    rw [he, dist_comm]
    exact hface τ _ (hold τ)
  · exact hcenter σ τ hστ

private def movingWeights (old center : Face (vietorisRipsLe Y r) → Y)
    (t : unitInterval) (x : Realization (ripsFaceSubdivision Y r)) : Y →₀ ℝ :=
  x.1.sum (movingAtom old center t)

private theorem movingWeights_support {old center : Face (vietorisRipsLe Y r) → Y}
    {t : unitInterval} {x : Realization (ripsFaceSubdivision Y r)} {y : Y}
    (hy : y ∈ (movingWeights old center t x).support) :
    ∃ σ ∈ x.1.support, y ∈ (movingAtom old center t σ (x.1 σ)).support := by
  classical
  exact Finset.mem_biUnion.mp (Finsupp.support_sum hy)

private theorem movingWeights_nonneg (old center : Face (vietorisRipsLe Y r) → Y)
    (t : unitInterval) (x : Realization (ripsFaceSubdivision Y r)) (y : Y) :
    0 ≤ movingWeights old center t x y := by
  classical
  rw [movingWeights, Finsupp.sum, Finsupp.finsetSum_apply]
  apply Finset.sum_nonneg
  intro σ _
  have hx := Realization.nonneg _ x σ
  simp only [movingAtom, Finsupp.add_apply, Finsupp.single_apply]
  exact add_nonneg
    (ite_nonneg (mul_nonneg hx (sub_nonneg.mpr (switchWeight_le_one _ _))) le_rfl)
    (ite_nonneg (mul_nonneg hx (switchWeight_nonneg _ _)) le_rfl)

private theorem movingWeights_sum (old center : Face (vietorisRipsLe Y r) → Y)
    (t : unitInterval) (x : Realization (ripsFaceSubdivision Y r)) :
    (movingWeights old center t x).sum (fun _ w => w) = 1 := by
  classical
  change (∑ σ ∈ x.1.support, movingAtom old center t σ (x.1 σ)).sum (fun _ w => w) = 1
  rw [Finsupp.sum_finsetSum _ _ _ (fun _ => rfl) (fun _ _ _ => rfl)]
  calc
    _ = x.1.sum (fun _ w => w) := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [movingAtom, Finsupp.sum_add_index (by simp) (by simp)]
      simp only [Finsupp.sum_single_index (h := fun _ w => w) rfl]
      ring
    _ = 1 := Realization.sum_eq_one _ x

private def movingPoint (hr : 0 ≤ r) (old center : Face (vietorisRipsLe Y r) → Y)
    (hold : ∀ σ, old σ ∈ σ.val)
    (hface : ∀ σ y, y ∈ σ.val → dist y (center σ) ≤ r)
    (hcenter : ∀ σ τ, σ.val ⊆ τ.val → dist (center σ) (center τ) ≤ r)
    (t : unitInterval) (x : Realization (ripsFaceSubdivision Y r)) :
    Realization (vietorisRipsLeComplex Y hr) := by
  classical
  let w := movingWeights old center t x
  have hs : w.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => by
    have hsum : w.sum (fun _ v => v) = 1 := movingWeights_sum old center t x
    rw [Finsupp.sum, h, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  refine ⟨w, mem_realization_iff.mpr ⟨w.support, ⟨hs, ?_⟩, ?_⟩⟩
  · intro a ha b hb
    obtain ⟨σ, hσ, ha'⟩ := movingWeights_support ha
    obtain ⟨τ, hτ, hb'⟩ := movingWeights_support hb
    rcases TauCeti.PreAbstractSimplicialComplex.subset_or_subset_of_mem_barycentricSubdivision
      (support_mem (ripsFaceSubdivision Y r) x) hσ hτ with h | h
    · exact dist_movingAtom_le_of_nested hold hface hcenter h ha' hb'
    · rw [dist_comm]
      exact dist_movingAtom_le_of_nested hold hface hcenter h hb' ha'
  · rw [Finset.coe_image, mem_standardSimplex_iff]
    exact ⟨movingWeights_nonneg old center t x, movingWeights_sum old center t x,
      Finset.Subset.rfl⟩

private theorem continuous_movingPoint (hr : 0 ≤ r)
    (old center : Face (vietorisRipsLe Y r) → Y) (hold : ∀ σ, old σ ∈ σ.val)
    (hface : ∀ σ y, y ∈ σ.val → dist y (center σ) ≤ r)
    (hcenter : ∀ σ τ, σ.val ⊆ τ.val → dist (center σ) (center τ) ≤ r) :
    Continuous (fun p : unitInterval × Realization (ripsFaceSubdivision Y r) =>
      movingPoint hr old center hold hface hcenter p.1 p.2) := by
  classical
  let D := ripsFaceSubdivision Y r
  apply continuous_prod_iff_faceInclusion.mpr
  intro ρ
  have hsub (x : StandardSimplex ρ.1) : (faceInclusion D ρ x).1.support ⊆ ρ.1 :=
    faceInclusion_val D ρ x ▸ StandardSimplex.support_subset x
  refine continuous_realization_of_eventually_support_subset (fun y => ?_)
    (fun _ => ⟨ρ.1.image old ∪ ρ.1.image center, Eventually.of_forall fun p => ?_⟩)
  · have heq (p : unitInterval × StandardSimplex ρ.1) :
        movingWeights old center p.1 (faceInclusion D ρ p.2) y =
          ∑ σ ∈ ρ.1, movingAtom old center p.1 σ (p.2.1 σ) y := by
      rw [movingWeights, Finsupp.sum, Finsupp.finsetSum_apply, faceInclusion_val]
      apply Finset.sum_subset (StandardSimplex.support_subset p.2)
      intro σ _ hσ
      simp [movingAtom, Finsupp.notMem_support_iff.mp hσ]
    change Continuous (fun p : unitInterval × StandardSimplex ρ.1 =>
      movingWeights old center p.1 (faceInclusion D ρ p.2) y)
    simp_rw [heq]
    refine continuous_finsetSum _ fun σ _ => ?_
    have hcoord : Continuous (fun x : StandardSimplex ρ.1 => x.1 σ) :=
      (continuous_apply σ).comp continuous_induced_dom
    have hx := hcoord.comp
      (continuous_snd : Continuous (Prod.snd : unitInterval × StandardSimplex ρ.1 → _))
    have ht := (continuous_switchWeight σ.val.card).comp
      (continuous_fst : Continuous (Prod.fst : unitInterval × StandardSimplex ρ.1 → _))
    simp only [movingAtom, Finsupp.add_apply, Finsupp.single_apply]
    apply Continuous.add <;> split
    · exact hx.mul (continuous_const.sub ht)
    · exact continuous_const
    · exact hx.mul ht
    · exact continuous_const
  · intro y hy
    obtain ⟨σ, hσ, hy'⟩ := movingWeights_support hy
    rcases movingAtom_support hy' with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hsub p.2 hσ))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hsub p.2 hσ))

/-- For arbitrary metric vertex spaces, the subdivision center map is homotopic
in the weak realization to the canonical subdivision homeomorphism. -/
theorem ripsSubdivision_centerMap_homotopic_realization [DecidableEq Y] (hr : 0 ≤ r)
    (f : SimplicialMap (ripsFaceSubdivision Y r).toPreAbstractSimplicialComplex
      (vietorisRipsLe Y r))
    (hface : ∀ σ y, y ∈ σ.val → dist y (f σ) ≤ r)
    (hcenter : ∀ σ τ, σ.val ⊆ τ.val → dist (f σ) (f τ) ≤ r) :
    let K := vietorisRipsLeComplex Y hr
    let B := barycentricSubdivisionRealizationHomeomorph K
    (f.realizationMap (L := K)).Homotopic ⟨B, B.continuous⟩ := by
  dsimp only
  classical
  let K := vietorisRipsLeComplex Y hr
  let D := ripsFaceSubdivision Y r
  let f' : SimplicialMap D.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex := f
  have hchoose (σ : Face (vietorisRipsLe Y r)) : ∃ y, y ∈ σ.val := σ.property.1
  choose old hold using hchoose
  let g : SimplicialMap D.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex :=
    { toFun := old
      map_face' := fun ρ hρ => by
        refine ⟨(D.isRelLowerSet_faces.prop_of_mem hρ).image _, ?_⟩
        intro a ha b hb
        obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hb
        rcases TauCeti.PreAbstractSimplicialComplex.subset_or_subset_of_mem_barycentricSubdivision
          hρ hσ hτ with h | h
        · exact τ.property.2 _ (h (hold σ)) _ (hold τ)
        · exact σ.property.2 _ (hold σ) _ (h (hold τ)) }
  have hfg : g.realizationMap.Homotopic f'.realizationMap := by
    refine ⟨{
      toFun := fun p => movingPoint hr old f hold hface hcenter p.1 p.2
      continuous_toFun := continuous_movingPoint hr old f hold hface hcenter
      map_zero_left := fun x => ?_
      map_one_left := fun x => ?_ }⟩
    · apply Subtype.ext
      change movingWeights old f 0 x = (g.realizationMap x).1
      rw [SimplicialMap.realizationMap_val]
      exact Finset.sum_congr rfl fun σ _ => by
        change movingAtom old f 0 σ (x.1 σ) = Finsupp.single (old σ) (x.1 σ)
        simp [movingAtom, switchWeight_zero]
    · apply Subtype.ext
      change movingWeights old f 1 x = (f'.realizationMap x).1
      rw [SimplicialMap.realizationMap_val]
      exact Finset.sum_congr rfl fun σ _ => by
        change movingAtom old f 1 σ (x.1 σ) = Finsupp.single (f σ) (x.1 σ)
        simp [movingAtom, switchWeight_one (Finset.card_pos.mpr σ.property.1)]
  refine hfg.symm.trans (realization_homotopic_of_common_face _ _ fun x => ?_)
  obtain ⟨σ, _, hσ, hB⟩ := exists_greatest_support_ripsSubdivision hr x
  refine ⟨σ.val, σ.property, ?_, ?_⟩
  · rw [TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap]
    intro y hy
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hy
    exact hσ τ hτ (hold τ)
  · exact hB.le

end MetricReconstruction
