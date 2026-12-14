module

public import TopComb.Nerve.HomotopyNerveMap
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Compact
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Restriction
public import TauCeti.AlgebraicTopology.Homotopy.Relative.Skeleton
public import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
public import Mathlib.Topology.UrysohnsLemma
public import TauCeti.Topology.PiCurry

/-!
# Homotopy groups through a level of the nerve

Let `W : ι → Set Y` be an open cover of a topological space by nonempty sets, and suppose that
every nonempty intersection of at most `n` members of `W` is contractible. This file shows that the
homotopy groups `π_k(Y)` with `2 ^ k + 1 ≤ n` are computed by Hatcher's homotopy colimit
`ΔY ⊆ Y × |N(W)|` cut down to the points whose barycentric support has at most `2 ^ k + 1`
vertices, and deduces a comparison theorem for a surjective map `f : Y' → Y` and the pulled-back
cover `f⁻¹ ∘ W`:

* `TopComb.Nerve.bijective_homotopyGroupMap_of_levelN`: if both covers satisfy the hypothesis with
  `2 ^ card N + 1 ≤ n`, then `f` induces a bijection `π_N(Y', y') → π_N(Y, f y')` at every point.

No global good-cover hypothesis is needed: only intersections of at most `n` members enter.

## Method

A generalized loop `γ : I^N → Y` lifts to `ΔY` by a partition subordinate to `γ⁻¹ ∘ W` that is
built from a grid of cubes; such a partition has at most `2 ^ card N` nonzero members at every
point. One more member, equal to one near the boundary of the cube, makes the lift equal to the
base point there. The same construction applied to a homotopy rel boundary, followed by straight
lines in `|N(W)|`, gives injectivity, using that a skeleton of `|N(W)|` carries the low homotopy
groups (`TauCeti.injective_homotopyGroupMap_skeletonLT`). The cut-down homotopy colimit is
homotopy equivalent to a skeleton of `|N(W)|` by `TopComb.Nerve.exists_homotopyEquiv_stage`.
-/

@[expose] public section

noncomputable section

open Set Topology AbstractSimplicialComplex TauCeti.SetLike
open scoped ContinuousMap unitInterval Topology.Homotopy

universe u

namespace TopComb.Nerve

/-! ### 1. Points of realizations and of the homotopy colimit -/

section Points

variable {ι : Type*}

/-- A point of a realization, from barycentric coordinates supported on a face. -/
def realizationMk {K : AbstractSimplicialComplex ι} (x : ι →₀ ℝ) (τ : Finset ι) (hτ : τ ∈ K)
    (h0 : ∀ i, 0 ≤ x i) (h1 : x.sum (fun _ r ↦ r) = 1) (hs : x.support ⊆ τ) :
    K.Realization :=
  ⟨x, mem_realization_iff.2 ⟨τ, hτ, by
    simpa only [Finset.coe_image] using (mem_standardSimplex_iff (ι := ι)).2
      ⟨h0, h1, hs⟩⟩⟩

@[simp]
theorem realizationMk_val {K : AbstractSimplicialComplex ι} (x : ι →₀ ℝ) (τ : Finset ι)
    (hτ : τ ∈ K) (h0 : ∀ i, 0 ≤ x i) (h1 : x.sum (fun _ r ↦ r) = 1) (hs : x.support ⊆ τ) :
    (realizationMk x τ hτ h0 h1 hs).1 = x := rfl

/-- A map into a realization is continuous when its barycentric coordinates are continuous and
all its values are supported on one finite set of vertices. -/
theorem continuous_realization_of_support_subset {Z : Type*} [TopologicalSpace Z]
    {K : AbstractSimplicialComplex ι} {F : Z → K.Realization} (S : Finset ι)
    (hS : ∀ z, (F z).1.support ⊆ S) (hF : ∀ i, Continuous fun z ↦ (F z).1 i) :
    Continuous F := by
  let C : Set K.Realization := {x | (x.1.support : Set ι) ⊆ (S : Set ι)}
  have hC : IsCompact C := K.isCompact_setOf_support_subset (S : Set ι) S.finite_toSet
  let F' : Z → C := fun z ↦ ⟨F z, by
    simp only [C, Set.mem_ofPred_eq, Finset.coe_subset]
    exact hS z⟩
  have hF' : Continuous F' :=
    (K.isClosedEmbedding_realization_coe_restrict hC).continuous_iff.2 (continuous_pi hF)
  exact continuous_subtype_val.comp hF'

/-- The straight line between two points of a realization whose supports span a face. -/
def realizationLine [DecidableEq ι] {K : AbstractSimplicialComplex ι} (s : I) (x y : K.Realization)
    (h : x.1.support ∪ y.1.support ∈ K) : K.Realization :=
  realizationMk ((1 - (s : ℝ)) • x.1 + (s : ℝ) • y.1) _ h
    (fun i ↦ by
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h0x : 0 ≤ x.1 i := Realization.nonneg K x i
      have h0y : 0 ≤ y.1 i := Realization.nonneg K y i
      have := s.2.1; have := s.2.2
      nlinarith)
    (by
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_smul_index' (fun _ ↦ rfl), Finsupp.sum_smul_index' (fun _ ↦ rfl)]
      simp only [smul_eq_mul]
      rw [← Finsupp.mul_sum, ← Finsupp.mul_sum, Realization.sum_eq_one K x,
        Realization.sum_eq_one K y]
      ring)
    (by
      intro i hi
      rw [Finsupp.mem_support_iff] at hi
      rw [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.mem_support_iff]
      by_contra hc
      push Not at hc
      simp [hc.1, hc.2] at hi)

@[simp]
theorem realizationLine_apply [DecidableEq ι] {K : AbstractSimplicialComplex ι} (s : I)
    (x y : K.Realization) (h : x.1.support ∪ y.1.support ∈ K) (i : ι) :
    (realizationLine s x y h).1 i = (1 - (s : ℝ)) * x.1 i + (s : ℝ) * y.1 i := by
  simp [realizationLine]

theorem support_realizationLine_subset [DecidableEq ι] {K : AbstractSimplicialComplex ι} (s : I)
    (x y : K.Realization) (h : x.1.support ∪ y.1.support ∈ K) :
    (realizationLine s x y h).1.support ⊆ x.1.support ∪ y.1.support := by
  intro i hi
  rw [Finsupp.mem_support_iff, realizationLine_apply] at hi
  rw [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.mem_support_iff]
  by_contra hc
  push Not at hc
  simp [hc.1, hc.2] at hi

theorem realizationLine_zero [DecidableEq ι] {K : AbstractSimplicialComplex ι}
    (x y : K.Realization) (h : x.1.support ∪ y.1.support ∈ K) :
    realizationLine 0 x y h = x :=
  Subtype.ext (Finsupp.ext fun i ↦ by simp)

theorem realizationLine_one [DecidableEq ι] {K : AbstractSimplicialComplex ι}
    (x y : K.Realization) (h : x.1.support ∪ y.1.support ∈ K) :
    realizationLine 1 x y h = y :=
  Subtype.ext (Finsupp.ext fun i ↦ by simp)

theorem realizationLine_self [DecidableEq ι] {K : AbstractSimplicialComplex ι} (s : I)
    (x : K.Realization) (h : x.1.support ∪ x.1.support ∈ K) :
    realizationLine s x x h = x :=
  Subtype.ext (Finsupp.ext fun i ↦ by simp; ring)

/-- **Straight-line homotopies in a realization.** Two maps from a compact space into a
realization whose supports span a face at every point are homotopic, relative to the set where
they agree. -/
def lineHomotopy [DecidableEq ι] {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {K : AbstractSimplicialComplex ι} (F G : C(X, K.Realization))
    (hFG : ∀ x, (F x).1.support ∪ (G x).1.support ∈ K) (S : Set X)
    (hS : ∀ x ∈ S, F x = G x) : ContinuousMap.HomotopyRel F G S where
  toFun p := realizationLine p.1 (F p.2) (G p.2) (hFG p.2)
  continuous_toFun := by
    have hcF : IsCompact (Set.range F) := isCompact_range F.continuous
    have hcG : IsCompact (Set.range G) := isCompact_range G.continuous
    obtain ⟨S₁, hS₁⟩ := K.exists_finset_support_subset_of_isCompact hcF
    obtain ⟨S₂, hS₂⟩ := K.exists_finset_support_subset_of_isCompact hcG
    refine continuous_realization_of_support_subset (S₁ ∪ S₂) (fun p ↦ ?_) fun i ↦ ?_
    · exact (support_realizationLine_subset _ _ _ _).trans
        (Finset.union_subset_union (hS₁ _ ⟨p.2, rfl⟩) (hS₂ _ ⟨p.2, rfl⟩))
    · simp only [realizationLine_apply]
      have hF : Continuous fun x ↦ (F x).1 i :=
        (continuous_apply i).comp ((continuous_realization_coe K).comp F.continuous)
      have hG : Continuous fun x ↦ (G x).1 i :=
        (continuous_apply i).comp ((continuous_realization_coe K).comp G.continuous)
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (hF.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).mul (hG.comp continuous_snd))
  map_zero_left x := realizationLine_zero _ _ _
  map_one_left x := realizationLine_one _ _ _
  prop' t x hx := by
    change realizationLine t (F x) (G x) (hFG x) = F x
    refine Subtype.ext (Finsupp.ext fun i ↦ ?_)
    rw [realizationLine_apply, ← hS x hx]
    ring

end Points

/-! ### 2. Continuity into the homotopy colimit -/

section Colimit

variable {Y : Type*} [TopologicalSpace Y] {ι : Type*} {W : ι → Set Y} {hW : ∀ i, (W i).Nonempty}

private def stdSimplexMk {τ : Finset ι} (v : ι →₀ ℝ)
    (h0 : ∀ i, 0 ≤ v i) (h1 : v.sum (fun _ r ↦ r) = 1) (hs : v.support ⊆ τ) :
    StandardSimplex τ :=
  ⟨v, by simpa only [Finset.coe_image] using (mem_standardSimplex_iff (ι := ι)).2 ⟨h0, h1, hs⟩⟩

omit [TopologicalSpace Y] in
theorem nonempty_support_coord (z : NerveHomotopyColimit W hW) : z.coord.1.support.Nonempty :=
  (mem_nerve_iff.1 (support_mem _ z.coord)).1

/-- A map into Hatcher's homotopy colimit is continuous when its point and its barycentric
coordinates are continuous and, near every point of the domain, all supports lie in one finite set
of indices `τ` whose members all contain the point. -/
theorem continuous_nerveHomotopyColimit {Z : Type*} [TopologicalSpace Z]
    {F : Z → NerveHomotopyColimit W hW} (hp : Continuous fun z ↦ (F z).point)
    (hc : ∀ i, Continuous fun z ↦ (F z).coord.1 i)
    (hloc : ∀ z₀, ∃ τ : Finset ι, ∀ᶠ z in 𝓝 z₀,
      (F z).coord.1.support ⊆ τ ∧ ∀ i ∈ τ, (F z).point ∈ W i) :
    Continuous F := by
  rw [continuous_iff_continuousAt]
  intro z₀
  obtain ⟨τ, hτ⟩ := hloc z₀
  obtain ⟨V, hVsub, hVo, hz₀⟩ := mem_nhds_iff.1 hτ
  have hface : τ ∈ nerve W hW := mem_nerve_iff.2
    ⟨(nonempty_support_coord (F z₀)).mono (hVsub hz₀).1,
      ⟨(F z₀).point, Set.mem_iInter₂.2 (hVsub hz₀).2⟩⟩
  let τF : Face (nerve W hW) := ⟨τ, hface⟩
  let g : V → ↥(⋂ i ∈ τF.1, W i) × StandardSimplex τF.1 := fun z ↦
    (⟨(F z).point, Set.mem_iInter₂.2 (hVsub z.2).2⟩,
      stdSimplexMk (F z).coord.1 (Realization.nonneg _ (F z).coord)
        (Realization.sum_eq_one _ (F z).coord) (hVsub z.2).1)
  have hg : Continuous g :=
    ((hp.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_induced_rng.2 (continuous_pi fun i ↦ (hc i).comp continuous_subtype_val))
  have hcomp : ContinuousOn F V := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact ((NerveHomotopyColimit.continuous_faceMap W hW τF).comp hg).congr fun z ↦
      NerveHomotopyColimit.ext rfl (Subtype.ext (faceInclusion_val _ _ _))
  exact hcomp.continuousAt (hVo.mem_nhds hz₀)

end Colimit

/-! ### 3. Lifting maps to the homotopy colimit -/

section Lift

variable {Y : Type*} [TopologicalSpace Y] {ι : Type*} {W : ι → Set Y} {hW : ∀ i, (W i).Nonempty}
  {Z : Type*} [TopologicalSpace Z] {V : Type*} [Fintype V]

/-- The barycentric coordinates of a lift: the normalized sum of the family `raw`, the member
`v` placed at the index `idx v`. -/
def liftCoord [DecidableEq ι] (idx : V → ι) (raw : V → Z → ℝ) (z : Z) : ι →₀ ℝ :=
  ∑ v, Finsupp.single (idx v) (raw v z / ∑ w, raw w z)

omit [TopologicalSpace Z] in
theorem liftCoord_apply [DecidableEq ι] (idx : V → ι) (raw : V → Z → ℝ) (z : Z) (i : ι) :
    liftCoord idx raw z i = ∑ v, if idx v = i then raw v z / ∑ w, raw w z else 0 := by
  simp only [liftCoord, Finsupp.finsetSum_apply, Finsupp.single_apply]

omit [TopologicalSpace Z] in
theorem liftCoord_sum [DecidableEq ι] (idx : V → ι) (raw : V → Z → ℝ) {z : Z}
    (hpos : 0 < ∑ v, raw v z) : (liftCoord idx raw z).sum (fun _ r ↦ r) = 1 := by
  rw [liftCoord, ← Finsupp.sum_finsetSum_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  simp only [Finsupp.sum_single_index]
  rw [← Finset.sum_div, div_self hpos.ne']

omit [TopologicalSpace Z] in
theorem exists_ne_zero_of_mem_support_liftCoord [DecidableEq ι] (idx : V → ι)
    (raw : V → Z → ℝ) {z : Z} {i : ι} (hi : i ∈ (liftCoord idx raw z).support) :
    ∃ v, idx v = i ∧ raw v z ≠ 0 := by
  rw [Finsupp.mem_support_iff, liftCoord_apply] at hi
  obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  by_cases h : idx v = i
  · rw [ite_eq_left h] at hv
    exact ⟨v, h, fun h0 ↦ hv (by rw [h0, zero_div])⟩
  · exact absurd (ite_eq_right (h := _) h) hv

omit [TopologicalSpace Z] in
theorem liftCoord_eq_single [DecidableEq ι] (idx : V → ι) (raw : V → Z → ℝ) {z : Z}
    (hpos : 0 < ∑ v, raw v z) {i₀ : ι} (h : ∀ v, raw v z ≠ 0 → idx v = i₀) :
    liftCoord idx raw z = Finsupp.single i₀ 1 := by
  have : ∀ v, Finsupp.single (idx v) (raw v z / ∑ w, raw w z) =
      Finsupp.single i₀ (raw v z / ∑ w, raw w z) := by
    intro v
    by_cases hv : raw v z = 0
    · simp [hv]
    · rw [h v hv]
  rw [liftCoord, Finset.sum_congr rfl fun v _ ↦ this v, ← Finsupp.single_finsetSum,
    ← Finset.sum_div, div_self hpos.ne']

/-- **Lifting along a subordinate family.** A continuous map `γ : Z → Y` lifts to Hatcher's
homotopy colimit of an open cover `W` as soon as a finite family of continuous nonnegative
functions with positive sum has closed supports subordinate to `γ⁻¹ ∘ W` along an index map
`idx`. The lift has at most as many support vertices as there are nonzero members at the point,
and its coordinates are a single vertex `i₀` wherever all nonzero members are indexed by `i₀`. -/
theorem exists_lift (hWo : ∀ i, IsOpen (W i)) {γ : Z → Y} (hγ : Continuous γ) (idx : V → ι)
    (raw : V → Z → ℝ) (hraw : ∀ v, Continuous (raw v)) (h0 : ∀ v z, 0 ≤ raw v z)
    (hsub : ∀ v, tsupport (raw v) ⊆ γ ⁻¹' W (idx v)) (hpos : ∀ z, 0 < ∑ v, raw v z) :
    ∃ F : C(Z, NerveHomotopyColimit W hW), (∀ z, (F z).point = γ z) ∧
      (∀ z, (F z).coord.1.support.card ≤ (Finset.univ.filter fun v ↦ raw v z ≠ 0).card) ∧
      (∀ z i₀, (∀ v, raw v z ≠ 0 → idx v = i₀) → (F z).coord.1 = Finsupp.single i₀ 1) := by
  classical
  have hmem : ∀ z, ∀ i ∈ (liftCoord idx raw z).support, γ z ∈ W i := by
    intro z i hi
    obtain ⟨v, rfl, hv⟩ := exists_ne_zero_of_mem_support_liftCoord idx raw hi
    exact hsub v (subset_tsupport _ hv)
  have hnn : ∀ z i, 0 ≤ liftCoord idx raw z i := by
    intro z i
    rw [liftCoord_apply]
    refine Finset.sum_nonneg fun v _ ↦ ?_
    split_ifs
    · exact div_nonneg (h0 v z) (hpos z).le
    · exact le_rfl
  have hface : ∀ z, (liftCoord idx raw z).support ∈ nerve W hW := by
    intro z
    refine mem_nerve_iff.2 ⟨Finset.nonempty_iff_ne_empty.2 fun he ↦ ?_,
      ⟨γ z, Set.mem_iInter₂.2 (hmem z)⟩⟩
    have h1 := liftCoord_sum idx raw (hpos z)
    rw [Finsupp.support_eq_empty.1 he, Finsupp.sum_zero_index] at h1
    exact zero_ne_one h1
  let F : Z → NerveHomotopyColimit W hW := fun z ↦
    ⟨γ z, realizationMk (liftCoord idx raw z) _ (hface z) (hnn z) (liftCoord_sum idx raw (hpos z))
      subset_rfl, hmem z⟩
  have hF : Continuous F := by
    refine continuous_nerveHomotopyColimit hγ (fun i ↦ ?_) fun z₀ ↦ ?_
    · change Continuous fun z ↦ liftCoord idx raw z i
      simp only [liftCoord_apply]
      refine continuous_finsetSum _ fun v _ ↦ ?_
      split_ifs
      · exact (hraw v).div (continuous_finsetSum _ fun w _ ↦ hraw w) fun z ↦ (hpos z).ne'
      · exact continuous_const
    · refine ⟨(Finset.univ.filter fun v ↦ z₀ ∈ tsupport (raw v)).image idx, ?_⟩
      have hzero : ∀ᶠ z in 𝓝 z₀, ∀ v, z₀ ∉ tsupport (raw v) → raw v z = 0 := by
        refine Filter.eventually_all.2 fun v ↦ ?_
        by_cases hv : z₀ ∈ tsupport (raw v)
        · exact Filter.Eventually.of_forall fun _ h ↦ absurd hv h
        · filter_upwards [(isClosed_tsupport (raw v)).isOpen_compl.mem_nhds hv] with z hz _
          exact image_eq_zero_of_notMem_tsupport hz
      have hin : ∀ᶠ z in 𝓝 z₀, ∀ v, z₀ ∈ tsupport (raw v) → γ z ∈ W (idx v) := by
        refine Filter.eventually_all.2 fun v ↦ ?_
        by_cases hv : z₀ ∈ tsupport (raw v)
        · filter_upwards [hγ.continuousAt.preimage_mem_nhds ((hWo (idx v)).mem_nhds (hsub v hv))]
            with z hz _
          exact hz
        · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hv
      filter_upwards [hzero, hin] with z hz hzin
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · obtain ⟨v, rfl, hv⟩ := exists_ne_zero_of_mem_support_liftCoord idx raw hi
        refine Finset.mem_image.2 ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        by_contra hc
        exact hv (hz v hc)
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hi
        exact hzin v (Finset.mem_filter.1 hv).2
  refine ⟨⟨F, hF⟩, fun z ↦ rfl, fun z ↦ ?_, fun z i₀ h ↦ liftCoord_eq_single idx raw (hpos z) h⟩
  change (liftCoord idx raw z).support.card ≤ _
  refine (Finset.card_le_card (t := (Finset.univ.filter fun v ↦ raw v z ≠ 0).image idx)
    fun i hi ↦ ?_).trans Finset.card_image_le
  obtain ⟨v, rfl, hv⟩ := exists_ne_zero_of_mem_support_liftCoord idx raw hi
  exact Finset.mem_image.2 ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩, rfl⟩

end Lift

/-! ### 4. Partitions of a cube with few overlaps -/

section Cube

/-- An open interval of length two contains at most two integers from `Fin n`. -/
theorem card_filter_abs_sub_lt_one_le_two (n : ℕ) (t : ℝ) :
    (Finset.univ.filter fun j : Fin n ↦ |t - ((j : ℕ) : ℝ)| < 1).card ≤ 2 := by
  classical
  calc _ ≤ ({⌊t⌋, ⌊t⌋ + 1} : Finset ℤ).card := by
        refine Finset.card_le_card_of_injOn (fun j : Fin n ↦ ((j : ℕ) : ℤ)) (fun j hj ↦ ?_)
          fun a _ b _ h ↦ Fin.ext (Nat.cast_injective (R := ℤ) h)
        have hj' : |t - ((j : ℕ) : ℝ)| < 1 := (Finset.mem_filter.1 hj).2
        rw [abs_lt] at hj'
        have h1 := Int.floor_le t
        have h2 := Int.lt_floor_add_one t
        have ha : ⌊t⌋ - 1 < ((j : ℕ) : ℤ) := by
          have : ((⌊t⌋ - 1 : ℤ) : ℝ) < (((j : ℕ) : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        have hb : ((j : ℕ) : ℤ) < ⌊t⌋ + 2 := by
          have : (((j : ℕ) : ℤ) : ℝ) < ((⌊t⌋ + 2 : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        omega
    _ ≤ 2 := Finset.card_le_two

/-- **Cube partitions.** For an open cover `O` of the cube `M → I`, there is a finite family of
continuous nonnegative functions with positive sum, each with closed support inside a member of
the cover, such that at most `2 ^ card M` of them are nonzero at any point. The functions are tents
of radius `1 / R` around the points of the grid `(1 / R) ℤ^M`. -/
theorem exists_cube_partition {M : Type*} [Fintype M] [DecidableEq M] {κ : Type*}
    (O : κ → Set (M → I))
    (hO : ∀ i, IsOpen (O i)) (hcov : ∀ x, ∃ i, x ∈ O i) :
    ∃ R : ℕ, ∃ idx : (M → Fin (R + 1)) → κ, ∃ raw : (M → Fin (R + 1)) → (M → I) → ℝ,
      (∀ v, Continuous (raw v)) ∧ (∀ v z, 0 ≤ raw v z) ∧ (∀ v, tsupport (raw v) ⊆ O (idx v)) ∧
      (∀ z, 0 < ∑ v, raw v z) ∧
      ∀ z, (Finset.univ.filter fun v ↦ raw v z ≠ 0).card ≤ 2 ^ Fintype.card M := by
  classical
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (s := Set.univ) isCompact_univ hO
    fun x _ ↦ Set.mem_iUnion.2 (hcov x)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  set R : ℕ := n + 1 with hR
  have hRpos : (0 : ℝ) < R := by rw [hR]; positivity
  have hRδ : 1 / (R : ℝ) < δ := by rw [hR]; push_cast; exact hn
  let c : (M → Fin (R + 1)) → (M → I) := fun v m ↦
    ⟨((v m : ℕ) : ℝ) / R, div_nonneg (Nat.cast_nonneg _) hRpos.le,
      (div_le_one hRpos).2 (by exact_mod_cast Nat.lt_succ_iff.1 (v m).2)⟩
  let idx : (M → Fin (R + 1)) → κ := fun v ↦ (hleb (c v) (Set.mem_univ _)).choose
  let raw : (M → Fin (R + 1)) → (M → I) → ℝ := fun v x ↦ max 0 (1 / R - dist x (c v))
  have hcoord : ∀ v x, dist x (c v) < 1 / R → ∀ m, |R * (x m : ℝ) - ((v m : ℕ) : ℝ)| < 1 := by
    intro v x h m
    have hm := lt_of_le_of_lt (dist_le_pi_dist x (c v) m) h
    rw [Subtype.dist_eq, Real.dist_eq] at hm
    have : R * (x m : ℝ) - ((v m : ℕ) : ℝ) = R * ((x m : ℝ) - ((v m : ℕ) : ℝ) / R) := by
      field_simp
    rw [this, abs_mul, abs_of_pos hRpos]
    calc (R : ℝ) * |(x m : ℝ) - ((v m : ℕ) : ℝ) / R| < R * (1 / R) :=
          mul_lt_mul_of_pos_left hm hRpos
      _ = 1 := by field_simp
  refine ⟨R, idx, raw, fun v ↦ ?_, fun v z ↦ le_max_left _ _, fun v ↦ ?_, fun z ↦ ?_,
    fun z ↦ ?_⟩
  · exact continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
  · refine (closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall).trans
      ((Metric.closedBall_subset_ball hRδ).trans (hleb (c v) (Set.mem_univ _)).choose_spec)
    rw [Function.mem_support] at hx
    rw [Metric.mem_closedBall]
    by_contra hc
    exact hx (max_eq_left (by linarith [not_le.1 hc]))
  · -- the grid point below `z` has a positive tent at `z`
    let v : M → Fin (R + 1) := fun m ↦
      ⟨min ⌊R * (z m : ℝ)⌋₊ R, Nat.lt_succ_of_le (min_le_right _ _)⟩
    have hv : dist z (c v) < 1 / R := by
      rw [dist_pi_lt_iff (by positivity)]
      intro m
      rw [Subtype.dist_eq, Real.dist_eq]
      have ht0 : 0 ≤ R * (z m : ℝ) := mul_nonneg hRpos.le (z m).2.1
      have ht1 : R * (z m : ℝ) ≤ R := by nlinarith [(z m).2.2]
      have hle : ((min ⌊R * (z m : ℝ)⌋₊ R : ℕ) : ℝ) ≤ R * (z m : ℝ) :=
        (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le ht0)
      have hlt : R * (z m : ℝ) < ((min ⌊R * (z m : ℝ)⌋₊ R : ℕ) : ℝ) + 1 := by
        rcases le_total ⌊R * (z m : ℝ)⌋₊ R with h | h
        · rw [min_eq_left h]
          exact Nat.lt_floor_add_one _
        · rw [min_eq_right h]
          linarith
      change |(z m : ℝ) - ((min ⌊R * (z m : ℝ)⌋₊ R : ℕ) : ℝ) / R| < 1 / R
      have key : (z m : ℝ) - ((min ⌊R * (z m : ℝ)⌋₊ R : ℕ) : ℝ) / R =
          (R * (z m : ℝ) - ((min ⌊R * (z m : ℝ)⌋₊ R : ℕ) : ℝ)) / R := by
        field_simp
      rw [key, abs_div, abs_of_pos hRpos, div_lt_div_iff_of_pos_right hRpos, abs_lt]
      constructor <;> linarith
    have hpos : 0 < raw v z := lt_max_of_lt_right (by linarith)
    exact hpos.trans_le (Finset.single_le_sum (f := fun w ↦ raw w z) (fun w _ ↦ le_max_left _ _)
      (Finset.mem_univ v))
  · calc _ ≤ (Fintype.piFinset fun m ↦
            Finset.univ.filter fun j : Fin (R + 1) ↦ |R * (z m : ℝ) - ((j : ℕ) : ℝ)| < 1).card := by
          refine Finset.card_le_card fun v hv ↦ ?_
          rw [Finset.mem_filter] at hv
          rw [Fintype.mem_piFinset]
          intro m
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hcoord v z ?_ m⟩
          by_contra hc
          exact hv.2 (max_eq_left (by linarith [not_lt.1 hc]))
      _ = ∏ m, (Finset.univ.filter fun j : Fin (R + 1) ↦
            |R * (z m : ℝ) - ((j : ℕ) : ℝ)| < 1).card := Fintype.card_piFinset _
      _ ≤ 2 ^ Fintype.card M := by
          rw [← Finset.card_univ]
          exact Finset.prod_le_pow_card _ _ _ fun m _ ↦ card_filter_abs_sub_lt_one_le_two _ _

end Cube

/-! ### 5. Lifting cubes relative to a closed set -/

section CubeLift

variable {Y : Type*} [TopologicalSpace Y] {ι : Type*} {W : ι → Set Y} {hW : ∀ i, (W i).Nonempty}

/-- **Lifting cubes.** A map from a cube to `Y` lifts to Hatcher's homotopy colimit of an open
cover with barycentric supports of at most `2 ^ card M + 1` vertices. On a closed set that the map
sends to a point `y ∈ W i₀`, the lift has the single coordinate `i₀`. -/
theorem exists_lift_cube (hWo : ∀ i, IsOpen (W i)) (hcov : ∀ y, ∃ i, y ∈ W i)
    {M : Type*} [Fintype M] [DecidableEq M] (γ : C(M → I, Y)) {B : Set (M → I)}
    (hB : IsClosed B) {i₀ : ι} {y : Y} (hy : y ∈ W i₀) (hγB : ∀ z ∈ B, γ z = y) :
    ∃ F : C(M → I, NerveHomotopyColimit W hW), (∀ z, (F z).point = γ z) ∧
      (∀ z, (F z).coord.1.support.card ≤ 2 ^ Fintype.card M + 1) ∧
      ∀ z ∈ B, (F z).coord.1 = Finsupp.single i₀ 1 := by
  classical
  obtain ⟨R, idx, raw, hcont, h0, hsub, hpos, hcard⟩ :=
    exists_cube_partition (fun i ↦ γ ⁻¹' W i) (fun i ↦ (hWo i).preimage γ.continuous)
      fun z ↦ hcov (γ z)
  have hBsub : B ⊆ γ ⁻¹' W i₀ := fun z hz ↦ by
    rw [Set.mem_preimage, hγB z hz]
    exact hy
  obtain ⟨u, huo, hBu, hu⟩ :=
    normal_exists_closure_subset hB ((hWo i₀).preimage γ.continuous) hBsub
  obtain ⟨ρ, hρ0, hρ1, hρI⟩ := exists_continuous_zero_one_of_isClosed huo.isClosed_compl hB
    (Set.disjoint_compl_left_iff_subset.2 hBu)
  have hρsub : tsupport ρ ⊆ γ ⁻¹' W i₀ := by
    refine (closure_mono fun z hz ↦ ?_).trans hu
    by_contra hc
    exact hz (hρ0 hc)
  let idx' : Option (M → Fin (R + 1)) → ι := fun o ↦ o.elim i₀ idx
  let raw' : Option (M → Fin (R + 1)) → (M → I) → ℝ :=
    fun o z ↦ o.elim (ρ z) fun v ↦ (1 - ρ z) * raw v z
  have hsum : ∀ z, ∑ o, raw' o z = ρ z + (1 - ρ z) * ∑ v, raw v z := by
    intro z
    rw [Fintype.sum_option, Finset.mul_sum]
    rfl
  obtain ⟨F, hFp, hFcard, hFsingle⟩ := exists_lift (hW := hW) hWo γ.continuous idx' raw'
    (fun o ↦ by
      cases o with
      | none => exact ρ.continuous
      | some v => exact (continuous_const.sub ρ.continuous).mul (hcont v))
    (fun o z ↦ by
      cases o with
      | none => exact (hρI z).1
      | some v => exact mul_nonneg (sub_nonneg.2 (hρI z).2) (h0 v z))
    (fun o ↦ by
      cases o with
      | none => exact hρsub
      | some v =>
        refine (closure_mono fun z hz ↦ ?_).trans (hsub v)
        rw [Function.mem_support] at hz ⊢
        exact right_ne_zero_of_mul hz)
    (fun z ↦ by
      rw [hsum]
      have := hpos z
      rcases (hρI z).2.lt_or_eq with h | h
      · have : 0 < (1 - ρ z) * ∑ v, raw v z := mul_pos (sub_pos.2 h) this
        linarith [(hρI z).1]
      · rw [h]
        norm_num)
  refine ⟨F, hFp, fun z ↦ (hFcard z).trans ?_, fun z hz ↦ hFsingle z i₀ fun o ho ↦ ?_⟩
  · calc (Finset.univ.filter fun o ↦ raw' o z ≠ 0).card
        ≤ (insert none ((Finset.univ.filter fun v ↦ raw v z ≠ 0).map
            Function.Embedding.some)).card := by
          refine Finset.card_le_card fun o ho ↦ ?_
          cases o with
          | none => exact Finset.mem_insert_self _ _
          | some v =>
            refine Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ ?_)
            refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h ↦ ?_⟩
            have := (Finset.mem_filter.1 ho).2
            exact this (by simp [raw', h])
      _ ≤ _ := (Finset.card_insert_le _ _).trans (by
          rw [Finset.card_map]
          exact Nat.add_le_add_right (hcard z) 1)
  · cases o with
    | none => rfl
    | some v =>
      exact absurd (by simp [raw', hρ1 hz]) ho

end CubeLift

/-! ### 6. Homotopy groups of a space read off a level of the nerve -/

section OneSpace

variable {Y : Type u} [TopologicalSpace Y] {ι : Type u} (W : ι → Set Y) (hW : ∀ i, (W i).Nonempty)

/-- The part of Hatcher's homotopy colimit whose barycentric supports have at most `m`
vertices. -/
abbrev Stage (m : ℕ) : Set (NerveHomotopyColimit W hW) := {z | z.coord.1.support.card ≤ m}

/-- The projection of a stage of the homotopy colimit to the space. -/
def stageProj (m : ℕ) : C(Stage W hW m, Y) :=
  (NerveHomotopyColimit.projSpace W hW).comp ⟨Subtype.val, continuous_subtype_val⟩

/-- The projection of a stage of the homotopy colimit to the realization of the nerve. -/
def stageCoord (m : ℕ) : C(Stage W hW m, (nerve W hW).Realization) :=
  (NerveHomotopyColimit.projRealization W hW).comp ⟨Subtype.val, continuous_subtype_val⟩

theorem stageProj_apply {m : ℕ} (z : Stage W hW m) : stageProj W hW m z = z.1.point := rfl

theorem stageCoord_apply {m : ℕ} (z : Stage W hW m) : stageCoord W hW m z = z.1.coord := rfl

omit [TopologicalSpace Y] in
theorem singleton_mem_nerve {y : Y} {i₀ : ι} (hy : y ∈ W i₀) : ({i₀} : Finset ι) ∈ nerve W hW :=
  mem_nerve_iff.2 ⟨Finset.singleton_nonempty _, ⟨y, by simpa using hy⟩⟩

/-- The vertex `i₀` of the realization of the nerve. -/
def nerveVertex {i₀ : ι} (h : ({i₀} : Finset ι) ∈ nerve W hW) : (nerve W hW).Realization :=
  realizationMk (Finsupp.single i₀ 1) {i₀} h
    (fun i ↦ by
      classical
      rw [Finsupp.single_apply]
      split_ifs <;> norm_num)
    (Finsupp.sum_single_index rfl) Finsupp.support_single_subset

/-- The base point `(y, i₀)` of the homotopy colimit, for `y ∈ W i₀`. -/
def basePoint {y : Y} {i₀ : ι} (hy : y ∈ W i₀) : NerveHomotopyColimit W hW :=
  ⟨y, nerveVertex W hW (singleton_mem_nerve W hW hy), fun i hi ↦ by
    have : i = i₀ := Finset.mem_singleton.1 (Finsupp.support_single_subset hi)
    exact this ▸ hy⟩

omit [TopologicalSpace Y] in
theorem basePoint_card {y : Y} {i₀ : ι} (hy : y ∈ W i₀) {m : ℕ} (hm : 1 ≤ m) :
    (basePoint W hW hy).coord.1.support.card ≤ m := by
  change (Finsupp.single i₀ (1 : ℝ)).support.card ≤ m
  rw [Finsupp.support_single _ one_ne_zero, Finset.card_singleton]
  exact hm

omit [TopologicalSpace Y] in
/-- Two points of the homotopy colimit over the same point of the space have barycentric supports
spanning a face of the nerve. -/
theorem union_support_mem_nerve [DecidableEq ι] (z w : NerveHomotopyColimit W hW)
    (h : z.point = w.point) : z.coord.1.support ∪ w.coord.1.support ∈ nerve W hW :=
  mem_nerve_iff.2 ⟨(nonempty_support_coord z).mono Finset.subset_union_left,
    ⟨z.point, Set.mem_iInter₂.2 fun i hi ↦ (Finset.mem_union.1 hi).elim (z.mem_of_mem_support i)
      fun hi ↦ h ▸ w.mem_of_mem_support i hi⟩⟩

variable {W hW}

/-- Two generalized loops in a stage whose projections to the space are homotopic rel boundary
have homotopic projections to the realization of the nerve. -/
theorem homotopicRel_stageCoord (hWo : ∀ i, IsOpen (W i)) (hcov : ∀ y, ∃ i, y ∈ W i)
    {N : Type*} [Fintype N] [DecidableEq N] {m : ℕ} {y : Y} {i₀ : ι} (hy : y ∈ W i₀)
    (hm : 1 ≤ m) (α β : Ω^ N (Stage W hW m) ⟨basePoint W hW hy, basePoint_card W hW hy hm⟩)
    (H : ContinuousMap.HomotopyRel ((stageProj W hW m).comp α.1) ((stageProj W hW m).comp β.1)
      (Cube.boundary N)) :
    ((stageCoord W hW m).comp α.1).HomotopicRel ((stageCoord W hW m).comp β.1)
      (Cube.boundary N) := by
  classical
  let e : (Option N → I) ≃ₜ I × (N → I) := TauCeti.piOptionEquivProdHomeomorph fun _ ↦ I
  let γ : C(Option N → I, Y) := (H.toContinuousMap).comp e
  let B : Set (Option N → I) := e ⁻¹' (Set.univ ×ˢ Cube.boundary N)
  have hB : IsClosed B := (isClosed_univ.prod Cube.isClosed_boundary).preimage e.continuous
  have hαb : ∀ x ∈ Cube.boundary N, α.1 x = ⟨basePoint W hW hy, basePoint_card W hW hy hm⟩ :=
    fun x hx ↦ GenLoop.boundary α x hx
  have hβb : ∀ x ∈ Cube.boundary N, β.1 x = ⟨basePoint W hW hy, basePoint_card W hW hy hm⟩ :=
    fun x hx ↦ GenLoop.boundary β x hx
  have hγB : ∀ z ∈ B, γ z = y := by
    intro z hz
    change H (e z) = y
    obtain ⟨-, hz2⟩ := hz
    rw [show e z = ((e z).1, (e z).2) from rfl, H.eq_fst _ hz2]
    change ((α.1 (e z).2).1).point = y
    rw [hαb _ hz2]
    rfl
  obtain ⟨F, hFp, -, hFB⟩ := exists_lift_cube (hW := hW) hWo hcov γ hB hy hγB
  let Ht : C(I × (N → I), NerveHomotopyColimit W hW) := F.comp (e.symm : C(_, _))
  have hHtp : ∀ q, (Ht q).point = H q := fun q ↦ by
    change (F (e.symm q)).point = H q
    rw [hFp]
    change H (e (e.symm q)) = H q
    rw [e.apply_symm_apply]
  have hHtB : ∀ t, ∀ x ∈ Cube.boundary N, (Ht (t, x)).coord = nerveVertex W hW
      (singleton_mem_nerve W hW hy) := fun t x hx ↦ Subtype.ext (hFB _ (by
    change e (e.symm (t, x)) ∈ Set.univ ×ˢ Cube.boundary N
    rw [e.apply_symm_apply]
    exact ⟨Set.mem_univ _, hx⟩))
  let coordMap : C(NerveHomotopyColimit W hW, (nerve W hW).Realization) :=
    NerveHomotopyColimit.projRealization W hW
  let G₀ : C(N → I, (nerve W hW).Realization) :=
    coordMap.comp (Ht.comp ⟨fun x ↦ (0, x), by fun_prop⟩)
  let G₁ : C(N → I, (nerve W hW).Realization) :=
    coordMap.comp (Ht.comp ⟨fun x ↦ (1, x), by fun_prop⟩)
  have h₁ : ContinuousMap.HomotopyRel ((stageCoord W hW m).comp α.1) G₀ (Cube.boundary N) :=
    lineHomotopy _ _ (fun x ↦ union_support_mem_nerve W hW (α.1 x).1 (Ht (0, x)) (by
        rw [hHtp, H.apply_zero]
        rfl)) _
      fun x hx ↦ by
        change (α.1 x).1.coord = (Ht (0, x)).coord
        rw [hHtB 0 x hx, hαb x hx]
        rfl
  have h₃ : ContinuousMap.HomotopyRel G₁ ((stageCoord W hW m).comp β.1) (Cube.boundary N) :=
    lineHomotopy _ _ (fun x ↦ union_support_mem_nerve W hW (Ht (1, x)) (β.1 x).1 (by
        rw [hHtp, H.apply_one]
        rfl)) _
      fun x hx ↦ by
        change (Ht (1, x)).coord = (β.1 x).1.coord
        rw [hHtB 1 x hx, hβb x hx]
        rfl
  let h₂ : ContinuousMap.HomotopyRel G₀ G₁ (Cube.boundary N) :=
    { toFun := fun q ↦ (Ht q).coord
      continuous_toFun := coordMap.continuous.comp Ht.continuous
      map_zero_left := fun x ↦ rfl
      map_one_left := fun x ↦ rfl
      prop' := fun t x hx ↦ by
        change (Ht (t, x)).coord = (Ht (0, x)).coord
        rw [hHtB t x hx, hHtB 0 x hx] }
  exact ⟨(h₁.trans h₂).trans h₃⟩

/-- The projection of a stage of the homotopy colimit to the realization of the nerve is bijective
on `π_N` when `card N + 2 ≤ m` and all intersections of at most `m` members are contractible. -/
theorem bijective_homotopyGroupMap_stageCoord
    (N : Type*) [Fintype N] {m : ℕ} (hm : Fintype.card N + 2 ≤ m)
    (hgood : ∀ τ : Finset ι, τ.Nonempty → τ.card ≤ m → (⋂ i ∈ τ, W i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ τ, W i)) (z : Stage W hW m) :
    Function.Bijective
      (HomotopyGroup.map (N := N) (stageCoord W hW m) (stageCoord_apply W hW z)) := by
  let : LinearOrder ι :=
    let : DecidableRel (WellOrderingRel (α := ι)) := Classical.decRel _
    linearOrderOfSTO WellOrderingRel
  let : CWComplex (Set.univ : Set (nerve W hW).Realization) := realizationCWComplex _
  obtain ⟨e, he⟩ := exists_homotopyEquiv_stage W hW m hgood le_rfl
  let A : Set (nerve W hW).Realization := {t | t.1.support.card ≤ m}
  have hA : (RelCWComplex.skeletonLT (Set.univ : Set (nerve W hW).Realization)
      ((m - 1 : ℕ) + 1) : Set (nerve W hW).Realization) = A := by
    rw [skeletonLT_realizationCWComplex]
    ext t
    have hm1 : m - 1 + 1 = m := by omega
    simp only [Set.mem_ofPred_eq, A]
    rw [← Nat.cast_one (R := ℕ∞), ← Nat.cast_add, hm1, Nat.cast_le]
  have hinj : Function.Bijective (HomotopyGroup.map (N := N) (x := e.toFun z)
      (ContinuousMap.inclusion (Set.subset_univ A)) rfl) :=
    ⟨TauCeti.injective_homotopyGroupMap_skeletonLT (N := N) (n := m - 1)
      (by rw [Nat.card_eq_fintype_card]; omega) hA (Set.subset_univ A) (e.toFun z),
      TauCeti.surjective_homotopyGroupMap_skeletonLT (N := N) (n := m - 1)
      (by rw [Nat.card_eq_fintype_card]; omega) hA (Set.subset_univ A) (e.toFun z)⟩
  have hhom := HomotopyGroup.map_bijective_of_homotopyEquiv (N := N) e z
  have hhomeo := HomotopyGroup.map_bijective_of_homotopyEquiv (N := N)
    (Homeomorph.Set.univ (nerve W hW).Realization).toHomotopyEquiv ⟨(e.toFun z : _), trivial⟩
  have hcomp : ((Homeomorph.Set.univ (nerve W hW).Realization).toHomotopyEquiv.toFun.comp
      (ContinuousMap.inclusion (Set.subset_univ A))).comp e.toFun = stageCoord W hW m := by
    exact ContinuousMap.ext fun z' ↦ he z'
  have := (hhomeo.comp hinj).comp hhom
  have heq : HomotopyGroup.map (N := N) (stageCoord W hW m) (he z).symm =
      (HomotopyGroup.map (Homeomorph.Set.univ (nerve W hW).Realization).toHomotopyEquiv.toFun
        rfl ∘ HomotopyGroup.map (ContinuousMap.inclusion (Set.subset_univ A)) rfl) ∘
        HomotopyGroup.map e.toFun (x := z) rfl := by
    funext c
    simp only [Function.comp_apply, HomotopyGroup.map_comp_apply]
    exact HomotopyGroup.map_congr hcomp.symm _ _ c
  have key : ∀ (y' : (nerve W hW).Realization) (hy' : stageCoord W hW m z = y'),
      Function.Bijective (HomotopyGroup.map (N := N) (stageCoord W hW m) hy') →
        Function.Bijective (HomotopyGroup.map (N := N) (stageCoord W hW m)
          (stageCoord_apply W hW z)) := by
    intro y' hy' h
    subst hy'
    exact h
  exact key _ (he z).symm (by rw [heq]; exact this)

/-- **Homotopy groups through a level of the nerve.** Let `W` be an open cover of `Y` by nonempty
sets whose nonempty intersections of at most `m` members are contractible, and let
`2 ^ card N + 1 ≤ m`. Then the projection to `Y` of the part of Hatcher's homotopy colimit with at
most `m` support vertices induces a bijection on `π_N` at every base point `(y, i₀)`. -/
theorem bijective_homotopyGroupMap_stageProj (hWo : ∀ i, IsOpen (W i))
    (hcov : ∀ y, ∃ i, y ∈ W i) (N : Type*) [Fintype N] [DecidableEq N] {m : ℕ}
    (hm : 2 ^ Fintype.card N + 1 ≤ m)
    (hgood : ∀ τ : Finset ι, τ.Nonempty → τ.card ≤ m → (⋂ i ∈ τ, W i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ τ, W i))
    {y : Y} {i₀ : ι} (hy : y ∈ W i₀) :
    Function.Bijective (HomotopyGroup.map (N := N) (stageProj W hW m)
      (x := ⟨basePoint W hW hy, basePoint_card W hW hy ((Nat.le_add_left 1 _).trans hm)⟩)
      (stageProj_apply W hW _)) := by
  have hm1 : 1 ≤ m := (Nat.le_add_left 1 _).trans hm
  have hk : Fintype.card N + 2 ≤ m := by
    have := Nat.lt_two_pow_self (n := Fintype.card N)
    omega
  constructor
  · intro c₁ c₂ h
    induction c₁ using Quotient.inductionOn with | h α => ?_
    induction c₂ using Quotient.inductionOn with | h β => ?_
    apply (bijective_homotopyGroupMap_stageCoord N hk hgood _).1
    rw [HomotopyGroup.map_mk, HomotopyGroup.map_mk] at h ⊢
    have H' : GenLoop.Homotopic (GenLoop.map (stageProj W hW m) (stageProj_apply W hW _) α)
        (GenLoop.map (stageProj W hW m) (stageProj_apply W hW _) β) := Quotient.exact h
    obtain ⟨H⟩ := H'
    rw [GenLoop.coe_map, GenLoop.coe_map] at H
    refine Quotient.sound ?_
    change GenLoop.Homotopic (GenLoop.map (stageCoord W hW m) (stageCoord_apply W hW _) α)
      (GenLoop.map (stageCoord W hW m) (stageCoord_apply W hW _) β)
    unfold GenLoop.Homotopic
    rw [GenLoop.coe_map, GenLoop.coe_map]
    exact homotopicRel_stageCoord hWo hcov hy hm1 α β H
  · intro c
    induction c using Quotient.inductionOn with | h γ => ?_
    obtain ⟨F, hFp, hFcard, hFB⟩ := exists_lift_cube (hW := hW) hWo hcov γ.1
      Cube.isClosed_boundary hy fun z hz ↦ GenLoop.boundary γ z hz
    let L : Ω^ N (Stage W hW m) ⟨basePoint W hW hy, basePoint_card W hW hy hm1⟩ :=
      ⟨⟨fun z ↦ ⟨F z, (hFcard z).trans hm⟩, F.continuous.subtype_mk _⟩, fun z hz ↦
        Subtype.ext (NerveHomotopyColimit.ext ((hFp z).trans (GenLoop.boundary γ z hz))
          (Subtype.ext (hFB z hz)))⟩
    refine ⟨⟦L⟧, ?_⟩
    rw [HomotopyGroup.map_mk]
    congr 1
    exact GenLoop.ext _ _ fun z ↦ by
      rw [GenLoop.map_apply]
      exact hFp z

/-- **Homotopy groups of a space and of the nerve of a cover.** Let `W` be an open cover of `Y` by
nonempty sets whose nonempty intersections of at most `m` members are contractible, and let
`2 ^ card N + 1 ≤ m`. Then `π_N(Y, y)` is in bijection with `π_N` of the realization of the nerve
at the vertex of any member containing `y`. -/
theorem nonempty_equiv_homotopyGroup_nerve (hWo : ∀ i, IsOpen (W i))
    (hcov : ∀ y, ∃ i, y ∈ W i) (N : Type*) [Fintype N] [DecidableEq N] {m : ℕ}
    (hm : 2 ^ Fintype.card N + 1 ≤ m)
    (hgood : ∀ τ : Finset ι, τ.Nonempty → τ.card ≤ m → (⋂ i ∈ τ, W i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ τ, W i))
    {y : Y} {i₀ : ι} (hy : y ∈ W i₀) :
    Nonempty (HomotopyGroup N Y y ≃
      HomotopyGroup N (nerve W hW).Realization (nerveVertex W hW (singleton_mem_nerve W hW hy))) :=
  have hk : Fintype.card N + 2 ≤ m := by
    have := Nat.lt_two_pow_self (n := Fintype.card N)
    omega
  ⟨(Equiv.ofBijective _ (bijective_homotopyGroupMap_stageProj hWo hcov N hm hgood hy)).symm.trans
    (Equiv.ofBijective _ (bijective_homotopyGroupMap_stageCoord N hk hgood
      ⟨basePoint W hW hy, basePoint_card W hW hy ((Nat.le_add_left 1 _).trans hm)⟩))⟩

/-- In positive dimensions, the bijection of `nonempty_equiv_homotopyGroup_nerve` can be chosen to
be a group isomorphism. -/
theorem nonempty_mulEquiv_homotopyGroup_nerve (hWo : ∀ i, IsOpen (W i))
    (hcov : ∀ y, ∃ i, y ∈ W i) (N : Type*) [Fintype N] [DecidableEq N] [Nonempty N] {m : ℕ}
    (hm : 2 ^ Fintype.card N + 1 ≤ m)
    (hgood : ∀ τ : Finset ι, τ.Nonempty → τ.card ≤ m → (⋂ i ∈ τ, W i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ τ, W i))
    {y : Y} {i₀ : ι} (hy : y ∈ W i₀) :
    Nonempty (HomotopyGroup N Y y ≃*
      HomotopyGroup N (nerve W hW).Realization (nerveVertex W hW (singleton_mem_nerve W hW hy))) :=
  have hk : Fintype.card N + 2 ≤ m := by
    have := Nat.lt_two_pow_self (n := Fintype.card N)
    omega
  ⟨(MulEquiv.ofBijective (HomotopyGroup.mapHom _ _)
      (bijective_homotopyGroupMap_stageProj hWo hcov N hm hgood hy)).symm.trans
    (MulEquiv.ofBijective (HomotopyGroup.mapHom _ _) (bijective_homotopyGroupMap_stageCoord N hk
      hgood ⟨basePoint W hW hy, basePoint_card W hW hy ((Nat.le_add_left 1 _).trans hm)⟩))⟩

end OneSpace

/-! ### 7. Comparison along a surjective map -/

section Compare

/-- Moving the base point along an equation does not change bijectivity of the induced map. -/
theorem bijective_homotopyGroupMap_iff_of_eq {N X Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Z] (g : C(X, Z)) {x₁ x₂ : X} (h : x₁ = x₂) {z₁ z₂ : Z} (h₁ : g x₁ = z₁)
    (h₂ : g x₂ = z₂) :
    Function.Bijective (HomotopyGroup.map (N := N) g h₁) ↔
      Function.Bijective (HomotopyGroup.map (N := N) g h₂) := by
  subst h h₁ h₂
  rfl

variable {Y Y' : Type u} [TopologicalSpace Y] [TopologicalSpace Y'] {ι : Type u}
  {W : ι → Set Y} {hW : ∀ i, (W i).Nonempty} {f : C(Y', Y)}

include hW in
theorem nonempty_preimage (hf : Function.Surjective f) (i : ι) : (f ⁻¹' W i).Nonempty := by
  obtain ⟨y, hy⟩ := hW i
  obtain ⟨y', rfl⟩ := hf y
  exact ⟨y', hy⟩

theorem nerve_preimage_le (hW' : ∀ i, (f ⁻¹' W i).Nonempty) :
    nerve (fun i ↦ f ⁻¹' W i) hW' ≤ nerve W hW := fun _ ⟨hτ, y', hy'⟩ ↦
  ⟨hτ, f y', Set.mem_iInter₂.2 fun i hi ↦ Set.mem_iInter₂.1 hy' i hi⟩

theorem le_nerve_preimage (hf : Function.Surjective f) (hW' : ∀ i, (f ⁻¹' W i).Nonempty) :
    nerve W hW ≤ nerve (fun i ↦ f ⁻¹' W i) hW' := fun _ ⟨hτ, y, hy⟩ ↦ by
  obtain ⟨y', rfl⟩ := hf y
  exact ⟨hτ, y', Set.mem_iInter₂.2 fun i hi ↦ Set.mem_iInter₂.1 hy i hi⟩

/-- The map of homotopy colimits induced by `f` and the inclusion of nerves. -/
def preimageHomotopyColimitMap (hW' : ∀ i, (f ⁻¹' W i).Nonempty) :
    C(NerveHomotopyColimit (fun i ↦ f ⁻¹' W i) hW', NerveHomotopyColimit W hW) where
  toFun z := ⟨f z.point, AbstractSimplicialComplex.realizationMap (nerve_preimage_le hW') z.coord,
    fun i hi ↦ by
      rw [AbstractSimplicialComplex.realizationMap_val] at hi
      exact z.mem_of_mem_support i hi⟩
  continuous_toFun := by
    refine NerveHomotopyColimit.continuous_iff_faceMap _ _ |>.2 fun τ ↦ ?_
    let τ' : Face (nerve W hW) := ⟨τ.1, nerve_preimage_le hW' τ.2⟩
    let g : ↥(⋂ i ∈ τ.1, f ⁻¹' W i) × StandardSimplex τ.1 →
        ↥(⋂ i ∈ τ'.1, W i) × StandardSimplex τ'.1 := fun p ↦
      (⟨f p.1.1, Set.mem_iInter₂.2 fun i hi ↦ Set.mem_iInter₂.1 p.1.2 i hi⟩, p.2)
    have hg : Continuous g :=
      ((f.continuous.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
        continuous_snd
    refine ((NerveHomotopyColimit.continuous_faceMap W hW τ').comp hg).congr fun p ↦ ?_
    refine NerveHomotopyColimit.ext rfl (Subtype.ext ?_)
    change ((faceInclusion (nerve W hW) τ' p.2 : _) : ι →₀ ℝ) =
      (AbstractSimplicialComplex.realizationMap (nerve_preimage_le hW')
        (faceInclusion _ τ p.2) : ι →₀ ℝ)
    rw [AbstractSimplicialComplex.realizationMap_val, faceInclusion_val, faceInclusion_val]

/-- The homeomorphism of realizations of the nerves of `W` and of `f⁻¹ ∘ W`, for surjective
`f`. -/
def nerveRealizationHomeomorph (hf : Function.Surjective f) (hW' : ∀ i, (f ⁻¹' W i).Nonempty) :
    (nerve (fun i ↦ f ⁻¹' W i) hW').Realization ≃ₜ (nerve W hW).Realization where
  toFun := AbstractSimplicialComplex.realizationMap (nerve_preimage_le hW')
  invFun := AbstractSimplicialComplex.realizationMap (le_nerve_preimage hf hW')
  left_inv t := Subtype.ext (by simp only [AbstractSimplicialComplex.realizationMap_val])
  right_inv t := Subtype.ext (by simp only [AbstractSimplicialComplex.realizationMap_val])
  continuous_toFun := AbstractSimplicialComplex.continuous_realizationMap _
  continuous_invFun := AbstractSimplicialComplex.continuous_realizationMap _

include hW in
/-- **Comparison through a level of the nerve.** Let `f : Y' → Y` be a surjective map and `W` an
open cover of `Y` by nonempty sets. If, for `W` and for `f⁻¹ ∘ W`, every nonempty intersection of
at most `m` members is contractible, where `2 ^ card N + 1 ≤ m`, then `f` induces a bijection
`π_N(Y', y') → π_N(Y, f y')` at every point `y'`. -/
theorem bijective_homotopyGroupMap_of_levelN (hWo : ∀ i, IsOpen (W i)) (hcov : ∀ y, ∃ i, y ∈ W i)
    (hf : Function.Surjective f) (N : Type*) [Fintype N] [DecidableEq N] {m : ℕ}
    (hm : 2 ^ Fintype.card N + 1 ≤ m)
    (hgood : ∀ τ : Finset ι, τ.Nonempty → τ.card ≤ m → (⋂ i ∈ τ, W i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ τ, W i))
    (hgood' : ∀ τ : Finset ι, τ.Nonempty → τ.card ≤ m → (⋂ i ∈ τ, f ⁻¹' W i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ τ, f ⁻¹' W i))
    (y' : Y') : Function.Bijective (HomotopyGroup.map (N := N) f (rfl : f y' = f y')) := by
  classical
  have hW' := nonempty_preimage (hW := hW) hf
  obtain ⟨i₀, hy⟩ := hcov (f y')
  have hy' : y' ∈ f ⁻¹' W i₀ := hy
  have hm1 : 1 ≤ m := (Nat.le_add_left 1 _).trans hm
  let W' : ι → Set Y' := fun i ↦ f ⁻¹' W i
  let z₀' : Stage W' hW' m := ⟨basePoint W' hW' hy', basePoint_card W' hW' hy' hm1⟩
  let z₀ : Stage W hW m := ⟨basePoint W hW hy, basePoint_card W hW hy hm1⟩
  let Φ := preimageHomotopyColimitMap (hW := hW) hW'
  have hΦc : ∀ z, (Φ z).coord.1 = z.coord.1 := fun z ↦
    AbstractSimplicialComplex.realizationMap_val _ _
  have hΔcard : ∀ z : Stage W' hW' m, (Φ z.1).coord.1.support.card ≤ m := fun z ↦ by
    rw [hΦc]
    exact z.2
  let Δ : C(Stage W' hW' m, Stage W hW m) :=
    ⟨fun z ↦ ⟨Φ z.1, hΔcard z⟩, (Φ.continuous.comp continuous_subtype_val).subtype_mk hΔcard⟩
  have hΔ₀ : Δ z₀' = z₀ :=
    Subtype.ext (NerveHomotopyColimit.ext rfl (Subtype.ext (hΦc _)))
  -- the map of stages is bijective on `π_N`, by the comparison with skeleta
  obtain ⟨e, he⟩ := exists_homotopyEquiv_stage W hW m hgood le_rfl
  obtain ⟨e', he'⟩ := exists_homotopyEquiv_stage W' hW' m hgood' le_rfl
  let Rh := nerveRealizationHomeomorph (hW := hW) hf hW'
  have hRh : ∀ t, (Rh t).1 = t.1 := fun t ↦ AbstractSimplicialComplex.realizationMap_val _ _
  let S : {t : (nerve W' hW').Realization | t.1.support.card ≤ m} ≃ₜ
      {t : (nerve W hW).Realization | t.1.support.card ≤ m} :=
    Rh.sets (by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      rw [hRh])
  have hsq : e.toFun.comp Δ = S.toHomotopyEquiv.toFun.comp e'.toFun := by
    refine ContinuousMap.ext fun z ↦ Subtype.ext (Subtype.ext ?_)
    change ((e.toFun (Δ z) : (nerve W hW).Realization) : ι →₀ ℝ) =
      ((Rh (e'.toFun z : (nerve W' hW').Realization)) : ι →₀ ℝ)
    rw [he, hRh, he']
    exact hΦc z.1
  have hS₀ : S.toHomotopyEquiv.toFun (e'.toFun z₀') = e.toFun (Δ z₀') :=
    (congrArg (fun g : C(_, _) ↦ g z₀') hsq).symm
  have hSb : Function.Bijective (HomotopyGroup.map (N := N) S.toHomotopyEquiv.toFun hS₀) :=
    (bijective_homotopyGroupMap_iff_of_eq _ rfl rfl hS₀).1
      (HomotopyGroup.map_bijective_of_homotopyEquiv S.toHomotopyEquiv _)
  have hcompΔ : HomotopyGroup.map (N := N) e.toFun (rfl : _ = e.toFun (Δ z₀')) ∘
      HomotopyGroup.map Δ (rfl : Δ z₀' = Δ z₀') =
      HomotopyGroup.map S.toHomotopyEquiv.toFun hS₀ ∘ HomotopyGroup.map e'.toFun rfl := by
    funext c
    simp only [Function.comp_apply, HomotopyGroup.map_comp_apply]
    exact HomotopyGroup.map_congr hsq _ _ c
  have hΔb : Function.Bijective (HomotopyGroup.map (N := N) Δ (rfl : Δ z₀' = Δ z₀')) := by
    refine (Function.Bijective.of_comp_iff'
      (HomotopyGroup.map_bijective_of_homotopyEquiv (N := N) e (Δ z₀')) _).1 ?_
    rw [hcompΔ]
    exact hSb.comp (HomotopyGroup.map_bijective_of_homotopyEquiv e' z₀')
  -- the two projections to the spaces are bijective on `π_N`
  have hp' := bijective_homotopyGroupMap_stageProj (W := W') (hW := hW')
    (fun i ↦ (hWo i).preimage f.continuous)
    (fun y ↦ hcov (f y)) N hm hgood' hy'
  have hz : stageProj W' hW' m z₀' = y' := rfl
  have hz₂ : stageProj W hW m (Δ z₀') = f y' := rfl
  have hp : Function.Bijective (HomotopyGroup.map (N := N) (stageProj W hW m) hz₂) :=
    (bijective_homotopyGroupMap_iff_of_eq _ hΔ₀.symm _ _).1
      (bijective_homotopyGroupMap_stageProj (hW := hW) hWo hcov N hm hgood hy)
  have hp'' : Function.Bijective (HomotopyGroup.map (N := N) (stageProj W' hW' m) hz) :=
    (bijective_homotopyGroupMap_iff_of_eq _ rfl _ _).1 hp'
  have hsq' : f.comp (stageProj W' hW' m) = (stageProj W hW m).comp Δ :=
    ContinuousMap.ext fun _ ↦ rfl
  have hcomp : HomotopyGroup.map (N := N) f (rfl : f y' = f y') ∘
      HomotopyGroup.map (stageProj W' hW' m) hz =
      HomotopyGroup.map (stageProj W hW m) hz₂ ∘ HomotopyGroup.map Δ rfl := by
    funext c
    simp only [Function.comp_apply, HomotopyGroup.map_comp_apply]
    exact HomotopyGroup.map_congr hsq' _ _ c
  refine (Function.Bijective.of_comp_iff _ hp'').1 ?_
  rw [hcomp]
  exact hp.comp hΔb

end Compare

end TopComb.Nerve
