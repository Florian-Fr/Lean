module

public import FanCovering.Triangulation
public import FanCovering.Fan
public import TopComb.Index.BorsukDegree
public import TopComb.Simplicial.SphereFaces

@[expose] public section

/-!
# Theorem 2.2 and the count of Remark 2.3: facets capturing `0`

Theorem 2.2 of arXiv:2509.07247. Let `Σ` be a centrally symmetric triangulation of `Sᵈ` and
`f : V → ℝᵈ` a generic odd labelling of its vertices (`f(−v) = −f(v)`, and no face with at most
`d` vertices has `0` in the convex hull of its labels). Then the number of facets `σ` with
`0 ∈ conv f(σ)` is `2k` with `k` odd (`FanCovering.theorem_2_2`).

The proof counts the zeros of the linear extension `F : Sᵈ → ℝᵈ` of `f`. Each zero lies in the
interior of a facet capturing `0`, each such facet contains exactly one zero, and `F` is
injective near it, since the labels of a facet capturing `0` are affinely independent. An odd map
with these properties has `2k` zeros with `k` odd
(`TopComb.BorsukDegree.exists_odd_ncard_zeros_eq_two_mul`, from Borsuk's odd-degree theorem).

For Remark 2.3, the labelling `v ↦ (xᵢ, 1)` or `(−xᵢ, −1)` by the first index `i` with
`v ∈ Aᵢ ∪ (−Aᵢ)` is generic when the points `xᵢ` are generic and `Σ` is fine relative to the
cover (`FanCovering.AntipodalCover.IsFine`); its facets capturing `0` are the facets with a
partition `S ⊔ T` whose label points have intersecting convex hulls
(`FanCovering.remark_2_3_count`).
-/

noncomputable section

open Set Finset TopComb TopComb.Examples AbstractSimplicialComplex Module Topology

attribute [local instance] Classical.decEq Classical.propDecidable

namespace FanCovering

section Hull

variable {V E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The convex hull of the labels of a finite vertex set, in barycentric coordinates. -/
theorem mem_convexHull_image_iff {σ : Finset V} {f : V → E} {x : E} :
    x ∈ convexHull ℝ (f '' σ) ↔
      ∃ w : V → ℝ, (∀ v ∈ σ, 0 ≤ w v) ∧ ∑ v ∈ σ, w v = 1 ∧ ∑ v ∈ σ, w v • f v = x := by
  constructor
  · intro hx
    refine convexHull_min (s := f '' σ) (t := {x | ∃ w : V → ℝ, (∀ v ∈ σ, 0 ≤ w v) ∧
      ∑ v ∈ σ, w v = 1 ∧ ∑ v ∈ σ, w v • f v = x}) ?_ ?_ hx
    · rintro _ ⟨u, hu, rfl⟩
      refine ⟨fun v => if v = u then 1 else 0, fun v _ => by dsimp only; split_ifs <;> norm_num,
        ?_, ?_⟩
      · rw [Finset.sum_ite_eq' σ u]; simp [Finset.mem_coe.1 hu]
      · simp [ite_smul, Finset.mem_coe.1 hu]
    · rintro _ ⟨a, ha0, ha1, rfl⟩ _ ⟨b, hb0, hb1, rfl⟩ s t hs ht hst
      refine ⟨fun v => s * a v + t * b v, fun v hv => by
        have := ha0 v hv; have := hb0 v hv; positivity, ?_, ?_⟩
      · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ha1, hb1, mul_one, hst]
      · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
  · rintro ⟨w, hw0, hw1, rfl⟩
    exact (convex_convexHull ℝ _).sum_mem hw0 hw1
      fun v hv => subset_convexHull ℝ _ ⟨v, Finset.mem_coe.2 hv, rfl⟩

/-- **The exchange step of Carathéodory's theorem.** If `0` is a convex combination of the
`f v`, `v ∈ σ`, and the `f v` have a nonzero affine dependence, then `0` is in the convex hull of
the labels of `σ` with one vertex removed. -/
theorem exists_mem_convexHull_erase {σ : Finset V} {f : V → E} {lam a : V → ℝ}
    (hl0 : ∀ v ∈ σ, 0 ≤ lam v) (hl1 : ∑ v ∈ σ, lam v = 1) (hlf : ∑ v ∈ σ, lam v • f v = 0)
    (ha0 : ∑ v ∈ σ, a v = 0) (haf : ∑ v ∈ σ, a v • f v = 0) (hne : ∃ v ∈ σ, a v ≠ 0) :
    ∃ v₀ ∈ σ, (0 : E) ∈ convexHull ℝ (f '' (σ.erase v₀)) := by
  -- some coefficient of the dependence is positive
  have hpos : (σ.filter fun v => 0 < a v).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    have hle : ∀ v ∈ σ, a v ≤ 0 := fun v hv => not_lt.1 (h hv)
    have hz := (Finset.sum_eq_zero_iff_of_nonpos hle).1 ha0
    obtain ⟨v, hv, hav⟩ := hne
    exact hav (hz v hv)
  obtain ⟨v₀, hv₀, hmin⟩ := Finset.exists_min_image _ (fun v => lam v / a v) hpos
  obtain ⟨hv₀σ, hav₀⟩ := Finset.mem_filter.1 hv₀
  set s := lam v₀ / a v₀
  set μ : V → ℝ := fun v => lam v - s * a v
  have hs0 : 0 ≤ s := div_nonneg (hl0 v₀ hv₀σ) hav₀.le
  have hμ0 : ∀ v ∈ σ, 0 ≤ μ v := by
    intro v hv
    by_cases hav : 0 < a v
    · have h := hmin v (Finset.mem_filter.2 ⟨hv, hav⟩)
      have : s * a v ≤ lam v := by
        rw [le_div_iff₀ hav] at h; linarith
      simp only [μ]; linarith
    · have : s * a v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs0 (not_lt.1 hav)
      simp only [μ]; linarith [hl0 v hv]
  have hμv₀ : μ v₀ = 0 := by
    simp only [μ, s]; rw [div_mul_cancel₀ _ hav₀.ne', sub_self]
  have hμ1 : ∑ v ∈ σ, μ v = 1 := by
    simp only [μ, Finset.sum_sub_distrib, ← Finset.mul_sum, ha0, hl1, mul_zero, sub_zero]
  have hμf : ∑ v ∈ σ, μ v • f v = 0 := by
    simp only [μ, sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, haf, hlf,
      smul_zero, sub_zero]
  refine ⟨v₀, hv₀σ, mem_convexHull_image_iff.2 ⟨μ, fun v hv => hμ0 v (Finset.mem_of_mem_erase hv),
    ?_, ?_⟩⟩
  · rw [Finset.sum_erase _ hμv₀, hμ1]
  · rw [Finset.sum_erase _ (by rw [hμv₀, zero_smul]), hμf]

end Hull

section Theorem22

variable {d : ℕ} {V : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A labelling `f : V → E` of the vertices of `Σ` is *generic*: no face with at most `d`
vertices (dimension at most `d − 1`) has `0` in the convex hull of its labels. -/
def IsGenericLabeling (K : AbstractSimplicialComplex V) (d : ℕ) (f : V → E) : Prop :=
  ∀ τ ∈ K, #τ ≤ d → (0 : E) ∉ convexHull ℝ (f '' τ)

/-- The facets of `Σ` capturing `0` for `f`. -/
def capturingFacets (K : AbstractSimplicialComplex V) (f : V → E) : Set (Finset V) :=
  {σ | Maximal (fun τ => τ ∈ K) σ ∧ (0 : E) ∈ convexHull ℝ (f '' σ)}

variable (Tr : CSTriangulation d V) {f : V → E}

/-- For a generic labelling, the labels of a face with at most `d + 1` vertices capturing `0` have
no nonzero affine dependence. -/
theorem eq_zero_of_affine_dependence (hgen : IsGenericLabeling Tr.K d f) {σ : Finset V}
    (hσ : σ ∈ Tr.K) {lam : V → ℝ} (hl0 : ∀ v ∈ σ, 0 ≤ lam v) (hl1 : ∑ v ∈ σ, lam v = 1)
    (hlf : ∑ v ∈ σ, lam v • f v = 0) {a : V → ℝ} (ha0 : ∑ v ∈ σ, a v = 0)
    (haf : ∑ v ∈ σ, a v • f v = 0) : ∀ v ∈ σ, a v = 0 := by
  by_contra h
  have h' : ∃ v ∈ σ, a v ≠ 0 := by
    by_contra h'
    exact h fun v hv => by by_contra hh; exact h' ⟨v, hv, hh⟩
  obtain ⟨v₀, hv₀, hmem⟩ := exists_mem_convexHull_erase hl0 hl1 hlf ha0 haf h'
  have hne : (σ.erase v₀).Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    simp [hem] at hmem
  have hK : σ.erase v₀ ∈ Tr.K := (Tr.K.isRelLowerSet_faces hσ).2 (Finset.erase_subset _ _) hne
  have hcard : #(σ.erase v₀) ≤ d := by
    rw [Finset.card_erase_of_mem hv₀]; have := Tr.card_le hσ; omega
  exact hgen _ hK hcard hmem

theorem sum_coord_eq_one (y : Tr.K.Realization) {σ : Finset V} (hσ : y.1.support ⊆ σ) :
    ∑ v ∈ σ, y.1 v = 1 := by
  rw [← Realization.sum_eq_one Tr.K y, Finsupp.sum]
  exact (Finset.sum_subset hσ fun v _ hv => Finsupp.notMem_support_iff.1 hv).symm

/-- The linear extension of a labelling to the realization. -/
def linExt (f : V → E) [Fintype V] (y : Tr.K.Realization) : E := ∑ v, y.1 v • f v

variable [Fintype V]

theorem linExt_eq_sum_support (y : Tr.K.Realization) {σ : Finset V} (hσ : y.1.support ⊆ σ) :
    linExt Tr f y = ∑ v ∈ σ, y.1 v • f v :=
  (Finset.sum_subset (Finset.subset_univ σ) fun v _ hv => by
    rw [Finsupp.notMem_support_iff.1 fun h => hv (hσ h), zero_smul]).symm

theorem continuous_linExt : Continuous (linExt Tr f) :=
  continuous_finsetSum _ fun v _ =>
    ((continuous_apply v).comp (continuous_realization_coe Tr.K)).smul continuous_const

theorem linExt_ι (hodd : ∀ v, f (Tr.ι v) = -f v) (y : Tr.K.Realization) :
    linExt Tr f (Tr.ι.realizationMap y) = -linExt Tr f y := by
  simp only [linExt, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val]
  have hsum : ∀ g : V →₀ ℝ, ∑ v, g v • f v = g.sum fun v a => a • f v := fun g =>
    (Finsupp.sum_fintype g (fun v a => a • f v) fun _ => zero_smul _ _).symm
  rw [hsum, hsum, Finsupp.sum_mapDomain_index (h := fun v a => a • f v)
    (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  simp only [hodd, smul_neg, Finsupp.sum, Finset.sum_neg_distrib]

/-- The support of a zero of the linear extension is a face with `d + 1` vertices capturing `0`. -/
theorem card_support_of_linExt_eq_zero (hgen : IsGenericLabeling Tr.K d f) {y : Tr.K.Realization}
    (hy : linExt Tr f y = 0) : #y.1.support = d + 1 := by
  refine le_antisymm (Tr.card_le (support_mem Tr.K y)) (not_lt.1 fun hlt => ?_)
  refine hgen _ (support_mem Tr.K y) (by omega) (mem_convexHull_image_iff.2 ⟨y.1,
    fun v _ => Realization.nonneg Tr.K y v, sum_coord_eq_one Tr y subset_rfl, ?_⟩)
  rw [← linExt_eq_sum_support Tr y subset_rfl, hy]

/-- Two points whose supports lie in a face `σ` capturing `0` and that have the same image under
the linear extension are equal. -/
theorem eq_of_linExt_eq (hgen : IsGenericLabeling Tr.K d f) {σ : Finset V} (hσ : σ ∈ Tr.K)
    (h0 : (0 : E) ∈ convexHull ℝ (f '' σ)) {y z : Tr.K.Realization} (hy : y.1.support ⊆ σ)
    (hz : z.1.support ⊆ σ) (hyz : linExt Tr f y = linExt Tr f z) : y = z := by
  obtain ⟨lam, hl0, hl1, hlf⟩ := mem_convexHull_image_iff.1 h0
  have ha := eq_zero_of_affine_dependence Tr hgen hσ hl0 hl1 hlf (a := fun v => y.1 v - z.1 v)
    (by rw [Finset.sum_sub_distrib, sum_coord_eq_one Tr y hy, sum_coord_eq_one Tr z hz, sub_self])
    (by simp only [sub_smul, Finset.sum_sub_distrib, ← linExt_eq_sum_support Tr y hy,
      ← linExt_eq_sum_support Tr z hz, hyz, sub_self])
  apply Subtype.ext
  ext v
  by_cases hv : v ∈ σ
  · exact sub_eq_zero.1 (ha v hv)
  · rw [Finsupp.notMem_support_iff.1 fun h => hv (hy h),
      Finsupp.notMem_support_iff.1 fun h => hv (hz h)]

omit [Fintype V] in
/-- The point of the realization with barycentric coordinates `w` on a face `σ`. -/
def pointOf {σ : Finset V} (hσ : σ ∈ Tr.K) (w : V → ℝ) (hw0 : ∀ v ∈ σ, 0 ≤ w v)
    (hw1 : ∑ v ∈ σ, w v = 1) : Tr.K.Realization :=
  ⟨∑ v ∈ σ, w v • Finsupp.single v 1, mem_realization_iff.2 ⟨σ, hσ,
    (convex_convexHull ℝ _).sum_mem hw0 hw1 fun v hv =>
      subset_convexHull ℝ _ (by rw [Finset.coe_image]; exact ⟨v, hv, rfl⟩)⟩⟩

omit [Fintype V] in
theorem pointOf_apply {σ : Finset V} (hσ : σ ∈ Tr.K) (w : V → ℝ) (hw0 : ∀ v ∈ σ, 0 ≤ w v)
    (hw1 : ∑ v ∈ σ, w v = 1) (u : V) :
    (pointOf Tr hσ w hw0 hw1).1 u = if u ∈ σ then w u else 0 := by
  simp only [pointOf, Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']

/-- **Theorem 2.2**, for labels in any real normed space `E` of dimension `d`. -/
theorem theorem_2_2_of_finrank [FiniteDimensional ℝ E] (hE : finrank ℝ E = d)
    (hodd : ∀ v, f (Tr.ι v) = -f v) (hgen : IsGenericLabeling Tr.K d f) :
    ∃ k, Odd k ∧ (capturingFacets Tr.K f).ncard = 2 * k := by
  set F : Sphere d → E := fun q => (linExt Tr f) (Tr.h.symm q)
  have hFc : Continuous F := (continuous_linExt Tr).comp Tr.h.symm.continuous
  have hFo : ∀ q, F (-q) = -F q := fun q => by
    simp only [F, Tr.symm_neg]; exact linExt_ι Tr hodd _
  -- the support of a zero is a facet capturing `0`
  have hmax : ∀ y : Tr.K.Realization, linExt Tr f y = 0 →
      y.1.support ∈ capturingFacets Tr.K f := by
    intro y hy
    have hc := card_support_of_linExt_eq_zero Tr hgen hy
    refine ⟨⟨support_mem Tr.K y, fun τ hτ hsub => ?_⟩, mem_convexHull_image_iff.2 ⟨y.1,
      fun v _ => Realization.nonneg Tr.K y v, sum_coord_eq_one Tr y subset_rfl, ?_⟩⟩
    · exact (Finset.eq_of_subset_of_card_le hsub (by rw [hc]; exact Tr.card_le hτ)).symm.le
    · rw [← linExt_eq_sum_support Tr y subset_rfl]; exact hy
  -- zeros with the same support are equal
  have hinj : ∀ y z : Tr.K.Realization, linExt Tr f y = 0 → linExt Tr f z = 0 →
      y.1.support = z.1.support → y = z :=
    fun y z hy hz hyz => eq_of_linExt_eq Tr hgen (support_mem Tr.K y) (hmax y hy).2 subset_rfl
      hyz.symm.le (hy.trans hz.symm)
  -- every facet capturing `0` contains a zero
  have hsurj : ∀ σ ∈ capturingFacets Tr.K f, ∃ y : Tr.K.Realization, linExt Tr f y = 0 ∧
      y.1.support = σ := by
    rintro σ ⟨hσmax, h0⟩
    obtain ⟨lam, hl0, hl1, hlf⟩ := mem_convexHull_image_iff.1 h0
    set y := pointOf Tr hσmax.1 lam hl0 hl1
    have hsupp : y.1.support ⊆ σ := fun v hv => by
      by_contra h
      exact Finsupp.mem_support_iff.1 hv (by rw [pointOf_apply, ite_eq_right h])
    have hy : linExt Tr f y = 0 := by
      rw [linExt_eq_sum_support Tr y hsupp, ← hlf]
      exact Finset.sum_congr rfl fun v hv => by rw [pointOf_apply, ite_eq_left hv]
    refine ⟨y, hy, Finset.eq_of_subset_of_card_le hsupp ?_⟩
    rw [card_support_of_linExt_eq_zero Tr hgen hy]
    exact Tr.card_le hσmax.1
  -- the zeros of `F`
  have hZ : ∀ q, F q = 0 ↔ (linExt Tr f) (Tr.h.symm q) = 0 := fun q => Iff.rfl
  have hfin : {q | F q = 0}.Finite := by
    refine Set.Finite.of_finite_image (f := fun q => (Tr.h.symm q).1.support) (Set.toFinite _) ?_
    intro q hq q' hq' h
    exact Tr.h.symm.injective (hinj _ _ hq hq' h)
  have hloc : ∀ q, F q = 0 → ∃ U ∈ 𝓝 q, InjOn F U := by
    intro q hq
    set y := Tr.h.symm q
    set σ := y.1.support
    have hc : #σ = d + 1 := card_support_of_linExt_eq_zero Tr hgen hq
    set O : Set Tr.K.Realization := {z | ∀ v ∈ σ, 0 < z.1 v}
    have hO : IsOpen O := by
      have : O = ⋂ v ∈ σ, (fun z : Tr.K.Realization => z.1 v) ⁻¹' Ioi 0 := by
        ext z; simp [O]
      rw [this]
      exact isOpen_biInter_finset fun v _ =>
        isOpen_Ioi.preimage ((continuous_apply v).comp (continuous_realization_coe Tr.K))
    have hyO : y ∈ O := fun v hv => Realization.pos_of_mem_support Tr.K y hv
    have hsuppO : ∀ z ∈ O, z.1.support ⊆ σ := by
      intro z hz
      have hsub : σ ⊆ z.1.support := fun v hv => Finsupp.mem_support_iff.2 (hz v hv).ne'
      exact (Finset.eq_of_subset_of_card_le hsub (by
        rw [hc]; exact Tr.card_le (support_mem Tr.K z))).symm.le
    refine ⟨Tr.h '' O, (Tr.h.isOpen_image.2 hO).mem_nhds ⟨y, hyO, Tr.h.apply_symm_apply q⟩, ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    simp only [F, Homeomorph.symm_apply_apply] at hab
    rw [eq_of_linExt_eq Tr hgen (support_mem Tr.K y) (hmax y hq).2 (hsuppO a ha) (hsuppO b hb)
      hab]
  obtain ⟨k, hk, hcard⟩ := BorsukDegree.exists_odd_ncard_zeros_eq_two_mul hE hFc hFo hfin hloc
  refine ⟨k, hk, ?_⟩
  rw [← hcard]
  -- the zeros of `F` correspond to the facets capturing `0`
  symm
  refine Set.ncard_congr (fun q _ => (Tr.h.symm q).1.support) (fun q hq => hmax _ hq) ?_ ?_
  · intro q q' hq hq' h
    exact Tr.h.symm.injective (hinj _ _ hq hq' h)
  · intro σ hσ
    obtain ⟨y, hy, hys⟩ := hsurj σ hσ
    exact ⟨Tr.h y, by simpa [hZ] using hy, by simpa using hys⟩

/-- **Theorem 2.2.** Let `Σ` be a centrally symmetric triangulation of `Sᵈ` with vertex set `V`
and `f : V → ℝᵈ` a generic odd labelling: `f(−v) = −f(v)`, and no face of dimension at most
`d − 1` has `0` in the convex hull of its labels. Then the number of facets `σ` of `Σ` with
`0 ∈ conv{f(v) | v ∈ σ}` is `2k` for an odd integer `k`.
Theorem 2.2 of arXiv:2509.07247. -/
theorem theorem_2_2 {V : Type*} (Tr : CSTriangulation d V) (f : V → Fin d → ℝ)
    (hodd : ∀ v, f (Tr.ι v) = -f v)
    (hgen : ∀ τ ∈ Tr.K, #τ ≤ d → (0 : Fin d → ℝ) ∉ convexHull ℝ (f '' τ)) :
    ∃ k, Odd k ∧ {σ : Finset V | Maximal (fun τ => τ ∈ Tr.K) σ ∧
      (0 : Fin d → ℝ) ∈ convexHull ℝ (f '' σ)}.ncard = 2 * k := by
  have : Finite V := Tr.finite_vertices
  let : Fintype V := Fintype.ofFinite V
  exact theorem_2_2_of_finrank Tr (by simp) hodd hgen

end Theorem22

section Remark23

variable {e M : ℕ} {V : Type*}

/-- `Σ` is *fine relative to the cover*: no face has a vertex `v ∈ Aᵢ` and a vertex `w ∈ −Aᵢ`
with `i` the first index of both. -/
def AntipodalCover.IsFine (C : AntipodalCover (e + 1) M) (Tr : CSTriangulation (e + 1) V) :
    Prop :=
  ∀ τ ∈ Tr.K, ∀ v ∈ τ, ∀ w ∈ τ,
    C.firstIndex (Tr.h (vertex Tr.K v)) = C.firstIndex (Tr.h (vertex Tr.K w)) →
    Tr.h (vertex Tr.K v) ∈ C.A (C.firstIndex (Tr.h (vertex Tr.K v))) →
    -Tr.h (vertex Tr.K w) ∉ C.A (C.firstIndex (Tr.h (vertex Tr.K w)))

variable (Tr : CSTriangulation (e + 1) V) (C : AntipodalCover (e + 1) M)
  (x : Fin (M + 1) → Fin e → ℝ)

/-- The point `x_{i_v}` of a vertex `v`, for its first index `i_v`. -/
def vertexPoint (v : V) : Fin e → ℝ := x (C.firstIndex (Tr.h (vertex Tr.K v)))

/-- The label of Remark 2.3 at a vertex. -/
def vertexLabel (v : V) : (Fin e → ℝ) × ℝ := C.label x (Tr.h (vertex Tr.K v))

/-- The vertices of a face with positive label, `v ∈ A_{i_v}`. -/
def posPart (τ : Finset V) : Finset V :=
  τ.filter fun v => Tr.h (vertex Tr.K v) ∈ C.A (C.firstIndex (Tr.h (vertex Tr.K v)))

/-- The vertices of a face with negative label, `v ∉ A_{i_v}`, so `v ∈ −A_{i_v}`. -/
def negPart (τ : Finset V) : Finset V :=
  τ.filter fun v => Tr.h (vertex Tr.K v) ∉ C.A (C.firstIndex (Tr.h (vertex Tr.K v)))

theorem sum_smul_vertexLabel (τ : Finset V) (lam : V → ℝ) :
    ∑ v ∈ τ, lam v • vertexLabel Tr C x v =
      (∑ v ∈ posPart Tr C τ, lam v • vertexPoint Tr C x v -
        ∑ v ∈ negPart Tr C τ, lam v • vertexPoint Tr C x v,
        ∑ v ∈ posPart Tr C τ, lam v - ∑ v ∈ negPart Tr C τ, lam v) := by
  rw [← Finset.sum_filter_add_sum_filter_not τ
    (fun v => Tr.h (vertex Tr.K v) ∈ C.A (C.firstIndex (Tr.h (vertex Tr.K v))))]
  have hP : ∑ v ∈ posPart Tr C τ, lam v • vertexLabel Tr C x v =
      (∑ v ∈ posPart Tr C τ, lam v • vertexPoint Tr C x v, ∑ v ∈ posPart Tr C τ, lam v) := by
    rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
    refine ⟨Finset.sum_congr rfl fun v hv => ?_, Finset.sum_congr rfl fun v hv => ?_⟩ <;>
    · simp only [vertexLabel, AntipodalCover.label, ite_eq_left (Finset.mem_filter.1 hv).2,
        vertexPoint, Prod.smul_mk, smul_eq_mul, mul_one]
  have hN : ∑ v ∈ negPart Tr C τ, lam v • vertexLabel Tr C x v =
      (-∑ v ∈ negPart Tr C τ, lam v • vertexPoint Tr C x v, -∑ v ∈ negPart Tr C τ, lam v) := by
    rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_neg_distrib]
    refine ⟨Finset.sum_congr rfl fun v hv => ?_, Finset.sum_congr rfl fun v hv => ?_⟩ <;>
    · simp [vertexLabel, AntipodalCover.label, ite_eq_right (Finset.mem_filter.1 hv).2,
        vertexPoint]
  change ∑ v ∈ posPart Tr C τ, _ + ∑ v ∈ negPart Tr C τ, _ = _
  rw [hP, hN, Prod.mk_add_mk, ← sub_eq_add_neg, ← sub_eq_add_neg]

/-- A face capturing `0` for the labels of Remark 2.3 has positive and negative parts whose points
have intersecting convex hulls (Lemma 2.1). -/
theorem hull_inter_of_capture {τ : Finset V}
    (h0 : (0 : (Fin e → ℝ) × ℝ) ∈ convexHull ℝ (vertexLabel Tr C x '' τ)) :
    (convexHull ℝ (vertexPoint Tr C x '' posPart Tr C τ) ∩
      convexHull ℝ (vertexPoint Tr C x '' negPart Tr C τ)).Nonempty := by
  obtain ⟨lam, hl0, hl1, hlf⟩ := mem_convexHull_image_iff.1 h0
  rw [sum_smul_vertexLabel, Prod.ext_iff] at hlf
  obtain ⟨hx, hs⟩ := hlf
  simp only [Prod.fst_zero, Prod.snd_zero, sub_eq_zero] at hx hs
  have hsum : ∑ v ∈ posPart Tr C τ, lam v + ∑ v ∈ negPart Tr C τ, lam v = 1 := by
    rw [← hl1]; exact Finset.sum_filter_add_sum_filter_not _ _ _
  have hP : ∑ v ∈ posPart Tr C τ, lam v = 1 / 2 := by linarith
  have hN : ∑ v ∈ negPart Tr C τ, lam v = 1 / 2 := by linarith
  have hl0P : ∀ v ∈ posPart Tr C τ, 0 ≤ 2 * lam v := fun v hv => by
    have := hl0 v (Finset.mem_filter.1 hv).1; positivity
  have hl0N : ∀ v ∈ negPart Tr C τ, 0 ≤ 2 * lam v := fun v hv => by
    have := hl0 v (Finset.mem_filter.1 hv).1; positivity
  refine ⟨∑ v ∈ posPart Tr C τ, (2 * lam v) • vertexPoint Tr C x v,
    mem_convexHull_image_iff.2 ⟨fun v => 2 * lam v, hl0P, by rw [← Finset.mul_sum, hP]; norm_num,
      rfl⟩, mem_convexHull_image_iff.2 ⟨fun v => 2 * lam v, hl0N,
        by rw [← Finset.mul_sum, hN]; norm_num, ?_⟩⟩
  simp only [mul_smul, ← Finset.smul_sum, hx]

/-- The labelling of Remark 2.3 is generic when the points are generic and `Σ` is fine relative
to the cover. -/
theorem isGenericLabeling_vertexLabel (hx : IsGeneric x) (hfine : C.IsFine Tr) :
    IsGenericLabeling Tr.K (e + 1) (vertexLabel Tr C x) := by
  intro τ hτ hcard h0
  obtain ⟨q, hqP, hqN⟩ := hull_inter_of_capture Tr C x h0
  set idx : V → Fin (M + 1) := fun v => C.firstIndex (Tr.h (vertex Tr.K v))
  set S := (posPart Tr C τ).image idx
  set T := (negPart Tr C τ).image idx
  have himg : ∀ P : Finset V, vertexPoint Tr C x '' P = x '' (P.image idx : Finset _) := by
    intro P; rw [Finset.coe_image, Set.image_image]; rfl
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro i hiS hiT
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hiS
    obtain ⟨w, hw, hvw⟩ := Finset.mem_image.1 hiT
    obtain ⟨hwτ, hwA⟩ := Finset.mem_filter.1 hw
    exact hfine τ hτ v (Finset.mem_filter.1 hv).1 w hwτ hvw.symm (Finset.mem_filter.1 hv).2
      ((C.firstIndex_mem _).resolve_left hwA)
  have hgen := hx S T hdisj ⟨q, by rw [← himg]; exact hqP, by rw [← himg]; exact hqN⟩
  have h1 : #S + #T ≤ #τ := by
    calc #S + #T ≤ #(posPart Tr C τ) + #(negPart Tr C τ) :=
          add_le_add Finset.card_image_le Finset.card_image_le
      _ = #τ := by rw [posPart, negPart, Finset.card_filter_add_card_filter_not]
  omega

/-- For a face, the partition property of Remark 2.3 is capturing `0` for its labels. -/
theorem partition_iff_capture (σ : Finset V) :
    (∃ S T : Finset V, Disjoint S T ∧ S ∪ T = σ ∧
      (∀ v ∈ S, Tr.h (vertex Tr.K v) ∈ C.A (C.firstIndex (Tr.h (vertex Tr.K v)))) ∧
      (∀ v ∈ T, -Tr.h (vertex Tr.K v) ∈ C.A (C.firstIndex (Tr.h (vertex Tr.K v)))) ∧
      (convexHull ℝ ((fun v => x (C.firstIndex (Tr.h (vertex Tr.K v)))) '' S) ∩
        convexHull ℝ ((fun v => x (C.firstIndex (Tr.h (vertex Tr.K v)))) '' T)).Nonempty) ↔
      (0 : (Fin e → ℝ) × ℝ) ∈ convexHull ℝ (vertexLabel Tr C x '' σ) := by
  constructor
  · rintro ⟨S, T, hST, rfl, hS, hT, q, hqS, hqT⟩
    obtain ⟨α, hα0, hα1, hαq⟩ := mem_convexHull_image_iff.1 hqS
    obtain ⟨β, hβ0, hβ1, hβq⟩ := mem_convexHull_image_iff.1 hqT
    have hTneg : ∀ v ∈ T, Tr.h (vertex Tr.K v) ∉ C.A (C.firstIndex (Tr.h (vertex Tr.K v))) :=
      fun v hv h => C.disj _ _ h (hT v hv)
    have hlS : ∀ v ∈ S, vertexLabel Tr C x v = (vertexPoint Tr C x v, 1) := fun v hv => by
      simp only [vertexLabel, AntipodalCover.label, ite_eq_left (hS v hv), vertexPoint]
    have hlT : ∀ v ∈ T, vertexLabel Tr C x v = (-vertexPoint Tr C x v, -1) := fun v hv => by
      simp only [vertexLabel, AntipodalCover.label, ite_eq_right (hTneg v hv), vertexPoint]
    let lam : V → ℝ := fun v => if v ∈ S then α v / 2 else β v / 2
    have hlamS : ∀ v ∈ S, lam v = α v / 2 := fun v hv => by simp [lam, hv]
    have hlamT : ∀ v ∈ T, lam v = β v / 2 := fun v hv => by
      simp [lam, Finset.disjoint_right.1 hST hv]
    refine mem_convexHull_image_iff.2 ⟨lam, fun v hv => ?_, ?_, ?_⟩
    · rcases Finset.mem_union.1 hv with hv | hv
      · rw [hlamS v hv]; have := hα0 v hv; positivity
      · rw [hlamT v hv]; have := hβ0 v hv; positivity
    · rw [Finset.sum_union hST, Finset.sum_congr rfl hlamS, Finset.sum_congr rfl hlamT,
        ← Finset.sum_div, ← Finset.sum_div, hα1, hβ1]; norm_num
    · have hsS : ∑ v ∈ S, lam v • vertexLabel Tr C x v =
          ∑ v ∈ S, (α v / 2) • (vertexPoint Tr C x v, (1 : ℝ)) :=
        Finset.sum_congr rfl fun v hv => by rw [hlamS v hv, hlS v hv]
      have hsT : ∑ v ∈ T, lam v • vertexLabel Tr C x v =
          ∑ v ∈ T, (β v / 2) • (-vertexPoint Tr C x v, (-1 : ℝ)) :=
        Finset.sum_congr rfl fun v hv => by rw [hlamT v hv, hlT v hv]
      rw [Finset.sum_union hST, hsS, hsT]
      have e1 : ∑ v ∈ S, (α v / 2) • (vertexPoint Tr C x v, (1 : ℝ)) =
          ((1 / 2 : ℝ) • q, 1 / 2) := by
        rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, ← hαq]
        simp only [Prod.smul_mk, smul_eq_mul, mul_one, Finset.smul_sum, smul_smul]
        refine ⟨Finset.sum_congr rfl fun v _ => by ring_nf; rfl, ?_⟩
        rw [← Finset.sum_div, hα1]
      have e2 : ∑ v ∈ T, (β v / 2) • (-vertexPoint Tr C x v, (-1 : ℝ)) =
          (-((1 / 2 : ℝ) • q), -(1 / 2)) := by
        rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, ← hβq]
        simp only [Prod.smul_mk, smul_eq_mul, mul_neg, mul_one, smul_neg, Finset.smul_sum,
          smul_smul, Finset.sum_neg_distrib]
        refine ⟨by congr 1; exact Finset.sum_congr rfl fun v _ => by ring_nf; rfl, ?_⟩
        rw [← Finset.sum_div, hβ1]
      rw [e1, e2, Prod.mk_add_mk, add_neg_cancel, add_neg_cancel]; rfl
  · intro h0
    refine ⟨posPart Tr C σ, negPart Tr C σ, Finset.disjoint_filter_filter_not _ _ _,
      Finset.filter_union_filter_not_eq _ _, fun v hv => (Finset.mem_filter.1 hv).2,
      fun v hv => (C.firstIndex_mem _).resolve_left (Finset.mem_filter.1 hv).2,
      hull_inter_of_capture Tr C x h0⟩

/-- **Remark 2.3**, the count. Let `A₀, …, A_M ⊆ S^{e+1}` be closed with `Aᵢ ∩ −Aᵢ = ∅` whose
copies `±Aᵢ` cover the sphere, let `x₀, …, x_M ∈ ℝᵉ` be generic (every Radon pair involves at
least `e + 2` points), and let `Σ` be a centrally symmetric triangulation of `S^{e+1}` that is
fine relative to the cover (no face has a vertex in `Aᵢ` and a vertex in `−Aᵢ`, both of first
index `i`). For a vertex `v` let `i_v` be the smallest `i` with `v ∈ Aᵢ ∪ (−Aᵢ)`. Then the
number of facets `σ` with a partition `σ = S ⊔ T`, `v ∈ A_{i_v}` for `v ∈ S`, `v ∈ −A_{i_v}` for
`v ∈ T` and `conv{x_{i_v} | v ∈ S} ∩ conv{x_{i_v} | v ∈ T} ≠ ∅`, is `2k` for an odd `k`.
Remark 2.3 of arXiv:2509.07247, with the hypothesis that `Σ` is fine relative to the cover. -/
theorem remark_2_3_count (hx : IsGeneric x) (hfine : C.IsFine Tr) :
    ∃ k, Odd k ∧ {σ : Finset V | Maximal (fun τ => τ ∈ Tr.K) σ ∧ ∃ S T : Finset V,
      Disjoint S T ∧ S ∪ T = σ ∧
      (∀ v ∈ S, Tr.h (vertex Tr.K v) ∈ C.A (C.firstIndex (Tr.h (vertex Tr.K v)))) ∧
      (∀ v ∈ T, -Tr.h (vertex Tr.K v) ∈ C.A (C.firstIndex (Tr.h (vertex Tr.K v)))) ∧
      (convexHull ℝ ((fun v => x (C.firstIndex (Tr.h (vertex Tr.K v)))) '' S) ∩
        convexHull ℝ ((fun v => x (C.firstIndex (Tr.h (vertex Tr.K v)))) '' T)).Nonempty}.ncard =
      2 * k := by
  have : Finite V := Tr.finite_vertices
  let : Fintype V := Fintype.ofFinite V
  have hodd : ∀ v, vertexLabel Tr C x (Tr.ι v) = -vertexLabel Tr C x v := fun v => by
    simp only [vertexLabel]
    rw [← PreAbstractSimplicialComplex.SimplicialMap.realizationMap_vertex, Tr.equivariant,
      C.label_neg]
  obtain ⟨k, hk, hc⟩ := theorem_2_2_of_finrank Tr (by simp) hodd
    (isGenericLabeling_vertexLabel Tr C x hx hfine)
  refine ⟨k, hk, ?_⟩
  rw [← hc]
  congr 1
  ext σ
  exact and_congr_right fun _ => partition_iff_capture Tr C x σ

end Remark23

end FanCovering
