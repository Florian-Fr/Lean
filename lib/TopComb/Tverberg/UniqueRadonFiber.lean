module

public import TopComb.Tverberg.RadonCore
public import TopComb.Basic.ProbabilitySimplex
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Convex.Topology

@[expose] public section

/-!
# The convex fiber of a unique Radon point

In the affine setting, the extreme points of the fiber of a unique Radon
point have pairwise disjoint supports. This gives a convex-geometric route
to the high-multiplicity Tverberg partition in Theorem 6 of
arXiv:2605.21305v2.
-/

noncomputable section
open Set Finset Module
open scoped BigOperators

namespace TopComb

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Nonnegative affine coefficients of a point in the image of the simplex. -/
def affineFiber (L : (Fin (n + 1) → ℝ) →ₗ[ℝ] E) (p : E) : Set (Fin (n + 1) → ℝ) :=
  {x | x ∈ Simplex n ∧ L x = p}

/-- A nonzero affine dependence gives a pair of normalized nonnegative coefficients
with disjoint supports and equal images. -/
theorem pos_neg_normalized_radon (L : (Fin (n + 1) → ℝ) →ₗ[ℝ] E)
    {w : Fin (n + 1) → ℝ} (hwn : w ≠ 0) (hws : ∑ i, w i = 0) (hwL : L w = 0) :
    (posMass w)⁻¹ • posCoords w ∈ Simplex n ∧
      (posMass w)⁻¹ • posCoords (-w) ∈ Simplex n ∧
      Disjoint (supp ((posMass w)⁻¹ • posCoords w)) (supp ((posMass w)⁻¹ • posCoords (-w))) ∧
      L ((posMass w)⁻¹ • posCoords w) = L ((posMass w)⁻¹ • posCoords (-w)) := by
  have hp := posMass_pos_of_sum_eq_zero hws hwn
  have heq : posCoords w - posCoords (-w) = w := by
    funext i
    simp only [posCoords, Pi.sub_apply, Pi.neg_apply]
    rcases le_total 0 (w i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith : -w i ≤ 0), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith : 0 ≤ -w i)]
      ring
  have hm : posMass w = posMass (-w) := by
    change ∑ i, posCoords w i = ∑ i, posCoords (-w) i
    exact sub_eq_zero.mp (by rw [← Finset.sum_sub_distrib]; simpa [← Pi.sub_apply, heq] using hws)
  have hL : L (posCoords w) = L (posCoords (-w)) := by
    apply sub_eq_zero.mp
    rw [← map_sub, heq, hwL]
  let a := (posMass w)⁻¹ • posCoords w
  let b := (posMass w)⁻¹ • posCoords (-w)
  have ha : a ∈ Simplex n := inv_posMass_smul_mem_Simplex hp
  have hb : b ∈ Simplex n := by
    rw [show b = (posMass (-w))⁻¹ • posCoords (-w) by rw [← hm]]
    exact inv_posMass_smul_mem_Simplex (hm ▸ hp)
  have hab : Disjoint (supp a) (supp b) := by
    rw [show b = (posMass (-w))⁻¹ • posCoords (-w) by rw [← hm]]
    exact (disjoint_posSupp_negSupp w).mono (supp_inv_posMass_smul_subset w)
      ((supp_inv_posMass_smul_subset (-w)).trans (posSupp_neg w).le)
  have hLa : L a = L b := by simp [a, b, hL]
  exact ⟨ha, hb, hab, hLa⟩

/-- A nonzero affine dependence whose Radon set is a singleton has both
normalized coefficient vectors in the fiber of the unique Radon point. -/
theorem pos_neg_normalized_mem_affineFiber (L : (Fin (n + 1) → ℝ) →ₗ[ℝ] E) {p : E}
    (huniq : radonPoints L ⊆ {p}) {w : Fin (n + 1) → ℝ}
    (hwn : w ≠ 0) (hws : ∑ i, w i = 0) (hwL : L w = 0) :
    (posMass w)⁻¹ • posCoords w ∈ affineFiber L p ∧
      (posMass w)⁻¹ • posCoords (-w) ∈ affineFiber L p := by
  obtain ⟨ha, hb, hab, hLa⟩ := pos_neg_normalized_radon L hwn hws hwL
  let a := (posMass w)⁻¹ • posCoords w
  let b := (posMass w)⁻¹ • posCoords (-w)
  have hr : L a ∈ radonPoints L := ⟨a, b, ha, hb, hab, rfl, hLa.symm, by simp⟩
  have hLa' : L a = p := huniq hr
  exact ⟨⟨ha, hLa'⟩, ⟨hb, hLa.symm.trans hLa'⟩⟩

/-- A normalized subweight of an extreme point of an affine fiber equals the
extreme point if the subweight has the same normalized image. -/
private theorem extreme_eq_normalized_subweight (L : (Fin (n + 1) → ℝ) →ₗ[ℝ] E)
    {p : E} {x w : Fin (n + 1) → ℝ} (hx : x ∈ (affineFiber L p).extremePoints ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsub : ∀ i, w i ≤ x i) (hr : 0 < ∑ i, w i)
    (hL : L w = (∑ i, w i) • p) :
    (∑ i, w i)⁻¹ • w = x := by
  let r := ∑ i, w i
  have hxS : x ∈ Simplex n := hx.1.1
  have hxp : L x = p := hx.1.2
  have hrle : r ≤ 1 := by
    rw [← hxS.2]
    exact Finset.sum_le_sum fun i _ => hsub i
  let a := r⁻¹ • w
  have ha : a ∈ affineFiber L p := by
    refine ⟨⟨fun i => mul_nonneg (inv_nonneg.mpr hr.le) (hw i), ?_⟩, ?_⟩
    · simp only [a, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact inv_mul_cancel₀ hr.ne'
    · simp only [a, map_smul, hL, ← mul_smul]
      change (r⁻¹ * r) • p = p
      rw [inv_mul_cancel₀ hr.ne', one_smul]
  by_cases hre : r = 1
  · have hs : ∑ i, (x i - w i) = 0 := by rw [Finset.sum_sub_distrib, hxS.2, show ∑ i, w i = 1 from hre, sub_self]
    have he : w = x := funext fun i =>
      sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sub_nonneg.mpr (hsub i)).mp hs i
        (mem_univ i)) |>.symm
    simpa [a, show ∑ i, w i = 1 from hre] using he
  · have hrlt : r < 1 := lt_of_le_of_ne hrle hre
    have hnr : 1 - r ≠ 0 := (sub_pos.mpr hrlt).ne'
    have hr0 : r ≠ 0 := hr.ne'
    let b := (1 - r)⁻¹ • (x - w)
    have hbs : ∑ i, (x i - w i) = 1 - r := by rw [Finset.sum_sub_distrib, hxS.2]
    have hb : b ∈ affineFiber L p := by
      refine ⟨⟨fun i => mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hrle)) (sub_nonneg.mpr (hsub i)), ?_⟩, ?_⟩
      · simp only [b, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, ← Finset.mul_sum, hbs]
        exact inv_mul_cancel₀ hnr
      · simp only [b, map_smul, map_sub, hxp, hL]
        change (1 - r)⁻¹ • (p - r • p) = p
        have hp' : p - r • p = (1 - r) • p := by rw [sub_smul, one_smul]
        rw [hp', smul_smul, inv_mul_cancel₀ hnr, one_smul]
    have hxseg : x ∈ openSegment ℝ a b := by
      refine ⟨r, 1 - r, hr, sub_pos.mpr hrlt, by ring, ?_⟩
      change r • (r⁻¹ • w) + (1 - r) • ((1 - r)⁻¹ • (x - w)) = x
      rw [smul_smul, smul_smul, mul_inv_cancel₀ hr0, mul_inv_cancel₀ hnr, one_smul, one_smul]
      abel
    exact hx.2 ha hb hxseg

/-- Distinct extreme points of the fiber of a unique Radon point have disjoint
supports. -/
theorem disjoint_supp_of_extreme_affineFiber (L : (Fin (n + 1) → ℝ) →ₗ[ℝ] E)
    {p : E} (huniq : radonPoints L ⊆ {p})
    {x y : Fin (n + 1) → ℝ} (hx : x ∈ (affineFiber L p).extremePoints ℝ)
    (hy : y ∈ (affineFiber L p).extremePoints ℝ) (hxy : x ≠ y) :
    Disjoint (supp x) (supp y) := by
  let w := x - y
  have hws : ∑ i, w i = 0 := by simp [w, Finset.sum_sub_distrib, hx.1.1.2, hy.1.1.2]
  have hwL : L w = 0 := by simp [w, hx.1.2, hy.1.2]
  have hwn : w ≠ 0 := sub_ne_zero.mpr hxy
  have hneg : -w ≠ 0 := neg_ne_zero.mpr hwn
  have hns : ∑ i, (-w) i = 0 := by simp [Finset.sum_neg_distrib, hws]
  have hnL : L (-w) = 0 := by simp [hwL]
  obtain ⟨ha, -⟩ := pos_neg_normalized_mem_affineFiber L huniq hwn hws hwL
  obtain ⟨hb, -⟩ := pos_neg_normalized_mem_affineFiber L huniq hneg hns hnL
  have hmass := posMass_pos_of_sum_eq_zero hws hwn
  have hmass' := posMass_pos_of_sum_eq_zero hns hneg
  have hLa : L (posCoords w) = posMass w • p := by
    rw [← ha.2, map_smul, smul_smul, mul_inv_cancel₀ hmass.ne', one_smul]
  have hLb : L (posCoords (-w)) = posMass (-w) • p := by
    rw [← hb.2, map_smul, smul_smul, mul_inv_cancel₀ hmass'.ne', one_smul]
  have hxa : (posMass w)⁻¹ • posCoords w = x :=
    extreme_eq_normalized_subweight L hx (fun i => le_max_right _ _)
      (fun i => max_le (sub_le_self _ (hy.1.1.1 i)) (hx.1.1.1 i)) hmass hLa
  have hyb : (posMass (-w))⁻¹ • posCoords (-w) = y :=
    extreme_eq_normalized_subweight L hy (fun i => le_max_right _ _)
      (fun i => max_le (by change -(x i - y i) ≤ y i; linarith [hx.1.1.1 i]) (hy.1.1.1 i)) hmass' hLb
  rw [← hxa, ← hyb]
  exact (disjoint_posSupp_negSupp w).mono (supp_inv_posMass_smul_subset w)
    ((supp_inv_posMass_smul_subset (-w)).trans (posSupp_neg w).le)


/-- The augmented linear map of vertex weights; its kernel is the space
of affine dependencies. -/
def augmentedWeightMap (L : (Fin (n + 1) → ℝ) →ₗ[ℝ] E) :
    (Fin (n + 1) → ℝ) →ₗ[ℝ] (E × ℝ) :=
  L.prod (∑ i, LinearMap.proj i)

theorem augmentedWeightMap_apply (L : (Fin (n + 1) → ℝ) →ₗ[ℝ] E)
    (w : Fin (n + 1) → ℝ) :
    augmentedWeightMap L w = (L w, ∑ i, w i) := by
  simp [augmentedWeightMap]

/-- All affine dependencies belong to the span of the fiber of a unique Radon
point. -/
theorem affineDependence_le_span_affineFiber (L : (Fin (n + 1) → ℝ) →ₗ[ℝ] E)
    {p : E} (huniq : radonPoints L ⊆ {p}) :
    (augmentedWeightMap L).ker ≤ Submodule.span ℝ (affineFiber L p) := by
  intro w hw
  by_cases hw0 : w = 0
  · rw [hw0]; exact Submodule.zero_mem _
  have h : (L w, ∑ i, w i) = 0 := by
    rw [← augmentedWeightMap_apply]
    exact LinearMap.mem_ker.mp hw
  have hwL : L w = 0 := congrArg Prod.fst h
  have hws : ∑ i, w i = 0 := congrArg Prod.snd h
  obtain ⟨ha, hb⟩ := pos_neg_normalized_mem_affineFiber L huniq hw0 hws hwL
  let r := posMass w
  have hr := posMass_pos_of_sum_eq_zero hws hw0
  have hdecomp : r • (r⁻¹ • posCoords w - r⁻¹ • posCoords (-w)) = w := by
    rw [smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ (show r ≠ 0 from hr.ne'), one_smul, one_smul]
    funext i
    simp only [Pi.sub_apply, Pi.neg_apply, posCoords]
    rcases le_total 0 (w i) with hh | hh
    · rw [max_eq_left hh, max_eq_right (by linarith : -w i ≤ 0), sub_zero]
    · rw [max_eq_right hh, max_eq_left (by linarith : 0 ≤ -w i)]
      ring
  rw [← hdecomp]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span ha) (Submodule.subset_span hb))

/-- The affine fiber of a unique Radon point contains at least one more than
the nullity of the augmented linear map many weight vectors with pairwise
disjoint supports (in particular giving a common Tverberg point). -/
theorem exists_disjoint_affineFiber_of_unique_radon
    (L : (Fin (n + 1) → ℝ) →ₗ[ℝ] E) {p : E}
    (hp : p ∈ radonPoints L) (huniq : radonPoints L ⊆ {p}) :
    ∃ a : Fin (finrank ℝ (augmentedWeightMap L).ker + 1) → Fin (n + 1) → ℝ,
      (∀ i, a i ∈ affineFiber L p) ∧
      ∀ i j, i ≠ j → Disjoint (supp (a i)) (supp (a j)) := by
  classical
  let S := affineFiber L p
  let T := S.extremePoints ℝ
  have hScomp : IsCompact S := by
    apply (isCompact_Simplex n).of_isClosed_subset
    · exact (isCompact_Simplex n).isClosed.inter
        (isClosed_eq L.continuous_of_finiteDimensional continuous_const)
    · exact fun x hx => hx.1
  have hSconv : Convex ℝ S := by
    have hS : S = Simplex n ∩ L ⁻¹' ({p} : Set E) := rfl
    rw [hS]
    exact (convex_simplex (Fin (n + 1))).inter ((convex_singleton p).linear_preimage L)
  have hdisj (x y : T) (hne : x ≠ y) : Disjoint (supp x.1) (supp y.1) :=
    disjoint_supp_of_extreme_affineFiber L huniq x.2 y.2 (fun h => hne (Subtype.ext h))
  have hsupport (x : T) : (supp x.1).Nonempty :=
    supp_nonempty_of_mem_Simplex x.2.1.1
  choose i hi using hsupport
  have hiinj : Function.Injective i := by
    intro x y he
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj x y hne) (hi x) (he ▸ hi y)
  have : Finite T := Finite.of_injective i hiinj
  have hTfinite : T.Finite := Set.toFinite T
  have hconv : convexHull ℝ T = S := by
    rw [← closure_convexHull_extremePoints hScomp hSconv, (hTfinite.isClosed_convexHull ℝ).closure_eq]
  have hspan : Submodule.span ℝ S = Submodule.span ℝ T := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rw [← hconv]
      exact convexHull_min Submodule.subset_span (Submodule.span ℝ T).convex
    · exact Submodule.span_mono extremePoints_subset
  have hK : (augmentedWeightMap L).ker < Submodule.span ℝ S := by
    refine lt_of_le_of_ne (affineDependence_le_span_affineFiber L huniq) ?_
    intro he
    obtain ⟨x, y, hx, hy, hd, hxp, hyp, -⟩ := hp
    have hxmem : x ∈ Submodule.span ℝ S := Submodule.subset_span ⟨hx, hxp⟩
    rw [← he] at hxmem
    have hh := congrArg Prod.snd (LinearMap.mem_ker.mp hxmem)
    rw [augmentedWeightMap_apply] at hh
    exact one_ne_zero (hx.2.symm.trans hh)
  have hdim : finrank ℝ (augmentedWeightMap L).ker + 1 ≤ finrank ℝ (Submodule.span ℝ T) := by
    rw [← hspan]
    exact Submodule.finrank_lt_finrank_of_lt hK
  let : Fintype T := Fintype.ofFinite T
  have hcount : finrank ℝ (augmentedWeightMap L).ker + 1 ≤ Fintype.card T :=
    hdim.trans (by simpa using finrank_span_le_card (R := ℝ) T)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin (finrank ℝ (augmentedWeightMap L).ker + 1)) (β := T) (by simpa using hcount)
  exact ⟨fun j => (e j).1, fun j => (e j).2.1, fun j j' hj => hdisj (e j) (e j') (e.injective.ne hj)⟩

end TopComb
