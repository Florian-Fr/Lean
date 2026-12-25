module

public import TopComb.Polytope.Surjective
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Convex

@[expose] public section

/-!
# The very colorful Carathéodory theorem

Let `A_i`, `i ∈ ι`, be nonempty sets in a real vector space of dimension `d`, `|ι| ≥ d + 1`.

* `exists_mem_convexHull_range_of_pairwise`: if `x` lies in the convex hull of `A_i ∪ A_j` for all
  `i ≠ j`, there are points `z_i ∈ A_i` with `x` in the convex hull of `{z_i}`. This is the
  theorem of J. L. Arocha, I. Bárány, J. Bracho, R. Fabila and L. Montejano, *Very colorful
  theorems* (2009), and of A. Holmsen, J. Pach and H. Tverberg, *Points surrounding the origin*
  (2008). It contains the colorful Carathéodory theorem of I. Bárány, *A generalization of
  Carathéodory's theorem* (1982), where `x ∈ conv A_i` for all `i`.
* `exists_mem_convexHull_insert_range`: for only `d` sets with `x ∈ conv A_i`, and any point `v`,
  there are points `z_i ∈ A_i` with `x ∈ conv {v, z_1, …, z_d}` (Bárány 1982).
* `card_le_card_filter_mem_convexHull_range`: consequently, a point in the convex hulls of all sets
  but `A_i` lies in at least `|A_i|` rainbow simplices.
* `exists_mem_span_nnreal_range`: the version for convex cones: if `x` is a nonnegative
  combination of elements of `A_i` for each of `d` sets `A_i`, it is a nonnegative combination of
  points `z_i ∈ A_i` (Bárány 1982).

## Proof of the very colorful theorem

Let `x = 0` and let the sets be finite. Choose `z_i ∈ A_i` such that the point `z` of `conv {z_i}`
closest to `0` has minimal norm, and suppose `z ≠ 0`. Write `z` as a positive combination of
affinely independent points `z_k`, `k ∈ K`. They lie in the hyperplane `⟨z, ·⟩ = |z|²`. If a color
`i` is not used, `⟨z, ·⟩ ≥ |z|²` on `A_i`, as otherwise exchanging `z_i` would give a closer point.
So exactly one color `i₀` is not used, the `z_k` are a basis, and every `A_k` contains a point
`w_k` with `⟨z, w_k⟩ ≤ 0`. By the linear complementarity problem `exists_complementary`, which
follows from Brouwer's fixed point theorem, there are nonnegative `s_k, t_k, r, τ` with
`s_k t_k = 0`, `r τ = 0`, `(r, s) ≠ 0` and `∑ t_k z_k + ∑ s_k w_k + r z_{i₀} = τ z`. If `τ = 0` this
puts `0` in a rainbow hull. If `τ > 0` then `r = 0`, and the inner product with `z` shows that a
multiple `c z` with `c < 1` lies in a rainbow hull, contradicting the choice of `z`.
-/

noncomputable section

open Set Module Finset
open scoped RealInnerProductSpace

namespace TopComb

namespace VeryColorful

section Complementarity

variable {κ : Type*} [Fintype κ]

/-- A continuous vector field on a compact convex set `K` has a point `x ∈ K` with
`⟪g x, y - x⟫ ≥ 0` for all `y ∈ K` (Hartman–Stampacchia). -/
theorem exists_forall_inner_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K) (hc : Convex ℝ K) (hne : K.Nonempty)
    {g : E → E} (hg : Continuous g) : ∃ x ∈ K, ∀ y ∈ K, 0 ≤ ⟪g x, y - x⟫ := by
  have hcont : ContinuousOn (fun x => Polytope.nearestPt K (x - g x)) K :=
    ((Polytope.continuous_nearestPt hne hK.isClosed hc).comp
      (continuous_id.sub hg)).continuousOn
  obtain ⟨x, hx, hfix⟩ :=
    TauCeti.brouwerFixedPoint_compactConvex_continuousOn hK hc hne hcont
      fun x _ => Polytope.nearestPt_mem hne hK.isClosed hc _
  refine ⟨x, hx, fun y hy => ?_⟩
  have h := Polytope.inner_sub_nearestPt_le_zero hne hK.isClosed hc (x - g x) hy
  rw [show Polytope.nearestPt K (x - g x) = x from hfix] at h
  have e : x - g x - x = -g x := by abel
  rw [e, inner_neg_left] at h
  linarith

/-- A homogeneous linear complementarity problem: for a matrix `M` and a vector `q` there are
`r, τ ≥ 0` and `s ≥ 0` with `r + ∑ s = 1`, `r τ = 0`, `M s + r q + τ 1 ≥ 0`, and every coordinate
of `s` or of this vector vanishes. -/
theorem exists_complementary_matrix (M : κ → κ → ℝ) (q : κ → ℝ) :
    ∃ (r τ : ℝ) (s : κ → ℝ), 0 ≤ r ∧ 0 ≤ τ ∧ (∀ k, 0 ≤ s k) ∧ r + ∑ k, s k = 1 ∧ r * τ = 0 ∧
      ∀ k, 0 ≤ ∑ j, M k j * s j + r * q k + τ ∧
        s k * (∑ j, M k j * s j + r * q k + τ) = 0 := by
  classical
  let E := EuclideanSpace ℝ (Option κ)
  let e : (Option κ → ℝ) →L[ℝ] E := (EuclideanSpace.equiv (Option κ) ℝ).symm.toContinuousLinearMap
  let K : Set E := convexHull ℝ (Set.range fun o : Option κ => e (Pi.single o 1))
  have hK : ∀ x ∈ K, (∀ o, 0 ≤ x o) ∧ ∑ o, x o = 1 := by
    have hc : Convex ℝ {x : E | (∀ o, 0 ≤ x o) ∧ ∑ o, x o = 1} := by
      intro x hx y hy a b ha hb hab
      refine ⟨fun o => add_nonneg (mul_nonneg ha (hx.1 o)) (mul_nonneg hb (hy.1 o)), ?_⟩
      change ∑ o, (a * x o + b * y o) = 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx.2, hy.2, mul_one,
        mul_one, hab]
    refine fun x hx => convexHull_min ?_ hc hx
    rintro _ ⟨o, rfl⟩
    refine ⟨fun o' => ?_, ?_⟩
    · change 0 ≤ (Pi.single o 1 : Option κ → ℝ) o'
      rw [Pi.single_apply]
      split_ifs <;> norm_num
    · change ∑ o', (Pi.single o 1 : Option κ → ℝ) o' = 1
      simp
  let G : E → Option κ → ℝ := fun x o => o.elim 0 fun k => ∑ j, M k j * x (some j) + x none * q k
  have hG : Continuous fun x => e (G x) := by
    refine e.continuous.comp (continuous_pi fun o => ?_)
    have hp : ∀ o, Continuous fun x : E => x o := fun o =>
      (EuclideanSpace.proj (𝕜 := ℝ) o).continuous
    rcases o with _ | k
    · exact continuous_const
    · exact (continuous_finsetSum _ fun j _ => continuous_const.mul (hp (some j))).add
        ((hp none).mul continuous_const)
  obtain ⟨x, hxK, hx⟩ := exists_forall_inner_nonneg
    ((Set.finite_range _).isCompact_convexHull (𝕜 := ℝ)) (convex_convexHull ℝ _)
    (convexHull_nonempty_iff.2 (Set.range_nonempty _)) (K := K) hG
  set x' : Option κ → ℝ := fun o => x o with hx'def
  have hx' : (∀ o, 0 ≤ x' o) ∧ ∑ o, x' o = 1 := hK x hxK
  set c : Option κ → ℝ := G x with hc
  have hin : ∀ y : E, ⟪e c, y⟫ = ∑ o, c o * y o := by
    intro y
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun o _ => by
      simp only [RCLike.inner_apply, conj_trivial]
      exact mul_comm _ _
  set θ := ∑ o, c o * x' o with hθ
  have hmin : ∀ o, θ ≤ c o := by
    intro o
    have h := hx _ (subset_convexHull ℝ _ ⟨o, rfl⟩)
    rw [inner_sub_right, hin, hin] at h
    have h1 : ∑ o', c o' * (e (Pi.single o 1)) o' = c o := by
      change ∑ o', c o' * (Pi.single o 1 : Option κ → ℝ) o' = c o
      simp [Pi.single_apply]
    linarith
  have hzero : ∀ o, x' o * (c o - θ) = 0 := by
    have hs : ∑ o, x' o * (c o - θ) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hx'.2, one_mul]
      rw [hθ, sub_eq_zero]
      exact Finset.sum_congr rfl fun o _ => mul_comm _ _
    exact fun o => (Finset.sum_eq_zero_iff_of_nonneg fun o _ =>
      mul_nonneg (hx'.1 o) (sub_nonneg.2 (hmin o))).1 hs o (Finset.mem_univ o)
  have hcn : c none = 0 := rfl
  have hcs : ∀ k, c (some k) = ∑ j, M k j * x' (some j) + x' none * q k := fun k => rfl
  refine ⟨x' none, -θ, fun k => x' (some k), hx'.1 _, ?_, fun k => hx'.1 _, ?_, ?_, fun k => ?_⟩
  · have := hmin none
    rw [hcn] at this
    linarith
  · rw [← Fintype.sum_option]
    exact hx'.2
  · have := hzero none
    rwa [hcn, zero_sub] at this
  · have h1 := hmin (some k)
    have h2 := hzero (some k)
    rw [hcs] at h1 h2
    exact ⟨by linarith, h2⟩

/-- Vector form of `exists_complementary_matrix`. Let `v` be a basis of `E` and `p` a combination
of the `v k` with positive coefficients. For all vectors `w k` and `a` there are nonnegative
`r, τ, s k, t k` with `r + ∑ s = 1`, `r τ = 0`, `s k * t k = 0` and
`∑ t k • v k + ∑ s k • w k + r • a = τ • p`. -/
theorem exists_complementary {E : Type*} [AddCommGroup E] [Module ℝ E] (v : Basis κ ℝ E)
    {l : κ → ℝ} (hl : ∀ k, 0 < l k) (w : κ → E) (a : E) :
    ∃ (r τ : ℝ) (s t : κ → ℝ), 0 ≤ r ∧ 0 ≤ τ ∧ (∀ k, 0 ≤ s k) ∧ (∀ k, 0 ≤ t k) ∧
      r + ∑ k, s k = 1 ∧ r * τ = 0 ∧ (∀ k, s k * t k = 0) ∧
      ∑ k, t k • v k + ∑ k, s k • w k + r • a = τ • ∑ k, l k • v k := by
  obtain ⟨r, τ, s, hr, hτ, hs, hsum, hrτ, h⟩ := exists_complementary_matrix
    (fun k j => -(v.repr (w j) k) / l k) (fun k => -(v.repr a k) / l k)
  set y : κ → ℝ := fun k => ∑ j, -(v.repr (w j) k) / l k * s j + r * (-(v.repr a k) / l k) + τ
  have hy : ∀ k, l k * y k = τ * l k - ∑ j, s j * v.repr (w j) k - r * v.repr a k := by
    intro k
    have h0 := (hl k).ne'
    simp only [y, mul_add, Finset.mul_sum]
    have h1 : ∀ j, l k * (-(v.repr (w j) k) / l k * s j) = -(s j * v.repr (w j) k) := by
      intro j; field_simp
    have h2 : l k * (r * (-(v.repr a k) / l k)) = -(r * v.repr a k) := by field_simp
    simp only [h1, h2, Finset.sum_neg_distrib]
    ring
  refine ⟨r, τ, s, fun k => l k * y k, hr, hτ, hs, fun k => mul_nonneg (hl k).le (h k).1, hsum,
    hrτ, fun k => ?_, ?_⟩
  · have := (h k).2
    linear_combination l k * this
  · classical
    refine v.repr.injective (Finsupp.ext fun i => ?_)
    have h1 : ∀ k, (Finsupp.single k (1 : ℝ)) i = if k = i then 1 else 0 := fun k =>
      Finsupp.single_apply
    simp only [map_add, map_sum, map_smul, Basis.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.finsetSum_apply, smul_eq_mul, h1, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, hy]
    ring

end Complementarity

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If `z` is a point of least norm of a convex set, the set lies in the half-space
`⟪z, ·⟫ ≥ ‖z‖ ^ 2`. -/
theorem sq_le_inner_of_forall_norm_le {S : Set E} (hS : Convex ℝ S) {z : E} (hz : z ∈ S)
    (hmin : ∀ y ∈ S, ‖z‖ ≤ ‖y‖) {y : E} (hy : y ∈ S) : ‖z‖ ^ 2 ≤ ⟪z, y⟫ := by
  have h : ‖(0 : E) - z‖ = ⨅ w : S, ‖(0 : E) - w‖ := by
    have : Nonempty S := ⟨⟨z, hz⟩⟩
    simp only [zero_sub, norm_neg]
    exact le_antisymm (le_ciInf fun w => hmin w w.2)
      (ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ (⟨z, hz⟩ : S))
  have h1 := (norm_eq_iInf_iff_real_inner_le_zero hS hz).1 h y hy
  rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at h1
  linarith

/-- The very colorful Carathéodory theorem for finite sets, the point `0` and exactly `d + 1`
colors. -/
theorem exists_zero_mem_of_finset [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι = finrank ℝ E + 1) (A : ι → Finset E) (hne : ∀ i, (A i).Nonempty)
    (hA : ∀ i j, i ≠ j → (0 : E) ∈ convexHull ℝ (A i ∪ A j : Set E)) :
    ∃ z : ι → E, (∀ i, z i ∈ A i) ∧ (0 : E) ∈ convexHull ℝ (Set.range z) := by
  classical
  have hιne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  let R := (∀ i, A i)
  have : Nonempty R := ⟨fun i => ⟨_, (hne i).choose_spec⟩⟩
  -- the closest points of the rainbow hulls
  have hclose : ∀ f : ι → E, ∃ z ∈ convexHull ℝ (Set.range f),
      ∀ y ∈ convexHull ℝ (Set.range f), ‖z‖ ≤ ‖y‖ := fun f =>
    ((Set.finite_range f).isCompact_convexHull (𝕜 := ℝ)).exists_isMinOn
      (convexHull_nonempty_iff.2 (Set.range_nonempty f)) continuous_norm.continuousOn
  let pt : R → ι → E := fun f i => f i
  choose N hN hNmin using fun f : R => hclose (pt f)
  obtain ⟨f, hf⟩ := Finite.exists_min fun f : R => ‖N f‖
  set z := N f with hz
  have hglob : ∀ (g : ι → E), (∀ i, g i ∈ A i) → ∀ y ∈ convexHull ℝ (Set.range g), ‖z‖ ≤ ‖y‖ :=
    fun g hg y hy => (hf fun i => ⟨g i, hg i⟩).trans (hNmin (fun i => ⟨g i, hg i⟩) y hy)
  by_cases hz0 : z = 0
  · exact ⟨pt f, fun i => (f i).2, hz0 ▸ hN f⟩
  exfalso
  have hzpos : 0 < ‖z‖ ^ 2 := by positivity
  -- a minimal representation of the closest point
  obtain ⟨κ, _, b, l, hbf, hbi, hl, hl1, hlz⟩ := eq_pos_convex_span_of_mem_convexHull (hN f)
  change ∑ k, l k • b k = z at hlz
  have hcol : ∀ k, ∃ i, pt f i = b k := fun k => hbf ⟨k, rfl⟩
  choose c hc using hcol
  have hcinj : Function.Injective c := fun k k' h => hbi.injective (by rw [← hc, ← hc, h])
  have hhalf : ∀ i, ‖z‖ ^ 2 ≤ ⟪z, pt f i⟫ := fun i =>
    sq_le_inner_of_forall_norm_le (convex_convexHull ℝ _) (hN f) (hNmin f)
      (subset_convexHull ℝ _ ⟨i, rfl⟩)
  have hbz : ∀ k, ⟪z, b k⟫ = ‖z‖ ^ 2 := by
    have h0 : ∑ k, l k * (⟪z, b k⟫ - ‖z‖ ^ 2) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hl1, one_mul]
      rw [← real_inner_self_eq_norm_sq]
      nth_rewrite 3 [← hlz]
      rw [inner_sum, sub_eq_zero]
      exact Finset.sum_congr rfl fun k _ => (real_inner_smul_right _ _ _).symm
    have hnn : ∀ k ∈ Finset.univ, 0 ≤ l k * (⟪z, b k⟫ - ‖z‖ ^ 2) := fun k _ =>
      mul_nonneg (hl k).le (sub_nonneg.2 (hc k ▸ hhalf (c k)))
    intro k
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0 k (Finset.mem_univ k)
    linarith [(mul_eq_zero.1 this).resolve_left (hl k).ne']
  have hbli : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hs : ∑ k, g k = 0 := by
      have h := congrArg (fun y => ⟪z, y⟫) hg
      simp only [inner_sum, real_inner_smul_right, hbz, inner_zero_right, ← Finset.sum_mul] at h
      exact (mul_eq_zero.1 h).resolve_right hzpos.ne'
    exact fun k => hbi Finset.univ g hs (by
      rw [Finset.weightedVSub_eq_linear_combination _ hs, hg]) k (Finset.mem_univ k)
  -- a color that is not used lies beyond the hyperplane through the closest point
  have hbeyond : ∀ i, (∀ k, c k ≠ i) → ∀ y ∈ A i, ‖z‖ ^ 2 ≤ ⟪z, y⟫ := by
    intro i hi y hy
    set g := Function.update (pt f) i y with hg
    have hgA : ∀ j, g j ∈ A j := by
      intro j
      by_cases hj : j = i
      · subst hj; rw [hg, Function.update_self]; exact hy
      · rw [hg, Function.update_of_ne hj]; exact (f j).2
    have hzg : z ∈ convexHull ℝ (Set.range g) := by
      rw [← hlz]
      refine (convex_convexHull ℝ _).sum_mem (fun k _ => (hl k).le) hl1 fun k _ =>
        subset_convexHull ℝ _ ⟨c k, ?_⟩
      rw [hg, Function.update_of_ne (hi k), hc]
    exact sq_le_inner_of_forall_norm_le (convex_convexHull ℝ _) hzg (hglob g hgA)
      (subset_convexHull ℝ _ ⟨i, by rw [hg, Function.update_self]⟩)
  have hsep : ∀ S : Set E, (∀ y ∈ S, 0 < ⟪z, y⟫) → (0 : E) ∉ convexHull ℝ S := by
    intro S hS h0
    have hsub : convexHull ℝ S ⊆ {y | 0 < ⟪z, y⟫} :=
      convexHull_min hS (convex_halfSpace_gt (innerSL ℝ z).isLinear 0)
    simpa using hsub h0
  have hcard : Fintype.card κ ≤ finrank ℝ E := hbli.fintype_card_le_finrank
  obtain ⟨i₀, hi₀⟩ : ∃ i, ∀ k, c k ≠ i := by
    by_contra h
    push Not at h
    have := Fintype.card_le_of_surjective c h
    omega
  have hsurj : ∀ i, i ≠ i₀ → ∃ k, c k = i := by
    intro i hi
    by_contra h
    push Not at h
    refine hsep _ ?_ (hA i i₀ hi)
    rintro y (hy | hy)
    · exact hzpos.trans_le (hbeyond i h y hy)
    · exact hzpos.trans_le (hbeyond i₀ hi₀ y hy)
  have hcard' : Fintype.card κ = finrank ℝ E := by
    have h1 : Fintype.card {i // i ≠ i₀} ≤ Fintype.card κ :=
      Fintype.card_le_of_surjective (fun k => (⟨c k, hi₀ k⟩ : {i // i ≠ i₀})) fun i =>
        (hsurj i.1 i.2).imp fun k hk => Subtype.ext hk
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq] at h1
    omega
  have : ∀ k, ∃ w ∈ A (c k), ⟪z, w⟫ ≤ 0 := by
    intro k
    by_contra h
    push Not at h
    refine hsep _ ?_ (hA (c k) i₀ (hi₀ k))
    rintro y (hy | hy)
    · exact h y hy
    · exact hzpos.trans_le (hbeyond i₀ hi₀ y hy)
  choose w hwA hw using this
  have hκ : Nonempty κ := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hl1
  let B : Basis κ ℝ E := basisOfLinearIndependentOfCardEqFinrank hbli hcard'
  have hB : ∀ k, B k = b k := fun k =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hbli hcard') k
  obtain ⟨r, τ, s, t, hr, hτ, hs, ht, hsum, hrτ, hst, heq⟩ :=
    exists_complementary B hl w (pt f i₀)
  simp only [hB, hlz] at heq
  -- the rainbow set containing a multiple of `z`
  let g : ι → E := fun i => if h : ∃ k, c k = i then
    (if 0 < s h.choose then w h.choose else b h.choose) else pt f i₀
  have hgc : ∀ k, g (c k) = if 0 < s k then w k else b k := by
    intro k
    have h : ∃ k', c k' = c k := ⟨k, rfl⟩
    have h' : h.choose = k := hcinj h.choose_spec
    simp only [g, dite_eq_left h, h']
  have hg0 : g i₀ = pt f i₀ := by
    have h : ¬ ∃ k, c k = i₀ := by push Not; exact hi₀
    simp only [g, dite_eq_right h]
  have hgA : ∀ i, g i ∈ A i := by
    intro i
    by_cases hi : i = i₀
    · subst hi; rw [hg0]; exact (f i).2
    · obtain ⟨k, rfl⟩ := hsurj i hi
      rw [hgc]
      split_ifs
      · exact hwA k
      · exact hc k ▸ (f (c k)).2
  have hterm : ∀ k, (s k + t k) • g (c k) = t k • b k + s k • w k := by
    intro k
    rw [hgc]
    split_ifs with h
    · rw [(mul_eq_zero.1 (hst k)).resolve_left h.ne', add_zero, zero_smul, zero_add]
    · rw [le_antisymm (not_lt.1 h) (hs k), zero_add, zero_smul, add_zero]
  set U := r + ∑ k, (s k + t k) with hU
  have hUs : U = 1 + ∑ k, t k := by rw [hU, Finset.sum_add_distrib, ← hsum]; ring
  have hTnn : 0 ≤ ∑ k, t k := Finset.sum_nonneg fun k _ => ht k
  have hU0 : 0 < U := by linarith
  have hmem : (τ / U) • z ∈ convexHull ℝ (Set.range g) := by
    have h1 : (τ / U) • z = (r / U) • g i₀ + ∑ k, ((s k + t k) / U) • g (c k) := by
      rw [div_eq_inv_mul, mul_smul, ← heq, hg0, div_eq_inv_mul, mul_smul]
      simp only [div_eq_inv_mul, mul_smul, hterm]
      rw [← Finset.smul_sum, ← smul_add, Finset.sum_add_distrib]
      congr 1
      abel
    rw [h1]
    have := (convex_convexHull ℝ (Set.range g)).sum_mem (t := (Finset.univ : Finset (Option κ)))
      (w := fun o => o.elim (r / U) fun k => (s k + t k) / U)
      (z := fun o => o.elim (g i₀) fun k => g (c k)) ?_ ?_ ?_
    · simpa [Fintype.sum_option] using this
    · rintro (_ | k) -
      · exact div_nonneg hr hU0.le
      · exact div_nonneg (add_nonneg (hs k) (ht k)) hU0.le
    · rw [Fintype.sum_option]
      simp only [Option.elim_none, Option.elim_some]
      rw [← Finset.sum_div, ← add_div, ← hU, div_self hU0.ne']
    · rintro (_ | k) - <;> exact subset_convexHull ℝ _ ⟨_, rfl⟩
  have h1 := hglob g hgA _ hmem
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg hτ hU0.le)] at h1
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have h2 : U ≤ τ := by
    have : 1 ≤ τ / U := le_of_mul_le_mul_right (by rwa [one_mul]) hzn
    rwa [one_le_div hU0] at this
  have hr0 : r = 0 := (mul_eq_zero.1 hrτ).resolve_right (hU0.trans_le h2).ne'
  have h3 := congrArg (fun y => ⟪z, y⟫) heq
  simp only [hr0, zero_smul, add_zero, inner_add_right, inner_sum, real_inner_smul_right, hbz,
    ← Finset.sum_mul, real_inner_self_eq_norm_sq] at h3
  have h4 : ∑ k, s k * ⟪z, w k⟫ ≤ 0 :=
    Finset.sum_nonpos fun k _ => mul_nonpos_of_nonneg_of_nonpos (hs k) (hw k)
  have h5 : τ * ‖z‖ ^ 2 ≤ (∑ k, t k) * ‖z‖ ^ 2 := by linarith
  have h6 := le_of_mul_le_mul_right h5 hzpos
  linarith

end Euclidean

end VeryColorful

open VeryColorful

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- **The very colorful Carathéodory theorem** (J. L. Arocha, I. Bárány, J. Bracho, R. Fabila and
L. Montejano, *Very colorful theorems*, 2009; A. Holmsen, J. Pach and H. Tverberg, *Points
surrounding the origin*, 2008): let `A i`, `i ∈ ι`, be at least `d + 1` nonempty subsets of a real
vector space of dimension `d`. If `x` lies in the convex hull of `A i ∪ A j` for all `i ≠ j`, then
there are points `z i ∈ A i` such that `x` lies in the convex hull of the `z i`. -/
theorem exists_mem_convexHull_range_of_pairwise {ι : Type*} [Fintype ι]
    (hι : finrank ℝ V + 1 ≤ Fintype.card ι) (A : ι → Set V) (hne : ∀ i, (A i).Nonempty) {x : V}
    (hA : ∀ i j, i ≠ j → x ∈ convexHull ℝ (A i ∪ A j)) :
    ∃ z : ι → V, (∀ i, z i ∈ A i) ∧ x ∈ convexHull ℝ (Set.range z) := by
  classical
  -- coordinates with `x = 0`
  let E := EuclideanSpace ℝ (Fin (finrank ℝ V))
  let e : V ≃ₗ[ℝ] E := (Module.finBasis ℝ V).equivFun.trans
    (EuclideanSpace.equiv (Fin (finrank ℝ V)) ℝ).symm.toLinearEquiv
  have hE : finrank ℝ E = finrank ℝ V := by simp [E]
  let φ : V →ᵃ[ℝ] E := e.toLinearMap.toAffineMap.comp (AffineMap.id ℝ V - AffineMap.const ℝ V x)
  have hφ : ∀ y, φ y = e (y - x) := fun y => rfl
  have hφx : φ x = 0 := by rw [hφ, sub_self, map_zero]
  have hφi : Function.Injective φ := fun y y' h => by
    rw [hφ, hφ] at h
    exact sub_left_injective (e.injective h)
  -- finite subsets
  choose a ha using hne
  have hfin : ∀ i j, ∃ F : Finset V, ↑F ⊆ A i ∪ A j ∧ (i ≠ j → x ∈ convexHull ℝ (F : Set V)) := by
    intro i j
    by_cases hij : i = j
    · exact ⟨∅, by simp, fun h => absurd hij h⟩
    · have h := hA i j hij
      rw [convexHull_eq_union_convexHull_finite_subsets] at h
      simp only [mem_iUnion] at h
      obtain ⟨F, hF, hx⟩ := h
      exact ⟨F, hF, fun _ => hx⟩
  choose F hF hxF using hfin
  let D : Finset V := Finset.univ.biUnion fun i => Finset.univ.biUnion fun j => F i j
  let A' : ι → Finset V := fun i => insert (a i) (D.filter fun y => y ∈ A i)
  have hA'A : ∀ i, ∀ y ∈ A' i, y ∈ A i := by
    intro i y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact ha i
    · exact (Finset.mem_filter.1 hy).2
  have hA' : ∀ i j, i ≠ j → x ∈ convexHull ℝ (A' i ∪ A' j : Set V) := by
    intro i j hij
    refine convexHull_mono ?_ (hxF i j hij)
    intro y hy
    have hyD : y ∈ D := Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
      Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hy⟩⟩
    rcases hF i j hy with h | h
    · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hyD, h⟩))
    · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hyD, h⟩))
  -- `d + 1` of the colors
  obtain ⟨T, hT⟩ := Finset.exists_subset_card_eq
    (show finrank ℝ V + 1 ≤ (Finset.univ : Finset ι).card by simpa using hι)
  obtain ⟨z, hz, h0⟩ := exists_zero_mem_of_finset (E := E) (ι := T)
    (by rw [Fintype.card_coe, hT.2, hE]) (fun i => (A' i).image φ)
    (fun i => ⟨φ (a i), Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)⟩) (by
      intro i j hij
      have h := Set.mem_image_of_mem φ (hA' i j fun h => hij (Subtype.ext h))
      rw [AffineMap.image_convexHull, hφx, Set.image_union] at h
      simpa only [Finset.coe_image] using h)
  choose y hy hyz using fun i => Finset.mem_image.1 (hz i)
  refine ⟨fun i => if h : i ∈ T then y ⟨i, h⟩ else a i, fun i => ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · exact hA'A _ _ (hy ⟨i, h⟩)
    · exact ha i
  · have h1 : Set.range z = φ '' Set.range y := by
      rw [← Set.range_comp]
      exact congrArg Set.range (funext fun i => (hyz i).symm)
    rw [h1, ← AffineMap.image_convexHull, ← hφx] at h0
    obtain ⟨x', hx', hxx'⟩ := h0
    rw [hφi hxx'] at hx'
    refine convexHull_mono ?_ hx'
    rintro _ ⟨i, rfl⟩
    exact ⟨i.1, by simp only [dite_eq_left i.2]⟩

/-- The colorful Carathéodory theorem with a prescribed point (I. Bárány, *A generalization of
Carathéodory's theorem*, 1982): let `A i`, `i ∈ ι`, be at least `d` subsets of a real vector space
of dimension `d` with `x` in the convex hull of each of them, and let `v` be any point. Then there
are points `z i ∈ A i` such that `x` lies in the convex hull of `v` and the `z i`. -/
theorem exists_mem_convexHull_insert_range {ι : Type*} [Fintype ι]
    (hι : finrank ℝ V ≤ Fintype.card ι) (A : ι → Set V) {x : V}
    (hA : ∀ i, x ∈ convexHull ℝ (A i)) (v : V) :
    ∃ z : ι → V, (∀ i, z i ∈ A i) ∧ x ∈ convexHull ℝ (insert v (Set.range z)) := by
  obtain ⟨z, hz, hx⟩ := exists_mem_convexHull_range_of_pairwise (ι := Option ι) (x := x)
    (by rw [Fintype.card_option]; omega) (fun o => o.elim {v} A)
    (by
      rintro (_ | i)
      · exact singleton_nonempty v
      · exact convexHull_nonempty_iff.1 ⟨x, hA i⟩)
    (by
      rintro (_ | i) (_ | j) hij
      · exact absurd rfl hij
      · exact convexHull_mono subset_union_right (hA j)
      · exact convexHull_mono subset_union_left (hA i)
      · exact convexHull_mono subset_union_left (hA i))
  refine ⟨fun i => z (some i), fun i => hz (some i), convexHull_mono ?_ hx⟩
  rintro _ ⟨_ | i, rfl⟩
  · exact Or.inl (hz none)
  · exact Or.inr ⟨i, rfl⟩

/-- A point in the convex hull of at least `d` of the color classes lies in many rainbow simplices
(I. Bárány, *A generalization of Carathéodory's theorem*, 1982): let `A i`, `i ∈ ι`, be at least
`d + 1` finite sets in a real vector space of dimension `d`. If `x ∈ conv (A j)` for all `j ≠ i`,
then at least `|A i|` choices of points `z k ∈ A k`, `k ∈ ι`, have `x` in their convex hull. -/
theorem card_le_card_filter_mem_convexHull_range {ι : Type*} [Fintype ι]
    (hι : finrank ℝ V + 1 ≤ Fintype.card ι) (A : ι → Finset V) {x : V} (i : ι)
    (hA : ∀ j, j ≠ i → x ∈ convexHull ℝ (A j : Set V)) :
    (A i).card ≤ Nat.card {z : ι → V // (∀ k, z k ∈ A k) ∧ x ∈ convexHull ℝ (Set.range z)} := by
  classical
  have h1 : ∀ v : A i, ∃ z : ι → V, ((∀ k, z k ∈ A k) ∧ x ∈ convexHull ℝ (Set.range z)) ∧
      z i = v := by
    intro v
    obtain ⟨z, hz, hx⟩ := exists_mem_convexHull_insert_range (ι := {j // j ≠ i})
      (by rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega)
      (fun j => (A j.1 : Set V)) (fun j => hA j.1 j.2) (v : V)
    refine ⟨fun k => if h : k ≠ i then z ⟨k, h⟩ else v, ⟨fun k => ?_, ?_⟩, by simp⟩
    · by_cases h : k ≠ i
      · simp only [dite_eq_left h]
        exact hz ⟨k, h⟩
      · simp only [dite_eq_right h]
        exact (not_not.1 h) ▸ v.2
    · refine convexHull_mono ?_ hx
      rintro _ (rfl | ⟨j, rfl⟩)
      · exact ⟨i, by simp⟩
      · exact ⟨j.1, by simp only [dite_eq_left j.2]⟩
  choose z hz hzi using h1
  have : Finite {z : ι → V // (∀ k, z k ∈ A k) ∧ x ∈ convexHull ℝ (Set.range z)} :=
    Finite.of_injective (β := ∀ k, A k) (fun z k => ⟨z.1 k, z.2.1 k⟩) fun z z' h =>
      Subtype.ext (funext fun k => congrArg Subtype.val (congrFun h k))
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective (fun v => ⟨z v, hz v⟩) fun v v' h => Subtype.ext (by
    rw [← hzi v, ← hzi v', show z v = z v' from congrArg Subtype.val h])

/-- The colorful Carathéodory theorem for convex cones (I. Bárány, *A generalization of
Carathéodory's theorem*, 1982): let `A i`, `i ∈ ι`, be at least `d` nonempty subsets of a real
vector space of dimension `d`. If `x` lies in the convex cone generated by each `A i`, then there
are points `z i ∈ A i` such that `x` lies in the convex cone generated by the `z i`. -/
theorem exists_mem_span_nnreal_range {ι : Type*} [Fintype ι]
    (hι : finrank ℝ V ≤ Fintype.card ι) (A : ι → Set V) (hne : ∀ i, (A i).Nonempty) {x : V}
    (hA : ∀ i, x ∈ Submodule.span NNReal (A i)) :
    ∃ z : ι → V, (∀ i, z i ∈ A i) ∧ x ∈ Submodule.span NNReal (Set.range z) := by
  classical
  -- the cone generated by `A i` consists of the multiples of the points of `conv (A i ∪ {0})`
  have hR : ∀ i, ∃ R : ℝ, 0 < R ∧ ∃ w ∈ convexHull ℝ (insert 0 (A i)), x = R • w := by
    intro i
    have h0 : (0 : V) ∈ convexHull ℝ (insert 0 (A i)) :=
      subset_convexHull ℝ _ (mem_insert _ _)
    refine Submodule.span_induction (p := fun y _ =>
      ∃ R : ℝ, 0 < R ∧ ∃ w ∈ convexHull ℝ (insert 0 (A i)), y = R • w) ?_ ?_ ?_ ?_ (hA i)
    · exact fun y hy => ⟨1, one_pos, y, subset_convexHull ℝ _ (mem_insert_of_mem _ hy),
        (one_smul _ _).symm⟩
    · exact ⟨1, one_pos, 0, h0, (smul_zero _).symm⟩
    · rintro _ _ - - ⟨R₁, hR₁, w₁, hw₁, rfl⟩ ⟨R₂, hR₂, w₂, hw₂, rfl⟩
      have h := add_pos hR₁ hR₂
      refine ⟨R₁ + R₂, h, (R₁ / (R₁ + R₂)) • w₁ + (R₂ / (R₁ + R₂)) • w₂,
        convex_convexHull ℝ _ hw₁ hw₂ (by positivity) (by positivity)
          (by rw [← add_div, div_self h.ne']), ?_⟩
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h.ne', mul_div_cancel₀ _ h.ne']
    · rintro c _ - ⟨R, hR, w, hw, rfl⟩
      rcases eq_or_ne c 0 with hc | hc
      · exact ⟨1, one_pos, 0, h0, by rw [hc, zero_smul, smul_zero]⟩
      · exact ⟨c * R, mul_pos (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)) hR, w, hw, by
          rw [NNReal.smul_def, smul_smul]⟩
  choose R hRpos w hw hxw using hR
  set M : ℝ := 1 + ∑ i, R i with hM
  have hRM : ∀ i, R i ≤ M := fun i => by
    have := Finset.single_le_sum (f := R) (fun i _ => (hRpos i).le) (Finset.mem_univ i)
    linarith
  have hMpos : 0 < M := by
    have := Finset.sum_nonneg (s := Finset.univ) fun i _ => (hRpos i).le
    linarith
  obtain ⟨z, hz, hx⟩ := exists_mem_convexHull_insert_range hι (fun i => insert 0 (A i))
    (x := M⁻¹ • x) (fun i => by
      have h1 : M⁻¹ • x = (R i / M) • w i + (1 - R i / M) • (0 : V) := by
        rw [smul_zero, add_zero]
        nth_rewrite 1 [hxw i]
        rw [smul_smul, inv_mul_eq_div]
      rw [h1]
      exact convex_convexHull ℝ _ (hw i) (subset_convexHull ℝ _ (mem_insert _ _))
        (div_nonneg (hRpos i).le hMpos.le)
        (sub_nonneg.2 ((div_le_one hMpos).2 (hRM i))) (by ring)) 0
  refine ⟨fun i => if z i ∈ A i then z i else (hne i).some, fun i => ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · exact h
    · exact (hne i).some_mem
  set S := Submodule.span NNReal
    (Set.range fun i => if z i ∈ A i then z i else (hne i).some)
  have hS : Convex ℝ (S : Set V) := by
    intro y hy y' hy' a b ha hb _
    exact S.add_mem (S.smul_mem ⟨a, ha⟩ hy) (S.smul_mem ⟨b, hb⟩ hy')
  have h1 : M⁻¹ • x ∈ S := by
    refine convexHull_min ?_ hS hx
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact S.zero_mem
    · rcases hz i with h | h
      · rw [SetLike.mem_coe, h]
        exact S.zero_mem
      · exact Submodule.subset_span ⟨i, ite_eq_left h⟩
  have h2 := S.smul_mem (⟨M, hMpos.le⟩ : NNReal) h1
  have h3 : (⟨M, hMpos.le⟩ : NNReal) • M⁻¹ • x = x := smul_inv_smul₀ hMpos.ne' x
  exact (congrArg (· ∈ S) h3).mp h2

end TopComb
