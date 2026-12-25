module

public import TopComb.Convex.VertexFacetProduct
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Centrally symmetric polytopes with few vertices and few facets

A centrally symmetric polytope in `ℝ ^ n` with `f₀` vertices and `f_{n - 1}` facets satisfies
`log f₀ * log f_{n - 1} ≥ c n`. Iterated products and convex hulls of polytopes in complementary
subspaces show that this is sharp for all orders of growth: for `0 < a < 1` there are polytopes with
`log f₀` of order `n ^ a` and `log f_{n - 1}` of order `n ^ (1 - a)`.

## Main results

* `HasBalancedPair`: a centrally symmetric polytope between the balls of radius `1` and `√n` that is
  the convex hull of at most `p` points and the intersection of at most `q` half-spaces.
* `HasBalancedPair.dual`, `HasBalancedPair.prod`, `HasBalancedPair.sum`: polarity, products and
  convex hulls in complementary subspaces.
* `exists_polytope_log_card_vertices_facets`: polytopes with `log f₀ ~ n ^ a` and
  `log f_{n - 1} ~ n ^ (1 - a)`.
* `exists_polytope_card_vertices_facets_le`: polytopes in dimension `m k ^ 2` with
  `log f₀ ≤ C m k` and `f_{n - 1} ≤ m exp (C k)`.

## References

* T. Figiel, J. Lindenstrauss, V. D. Milman, *The dimension of almost spherical sections of convex
  bodies*, Acta Math. 139 (1977), 53–94.
* T. Milo, *On the Figiel–Lindenstrauss–Milman inequality*, arXiv:2504.13571.
-/

@[expose] public section

open Finset Real Set
open scoped InnerProductSpace

namespace TopComb

/-- There is a centrally symmetric polytope in `ℝ ^ ι` between the balls of radius `1` and `√n`,
`n = |ι|`, that is the convex hull of at most `p` points and the intersection of at most `q` closed
half-spaces. -/
def HasBalancedPair (ι : Type*) [Fintype ι] (p q : ℕ) : Prop :=
  ∃ V F : Finset (EuclideanSpace ℝ ι), V.card ≤ p ∧ F.card ≤ q ∧ V.Nonempty ∧ F.Nonempty ∧
    (∀ v ∈ V, -v ∈ V) ∧ (∀ y ∈ F, -y ∈ F) ∧ (∀ v ∈ V, ‖v‖ ≤ √(Fintype.card ι)) ∧
    (∀ y ∈ F, ‖y‖ ≤ 1) ∧
    convexHull ℝ (V : Set (EuclideanSpace ℝ ι)) = {x | ∀ y ∈ F, ⟪y, x⟫_ℝ ≤ 1}

theorem HasBalancedPair.mono {ι : Type*} [Fintype ι] {p q p' q' : ℕ} (h : HasBalancedPair ι p q)
    (hp : p ≤ p') (hq : q ≤ q') : HasBalancedPair ι p' q' := by
  obtain ⟨V, F, h1, h2, h3⟩ := h
  exact ⟨V, F, h1.trans hp, h2.trans hq, h3⟩

theorem HasBalancedPair.congr {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) {p q : ℕ}
    (h : HasBalancedPair ι p q) : HasBalancedPair κ p q := by
  classical
  obtain ⟨V, F, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  let φ : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ κ :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  refine ⟨V.image φ, F.image φ, Finset.card_image_le.trans h1, Finset.card_image_le.trans h2,
    h3.image _, h4.image _, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Finset.forall_mem_image, ← map_neg]
    exact fun v hv => Finset.mem_image_of_mem _ (h5 v hv)
  · simp only [Finset.forall_mem_image, ← map_neg]
    exact fun v hv => Finset.mem_image_of_mem _ (h6 v hv)
  · simp only [Finset.forall_mem_image, φ.norm_map, ← Fintype.card_congr e]
    exact h7
  · simpa only [Finset.forall_mem_image, φ.norm_map] using h8
  · rw [Finset.coe_image]
    have h10 : convexHull ℝ (φ '' (V : Set (EuclideanSpace ℝ ι))) =
        φ '' convexHull ℝ (V : Set (EuclideanSpace ℝ ι)) :=
      (φ.toLinearEquiv.toLinearMap.image_convexHull _).symm
    rw [h10, h9]
    ext x
    simp only [Finset.forall_mem_image, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩ y hy
      rw [φ.inner_map_map]
      exact hx y hy
    · intro hx
      refine ⟨φ.symm x, fun y hy => ?_, φ.apply_symm_apply x⟩
      rw [← φ.inner_map_map, φ.apply_symm_apply]
      exact hx hy

section Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A finite nonempty symmetric set has the origin in its convex hull. -/
theorem zero_mem_convexHull_of_neg_mem {V : Finset E} (hV : V.Nonempty) (hs : ∀ v ∈ V, -v ∈ V) :
    (0 : E) ∈ convexHull ℝ (V : Set E) := by
  obtain ⟨v, hv⟩ := hV
  have h := convex_convexHull ℝ (V : Set E) (subset_convexHull ℝ _ hv)
    (subset_convexHull ℝ _ (hs v hv)) (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num)
  simpa using h

/-- **Bipolar theorem** for polytopes: if the convex hull of `V` is the polar of `F`, and the convex
hull of `F` contains the origin, the convex hull of `F` is the polar of `V`. -/
theorem convexHull_eq_polar_of_polar [FiniteDimensional ℝ E] {V F : Finset E}
    (h0 : (0 : E) ∈ convexHull ℝ (F : Set E))
    (h : convexHull ℝ (V : Set E) = {x | ∀ y ∈ F, ⟪y, x⟫_ℝ ≤ 1}) :
    convexHull ℝ (F : Set E) = {y | ∀ v ∈ V, ⟪v, y⟫_ℝ ≤ 1} := by
  refine Set.Subset.antisymm ?_ fun y hy => ?_
  · intro y hy v hv
    have h1 : v ∈ {x | ∀ y ∈ F, ⟪y, x⟫_ℝ ≤ 1} := h ▸ subset_convexHull ℝ _ hv
    have h2 : Convex ℝ {y : E | ⟪v, y⟫_ℝ ≤ 1} :=
      convex_halfSpace_le (f := fun x => ⟪v, x⟫_ℝ) ⟨fun a b => inner_add_right _ _ _,
        fun c a => real_inner_smul_right _ _ _⟩ 1
    exact convexHull_min (fun w hw => by
      rw [Set.mem_ofPred_eq, real_inner_comm]
      exact h1 w hw) h2 hy
  · by_contra hnot
    obtain ⟨f, u, hu, huy⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ (F : Set E))
      (F.finite_toSet.isCompact_convexHull ℝ).isClosed hnot
    have hu0 : 0 < u := by simpa using hu 0 h0
    set z := u⁻¹ • (InnerProductSpace.toDual ℝ E).symm f with hz
    have h2 : ∀ x, ⟪z, x⟫_ℝ = f x / u := fun x => by
      rw [hz, real_inner_smul_left, InnerProductSpace.toDual_symm_apply, inv_mul_eq_div]
    have h3 : z ∈ convexHull ℝ (V : Set E) := by
      rw [h]
      intro w hw
      rw [real_inner_comm, h2, div_le_one hu0]
      exact (hu w (subset_convexHull ℝ _ hw)).le
    have h4 : Convex ℝ {x : E | ⟪x, y⟫_ℝ ≤ 1} :=
      convex_halfSpace_le (f := fun x => ⟪x, y⟫_ℝ) ⟨fun a b => inner_add_left _ _ _,
        fun c a => real_inner_smul_left _ _ _⟩ 1
    have h5 : ⟪z, y⟫_ℝ ≤ 1 := convexHull_min (fun v hv => hy v hv) h4 h3
    rw [h2, div_le_one hu0] at h5
    exact absurd huy (not_lt.2 h5)

end Polar

/-- Polarity, with a homothety. -/
theorem HasBalancedPair.dual {ι : Type*} [Fintype ι] [Nonempty ι] {p q : ℕ}
    (h : HasBalancedPair ι p q) : HasBalancedPair ι q p := by
  classical
  obtain ⟨V, F, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  set c : ℝ := √(Fintype.card ι) with hc
  have hc0 : 0 < c := sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  have h10 := convexHull_eq_polar_of_polar (zero_mem_convexHull_of_neg_mem h4 h6) h9
  refine ⟨F.image fun y => c • y, V.image fun v => c⁻¹ • v, Finset.card_image_le.trans h2,
    Finset.card_image_le.trans h1, h4.image _, h3.image _, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Finset.forall_mem_image, ← smul_neg]
    exact fun v hv => Finset.mem_image_of_mem _ (h6 v hv)
  · simp only [Finset.forall_mem_image, ← smul_neg]
    exact fun v hv => Finset.mem_image_of_mem _ (h5 v hv)
  · simp only [Finset.forall_mem_image, norm_smul, norm_of_nonneg hc0.le]
    exact fun y hy => mul_le_of_le_one_right hc0.le (h8 y hy)
  · simp only [Finset.forall_mem_image, norm_smul, norm_of_nonneg (inv_pos.2 hc0).le]
    exact fun v hv => (inv_mul_le_one₀ hc0).2 (h7 v hv)
  · rw [Finset.coe_image]
    have h11 : convexHull ℝ ((fun y => c • y) '' (F : Set (EuclideanSpace ℝ ι))) =
        (fun y => c • y) '' convexHull ℝ (F : Set (EuclideanSpace ℝ ι)) :=
      ((LinearMap.lsmul ℝ (EuclideanSpace ℝ ι) c).image_convexHull _).symm
    rw [h11, h10]
    ext x
    simp only [Finset.forall_mem_image, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩ y hy
      rw [real_inner_smul_left, real_inner_smul_right, inv_mul_cancel_left₀ hc0.ne']
      exact hx y hy
    · intro hx
      refine ⟨c⁻¹ • x, fun y hy => ?_, smul_inv_smul₀ hc0.ne' x⟩
      rw [real_inner_smul_right, ← real_inner_smul_left]
      exact hx hy

section Product

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The linear map from the product of two Euclidean spaces to the Euclidean space on the disjoint
union of the index types. -/
noncomputable def euclideanSum :
    EuclideanSpace ℝ ι × EuclideanSpace ℝ κ →ₗ[ℝ] EuclideanSpace ℝ (ι ⊕ κ) where
  toFun x := WithLp.toLp 2 (Sum.elim x.1 x.2)
  map_add' x y := by
    ext i
    cases i <;> simp
  map_smul' c x := by
    ext i
    cases i <;> simp

theorem inner_euclideanSum (x y : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) :
    ⟪euclideanSum x, euclideanSum y⟫_ℝ = ⟪x.1, y.1⟫_ℝ + ⟪x.2, y.2⟫_ℝ := by
  simp [euclideanSum, PiLp.inner_apply, Fintype.sum_sum_type]

omit [Fintype ι] [Fintype κ] in
theorem euclideanSum_surjective :
    Function.Surjective (euclideanSum (ι := ι) (κ := κ)) := fun x =>
  ⟨(WithLp.toLp 2 fun i => x (Sum.inl i), WithLp.toLp 2 fun i => x (Sum.inr i)), by
    ext i
    cases i <;> simp [euclideanSum]⟩

/-- The product of two polytopes. -/
theorem HasBalancedPair.prod {p q p' q' : ℕ} (h : HasBalancedPair ι p q)
    (h' : HasBalancedPair κ p' q') : HasBalancedPair (ι ⊕ κ) (p * p') (q + q') := by
  classical
  obtain ⟨V, F, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  obtain ⟨V', F', h1', h2', h3', h4', h5', h6', h7', h8', h9'⟩ := h'
  have hnorm : ∀ x : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ,
      ‖euclideanSum x‖ ^ 2 = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 := fun x => by
    rw [← real_inner_self_eq_norm_sq, inner_euclideanSum, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
  refine ⟨(V ×ˢ V').image euclideanSum, (F.image fun y => euclideanSum (y, 0)) ∪
    F'.image fun y => euclideanSum (0, y), ?_, ?_, (h3.product h3').image _,
    (h4.image _).mono Finset.subset_union_left, ?_, ?_, ?_, ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]
    exact Nat.mul_le_mul h1 h1'
  · exact (Finset.card_union_le _ _).trans (add_le_add (Finset.card_image_le.trans h2)
      (Finset.card_image_le.trans h2'))
  · simp only [Finset.forall_mem_image, ← map_neg, Finset.mem_product]
    exact fun v hv => Finset.mem_image_of_mem _ (Finset.mem_product.2 ⟨h5 _ hv.1, h5' _ hv.2⟩)
  · intro y hy
    rcases Finset.mem_union.1 hy with hy | hy
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
      exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨-z, h6 z hz, by
        rw [← map_neg, Prod.neg_mk, neg_zero]⟩)
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
      exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨-z, h6' z hz, by
        rw [← map_neg, Prod.neg_mk, neg_zero]⟩)
  · simp only [Finset.forall_mem_image, Finset.mem_product]
    intro v hv
    have h10 := pow_le_pow_left₀ (norm_nonneg _) (h7 _ hv.1) 2
    have h11 := pow_le_pow_left₀ (norm_nonneg _) (h7' _ hv.2) 2
    rw [sq_sqrt (Nat.cast_nonneg _)] at h10 h11
    refine le_sqrt_of_sq_le ?_
    rw [hnorm, Fintype.card_sum, Nat.cast_add]
    exact add_le_add h10 h11
  · intro y hy
    have h10 : ‖y‖ ^ 2 ≤ 1 := by
      rcases Finset.mem_union.1 hy with hy | hy
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
        rw [hnorm, norm_zero, zero_pow two_ne_zero, add_zero]
        exact pow_le_one₀ (norm_nonneg _) (h8 z hz)
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
        rw [hnorm, norm_zero, zero_pow two_ne_zero, zero_add]
        exact pow_le_one₀ (norm_nonneg _) (h8' z hz)
    exact (sq_le_one_iff₀ (norm_nonneg _)).1 h10
  · rw [Finset.coe_image, ← LinearMap.image_convexHull, Finset.coe_product, convexHull_prod, h9,
      h9']
    ext x
    obtain ⟨⟨a, b⟩, rfl⟩ := euclideanSum_surjective x
    have hinj : ∀ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ,
        euclideanSum z = euclideanSum (a, b) →
        z = (a, b) := fun z hz => by
      have h10 := hnorm (z - (a, b))
      rw [map_sub, hz, sub_self, norm_zero, zero_pow two_ne_zero] at h10
      have h11 : z.1 - a = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by
        have := sq_nonneg ‖(z - (a, b)).2‖
        rw [Prod.fst_sub] at h10
        linarith) (sq_nonneg _)))
      have h12 : z.2 - b = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by
        have := sq_nonneg ‖(z - (a, b)).1‖
        rw [Prod.snd_sub] at h10
        linarith) (sq_nonneg _)))
      exact Prod.ext (sub_eq_zero.1 h11) (sub_eq_zero.1 h12)
    constructor
    · rintro ⟨z, ⟨hz1, hz2⟩, hz⟩ y hy
      obtain rfl := hinj z hz
      rcases Finset.mem_union.1 hy with hy | hy
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy
        rw [inner_euclideanSum, inner_zero_left, add_zero]
        exact hz1 w hw
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy
        rw [inner_euclideanSum, inner_zero_left, zero_add]
        exact hz2 w hw
    · intro hx
      refine ⟨(a, b), ⟨fun y hy => ?_, fun y hy => ?_⟩, rfl⟩
      · have h10 := hx _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hy))
        rwa [inner_euclideanSum, inner_zero_left, add_zero] at h10
      · have h10 := hx _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy))
        rwa [inner_euclideanSum, inner_zero_left, zero_add] at h10

/-- The convex hull of two polytopes in complementary subspaces. -/
theorem HasBalancedPair.sum [Nonempty ι] [Nonempty κ] {p q p' q' : ℕ} (h : HasBalancedPair ι p q)
    (h' : HasBalancedPair κ p' q') : HasBalancedPair (ι ⊕ κ) (p + p') (q * q') :=
  (h.dual.prod h'.dual).dual

end Product

/-- The interval `[-1, 1]`. -/
theorem hasBalancedPair_one : HasBalancedPair (Fin 1) 2 2 := by
  classical
  let e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ => 1
  have he : ‖e‖ = 1 := by simp [e, EuclideanSpace.norm_eq]
  have hx : ∀ x : EuclideanSpace ℝ (Fin 1), x = x 0 • e := fun x => by
    ext i
    rw [Subsingleton.elim i 0]
    simp [e]
  have hi : ∀ x : EuclideanSpace ℝ (Fin 1), ⟪e, x⟫_ℝ = x 0 := fun x => by
    simp [e, PiLp.inner_apply]
  refine ⟨{e, -e}, {e, -e}, Finset.card_le_two, Finset.card_le_two, by simp, by simp, by simp,
    by simp, by simp [he], by simp [he], ?_⟩
  rw [Finset.coe_insert, Finset.coe_singleton, convexHull_pair]
  ext x
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, Set.mem_ofPred_eq,
    inner_neg_left, hi]
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    have h1 : (a • e + b • -e) 0 = a - b := by
      simp [e]
      ring
    rw [h1]
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    refine ⟨(1 + x 0) / 2, (1 - x 0) / 2, by linarith, by linarith, by ring, ?_⟩
    conv_rhs => rw [hx x]
    module

/-- Products and convex hulls in all dimensions up to `2 ^ k`: the operation in step `j` is a
product if `s j` holds, and a convex hull otherwise. -/
theorem hasBalancedPair_iterate (a b : ℕ → ℕ) (ha0 : 1 ≤ a 0) (hb0 : 1 ≤ b 0)
    (h : ∀ k, (2 * a k ≤ a (k + 1) ∧ b k + 1 ≤ b (k + 1)) ∨
      (a k + 1 ≤ a (k + 1) ∧ 2 * b k ≤ b (k + 1))) :
    ∀ k n, 1 ≤ n → n ≤ 2 ^ k → HasBalancedPair (Fin n) (2 ^ a k) (2 ^ b k) := by
  have hab : ∀ k, 1 ≤ a k ∧ 1 ≤ b k := fun k => by
    induction k with
    | zero => exact ⟨ha0, hb0⟩
    | succ k ih => rcases h k with h | h <;> omega
  intro k
  induction k with
  | zero =>
    intro n h1 h2
    obtain rfl : n = 1 := le_antisymm (by simpa using h2) h1
    exact hasBalancedPair_one.mono (Nat.le_self_pow (by omega) 2) (Nat.le_self_pow (by omega) 2)
  | succ k ih =>
    intro n h1 h2
    rcases eq_or_lt_of_le h1 with rfl | h1
    · have := hab (k + 1)
      exact hasBalancedPair_one.mono (Nat.le_self_pow (by omega) 2) (Nat.le_self_pow (by omega) 2)
    rw [pow_succ] at h2
    have h3 := ih (n / 2) (by omega) (by omega)
    have h4 := ih (n - n / 2) (by omega) (by omega)
    have h5 : Fin (n / 2) ⊕ Fin (n - n / 2) ≃ Fin n :=
      finSumFinEquiv.trans (finCongr (by omega))
    have : Nonempty (Fin (n / 2)) := ⟨⟨0, by omega⟩⟩
    have : Nonempty (Fin (n - n / 2)) := ⟨⟨0, by omega⟩⟩
    rcases h k with h6 | h6
    · refine ((h3.prod h4).congr h5).mono ?_ ?_
      · rw [← pow_add, ← two_mul]
        exact Nat.pow_le_pow_right two_pos h6.1
      · rw [← two_mul, ← pow_succ']
        exact Nat.pow_le_pow_right two_pos h6.2
    · refine ((h3.sum h4).congr h5).mono ?_ ?_
      · rw [← two_mul, ← pow_succ']
        exact Nat.pow_le_pow_right two_pos h6.1
      · rw [← pow_add, ← two_mul]
        exact Nat.pow_le_pow_right two_pos h6.2

/-- Growth of a sequence in which every step is a doubling, counted by `e`, or an addition of `1`.
-/
theorem le_pow_mul_of_steps {β : ℝ} (hβ : 0 < β) {a e : ℕ → ℕ} (ha0 : a 0 = 1)
    (he : ∀ k : ℕ, β * k - 1 ≤ e k)
    (h : ∀ k, (e (k + 1) = e k + 1 ∧ a (k + 1) = 2 * a k) ∨
      (e (k + 1) = e k ∧ a (k + 1) = a k + 1)) (k : ℕ) :
    (a k : ℝ) ≤ 2 ^ e k * (1 + 2 / (1 - 2 ^ (-β))) := by
  have h2 : (2 : ℝ) ^ (-β) < 1 := rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hβ)
  set c : ℝ := 2 / (1 - 2 ^ (-β)) with hc
  have hc0 : 0 < c := div_pos two_pos (by linarith)
  have hcc : c * (1 - 2 ^ (-β)) = 2 := div_mul_cancel₀ _ (by linarith)
  have key : (a k : ℝ) ≤ 2 ^ e k * (1 + c - c * 2 ^ (-β * k)) := by
    induction k with
    | zero =>
      rw [ha0, Nat.cast_zero, mul_zero, rpow_zero, mul_one, add_sub_cancel_right, mul_one,
        Nat.cast_one]
      exact one_le_pow₀ one_le_two
    | succ k ih =>
      have h3 : (2 : ℝ) ^ (-β * ((k + 1 : ℕ) : ℝ)) = 2 ^ (-β * k) * 2 ^ (-β) := by
        rw [← rpow_add two_pos]
        congr 1
        push_cast
        ring
      have h4 : (0 : ℝ) < 2 ^ (-β * k) := rpow_pos_of_pos two_pos _
      rcases h k with ⟨h5, h6⟩ | ⟨h5, h6⟩
      · rw [h5, h6, h3, pow_succ]
        push_cast
        have h7 : (0 : ℝ) ≤ 2 ^ e k * (c * (2 ^ (-β * k) * (1 - 2 ^ (-β)))) := by
          have : (0 : ℝ) ≤ 1 - 2 ^ (-β) := by linarith
          positivity
        nlinarith
      · rw [h5, h6, h3]
        push_cast
        have h7 : (1 : ℝ) / 2 ≤ 2 ^ e k * 2 ^ (-β * k) := by
          rw [← rpow_natCast, ← rpow_add two_pos, one_div, ← rpow_neg_one]
          exact rpow_le_rpow_of_exponent_le one_le_two (by linarith [he k])
        have h8 : 2 ^ e k * (1 + c - c * (2 ^ (-β * k) * 2 ^ (-β))) =
            2 ^ e k * (1 + c - c * 2 ^ (-β * k)) +
              (2 ^ e k * 2 ^ (-β * k)) * (c * (1 - 2 ^ (-β))) := by ring
        rw [h8, hcc]
        linarith
  refine key.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have : 0 < c * (2 : ℝ) ^ (-β * k) := mul_pos hc0 (rpow_pos_of_pos two_pos _)
  linarith

/-- For `0 < a < 1` there are balanced centrally symmetric polytopes in `ℝ ^ n` with at most
`2 ^ (C n ^ a)` vertices and at most `2 ^ (C n ^ (1 - a))` facets. -/
theorem exists_hasBalancedPair_rpow {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∃ p q : ℕ, HasBalancedPair (Fin n) (2 ^ p) (2 ^ q) ∧
      (p : ℝ) ≤ C * (n : ℝ) ^ a ∧ (q : ℝ) ≤ C * (n : ℝ) ^ (1 - a) := by
  -- the number of products among the first `k` steps
  let m : ℕ → ℕ := fun k => ⌊a * k⌋₊
  have hm1 : ∀ k : ℕ, (m k : ℝ) ≤ a * k := fun k => Nat.floor_le (by positivity)
  have hm2 : ∀ k : ℕ, a * k < m k + 1 := fun k => Nat.lt_floor_add_one _
  have hmk : ∀ k, m k ≤ k := fun k => by
    have h1 : (m k : ℝ) ≤ k := (hm1 k).trans (mul_le_of_le_one_left (Nat.cast_nonneg _) ha1.le)
    exact_mod_cast h1
  have hm3 : ∀ k, m (k + 1) = m k + 1 ∨ m (k + 1) = m k := fun k => by
    have h1 : m k ≤ m (k + 1) := Nat.floor_mono (by push_cast; nlinarith)
    have h2 : (m (k + 1) : ℝ) < m k + 2 := by
      have h3 := hm1 (k + 1)
      have h4 := hm2 k
      push_cast at h3
      linarith
    have h3 : m (k + 1) < m k + 2 := by exact_mod_cast h2
    omega
  let A : ℕ → ℕ := fun k => Nat.rec 1 (fun j x => if m (j + 1) = m j + 1 then 2 * x else x + 1) k
  let B : ℕ → ℕ := fun k => Nat.rec 1 (fun j x => if m (j + 1) = m j + 1 then x + 1 else 2 * x) k
  have hA : ∀ k, A (k + 1) = if m (k + 1) = m k + 1 then 2 * A k else A k + 1 := fun _ => rfl
  have hB : ∀ k, B (k + 1) = if m (k + 1) = m k + 1 then B k + 1 else 2 * B k := fun _ => rfl
  have hAle := le_pow_mul_of_steps (β := a) ha0 (a := A) (e := m) rfl
    (fun k => by linarith [hm2 k]) fun k => by
      rcases hm3 k with h | h
      · exact Or.inl ⟨h, by rw [hA, ite_eq_left h]⟩
      · exact Or.inr ⟨h, by rw [hA, ite_eq_right (by omega)]⟩
  have hBle := le_pow_mul_of_steps (β := 1 - a) (by linarith) (a := B) (e := fun k => k - m k) rfl
    (fun k => by
      rw [Nat.cast_sub (hmk k)]
      linarith [hm1 k]) fun k => by
      have h1 := hmk k
      rcases hm3 k with h | h
      · exact Or.inr ⟨by omega, by rw [hB, ite_eq_left h]⟩
      · exact Or.inl ⟨by omega, by rw [hB, ite_eq_right (by omega)]⟩
  set K₁ : ℝ := 1 + 2 / (1 - 2 ^ (-a))
  set K₂ : ℝ := 1 + 2 / (1 - 2 ^ (-(1 - a)))
  have hK₁ : 0 < K₁ := by
    have : (2 : ℝ) ^ (-a) < 1 := rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    exact add_pos one_pos (div_pos two_pos (by linarith))
  have hK₂ : 0 < K₂ := by
    have : (2 : ℝ) ^ (-(1 - a)) < 1 := rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    exact add_pos one_pos (div_pos two_pos (by linarith))
  refine ⟨2 * K₁ + 4 * K₂, by positivity, fun n hn => ?_⟩
  set k := Nat.log 2 n + 1 with hk
  have hnk : n ≤ 2 ^ k := (Nat.lt_pow_succ_log_self one_lt_two n).le
  have hkn : (2 : ℝ) ^ k ≤ 2 * n := by
    have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    have h2 : 2 ^ k ≤ 2 * n := by
      rw [hk, pow_succ']
      exact Nat.mul_le_mul_left 2 h1
    exact_mod_cast h2
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  -- powers of `2 ^ k`
  have hpow : ∀ β : ℝ, 0 ≤ β → β ≤ 1 → (2 : ℝ) ^ (β * k) ≤ 2 * (n : ℝ) ^ β := fun β h0 h1 => by
    calc (2 : ℝ) ^ (β * k) = ((2 : ℝ) ^ k) ^ β := by
          rw [mul_comm, rpow_mul zero_le_two, rpow_natCast]
      _ ≤ (2 * n) ^ β := rpow_le_rpow (by positivity) hkn h0
      _ = 2 ^ β * (n : ℝ) ^ β := mul_rpow zero_le_two hn0
      _ ≤ 2 * (n : ℝ) ^ β := mul_le_mul_of_nonneg_right
          ((rpow_le_rpow_of_exponent_le one_le_two h1).trans (rpow_one 2).le)
          (rpow_nonneg hn0 _)
  refine ⟨A k, B k, hasBalancedPair_iterate A B le_rfl le_rfl (fun j => ?_) k n hn hnk, ?_, ?_⟩
  · rcases hm3 j with h | h
    · exact Or.inl ⟨by rw [hA, ite_eq_left h], by rw [hB, ite_eq_left h]⟩
    · exact Or.inr ⟨by rw [hA, ite_eq_right (by omega)], by rw [hB, ite_eq_right (by omega)]⟩
  · have h1 : (2 : ℝ) ^ m k ≤ 2 * (n : ℝ) ^ a := by
      rw [← rpow_natCast]
      exact (rpow_le_rpow_of_exponent_le one_le_two (hm1 k)).trans (hpow a ha0.le ha1.le)
    have h2 : 0 ≤ (n : ℝ) ^ a := rpow_nonneg hn0 _
    calc (A k : ℝ) ≤ 2 ^ m k * K₁ := hAle k
      _ ≤ 2 * (n : ℝ) ^ a * K₁ := mul_le_mul_of_nonneg_right h1 hK₁.le
      _ ≤ _ := by nlinarith [mul_nonneg hK₂.le h2]
  · have h1 : (2 : ℝ) ^ (k - m k) ≤ 4 * (n : ℝ) ^ (1 - a) := by
      rw [← rpow_natCast]
      calc (2 : ℝ) ^ ((k - m k : ℕ) : ℝ) ≤ 2 ^ ((1 - a) * k + 1) :=
            rpow_le_rpow_of_exponent_le one_le_two (by
              rw [Nat.cast_sub (hmk k)]
              linarith [hm2 k])
        _ = 2 ^ ((1 - a) * k) * 2 := by rw [rpow_add two_pos, rpow_one]
        _ ≤ _ := by linarith [hpow (1 - a) (by linarith) (by linarith)]
    have h2 : 0 ≤ (n : ℝ) ^ (1 - a) := rpow_nonneg hn0 _
    calc (B k : ℝ) ≤ 2 ^ (k - m k) * K₂ := hBle k
      _ ≤ 4 * (n : ℝ) ^ (1 - a) * K₂ := mul_le_mul_of_nonneg_right h1 hK₂.le
      _ ≤ _ := by nlinarith [mul_nonneg hK₁.le h2]

/-- A compact convex set with more than one point has at least two extreme points. -/
theorem two_le_ncard_extremePoints {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (hK : IsCompact K) (hc : Convex ℝ K) (hn : K.Nontrivial) (hf : (K.extremePoints ℝ).Finite) :
    2 ≤ (K.extremePoints ℝ).ncard := by
  by_contra h
  have h1 : (K.extremePoints ℝ).Subsingleton := fun x hx y hy =>
    (Set.ncard_le_one hf).1 (by omega) x hx y hy
  obtain ⟨x, hx⟩ := hK.extremePoints_nonempty hn.nonempty
  have h2 : K ⊆ {x} := by
    rw [← closure_convexHull_extremePoints hK hc, h1.eq_singleton_of_mem hx, convexHull_singleton,
      closure_singleton]
  exact hn.not_subsingleton (Set.subsingleton_singleton.anti h2)

/-- The vertices and facets of a balanced polytope. -/
theorem HasBalancedPair.exists_polytope {ι : Type*} [Fintype ι] [Nonempty ι] {p q : ℕ}
    (h : HasBalancedPair ι p q) : ∃ V : Finset (EuclideanSpace ℝ ι), (∀ v ∈ V, -v ∈ V) ∧
      Metric.closedBall 0 1 ⊆ convexHull ℝ (V : Set (EuclideanSpace ℝ ι)) ∧
      convexHull ℝ (V : Set (EuclideanSpace ℝ ι)) ⊆ Metric.closedBall 0 √(Fintype.card ι) ∧
      2 ≤ ((convexHull ℝ (V : Set (EuclideanSpace ℝ ι))).extremePoints ℝ).ncard ∧
      ((convexHull ℝ (V : Set (EuclideanSpace ℝ ι))).extremePoints ℝ).ncard ≤ p ∧
      2 ≤ (polytopeFacets (convexHull ℝ (V : Set (EuclideanSpace ℝ ι)))).ncard ∧
      (polytopeFacets (convexHull ℝ (V : Set (EuclideanSpace ℝ ι)))).ncard ≤ q := by
  obtain ⟨V, F, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hball : Metric.closedBall 0 1 ⊆ convexHull ℝ (V : Set (EuclideanSpace ℝ ι)) := fun x hx => by
    rw [h9]
    intro y hy
    rw [mem_closedBall_zero_iff] at hx
    calc ⟪y, x⟫_ℝ ≤ ‖y‖ * ‖x‖ := real_inner_le_norm y x
      _ ≤ 1 * 1 := mul_le_mul (h8 y hy) hx (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  -- a point of the ball of radius `1 / √n`
  set e : EuclideanSpace ℝ ι := (Fintype.card ι : ℝ)⁻¹ • signVec fun _ => true with he
  have hs : ‖signVec fun _ : ι => true‖ = √(Fintype.card ι) := by
    rw [← inner_signVec_self (fun _ : ι => true), real_inner_self_eq_norm_sq,
      sqrt_sq (norm_nonneg _)]
  have hen : ‖e‖ * √(Fintype.card ι) = 1 := by
    rw [he, norm_smul, hs, norm_inv, norm_of_nonneg hn.le, mul_assoc, mul_self_sqrt hn.le,
      inv_mul_cancel₀ hn.ne']
  have he0 : e ≠ 0 := fun h => by simp [h] at hen
  have hs1 : 1 ≤ √(Fintype.card ι : ℝ) := one_le_sqrt.2 (Nat.one_le_cast.2 Fintype.card_pos)
  have hfin : ((convexHull ℝ (V : Set (EuclideanSpace ℝ ι))).extremePoints ℝ) ⊆ V :=
    extremePoints_convexHull_subset
  have h10 := polytopeFacets_ncard_le h9
  obtain ⟨h11, h12⟩ := extremePoints_polar_ncard_le one_pos hball
  have hpolar : convexHull ℝ (F : Set (EuclideanSpace ℝ ι)) = {y | ∀ v ∈ V, ⟪y, v⟫_ℝ ≤ 1} := by
    rw [convexHull_eq_polar_of_polar (zero_mem_convexHull_of_neg_mem h4 h6) h9]
    simp only [real_inner_comm]
  refine ⟨V, h5, hball, convexHull_min (fun v hv => by simpa using h7 v hv)
    (convex_closedBall _ _), ?_, ?_, ?_, h10.2.trans h2⟩
  · refine two_le_ncard_extremePoints (V.finite_toSet.isCompact_convexHull ℝ)
      (convex_convexHull ℝ _) ⟨0, hball (by simp), e, hball ?_, he0.symm⟩
      (V.finite_toSet.subset hfin)
    rw [mem_closedBall_zero_iff]
    nlinarith [norm_nonneg e]
  · refine (Set.ncard_le_ncard hfin V.finite_toSet).trans ?_
    rwa [Set.ncard_coe_finset]
  · refine le_trans ?_ h12
    rw [← hpolar] at h11 ⊢
    refine two_le_ncard_extremePoints (F.finite_toSet.isCompact_convexHull ℝ)
      (convex_convexHull ℝ _) ?_ h11
    rw [hpolar]
    refine ⟨0, fun v _ => ?_, e, fun v hv => ?_, he0.symm⟩
    · rw [inner_zero_left]
      exact zero_le_one
    · calc ⟪e, v⟫_ℝ ≤ ‖e‖ * ‖v‖ := real_inner_le_norm e v
        _ ≤ ‖e‖ * √(Fintype.card ι) := mul_le_mul_of_nonneg_left (h7 v hv) (norm_nonneg _)
        _ = 1 := hen

/-- **Sharpness of the inequality for centrally symmetric polytopes** (Proposition 4.1 of
arXiv:2504.13571): for `0 < a < 1` there are constants `c, C > 0` such that for every `n ≥ 1` there
is a centrally symmetric polytope in `ℝ ^ n` with `c n ^ a ≤ log f₀ ≤ C n ^ a` and `c n ^ (1 - a) ≤
log f_{n - 1} ≤ C n ^ (1 - a)` for the numbers `f₀` of vertices and `f_{n - 1}` of facets. The
polytope is between the balls of radius `1` and `√n`. -/
theorem exists_polytope_log_card_vertices_facets {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∃ V : Finset (EuclideanSpace ℝ (Fin n)),
      (∀ v ∈ V, -v ∈ V) ∧
      Metric.closedBall 0 1 ⊆ convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n))) ∧
      convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.closedBall 0 √n ∧
      c * (n : ℝ) ^ a ≤
        log ((convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n)))).extremePoints ℝ).ncard ∧
      log ((convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n)))).extremePoints ℝ).ncard ≤
        C * (n : ℝ) ^ a ∧
      c * (n : ℝ) ^ (1 - a) ≤
        log (polytopeFacets (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n))))).ncard ∧
      log (polytopeFacets (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n))))).ncard ≤
        C * (n : ℝ) ^ (1 - a) := by
  obtain ⟨C, hC, hCn⟩ := exists_hasBalancedPair_rpow ha0 ha1
  refine ⟨1 / (16 * C), C, by positivity, hC, fun n hn => ?_⟩
  obtain ⟨p, q, hpq, hp, hq⟩ := hCn n hn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨V, h1, h2, h3, h4, h5, h6, h7⟩ := hpq.exists_polytope
  rw [Fintype.card_fin] at h3
  refine ⟨V, h1, h2, h3, ?_⟩
  have h8 := sq_card_le_log_vertices_mul_log_facets rfl one_pos h2 h3
  set f₀ := ((convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n)))).extremePoints ℝ).ncard
  set f₁ := (polytopeFacets (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n))))).ncard
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hlog2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (zero_lt_two' ℝ)]
  have hle : ∀ f r : ℕ, 2 ≤ f → f ≤ 2 ^ r → log f ≤ r := fun f r hf hfr => by
    have hf0 : (0 : ℝ) < f := Nat.cast_pos.2 (by omega)
    calc log f ≤ log ((2 : ℝ) ^ r) := log_le_log hf0 (by exact_mod_cast hfr)
      _ = r * log 2 := log_pow _ _
      _ ≤ r := mul_le_of_le_one_right (Nat.cast_nonneg _) hlog2
  have hdouble : ∀ f : ℕ, 2 ≤ f → log (2 * f) ≤ 2 * log f := fun f hf => by
    have hf2 : (2 : ℝ) ≤ f := by exact_mod_cast hf
    rw [log_mul two_ne_zero (by linarith), two_mul]
    linarith [log_le_log two_pos hf2]
  have hpos : ∀ f : ℕ, 2 ≤ f → 0 < log f := fun f hf => log_pos (by exact_mod_cast hf)
  have hu₀ := (hle f₀ p h4 h5).trans hp
  have hu₁ := (hle f₁ q h6 h7).trans hq
  -- the lower bounds
  have h9 : (n : ℝ) ≤ 16 * log f₀ * log f₁ := by
    rw [Fintype.card_fin, div_one, sq_sqrt hn0.le] at h8
    have h10 : 4 * (n : ℝ) * log (2 * f₀) * log (2 * f₁) ≤
        4 * n * (2 * log f₀) * (2 * log f₁) := by
      have h11 := hdouble f₀ h4
      have h12 := hdouble f₁ h6
      have h13 : 0 ≤ log (2 * f₁) := log_nonneg (by
        have : (2 : ℝ) ≤ f₁ := by exact_mod_cast h6
        linarith)
      have h14 := hpos f₀ h4
      gcongr
    have h11 : (n : ℝ) * n ≤ n * (16 * log f₀ * log f₁) := by nlinarith
    exact le_of_mul_le_mul_left h11 hn0
  have hadd : (n : ℝ) = (n : ℝ) ^ a * (n : ℝ) ^ (1 - a) := by
    rw [← rpow_add hn0, add_sub_cancel, rpow_one]
  have hna : 0 < (n : ℝ) ^ a := rpow_pos_of_pos hn0 _
  have hnb : 0 < (n : ℝ) ^ (1 - a) := rpow_pos_of_pos hn0 _
  refine ⟨?_, hu₀, ?_, hu₁⟩
  · rw [one_div, inv_mul_le_iff₀ (by positivity)]
    refine le_of_mul_le_mul_right ?_ hnb
    rw [← hadd]
    refine h9.trans ?_
    have := mul_le_mul_of_nonneg_left hu₁ (hpos f₀ h4).le
    nlinarith
  · rw [one_div, inv_mul_le_iff₀ (by positivity)]
    refine le_of_mul_le_mul_left ?_ hna
    rw [← hadd]
    refine h9.trans ?_
    have := mul_le_mul_of_nonneg_right hu₀ (hpos f₁ h6).le
    nlinarith

/-- Powers of a balanced polytope. -/
theorem HasBalancedPair.pow {n p q : ℕ} (h : HasBalancedPair (Fin n) p q) (m : ℕ)
    (hm : 1 ≤ m) : HasBalancedPair (Fin (m * n)) (p ^ m) (m * q) := by
  induction m, hm using Nat.le_induction with
  | base => exact (h.congr (finCongr (one_mul n).symm)).mono (pow_one p).ge (one_mul q).ge
  | succ m hm ih =>
    refine ((ih.prod h).congr (finSumFinEquiv.trans (finCongr (by ring)))).mono ?_ ?_
    · rw [pow_succ]
    · rw [add_one_mul]

/-- **Polytopes with few vertices and few facets** (Proposition 4.2 of arXiv:2504.13571): there is a
constant `C` such that for `k, m ≥ 1` there is a centrally symmetric polytope in dimension
`N = m k ^ 2`, between the balls of radius `1` and `√N`, with `log f₀ ≤ C m k = C N / k` and with at
most `m exp (C k)` facets. -/
theorem exists_polytope_card_vertices_facets_le :
    ∃ C : ℝ, 0 < C ∧ ∀ k m : ℕ, 1 ≤ k → 1 ≤ m →
      ∃ V : Finset (EuclideanSpace ℝ (Fin (m * k ^ 2))), (∀ v ∈ V, -v ∈ V) ∧
        Metric.closedBall 0 1 ⊆ convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin (m * k ^ 2)))) ∧
        convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin (m * k ^ 2)))) ⊆
          Metric.closedBall 0 √(m * k ^ 2 : ℕ) ∧
        log ((convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin (m * k ^ 2))))).extremePoints ℝ).ncard ≤
          C * m * k ∧
        ((polytopeFacets (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin (m * k ^ 2)))))).ncard : ℝ) ≤
          m * exp (C * k) := by
  obtain ⟨C, hC, hCn⟩ := exists_hasBalancedPair_rpow (a := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨C, hC, fun k m hk hm => ?_⟩
  have hk2 : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ hk
  obtain ⟨p, q, hpq, hp, hq⟩ := hCn (k ^ 2) hk2
  have hroot : ((k ^ 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ) = k := by
    rw [← sqrt_eq_rpow, Nat.cast_pow, sqrt_sq (Nat.cast_nonneg _)]
  rw [hroot] at hp
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hroot] at hq
  have : Nonempty (Fin (m * k ^ 2)) := ⟨⟨0, Nat.mul_pos hm hk2⟩⟩
  obtain ⟨V, h1, h2, h3, h4, h5, -, h7⟩ := (hpq.pow m hm).exists_polytope
  rw [Fintype.card_fin] at h3
  refine ⟨V, h1, h2, h3, ?_, ?_⟩
  · set f₀ := ((convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin (m * k ^ 2))))).extremePoints ℝ).ncard
    have hf0 : (0 : ℝ) < f₀ := Nat.cast_pos.2 (by omega)
    calc log f₀ ≤ log (((2 : ℝ) ^ p) ^ m) := log_le_log hf0 (by exact_mod_cast h5)
      _ = m * (p * log 2) := by rw [log_pow, log_pow]
      _ ≤ m * p := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Nat.cast_nonneg _)
          (by linarith [log_le_sub_one_of_pos (zero_lt_two' ℝ)])) (Nat.cast_nonneg _)
      _ ≤ m * (C * k) := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
      _ = C * m * k := by ring
  · calc ((polytopeFacets (convexHull ℝ
          (V : Set (EuclideanSpace ℝ (Fin (m * k ^ 2)))))).ncard : ℝ) ≤ m * 2 ^ q := by
          exact_mod_cast h7
      _ ≤ m * exp (C * k) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        rw [← exp_log (show (0 : ℝ) < 2 ^ q by positivity), log_pow]
        exact exp_le_exp.2 ((mul_le_of_le_one_right (Nat.cast_nonneg _)
          (by linarith [log_le_sub_one_of_pos (zero_lt_two' ℝ)])).trans hq)

end TopComb
