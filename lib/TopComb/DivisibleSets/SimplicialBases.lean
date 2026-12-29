module

public import TopComb.DivisibleSets.ReayNumbers
import Mathlib.Analysis.Convex.Join

/-!
# Lower bounds from multiples of a simplicial positive basis

Let `b_0, …, b_d` be the vertices of a simplex in `ℝ^d` with the origin in its interior. Let `X` be
a finite set of positive multiples of these vectors with at most `r - 1` points on each of the
`d + 1` rays. If `X` is partitioned into `r` parts whose convex hulls intersect pairwise, then every
part has at least three points. So there is no such partition if `X` has less than `3 r` points.

* `three_le_card_of_pairwise_inter`: this statement.
* `exists_forall_three_le_card`: a set of `(d + 1)(r - 1)` points for which every partition into `r`
  parts with pairwise intersecting hulls has parts with at least three points.
* `min_le_reayNumber_two`: every set size with the partition property for pairs is at least the
  minimum of `3 r` and Tverberg's number `(d + 1)(r - 1) + 1`.
* `reayNumber_two_two`, `reayNumber_three_three_two`, `reayNumber_three_bounds`: the resulting
  values and bounds in the plane and in dimension three.

The rays are described by the vectors `b_i` together with linear functionals `κ_i` with
`κ_i (b_i) = d` and `κ_i (b_j) = -1` for `j ≠ i`.

## References

* J. R. Reay, *Several generalizations of Tverberg's theorem*, Israel J. Math. 34 (1979), 238–244.
-/

@[expose] public section

open Finset Module

namespace TopComb.DivisibleSets

/-! ### Vectors with coordinate functionals -/

/-- The vectors `b_0, …, b_d` with functionals `κ_i`, where `κ_i (b_i) = d` and `κ_i (b_j) = -1` for
`j ≠ i`. Such vectors are the vertices of a simplex that contains the origin in its interior. -/
structure IsSimplicialBasis {V ι : Type*} [AddCommGroup V] [Module ℝ V] (d : ℕ)
    (b : ι → V) (κ : ι → V →ₗ[ℝ] ℝ) : Prop where
  apply_self : ∀ i, κ i (b i) = d
  apply_of_ne : ∀ i j, i ≠ j → κ i (b j) = -1

/-- There are `d + 1` such vectors in `ℝ^d`. -/
theorem exists_isSimplicialBasis (d : ℕ) :
    ∃ (b : Fin (d + 1) → Fin d → ℝ) (κ : Fin (d + 1) → (Fin d → ℝ) →ₗ[ℝ] ℝ),
      IsSimplicialBasis d b κ := by
  classical
  let b : Fin (d + 1) → Fin d → ℝ := fun j i ↦ if i.castSucc = j then d else -1
  let κ : Fin (d + 1) → (Fin d → ℝ) →ₗ[ℝ] ℝ :=
    Fin.snoc (fun i ↦ LinearMap.proj i) (-∑ i, LinearMap.proj i)
  have hκ : ∀ i v, κ (Fin.castSucc i) v = v i := fun i v ↦ by simp [κ]
  have hκl : ∀ v, κ (Fin.last d) v = -∑ i, v i := fun v ↦ by simp [κ]
  refine ⟨b, κ, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · induction i using Fin.lastCases with
    | last => simp [hκl, b, (Fin.castSucc_lt_last _).ne]
    | cast i => simp [hκ, b]
  · induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd rfl hij
      | cast j =>
        have h1 : ∀ i : Fin d, b j.castSucc i = (if i = j then ((d : ℝ) + 1) else 0) + -1 := by
          intro i
          by_cases h : i = j <;> simp [b, h]
        simp only [hκl, h1, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring
    | cast i => simp [hκ, b, hij]

section Rays

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] {d r : ℕ} {b : ι → V} {κ : ι → V →ₗ[ℝ] ℝ}
  {X A : Finset V}

/-- All points of `X` are positive multiples of the vectors `b_i`. -/
def OnRays (b : ι → V) (X : Finset V) : Prop := ∀ v ∈ X, ∃ i, ∃ h : ℝ, 0 < h ∧ v = h • b i

theorem IsSimplicialBasis.apply_smul_self (hb : IsSimplicialBasis d b κ) (i : ι) (h : ℝ) :
    κ i (h • b i) = h * d := by
  rw [map_smul, hb.apply_self, smul_eq_mul]

theorem IsSimplicialBasis.apply_smul_of_ne (hb : IsSimplicialBasis d b κ) {i j : ι} (hij : i ≠ j)
    (h : ℝ) : κ i (h • b j) = -h := by
  rw [map_smul, hb.apply_of_ne i j hij, smul_eq_mul, mul_neg_one]

/-- A point of a ray with positive `i`-th coordinate lies on the `i`-th ray. -/
theorem IsSimplicialBasis.exists_eq_smul (hb : IsSimplicialBasis d b κ) (hX : OnRays b X) {v : V}
    (hv : v ∈ X) {i : ι} (hi : 0 < κ i v) : ∃ h : ℝ, 0 < h ∧ v = h • b i := by
  obtain ⟨j, h, hh, rfl⟩ := hX v hv
  by_cases hij : i = j
  · exact ⟨h, hh, by rw [hij]⟩
  · rw [hb.apply_smul_of_ne hij] at hi
    linarith

/-- A linear functional that is at least `a` at a point of the convex hull of `A` is at least `a` at
a point of `A`. -/
theorem exists_mem_le_apply {A : Set V} {x : V} (hx : x ∈ convexHull ℝ A) (φ : V →ₗ[ℝ] ℝ) {a : ℝ}
    (ha : a ≤ φ x) : ∃ v ∈ A, a ≤ φ v := by
  by_contra! h
  exact absurd ha (not_le.2 (convexHull_min (t := {v | φ v < a}) h
    (convex_halfSpace_lt φ.isLinear a) hx))

/-- Let `x` be a point of the segment between points on two different rays. A subset of the rays
without the two endpoints whose convex hull contains `x` has a point on the second ray, or a second
point on the first ray. -/
theorem IsSimplicialBasis.exists_ne_mem (hb : IsSimplicialBasis d b κ) {l : ι} (hA : OnRays b A)
    {j k : ι} (hjk : j ≠ k) (hlj : l ≠ j) (hlk : l ≠ k) {α β s t : ℝ} (hβ : 0 < β)
    (ht : 0 ≤ t) (hst : s + t = 1) (hαA : α • b j ∉ A)
    (hx : s • (α • b j) + t • (β • b k) ∈ convexHull ℝ (A : Set V)) {y : V} (hyA : y ∈ A)
    (hy : 0 < κ j y) : ∃ z ∈ A, z ≠ y ∧ (0 < κ j z ∨ 0 < κ k z) := by
  classical
  by_contra! hall
  obtain ⟨γ, hγ, rfl⟩ := hb.exists_eq_smul hA hyA hy
  -- The coordinates of the other points of `A`.
  have hother : ∀ z ∈ A, z ≠ γ • b j → ∃ i, i ≠ j ∧ i ≠ k ∧ ∃ h : ℝ, 0 < h ∧ z = h • b i := by
    intro z hz hzy
    obtain ⟨i, h, hh, rfl⟩ := hA z hz
    have h1 := hall _ hz hzy
    have hd : 0 < κ i (h • b i) := by
      rw [hb.apply_smul_self]
      have : (0 : ℝ) < d := by
        by_contra! h0
        rw [hb.apply_smul_self] at hy
        exact absurd hy (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hγ.le h0))
      positivity
    exact ⟨i, fun hi ↦ absurd (hi ▸ hd) (not_lt.2 h1.1), fun hi ↦ absurd (hi ▸ hd) (not_lt.2 h1.2),
      h, hh, rfl⟩
  -- The functional `κ_k - κ_l` shows that `x` is the first endpoint.
  have ht0 : t = 0 := by
    by_contra hne
    have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hne)
    obtain ⟨v, hv, hle⟩ := exists_mem_le_apply hx (κ k - κ l) le_rfl
    simp only [map_add, smul_smul, LinearMap.sub_apply, hb.apply_smul_self,
      hb.apply_smul_of_ne hjk.symm, hb.apply_smul_of_ne hlj, hb.apply_smul_of_ne hlk] at hle
    have hpos : 0 < t * (β * d - -β) := by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      have : 0 < β * d - -β := by nlinarith
      positivity
    have hle' : 0 < κ k v - κ l v := by linarith
    by_cases hvy : v = γ • b j
    · rw [hvy, hb.apply_smul_of_ne hjk.symm, hb.apply_smul_of_ne hlj] at hle'
      linarith
    · obtain ⟨i, -, hik, h, hh, rfl⟩ := hother v hv hvy
      rw [hb.apply_smul_of_ne hik.symm] at hle'
      by_cases hil : l = i
      · subst hil
        rw [hb.apply_smul_self] at hle'
        have : 0 ≤ h * d := by positivity
        linarith
      · rw [hb.apply_smul_of_ne hil] at hle'
        linarith
  subst ht0
  obtain rfl : s = 1 := by linarith
  rw [one_smul, zero_smul, add_zero] at hx
  -- The functional `κ_j + d κ_k` vanishes at `y` and is negative at the other points of `A`.
  set ψ : V →ₗ[ℝ] ℝ := κ j + (d : ℝ) • κ k with hψ
  have hψj : ∀ h : ℝ, ψ (h • b j) = 0 := fun h ↦ by
    simp only [hψ, LinearMap.add_apply, LinearMap.smul_apply, hb.apply_smul_self,
      hb.apply_smul_of_ne hjk.symm, smul_eq_mul]
    ring
  have hψo : ∀ z ∈ A, z ≠ γ • b j → ψ z < 0 := by
    intro z hz hzy
    obtain ⟨i, hij, hik, h, hh, rfl⟩ := hother z hz hzy
    simp only [hψ, LinearMap.add_apply, LinearMap.smul_apply, hb.apply_smul_of_ne hij.symm,
      hb.apply_smul_of_ne hik.symm, smul_eq_mul]
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith
  rw [← insert_erase hyA, coe_insert] at hx
  rcases (A.erase (γ • b j)).eq_empty_or_nonempty with h0 | hne
  · rw [h0, coe_empty, insert_empty_eq, convexHull_singleton, Set.mem_singleton_iff] at hx
    exact hαA (hx ▸ hyA)
  rw [convexHull_insert hne, mem_convexJoin] at hx
  obtain ⟨p, hp, z, hz, u, v, hu, hv, huv, hxe⟩ := hx
  obtain rfl := Set.mem_singleton_iff.1 hp
  have hzneg : ψ z < 0 := convexHull_min (t := {v | ψ v < 0})
    (fun w hw ↦ hψo w (mem_erase.1 hw).2 (mem_erase.1 hw).1)
    (convex_halfSpace_lt ψ.isLinear 0) hz
  have h1 := congrArg ψ hxe
  rw [map_add, map_smul, map_smul ψ v, hψj, hψj, smul_zero, zero_add, smul_eq_mul] at h1
  have hv0 : v = 0 := (mul_eq_zero.1 h1).resolve_right hzneg.ne
  subst hv0
  obtain rfl : u = 1 := by linarith
  rw [one_smul, zero_smul, add_zero] at hxe
  exact hαA (hxe ▸ hyA)

/-- Two points on two rays: a subset `A` of the rays, without these points, whose convex hull meets
the segment between them has at least two points on the two rays. -/
theorem IsSimplicialBasis.two_le_card (hb : IsSimplicialBasis d b κ) {l : ι} (hA : OnRays b A)
    {j k : ι} (hjk : j ≠ k) (hlj : l ≠ j) (hlk : l ≠ k) (hd : 2 ≤ d) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hαA : α • b j ∉ A) (hβA : β • b k ∉ A)
    (h : (convexHull ℝ {α • b j, β • b k} ∩ convexHull ℝ (A : Set V)).Nonempty) :
    2 ≤ #{v ∈ A | 0 < κ j v ∨ 0 < κ k v} := by
  obtain ⟨x, hx, hxA⟩ := h
  rw [convexHull_pair] at hx
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hx
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  -- There is at least one point on the two rays.
  obtain ⟨y, hyA, hy⟩ : ∃ y ∈ A, 0 < κ j y ∨ 0 < κ k y := by
    obtain ⟨v, hv, hle⟩ := exists_mem_le_apply hxA (κ j + κ k) le_rfl
    simp only [map_add, smul_smul, LinearMap.add_apply, hb.apply_smul_self,
      hb.apply_smul_of_ne hjk.symm, hb.apply_smul_of_ne hjk] at hle
    refine ⟨v, hv, ?_⟩
    by_contra! hneg
    have h1 : 0 ≤ s * α := by positivity
    have h2 : 0 ≤ t * β := by positivity
    have h3 : 0 < s * α + t * β := by
      rcases hs.eq_or_lt with rfl | hs'
      · obtain rfl : t = 1 := by linarith
        linarith
      · positivity
    nlinarith [hneg.1, hneg.2]
  obtain ⟨z, hz, hzy, hzp⟩ : ∃ z ∈ A, z ≠ y ∧ (0 < κ j z ∨ 0 < κ k z) := by
    rcases hy with hy | hy
    · exact hb.exists_ne_mem hA hjk hlj hlk hβ ht hst hαA hxA hyA hy
    · obtain ⟨z, hz, hzy, hzp⟩ := hb.exists_ne_mem hA hjk.symm hlk hlj hα hs
        (by rwa [add_comm]) hβA (by rwa [add_comm]) hyA hy
      exact ⟨z, hz, hzy, hzp.symm⟩
  exact one_lt_card.2 ⟨z, mem_filter.2 ⟨hz, hzp⟩, y, mem_filter.2 ⟨hyA, hy⟩, hzy⟩

/-- **Parts of size at least three** (J. R. Reay, *Several generalizations of Tverberg's theorem*,
Theorem 2 and Corollary 2.1): let `X` be a set of positive multiples of the vertices of a simplex in
`ℝ^d`, `d ≥ 2`, that contains the origin in its interior, with at most `r - 1` points on each ray.
If `X` is partitioned into `r ≥ 2` parts with pairwise intersecting convex hulls, then every part
has at least three points. -/
theorem three_le_card_of_pairwise_inter [Fintype ι] (hb : IsSimplicialBasis d b κ)
    (hcard : Fintype.card ι = d + 1) (hd : 2 ≤ d) (hr : 2 ≤ r) (hX : OnRays b X)
    (hray : ∀ i, #{v ∈ X | 0 < κ i v} < r) {c : V → Fin r}
    (hc : ∀ i j, i ≠ j → (convexHull ℝ {v | v ∈ X ∧ c v = i} ∩
      convexHull ℝ {v | v ∈ X ∧ c v = j}).Nonempty) (m : Fin r) :
    3 ≤ #{v ∈ X | c v = m} := by
  classical
  by_contra! hlt
  have hcoe : ∀ i, {v | v ∈ X ∧ c v = i} = ((X.filter fun v ↦ c v = i : Finset V) : Set V) :=
    fun i ↦ (coe_filter _ _).symm
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  -- The part `m` is not contained in one ray.
  have hone : ∀ j, ∃ v ∈ X, c v = m ∧ ¬ 0 < κ j v := by
    intro j
    by_contra! hall
    have hmeet : ∀ i, ∃ v ∈ X, c v = i ∧ 0 < κ j v := by
      intro i
      obtain ⟨i', hi'⟩ : ∃ i', i' ≠ m := by
        have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.2 hr
        exact exists_ne m
      by_cases him : i = m
      · obtain ⟨x, hx, -⟩ := hc m i' hi'.symm
        obtain ⟨v, hv⟩ := convexHull_nonempty_iff.1 ⟨x, hx⟩
        exact ⟨v, hv.1, hv.2.trans him.symm, hall v hv.1 hv.2⟩
      · obtain ⟨x, hxm, hxi⟩ := hc m i (Ne.symm him)
        have hpos : 0 < κ j x := convexHull_min (s := {v | v ∈ X ∧ c v = m})
          (t := {v | 0 < κ j v})
          (fun v hv ↦ hall v hv.1 hv.2) (convex_halfSpace_gt (κ j).isLinear 0) hxm
        obtain ⟨v, hv, hle⟩ := exists_mem_le_apply hxi (κ j) le_rfl
        exact ⟨v, hv.1, hv.2, hpos.trans_le hle⟩
    choose v hvX hvc hvp using hmeet
    have hinj : Function.Injective v := fun i i' h ↦ by rw [← hvc i, h, hvc i']
    have : r ≤ #{v ∈ X | 0 < κ j v} := by
      calc r = #(univ.image v) := by
            rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
        _ ≤ _ := card_le_card fun w hw ↦ by
            obtain ⟨i, -, rfl⟩ := mem_image.1 hw
            exact mem_filter.2 ⟨hvX i, hvp i⟩
    exact absurd (hray j) (not_lt.2 this)
  -- So it consists of two points on different rays.
  have hι : Nonempty ι := Fintype.card_pos_iff.1 (by lia)
  obtain ⟨v, hvX, hvm, -⟩ := hone hι.some
  obtain ⟨j, α, hα, hvj⟩ := hX v hvX
  obtain ⟨w, hwX, hwm, hwj⟩ := hone j
  obtain ⟨k, β, hβ, hwk⟩ := hX w hwX
  have hjk : j ≠ k := by
    rintro rfl
    rw [hwk, hb.apply_smul_self] at hwj
    exact hwj (by positivity)
  have hvw : v ≠ w := by
    rintro rfl
    rw [hvj, hb.apply_smul_self] at hwj
    exact hwj (by positivity)
  have hpart : X.filter (fun v ↦ c v = m) = {v, w} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset (mem_filter.2 ⟨hvX, hvm⟩)
      (singleton_subset_iff.2 (mem_filter.2 ⟨hwX, hwm⟩))) ?_
    rw [card_pair hvw]
    lia
  obtain ⟨l, hl⟩ : ∃ l, l ∉ ({j, k} : Finset ι) := by
    by_contra! hall
    have h1 : (univ : Finset ι) ⊆ {j, k} := fun l _ ↦ hall l
    have := (card_le_card h1).trans card_le_two
    rw [card_univ, hcard] at this
    lia
  rw [mem_insert, mem_singleton, not_or] at hl
  -- Every part has at least two points on the two rays.
  have htwo : ∀ i, 2 ≤ #{u ∈ X.filter (fun v ↦ 0 < κ j v ∨ 0 < κ k v) | c u = i} := by
    intro i
    by_cases him : i = m
    · refine one_lt_card.2 ⟨v, mem_filter.2 ⟨mem_filter.2 ⟨hvX, .inl ?_⟩, hvm.trans him.symm⟩,
        w, mem_filter.2 ⟨mem_filter.2 ⟨hwX, .inr ?_⟩, hwm.trans him.symm⟩, hvw⟩
      · rw [hvj, hb.apply_smul_self]
        positivity
      · rw [hwk, hb.apply_smul_self]
        positivity
    · have h := hc m i (Ne.symm him)
      rw [hcoe m, hcoe i, hpart, coe_insert, coe_singleton, hvj, hwk] at h
      have := hb.two_le_card (A := X.filter fun v ↦ c v = i)
        (fun u hu ↦ hX u (mem_filter.1 hu).1) hjk hl.1 hl.2 hd hα hβ
        (fun hu ↦ him ((mem_filter.1 hu).2.symm.trans (hvj ▸ hvm)))
        (fun hu ↦ him ((mem_filter.1 hu).2.symm.trans (hwk ▸ hwm))) h
      rwa [filter_comm]
  have h1 := card_eq_sum_card_fiberwise (f := c)
    (s := X.filter fun v ↦ 0 < κ j v ∨ 0 < κ k v) (t := univ) fun _ _ ↦ mem_coe.2 (mem_univ _)
  have h2 := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin r))) ↦ htwo i
  rw [← h1, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, filter_or] at h2
  have h3 := card_union_le (X.filter fun v ↦ 0 < κ j v) (X.filter fun v ↦ 0 < κ k v)
  have := hray j
  have := hray k
  lia

end Rays

/-- The multiples `a b_i`, `1 ≤ a ≤ r - 1`, of the vectors of a simplicial basis: `(d + 1)(r - 1)`
points, with `r - 1` points on each ray. -/
theorem exists_onRays {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) {b : Fin (d + 1) → Fin d → ℝ}
    {κ : Fin (d + 1) → (Fin d → ℝ) →ₗ[ℝ] ℝ} (hb : IsSimplicialBasis d b κ) :
    ∃ X : Finset (Fin d → ℝ), #X = (d + 1) * (r - 1) ∧ OnRays b X ∧
      ∀ i, #{v ∈ X | 0 < κ i v} < r := by
  classical
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  let f : Fin (d + 1) × ℕ → Fin d → ℝ := fun p ↦ ((p.2 : ℝ) + 1) • b p.1
  have hf : Function.Injective f := by
    rintro ⟨i, a⟩ ⟨j, a'⟩ h
    have h1 := congrArg (κ i) h
    simp only [f] at h1
    rw [hb.apply_smul_self] at h1
    by_cases hij : i = j
    · subst hij
      rw [hb.apply_smul_self] at h1
      have h2 : (a : ℝ) + 1 = a' + 1 := mul_right_cancel₀ (by linarith) h1
      have h3 : a = a' := by exact_mod_cast add_right_cancel h2
      rw [h3]
    · rw [hb.apply_smul_of_ne hij] at h1
      have h2 : 0 ≤ ((a : ℝ) + 1) * d := by positivity
      have h3 : (0 : ℝ) ≤ a' := Nat.cast_nonneg _
      linarith
  refine ⟨(univ ×ˢ range (r - 1)).map ⟨f, hf⟩, by simp, fun v hv ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨p, -, rfl⟩ := mem_map.1 hv
    exact ⟨p.1, p.2 + 1, by positivity, rfl⟩
  · have hsub : {v ∈ (univ ×ˢ range (r - 1)).map ⟨f, hf⟩ | 0 < κ i v} ⊆
        (range (r - 1)).image fun a ↦ f (i, a) := by
      intro v hv
      obtain ⟨hv, hpos⟩ := mem_filter.1 hv
      obtain ⟨⟨j, a⟩, hp, rfl⟩ := mem_map.1 hv
      simp only [Function.Embedding.coeFn_mk, f] at hpos ⊢
      by_cases hij : i = j
      · subst hij
        exact mem_image.2 ⟨a, (mem_product.1 hp).2, rfl⟩
      · rw [hb.apply_smul_of_ne hij] at hpos
        have : (0 : ℝ) ≤ a := Nat.cast_nonneg _
        linarith
    have := (card_le_card hsub).trans card_image_le
    rw [card_range] at this
    lia

/-- **Extremal sets** (J. R. Reay, *Several generalizations of Tverberg's theorem*, Corollary 2.1):
for `d ≥ 2` and `r ≥ 2` there is a set of `(d + 1)(r - 1)` points in `ℝ^d`, one less than Tverberg's
number, such that in every partition into `r` parts with pairwise intersecting convex hulls each
part has at least three points. -/
theorem exists_forall_three_le_card {d r : ℕ} (hd : 2 ≤ d) (hr : 2 ≤ r) :
    ∃ X : Finset (Fin d → ℝ), #X = (d + 1) * (r - 1) ∧ ∀ c : (Fin d → ℝ) → Fin r,
      (∀ i j, i ≠ j → (convexHull ℝ {v | v ∈ X ∧ c v = i} ∩
        convexHull ℝ {v | v ∈ X ∧ c v = j}).Nonempty) → ∀ i, 3 ≤ #{v ∈ X | c v = i} := by
  obtain ⟨b, κ, hb⟩ := exists_isSimplicialBasis d
  obtain ⟨X, hX, hrays, hcount⟩ := exists_onRays (r := r) (by lia) (by lia) hb
  exact ⟨X, hX, fun c hc ↦
    three_le_card_of_pairwise_inter hb (Fintype.card_fin _) hd hr hrays hcount hc⟩

/-- **A lower bound for pairwise intersections** (J. R. Reay, *Several generalizations of Tverberg's
theorem*, Theorem 2 and Corollary 2.2): for `d ≥ 2` and `r ≥ 2` the number `T(d, r, 2)` is at least
the minimum of `3 r` and Tverberg's number `(d + 1)(r - 1) + 1`. -/
theorem min_le_reayNumber_two {d r : ℕ} (hd : 2 ≤ d) (hr : 2 ≤ r) :
    min (3 * r) ((d + 1) * (r - 1) + 1) ≤ reayNumber d r 2 := by
  classical
  obtain ⟨b, κ, hb⟩ := exists_isSimplicialBasis d
  obtain ⟨X, hX, hrays, hcount⟩ := exists_onRays (r := r) (by lia) (by lia) hb
  obtain ⟨Y, hY, hYc⟩ := exists_subset_card_eq (s := X)
    (n := min (3 * r - 1) ((d + 1) * (r - 1))) (by rw [hX]; exact min_le_right _ _)
  suffices h : ¬ IsPartlyDivisible r 2 Y by
    have := card_lt_reayNumber (by lia) h
    lia
  rintro ⟨c, hc⟩
  have h3 := three_le_card_of_pairwise_inter hb (Fintype.card_fin _) hd hr
    (fun v hv ↦ hrays v (hY hv))
    (fun i ↦ (card_le_card (filter_subset_filter _ hY)).trans_lt (hcount i)) (c := c)
    fun i j hij ↦ by simpa [hij] using hc {i, j} (card_pair hij)
  have h1 := card_eq_sum_card_fiberwise (f := c) (s := Y) (t := univ)
    fun _ _ ↦ mem_coe.2 (mem_univ _)
  have h2 := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin r))) ↦ h3 i
  rw [← h1, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h2
  lia

/-- **The plane** (J. R. Reay, *Several generalizations of Tverberg's theorem*, Theorem 2, first
case): `T(2, r, 2) = 3 r - 2`, Tverberg's number. -/
theorem reayNumber_two_two {r : ℕ} (hr : 2 ≤ r) : reayNumber 2 r 2 = 3 * (r - 1) + 1 := by
  have h1 := min_le_reayNumber_two (d := 2) le_rfl hr
  have h2 := reayNumber_le (d := 2) (r := r) (n := 2) (by lia)
  lia

/-- **Three parts in dimension three** (J. R. Reay, *Several generalizations of Tverberg's theorem*,
Theorem 2, second case): `T(3, 3, 2) = 9`, Tverberg's number. -/
theorem reayNumber_three_three_two : reayNumber 3 3 2 = 9 := by
  have h1 := min_le_reayNumber_two (d := 3) (r := 3) (by lia) (by lia)
  have h2 := reayNumber_le (d := 3) (r := 3) (n := 2) (by lia)
  lia

/-- **Bounds in dimension three** (J. R. Reay, *Several generalizations of Tverberg's theorem*,
Corollary 2.2): `3 r ≤ T(3, r, n) ≤ 4 r - 3` for `r ≥ 3` and `n = 2, 3`. -/
theorem reayNumber_three_bounds {r n : ℕ} (hr : 3 ≤ r) (hn : n = 2 ∨ n = 3) :
    3 * r ≤ reayNumber 3 r n ∧ reayNumber 3 r n ≤ 4 * r - 3 := by
  have h1 := min_le_reayNumber_two (d := 3) (r := r) (by lia) (by lia)
  have h2 := reayNumber_le (d := 3) (r := r) (n := n) (by lia)
  have h3 := reayNumber_mono (d := 3) (r := r) (n := 2) (n' := n) (by lia) (by lia) (by lia)
  lia

end TopComb.DivisibleSets
