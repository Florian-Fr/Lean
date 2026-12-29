module

public import Mathlib.Algebra.Polynomial.BigOperators
public import TopComb.AbstractConvexity.UnionsOfConvexSets

/-!
# Bounds for partitions for unions of convex sets in special cases

Let `f_r(d, s)` be the least number such that every set of `f_r(d, s)` points of `ℝ^d` can be
divided into `r` parts such that sets `A_1, …, A_r` that contain the parts have a common point if
each of them is a union of `s` convex sets.

* `TopComb.AbstractConvexity.unionPartitionNumber_line_le`: `f_r(1, s) ≤ r (r - 1) (s + 1) + 1`. The
  points of the line are colored periodically with `r` colors. A union of `s` intervals that
  contains all points of one color misses points in at most `s + 1` of the gaps between the points
  of this color, and at most `r - 1` points in each of them.
* `TopComb.AbstractConvexity.lt_four_mul_unionPartitionNumber`:
  `f_r(d, s) > (⌊d / 2⌋ + 1) ⌊(s - 1) / 2⌋ r² / 4` for even `r`. The points lie on the moment curve
  and are divided into consecutive blocks. In every block some color occurs at most `⌊d / 2⌋` times,
  and the convex hull of these points is disjoint from the convex hull of all other points.

## References

* N. Alon, S. Smorodinsky, *Extended VC-dimension, and Radon and Tverberg type theorems for unions
  of convex sets*, arXiv:2506.17777, Section 5.
-/

@[expose] public section

open Finset Module

namespace TopComb.AbstractConvexity

variable {r d s : ℕ}

/-! ### Points on a line -/

/-- A convex set of the line contains all points between two of its points. -/
theorem mem_of_convex_of_le {K : Set (Fin 1 → ℝ)} (hK : Convex ℝ K) {x y w : Fin 1 → ℝ} (hx : x ∈ K)
    (hy : y ∈ K) (h1 : x 0 ≤ w 0) (h2 : w 0 ≤ y 0) : w ∈ K := by
  let ℓ : (Fin 1 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0
  have h3 : (ℓ '' K).OrdConnected := (hK.linear_image ℓ).ordConnected
  obtain ⟨v, hv, hvw⟩ := h3.out ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨h1, h2⟩
  have h4 : v = w := funext fun i => by
    rw [Subsingleton.elim i 0]
    exact hvw
  exact h4 ▸ hv

/-- Let `n` points `p a` of a line, in increasing order, be colored periodically with `r` colors. A
union of `s` convex sets that contains all points of color `i` misses at most `(s + 1) (r - 1)` of
the points. -/
theorem card_notMem_le {n : ℕ} {p : Fin n → Fin 1 → ℝ} (hp : StrictMono fun a => p a 0)
    {A : Set (Fin 1 → ℝ)} (hA : IsUnionOfConvex
      (Convex.ConvexStructure.ofModule (Fin 1 → ℝ)).toClosureSpace s A) {i : ℕ} (hi : i < r)
    (hiA : ∀ a : Fin n, (a : ℕ) % r = i → p a ∈ A) [DecidablePred fun a => p a ∉ A] :
    #{a | p a ∉ A} ≤ (s + 1) * (r - 1) := by
  classical
  obtain ⟨K, hK, rfl⟩ := hA
  let U : Finset (Fin n) := {a | p a ∉ ⋃ j, K j}
  have hr : 0 < r := by omega
  -- the number of the gap that contains `a`; the gap `k` ends with the point `i + k r`
  let g : Fin n → ℕ := fun a => (a + (r - 1 - i)) / r
  have hg1 : ∀ a : Fin n, (a : ℕ) + (r - 1 - i) < r * g a + r := fun a => by
    have := Nat.lt_mul_div_succ ((a : ℕ) + (r - 1 - i)) hr
    rwa [mul_add, mul_one] at this
  have hg2 : ∀ a : Fin n, r * g a ≤ (a : ℕ) + (r - 1 - i) := fun a => Nat.mul_div_le _ _
  have hend : ∀ k (h : i + r * k < n), p ⟨i + r * k, h⟩ ∈ ⋃ j, K j := fun k h => hiA _ (by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi])
  -- the gaps with a point that is missed
  have h1 : #(U.image g) ≤ s + 1 := by
    rw [← card_filter_add_card_filter_not (s := U.image g) fun k => i + r * k < n]
    refine Nat.add_le_add ?_ ?_
    · have h2 : ∀ k : {k // k ∈ (U.image g).filter fun k => i + r * k < n},
          ∃ j, p ⟨i + r * k, (mem_filter.1 k.2).2⟩ ∈ K j := fun k =>
        Set.mem_iUnion.1 (hend _ (mem_filter.1 k.2).2)
      choose j hj using h2
      rw [← Fintype.card_coe]
      refine (Fintype.card_le_of_injective j ?_).trans_eq (Fintype.card_fin s)
      -- the right ends of two such gaps lie in different convex sets
      have h3 : ∀ k l, j k = j l → (k : ℕ) < l → False := by
        intro k l hkl hlt
        obtain ⟨a, ha, hal⟩ := mem_image.1 (mem_filter.1 l.2).1
        refine (mem_filter.1 ha).2 (Set.mem_iUnion.2 ⟨j l, mem_of_convex_of_le (hK _) (hkl ▸ hj k)
          (hj l) (hp.monotone (Fin.le_def.2 ?_)) (hp.monotone (Fin.le_def.2 ?_))⟩)
        · have h4 := hg2 a
          have h5 : r * k + r ≤ r * l := by
            rw [← Nat.mul_succ]
            exact Nat.mul_le_mul_left r hlt
          rw [hal] at h4
          change i + r * k ≤ a
          omega
        · have h4 := hg1 a
          rw [hal] at h4
          change (a : ℕ) ≤ i + r * l
          omega
      intro k l hkl
      rcases lt_trichotomy (k : ℕ) l with h | h | h
      exacts [(h3 k l hkl h).elim, Subtype.ext h, (h3 l k hkl.symm h).elim]
    · -- at most one gap ends after the last point
      have h3 : ∀ k ∈ U.image g, ∀ l ∈ U.image g, ¬ i + r * k < n → k < l → False := by
        intro k _ l hl hk hlt
        obtain ⟨a, -, hal⟩ := mem_image.1 hl
        have h4 := hg2 a
        have h5 : r * k + r ≤ r * l := by
          rw [← Nat.mul_succ]
          exact Nat.mul_le_mul_left r hlt
        rw [hal] at h4
        have := a.2
        omega
      refine card_le_one.2 fun k hk l hl => ?_
      rw [mem_filter] at hk hl
      rcases lt_trichotomy k l with h | h | h
      exacts [(h3 k hk.1 l hl.1 hk.2 h).elim, h, (h3 l hl.1 k hk.1 hl.2 h).elim]
  change #U ≤ _
  rw [card_eq_sum_card_image g U]
  refine (sum_le_card_nsmul _ _ (r - 1) fun k _ => ?_).trans (Nat.mul_le_mul_right _ h1)
  refine (card_le_card_of_injOn (t := range (r - 1))
    (fun a : Fin n => (a : ℕ) + (r - 1 - i) - r * k)
    (fun a ha => ?_) fun a ha b hb hab => ?_).trans_eq (card_range _)
  · obtain ⟨haU, rfl⟩ := mem_filter.1 (mem_coe.1 ha)
    have h4 := hg1 a
    have h5 := hg2 a
    refine mem_coe.2 (mem_range.2 ?_)
    dsimp only
    refine lt_of_le_of_ne (by omega) fun h6 => ?_
    have h7 : (a : ℕ) = i + r * g a := by omega
    refine (mem_filter.1 haU).2 (hiA a ?_)
    rw [h7, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  · have h4 := (mem_filter.1 (mem_coe.1 ha)).2 ▸ hg2 a
    have h5 := (mem_filter.1 (mem_coe.1 hb)).2 ▸ hg2 b
    dsimp only at hab
    exact Fin.ext (by omega)

/-- **Partitions for unions of convex sets on a line.** Every set of more than `r (r - 1) (s + 1)`
points of a line can be divided into `r` parts such that unions of `s` convex sets that contain the
parts always have a common point. -/
theorem hasUnionPartition_line (hr : 1 ≤ r) {P : Finset (Fin 1 → ℝ)}
    (hP : r * (r - 1) * (s + 1) < #P) :
    HasUnionPartition (Convex.ConvexStructure.ofModule (Fin 1 → ℝ)).toClosureSpace
      (fun _ : Fin r => s) P := by
  classical
  have hinj : Function.Injective fun x : Fin 1 → ℝ => x 0 := fun x y h => funext fun i => by
    rw [Subsingleton.elim i 0]
    exact h
  let Q : Finset ℝ := P.image fun x => x 0
  have hQ : #Q = #P := card_image_of_injective _ hinj
  let q := Q.orderEmbOfFin hQ
  let p : Fin #P → Fin 1 → ℝ := fun a _ => q a
  have hp : StrictMono fun a => p a 0 := q.strictMono
  have hpP : ∀ a, p a ∈ P := fun a => by
    obtain ⟨x, hx, hxa⟩ := mem_image.1 (Q.orderEmbOfFin_mem hQ a)
    have h1 : x = p a := hinj hxa
    exact h1 ▸ hx
  refine ⟨fun x => if h : ∃ a, p a = x then ⟨h.choose % r, Nat.mod_lt _ hr⟩ else ⟨0, hr⟩,
    fun A hA hcA => ?_⟩
  have h1 : ∀ (i : Fin r) (a : Fin #P), (a : ℕ) % r = i → p a ∈ A i := by
    intro i a ha
    refine hcA i ⟨hpP a, ?_⟩
    have h : ∃ b, p b = p a := ⟨a, rfl⟩
    have h2 : h.choose = a := hp.injective (congrFun h.choose_spec 0)
    refine (dite_eq_left h).trans (Fin.ext ?_)
    change ((h.choose : Fin #P) : ℕ) % r = i
    rw [h2, ha]
  have h2 : ∃ a, ∀ i, p a ∈ A i := by
    by_contra! h
    have h3 : (univ : Finset (Fin #P)) ⊆ univ.biUnion fun i : Fin r => {a | p a ∉ A i} :=
      fun a _ => by
        obtain ⟨i, hi⟩ := h a
        exact mem_biUnion.2 ⟨i, mem_univ i, mem_filter.2 ⟨mem_univ a, hi⟩⟩
    have h4 := (card_le_card h3).trans (card_biUnion_le_card_mul _ _ ((s + 1) * (r - 1))
      fun i _ => card_notMem_le hp (hA i) i.2 (h1 i))
    rw [card_univ, card_univ, Fintype.card_fin, Fintype.card_fin] at h4
    refine absurd hP (not_lt.2 (h4.trans_eq ?_))
    ring
  obtain ⟨a, ha⟩ := h2
  exact ⟨p a, Set.mem_iInter.2 ha⟩

/-- **The bound for the line**: `f_r(1, s) ≤ r (r - 1) (s + 1) + 1`. This is Theorem 5.4 of N. Alon,
S. Smorodinsky, *Extended VC-dimension, and Radon and Tverberg type theorems for unions of convex
sets*, arXiv:2506.17777. -/
theorem unionPartitionNumber_line_le (hr : 1 ≤ r) (s : ℕ) :
    unionPartitionNumber (Convex.ConvexStructure.ofModule (Fin 1 → ℝ)).toClosureSpace
      (fun _ : Fin r => s) ≤ r * (r - 1) * (s + 1) + 1 :=
  Nat.sInf_le fun _ hP => hasUnionPartition_line hr hP

/-! ### Blocks of points on the moment curve -/

/-- Let `w ρ` blocks of `(δ + 1) ρ` elements be colored with `2 ρ` colors. For every block a color
can be chosen that occurs at most `δ` times in the block, such that every color is chosen for at
most `w` blocks. -/
theorem exists_block_colors {δ w ρ : ℕ} (c : Fin (w * ρ) → Fin ((δ + 1) * ρ) → Fin (2 * ρ)) :
    ∃ κ : Fin (w * ρ) → Fin (2 * ρ), (∀ q, #{j | c q j = κ q} ≤ δ) ∧
      ∀ i, #{q | κ q = i} ≤ w := by
  classical
  let G : Fin (w * ρ) → Finset (Fin (2 * ρ)) := fun q => {i | #{j | c q j = i} ≤ δ}
  have hG : ∀ q, ρ ≤ #(G q) := by
    intro q
    have h1 : (δ + 1) * #{i | ¬ #{j | c q j = i} ≤ δ} ≤ (δ + 1) * ρ := by
      calc (δ + 1) * #{i | ¬ #{j | c q j = i} ≤ δ}
          ≤ ∑ i with ¬ #{j | c q j = i} ≤ δ, #{j | c q j = i} := by
            rw [mul_comm, ← smul_eq_mul]
            exact card_nsmul_le_sum _ _ _ fun i hi =>
              Nat.succ_le_of_lt (not_le.1 (mem_filter.1 hi).2)
        _ ≤ ∑ i, #{j | c q j = i} := sum_le_sum_of_subset (filter_subset _ _)
        _ = (δ + 1) * ρ := by
            rw [← card_eq_sum_card_fiberwise fun _ _ => mem_univ _, card_univ, Fintype.card_fin]
    have h2 := Nat.le_of_mul_le_mul_left h1 (Nat.succ_pos δ)
    have h3 := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * ρ))))
      fun i => #{j | c q j = i} ≤ δ
    rw [card_univ, Fintype.card_fin] at h3
    change ρ ≤ #{i | #{j | c q j = i} ≤ δ}
    omega
  obtain ⟨g, hg, hgG⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    fun q : Fin (w * ρ) => G q ×ˢ (univ : Finset (Fin w))).1 fun T => by
      rcases T.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
      · simp
      · refine le_trans ?_ (card_le_card (subset_biUnion_of_mem
          (fun q : Fin (w * ρ) => G q ×ˢ (univ : Finset (Fin w))) hq))
        rw [card_product, card_univ, Fintype.card_fin]
        exact ((card_le_univ T).trans_eq ((Fintype.card_fin _).trans (mul_comm w ρ))).trans
          (Nat.mul_le_mul_right w (hG q))
  refine ⟨fun q => (g q).1, fun q => (mem_filter.1 (mem_product.1 (hgG q)).1).2, fun i => ?_⟩
  refine (card_le_card_of_injOn (fun q => (g q).2) (fun _ _ => mem_univ _)
    fun q hq q' hq' h => hg (Prod.ext ?_ h)).trans_eq (card_fin w)
  exact (mem_filter.1 hq).2.trans (mem_filter.1 hq').2.symm

/-- The point `(t, t², …, t^d)` of the moment curve. -/
def momentPoint (d : ℕ) (t : ℝ) : Fin d → ℝ := fun k => t ^ ((k : ℕ) + 1)

/-- **Few points of the moment curve span a face.** If `T` has at most `⌊d / 2⌋` elements and is
disjoint from `T'`, then the convex hulls of the points of the moment curve in `ℝ^d` with parameters
in `T` and in `T'` are disjoint. -/
theorem disjoint_convexHull_momentPoint {T : Finset ℝ} {T' : Set ℝ} (hT : 2 * #T ≤ d)
    (h : ∀ t ∈ T', t ∉ T) :
    Disjoint (convexHull ℝ (momentPoint d '' T)) (convexHull ℝ (momentPoint d '' T')) := by
  -- the polynomial with double zeros in `T`
  let g : Polynomial ℝ := ∏ a ∈ T, (Polynomial.X - Polynomial.C a) ^ 2
  have hg : g.natDegree < d + 1 := by
    refine Nat.lt_succ_of_le (le_trans ((Polynomial.natDegree_prod_le _ _).trans
      (sum_le_card_nsmul _ _ 2 fun a _ => ?_)) (by rwa [smul_eq_mul, mul_comm]))
    exact (Polynomial.natDegree_pow_le.trans (by rw [Polynomial.natDegree_X_sub_C]))
  have heval : ∀ t, g.eval t = ∏ a ∈ T, (t - a) ^ 2 := fun t => by
    simp [g, Polynomial.eval_prod]
  let φ : (Fin d → ℝ) →ₗ[ℝ] ℝ := ∑ k : Fin d, g.coeff (k + 1) • LinearMap.proj k
  have hφ : ∀ t, φ (momentPoint d t) = g.eval t - g.coeff 0 := fun t => by
    rw [Polynomial.eval_eq_sum_range' hg, sum_range_succ', pow_zero, mul_one, add_sub_cancel_right,
      ← Fin.sum_univ_eq_sum_range fun k => g.coeff (k + 1) * t ^ (k + 1)]
    simp [φ, momentPoint, LinearMap.sum_apply]
  refine Set.disjoint_left.2 fun x hx hx' => ?_
  have h1 : φ x = -g.coeff 0 := by
    refine convexHull_min ?_ (convex_hyperplane φ.isLinear (-g.coeff 0)) hx
    rintro _ ⟨t, ht, rfl⟩
    rw [Set.mem_ofPred_eq, hφ, heval, prod_eq_zero (mem_coe.1 ht) (by simp), zero_sub]
  have h2 : -g.coeff 0 < φ x := by
    refine convexHull_min ?_ (convex_halfSpace_gt φ.isLinear (-g.coeff 0)) hx'
    rintro _ ⟨t, ht, rfl⟩
    rw [Set.mem_ofPred_eq, hφ, heval, neg_lt_sub_iff_lt_add, lt_add_iff_pos_right]
    refine prod_pos fun a ha => ?_
    have h3 : t - a ≠ 0 := sub_ne_zero.2 fun h3 => h t ht (h3 ▸ ha)
    positivity
  exact h2.ne' h1

/-- **Points without a partition for unions of convex sets.** For `d ≥ 1`, `s ≥ 1` and `ρ ≥ 1` there
is a set of `(⌊d / 2⌋ + 1) ⌊(s - 1) / 2⌋ ρ²` points of `ℝ^d` such that for every partition into `2
ρ` parts there are unions of `s` convex sets without a common point that contain the parts. -/
theorem exists_not_hasUnionPartition (hd : 1 ≤ d) (hs : 1 ≤ s) {ρ : ℕ} (hρ : 1 ≤ ρ) :
    ∃ P : Finset (Fin d → ℝ), #P = (d / 2 + 1) * ((s - 1) / 2) * ρ ^ 2 ∧
      ¬ HasUnionPartition (Convex.ConvexStructure.ofModule (Fin d → ℝ)).toClosureSpace
        (fun _ : Fin (2 * ρ) => s) P := by
  classical
  set δ := d / 2 with hδ
  set w := (s - 1) / 2 with hw
  let m := (δ + 1) * ρ
  let τ : Fin (w * ρ) × Fin m → ℝ := fun a => ((a.1 * m + a.2 + 1 : ℕ) : ℝ)
  have hτ : Function.Injective τ := by
    intro a b hab
    have h1 : (a.1 : ℕ) * m + a.2 = b.1 * m + b.2 := Nat.succ_injective (Nat.cast_injective hab)
    have hm : 0 < m := Nat.mul_pos (Nat.succ_pos _) hρ
    have h2 := congrArg (· / m) h1
    have h3 := congrArg (· % m) h1
    simp only [mul_comm _ m, Nat.mul_add_div hm, Nat.div_eq_of_lt a.2.2,
      Nat.div_eq_of_lt b.2.2, Nat.mul_add_mod, Nat.mod_eq_of_lt a.2.2, Nat.mod_eq_of_lt b.2.2,
      add_zero] at h2 h3
    exact Prod.ext (Fin.ext h2) (Fin.ext h3)
  let o : Fin d := ⟨0, hd⟩
  have ho : ∀ t, momentPoint d t o = t := fun t => by simp [momentPoint, o]
  let z : Fin (w * ρ) × Fin m → Fin d → ℝ := fun a => momentPoint d (τ a)
  have hz : Function.Injective z := fun a b hab => hτ (by
    rw [← ho (τ a), ← ho (τ b)]
    exact congrFun hab o)
  refine ⟨univ.image z, ?_, ?_⟩
  · rw [card_image_of_injective _ hz, card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
    simp only [m]
    ring
  rintro ⟨c, hc⟩
  obtain ⟨κ, hκ, hκw⟩ := exists_block_colors fun q j => c (z (q, j))
  -- the numbers of the convex sets for the color `i`; the blocks with the color `i` are alone
  let N : Fin (2 * ρ) → Fin (w * ρ) → ℕ := fun i q => #{q' | q' < q ∧ κ q' = i}
  let k : Fin (2 * ρ) → Fin (w * ρ) → ℕ := fun i q => 2 * N i q + if κ q = i then 1 else 0
  have hN : ∀ i q q', q' < q → κ q' = i → N i q' + 1 ≤ N i q := fun i q q' hlt hi => by
    have h1 : insert q' ({q'' | q'' < q' ∧ κ q'' = i} : Finset (Fin (w * ρ))) ⊆
        ({q'' | q'' < q ∧ κ q'' = i} : Finset (Fin (w * ρ))) := by
      refine insert_subset (mem_filter.2 ⟨mem_univ _, hlt, hi⟩) fun a ha => ?_
      obtain ⟨-, h1, h2⟩ := mem_filter.1 ha
      exact mem_filter.2 ⟨mem_univ _, h1.trans hlt, h2⟩
    have h2 := card_le_card h1
    rwa [card_insert_of_notMem fun h => (mem_filter.1 h).2.1.ne rfl] at h2
  have hNm : ∀ i q q', q' ≤ q → N i q' ≤ N i q := fun i q q' hle =>
    card_le_card fun a ha => by
      obtain ⟨-, h1, h2⟩ := mem_filter.1 ha
      exact mem_filter.2 ⟨mem_univ _, h1.trans_le hle, h2⟩
  have hks : ∀ i q, k i q < s := fun i q => by
    have h1 : N i q + (if κ q = i then 1 else 0) ≤ w := by
      refine le_trans ?_ (hκw i)
      split_ifs with h
      · have h1 : insert q ({q'' | q'' < q ∧ κ q'' = i} : Finset (Fin (w * ρ))) ⊆
            ({q'' | κ q'' = i} : Finset (Fin (w * ρ))) := by
          refine insert_subset (mem_filter.2 ⟨mem_univ _, h⟩) fun a ha => ?_
          exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 ha).2.2⟩
        have h2 := card_le_card h1
        rwa [card_insert_of_notMem fun h => (mem_filter.1 h).2.1.ne rfl] at h2
      · rw [add_zero]
        exact card_le_card fun a ha => mem_filter.2 ⟨mem_univ _, (mem_filter.1 ha).2.2⟩
    simp only [k]
    split_ifs at h1 ⊢ <;> omega
  have hlt : ∀ q q', k (κ q) q' < k (κ q) q → q' < q := fun q q' h => by
    by_contra! hle
    rcases hle.eq_or_lt with rfl | hlt
    · exact h.ne rfl
    · have h1 := hN (κ q) q' q hlt rfl
      simp only [k, ite_true] at h
      omega
  have hgt : ∀ q q', k (κ q) q < k (κ q) q' → q < q' := fun q q' h => by
    by_contra! hle
    rcases hle.eq_or_lt with rfl | hlt
    · exact h.ne rfl
    · by_cases h1 : κ q' = κ q
      · have h2 := hN (κ q) q q' hlt h1
        simp only [k, h1, ite_true] at h
        omega
      · have h2 := hNm (κ q) q q' hlt.le
        simp only [k, h1, ite_true, ite_false] at h
        omega
  have hkq : ∀ q q', k (κ q) q' = k (κ q) q → q' = q := fun q q' h => by
    rcases lt_trichotomy q' q with h1 | h1 | h1
    · by_cases h2 : κ q' = κ q
      · have h3 := hN (κ q) q q' h1 h2
        simp only [k, h2, ite_true] at h
        omega
      · simp only [k, h2, ite_true, ite_false] at h
        omega
    · exact h1
    · have h3 := hN (κ q) q' q h1 rfl
      simp only [k, ite_true] at h
      split_ifs at h <;> omega
  -- the unions of convex sets
  let S : Fin (2 * ρ) → Fin s → Set (Fin (w * ρ) × Fin m) := fun i l =>
    {a | c (z a) = i ∧ k i a.1 = l}
  obtain ⟨x, hx⟩ := hc (fun i => ⋃ l, convexHull ℝ (z '' S i l))
    (fun i => ⟨fun l => convexHull ℝ (z '' S i l), fun l => convex_convexHull ℝ _, rfl⟩)
    fun i y hy => by
      obtain ⟨a, -, rfl⟩ := mem_image.1 hy.1
      exact Set.mem_iUnion.2 ⟨⟨k i a.1, hks i a.1⟩, subset_convexHull ℝ _ ⟨a, ⟨hy.2, rfl⟩, rfl⟩⟩
  rw [Set.mem_iInter] at hx
  let ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj o
  have hℓ : ∀ a, ℓ (z a) = τ a := fun a => ho _
  -- the last block that begins before the first coordinate of `x`
  let R : Finset (Fin (w * ρ)) := {q | ((q * m + 1 : ℕ) : ℝ) ≤ ℓ x}
  have hR : R.Nonempty := by
    by_contra hR
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hR
    obtain ⟨l, hl⟩ := Set.mem_iUnion.1 (hx ⟨0, by omega⟩)
    have h1 : ℓ x < ℓ x := by
      refine convexHull_min ?_ (convex_halfSpace_gt ℓ.isLinear (ℓ x)) hl
      rintro _ ⟨a, -, rfl⟩
      rw [Set.mem_ofPred_eq, hℓ]
      refine (not_le.1 (hR (mem_univ a.1))).trans_le (Nat.cast_le.2 ?_)
      omega
    exact h1.ne rfl
  obtain ⟨q, hq, hqmax⟩ := exists_max_image R id hR
  -- `x` lies in the convex hull of the points of the chosen color in this block
  have h1 : x ∈ convexHull ℝ (z '' {a | c (z a) = κ q ∧ a.1 = q}) := by
    obtain ⟨l, hl⟩ := Set.mem_iUnion.1 (hx (κ q))
    rcases lt_trichotomy (l : ℕ) (k (κ q) q) with h | h | h
    · exfalso
      have h2 : ℓ x ≤ ((q * m : ℕ) : ℝ) := by
        refine convexHull_min ?_ (convex_halfSpace_le ℓ.isLinear _) hl
        rintro _ ⟨a, ⟨-, ha⟩, rfl⟩
        rw [Set.mem_ofPred_eq, hℓ]
        have h3 : (a.1 : ℕ) + 1 ≤ q := hlt q a.1 (ha ▸ h)
        have h4 := Nat.mul_le_mul_right m h3
        have h5 := a.2.2
        rw [add_mul, one_mul] at h4
        exact Nat.cast_le.2 (by omega)
      have h3 := (Nat.cast_le (α := ℝ)).1 ((mem_filter.1 hq).2.trans h2)
      omega
    · refine convexHull_mono ?_ hl
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨a, ⟨ha.1, hkq q a.1 (ha.2.trans h)⟩, rfl⟩
    · exfalso
      have h2 : ℓ x < ℓ x := by
        refine convexHull_min ?_ (convex_halfSpace_gt ℓ.isLinear (ℓ x)) hl
        rintro _ ⟨a, ⟨-, ha⟩, rfl⟩
        rw [Set.mem_ofPred_eq, hℓ]
        have h3 : q < a.1 := hgt q a.1 (ha ▸ h)
        have h4 : a.1 ∉ R := fun h4 => absurd (hqmax a.1 h4) (not_le.2 h3)
        have h5 : ℓ x < ((a.1 * m + 1 : ℕ) : ℝ) := by simpa [R] using h4
        exact h5.trans_le (Nat.cast_le.2 (by omega))
      exact h2.ne rfl
  -- the points of another color
  obtain ⟨i, hi⟩ : ∃ i, i ≠ κ q := by
    have : Nontrivial (Fin (2 * ρ)) := Fin.nontrivial_iff_two_le.2 (by omega)
    exact exists_ne _
  have h2 : x ∈ convexHull ℝ (z '' {a | c (z a) = i}) := by
    obtain ⟨l, hl⟩ := Set.mem_iUnion.1 (hx i)
    refine convexHull_mono ?_ hl
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, ha.1, rfl⟩
  let T : Finset ℝ := ({j | c (z (q, j)) = κ q} : Finset (Fin m)).image fun j => τ (q, j)
  have hT : 2 * #T ≤ d := by
    have h3 : #T ≤ δ := card_image_le.trans (hκ q)
    omega
  refine Set.disjoint_left.1 (disjoint_convexHull_momentPoint (T' := τ '' {a | c (z a) = i}) hT ?_)
    (convexHull_mono ?_ h1) (convexHull_mono ?_ h2)
  · rintro _ ⟨a, ha, rfl⟩ h3
    obtain ⟨j, hj, hja⟩ := mem_image.1 h3
    have h4 := (mem_filter.1 hj).2
    rw [hτ hja] at h4
    exact hi (ha.symm.trans h4)
  · rintro _ ⟨⟨a, j⟩, ⟨h3, rfl⟩, rfl⟩
    exact ⟨_, mem_coe.2 (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ j, h3⟩)), rfl⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, rfl⟩

/-- **A lower bound for unions of convex sets**: `f_r(d, s) > (⌊d / 2⌋ + 1) ⌊(s - 1) / 2⌋ r² / 4`
for even `r ≥ 2`, `d ≥ 1` and `s ≥ 1`. This is Proposition 5.6 of N. Alon, S. Smorodinsky, *Extended
VC-dimension, and Radon and Tverberg type theorems for unions of convex sets*, arXiv:2506.17777. -/
theorem lt_four_mul_unionPartitionNumber (hd : 1 ≤ d) (hs : 1 ≤ s) (hr : 2 ≤ r) (hr2 : Even r) :
    (d / 2 + 1) * ((s - 1) / 2) * r ^ 2 < 4 * unionPartitionNumber
      (Convex.ConvexStructure.ofModule (Fin d → ℝ)).toClosureSpace (fun _ : Fin r => s) := by
  obtain ⟨ρ, rfl⟩ : ∃ ρ, r = 2 * ρ := hr2.two_dvd
  obtain ⟨P, hP, hno⟩ := exists_not_hasUnionPartition hd hs (by omega : 1 ≤ ρ)
  have h1 : {n | ∀ P : Finset (Fin d → ℝ), n ≤ #P → HasUnionPartition
      (Convex.ConvexStructure.ofModule (Fin d → ℝ)).toClosureSpace
        (fun _ : Fin (2 * ρ) => s) P}.Nonempty := by
    obtain ⟨n, hn⟩ := exists_nat_gt (26 * finrank ℝ (Fin d → ℝ) * ((2 * ρ : ℕ) : ℝ) ^ 2 *
      Real.log ((2 * ρ : ℕ) : ℝ) * (∏ _i : Fin (2 * ρ), (s : ℝ)) *
        Real.log (1 + ∏ _i : Fin (2 * ρ), (s : ℝ)))
    exact ⟨n, fun P hP => hasUnionPartition_ofModule (by rwa [finrank_fin_fun]) hr (fun _ => hs)
      (hn.trans_le (Nat.cast_le.2 hP))⟩
  have h2 : #P < unionPartitionNumber
      (Convex.ConvexStructure.ofModule (Fin d → ℝ)).toClosureSpace (fun _ : Fin (2 * ρ) => s) := by
    by_contra! hle
    exact hno (Nat.sInf_mem h1 P hle)
  rw [hP] at h2
  calc (d / 2 + 1) * ((s - 1) / 2) * (2 * ρ) ^ 2
      = 4 * ((d / 2 + 1) * ((s - 1) / 2) * ρ ^ 2) := by ring
    _ < _ := by omega

end TopComb.AbstractConvexity
