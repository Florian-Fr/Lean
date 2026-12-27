module

public import TopComb.Incidences.MaximumIncidences
public import TopComb.Incidences.UnitDistances

/-!
# The largest number of unit distances

The largest number of pairs of points at distance one among `n` points in the plane, the largest
number of incidences between `m` points and `n` unit circles, and the least number of different
distances among `n` points, as natural numbers.

* `TopComb.Incidences.maxUnitDistances`: the number `U(n)`. It is attained, monotone, and bounds
  the number of pairs with any distance `r > 0` among at most `n` points
  (`TopComb.Incidences.card_distPairs_le_maxUnitDistances`).
* `TopComb.Incidences.maxUnitDistances_eq_choose`, `TopComb.Incidences.maxUnitDistances_four`:
  `U(n) = C(n, 2)` for `n ≤ 3`, and `U(4) = 5`.
* `TopComb.Incidences.maxUnitCircleIncidences`: the largest number of incidences between points and
  unit circles; it is symmetric in the two numbers.
* `TopComb.Incidences.two_mul_maxUnitDistances_le`: two points at distance one give two incidences
  of points and unit circles.
* `TopComb.Incidences.minDistances`: the least number `g(n)` of distances, and
  `TopComb.Incidences.choose_two_le_minDistances_mul`: `C(n, 2) ≤ g(n) U(n)`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 4.1.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.Incidences

/-- The Euclidean plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {m n k m' n' : ℕ} {P : Finset ℝ²} {r : ℝ}

/-! ### Pairs of points with a given distance -/

open scoped Classical in
/-- Every unordered pair at distance `r ≠ 0` is counted twice as an ordered pair. -/
theorem card_filter_dist_eq (P : Finset ℝ²) (hr : r ≠ 0) :
    #{q ∈ P ×ˢ P | dist q.1 q.2 = r} = 2 * #(distPairs P r) := by
  rw [mul_comm, ← smul_eq_mul, ← sum_const]
  rw [card_eq_sum_card_fiberwise (f := fun q : ℝ² × ℝ² => s(q.1, q.2)) (t := distPairs P r)]
  · refine sum_congr rfl fun z hz => ?_
    induction z using Sym2.ind with | _ x y => ?_
    obtain ⟨hx, hy, hxy⟩ := mk_mem_distPairs.1 hz
    have hne : x ≠ y := by
      rintro rfl
      exact hr (by rw [← hxy, dist_self])
    refine Eq.trans ?_ (card_pair (a := (x, y)) (b := (y, x)) fun h => hne (congrArg Prod.fst h))
    congr 1
    ext ⟨a, b⟩
    simp only [mem_filter, mem_product, mem_insert, mem_singleton, Sym2.eq_iff, Prod.mk.injEq]
    constructor
    · exact And.right
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨⟨⟨hx, hy⟩, hxy⟩, .inl ⟨rfl, rfl⟩⟩
      · exact ⟨⟨⟨hy, hx⟩, dist_comm a b ▸ hxy⟩, .inr ⟨rfl, rfl⟩⟩
  · intro q hq
    obtain ⟨hq, hd⟩ := mem_filter.1 (mem_coe.1 hq)
    exact mem_coe.2 (mk_mem_distPairs.2 ⟨(mem_product.1 hq).1, (mem_product.1 hq).2, hd⟩)

theorem distPairs_mono {P Q : Finset ℝ²} (h : P ⊆ Q) (r : ℝ) : distPairs P r ⊆ distPairs Q r := by
  intro z hz
  induction z using Sym2.ind with | _ x y => ?_
  obtain ⟨hx, hy, hxy⟩ := mk_mem_distPairs.1 hz
  exact mk_mem_distPairs.2 ⟨h hx, h hy, hxy⟩

/-- Among `n` points at most `C(n, 2)` pairs have the distance `r ≠ 0`. -/
theorem card_distPairs_le_choose (P : Finset ℝ²) (hr : r ≠ 0) :
    #(distPairs P r) ≤ (#P).choose 2 := by
  classical
  have h1 : #{q ∈ P ×ˢ P | dist q.1 q.2 = r} ≤ #P.offDiag := card_le_card fun q hq => by
    obtain ⟨hq, hd⟩ := mem_filter.1 hq
    refine mem_offDiag.2 ⟨(mem_product.1 hq).1, (mem_product.1 hq).2, fun h => hr ?_⟩
    rw [← hd, h, dist_self]
  rw [card_filter_dist_eq P hr, offDiag_card, ← Nat.mul_sub_one] at h1
  rw [Nat.choose_two_right]
  omega

/-! ### The number `U(n)` -/

/-- **The largest number of unit distances** `U(n)`: the maximum of the number of unordered pairs of
points at distance one in a set of `n` points in the plane. -/
def maxUnitDistances (n : ℕ) : ℕ :=
  sSup {k | ∃ P : Finset ℝ², #P = n ∧ #(distPairs P 1) = k}

private theorem bddAbove_unitDistances (n : ℕ) :
    BddAbove {k | ∃ P : Finset ℝ², #P = n ∧ #(distPairs P 1) = k} := by
  refine ⟨n.choose 2, ?_⟩
  rintro _ ⟨P, rfl, rfl⟩
  exact card_distPairs_le_choose P one_ne_zero

/-- The maximum `U(n)` is attained. -/
theorem exists_card_distPairs_eq_maxUnitDistances (n : ℕ) :
    ∃ P : Finset ℝ², #P = n ∧ #(distPairs P 1) = maxUnitDistances n := by
  obtain ⟨P, hP⟩ := Infinite.exists_subset_card_eq ℝ² n
  have h : {k | ∃ P : Finset ℝ², #P = n ∧ #(distPairs P 1) = k}.Nonempty := ⟨_, P, hP, rfl⟩
  exact Nat.sSup_mem h (bddAbove_unitDistances n)

private theorem card_distPairs_one_le (hP : #P ≤ n) : #(distPairs P 1) ≤ maxUnitDistances n := by
  obtain ⟨Q, hPQ, hQ⟩ := Infinite.exists_superset_card_eq P n hP
  exact (card_le_card (distPairs_mono hPQ 1)).trans
    (le_csSup (bddAbove_unitDistances n) ⟨Q, hQ, rfl⟩)

/-- `U(n)` bounds the number of pairs with any fixed distance `r > 0` among at most `n` points. -/
theorem card_distPairs_le_maxUnitDistances (hr : 0 < r) (hP : #P ≤ n) :
    #(distPairs P r) ≤ maxUnitDistances n := by
  classical
  have hinj : Function.Injective fun x : ℝ² => r⁻¹ • x := smul_right_injective _ (by positivity)
  have hd (x y : ℝ²) : dist (r⁻¹ • x) (r⁻¹ • y) = r⁻¹ * dist x y := by
    rw [dist_smul₀, Real.norm_of_nonneg (by positivity)]
  have h1 : #{q ∈ P ×ˢ P | dist q.1 q.2 = r} ≤
      #{q ∈ (P.image fun x => r⁻¹ • x) ×ˢ (P.image fun x => r⁻¹ • x) | dist q.1 q.2 = 1} := by
    refine card_le_card_of_injOn (fun q => (r⁻¹ • q.1, r⁻¹ • q.2)) (fun q hq => ?_) ?_
    · obtain ⟨hq, h⟩ := mem_filter.1 (mem_coe.1 hq)
      refine mem_coe.2 (mem_filter.2 ⟨mem_product.2 ⟨mem_image_of_mem _ (mem_product.1 hq).1,
        mem_image_of_mem _ (mem_product.1 hq).2⟩, ?_⟩)
      rw [hd, h, inv_mul_cancel₀ hr.ne']
    · intro q _ q' _ h
      exact Prod.ext (hinj (congrArg Prod.fst h)) (hinj (congrArg Prod.snd h))
  rw [card_filter_dist_eq _ hr.ne', card_filter_dist_eq _ one_ne_zero] at h1
  exact (Nat.le_of_mul_le_mul_left h1 two_pos).trans
    (card_distPairs_one_le (card_image_le.trans hP))

theorem maxUnitDistances_le_iff :
    maxUnitDistances n ≤ k ↔ ∀ P : Finset ℝ², #P = n → #(distPairs P 1) ≤ k := by
  refine ⟨fun h P hP => (card_distPairs_one_le hP.le).trans h, fun h => ?_⟩
  obtain ⟨P, hP, he⟩ := exists_card_distPairs_eq_maxUnitDistances n
  exact he ▸ h P hP

theorem maxUnitDistances_mono (h : m ≤ n) : maxUnitDistances m ≤ maxUnitDistances n :=
  maxUnitDistances_le_iff.2 fun _ hP => card_distPairs_one_le (hP.trans_le h)

theorem maxUnitDistances_le_choose (n : ℕ) : maxUnitDistances n ≤ n.choose 2 :=
  maxUnitDistances_le_iff.2 fun P hP => hP ▸ card_distPairs_le_choose P one_ne_zero

/-- **The theorem of Spencer, Szemerédi and Trotter** for `U(n)`:
`U(n) ≤ 2^(5/3) n^(4/3) + 6 n`. -/
theorem maxUnitDistances_le (n : ℕ) :
    (maxUnitDistances n : ℝ) ≤ (2 : ℝ) ^ (5 / 3 : ℝ) * (n : ℝ) ^ (4 / 3 : ℝ) + 6 * n := by
  obtain ⟨P, rfl, he⟩ := exists_card_distPairs_eq_maxUnitDistances n
  exact he ▸ card_distPairs_le P one_pos

/-- A lower bound for `U(n)` from `n` different points `p i` and a set of pairs `i < j` with
`dist (p i) (p j) = 1`. -/
theorem card_le_maxUnitDistances {ι : Type*} [Fintype ι] [LinearOrder ι] {p : ι → ℝ²}
    (hp : p.Injective) (G : Finset (ι × ι)) (hG : ∀ q ∈ G, q.1 < q.2 ∧ dist (p q.1) (p q.2) = 1) :
    #G ≤ maxUnitDistances (Fintype.card ι) := by
  classical
  refine le_trans ?_ (card_distPairs_one_le (P := univ.map ⟨p, hp⟩) (by simp))
  refine card_le_card_of_injOn (fun q => s(p q.1, p q.2)) (fun q hq => ?_) ?_
  · exact mem_coe.2 (mk_mem_distPairs.2 ⟨mem_map_of_mem ⟨p, hp⟩ (mem_univ q.1),
      mem_map_of_mem ⟨p, hp⟩ (mem_univ q.2), (hG q hq).2⟩)
  · rintro ⟨i, j⟩ hq ⟨i', j'⟩ hq' h
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext (hp h1) (hp h2)
    · obtain rfl : i = j' := hp h1
      obtain rfl : j = i' := hp h2
      exact absurd (hG _ hq).1 (hG _ hq').1.asymm

/-! ### Small values -/

/-- Two equilateral triangles of side one with a common side. -/
private def rhombus : Fin 4 → ℝ² :=
  ![!₂[0, 0], !₂[1, 0], !₂[1 / 2, √3 / 2], !₂[1 / 2, -(√3 / 2)]]

private theorem rhombus_injective : rhombus.Injective := by
  have h3 : (0 : ℝ) < √3 := by positivity
  intro i j h
  have h0 := congrArg (fun x : ℝ² => x 0) h
  have h1 := congrArg (fun x : ℝ² => x 1) h
  fin_cases i <;> fin_cases j <;> simp [rhombus] at h0 h1 ⊢
  all_goals linarith

private theorem dist_rhombus : ∀ i j : Fin 4, i < j → ¬ (i = 2 ∧ j = 3) →
    dist (rhombus i) (rhombus j) = 1 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  intro i j hij hne
  rw [dist_eq_iff_sq zero_le_one]
  fin_cases i <;> fin_cases j <;> simp at hij hne <;> simp [rhombus] <;> nlinarith

private theorem le_maxUnitDistances_small {n : ℕ} (hn : n ≤ 4) :
    #{q : Fin n × Fin n | q.1 < q.2 ∧ ¬ ((q.1 : ℕ) = 2 ∧ (q.2 : ℕ) = 3)} ≤ maxUnitDistances n := by
  have h := card_le_maxUnitDistances (p := rhombus ∘ Fin.castLE hn)
    (rhombus_injective.comp (Fin.castLE_injective hn))
    {q : Fin n × Fin n | q.1 < q.2 ∧ ¬ ((q.1 : ℕ) = 2 ∧ (q.2 : ℕ) = 3)} fun q hq => by
      obtain ⟨-, h1, h2⟩ := mem_filter.1 hq
      refine ⟨h1, dist_rhombus _ _ h1 fun h => h2 ?_⟩
      exact ⟨congrArg Fin.val h.1, congrArg Fin.val h.2⟩
  rwa [Fintype.card_fin] at h

/-- Up to three points can have all their distances equal to one: `U(n) = C(n, 2)` for `n ≤ 3`. -/
theorem maxUnitDistances_eq_choose (hn : n ≤ 3) : maxUnitDistances n = n.choose 2 := by
  refine (maxUnitDistances_le_choose n).antisymm
    (le_trans ?_ (le_maxUnitDistances_small (hn.trans (by norm_num))))
  interval_cases n <;> decide

/-- There are no four points in the plane with all distances equal to one. -/
theorem not_forall_dist_eq_one (a b c d : ℝ²) (hab : dist a b = 1) (hac : dist a c = 1)
    (had : dist a d = 1) (hbc : dist b c = 1) (hbd : dist b d = 1) : dist c d ≠ 1 := by
  intro hcd
  rw [dist_eq_iff_sq zero_le_one] at hab hac had hbc hbd hcd
  set u0 := b 0 - a 0 with hu0
  set u1 := b 1 - a 1 with hu1
  set v0 := c 0 - a 0 with hv0
  set v1 := c 1 - a 1 with hv1
  set w0 := d 0 - a 0 with hw0
  set w1 := d 1 - a 1 with hw1
  have uu : u0 * u0 + u1 * u1 = 1 := by linear_combination hab
  have vv : v0 * v0 + v1 * v1 = 1 := by linear_combination hac
  have ww : w0 * w0 + w1 * w1 = 1 := by linear_combination had
  have uv : u0 * v0 + u1 * v1 = 1 / 2 := by linear_combination (hab + hac - hbc) / 2
  have uw : u0 * w0 + u1 * w1 = 1 / 2 := by linear_combination (hab + had - hbd) / 2
  have vw : v0 * w0 + v1 * w1 = 1 / 2 := by linear_combination (hac + had - hcd) / 2
  have gram : (u0 * u0 + u1 * u1) * ((v0 * v0 + v1 * v1) * (w0 * w0 + w1 * w1) -
      (v0 * w0 + v1 * w1) * (v0 * w0 + v1 * w1)) - (u0 * v0 + u1 * v1) *
      ((u0 * v0 + u1 * v1) * (w0 * w0 + w1 * w1) - (v0 * w0 + v1 * w1) * (u0 * w0 + u1 * w1)) +
      (u0 * w0 + u1 * w1) * ((u0 * v0 + u1 * v1) * (v0 * w0 + v1 * w1) -
      (v0 * v0 + v1 * v1) * (u0 * w0 + u1 * w1)) = 0 := by ring
  rw [uu, vv, ww, uv, uw, vw] at gram
  norm_num at gram

/-- `U(4) = 5`. -/
theorem maxUnitDistances_four : maxUnitDistances 4 = 5 := by
  classical
  refine le_antisymm (maxUnitDistances_le_iff.2 fun P hP => ?_)
    (le_trans (by decide) (le_maxUnitDistances_small le_rfl))
  by_contra! hcon
  have h1 : #{q ∈ P ×ˢ P | dist q.1 q.2 = 1} = 2 * #(distPairs P 1) :=
    card_filter_dist_eq P one_ne_zero
  have h2 : {q ∈ P ×ˢ P | dist q.1 q.2 = 1} = P.offDiag := by
    refine eq_of_subset_of_card_le (fun q hq => ?_) ?_
    · obtain ⟨hq, hd⟩ := mem_filter.1 hq
      refine mem_offDiag.2 ⟨(mem_product.1 hq).1, (mem_product.1 hq).2, fun h => ?_⟩
      rw [h, dist_self] at hd
      exact zero_ne_one hd
    · rw [offDiag_card, hP, h1]
      omega
  have h3 (x) (hx : x ∈ P) (y) (hy : y ∈ P) (hxy : x ≠ y) : dist x y = 1 := by
    have : (x, y) ∈ P.offDiag := mem_offDiag.2 ⟨hx, hy, hxy⟩
    rw [← h2] at this
    exact (mem_filter.1 this).2
  let e := (P.equivFinOfCardEq hP).symm
  have h4 (i j : Fin 4) (hij : i ≠ j) : dist (e i : ℝ²) (e j) = 1 :=
    h3 _ (e i).2 _ (e j).2 fun h => hij (e.injective (Subtype.ext h))
  exact not_forall_dist_eq_one _ _ _ _ (h4 0 1 (by decide)) (h4 0 2 (by decide))
    (h4 0 3 (by decide)) (h4 1 2 (by decide)) (h4 1 3 (by decide)) (h4 2 3 (by decide))

/-! ### Unit circles -/

/-- **The largest number of incidences with unit circles** `I₁circ(m, n)`: the maximum of the number
of pairs of a point of `P` and a point of `C` at distance one, for a set `P` of `m` points and a set
`C` of `n` centres. -/
def maxUnitCircleIncidences (m n : ℕ) : ℕ :=
  maxIncidencesOf (fun p c : ℝ² => dist p c = 1) Set.univ m n

/-- Different points are the centres of different unit circles. -/
theorem injective_unitCircle : Function.Injective fun c : ℝ² => Metric.sphere c 1 := by
  intro c c' h
  by_contra hne
  have h0 : dist c c' ≠ 0 := dist_ne_zero.2 hne
  let x : ℝ² := c + (dist c c')⁻¹ • (c - c')
  have h1 : x ∈ Metric.sphere c 1 := by
    rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      ← dist_eq_norm, inv_mul_cancel₀ h0]
  have h2 : dist x c' = dist c c' + 1 := by
    have : x - c' = (1 + (dist c c')⁻¹) • (c - c') := by
      simp only [x]
      module
    rw [dist_eq_norm, this, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm, add_mul,
      inv_mul_cancel₀ h0, one_mul]
  have h3 : dist x c' = 1 := Metric.mem_sphere.1 ((Set.ext_iff.1 h x).1 h1)
  have h4 : 0 ≤ dist c c' := dist_nonneg
  exact h0 (by linarith)

/-- `I₁circ(m, n)` as the largest number of incidences between `m` points and `n` unit circles,
where the circles are sets of points. -/
theorem maxUnitCircleIncidences_eq (m n : ℕ) : maxUnitCircleIncidences m n =
    maxIncidencesOf (fun (p : ℝ²) (S : Set ℝ²) => p ∈ S) {S | ∃ c, S = Metric.sphere c 1} m n := by
  have h : {S : Set ℝ² | ∃ c, S = Metric.sphere c 1} =
      (fun c : ℝ² => Metric.sphere c 1) '' Set.univ := by
    ext S
    simp [eq_comm]
  rw [h, maxIncidencesOf_image injective_unitCircle]
  rfl

variable (m n) in
open scoped Classical in
/-- The maximum `I₁circ(m, n)` is attained. -/
theorem exists_card_eq_maxUnitCircleIncidences : ∃ P C : Finset ℝ², #P = m ∧ #C = n ∧
    #{q ∈ P ×ˢ C | dist q.1 q.2 = 1} = maxUnitCircleIncidences m n := by
  obtain ⟨P, C, hP, hC, -, h⟩ := exists_card_eq_maxIncidencesOf (fun p c : ℝ² => dist p c = 1) m n
    Set.infinite_univ
  exact ⟨P, C, hP, hC, h⟩

open scoped Classical in
theorem card_le_maxUnitCircleIncidences {P C : Finset ℝ²} (hP : #P ≤ m) (hC : #C ≤ n) :
    #{q ∈ P ×ˢ C | dist q.1 q.2 = 1} ≤ maxUnitCircleIncidences m n :=
  card_le_maxIncidencesOf (fun p c : ℝ² => dist p c = 1) Set.infinite_univ hP hC
    (Set.subset_univ _)

theorem maxUnitCircleIncidences_mono (hm : m ≤ m') (hn : n ≤ n') :
    maxUnitCircleIncidences m n ≤ maxUnitCircleIncidences m' n' :=
  maxIncidencesOf_mono Set.infinite_univ hm hn

/-- Points and centres of unit circles can be exchanged. -/
theorem maxUnitCircleIncidences_comm (m n : ℕ) :
    maxUnitCircleIncidences m n = maxUnitCircleIncidences n m := by
  rw [maxUnitCircleIncidences, ← maxIncidencesOf_swap, maxUnitCircleIncidences]
  simp_rw [dist_comm]

/-- **Unit distances as incidences**: the unit circles around the points of a set give two
incidences for every pair of points at distance one, so `U(n) ≤ I₁circ(n, n) / 2`. -/
theorem two_mul_maxUnitDistances_le (n : ℕ) :
    2 * maxUnitDistances n ≤ maxUnitCircleIncidences n n := by
  classical
  obtain ⟨P, hP, he⟩ := exists_card_distPairs_eq_maxUnitDistances n
  rw [← he, ← card_filter_dist_eq P one_ne_zero]
  exact card_le_maxUnitCircleIncidences hP.le hP.le

/-! ### Different distances -/

/-- **The least number of different distances** `g(n)` between two different points of a set of `n`
points in the plane. -/
def minDistances (n : ℕ) : ℕ :=
  sInf {k | ∃ P : Finset ℝ², #P = n ∧ #(distances P) = k}

/-- The minimum `g(n)` is attained. -/
theorem exists_card_distances_eq_minDistances (n : ℕ) :
    ∃ P : Finset ℝ², #P = n ∧ #(distances P) = minDistances n := by
  obtain ⟨P, hP⟩ := Infinite.exists_subset_card_eq ℝ² n
  have h : {k | ∃ P : Finset ℝ², #P = n ∧ #(distances P) = k}.Nonempty := ⟨_, P, hP, rfl⟩
  exact Nat.sInf_mem h

theorem minDistances_le (P : Finset ℝ²) : minDistances #P ≤ #(distances P) :=
  Nat.sInf_le ⟨P, rfl, rfl⟩

theorem minDistances_mono (h : m ≤ n) : minDistances m ≤ minDistances n := by
  obtain ⟨P, hP, he⟩ := exists_card_distances_eq_minDistances n
  obtain ⟨Q, hQ, hm⟩ := exists_subset_card_eq (h.trans hP.ge)
  rw [← he, ← hm]
  exact (minDistances_le Q).trans (card_le_card (image_subset_image (offDiag_mono hQ)))

/-- **Few distances occur often**: `C(n, 2) ≤ g(n) U(n)`. -/
theorem choose_two_le_minDistances_mul (n : ℕ) :
    n.choose 2 ≤ minDistances n * maxUnitDistances n := by
  classical
  obtain ⟨P, hP, he⟩ := exists_card_distances_eq_minDistances n
  have h1 : #P.offDiag ≤ #(distances P) * (2 * maxUnitDistances n) := by
    rw [card_eq_sum_card_image (fun q : ℝ² × ℝ² => dist q.1 q.2) P.offDiag, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun d hd => ?_
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hd
    have hpos : 0 < dist q.1 q.2 := dist_pos.2 (mem_offDiag.1 hq).2.2
    refine le_trans (card_le_card (t := {q' ∈ P ×ˢ P | dist q'.1 q'.2 = dist q.1 q.2})
      fun q' hq' => ?_) ?_
    · obtain ⟨h1, h2⟩ := mem_filter.1 hq'
      exact mem_filter.2 ⟨mem_product.2 ⟨(mem_offDiag.1 h1).1, (mem_offDiag.1 h1).2.1⟩, h2⟩
    · rw [card_filter_dist_eq P hpos.ne']
      exact Nat.mul_le_mul_left 2 (card_distPairs_le_maxUnitDistances hpos hP.le)
  rw [offDiag_card, hP, he, ← Nat.mul_sub_one, mul_left_comm] at h1
  rw [Nat.choose_two_right]
  omega

end TopComb.Incidences
