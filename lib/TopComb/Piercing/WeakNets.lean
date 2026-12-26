module

public import TopComb.Convex.FirstSelection
public import TopComb.Piercing.Duality

@[expose] public section

/-!
# Weak ε-nets for convex sets

Let `v i`, `i ∈ ι`, be `n ≥ 1` points in a real vector space of dimension `d`, and let `ε > 0`. A
*weak ε-net* is a set `N` of points, not necessarily among the `v i`, that meets every convex set
which contains at least `ε n` of the points `v i`. By a theorem of N. Alon, I. Bárány, Z. Füredi and
D. J. Kleitman there are weak ε-nets with a number of points that depends only on `d` and `ε`.

* `TopComb.Piercing.exists_mul_choose_le_card_filter_family`: the first selection lemma for families
  of points, which may coincide.
* `TopComb.Piercing.exists_weakNet`: **weak ε-nets** with at most `(2 (d + 1))^d / ε^(d + 1)`
  points;
  `TopComb.Piercing.exists_weakNet_finset` for finite sets of points.
* `TopComb.Piercing.exists_weakNet_mass`: the same bound for finitely supported probability weights.

The proof is the greedy one. Suppose that a convex set `C` contains `m ≥ ε n` of the points and is
missed by the points chosen so far. By the first selection lemma some point is contained in a
positive fraction of the simplices spanned by the points in `C`, and none of these simplices
contains a point chosen before. So the number of steps is at most the quotient of the number of all
simplices by the number of simplices that are new in a step.

The bound `O(ε^(-(d + 1)))` is the one that this argument gives; better bounds are known.

## References

* N. Alon, I. Bárány, Z. Füredi, D. J. Kleitman, *Point selections and weak ε-nets for convex
  hulls*, Combin. Probab. Comput. 1 (1992), 189–200.
* I. Bárány, *A generalization of Carathéodory's theorem*, Discrete Math. 40 (1982), 141–152.
-/

noncomputable section

open Finset Module

namespace TopComb.Piercing

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {ι : Type*}

open scoped Classical in
/-- **A point in many simplices**, for families of points: for a family of `n` points in a real
vector space of dimension `d` there is a point `x` for which the number `N` of `(d + 1)`-element
subfamilies with `x` in their convex hull satisfies `n * C(⌊(n - 1) / (d + 1)⌋, d) ≤ (d + 1) * N`.
For sets of points see `TopComb.exists_mul_choose_le_card_filter_mem_convexHull`; the proof is
Bárány's in both cases. -/
theorem exists_mul_choose_le_card_filter_family (v : ι → V) (J : Finset ι) :
    ∃ x : V, #J * ((#J - 1) / (finrank ℝ V + 1)).choose (finrank ℝ V) ≤ (finrank ℝ V + 1) *
      #{S ∈ J.powersetCard (finrank ℝ V + 1) |
        x ∈ convexHull ℝ (v '' ((S : Finset ι) : Set ι))} := by
  set d := finrank ℝ V with hd
  rcases Nat.eq_zero_or_pos #J with hJ | hJ
  · exact ⟨0, by simp [hJ]⟩
  set q := (#J - 1) / (d + 1) with hq
  have hqJ : q * (d + 1) + 1 ≤ #J := by
    have : q * (d + 1) ≤ #J - 1 := Nat.div_mul_le_self (#J - 1) (d + 1)
    omega
  obtain ⟨P, hPd, -, hPu, x, hx⟩ := Convex.tverberg_partition (E := V) (r := q + 1) (I := J)
    (Nat.le_add_left 1 q) (by rw [Fintype.card_coe, Nat.add_sub_cancel]; exact hqJ)
    (fun i => v i)
  rw [Set.mem_iInter] at hx
  refine ⟨x, ?_⟩
  have hdisj : ∀ {k k'} {i : J}, i ∈ P k → i ∈ P k' → k = k' := by
    intro k k' i h h'
    by_contra hne
    exact Set.disjoint_left.1 (hPd hne) h h'
  have hpart : ∀ i : J, ∃ k, i ∈ P k := fun i => Set.mem_iUnion.1 (hPu ▸ Set.mem_univ i)
  choose π hπ using hpart
  have hπu : ∀ {i : J} {k}, i ∈ P k → π i = k := fun h => hdisj (hπ _) h
  -- pairs of a member `i` and `d` parts not containing it
  let I : Finset (Σ _ : J, Finset (Fin (q + 1))) :=
    univ.sigma fun i => (univ.erase (π i)).powersetCard d
  have hI : #I = #J * q.choose d := by
    rw [card_sigma]
    simp only [card_powersetCard, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
      Nat.add_sub_cancel, sum_const, smul_eq_mul, Fintype.card_coe]
  -- the simplex of such a pair
  have hsimp : ∀ e ∈ I, ∃ T : Finset J, e.1 ∉ T ∧ #T = d ∧ T.image π = e.2 ∧
      x ∈ convexHull ℝ ((fun i : J => v i) '' (insert e.1 T : Finset J)) := by
    rintro ⟨i, D⟩ he
    obtain ⟨hDsub, hDcard⟩ := mem_powersetCard.1 (mem_sigma.1 he).2
    obtain ⟨z, hz, hxz⟩ := exists_mem_convexHull_insert_range (V := V) (ι := D)
      (by rw [Fintype.card_coe, hDcard]) (fun k => (fun i : J => v i) '' P k.1)
      (fun k => hx k.1) (v i)
    choose y hy hyz using hz
    have hπy : ∀ k, π (y k) = k.1 := fun k => hπu (hy k)
    have hyinj : Function.Injective y := fun k k' h => Subtype.ext (by
      rw [← hπy k, ← hπy k', h])
    refine ⟨univ.image y, ?_, ?_, ?_, ?_⟩
    · intro h
      obtain ⟨k, -, hk⟩ := mem_image.1 h
      have h1 := hDsub k.2
      rw [← hπy k, hk] at h1
      exact notMem_erase _ _ h1
    · rw [card_image_of_injective _ hyinj, card_univ, Fintype.card_coe, hDcard]
    · ext k
      simp only [mem_image, mem_univ, true_and, exists_exists_eq_and, hπy]
      exact ⟨fun ⟨a, ha⟩ => ha ▸ a.2, fun h => ⟨⟨k, h⟩, rfl⟩⟩
    · refine convexHull_mono ?_ hxz
      rintro _ (rfl | ⟨k, rfl⟩)
      · exact ⟨i, by simp, rfl⟩
      · exact ⟨y k, by simp, hyz k⟩
  choose! T hT1 hT2 hT3 hT4 using hsimp
  -- every simplex arises from at most `d + 1` pairs
  rw [← hI]
  refine card_le_mul_card_image_of_maps_to
    (f := fun e => (insert e.1 (T e)).map (Function.Embedding.subtype _)) (fun e he => ?_) _
    fun S hS => ?_
  · refine mem_filter.2 ⟨mem_powersetCard.2 ⟨fun i hi => ?_, ?_⟩, ?_⟩
    · obtain ⟨u, -, rfl⟩ := mem_map.1 hi
      exact u.2
    · rw [card_map, card_insert_of_notMem (hT1 e he), hT2 e he]
    · have := hT4 e he
      rw [coe_map, Set.image_image]
      exact this
  · rw [← (mem_powersetCard.1 (mem_filter.1 hS).1).2]
    refine card_le_card_of_injOn (fun e => (e.1 : ι)) (fun e he => ?_) ?_
    · obtain ⟨-, rfl⟩ := mem_filter.1 he
      exact mem_map_of_mem (Function.Embedding.subtype _) (mem_insert_self _ _)
    · intro e he e' he' hee
      obtain ⟨he, h⟩ := mem_filter.1 he
      obtain ⟨he', h'⟩ := mem_filter.1 he'
      have hee' : e.1 = e'.1 := Subtype.ext hee
      have h2 := map_injective _ (h.trans h'.symm)
      have hTT : T e = T e' := by
        rw [← erase_insert (hT1 e he), ← erase_insert (hT1 e' he'), h2, hee']
      exact Sigma.ext hee' (heq_of_eq (by rw [← hT3 e he, ← hT3 e' he', hTT]))

open scoped Classical in
/-- The first selection lemma for a family of `m ≥ 2 d (d + 1)` points, `m ≥ 1`: some point lies in
at least `m^(d + 1) / ((d + 1)! (2 (d + 1))^d)` of the simplices. -/
theorem exists_pow_div_le_card_filter_family (v : ι → V) (J : Finset ι) (hJ : 0 < #J)
    (h : 2 * finrank ℝ V * (finrank ℝ V + 1) ≤ #J) :
    ∃ x : V, (#J : ℝ) ^ (finrank ℝ V + 1) /
      ((finrank ℝ V + 1).factorial * (2 * (finrank ℝ V + 1)) ^ finrank ℝ V) ≤
      #{S ∈ J.powersetCard (finrank ℝ V + 1) |
        x ∈ convexHull ℝ (v '' ((S : Finset ι) : Set ι))} := by
  obtain ⟨x, hx⟩ := exists_mul_choose_le_card_filter_family v J
  refine ⟨x, ?_⟩
  generalize #{S ∈ J.powersetCard (finrank ℝ V + 1) |
    x ∈ convexHull ℝ (v '' ((S : Finset ι) : Set ι))} = N at *
  generalize finrank ℝ V = d at *
  generalize #J = m at *
  set q := (m - 1) / (d + 1) with hq
  have h1 : m ≤ (d + 1) * (q + 1) := by
    have := Nat.lt_div_mul_add (a := m - 1) (b := d + 1) (by omega)
    rw [← hq] at this
    have e : (d + 1) * (q + 1) = q * (d + 1) + (d + 1) := by ring
    omega
  have h2 : 2 * d ≤ q + 1 := by
    by_contra! h3
    have : (d + 1) * (q + 1) < (d + 1) * (2 * d) := Nat.mul_lt_mul_of_pos_left h3 (by omega)
    nlinarith
  have hd1 : (0 : ℝ) < d + 1 := by positivity
  have h3 : (m : ℝ) / (2 * (d + 1)) ≤ ((q + 1 - d : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by positivity), Nat.cast_sub (by omega)]
    have h1' : (m : ℝ) ≤ (d + 1) * (q + 1) := by exact_mod_cast h1
    have h2' : (2 : ℝ) * d ≤ q + 1 := by exact_mod_cast h2
    push_cast
    nlinarith
  have h4 : ((m : ℝ) / (2 * (d + 1))) ^ d / d.factorial ≤ q.choose d := by
    refine le_trans ?_ (Nat.pow_le_choose (α := ℝ) d q)
    gcongr
  have hx' : (m : ℝ) * q.choose d ≤ (d + 1) * N := by exact_mod_cast hx
  have h5 : (m : ℝ) ^ (d + 1) / ((d + 1).factorial * (2 * (d + 1)) ^ d) =
      m * ((m / (2 * (d + 1))) ^ d / d.factorial) / (d + 1) := by
    rw [Nat.factorial_succ, div_pow]
    push_cast
    field_simp
    ring
  rw [h5, div_le_iff₀ hd1, mul_comm (N : ℝ)]
  exact (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg m)).trans hx'

variable [Fintype ι] [Nonempty ι]

open scoped Classical in
/-- **Weak ε-nets for convex sets** (N. Alon, I. Bárány, Z. Füredi, D. J. Kleitman, *Point
selections and weak ε-nets for convex hulls*, 1992): for every family of `n ≥ 1` points in a real
vector space of dimension `d` and every `ε > 0` there is a set `N` of at most `(2 (d + 1))^d / ε^(d
+ 1)` points that meets every convex set which contains at least `ε n` members of the family. -/
theorem exists_weakNet (v : ι → V) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : Finset V, (#N : ℝ) ≤ (2 * (finrank ℝ V + 1)) ^ finrank ℝ V / ε ^ (finrank ℝ V + 1) ∧
      ∀ C : Set V, Convex ℝ C → ε * Fintype.card ι ≤ #{i | v i ∈ C} → ∃ x ∈ N, x ∈ C := by
  set d := finrank ℝ V with hd
  set n := Fintype.card ι with hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Fintype.card_pos
  have hbd : (0 : ℝ) < (2 * (d + 1)) ^ d / ε ^ (d + 1) := by positivity
  rcases lt_or_ge 1 ε with hε1 | hε1
  · -- no convex set contains more than `n` points
    refine ⟨∅, by simpa using hbd.le, fun C _ hC => ?_⟩
    have h1 : (#{i | v i ∈ C} : ℝ) ≤ n := by exact_mod_cast card_le_univ _
    nlinarith
  rcases lt_or_ge (ε * n) (2 * d * (d + 1)) with hs | hs
  · -- few points: all points are taken
    refine ⟨univ.image v, ?_, fun C _ hC => ?_⟩
    · have h1 : (#(univ.image v) : ℝ) ≤ n := by exact_mod_cast card_image_le
      refine h1.trans ?_
      rw [le_div_iff₀ (by positivity), pow_succ]
      have h2 : ε ^ d ≤ 1 := pow_le_one₀ hε.le hε1
      have h3 : (2 : ℝ) * d * (d + 1) ≤ (2 * (d + 1)) ^ d := by
        rcases d with _ | _ | d
        · simp
        · norm_num
        · have h4 : (1 : ℝ) ≤ 2 * ((d + 2 : ℕ) + 1) := by
            push_cast
            linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
          refine le_trans ?_ (pow_le_pow_right₀ h4 (show 2 ≤ d + 2 by omega))
          push_cast
          nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
      calc (n : ℝ) * (ε ^ d * ε) = ε ^ d * (ε * n) := by ring
        _ ≤ 1 * (ε * n) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ ≤ _ := by linarith
    · have h1 : (0 : ℝ) < #{i | v i ∈ C} := lt_of_lt_of_le (by positivity) hC
      obtain ⟨i, hi⟩ := card_pos.1 (by exact_mod_cast h1 : 0 < #{i | v i ∈ C})
      exact ⟨v i, mem_image_of_mem v (mem_univ i), (mem_filter.1 hi).2⟩
  -- the greedy choice
  set K : ℝ := (ε * n) ^ (d + 1) / ((d + 1).factorial * (2 * (d + 1)) ^ d) with hK
  have hK0 : 0 < K := by positivity
  let A : Finset V → Finset (Finset ι) := fun N =>
    {S ∈ univ.powersetCard (d + 1) | ∃ x ∈ N, x ∈ convexHull ℝ (v '' ((S : Finset ι) : Set ι))}
  have hbound (N : Finset V) (hN : #N * K ≤ #(A N)) :
      (#N : ℝ) ≤ (2 * (d + 1)) ^ d / ε ^ (d + 1) := by
    have h1 : (#(A N) : ℝ) ≤ n ^ (d + 1) / (d + 1).factorial := by
      refine le_trans ?_ (Nat.choose_le_pow_div (α := ℝ) (d + 1) n)
      have : #(A N) ≤ n.choose (d + 1) := by
        rw [hn, ← card_univ, ← card_powersetCard]
        exact card_filter_le _ _
      exact_mod_cast this
    have h2 : (n : ℝ) ^ (d + 1) / (d + 1).factorial =
        (2 * (d + 1)) ^ d / ε ^ (d + 1) * K := by
      rw [hK, mul_pow]
      field_simp
      ring
    exact le_of_mul_le_mul_right ((hN.trans h1).trans_eq h2) hK0
  let s : Set ℕ := {k | ∃ N : Finset V, #N = k ∧ #N * K ≤ #(A N)}
  have hs1 : s.Nonempty := ⟨0, ∅, rfl, by simp⟩
  have hs2 : BddAbove s := ⟨⌊(2 * (d + 1) : ℝ) ^ d / ε ^ (d + 1)⌋₊, by
    rintro _ ⟨N, rfl, hN⟩
    exact Nat.le_floor (hbound N hN)⟩
  obtain ⟨N, hNs, hN⟩ := Nat.sSup_mem hs1 hs2
  refine ⟨N, hbound N hN, fun C hC hCn => ?_⟩
  by_contra! hNC
  set J : Finset ι := {i | v i ∈ C} with hJ
  have hJ0 : (0 : ℝ) < #J := lt_of_lt_of_le (by positivity) hCn
  obtain ⟨x, hx⟩ := exists_pow_div_le_card_filter_family v J (by exact_mod_cast hJ0)
    (by exact_mod_cast hs.trans hCn)
  rw [← hd] at hx
  set B := {S ∈ J.powersetCard (d + 1) | x ∈ convexHull ℝ (v '' ((S : Finset ι) : Set ι))} with hB
  have hKB : K ≤ #B := by
    refine le_trans ?_ hx
    rw [hK]
    gcongr
  have hSC : ∀ S ∈ B, convexHull ℝ (v '' ((S : Finset ι) : Set ι)) ⊆ C := fun S hS => by
    refine convexHull_min ?_ hC
    rintro _ ⟨i, hi, rfl⟩
    exact (mem_filter.1 ((mem_powersetCard.1 (mem_filter.1 hS).1).1 hi)).2
  have hxC : x ∈ C := by
    obtain ⟨S, hS⟩ := card_pos.1 (by exact_mod_cast hK0.trans_le hKB : 0 < #B)
    exact hSC S hS (mem_filter.1 hS).2
  have hxN : x ∉ N := fun h => hNC x h hxC
  have hAB : Disjoint (A N) B := disjoint_left.2 fun S hS hSB => by
    obtain ⟨y, hy, hyS⟩ := (mem_filter.1 hS).2
    exact hNC y hy (hSC S hSB hyS)
  have hsub : A N ∪ B ⊆ A (insert x N) := union_subset
    (fun S hS => by
      obtain ⟨h1, y, hy, hyS⟩ := mem_filter.1 hS
      exact mem_filter.2 ⟨h1, y, mem_insert_of_mem hy, hyS⟩)
    fun S hS => mem_filter.2 ⟨powersetCard_mono (subset_univ J) (mem_filter.1 hS).1, x,
      mem_insert_self x N, (mem_filter.1 hS).2⟩
  have h1 : #(insert x N) ∈ s := ⟨insert x N, rfl, by
    calc (#(insert x N) : ℝ) * K = #N * K + K := by
          rw [card_insert_of_notMem hxN]
          push_cast
          ring
      _ ≤ #(A N) + #B := add_le_add hN hKB
      _ ≤ _ := by
          rw [← Nat.cast_add, ← card_union_of_disjoint hAB]
          exact_mod_cast card_le_card hsub⟩
  have h2 := le_csSup hs2 h1
  rw [← hNs, card_insert_of_notMem hxN] at h2
  omega

omit [Fintype ι] [Nonempty ι]

open scoped Classical in
/-- **Weak ε-nets for finite sets of points**: for every nonempty finite set `X` of points in a real
vector space of dimension `d` and every `ε > 0` there is a set `N` of at most
`(2 (d + 1))^d / ε^(d + 1)` points that meets every convex set which contains at least `ε |X|`
points of `X`. -/
theorem exists_weakNet_finset {X : Finset V} (hX : X.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : Finset V, (#N : ℝ) ≤ (2 * (finrank ℝ V + 1)) ^ finrank ℝ V / ε ^ (finrank ℝ V + 1) ∧
      ∀ C : Set V, Convex ℝ C → ε * #X ≤ #{x ∈ X | x ∈ C} → ∃ x ∈ N, x ∈ C := by
  have : Nonempty X := hX.to_subtype
  obtain ⟨N, hN, h⟩ := exists_weakNet (fun x : X => (x : V)) hε
  refine ⟨N, hN, fun C hC hCX => h C hC ?_⟩
  rw [Fintype.card_coe]
  refine hCX.trans (le_of_eq ?_)
  rw [← card_map (Function.Embedding.subtype _)]
  congr 2
  ext x
  simp [and_comm]

/-- **Weak ε-nets for weighted points**: for finitely supported probability weights `w` on the
points of a real vector space of dimension `d` and every `ε > 0` there is a set `N` of at most
`(2 (d + 1))^d / ε^(d + 1)` points that meets every convex set of weight at least `ε`. -/
theorem exists_weakNet_mass {w : V →₀ ℝ} (hw : 0 ≤ w) (hw1 : mass w Set.univ = 1) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ N : Finset V, (#N : ℝ) ≤ (2 * (finrank ℝ V + 1)) ^ finrank ℝ V / ε ^ (finrank ℝ V + 1) ∧
      ∀ C : Set V, Convex ℝ C → ε ≤ mass w C → ∃ x ∈ N, x ∈ C := by
  classical
  set d := finrank ℝ V with hd
  set b : ℝ := (2 * (d + 1)) ^ d with hb
  have hb0 : 0 < b := by positivity
  set c : ℕ := Fintype.card w.support with hc
  -- the bound for `ε' = ε M / (M + c)` tends to the bound for `ε`
  have hlim : Filter.Tendsto (fun M : ℕ => b / (ε * ((M : ℝ) / (M + c))) ^ (d + 1)) Filter.atTop
      (nhds (b / (ε * 1) ^ (d + 1))) :=
    tendsto_const_nhds.div ((tendsto_const_nhds.mul (tendsto_natCast_div_add_atTop
      (c : ℝ))).pow (d + 1)) (by positivity)
  rw [mul_one] at hlim
  obtain ⟨M, hM, hM0⟩ := ((hlim.eventually (gt_mem_nhds (Nat.lt_floor_add_one
    (b / ε ^ (d + 1))))).and (Filter.eventually_gt_atTop 0)).exists
  obtain ⟨m, hm⟩ := exists_multiplicities (y := fun x : w.support => w x) (fun x => hw x) M
  have hsum : ∑ x : w.support, w x = 1 := by
    rw [← hw1, mass_univ]
    exact sum_coe_sort _ _
  have hM0' : (0 : ℝ) < M := by exact_mod_cast hM0
  have hcard : Fintype.card (Σ x : w.support, Fin (m x)) = ∑ x, m x := by simp
  have h1 := (hm univ).1
  have h2 := (hm univ).2
  rw [hsum, mul_one] at h1 h2
  have : Nonempty (Σ x : w.support, Fin (m x)) := by
    rw [← Fintype.card_pos_iff, hcard]
    exact_mod_cast hM0'.trans_le h1
  have hε' : 0 < ε * ((M : ℝ) / (M + c)) := by positivity
  obtain ⟨N, hN, h⟩ := exists_weakNet (fun e : Σ x : w.support, Fin (m x) => (e.1 : V)) hε'
  refine ⟨N, ?_, fun C hC hCw => h C hC ?_⟩
  · refine le_trans ?_ (Nat.floor_le (by positivity : 0 ≤ b / ε ^ (d + 1)))
    exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast hN.trans_lt hM)
  · rw [hcard, card_filter_sigma m (fun x : w.support => (x : V) ∈ C)]
    refine le_trans ?_ (hm _).1
    have h3 : mass w C = ∑ x ∈ ({x | (x : V) ∈ C} : Finset w.support), w x := by
      rw [mass, sum_filter, sum_filter, ← sum_coe_sort w.support]
    rw [← h3]
    calc ε * ((M : ℝ) / (M + c)) * (∑ x, m x : ℕ) ≤ ε * ((M : ℝ) / (M + c)) * (M + c) :=
          mul_le_mul_of_nonneg_left h2 hε'.le
      _ = M * ε := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hCw hM0'.le

end TopComb.Piercing
