module

public import AffineTverbergType.Section2
public import AffineTverbergType.Section4
public import AdmissiblePrescribable.Results.Section9
public import AdmissiblePrescribable.Results.LowerBound
public import TopComb.Volovikov.FreeRepresentation
public import TopComb.Volovikov.Representation
public import TopComb.Decomp.Superlevel
public import TopComb.Por.StretchedTuples
public import TopComb.Combinatorics.Colorful

@[expose] public section

/-!
# Conjecture 2.3, Problem 2.6 and the remarks of arXiv:1702.05466

* §2, before Conjecture 2.1: on the (stretched) moment curve, every Tverberg partition has parts of
  at least `⌊d/2⌋ + 1` points, so prescribable tuples have `dᵢ ≥ ⌊d/2⌋`
  (`half_le_of_affPrescribableEq`, `half_le_of_topPrescribableEq`). The proof uses the stretched
  moment curve, whose Tverberg partitions contain colorful ones
  (`TopComb.isTverbergTuple_stretchedPts_iff`); a class of a colorful partition meets each of the
  `d + 1` windows, and a point lies in at most two windows (`half_add_one_le_card_of_colorful`).
* §2, the AP conjecture for `r = 2` (van Kampen–Flores, both parities): `apConj_two`.
* Conjecture 2.3 (Pór's theorem) and Theorem 2.4 (Bukh–Loh–Nivasch): `conjecture_2_3`,
  `theorem_2_4`, with a colorful partition of sizes `2, 3, 4, …, 4` (`exists_colorful_tup123`).
* Problem 2.6 and the remark before it: `problem_2_6_of_balanced`, `problem_2_6_two`,
  `problem_2_6_balanced_optimal`.
* The remark after Corollary 2.9: the maps of Theorem 2.8 can be taken affine on the simplices of
  the first barycentric subdivision (`theorem_2_8_tame`): the distance to the skeleton is replaced
  by `h(z) = ∑_{|S| > k+1} λ_S(z)`, in the coordinates `λ_S` of the barycentric subdivision.
* The remark after Corollary 2.13 (Theorem 4.2 of arXiv:1510.07984):
  `corollary_2_13_not_isPrimePow`.
* Lemma 3.3 (Volovikov), for linear representation spheres: `lemma_3_3`.
* Lemma 4.3 (Dold): `lemma_4_3`.
* The remarks after Theorems 4.4 and 4.5: `theorem_4_4_cycleJoin`, `theorem_4_5_basuGhosh`.
-/

noncomputable section

open Finset

namespace AffineTverbergType
open TopComb AdmissiblePrescribable

variable {r d : ℕ}

/-! ### §2: the moment curve -/

/-- A class of a colorful partition of `{0, …, (r-1)(d+1)}` has at least `⌊d/2⌋ + 1` elements: it
meets each of the `d + 1` windows, and a position lies in at most two windows. -/
theorem half_add_one_le_card_of_colorful (hr : 2 ≤ r) {c : Fin ((r - 1) * (d + 1) + 1) → Fin r}
    (hc : Colorful r d c) (j : Fin r) : d / 2 + 1 ≤ #{k | c k = j} := by
  classical
  choose t ht using fun k : Fin (d + 1) => (hc k).2 j
  let w : Fin (d + 1) → Fin ((r - 1) * (d + 1) + 1) := fun k =>
    ⟨(r - 1) * k + t k, window_lt k.2 (t k).2⟩
  have hinj : Set.InjOn (fun k => (w k, (k : ℕ) % 2)) (univ : Finset (Fin (d + 1))) := by
    intro k _ k' _ h
    simp only [Prod.mk.injEq, w, Fin.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have htk := (t k).2
    have htk' := (t k').2
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have : (k : ℕ) + 2 ≤ k' := by omega
      have := Nat.mul_le_mul_left (r - 1) this
      rw [Nat.mul_add] at this
      omega
    · have : (k' : ℕ) + 2 ≤ k := by omega
      have := Nat.mul_le_mul_left (r - 1) this
      rw [Nat.mul_add] at this
      omega
  have hle := card_le_card_of_injOn (fun k => (w k, (k : ℕ) % 2))
    (t := ({k | c k = j} : Finset _) ×ˢ range 2) (fun k _ => by
      simp only [coe_product, coe_filter, mem_univ, true_and, coe_range, Set.mem_prod,
        Set.mem_ofPred_eq, Set.mem_Iio]
      exact ⟨ht k, Nat.mod_lt _ (by norm_num)⟩) hinj
  rw [card_univ, Fintype.card_fin, card_product, card_range] at hle
  omega

/-- **Prescribable tuples have `dᵢ ≥ ⌊d/2⌋`** (arXiv:1702.05466, §2, before Conjecture 2.1): for
`r ≥ 2`, if `(d₁, …, d_r)` is affinely Tverberg prescribable, then every `dᵢ ≥ ⌊d/2⌋`. On the
stretched moment curve every Tverberg partition contains a colorful one. -/
theorem half_le_of_affPrescribableEq (hr : 2 ≤ r) {dd : Fin r → ℕ}
    (h : AffPrescribableEq r d dd) (i : Fin r) : d / 2 ≤ dd i := by
  classical
  obtain ⟨N, hN⟩ := h
  obtain ⟨σ, hσ, y, hy⟩ := hN (stretchedPts d (N + 1))
  have hT : IsTverbergTuple (stretchedPts d (N + 1)) σ := by
    refine ⟨hσ.2, y, Set.mem_iInter.2 fun j => ?_⟩
    have := hy j
    rwa [affMap_image_face] at this
  obtain ⟨S', hS'σ, e, c, hc, hS'⟩ := (isTverbergTuple_stretchedPts_iff (by omega) σ hσ.2).1 hT
  have h1 := half_add_one_le_card_of_colorful hr hc i
  have h2 : #(S' i) = #{k | c k = i} := by rw [hS' i, card_map]
  have h3 := card_le_card (hS'σ i)
  rw [hσ.1 i] at h3
  omega

/-- **Prescribable tuples have `dᵢ ≥ ⌊d/2⌋`** (arXiv:1702.05466, §2), for continuous maps. -/
theorem half_le_of_topPrescribableEq (hr : 2 ≤ r) {dd : Fin r → ℕ}
    (h : TopPrescribableEq r d dd) (i : Fin r) : d / 2 ≤ dd i :=
  half_le_of_affPrescribableEq hr h.affPrescribableEq i

/-- **The AP conjecture for `r = 2`** (van Kampen–Flores in even dimensions, arXiv:1702.05466,
§2; Theorem 6.8 of arXiv:1510.07984 in odd dimensions): every Tverberg admissible pair is Tverberg
prescribable, with `Δ_{d+2}`. -/
theorem apConj_two {dd : Fin 2 → ℕ} (h : TvAdmissible 2 d dd) :
    TopPrescribableEqAt 2 d (d + 2) dd := by
  obtain ⟨hmono, hb, hs⟩ := h
  rw [Fin.sum_univ_two] at hs
  have h01 : dd 0 ≤ dd 1 := hmono (Fin.zero_le _)
  have h0 := (hb 0).1
  refine TopPrescribableAt.topPrescribableEqAt (fun f hf => ?_) (by rw [Fin.sum_univ_two]; omega)
  obtain ⟨σ, h0c, h1c, hdisj, y, hy⟩ := exists_sharp_radon_faces d f hf
  refine ⟨![σ 1, σ 0], ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2
    ⟨Fin.forall_fin_two.2 ⟨fun h => absurd rfl h, fun _ => hdisj.symm⟩,
      Fin.forall_fin_two.2 ⟨fun _ => hdisj, fun h => absurd rfl h⟩⟩⟩, y,
    Fin.forall_fin_two.2 ⟨hy 1, hy 0⟩⟩
  · show (σ 1).Nonempty ∧ #(σ 1) ≤ dd 0 + 1
    exact ⟨card_pos.1 (by omega), by omega⟩
  · show (σ 0).Nonempty ∧ #(σ 0) ≤ dd 1 + 1
    exact ⟨card_pos.1 (by omega), by omega⟩

/-! ### Conjecture 2.3 and Theorem 2.4 -/

/-- **Conjecture 2.3** (Bukh–Loh–Nivasch), proved by Pór (Theorem 1.6 of arXiv:1805.07197), for
`r ≥ 2`. -/
theorem conjecture_2_3 (hr : 2 ≤ r) : Conjecture_2_3 r d :=
  fun c => Final.theorem_9_1 hr c

/-- **Theorem 2.4** (Bukh–Loh–Nivasch, Theorem 1.4 of arXiv:1611.01078): Conjecture 2.3 holds for
`d ≤ 2`, and for `d = 3` for the partitions with classes of sizes `2, 3, 4, …, 4`. Here as
instances of Pór's theorem (`conjecture_2_3`). -/
theorem theorem_2_4 (hr : 2 ≤ r) :
    (d ≤ 2 → Conjecture_2_3 r d) ∧
      ∀ c : Fin ((r - 1) * (3 + 1) + 1) → Fin r, (∀ j, #{k | c k = j} = tup123 r j + 1) →
        (Colorful r 3 c → ∃ M, ∀ N ≥ M, ∀ x : Fin N → Fin 3 → ℝ,
            (∀ p ≤ 3 + 1, GP p (lift x)) → Occurs c x) ∧
          (¬ Colorful r 3 c → ∀ M, ∃ N ≥ M, ∃ x : Fin N → Fin 3 → ℝ,
            (∀ p ≤ 3 + 1, GP p (lift x)) ∧ ¬ Occurs c x) :=
  ⟨fun _ => conjecture_2_3 hr, fun c _ => conjecture_2_3 hr c⟩

/-- A colorful partition with classes of sizes `2, 3, 4, …, 4` (arXiv:1702.05466, proof of
Theorem 2.5, after §3.6 of arXiv:1611.01078). -/
theorem exists_colorful_tup123 (hr : 2 ≤ r) :
    ∃ c : Fin ((r - 1) * (3 + 1) + 1) → Fin r, Colorful r 3 c ∧
      ∀ j, #{k | c k = j} = tup123 r j + 1 :=
  exists_colorful hr (tvAdmissible_tup123 hr).2.1 (tvAdmissible_tup123 hr).2.2

/-! ### Problem 2.6 and the remark before it -/

/-- **Problem 2.6** for balanced tuples and `r` a prime power (from Theorem 2.12): yes. -/
theorem problem_2_6_of_balanced (hpp : IsPrimePow r) {dd : Fin r → ℕ}
    (hbal : TopComb.Balanced dd) (hsum : ∑ i, dd i = (r - 1) * d) : Problem_2_6 r d dd :=
  (theorem_2_12 hpp hbal hsum).affPrescribableEqAt

/-- **Problem 2.6** for `r = 2` (from the sharpened van Kampen–Flores theorem): yes. -/
theorem problem_2_6_two {dd : Fin 2 → ℕ} (h : TvAdmissible 2 d dd) : Problem_2_6 2 d dd := by
  refine (Final.problem_9_3_two h.admissible).2 ?_
  have := h.2.2
  rw [Fin.sum_univ_two] at this
  omega

/-- **`(r-1)(d+2)+1` points suffice and are optimal for balanced tuples** (arXiv:1702.05466,
remark before Problem 2.6): for `r` a prime power and a balanced tuple with `∑ dᵢ = (r-1)d` and
all `dᵢ < d`, every continuous map `Δ_{(r-1)(d+2)} → ℝ^d` has the required Tverberg partition
(Theorem 2.12), and for `N < (r-1)(d+2)` some affine map `Δ_N → ℝ^d` has none (Sarkaria's
configuration, `TopComb.exists_sarkaria_config_two`). -/
theorem problem_2_6_balanced_optimal (hpp : IsPrimePow r) {dd : Fin r → ℕ}
    (hbal : TopComb.Balanced dd) (hsum : ∑ i, dd i = (r - 1) * d) (hlt : ∀ i, dd i < d) :
    TopPrescribableEqAt r d ((r - 1) * (d + 2)) dd ∧
      ∀ N < (r - 1) * (d + 2), ¬ AffPrescribableEqAt r d N dd :=
  ⟨theorem_2_12 hpp hbal hsum, fun _ hN => Final.problem_9_3_optimal hlt hN⟩

/-! ### Tame maps for Theorem 2.8 -/

/-- The weight of a point `z ∈ Δ_N` on the simplices of the barycentric subdivision spanned by
sets of more than `k + 1` vertices: `h(z) = ∑_{|S| > k+1} λ_S(z)`. It vanishes exactly on the
`k`-skeleton. -/
def skWeight {N : ℕ} (k : ℕ) (z : Fin (N + 1) → ℝ) : ℝ :=
  ∑ S, lam z S * if k + 1 < #S then 1 else 0

theorem skWeight_eq_zero_iff {N k : ℕ} {z : Fin (N + 1) → ℝ} (hz : z ∈ Simplex N) :
    skWeight k z = 0 ↔ #(supp z) ≤ k + 1 := by
  classical
  have hterm : ∀ S, 0 ≤ lam z S * if k + 1 < #S then (1 : ℝ) else 0 := fun S =>
    mul_nonneg lam_nonneg (by split_ifs <;> norm_num)
  rw [skWeight, Finset.sum_eq_zero_iff_of_nonneg fun S _ => hterm S]
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have hz0 : z ≠ 0 := by
      rintro rfl
      have := hz.2
      simp at this
    have := h (supp z) (mem_univ _)
    simp only [hlt, ite_true, mul_one] at this
    exact (lam_supp_pos hz.1 hz0).ne' this
  · intro h S _
    rcases (lam_nonneg (z := z) (S := S)).lt_or_eq with hpos | h0
    · have := card_le_card (subset_supp_of_lam_pos (z := z) (S := S) hpos)
      have hS : ¬ k + 1 < #S := by omega
      simp only [hS, ite_false, mul_zero]
    · rw [← h0, zero_mul]

/-- The affine map of `Δ_N` in the coordinates of the barycentric subdivision. -/
theorem sum_lam_mul_eq_affMap {N n : ℕ} (p : Fin (N + 1) → Fin n → ℝ) {z : Fin (N + 1) → ℝ}
    (hz : ∀ v, 0 ≤ z v) (l : Fin n) :
    ∑ S, lam z S * ((∑ v ∈ S, p v l) / #S) = affMap p z l := by
  classical
  calc ∑ S, lam z S * ((∑ v ∈ S, p v l) / #S)
      = ∑ S, ∑ v, if v ∈ S then lam z S / #S * p v l else 0 := by
        refine sum_congr rfl fun S _ => ?_
        rw [sum_ite_mem, univ_inter, ← Finset.mul_sum]
        ring
    _ = ∑ v, ∑ S, if v ∈ S then lam z S / #S * p v l else 0 := sum_comm
    _ = ∑ v, z v * p v l := by
        refine sum_congr rfl fun v _ => ?_
        rw [← sum_lam_div_card hz v, sum_filter, Finset.sum_mul]
        refine sum_congr rfl fun S _ => ?_
        split_ifs <;> simp
    _ = affMap p z l := by simp [affMap, Finset.sum_apply]

/-- **Theorem 2.8 with tame maps** (arXiv:1702.05466, remark after Corollary 2.9): if
`r dᵢ < (r-1)(d-1)` for some `i`, then for every `N` there is a continuous map `Δ_N → ℝ^d` that is
affine on every simplex of the first barycentric subdivision, `z ↦ ∑_S λ_S(z) w_S` with the
barycentric-subdivision coordinates `λ_S` (`TopComb.lam`), and maps no `r` pairwise disjoint
faces of dimensions `≤ dᵢ` to sets with a common point. -/
theorem theorem_2_8_tame {dd : Fin r → ℕ} {i : Fin r} (hi : r * dd i < (r - 1) * (d - 1))
    (N : ℕ) :
    ∃ w : Finset (Fin (N + 1)) → Fin d → ℝ, ∀ σ : Fin r → Finset (Fin (N + 1)),
      DisjFaces dd σ → ¬ ImagesMeet (fun z => ∑ S, lam z S • w S) σ := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp at hi
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hi
  obtain ⟨p, hp⟩ := exists_strongGenPos n (N + 1)
  set k := dd i
  let w : Finset (Fin (N + 1)) → Fin (n + 1) → ℝ := fun S j =>
    if hj : (j : ℕ) < n then (∑ v ∈ S, p v ⟨j, hj⟩) / #S else if k + 1 < #S then 1 else 0
  refine ⟨w, fun σ hσ ⟨y, hy⟩ => ?_⟩
  choose x hx hfx using hy
  have hfx : ∀ j, (∑ S, lam (x j) S • w S) = y := hfx
  have hlast : ∀ z : Fin (N + 1) → ℝ, (∑ S, lam z S • w S) (Fin.last n) = skWeight k z := by
    intro z
    simp [w, skWeight, Finset.sum_apply]
  have hcast : ∀ z : Fin (N + 1) → ℝ, (∀ v, 0 ≤ z v) → ∀ l : Fin n,
      (∑ S, lam z S • w S) l.castSucc = affMap p z l := by
    intro z hz l
    rw [← sum_lam_mul_eq_affMap p hz l]
    simp [w, Finset.sum_apply]
  -- The point on the face of dimension `≤ dᵢ` has `h = 0`, hence so do all the points.
  have hxi : skWeight k (x i) = 0 :=
    (skWeight_eq_zero_iff (hx i).1).2 ((card_le_card (hx i).2).trans (hσ.1 i).2)
  have hxS : ∀ j, #(supp (x j)) ≤ k + 1 := by
    intro j
    refine (skWeight_eq_zero_iff (hx j).1).1 ?_
    rw [← hlast, hfx j, ← hfx i, hlast, hxi]
  -- The affine parts agree.
  have hg : ∀ j, affMap p (x j) = affMap p (x i) := by
    intro j
    funext l
    rw [← hcast _ (hx j).1.1, ← hcast _ (hx i).1.1, hfx j, hfx i]
  have hdisj : ∀ j l, j ≠ l → Disjoint (supp (x j)) (supp (x l)) := fun j l hjl =>
    (hσ.2 j l hjl).mono (hx j).2 (hx l).2
  have hmem : ∀ j, affMap p (x i) ∈ affineSpan ℝ (p '' (supp (x j) : Set (Fin (N + 1)))) :=
    fun j => hg j ▸ affMap_mem_affineSpan_supp p (hx j).1
  have hinf : (⨅ j, affineSpan ℝ (p '' (supp (x j) : Set (Fin (N + 1))))) ≠ ⊥ := by
    intro hbot
    have := (AffineSubspace.mem_iInf_iff _ _).2 hmem
    rw [hbot] at this
    exact AffineSubspace.notMem_bot ℝ _ _ this
  have hle : acodim n (⨅ j, affineSpan ℝ (p '' (supp (x j) : Set (Fin (N + 1))))) ≤ n := by
    simp only [acodim, hinf, ↓reduceIte]
    omega
  rw [hp r (fun j => supp (x j)) hdisj, min_le_iff] at hle
  have hsum : ∑ j, acodim n (affineSpan ℝ (p '' (supp (x j) : Set (Fin (N + 1))))) ≤ n := by
    omega
  have key : r * (n - k) ≤ n :=
    calc r * (n - k) = ∑ _j : Fin r, (n - k) := by simp
      _ ≤ ∑ j, acodim n (affineSpan ℝ (p '' (supp (x j) : Set (Fin (N + 1))))) :=
        sum_le_sum fun j _ =>
          sub_le_acodim_affineSpan p (supp_nonempty_of_mem_Simplex (hx j).1) (hxS j)
      _ ≤ n := hsum
  rcases le_or_gt n k with hnk | hnk
  · have : (r - 1) * n ≤ r * k := Nat.mul_le_mul (Nat.sub_le r 1) hnk
    omega
  · have hr : 1 ≤ r := i.pos
    zify [hnk.le, hr] at key hi
    nlinarith

/-! ### The remark after Corollary 2.13 -/

/-- Integers `2 ≤ r` that are not prime powers are at least `6`. -/
theorem six_le_of_not_isPrimePow (hr : 2 ≤ r) (hnpp : ¬ IsPrimePow r) : 6 ≤ r := by
  by_contra h
  push Not at h
  interval_cases r
  · exact hnpp Nat.prime_two.isPrimePow
  · exact hnpp Nat.prime_three.isPrimePow
  · exact hnpp ((isPrimePow_nat_iff 4).2 ⟨2, 2, Nat.prime_two, by norm_num, rfl⟩)
  · exact hnpp Nat.prime_five.isPrimePow

/-- **Constant tuples need not be prescribable for `r` not a prime power** (arXiv:1702.05466,
remark after Corollary 2.13; Theorem 4.2 of arXiv:1510.07984): for `r ≥ 2` not a prime power and
`k ≥ 2`, the constant tuple `((r-1)k, …, (r-1)k)` is not Tverberg prescribable in dimension
`rk`. From Theorem 1.4 (b) of arXiv:2612.02152. -/
theorem corollary_2_13_not_isPrimePow (hr : 2 ≤ r) (hnpp : ¬ IsPrimePow r) {k : ℕ}
    (hk : 2 ≤ k) : ¬ TopPrescribableEq r (r * k) (fun _ => (r - 1) * k) := by
  intro h
  have h6 := six_le_of_not_isPrimePow hr hnpp
  have hrk : r * k = (r - 1) * k + k := by
    conv_lhs => rw [show r = r - 1 + 1 by omega]
    ring
  have h2 : r * k ≤ 2 * ((r - 1) * k) := by
    have : r ≤ 2 * (r - 1) := by omega
    nlinarith [Nat.mul_le_mul_right k this]
  have h12 : 12 ≤ r * k := by nlinarith
  refine Final.theorem_1_4_b hr (by omega) ⟨monotone_const, fun _ => ⟨?_, by omega⟩, ?_⟩
    (fun _ => by omega) ?_ (Or.inl hnpp) (topPrescribableEq_iff.1 h)
  · exact Nat.div_le_of_le_mul (by omega)
  · simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    apply le_of_eq
    ring
  · simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    ring

/-! ### Lemma 3.3 -/

/-- **Lemma 3.3** (Volovikov; arXiv:1702.05466), for `Y = S(V)` a linear representation sphere
and an `n`-connected `X`: let `G` be a finite commutative group of exponent `p`, `p` prime (so
`G ≅ (ℤ/p)^k`), acting linearly on a real vector space `V` of dimension `n + 1` without nonzero
fixed vectors (so without fixed points on `S(V)`), and continuously on an `n`-connected space
`X`. Then there is no `G`-map `X → S(V)`: every `G`-map `X → V` has a zero. -/
theorem lemma_3_3 {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G]
    (hcomm : ∀ g h : G, g * h = h * g) (hexp : ∀ g : G, g ^ p = 1)
    {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V] (ρ : Representation ℝ G V)
    (hfix : ∀ v, (∀ g, ρ g v = v) → v = 0) {n : ℕ} (hV : Module.finrank ℝ V = n + 1)
    {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (hX : TopologicalSpace.IsNConnected n X) :
    ¬ ∃ Φ : X → V, Continuous Φ ∧ (∀ x, Φ x ≠ 0) ∧ ∀ (g : G) (x : X), Φ (g • x) = ρ g (Φ x) := by
  rintro ⟨Φ, hΦ, hne, hΦe⟩
  obtain ⟨x, hx⟩ := exists_eq_zero_of_representation hcomm hexp ρ hfix
    (by rw [hV, Nat.add_sub_cancel]; exact hX) hΦ hΦe
  exact hne x hx

/-! ### Section 4 -/

/-- **Lemma 4.3** (Dold; arXiv:1702.05466): let a nontrivial finite group `G` act on an
`n`-connected space `T` and linearly on a real vector space `V` of dimension at most `n + 1`,
freely on `V ∖ 0`. Then every `G`-equivariant map `T → V` has a zero. -/
theorem lemma_4_3 {G : Type} [Group G] [Finite G] [Nontrivial G]
    {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V] (ρ : Representation ℝ G V)
    (hfree : ∀ (g : G) (v : V), v ≠ 0 → ρ g v = v → g = 1) {n : ℕ}
    (hV : Module.finrank ℝ V ≤ n + 1) {T : Type} [TopologicalSpace T] [MulAction G T]
    [ContinuousConstSMul G T] (hT : TopologicalSpace.IsNConnected n T) {Φ : T → V}
    (hΦ : Continuous Φ) (hΦe : ∀ (g : G) (t : T), Φ (g • t) = ρ g (Φ t)) :
    ∃ t, Φ t = 0 :=
  exists_eq_zero_of_freeRepresentation ρ hfree hV hT hΦ hΦe

/-- **Orbit collapsing on `C_{2r}^{*k}`** (arXiv:1702.05466, remark after Theorem 4.4): for `r`
prime, `n + 1 = 2k` (here `n = 2m + 1`) and `n ≥ (r-1)d`, every continuous map
`C_{2r}^{*k} → ℝ^d` collapses some `ℤ/r`-orbit in `C_{2r}^{*k} ⊆ [r]^{*(n+1)}` to one point.
`C_{2r}^{*k}` is `TopComb.CycleJoin r n`; it is `(n-1)`-connected
(`TopComb.isConnBelow_poly_cycPre`) and a proper subset for `r ≥ 3`
(`TopComb.exists_mem_J_not_mem_CycleJoin`). -/
theorem theorem_4_4_cycleJoin (hr : r.Prime) {m : ℕ} (hn : (r - 1) * d ≤ 2 * m + 1)
    {f : (Fin r → Fin (2 * m + 1 + 1) → ℝ) → Fin d → ℝ}
    (hf : ContinuousOn f (CycleJoin r (2 * m + 1))) :
    ∃ z ∈ CycleJoin r (2 * m + 1), CollapsesOrbit f z :=
  Final.theorem_9_7_cycleJoin hr hn hf

/-- **Basu–Ghosh** (arXiv:1702.05466, remark after Theorem 4.5), for `d ≥ 4`: if `r ≥ 2` is not a
prime power, then for every `n` there is an `𝔖_r`-map `[r]^{*(n+1)} → S(W_r^{⊕d})`, and a
continuous map `[r]^{*(n+1)} → ℝ^d` that collapses no `ℤ/r`-orbit. -/
theorem theorem_4_5_basuGhosh (hr : 2 ≤ r) (hnpp : ¬ IsPrimePow r) (hd : 4 ≤ d) (n : ℕ) :
    (∃ g, IsSrMap tupAct tupAct (J r n) (SW r d) g) ∧
      ∃ f : (Fin r → Fin (n + 1) → ℝ) → Fin d → ℝ, ContinuousOn f (J r n) ∧
        ∀ z ∈ J r n, ¬ CollapsesOrbit f z :=
  Final.theorem_9_8_basuGhosh hr hnpp hd n

end AffineTverbergType

end
