module

public import TopComb.TolerantTverberg.Sharp.Defs
import TopComb.TolerantTverberg.Sharp.GoodPackets
import TopComb.TolerantTverberg.Sharp.Packets
import TopComb.TolerantTverberg.Sharp.ProfileBound
import TopComb.Piercing.EpsilonNets

/-!
# The packing condition for the color fibers of clean words

`TopComb.TolerantTverberg.exists_packingCond_color_fibers`: **Proposition 4.5** of the source. Let
`d ≥ 2`, let `f` be a continuous map from the simplex on `V` to `ℝ ^ d`, and let `g i` be words that
are clean off sets `T i`. Then the color fibers of the words `g i` and the marked sets `T i` satisfy
the packing condition with exponent `d` and constants that depend only on `r` and `d`.

The proof has three steps.

* `exists_card_words_le`: a weak bound, with a large exponent, for the number of words at pairwise
  distance at least `D`. The tests are the pairs of a site and a color.
* `exists_card_ball_le`: the sharp bound for the words in a ball of radius `packetRadius`. The
  packets of `exists_packets` cover almost all sites. A site is marked for a word if its packet
  meets `T i`, or if the fiber is not constant on its packet, or if it is in no packet. By
  `card_cleanTraces_le_of_packets` the rows have few traces without marks.
* The words are covered by balls, and the number of balls is bounded by the first step.

Source: M. Kim, A. Lopez, J. Seo, P. Soberón, *Topological Tverberg theorems with tolerance*,
arXiv:2612.30206, Proposition 4.5 and Section 5.2.
-/

@[expose] public section

open Finset TopComb.Discrepancy TopComb.VCDimension

namespace TopComb.TolerantTverberg

/-- The probability of a property under the uniform distribution on `W`. -/
private theorem sum_uniform {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (W : Finset Ω) (P : Ω → Prop)
    [DecidablePred P] :
    ∑ ω with P ω, (if ω ∈ W then 1 / #W else 0 : ℝ) = #{ω ∈ W | P ω} / #W := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one_div, filter_filter]
  congr 3
  ext ω
  simp [and_comm]

variable {r d s : ℕ}

/-! ### The weak bound for words -/

open Classical in
/-- **Weak packing of words** (Section 5.2 of arXiv:2612.30206). At most `C (m / D) ^ v` words with
few marks have pairwise distance at least `D` on a set of `m` sites. -/
private theorem exists_card_words_le (d : ℕ) (hr : 0 < r) (hs : r ≤ 2 ^ s) :
    ∃ (v : ℕ) (C c : ℝ), 0 < C ∧ 0 < c ∧ ∀ (V R : Type) [Fintype V] [DecidableEq V] [Fintype R]
      (f : (V → ℝ) → Fin d → ℝ), ContinuousOn f (simplex V) → ∀ (g : R → V → Fin r)
      (T : R → Finset V), (∀ i, ∀ W, Disjoint W (T i) → IsClean f (Kq d (2 ^ s)) (g i) W) →
      ∀ (U : Finset V) (D : ℝ), 0 < D → D ≤ #U → (∀ i, (#(T i) : ℝ) ≤ c * D) →
      (∀ i j, i ≠ j → D ≤ #{v ∈ U | g i v ≠ g j v}) →
      (Fintype.card R : ℝ) ≤ C * (#U / D) ^ v := by
  set v := r * ((d + 2) * Jq d (2 ^ s) - 1) with hv
  obtain ⟨C, c, hC, hc, key⟩ := exists_card_le_mul_inv_pow 1 v
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  refine ⟨v, C * r ^ v, c / r, by positivity, by positivity,
    fun V R _ _ _ f hf g T hT U D hD hDU hTc hsep => ?_⟩
  have hU0 : (0 : ℝ) < #U := hD.trans_le hDU
  set W : Finset (V × Fin r) := U ×ˢ univ with hW
  have hWc : (#W : ℝ) = #U * r := by simp [hW, card_product]
  have hW0 : (0 : ℝ) < #W := by rw [hWc]; positivity
  have hvc := partialVC_sites hs hf hT
  have hsum1 : ∑ ω, (if ω ∈ W then 1 / #W else 0 : ℝ) = 1 := by
    have h := sum_uniform W fun _ => True
    rw [filter_true, filter_true, div_self hW0.ne'] at h
    exact h
  have h1 := key R (V × Fin r) (fun i u => decide (g i u.1 = u.2)) (fun i u => u.1 ∈ T i)
    (fun ω => if ω ∈ W then 1 / #W else 0) (D / #W)
    (fun l ω => by
      rw [one_mul, add_comm]
      exact_mod_cast card_cleanTraces_le_pow hvc ω)
    (fun ω => by split_ifs <;> positivity) hsum1 (by positivity)
    ((div_le_one hW0).2 (hDU.trans (by
      rw [hWc]
      exact le_mul_of_one_le_right hU0.le (by exact_mod_cast hr))))
    (fun i j hij => by
      rw [sum_uniform]
      refine div_le_div_of_nonneg_right ((hsep i j hij).trans ?_) hW0.le
      norm_cast
      refine card_le_card_of_injOn (fun v => (v, g i v)) (fun v hv => ?_)
        fun v _ v' _ h => congrArg Prod.fst h
      obtain ⟨hvU, hv⟩ := mem_filter.1 (mem_coe.1 hv)
      refine mem_coe.2 (mem_filter.2 ⟨mem_product.2 ⟨hvU, mem_univ _⟩, ?_⟩)
      simpa using fun h => hv h.symm)
    (by
      calc _ ≤ ∑ _i : R, c * (D / #W) := sum_le_sum fun i _ => ?_
        _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ, mul_comm]
      rw [sum_uniform, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hW0.le
      refine (Nat.cast_le.2 (card_le_card (t := T i ×ˢ (univ : Finset (Fin r))) fun u hu => by
        have h : u ∈ W ∧ u.1 ∈ T i := by simpa only [mem_filter] using hu
        exact mem_product.2 ⟨h.2, mem_univ _⟩)).trans ?_
      calc ((#(T i ×ˢ (univ : Finset (Fin r))) : ℕ) : ℝ) = #(T i) * r := by simp [card_product]
        _ ≤ c / r * D * r := mul_le_mul_of_nonneg_right (hTc i) hr0.le
        _ = c * D := by field_simp)
  refine h1.trans_eq ?_
  rw [hWc, one_div_div, mul_assoc C, ← mul_pow]
  ring

/-! ### Traces on sites that are covered by packets -/

open Classical in
/-- **Traces on sites in packets.** Let `𝒬` be a family of disjoint packets of `Jq d (2 ^ s)` sites.
Mark a site for a word unless it belongs to a packet that is disjoint from the marked set of the
word and on which the fiber of the color `a` is constant. Then the fibers have at most
`2 (1 + l) ^ d` traces without marks on `l` sites. -/
private theorem card_cleanTraces_le_of_packets (hs : r ≤ 2 ^ s) {V R : Type} [Fintype V]
    [Fintype R] {f : (V → ℝ) → Fin d → ℝ} (hf : ContinuousOn f (simplex V)) {g : R → V → Fin r}
    {T : R → Finset V} (hT : ∀ i, ∀ W, Disjoint W (T i) → IsClean f (Kq d (2 ^ s)) (g i) W)
    (a : Fin r) {𝒬 : Finset (Finset V)} (h𝒬 : ∀ p ∈ 𝒬, #p = Jq d (2 ^ s))
    (hdisj : ∀ p ∈ 𝒬, ∀ p' ∈ 𝒬, p ≠ p' → Disjoint p p') {l : ℕ} (ω : Fin l → V) :
    #(cleanTraces (fun i v => decide (g i v = a))
      (fun i v => ¬ ∃ p ∈ 𝒬, v ∈ p ∧ Disjoint p (T i) ∧ ConstOn (g i) a p) ω) ≤
        2 * (1 + l) ^ d := by
  rcases (cleanTraces (fun i v => decide (g i v = a)) (fun i v => ¬ ∃ p ∈ 𝒬, v ∈ p ∧
    Disjoint p (T i) ∧ ConstOn (g i) a p) ω).eq_empty_or_nonempty with h0 | ⟨t, ht⟩
  · rw [h0, card_empty]
    exact Nat.zero_le _
  obtain ⟨i₀, hi₀, -⟩ := mem_cleanTraces.1 ht
  have huniq : ∀ {v p p'}, p ∈ 𝒬 → p' ∈ 𝒬 → v ∈ p → v ∈ p' → p = p' := fun hp hp' hv hv' => by
    by_contra h
    exact disjoint_left.1 (hdisj _ hp _ hp' h) hv hv'
  -- the packets that contain the tests
  choose q hq hωq _ using fun j => not_not.1 (hi₀ j)
  let e : {p // p ∈ 𝒬} × Fin (Jq d (2 ^ s)) ↪ V :=
    ⟨fun u => ((u.1.1.equivFinOfCardEq (h𝒬 _ u.1.2)).symm u.2 : V), fun u u' h => by
      obtain ⟨⟨p, hp⟩, k⟩ := u
      obtain ⟨⟨p', hp'⟩, k'⟩ := u'
      have h' : (((p.equivFinOfCardEq (h𝒬 _ hp)).symm k : p) : V) =
        ((p'.equivFinOfCardEq (h𝒬 _ hp')).symm k' : p') := h
      obtain rfl := huniq hp hp' ((p.equivFinOfCardEq (h𝒬 _ hp)).symm k).2 (by
        rw [h']
        exact ((p'.equivFinOfCardEq (h𝒬 _ hp')).symm k').2)
      exact congrArg _ ((Equiv.injective _) (Subtype.ext h))⟩
  have he : ∀ p k, e (p, k) ∈ p.1 := fun p k =>
    ((p.1.equivFinOfCardEq (h𝒬 _ p.2)).symm k).2
  have h1 := card_cleanTraces_packets_le hs hf (R := R) (g := g) (T := T) (a := fun _ => a) e
    (x := fun i p => decide (∀ v ∈ p.1, g i v = a))
    (M := fun i p => ¬ (Disjoint p.1 (T i) ∧ ConstOn (g i) a p.1)) hT (fun i p hp k => by
      obtain ⟨hp1, hp2⟩ := not_not.1 hp
      refine ⟨disjoint_left.1 hp1 (he p k), ?_⟩
      rw [decide_eq_true_iff]
      exact ⟨fun h v hv => (hp2 _ (he p k) v hv).1 h, fun h => h _ (he p k)⟩)
    (fun j => ⟨q j, hq j⟩)
  refine (card_le_card fun t ht => ?_).trans (h1.trans (Nat.mul_le_mul_left 2 ?_))
  · obtain ⟨i, hi, rfl⟩ := mem_cleanTraces.1 ht
    have h2 : ∀ j, Disjoint (q j) (T i) ∧ ConstOn (g i) a (q j) := fun j => by
      obtain ⟨p, hp, hjp, h⟩ := not_not.1 (hi j)
      rwa [huniq (hq j) hp (hωq j) hjp]
    refine mem_cleanTraces.2 ⟨i, fun j => not_not.2 (h2 j), funext fun j => ?_⟩
    exact decide_eq_decide.2 ⟨fun h => h _ (hωq j), fun h v hv => ((h2 j).2 _ (hωq j) v hv).1 h⟩
  · rw [Nat.range_succ_eq_Iic, add_comm 1 l]
    exact TopComb.Piercing.sum_choose_le_pow l d

/-- At most `#T` disjoint sets meet `T`. -/
private theorem card_filter_not_disjoint_le {V : Type*} [DecidableEq V] {𝒬 : Finset (Finset V)}
    (hdisj : ∀ p ∈ 𝒬, ∀ p' ∈ 𝒬, p ≠ p' → Disjoint p p') (T : Finset V) :
    #{p ∈ 𝒬 | ¬ Disjoint p T} ≤ #T := by
  set 𝒮 : Finset (Finset V) := {p ∈ 𝒬 | ¬ Disjoint p T} with h𝒮
  have h1 : ∀ p ∈ 𝒮, p ∈ 𝒬 ∧ ¬ Disjoint p T := fun p hp => mem_filter.1 hp
  have h2 : #(𝒮.biUnion fun p => p ∩ T) = ∑ p ∈ 𝒮, #(p ∩ T) :=
    card_biUnion fun p hp p' hp' h => disjoint_of_subset_left inter_subset_left
      (disjoint_of_subset_right inter_subset_left (hdisj p (h1 p hp).1 p' (h1 p' hp').1 h))
  calc #𝒮 = ∑ _p ∈ 𝒮, 1 := card_eq_sum_ones _
    _ ≤ ∑ p ∈ 𝒮, #(p ∩ T) := sum_le_sum fun p hp =>
        card_pos.2 (not_disjoint_iff_nonempty_inter.1 (h1 p hp).2)
    _ = #(𝒮.biUnion fun p => p ∩ T) := h2.symm
    _ ≤ #T := card_le_card (biUnion_subset.2 fun p _ => inter_subset_right)

open Classical in
/-- The number of marked sites of a word: the sites in no packet, and those in the packets that meet
the marked set or on which the fiber is not constant. -/
private theorem card_marked_sites_le {V : Type} [DecidableEq V] {g : V → Fin r} {a : Fin r}
    {T U : Finset V} {𝒬 : Finset (Finset V)} {J : ℕ} (h𝒬 : ∀ p ∈ 𝒬, #p = J)
    (hdisj : ∀ p ∈ 𝒬, ∀ p' ∈ 𝒬, p ≠ p' → Disjoint p p') (hU : #(U \ 𝒬.biUnion id) < J) :
    #{v ∈ U | ¬ ∃ p ∈ 𝒬, v ∈ p ∧ Disjoint p T ∧ ConstOn g a p} ≤
      J + J * #T + J * #{p ∈ 𝒬 | ¬ ConstOn g a p} := by
  have h1 : ({v ∈ U | ¬ ∃ p ∈ 𝒬, v ∈ p ∧ Disjoint p T ∧ ConstOn g a p} : Finset V) ⊆
      (U \ 𝒬.biUnion id) ∪ ({p ∈ 𝒬 | ¬ Disjoint p T} : Finset _).biUnion id ∪
        ({p ∈ 𝒬 | ¬ ConstOn g a p} : Finset _).biUnion id := by
    intro v hv
    obtain ⟨hvU, hv⟩ := mem_filter.1 hv
    by_cases h : ∃ p ∈ 𝒬, v ∈ p
    · obtain ⟨p, hp, hvp⟩ := h
      by_cases hpT : Disjoint p T
      · exact mem_union_right _ (mem_biUnion.2 ⟨p, mem_filter.2 ⟨hp, fun hc =>
          hv ⟨p, hp, hvp, hpT, hc⟩⟩, hvp⟩)
      · exact mem_union_left _ (mem_union_right _
          (mem_biUnion.2 ⟨p, mem_filter.2 ⟨hp, hpT⟩, hvp⟩))
    · refine mem_union_left _ (mem_union_left _ (mem_sdiff.2 ⟨hvU, fun hv' => h ?_⟩))
      obtain ⟨p, hp, hvp⟩ := mem_biUnion.1 hv'
      exact ⟨p, hp, hvp⟩
  have h2 : ∀ (P : Finset V → Prop) [DecidablePred P], #(({p ∈ 𝒬 | P p} : Finset _).biUnion id) ≤
      J * #{p ∈ 𝒬 | P p} := fun P _ => by
    rw [mul_comm]
    exact card_biUnion_le_card_mul _ _ _ fun p hp => (h𝒬 p (mem_filter.1 hp).1).le
  refine (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add hU.le ?_)) (h2 _)))
  exact (h2 _).trans (Nat.mul_le_mul_left J (card_filter_not_disjoint_le hdisj T))

/-! ### The sharp bound in a ball -/

/-- Exchange of a sum over a set and the mean over all rows. -/
private theorem sum_sum_uniform {R X : Type*} [Fintype R] (W : Finset X) (P : R → X → Prop)
    [∀ i x, Decidable (P i x)] (c : ℝ) :
    ∑ x ∈ W, ∑ i with P i x, c = (∑ i, (#{x ∈ W | P i x} : ℝ)) * c := by
  simp_rw [sum_filter]
  rw [sum_comm, sum_mul]
  exact sum_congr rfl fun i _ => by rw [← sum_filter, sum_const, nsmul_eq_mul]

open Classical in
/-- **The sharp bound in a ball** (Section 5.2 of arXiv:2612.30206). If the words differ from `b` on
at most `packetRadius` sites of `U` and the fibers of the color `a` have pairwise distance at least
`h`, then there are at most `C (#U / h) ^ d` words. -/
private theorem exists_card_ball_le (hs : r ≤ 2 ^ s) (hr : 2 ≤ r) (hd : 2 ≤ d) :
    ∃ C η A lam : ℝ, 0 < C ∧ 0 < η ∧ 1 ≤ A ∧ 0 < lam ∧
      ∀ (V R : Type) [Fintype V] [DecidableEq V] [Fintype R] (f : (V → ℝ) → Fin d → ℝ),
      ContinuousOn f (simplex V) → ∀ (g : R → V → Fin r) (T : R → Finset V),
      (∀ i, ∀ W, Disjoint W (T i) → IsClean f (Kq d (2 ^ s)) (g i) W) →
      ∀ (a : Fin r) (b : V → Fin r) (U : Finset V) (h : ℕ), 1 ≤ h → h ≤ #U →
      (h : ℝ) ≤ packetRadius d lam A #U h → (∀ i, (#(T i) : ℝ) ≤ η * h) →
      (∀ i j, i ≠ j → h ≤ #{v ∈ U | decide (g i v = a) ≠ decide (g j v = a)}) →
      (∀ i, (#{v ∈ U | g i v ≠ b v} : ℝ) ≤ packetRadius d lam A #U h) →
      (Fintype.card R : ℝ) ≤ C * ((#U : ℝ) / h) ^ d := by
  obtain ⟨C₂, lam, hC₂, hlam, hlam1, hlam2, hprof⟩ :=
    exists_sum_card_profiles_le hs hr (one_le_two.trans hd)
  have hlam2 := hlam2 hd
  obtain ⟨v₁, hv₁⟩ := exists_partialVC_vertices d (two_pos.trans_le hr) hs
  obtain ⟨C, c, hC, hc, key⟩ := exists_card_le_mul_inv_pow 2 d
  set J := Jq d (2 ^ s) with hJ
  have hJ1 : 1 ≤ J := Nat.succ_pos _
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ1
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set κ : ℝ := 1 - (1 + lam) / d with hκ
  have hκ0 : 0 < κ := sub_pos.2 ((div_lt_one (by linarith)).2 (by linarith))
  -- the constants, in the order `D₀`, `A`, `η`
  set D₀ : ℝ := max (60 * (v₁ + 1))
    (4 * J * C₂ * ((17 * (v₁ + 1)) ^ (d - 1) + 8 * (17 * (v₁ + 1)) ^ d) + 1) with hD₀
  have hD0 : 0 < D₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set B : ℝ := J + J * (J * (D₀ / κ)) with hB
  set B' : ℝ := J + J * (J * (D₀ * 4)) with hB'
  have hB0 : 0 < B := by positivity
  have hB0' : 0 < B' := by positivity
  set A : ℝ := max 1 (2 * B / c) with hA
  set η : ℝ := min 1 (c / (2 * B')) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hA1 : 1 ≤ A := le_max_left _ _
  have hA0 : 0 < A := one_pos.trans_le hA1
  have hBA : B ≤ c / 2 * A := by
    have := (div_le_iff₀ hc).1 (le_max_right 1 (2 * B / c))
    linarith
  have hBη : η * B' ≤ c / 2 := by
    have := (le_div_iff₀ (by positivity)).1 (min_le_right 1 (c / (2 * B')))
    linarith
  refine ⟨C, η, A, lam, hC, hη0, hA1, hlam,
    fun V R _ _ _ f hf g T hT a b U h hh hhU hrad hTη hsep hball => ?_⟩
  set rad := packetRadius d lam A #U h with hraddef
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hh0 : (0 : ℝ) < h := one_pos.trans_le hh1
  have hU1 : (1 : ℝ) ≤ #U := by exact_mod_cast hh.trans hhU
  have hU0 : (0 : ℝ) < #U := one_pos.trans_le hU1
  have hrad1 : 1 ≤ rad := hh1.trans hrad
  rcases isEmpty_or_nonempty R with hR | hR
  · rw [Fintype.card_eq_zero, Nat.cast_zero]
    positivity
  set N : ℝ := (Fintype.card R : ℝ) with hN
  have hN0 : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  have hμ1 : ∑ _i : R, 1 / N = 1 := by
    rw [sum_const, nsmul_eq_mul, card_univ, mul_one_div, div_self hN0.ne']
  -- the sums of the exceptional and of the deviation probabilities
  have hmean : ∀ (F : R → ℝ) (y : ℝ), (∀ i, F i ≤ y) → (∑ i, F i) * (1 / N) ≤ y := by
    intro F y hF
    rw [mul_one_div, div_le_iff₀ hN0]
    refine (sum_le_sum fun i _ => hF i).trans_eq ?_
    rw [sum_const, nsmul_eq_mul, card_univ, mul_comm]
  have he : ∑ v ∈ U, ∑ i with v ∈ T i, 1 / N ≤ η * h := by
    rw [sum_sum_uniform U fun i v => v ∈ T i]
    refine hmean _ _ fun i => le_trans ?_ (hTη i)
    exact_mod_cast card_le_card fun v hv => (mem_filter.1 hv).2
  have hp : ∑ v ∈ U, ∑ i with g i v ≠ b v, 1 / N ≤ rad := by
    rw [sum_sum_uniform U fun i v => g i v ≠ b v]
    exact hmean _ _ hball
  have hηh : η * h ≤ rad := (mul_le_of_le_one_left hh0.le (min_le_left _ _)).trans hrad
  obtain ⟨𝒬, h1, h2, h3, h4⟩ := exists_packets (μ := fun _ : R => 1 / N) (g := g) (T := T) (b := b)
    (a := a) (rad := rad) (J := J) (fun _ => by positivity) hμ1
    (fun S ω hω => hv₁ V R S f hf g T hT Subtype.val (fun j => (ω j, a)) hω)
    (hprof V R f hf g T hT _ (fun _ => by positivity) hμ1 b)
    hd hlam hlam1 hlam2 hC₂ hJ1 (le_max_left _ _)
    ((lt_add_one _).trans_le (le_max_right _ _)) hrad1 U (by
      rw [sum_add_distrib]
      linarith)
  rw [sum_sum_uniform 𝒬 fun i p => ¬ ConstOn (g i) a p] at h4
  -- the scales
  have h5 : rad ^ (lam / d) * (#U : ℝ) ^ κ ≤ h / A :=
    packetRadius_rpow_mul_le hA0 hU0 hh0 (by omega) hlam
  have h6 : 1 ≤ h / A := le_trans (one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow hrad1 (by positivity)) (Real.one_le_rpow hU1 hκ0.le)) h5
  set K : ℝ := ∑ i, (#{p ∈ 𝒬 | ¬ ConstOn (g i) a p} : ℝ) with hK
  have h7 : K ≤ N * (J * (D₀ * (4 * (η * h) + h / A / κ))) := by
    rw [mul_one_div, div_le_iff₀ hN0, mul_comm _ N] at h4
    refine h4.trans ?_
    rw [← mul_div_assoc]
    gcongr
  -- the last application of the sampling lemma
  have hW : ∑ v, (if v ∈ U then 1 / #U else 0 : ℝ) = 1 := by
    have h := sum_uniform U fun _ => True
    rw [filter_true, filter_true, div_self hU0.ne'] at h
    exact h
  have h8 := key R V (fun i v => decide (g i v = a))
    (fun i v => ¬ ∃ p ∈ 𝒬, v ∈ p ∧ Disjoint p (T i) ∧ ConstOn (g i) a p)
    (fun v => if v ∈ U then 1 / #U else 0) (h / #U)
    (fun l ω => by
      exact_mod_cast card_cleanTraces_le_of_packets hs hf hT a (fun p hp => (h1 p hp).2) h2 ω)
    (fun v => by split_ifs <;> positivity) hW (by positivity)
    ((div_le_one hU0).2 (by exact_mod_cast hhU))
    (fun i j hij => by
      rw [sum_uniform]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hsep i j hij) hU0.le)
    (by
      simp_rw [sum_uniform]
      rw [← sum_div, div_le_iff₀ hU0]
      refine (sum_le_sum (g := fun i => (J + J * (η * h) + J * #{p ∈ 𝒬 | ¬ ConstOn (g i) a p} : ℝ))
        fun i _ => ?_).trans ?_
      · have h9 := card_marked_sites_le (g := g i) (a := a) (T := T i) (U := U)
          (fun p hp => (h1 p hp).2) h2 h3
        refine (Nat.cast_le.2 (le_trans (le_of_eq ?_) h9)).trans ?_
        · congr!
        · push_cast
          have := hTη i
          gcongr
      calc ∑ i, (J + J * (η * h) + J * #{p ∈ 𝒬 | ¬ ConstOn (g i) a p} : ℝ)
          = N * (J + J * (η * h)) + J * K := by
            rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, ← mul_sum]
        _ ≤ N * (J * (h / A) + J * (η * h)) +
            J * (N * (J * (D₀ * (4 * (η * h) + h / A / κ)))) := by
            have := le_mul_of_one_le_right hJ0.le h6
            gcongr
        _ = N * (h * (B / A + η * B')) := by
            rw [hB, hB']
            ring
        _ ≤ N * (h * (c / 2 + c / 2)) := by
            have := (div_le_iff₀ hA0).2 hBA
            gcongr
        _ = c * (h / #U) * N * #U := by
            field_simp
            ring)
  rwa [one_div_div] at h8

/-! ### All words -/

/-- **The packing condition for color fibers**, Proposition 4.5 of arXiv:2612.30206. Let `d ≥ 2` and
`r ≤ 2 ^ s`, and let the words `g i` be clean off the marked sets `T i`. Then the rows
`g i v = a` and the marked sets `T i` satisfy the packing condition with exponent `d` and constants
that depend only on `r`, `d` and `s`. -/
theorem exists_packingCond_color_fibers (hs : r ≤ 2 ^ s) (hr : 2 ≤ r) (hd : 2 ≤ d) :
    ∃ (C η : ℝ) (E : ℕ), 0 < C ∧ 0 < η ∧
    ∀ (V G : Type) [Fintype V] [DecidableEq V] [Fintype G] (f : (V → ℝ) → Fin d → ℝ),
    ContinuousOn f (simplex V) → ∀ (g : G → V → Fin r) (T : G → Finset V),
    (∀ i, ∀ W, Disjoint W (T i) → IsClean f (Kq d (2 ^ s)) (g i) W) →
    PackingCond d E C η (fun i a v => decide (g i v = a)) T := by
  obtain ⟨n, Cw, cw, hCw, hcw, hweak⟩ := exists_card_words_le d (two_pos.trans_le hr) hs
  obtain ⟨Cb, η, A, lam, hCb, hη, hA, hlam, hball⟩ := exists_card_ball_le hs hr hd
  have hA0 : 0 < A := one_pos.trans_le hA
  have hr0 : (0 : ℝ) < r := by exact_mod_cast two_pos.trans_le hr
  set E := ⌈d * n / lam⌉₊ with hE
  refine ⟨r * (Cw * A ^ E * (1 + Cb)), min η cw, E, by positivity, lt_min hη hcw,
    fun V G _ _ _ f hf g T hT U h hh hhU P hPT hPsep => ?_⟩
  classical
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hh0 : (0 : ℝ) < h := one_pos.trans_le hh1
  have hhU' : (h : ℝ) ≤ #U := by exact_mod_cast hhU
  have hU0 : (0 : ℝ) < #U := hh0.trans_le hhU'
  set L : ℝ := max 1 ((#U : ℝ) ^ (1 - 1 / (d : ℝ)) / h) ^ E with hL
  have hL0 : 0 < L := pow_pos (one_pos.trans_le (le_max_left _ _)) _
  have hUh : 1 ≤ ((#U : ℝ) / h) ^ d := one_le_pow₀ ((one_le_div hh0).2 hhU')
  set rad := packetRadius d lam A #U h with hrad
  have hrad0 : 0 < rad := packetRadius_pos hA0 hU0 hh0
  have hballs : (#U / rad) ^ n ≤ A ^ E * L :=
    div_packetRadius_pow_le hA hU0 hh0 hlam (Nat.le_ceil _)
  -- one color
  have hcolor : ∀ a : Fin r, (#{p ∈ P | p.2 = a} : ℝ) ≤
      Cw * A ^ E * (1 + Cb) * ((#U : ℝ) / h) ^ d * L := by
    intro a
    let R := ({p ∈ P | p.2 = a} : Finset (G × Fin r))
    let g' : R → V → Fin r := fun i => g i.1.1
    have hP : ∀ i : R, i.1 ∈ P := fun i => (mem_filter.1 i.2).1
    have ha : ∀ i : R, i.1.2 = a := fun i => (mem_filter.1 i.2).2
    have hT' : ∀ i : R, ∀ W, Disjoint W (T i.1.1) → IsClean f (Kq d (2 ^ s)) (g' i) W :=
      fun i => hT i.1.1
    have hTη : ∀ i : R, (#(T i.1.1) : ℝ) ≤ η * h := fun i => (hPT _ (hP i)).trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hh0.le)
    have hTc : ∀ i : R, (#(T i.1.1) : ℝ) ≤ cw * h := fun i => (hPT _ (hP i)).trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hh0.le)
    have hsep : ∀ i j : R, i ≠ j →
        h ≤ #{v ∈ U | decide (g' i v = a) ≠ decide (g' j v = a)} := fun i j hij => by
      have h1 := hPsep _ (hP i) _ (hP j) fun h => hij (Subtype.ext h)
      rwa [ha i, ha j] at h1
    have hsep' : ∀ i j : R, i ≠ j → h ≤ #{v ∈ U | g' i v ≠ g' j v} := fun i j hij =>
      (hsep i j hij).trans (card_le_card fun v hv => by
        obtain ⟨hvU, hv⟩ := mem_filter.1 hv
        exact mem_filter.2 ⟨hvU, fun h => hv (by rw [h])⟩)
    rw [show (#{p ∈ P | p.2 = a}) = Fintype.card R from (Fintype.card_coe _).symm]
    rcases lt_or_ge rad h with hlt | hge
    · -- the words are separated at the scale `h`
      calc (Fintype.card R : ℝ) ≤ Cw * (#U / h) ^ n :=
            hweak V R f hf g' (fun i => T i.1.1) hT' U h hh0 hhU' hTc
              fun i j hij => by exact_mod_cast hsep' i j hij
        _ ≤ Cw * (#U / rad) ^ n := by gcongr
        _ ≤ Cw * (A ^ E * L) := by gcongr
        _ = Cw * A ^ E * 1 * 1 * L := by ring
        _ ≤ _ := by
          have : 1 ≤ 1 + Cb := by linarith
          gcongr
    · -- balls around a maximal separated set of words
      have hsymm : ∀ i j : R, (#{v ∈ U | g' i v ≠ g' j v} : ℝ) = #{v ∈ U | g' j v ≠ g' i v} :=
        fun i j => by simp_rw [ne_comm]
      obtain ⟨S, -, hS, hcov⟩ := exists_separated_subset (univ : Finset R) (δ := rad)
        (fun i j => (#{v ∈ U | g' i v ≠ g' j v} : ℝ)) (fun i => by simpa using hrad0) hsymm
      have h1 : (#S : ℝ) ≤ Cw * (A ^ E * L) := by
        have h2 := hweak V S f hf (fun i => g' i) (fun i => T i.1.1.1) (fun i => hT' i) U rad
          hrad0 (packetRadius_le hU0.le)
          (fun i => (hTc i).trans (mul_le_mul_of_nonneg_left hge hcw.le))
          fun i j hij => hS i i.2 j j.2 fun h => hij (Subtype.ext h)
        rw [Fintype.card_coe] at h2
        exact h2.trans (mul_le_mul_of_nonneg_left hballs hCw.le)
      have h2 : ∀ c ∈ S, (#{i : R | (#{v ∈ U | g' c v ≠ g' i v} : ℝ) < rad} : ℝ) ≤
          Cb * ((#U : ℝ) / h) ^ d := fun c _ => by
        have h3 := hball V {i : R // (#{v ∈ U | g' c v ≠ g' i v} : ℝ) < rad} f hf
          (fun i => g' i) (fun i => T i.1.1.1) (fun i => hT' i) a (g' c) U h hh hhU hge
          (fun i => hTη i) (fun i j hij => hsep i j fun h => hij (Subtype.ext h))
          fun i => (hsymm _ _).trans_le i.2.le
        rwa [Fintype.card_subtype] at h3
      calc (Fintype.card R : ℝ)
          ≤ ∑ c ∈ S, (#{i : R | (#{v ∈ U | g' c v ≠ g' i v} : ℝ) < rad} : ℝ) := by
            rw [← card_univ]
            exact_mod_cast (card_le_card fun i _ => by
              obtain ⟨c, hc, hci⟩ := hcov i (mem_univ i)
              exact mem_biUnion.2 ⟨c, hc, mem_filter.2 ⟨mem_univ _, hci⟩⟩).trans card_biUnion_le
        _ ≤ #S * (Cb * ((#U : ℝ) / h) ^ d) := by
            rw [← nsmul_eq_mul, ← sum_const]
            exact sum_le_sum h2
        _ ≤ Cw * (A ^ E * L) * ((1 + Cb) * ((#U : ℝ) / h) ^ d) := by
            have : Cb ≤ 1 + Cb := by linarith
            gcongr
        _ = _ := by ring
  calc (#P : ℝ) = ∑ a : Fin r, (#{p ∈ P | p.2 = a} : ℝ) := by
        exact_mod_cast card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ)
          fun p _ => mem_coe.2 (mem_univ _)
    _ ≤ ∑ _a : Fin r, Cw * A ^ E * (1 + Cb) * ((#U : ℝ) / h) ^ d * L :=
        sum_le_sum fun a _ => hcolor a
    _ = _ := by
        rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
        ring

end TopComb.TolerantTverberg
