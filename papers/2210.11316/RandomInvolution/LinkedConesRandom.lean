module

public import RandomInvolution.LinkedCones
public import RandomInvolution.Theorem28

/-!
# Copies of `P_d` in `G(n, n^{-α})` and nonzero homology in degree `2d + 2`

For `d ≥ 0` the graph `P_d = linkedCones d` has `v = 4d + 6` vertices and `e = 4d² + 8d + 5`
edges, and it is balanced: every set `U` of its vertices spans at most `e |U| / v` edges
(`linkedCones_balanced`). For `1/(d + 1) < α < v/e`, the second-moment argument of
`TopComb.RandomGraph.whp_exists_induced_free` (`lib`, `Probability/RandomGraph/InducedCopies.lean`)
shows that with high probability `G ∼ G(n, n^{-α})` contains an induced copy of `P_d` such that no
vertex outside it is adjacent to all of `c, a₁, …, a_{d+1}` or to all of `a'₁, …, a'_{d+1}`.

* `linkedCones_balanced`: `(4d + 6) eIn (P_d) U ≤ (4d² + 8d + 5) |U|`;
* `whp_goodCopy`: with high probability `G(n, n^{-α})` contains a good copy of `P_d`;
* `theorem_26_not_hZero`: with high probability `H̃_{2d+2}(Z̃(G); R) ≠ 0` and
  `H̃_{2d+2}(Z(G); R) ≠ 0` for every nonzero commutative ring `R`.
-/

@[expose] public section

noncomputable section

open scoped Classical

open MeasureTheory ProbabilityTheory SimpleGraph unitInterval Finset Filter TopComb
  TopComb.RandomGraph

namespace RandomInvolution

/-! ### The balance of `P_d` -/

/-- The arithmetic of the balance inequality: `x`, `y` are the numbers of vertices in the two
cones, `e₁`, `e₂` the edges inside them, `t ≤ 1` the edge between the apexes. -/
theorem balance_arith {d x y e e₁ e₂ t : ℕ} (hx : x ≤ 2 * d + 3) (hy : y ≤ 2 * d + 3)
    (he : e ≤ e₁ + e₂ + t) (ht : t ≤ 1) (htxy : t = 1 → 1 ≤ x ∧ 1 ≤ y)
    (h₁ : 2 * e₁ + x ≤ x * x) (h₂ : 2 * e₂ + y ≤ y * y)
    (hx₁ : x = 2 * d + 3 → e₁ ≤ 2 * (d + 1) ^ 2) (hy₂ : y = 2 * d + 3 → e₂ ≤ 2 * (d + 1) ^ 2) :
    (4 * d + 6) * e ≤ (4 * d ^ 2 + 8 * d + 5) * (x + y) := by
  have h2e : 2 * e ≤ 2 * e₁ + 2 * e₂ + 2 * t := by omega
  have hmul := Nat.mul_le_mul_left (4 * d + 6) h2e
  suffices h : (4 * d + 6) * (2 * e₁ + 2 * e₂ + 2 * t) ≤ 2 * ((4 * d ^ 2 + 8 * d + 5) * (x + y)) by
    nlinarith only [hmul, h]
  rcases Nat.lt_or_ge x (2 * d + 3) with hx' | hx' <;>
    rcases Nat.lt_or_ge y (2 * d + 3) with hy' | hy'
  · rcases Nat.lt_or_ge (x + y) (2 * d + 3) with hs | hs
    · have hxy : t ≤ x * y := by
        rcases Nat.eq_zero_or_pos t with h0 | h0
        · omega
        · obtain ⟨h1, h2⟩ := htxy (by omega)
          nlinarith only [h1, h2, ht]
      zify at *
      nlinarith only [h₁, h₂, hxy, hs, mul_nonneg (by positivity : (0 : ℤ) ≤ x + y)
        (by linarith : (0 : ℤ) ≤ 2 * d + 2 - (x + y))]
    · zify at *
      nlinarith only [h₁, h₂, ht, hs, mul_nonneg (by positivity : (0 : ℤ) ≤ x)
        (by linarith : (0 : ℤ) ≤ 2 * d + 2 - x),
        mul_nonneg (by positivity : (0 : ℤ) ≤ y) (by linarith : (0 : ℤ) ≤ 2 * d + 2 - y)]
  · have hy3 : y = 2 * d + 3 := by omega
    have h2 := hy₂ hy3
    subst hy3
    rcases Nat.eq_zero_or_pos x with h0 | h0
    · have : t = 0 := by by_contra h; have := htxy (by omega); omega
      subst h0; subst this
      have : e₁ = 0 := by omega
      subst this
      nlinarith only [h2]
    · zify at *
      nlinarith only [h₁, h2, ht, mul_nonneg (mul_nonneg (by linarith : (0 : ℤ) ≤ x - 1)
        (by linarith : (0 : ℤ) ≤ 2 * d + 2 - x)) (by positivity : (0 : ℤ) ≤ 4 * d + 6),
        mul_nonneg (by positivity : (0 : ℤ) ≤ 2 * d + 1) (by linarith : (0 : ℤ) ≤ 2 * d + 3 - x)]
  · have hx3 : x = 2 * d + 3 := by omega
    have h1 := hx₁ hx3
    subst hx3
    rcases Nat.eq_zero_or_pos y with h0 | h0
    · have : t = 0 := by by_contra h; have := htxy (by omega); omega
      subst h0; subst this
      have : e₂ = 0 := by omega
      subst this
      nlinarith only [h1]
    · zify at *
      nlinarith only [h₂, h1, ht, mul_nonneg (mul_nonneg (by linarith : (0 : ℤ) ≤ y - 1)
        (by linarith : (0 : ℤ) ≤ 2 * d + 2 - y)) (by positivity : (0 : ℤ) ≤ 4 * d + 6),
        mul_nonneg (by positivity : (0 : ℤ) ≤ 2 * d + 1) (by linarith : (0 : ℤ) ≤ 2 * d + 3 - y)]
  · have hx3 : x = 2 * d + 3 := by omega
    have hy3 : y = 2 * d + 3 := by omega
    have h1 := hx₁ hx3
    have h2 := hy₂ hy3
    subst hx3 hy3
    nlinarith only [h1, h2, ht]

/-- A cone of `P_d` (vertices `o, …, o + 2d + 2`, `o = 0` or `o = 2d + 3`) spans at most
`2 (d + 1)²` edges: its `d + 1` antipodal pairs are not edges. -/
theorem eIn_cone_le {d o : ℕ} (ho : o = 0 ∨ o = 2 * d + 3) {W : Finset (Fin (4 * d + 6))}
    (hW : ∀ v ∈ W, o ≤ (v : ℕ) ∧ (v : ℕ) < o + (2 * d + 3)) (hc : #W = 2 * d + 3) :
    eIn (linkedCones d) W ≤ 2 * (d + 1) ^ 2 := by
  -- `W` is the whole cone
  have hall : ∀ k, o ≤ k → (hk : k < o + (2 * d + 3)) → (⟨k, by omega⟩ : Fin (4 * d + 6)) ∈ W := by
    have himg : W.image (fun v : Fin (4 * d + 6) => (v : ℕ) - o) = range (2 * d + 3) := by
      refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
      · obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
        have := hW v hv; rw [mem_range]; omega
      · rw [card_range, card_image_of_injOn, hc]
        intro v hv w hw h
        have := hW v hv; have := hW w hw
        exact Fin.ext (by simp only at h; omega)
    intro k hok hk
    have : k - o ∈ W.image (fun v : Fin (4 * d + 6) => (v : ℕ) - o) := by
      rw [himg, mem_range]; omega
    obtain ⟨v, hv, h⟩ := mem_image.1 this
    have := hW v hv
    convert hv using 1
    exact Fin.ext (by simp only at h ⊢; omega)
  set anti : Finset (Sym2 (Fin (4 * d + 6))) := univ.image fun i : Fin (d + 1) =>
    s(⟨o + 2 * i + 1, by have := i.isLt; omega⟩, ⟨o + 2 * i + 2, by have := i.isLt; omega⟩)
  have hanti : #anti = d + 1 := by
    rw [card_image_of_injective, card_univ, Fintype.card_fin]
    intro i j h
    simp only [Sym2.eq_iff, Fin.ext_iff] at h
    exact Fin.ext (by omega)
  have hsub : anti ⊆ pairsIn W := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    have := i.isLt
    rw [mk_mem_pairsIn]
    exact ⟨hall _ (by omega) (by omega), hall _ (by omega) (by omega),
      fun h => by simp [Fin.ext_iff] at h⟩
  have hdisj : (linkedCones d).edgeFinset ∩ pairsIn W ⊆ pairsIn W \ anti := by
    intro x hx
    rw [mem_inter] at hx
    refine mem_sdiff.2 ⟨hx.2, fun ha => ?_⟩
    obtain ⟨i, -, rfl⟩ := mem_image.1 ha
    have := i.isLt
    rw [mem_edgeFinset, mem_edgeSet, linkedCones_adj] at hx
    have h := hx.1
    unfold lcRel lcPair at h
    simp only at h
    omega
  have hcw := two_mul_choose_two_add (2 * d + 3)
  have := card_le_card hdisj
  rw [card_sdiff_of_subset hsub, card_pairsIn, hc, hanti] at this
  have hC : (2 * d + 3).choose 2 = 2 * (d + 1) ^ 2 + (d + 1) := by nlinarith only [hcw]
  rw [hC, Nat.add_sub_cancel] at this
  exact this

/-- **The balance of `P_d`.** Every set `U` of vertices of `P_d` spans at most
`(4d² + 8d + 5) |U| / (4d + 6)` edges. -/
theorem linkedCones_balanced (d : ℕ) (U : Finset (Fin (4 * d + 6))) :
    (4 * d + 6) * eIn (linkedCones d) U ≤ (4 * d ^ 2 + 8 * d + 5) * #U := by
  set U₁ := U.filter fun v : Fin (4 * d + 6) => (v : ℕ) < 2 * d + 3
  set U₂ := U.filter fun v : Fin (4 * d + 6) => ¬ (v : ℕ) < 2 * d + 3
  set T : Finset (Sym2 (Fin (4 * d + 6))) :=
    if apexA d ∈ U ∧ apexB d ∈ U then {s(apexA d, apexB d)} else ∅
  have hU : #U = #U₁ + #U₂ := (card_filter_add_card_filter_not _).symm
  have hsub : (linkedCones d).edgeFinset ∩ pairsIn U ⊆
      ((linkedCones d).edgeFinset ∩ pairsIn U₁ ∪ (linkedCones d).edgeFinset ∩ pairsIn U₂) ∪ T := by
    intro x hx
    rw [mem_inter] at hx
    obtain ⟨hE, hP⟩ := hx
    induction x using Sym2.ind with
    | _ a b =>
      rw [mk_mem_pairsIn] at hP
      rw [mem_edgeFinset, mem_edgeSet] at hE
      obtain ⟨ha, hb, hab⟩ := hP
      simp only [mem_union, mem_inter, mem_edgeFinset, mem_edgeSet, mk_mem_pairsIn, U₁, U₂,
        mem_filter]
      by_cases h1 : (a : ℕ) < 2 * d + 3 <;> by_cases h2 : (b : ℕ) < 2 * d + 3
      · exact Or.inl (Or.inl ⟨hE, ⟨ha, h1⟩, ⟨hb, h2⟩, hab⟩)
      · have := (adj_cross h1 (by omega)).1 hE
        have e1 : a = apexA d := Fin.ext this.1
        have e2 : b = apexB d := Fin.ext this.2
        subst e1 e2
        refine Or.inr ?_
        simp [T, ha, hb]
      · have := (adj_cross h2 (by omega)).1 hE.symm
        have e1 : b = apexA d := Fin.ext this.1
        have e2 : a = apexB d := Fin.ext this.2
        subst e1 e2
        refine Or.inr ?_
        simp [T, ha, hb, Sym2.eq_swap]
      · exact Or.inl (Or.inr ⟨hE, ⟨ha, h1⟩, ⟨hb, h2⟩, hab⟩)
  have he : eIn (linkedCones d) U ≤ eIn (linkedCones d) U₁ + eIn (linkedCones d) U₂ + #T :=
    (card_le_card hsub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have ht : #T ≤ 1 := by simp only [T]; split_ifs <;> simp
  have htxy : #T = 1 → 1 ≤ #U₁ ∧ 1 ≤ #U₂ := by
    intro h
    simp only [T] at h
    split_ifs at h with hc
    · refine ⟨card_pos.2 ⟨apexA d, mem_filter.2 ⟨hc.1, by simp [apexA]⟩⟩,
        card_pos.2 ⟨apexB d, mem_filter.2 ⟨hc.2, by simp [apexB]⟩⟩⟩
    · simp at h
  have hx : #U₁ ≤ 2 * d + 3 := by
    have := card_le_card_of_injOn (fun v : Fin (4 * d + 6) => (v : ℕ)) (s := U₁)
      (t := range (2 * d + 3))
      (fun v hv => by rw [coe_range, Set.mem_Iio]; exact (mem_filter.1 hv).2)
      (fun v _ w _ h => Fin.ext h)
    rwa [card_range] at this
  have hy : #U₂ ≤ 2 * d + 3 := by
    have := card_le_card_of_injOn (fun v : Fin (4 * d + 6) => (v : ℕ) - (2 * d + 3)) (s := U₂)
      (t := range (2 * d + 3))
      (fun v hv => by
        have := (mem_filter.1 hv).2; have := v.isLt; rw [coe_range, Set.mem_Iio]; dsimp only
        omega)
      (fun v hv w hw h => by
        have := (mem_filter.1 hv).2; have := (mem_filter.1 hw).2
        exact Fin.ext (by simp only at h; omega))
    rwa [card_range] at this
  have h₁ : 2 * eIn (linkedCones d) U₁ + #U₁ ≤ #U₁ * #U₁ := by
    have := eIn_le_choose (linkedCones d) U₁; have := two_mul_choose_two_add #U₁; omega
  have h₂ : 2 * eIn (linkedCones d) U₂ + #U₂ ≤ #U₂ * #U₂ := by
    have := eIn_le_choose (linkedCones d) U₂; have := two_mul_choose_two_add #U₂; omega
  rw [hU]
  refine balance_arith hx hy he ht htxy h₁ h₂ (fun hc => eIn_cone_le (Or.inl rfl)
    (fun v hv => ⟨Nat.zero_le _, by have := (mem_filter.1 hv).2; omega⟩) hc)
    (fun hc => eIn_cone_le (Or.inr rfl)
      (fun v hv => ⟨by have := (mem_filter.1 hv).2; omega, by have := v.isLt; omega⟩) hc)

/-! ### Good copies of `P_d` and the homology in degree `2d + 2` -/

theorem card_lcPlus_ge (d : ℕ) : d + 1 ≤ #(lcPlus d) := by
  have hsub : (univ : Finset (Fin (d + 1))).image (fun i : Fin (d + 1) =>
      (⟨2 * (i : ℕ) + 1, by have := i.isLt; omega⟩ : Fin (4 * d + 6))) ⊆ lcPlus d := by
    intro v hv
    obtain ⟨i, -, rfl⟩ := mem_image.1 hv
    have := i.isLt
    rw [mem_lcPlus]; simp only; omega
  have := card_le_card hsub
  rwa [card_image_of_injective _ (fun i j h => Fin.ext (by simp [Fin.ext_iff] at h; omega)),
    card_univ, Fintype.card_fin] at this

theorem card_lcMinus_ge (d : ℕ) : d + 1 ≤ #(lcMinus d) := by
  have hsub : (univ : Finset (Fin (d + 1))).image (fun i : Fin (d + 1) =>
      (⟨2 * d + 4 + 2 * (i : ℕ), by have := i.isLt; omega⟩ : Fin (4 * d + 6))) ⊆ lcMinus d := by
    intro v hv
    obtain ⟨i, -, rfl⟩ := mem_image.1 hv
    have := i.isLt
    rw [mem_lcMinus]; simp only; omega
  have := card_le_card hsub
  rwa [card_image_of_injective _ (fun i j h => Fin.ext (by simp [Fin.ext_iff] at h; omega)),
    card_univ, Fintype.card_fin] at this

/-- **Good copies of `P_d`.** For `d ≥ 0` and `1/(d + 1) < α < (4d + 6)/(4d² + 8d + 5)`, with
high probability `G(n, n^{-α})` contains a good copy of `P_d`. -/
theorem whp_goodCopy {d : ℕ} {α : ℝ} (hα1 : 1 < α * (d + 1))
    (hα : α * (4 * d ^ 2 + 8 * d + 5) < 4 * d + 6) :
    WHP (pw α) fun n G => ∃ e : Fin (4 * d + 6) ↪o Fin n, GoodCopy G d e := by
  have hα0 : 0 < α := by
    by_contra h
    have : α * (d + 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (by positivity)
    linarith
  have hX : ∀ X : Finset (Fin (4 * d + 6)), d + 1 ≤ #X → 1 < α * #X := by
    intro X hX
    have : ((d + 1 : ℕ) : ℝ) ≤ #X := by exact_mod_cast hX
    push_cast at this
    nlinarith
  refine (whp_exists_induced_free (linkedCones d) (a := 4 * d + 6) (b := 4 * d ^ 2 + 8 * d + 5)
    (by omega) (linkedCones_balanced d) hα0 (by push_cast; linarith) (by omega) (lcPlus d)
    (lcMinus d) (hX _ (card_lcPlus_ge d)) (hX _ (card_lcMinus_ge d))).mono ?_
  rintro n G ⟨e, hI, hfree⟩
  refine ⟨e, hI, fun u hu => ⟨?_, ?_⟩⟩
  · by_contra h
    exact (hfree u hu).1 fun i hi => by by_contra h'; exact h ⟨i, hi, h'⟩
  · by_contra h
    exact (hfree u hu).2 fun i hi => by by_contra h'; exact h ⟨i, hi, h'⟩

/-- **Nonzero homology in degree `2d + 2`.** For `d ≥ 0` and
`1/(d + 1) < α < (4d + 6)/(4d² + 8d + 5)`, with high probability `H̃_{2d+2}(Z̃(G); R) ≠ 0` and
`H̃_{2d+2}(Z(G); R) ≠ 0` for `G ∼ G(n, n^{-α})` and every nonzero commutative ring `R`. -/
theorem theorem_26_not_hZero {d : ℕ} {α : ℝ} (hα1 : 1 < α * (d + 1))
    (hα : α * (4 * d ^ 2 + 8 * d + 5) < 4 * d + 6) :
    WHP (pw α) fun _ G => ∀ (R : Type) [CommRing R] [Nontrivial R],
      ¬ SetChain.HZero R (ztFaces G) (2 * d + 2) ∧ ¬ SetChain.HZero R (zFaces G) (2 * d + 2) :=
  (whp_goodCopy hα1 hα).mono fun _ _ ⟨_, he⟩ R _ _ => not_hZero_of_goodCopy he R

end RandomInvolution
