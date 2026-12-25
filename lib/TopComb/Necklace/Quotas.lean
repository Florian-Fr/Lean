module

public import TopComb.Necklace.BeadRounding

/-!
# Necklaces whose numbers of beads are not multiples of the number of thieves

In a continuous splitting of a necklace among `k` thieves each thief gets exactly `a / k` of the `a`
beads of a type, but beads may be cut. `exists_isBeadCutSeq_of_assignment` moves the cuts off the
beads: if every bead is assigned to a thief who gets a positive part of it, then the assignment is
realized by the same number of cuts between beads.

* `exists_necklace_splitting_floor_ceil`: with `(k - 1) q` cuts, each thief gets `⌊a / k⌋` or
  `⌈a / k⌉` of the `a` beads of each of the `q` types. This is the form of Alon's theorem due to
  N. Alon, D. Moshkovitz and S. Safra, *Algorithmic construction of sets for `k`-restrictions*
  (2006); see also F. Meunier, *Discrete splittings of the necklace* (2008).
* `exists_necklace_splitting_advantage`: if the remainder of `a` modulo `k` is `0`, `1` or `k - 1`
  for every type, then the thieves who get the additional beads can be chosen for every type
  (M. Alishahi and F. Meunier, *Fair splitting of colored paths*, arXiv:1704.02921, Theorem 2).
* `exists_necklace_splitting_advantage_three`, `exists_necklace_bisection_advantage`: the cases of
  three and of two thieves, in which there is no condition on the numbers of beads. The case of two
  thieves is in N. Alon and D. B. West, *The Borsuk–Ulam theorem and bisection of necklaces*
  (1986), Section 2, after C. H. Goldberg and D. B. West, *Bisection of circle colorings* (1985).

The assignments come from Hall's marriage theorem.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.Necklace

/-! ### Assignments from fractional assignments -/

section Assignment

variable {K X : Type*} [Fintype K] [DecidableEq K] [Fintype X]

/-- A nonnegative matrix with row sums one and column sums at most one has positive entries at the
places of an injective map. -/
theorem exists_injective_of_fractional {Y : Type*} [Fintype Y] [DecidableEq Y] (P : X → Y → ℝ)
    (hP : ∀ x y, 0 ≤ P x y) (hrow : ∀ x, ∑ y, P x y = 1) (hcol : ∀ y, ∑ x, P x y ≤ 1) :
    ∃ φ : X → Y, Function.Injective φ ∧ ∀ x, 0 < P x (φ x) := by
  classical
  obtain ⟨φ, hφ, h⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective'
    (fun x => univ.filter fun y => 0 < P x y)).1 (by
      intro S
      have h1 : (S.card : ℝ) ≤ (S.biUnion fun x => univ.filter fun y => 0 < P x y).card := by
        calc (S.card : ℝ) = ∑ x ∈ S, ∑ y, P x y := by simp [hrow]
          _ = ∑ x ∈ S, ∑ y ∈ S.biUnion fun x => univ.filter fun y => 0 < P x y, P x y := by
            refine sum_congr rfl fun x hx => (sum_subset (subset_univ _) fun y _ hy => ?_).symm
            by_contra h0
            exact hy (mem_biUnion.2 ⟨x, hx,
              mem_filter.2 ⟨mem_univ _, lt_of_le_of_ne (hP x y) (Ne.symm h0)⟩⟩)
          _ = ∑ y ∈ S.biUnion fun x => univ.filter fun y => 0 < P x y, ∑ x ∈ S, P x y := sum_comm
          _ ≤ ∑ y ∈ S.biUnion fun x => univ.filter fun y => 0 < P x y, 1 :=
            sum_le_sum fun y _ =>
              (sum_le_univ_sum_of_nonneg fun x => hP x y).trans (hcol y)
          _ = _ := by simp
      exact_mod_cast h1)
  exact ⟨φ, hφ, fun x => (mem_filter.1 (h x)).2⟩

variable {f : K → X → ℝ}

/-- Assignments with quotas. Let `f j x ≥ 0` be the part of `x` that `j` gets, let every `x` be
distributed completely and let all `j` get the same amount. If the quotas `w j` add up to the number
of the elements, and every proper subset `S` of `K` has at least `⌊|S| |X| / |K|⌋` places, then
there is an assignment in which `j` gets exactly `w j` elements, each of which `j` had in part. -/
theorem exists_assignment_of_quotas (hf : ∀ j x, 0 ≤ f j x) (hx : ∀ x, ∑ j, f j x = 1)
    (hj : ∀ j, ∑ x, f j x = (Fintype.card X : ℝ) / Fintype.card K) (w : K → ℕ)
    (hw : ∑ j, w j = Fintype.card X)
    (hS : ∀ S : Finset K, S ≠ univ → S.card * Fintype.card X / Fintype.card K ≤ ∑ j ∈ S, w j) :
    ∃ θ : X → K, (∀ x, 0 < f (θ x) x) ∧ ∀ j, (univ.filter fun x => θ x = j).card = w j := by
  classical
  rcases isEmpty_or_nonempty K with hK | hK
  · have hX : IsEmpty X := ⟨fun x => by simpa using hx x⟩
    exact ⟨fun x => hX.elim x, fun x => hX.elim x, fun j => hK.elim j⟩
  have hKpos : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  obtain ⟨φ, hφ, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective'
    (fun x => (univ.filter fun j => 0 < f j x).sigma fun j => range (w j))).1 (by
      intro A
      let S : Finset K := univ.filter fun j => ∃ x ∈ A, 0 < f j x
      have hsub : (S.sigma fun j => range (w j)) ⊆
          A.biUnion fun x => (univ.filter fun j => 0 < f j x).sigma fun j => range (w j) := by
        rintro ⟨j, n⟩ h
        obtain ⟨h1, h2⟩ := mem_sigma.1 h
        obtain ⟨x, hxA, hpos⟩ := (mem_filter.1 h1).2
        exact mem_biUnion.2 ⟨x, hxA, mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, hpos⟩, h2⟩⟩
      refine le_trans ?_ (card_le_card hsub)
      rw [card_sigma]
      simp only [card_range]
      by_cases hSu : S = univ
      · rw [hSu, hw]
        exact card_le_univ A
      refine le_trans ?_ (hS S hSu)
      rw [Nat.le_div_iff_mul_le Fintype.card_pos]
      have h1 : (A.card : ℝ) ≤ S.card * ((Fintype.card X : ℝ) / Fintype.card K) := by
        calc (A.card : ℝ) = ∑ x ∈ A, ∑ j, f j x := by simp [hx]
          _ = ∑ x ∈ A, ∑ j ∈ S, f j x := by
            refine sum_congr rfl fun x hxA =>
              (sum_subset (subset_univ _) fun j _ hjS => ?_).symm
            by_contra h0
            exact hjS (mem_filter.2 ⟨mem_univ _, x, hxA, lt_of_le_of_ne (hf j x) (Ne.symm h0)⟩)
          _ = ∑ j ∈ S, ∑ x ∈ A, f j x := sum_comm
          _ ≤ ∑ j ∈ S, ∑ x, f j x :=
            sum_le_sum fun j _ => sum_le_univ_sum_of_nonneg fun x => hf j x
          _ = _ := by simp [hj]
      rw [← mul_div_assoc, le_div_iff₀ hKpos] at h1
      exact_mod_cast h1)
  have hle (j : K) : (univ.filter fun x => (φ x).1 = j).card ≤ w j := by
    have h1 := card_le_card_of_injOn (s := univ.filter fun x => (φ x).1 = j) (t := range (w j))
      (fun x => (φ x).2) (fun x hx => ?_) fun x hx y hy hxy => ?_
    · simpa using h1
    · have := (mem_sigma.1 (hmem x)).2
      rwa [(mem_filter.1 (mem_coe.1 hx)).2] at this
    · refine hφ (Sigma.ext ?_ (heq_of_eq hxy))
      rw [(mem_filter.1 (mem_coe.1 hx)).2, (mem_filter.1 (mem_coe.1 hy)).2]
  refine ⟨fun x => (φ x).1, fun x => (mem_filter.1 (mem_sigma.1 (hmem x)).1).2, ?_⟩
  have hsum : ∑ j, (univ.filter fun x => (φ x).1 = j).card = ∑ j, w j := by
    rw [hw, ← card_univ, card_eq_sum_card_fiberwise (f := fun x => (φ x).1) (t := univ)
      fun _ _ => mem_coe.2 (mem_univ _)]
  exact fun j => (sum_eq_sum_iff_of_le fun j _ => hle j).1 hsum j (mem_univ j)

/-- Balanced assignments. With `f` as in `exists_assignment_of_quotas`, there is an assignment in
which every `j` gets `⌊|X| / |K|⌋` or `⌈|X| / |K|⌉` elements, each of which `j` had in part. -/
theorem exists_assignment_floor_ceil (hf : ∀ j x, 0 ≤ f j x) (hx : ∀ x, ∑ j, f j x = 1)
    (hj : ∀ j, ∑ x, f j x = (Fintype.card X : ℝ) / Fintype.card K) :
    ∃ θ : X → K, (∀ x, 0 < f (θ x) x) ∧
      ∀ j, Fintype.card X / Fintype.card K ≤ (univ.filter fun x => θ x = j).card ∧
        (univ.filter fun x => θ x = j).card ≤
          (Fintype.card X + Fintype.card K - 1) / Fintype.card K := by
  classical
  rcases isEmpty_or_nonempty K with hK | hK
  · have hX : IsEmpty X := ⟨fun x => by simpa using hx x⟩
    exact ⟨fun x => hX.elim x, fun x => hX.elim x, fun j => hK.elim j⟩
  have hk : 0 < Fintype.card K := Fintype.card_pos
  set k := Fintype.card K with hkdef
  set A := Fintype.card X with hA
  have hdiv := Nat.div_add_mod A k
  rcases Nat.eq_zero_or_pos (A % k) with hr | hr
  · -- all get the same number
    have hAk : k * (A / k) = A := by omega
    obtain ⟨θ, hθ, hθw⟩ := exists_assignment_of_quotas hf hx hj (fun _ => A / k)
      (by rw [sum_const, card_univ, smul_eq_mul]; exact hAk) (fun S _ => by
        rw [sum_const, smul_eq_mul]
        exact (Nat.mul_div_assoc _ (Dvd.intro _ hAk)).le)
    refine ⟨θ, hθ, fun j => ⟨(hθw j).ge, ?_⟩⟩
    rw [hθw j]
    exact Nat.div_le_div_right (by omega)
  have hrk : A % k < k := Nat.mod_lt _ hk
  have hceil : (A + k - 1) / k = A / k + 1 := by
    rw [show A + k - 1 = A - 1 + k by omega, Nat.add_div_right _ hk]
    congr 1
    exact Nat.div_eq_of_lt_le (by rw [mul_comm]; omega) (by rw [add_mul, mul_comm]; omega)
  -- `k - r` further elements that can only take the last places
  set n := A / k with hn
  let r : ℝ := (A % k : ℕ)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hr0 : 0 < r := Nat.cast_pos.2 hr
  have hα : (A : ℝ) / k = n + r / k := by
    rw [div_eq_iff hk0.ne', add_mul, div_mul_cancel₀ _ hk0.ne']
    have : ((k * n + A % k : ℕ) : ℝ) = A := by exact_mod_cast hdiv
    push_cast at this
    linarith
  have hα0 : (0 : ℝ) < A / k := by rw [hα]; positivity
  let P : X ⊕ Fin (k - A % k) → K × Fin (n + 1) → ℝ := fun z y =>
    Sum.elim (fun x => f y.1 x * (if y.2 = Fin.last n then r / k else 1) / (A / k))
      (fun _ => if y.2 = Fin.last n then 1 / k else 0) z
  have hsumlast (a b : ℝ) : ∑ l : Fin (n + 1), (if l = Fin.last n then a else b) = n * b + a := by
    rw [Fin.sum_univ_castSucc]
    simp [Fin.castSucc_ne_last]
  obtain ⟨φ, hφ, hpos⟩ := exists_injective_of_fractional P (by
      rintro (x | x) y
      · have := hf y.1 x
        simp only [P, Sum.elim_inl]
        split_ifs <;> positivity
      · simp only [P, Sum.elim_inr]
        split_ifs <;> positivity) (by
      rintro (x | x)
      · simp only [P, Sum.elim_inl, Fintype.sum_prod_type]
        rw [sum_congr rfl fun j _ => (sum_div _ _ _).symm, ← sum_div,
          sum_congr rfl fun j _ => (mul_sum _ _ _).symm]
        simp only [hsumlast, mul_one]
        rw [← sum_mul, hx, one_mul, ← hα, div_self hα0.ne']
      · simp only [P, Sum.elim_inr, Fintype.sum_prod_type, hsumlast]
        rw [sum_const, card_univ, ← hkdef, nsmul_eq_mul]
        field_simp
        simp) (by
      rintro ⟨j, l⟩
      simp only [P, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      rw [← sum_div, ← sum_mul, hj, mul_div_right_comm, div_self hα0.ne', one_mul, sum_const,
        card_univ, Fintype.card_fin, nsmul_eq_mul]
      split_ifs with h
      · rw [Nat.cast_sub hrk.le, mul_one_div, ← add_div]
        refine (div_le_one hk0).2 ?_
        simp only [r]
        linarith
      · simp)
  have hcard : Fintype.card (X ⊕ Fin (k - A % k)) = Fintype.card (K × Fin (n + 1)) := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← hkdef, ← hA]
    have : k * (n + 1) = k * n + k := by ring
    omega
  have hsurj := ((Fintype.bijective_iff_injective_and_card φ).2 ⟨hφ, hcard⟩).2
  refine ⟨fun x => (φ (Sum.inl x)).1, fun x => ?_, fun j => ⟨?_, ?_⟩⟩
  · by_contra h0
    have h1 : f (φ (Sum.inl x)).1 x = 0 := le_antisymm (not_lt.1 h0) (hf _ _)
    have h2 := hpos (Sum.inl x)
    simp only [P, Sum.elim_inl, h1, zero_mul, zero_div] at h2
    exact lt_irrefl _ h2
  · -- the first `n` places are taken by elements of `X`
    have h1 (l : Fin n) : ∃ x, φ (Sum.inl x) = (j, l.castSucc) := by
      obtain ⟨x | x, h⟩ := hsurj (j, l.castSucc)
      · exact ⟨x, h⟩
      · have h2 := hpos (Sum.inr x)
        rw [h] at h2
        simp [P, Fin.castSucc_ne_last] at h2
    choose g hg using h1
    have h2 := card_le_card_of_injOn (s := (univ : Finset (Fin n)))
      (t := univ.filter fun x => (φ (Sum.inl x)).1 = j) g
      (fun l _ => mem_coe.2 (mem_filter.2 ⟨mem_univ _, by rw [hg]⟩)) fun l _ l' _ h => by
        have := (hg l).symm.trans ((congrArg (fun x => φ (Sum.inl x)) h).trans (hg l'))
        exact Fin.castSucc_injective _ (Prod.ext_iff.1 this).2
    simpa using h2
  · rw [hceil]
    have h2 := card_le_card_of_injOn (s := univ.filter fun x => (φ (Sum.inl x)).1 = j)
      (t := (univ : Finset (Fin (n + 1)))) (fun x => (φ (Sum.inl x)).2)
      (fun x _ => mem_coe.2 (mem_univ _)) fun x hx y hy hxy => by
        refine Sum.inl_injective (hφ (Prod.ext ?_ hxy))
        rw [(mem_filter.1 (mem_coe.1 hx)).2, (mem_filter.1 (mem_coe.1 hy)).2]
    simpa using h2

end Assignment

/-! ### Moving the cuts off the beads -/

variable {N q k s : ℕ}

/-- The part of bead `m` that thief `j` gets if the cuts are at `t` and the pieces are distributed
by `T`; bead `m` occupies `[m / N, (m + 1) / N]`. -/
def beadPart (N : ℕ) (t : Fin (s + 2) → ℝ) (T : Fin (s + 1) → Fin k) (j : Fin k) (m : Fin N) : ℝ :=
  classIncr (fun x => unitRamp (N * x - m)) t T j

theorem beadPart_term_nonneg {t : Fin (s + 2) → ℝ} (ht : IsCutSeq t) (m : Fin N) (p : Fin (s + 1)) :
    0 ≤ unitRamp (N * t p.succ - m) - unitRamp (N * t p.castSucc - m) := by
  refine sub_nonneg.2 (unitRamp_mono ?_)
  have := mul_le_mul_of_nonneg_left (ht.1 (Fin.castSucc_le_succ p)) N.cast_nonneg (α := ℝ)
  linarith

theorem beadPart_nonneg {t : Fin (s + 2) → ℝ} (ht : IsCutSeq t) (T : Fin (s + 1) → Fin k)
    (j : Fin k) (m : Fin N) : 0 ≤ beadPart N t T j m := by
  unfold beadPart classIncr
  exact sum_nonneg fun p _ => beadPart_term_nonneg ht m p

theorem sum_beadPart {t : Fin (s + 2) → ℝ} (ht : IsCutSeq t) (T : Fin (s + 1) → Fin k) (m : Fin N) :
    ∑ j, beadPart N t T j m = 1 := by
  unfold beadPart
  have h : ((m : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast m.isLt
  rw [sum_classIncr _ t ht T, unitRamp_of_one_le (by linarith), unitRamp_of_nonpos (by simp),
    sub_zero]

/-- In a continuous splitting every thief gets the same amount of the beads of each type. -/
theorem sum_beadPart_type (hk : 1 ≤ k) (b : Fin N → Fin q) {t : Fin (s + 2) → ℝ} (ht : IsCutSeq t)
    (T : Fin (s + 1) → Fin k) (i : Fin q)
    (hT : ∀ j j', classIncr (beadCDF b i) t T j = classIncr (beadCDF b i) t T j') (j : Fin k) :
    ∑ m with b m = i, beadPart N t T j m = (beadCount b i : ℝ) / k := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [beadCount]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 := classIncr_eq_div hk (beadCDF b i) t ht T hT j
  have h2 : classIncr (beadCDF b i) t T j = (∑ m with b m = i, beadPart N t T j m) / N :=
    classIncr_sum_div _ (fun (m : Fin N) x => unitRamp (N * x - m)) N t T j
  rw [h2, beadCDF_one, beadCDF_zero, sub_zero, div_right_comm] at h1
  exact (div_left_inj₀ hNpos.ne').1 h1

/-- **Moving the cuts off the beads.** Let `t` be cuts of `[0, 1]`, bead `m` occupying
`[m / N, (m + 1) / N]`, and let `θ` assign every bead to a thief who gets a positive part of it.
Then there are the same number of cuts between the beads such that, with the same distribution `T`
of the pieces, every thief gets exactly the beads that `θ` assigns to them. -/
theorem exists_isBeadCutSeq_of_assignment {t : Fin (s + 2) → ℝ} (ht : IsCutSeq t)
    (T : Fin (s + 1) → Fin k) (θ : Fin N → Fin k) (hθ : ∀ m, 0 < beadPart N t T (θ m) m) :
    ∃ c : Fin (s + 2) → ℕ, IsBeadCutSeq N c ∧
      ∀ (m : Fin N) (j : Fin k), (∃ p, T p = j ∧ InPiece c p m) ↔ θ m = j := by
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  let g : Fin N → ℝ → ℝ := fun m x => unitRamp (N * x - m)
  -- a piece of the thief of each bead that meets the bead in positive length
  have hpiece : ∀ m, ∃ p, T p = θ m ∧ 0 < g m (t p.succ) - g m (t p.castSucc) := by
    intro m
    by_contra! hno
    have : beadPart N t T (θ m) m ≤ 0 := by
      unfold beadPart classIncr
      exact sum_nonpos fun p hp => hno p (mem_filter.mp hp).2
    exact absurd (hθ m) (not_lt.mpr this)
  choose π hπT hπpos using hpiece
  have hover (m : Fin N) (p : Fin (s + 1)) (hpos : 0 < g m (t p.succ) - g m (t p.castSucc)) :
      N * t p.castSucc < m + 1 ∧ (m : ℝ) < N * t p.succ := by
    constructor
    · by_contra! hle
      have h1 : g m (t p.castSucc) = 1 := unitRamp_of_one_le (by linarith)
      have h2 : g m (t p.succ) ≤ 1 := unitRamp_le_one _
      linarith
    · by_contra! hle
      have h1 : g m (t p.succ) = 0 := unitRamp_of_nonpos (by linarith)
      have h2 : 0 ≤ g m (t p.castSucc) := unitRamp_nonneg _
      linarith
  have hπmono : Monotone π := by
    intro m m' hmm'
    rcases eq_or_lt_of_le hmm' with heq | hmm'
    · rw [heq]
    by_contra! hlt
    have hle : (π m').succ ≤ (π m).castSucc := by
      rw [Fin.le_def]; simp; omega
    have h1 := (hover m (π m) (hπpos m)).1
    have h2 := (hover m' (π m') (hπpos m')).2
    have h3 : N * t (π m').succ ≤ N * t (π m).castSucc := mul_le_mul_of_nonneg_left (ht.1 hle) hN0
    have h4 : ((m : ℕ) : ℝ) + 1 ≤ ((m' : ℕ) : ℝ) := by exact_mod_cast hmm'
    linarith
  -- the cuts between the beads
  let c : Fin (s + 2) → ℕ := fun i => #{m | ((π m : ℕ)) < (i : ℕ)}
  have hin (p : Fin (s + 1)) (m : Fin N) : InPiece c p m ↔ π m = p := by
    unfold InPiece
    rw [← not_lt, lt_card_filter_iff hπmono, lt_card_filter_iff hπmono]
    simp only [Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]
    omega
  refine ⟨c, ⟨fun i i' hii' => card_le_card fun m => ?_, by simp [c], ?_⟩, fun m j => ⟨?_, ?_⟩⟩
  · simp only [mem_filter, mem_univ, true_and]
    rw [Fin.le_def] at hii'
    omega
  · simp only [c, Fin.val_last]
    rw [filter_true_of_mem fun m _ => by have := (π m).isLt; omega]
    simp
  · rintro ⟨p, hp, hm⟩
    rw [hin] at hm
    subst hm
    exact (hπT m).symm.trans hp
  · rintro rfl
    exact ⟨π m, hπT m, (hin _ _).mpr rfl⟩

/-! ### The splitting theorems -/

/-- The splitting theorems below follow from assignments for the beads of each type. -/
theorem exists_necklace_splitting_of_assignment (hk : 1 ≤ k) (b : Fin N → Fin q)
    (R : Fin q → (Fin k → ℕ) → Prop)
    (h : ∀ i (f : Fin k → {m // b m = i} → ℝ), (∀ j x, 0 ≤ f j x) → (∀ x, ∑ j, f j x = 1) →
      (∀ j, ∑ x, f j x = (Fintype.card {m // b m = i} : ℝ) / Fintype.card (Fin k)) →
      ∃ θ : {m // b m = i} → Fin k, (∀ x, 0 < f (θ x) x) ∧
        R i fun j => (univ.filter fun x => θ x = j).card) :
    ∃ (c : Fin ((k - 1) * q + 2) → ℕ) (T : Fin ((k - 1) * q + 1) → Fin k), IsBeadCutSeq N c ∧
      ∀ i, R i fun j => beadShare b c T j i := by
  classical
  obtain ⟨t, ht, T, hT⟩ :=
    splits hk q (fun i => beadCDF b i) fun i => (continuous_beadCDF b i).continuousOn
  choose θ hθ hR using fun i => h i (fun j x => beadPart N t T j x.1)
    (fun j x => beadPart_nonneg ht T j x.1) (fun x => sum_beadPart ht T x.1) (fun j => by
      rw [← sum_subtype (univ.filter fun m => b m = i) (by simp) fun m => beadPart N t T j m,
        sum_beadPart_type hk b ht T i (hT i) j, Fintype.card_subtype, Fintype.card_fin]
      rfl)
  obtain ⟨c, hc, hcθ⟩ := exists_isBeadCutSeq_of_assignment ht T (fun m => θ (b m) ⟨m, rfl⟩)
    fun m => hθ (b m) ⟨m, rfl⟩
  refine ⟨c, T, hc, fun i => ?_⟩
  convert hR i using 2 with j
  unfold beadShare
  rw [← card_map (Function.Embedding.subtype _)]
  congr 1
  ext m
  simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coe_subtype, hcθ]
  constructor
  · rintro ⟨rfl, hm⟩
    exact ⟨⟨m, rfl⟩, hm, rfl⟩
  · rintro ⟨⟨m', rfl⟩, hm, rfl⟩
    exact ⟨rfl, hm⟩

/-- **The necklace theorem for arbitrary numbers of beads** (N. Alon, D. Moshkovitz and S. Safra
(2006); F. Meunier, *Discrete splittings of the necklace* (2008)). A necklace with beads of `q`
types can be divided among `k ≥ 1` thieves with `(k - 1) q` cuts such that each thief gets `⌊a / k⌋`
or `⌈a / k⌉` of the `a` beads of each type. -/
theorem exists_necklace_splitting_floor_ceil (hk : 1 ≤ k) (b : Fin N → Fin q) :
    ∃ (c : Fin ((k - 1) * q + 2) → ℕ) (T : Fin ((k - 1) * q + 1) → Fin k), IsBeadCutSeq N c ∧
      ∀ i j, beadCount b i / k ≤ beadShare b c T j i ∧
        beadShare b c T j i ≤ (beadCount b i + k - 1) / k := by
  classical
  refine exists_necklace_splitting_of_assignment hk b (fun i w => ∀ j, beadCount b i / k ≤ w j ∧
    w j ≤ (beadCount b i + k - 1) / k) fun i f h0 h1 h2 => ?_
  obtain ⟨θ, hθ, hw⟩ := exists_assignment_floor_ceil h0 h1 h2
  rw [Fintype.card_subtype, Fintype.card_fin] at hw
  exact ⟨θ, hθ, hw⟩

/-- **Splittings with prescribed advantages** (M. Alishahi and F. Meunier, *Fair splitting of
colored paths*, arXiv:1704.02921, Theorem 2). Let the number `a i` of the beads of each type `i`
have the remainder `0`, `1` or `k - 1` modulo the number `k` of the thieves. Let numbers
`w i j ∈ {⌊a i / k⌋, ⌊a i / k⌋ + 1}` with `∑ j, w i j = a i` be given. Then `(k - 1) q` cuts suffice
to give exactly `w i j` beads of type `i` to thief `j`. -/
theorem exists_necklace_splitting_advantage (hk : 1 ≤ k) (b : Fin N → Fin q)
    (hr : ∀ i, beadCount b i % k = 0 ∨ beadCount b i % k = 1 ∨ beadCount b i % k = k - 1)
    (w : Fin q → Fin k → ℕ) (hw : ∀ i, ∑ j, w i j = beadCount b i)
    (hw' : ∀ i j, w i j = beadCount b i / k ∨ w i j = beadCount b i / k + 1) :
    ∃ (c : Fin ((k - 1) * q + 2) → ℕ) (T : Fin ((k - 1) * q + 1) → Fin k), IsBeadCutSeq N c ∧
      ∀ i j, beadShare b c T j i = w i j := by
  classical
  refine exists_necklace_splitting_of_assignment hk b (fun i v => ∀ j, v j = w i j)
    fun i f h0 h1 h2 => ?_
  have hcard : Fintype.card {m // b m = i} = beadCount b i := Fintype.card_subtype _
  refine exists_assignment_of_quotas h0 h1 h2 (w i) (by rw [hw, hcard]) fun S hS => ?_
  rw [hcard, Fintype.card_fin]
  set a := beadCount b i with ha
  have hSk : S.card < k := by simpa using (card_lt_iff_ne_univ S).2 hS
  have hdiv := Nat.div_add_mod a k
  have hwi : ∀ j, w i j = a / k ∨ w i j = a / k + 1 := hw' i
  have hri : a % k = 0 ∨ a % k = 1 ∨ a % k = k - 1 := hr i
  -- the numbers of the thieves with an additional bead, in `S` and altogether
  let e (j : Fin k) : ℕ := w i j - a / k
  have he (j) : w i j = a / k + e j := by have := hwi j; simp only [e]; omega
  have he1 (j) : e j ≤ 1 := by have := hwi j; simp only [e]; omega
  have hsum (U : Finset (Fin k)) : ∑ j ∈ U, w i j = U.card * (a / k) + ∑ j ∈ U, e j := by
    rw [sum_congr rfl fun j _ => he j, sum_add_distrib, sum_const, smul_eq_mul]
  have htot : ∑ j, e j = a % k := by
    have h3 := hsum univ
    rw [hw, card_univ, Fintype.card_fin] at h3
    omega
  have hcompl : ∑ j ∈ S, e j + ∑ j ∈ Sᶜ, e j = a % k := by rw [sum_add_sum_compl, htot]
  have hcomplle : ∑ j ∈ Sᶜ, e j ≤ k - S.card := by
    refine (sum_le_card_nsmul _ _ 1 fun j _ => he1 j).trans_eq ?_
    rw [card_compl, Fintype.card_fin, smul_eq_mul, mul_one]
  have hmain : S.card * (a % k) / k ≤ ∑ j ∈ S, e j := by
    rcases hri with h3 | h3 | h3
    · simp [h3]
    · rw [h3, mul_one, Nat.div_eq_of_lt hSk]
      exact Nat.zero_le _
    · rw [h3] at hcompl ⊢
      refine le_trans (Nat.lt_succ_iff.1 ?_) (by omega : S.card - 1 ≤ _)
      rcases Nat.eq_zero_or_pos S.card with h4 | h4
      · simp [h4]
      · rw [Nat.div_lt_iff_lt_mul (by omega), Nat.succ_eq_add_one, Nat.sub_add_cancel h4]
        exact Nat.mul_lt_mul_of_pos_left (by omega) h4
  calc S.card * a / k = (S.card * (a % k) + k * (S.card * (a / k))) / k := by
        congr 1
        conv_lhs => rw [← hdiv]
        ring
    _ = S.card * (a % k) / k + S.card * (a / k) := Nat.add_mul_div_left _ _ (by omega)
    _ ≤ ∑ j ∈ S, w i j := by rw [hsum]; omega

/-- The case of three thieves (arXiv:1704.02921, corollary of Theorem 2): for every type whose
number of beads is not a multiple of three the thief or the two thieves with an additional bead can
be chosen, and `2 q` cuts suffice. -/
theorem exists_necklace_splitting_advantage_three (b : Fin N → Fin q) (w : Fin q → Fin 3 → ℕ)
    (hw : ∀ i, ∑ j, w i j = beadCount b i)
    (hw' : ∀ i j, w i j = beadCount b i / 3 ∨ w i j = beadCount b i / 3 + 1) :
    ∃ (c : Fin (2 * q + 2) → ℕ) (T : Fin (2 * q + 1) → Fin 3), IsBeadCutSeq N c ∧
      ∀ i j, beadShare b c T j i = w i j :=
  exists_necklace_splitting_advantage (by omega) b (fun i => by omega) w hw hw'

/-- The case of two thieves (N. Alon and D. B. West, *The Borsuk–Ulam theorem and bisection of
necklaces* (1986), Section 2, after C. H. Goldberg and D. B. West (1985)): for every type with an
odd number of beads the thief with the additional bead can be chosen, and `q` cuts suffice. -/
theorem exists_necklace_bisection_advantage (b : Fin N → Fin q) (w : Fin q → Fin 2 → ℕ)
    (hw : ∀ i, w i 0 + w i 1 = beadCount b i)
    (hw' : ∀ i j, w i j = beadCount b i / 2 ∨ w i j = beadCount b i / 2 + 1) :
    ∃ (c : Fin (q + 2) → ℕ) (T : Fin (q + 1) → Fin 2), IsBeadCutSeq N c ∧
      ∀ i j, beadShare b c T j i = w i j := by
  have h := exists_necklace_splitting_advantage (k := 2) (by omega) b (fun i => by omega) w
    (fun i => by rw [Fin.sum_univ_two]; exact hw i) hw'
  rwa [show (2 - 1) * q = q by omega] at h

end TopComb.Necklace
