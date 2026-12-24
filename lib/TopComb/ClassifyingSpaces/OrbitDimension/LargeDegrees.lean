module

public import TopComb.ClassifyingSpaces.OrbitDimension.CyclicEstimates

/-!
# The estimates of the dimensions in large degrees

Let `(X, A)` be a pair of finite dimensional `G`-complexes, `G = ℤ/p` or `G = S¹`, such that
`dim ⊕ Hⁱ(X, A; K)` is finite. In a large degree `m` the finite sums in the formulas for the
dimensions of `Hᵐ(S^q ×_G (X^G, A^G); K)` and `Hᵐ(S^q ×_G (X, A); K)` are the sums over all degrees
`i ≥ k = m - q + dim G`, `q = 2 d - 1`, for `G = S¹` over those with `i ≡ k` mod 2. Together with
the additivity and with the lower bound they give the inequality (6.6) in T. tom Dieck,
*Transformation Groups* (de Gruyter 1987), III.6, p. 220, as in the text there.

* `TopComb.OrbitDimension.exists_fixed_circle_eq_zero`,
  `TopComb.OrbitDimension.exists_fixed_cyclic_eq_zero`: the cohomology of `(X^G, A^G)` vanishes in
  large degrees;
* `TopComb.OrbitDimension.sum_degrees_eq_tsum`, `TopComb.OrbitDimension.sum_even_degrees_eq_tsum`:
  the sums;
* `TopComb.OrbitDimension.orbit_add_fixed_le_cyclic`,
  `TopComb.OrbitDimension.orbit_add_fixed_le_circle`: the inequality (6.6).
-/

public section

noncomputable section

open CategoryTheory Set Topology MulAction TauCeti Module
open TopComb.PairLocalization (H R pull rel)

namespace TopComb.OrbitDimension

open RelativeDouble OrbitPairs
open ElementaryLocalization (fixed)
open Volovikov.Periodicity (Cg)

/-! ### Sums -/

/-- A finite sum in `ℕ∞` over a part of a set of indices which contains all nonzero terms. -/
theorem sum_eq_tsum_of_subset {f : ℕ → ℕ∞} {T : Set ℕ} {s : Finset ℕ} (h : ∀ i ∈ s, i ∈ T)
    (h' : ∀ i ∈ T, i ∉ s → f i = 0) : ∑ i ∈ s, f i = ∑' i : T, f i := by
  rw [tsum_subtype T f, tsum_eq_sum (s := s) fun i hi ↦ ?_]
  · exact Finset.sum_congr rfl fun i hi ↦ (indicator_of_mem (h i hi) f).symm
  · by_cases hT : i ∈ T
    · rw [indicator_of_mem hT, h' i hT hi]
    · exact indicator_of_notMem hT f

/-- A finite sum in `ℕ∞` over a part of a set of indices is at most the sum. -/
theorem sum_le_tsum_of_subset {f : ℕ → ℕ∞} {T : Set ℕ} {s : Finset ℕ} (h : ∀ i ∈ s, i ∈ T) :
    ∑ i ∈ s, f i ≤ ∑' i : T, f i := by
  rw [tsum_subtype T f]
  refine (Finset.sum_congr rfl fun i hi ↦ (indicator_of_mem (h i hi) f).symm).trans_le ?_
  exact sum_le_tsum s

/-- If a sum of terms in `ℕ∞` is finite, almost all terms are zero. -/
theorem exists_eq_zero_of_tsum_lt_top {f : ℕ → ℕ∞} (h : ∑' i, f i < ⊤) :
    ∃ m₀, ∀ i, m₀ ≤ i → f i = 0 := by
  have hs : (Function.support f).Finite := by
    by_contra hs
    obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 h.ne
    obtain ⟨t, ht, hc⟩ := Set.Infinite.exists_subset_card_eq hs (N + 1)
    have h₁ : ((N + 1 : ℕ) : ℕ∞) ≤ ∑ i ∈ t, f i := by
      rw [← hc, Finset.card_eq_sum_ones, Nat.cast_sum]
      exact Finset.sum_le_sum fun i hi ↦ by
        rw [Nat.cast_one]
        exact Order.one_le_iff_ne_zero.2 (ht hi)
    have h₂ := (h₁.trans (sum_le_tsum t)).trans_eq hN.symm
    exact absurd (Nat.cast_le.1 h₂) (by omega)
  obtain ⟨m, hm⟩ := hs.bddAbove
  refine ⟨m + 1, fun i hi ↦ ?_⟩
  by_contra h₀
  exact absurd (hm (show i ∈ Function.support f from h₀)) (by omega)

/-- The degrees `m - i ≥ 0` with `i < 2 d`. -/
abbrev degrees (d m : ℕ) : Finset ℕ := (Finset.range (m + 1)).filter fun i ↦ m < i + 2 * d

/-- The degrees `m - 2 j ≥ 0` with `j < d`. -/
abbrev evenDegrees (d m : ℕ) : Finset ℕ :=
  (Finset.range (m + 1)).filter fun i ↦ m + 1 < i + 2 * d ∧ 2 ∣ m - i

/-- The sum over the degrees `m - i`. -/
theorem sum_degrees (f : ℕ → ℕ∞) (d m : ℕ) :
    ∑ i ∈ Finset.range (2 * d) with i ≤ m, f (m - i) = ∑ i ∈ degrees d m, f i := by
  refine Finset.sum_nbij' (fun i ↦ m - i) (fun i ↦ m - i) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
  all_goals
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    omega

/-- The sum over the degrees `m - 2 j`. -/
theorem sum_evenDegrees (f : ℕ → ℕ∞) (d m : ℕ) :
    ∑ j ∈ Finset.range d with 2 * j ≤ m, f (m - 2 * j) = ∑ i ∈ evenDegrees d m, f i := by
  refine Finset.sum_nbij' (fun j ↦ m - 2 * j) (fun i ↦ (m - i) / 2) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
  all_goals
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    omega

section Tsum

variable {f : ℕ → ℕ∞} {d m : ℕ} {k : ℤ}

/-- The sum over the degrees `m - i ≥ 0`, `i < 2 d`, is the sum over all `i ≥ k = m + 1 - 2 d`. -/
theorem sum_degrees_eq_tsum (hk : k + 2 * d = m + 1) (hf : ∀ i, m < i → f i = 0) :
    ∑ i ∈ Finset.range (2 * d) with i ≤ m, f (m - i) = ∑' i : {i : ℕ | k ≤ i}, f i := by
  rw [sum_degrees]
  refine sum_eq_tsum_of_subset (T := {i : ℕ | k ≤ i}) (fun i hi ↦ ?_) fun i hi hn ↦ hf i ?_
  · simp only [Finset.mem_filter, Finset.mem_range, mem_ofPred_eq] at hi ⊢
    omega
  · simp only [Finset.mem_filter, Finset.mem_range, mem_ofPred_eq] at hi hn
    omega

/-- The sum over the degrees `m - i ≥ 0`, `i < 2 d`, is at most the sum over `i ≥ m + 1 - 2 d`. -/
theorem sum_degrees_le_tsum (hk : k + 2 * d = m + 1) :
    ∑ i ∈ Finset.range (2 * d) with i ≤ m, f (m - i) ≤ ∑' i : {i : ℕ | k ≤ i}, f i := by
  rw [sum_degrees]
  refine sum_le_tsum_of_subset (T := {i : ℕ | k ≤ i}) fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_range, mem_ofPred_eq] at hi ⊢
  omega

/-- The sum over the degrees `m - 2 j ≥ 0`, `j < d`, is the sum over all `i ≥ k = m + 2 - 2 d` with
`k ≡ i` mod 2. -/
theorem sum_even_degrees_eq_tsum (hk : k + 2 * d = m + 2) (hf : ∀ i, m < i → f i = 0) :
    ∑ j ∈ Finset.range d with 2 * j ≤ m, f (m - 2 * j) =
      ∑' i : {i : ℕ | k ≤ i ∧ k ≡ i [ZMOD 2]}, f i := by
  rw [sum_evenDegrees]
  refine sum_eq_tsum_of_subset (T := {i : ℕ | k ≤ i ∧ k ≡ i [ZMOD 2]}) (fun i hi ↦ ?_)
    fun i hi hn ↦ hf i ?_
  · simp only [Finset.mem_filter, Finset.mem_range, mem_ofPred_eq, Int.ModEq] at hi ⊢
    omega
  · simp only [Finset.mem_filter, Finset.mem_range, mem_ofPred_eq, Int.ModEq] at hi hn
    omega

/-- The sum over the degrees `m - 2 j ≥ 0`, `j < d`, is at most the sum over all
`i ≥ k = m + 2 - 2 d` with `k ≡ i` mod 2. -/
theorem sum_even_degrees_le_tsum (hk : k + 2 * d = m + 2) :
    ∑ j ∈ Finset.range d with 2 * j ≤ m, f (m - 2 * j) ≤
      ∑' i : {i : ℕ | k ≤ i ∧ k ≡ i [ZMOD 2]}, f i := by
  rw [sum_evenDegrees]
  refine sum_le_tsum_of_subset (T := {i : ℕ | k ≤ i ∧ k ≡ i [ZMOD 2]}) fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_range, mem_ofPred_eq, Int.ModEq] at hi ⊢
  omega

end Tsum

/-! ### The circle -/

section CircleCase

variable (K : Type) [Field K] [CharZero K] {X : Type} [TopologicalSpace X] [MulAction Circle X]
  [ContinuousSMul Circle X] {A : SubMulAction Circle X} {L : GCWComplex Circle (univ : Set X)}
  {e : ℕ}

/-- The additivity (6.2) for `X^G`, `G = S¹`, and a field of characteristic zero. -/
theorem rankENat_circle_split (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {d : ℕ} (hd : finrank ℂ V = d) (h0 : 0 < d) {m : ℕ} (hm : 0 < m)
    (he : L.skeletonLT e = univ) (hem : e ≤ m) (hA : L.IsSubcomplex (A : Set X) ∅) :
    rankENat K (R (ModuleCat.of K K) (balanced (Metric.sphere (0 : V) 1) A) m) =
      rankENat K (R (ModuleCat.of K K) (balanced (Metric.sphere (0 : V) 1)
          (restr (fixed (⊤ : Subgroup Circle) X) A)) m) +
        rankENat K (R (ModuleCat.of K K) (balanced (Metric.sphere (0 : V) 1)
          (unionSub (fixed (⊤ : Subgroup Circle) X) A)) m) := by
  have := CircleBorel.t2Space_of_complex L
  exact rankENat_split_of_complex K V hd h0 hm he hem hA ⊤
    (injective_borelOperator_of_trivial _ smul_fixed_top)
    fun x hx ↦ hasPointHomology_stabilizer K fun h ↦ hx (Or.inl h)

/-- The lower bound (6.5) for `X^G`, `G = S¹`, and a field of characteristic zero. -/
theorem le_rankENat_circle (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {d : ℕ} (hd : finrank ℂ V = d) (h0 : 0 < d) {m i : ℕ}
    (hi : i + 2 * d = m + 1) (he : L.skeletonLT e = univ) (hem : e ≤ m + 1)
    (hA : L.IsSubcomplex (A : Set X) ∅) :
    rankENat K (R (ModuleCat.of K K)
        (pair (orbitSet (unionSub (fixed (⊤ : Subgroup Circle) X) A))) i) ≤
      rankENat K (R (ModuleCat.of K K) (balanced (Metric.sphere (0 : V) 1)
        (unionSub (fixed (⊤ : Subgroup Circle) X) A)) m) := by
  have := CircleBorel.t2Space_of_complex L
  exact le_rankENat_of_complex K V hd h0 hi he hem (isSubcomplex_unionSub hA ⊤)
    fun x hx ↦ hasPointHomology_stabilizer K fun h ↦ hx (Or.inl h)

/-- In the degrees `m > 0` above the dimension, `dim Hᵐ(X^G, A^G) ≤ dim Hᵐ(X, A)` for `G = S¹`. -/
theorem rankENat_fixed_le_circle {m : ℕ} (hm : 0 < m) (he : L.skeletonLT e = univ) (hem : e ≤ m)
    (hA : L.IsSubcomplex (A : Set X) ∅) :
    rankENat K (R (ModuleCat.of K K) (pair (restr (fixed (⊤ : Subgroup Circle) X) A :
      Set (fixed (⊤ : Subgroup Circle) X))) m) ≤
        rankENat K (R (ModuleCat.of K K) (pair (A : Set X)) m) := by
  have h₁ := rankENat_circle_split K ℂ (finrank_self ℂ) zero_lt_one hm he hem hA
  have h₂ := rankENat_balanced_le_sum K ℂ A (finrank_self ℂ) zero_lt_one m
  have h₃ := rankENat_fixed_eq_sum K ℂ (A := A) (finrank_self ℂ) zero_lt_one m
  have hf : (Finset.range 1).filter (fun j ↦ 2 * j ≤ m) = {0} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    omega
  rw [hf, Finset.sum_singleton, mul_zero, Nat.sub_zero] at h₂ h₃
  rw [← h₃]
  exact (le_self_add.trans h₁.ge).trans h₂

/-- **The vanishing in large degrees** for `G = S¹`: if `dim ⊕ Hⁱ(X, A; K)` is finite, then the
cohomology of `(X^G, A^G)` vanishes in all large degrees. -/
theorem exists_fixed_circle_eq_zero (he : L.skeletonLT e = univ)
    (hA : L.IsSubcomplex (A : Set X) ∅)
    (hfin : ∑' i, rankENat K (R (ModuleCat.of K K) (pair (A : Set X)) i) < ⊤) :
    ∃ m₀, ∀ i, m₀ ≤ i → rankENat K (R (ModuleCat.of K K) (pair (restr
      (fixed (⊤ : Subgroup Circle) X) A : Set (fixed (⊤ : Subgroup Circle) X))) i) = 0 := by
  obtain ⟨m₁, hm₁⟩ := exists_eq_zero_of_tsum_lt_top hfin
  refine ⟨m₁ + e + 1, fun i hi ↦ le_antisymm ?_ zero_le⟩
  exact (rankENat_fixed_le_circle K (by omega) he (by omega) hA).trans_eq (hm₁ i (by omega))

/-- **The inequality** (T. tom Dieck, *Transformation Groups*, III.(6.6)) for `G = S¹`, from
(6.2)–(6.5), with the sums over the `i ≥ k` with `i ≡ k` mod 2; the first term has the degree
`k - 1` and is absent for `k = 0`. -/
theorem orbit_add_fixed_le_circle (he : L.skeletonLT e = univ)
    (hA : L.IsSubcomplex (A : Set X) ∅)
    (hfin : ∑' i, rankENat K (R (ModuleCat.of K K) (pair (A : Set X)) i) < ⊤) :
    (∀ k : ℕ, rankENat K (R (ModuleCat.of K K)
          (pair (orbitSet (unionSub (fixed (⊤ : Subgroup Circle) X) A))) k) +
        ∑' i : {i : ℕ | ((k + 1 : ℕ) : ℤ) ≤ i ∧ ((k + 1 : ℕ) : ℤ) ≡ i [ZMOD 2]},
          rankENat K (R (ModuleCat.of K K) (pair (restr (fixed (⊤ : Subgroup Circle) X) A :
            Set (fixed (⊤ : Subgroup Circle) X))) i) ≤
      ∑' i : {i : ℕ | ((k + 1 : ℕ) : ℤ) ≤ i ∧ ((k + 1 : ℕ) : ℤ) ≡ i [ZMOD 2]},
        rankENat K (R (ModuleCat.of K K) (pair (A : Set X)) i)) ∧
    ∑' i : {i : ℕ | ((0 : ℕ) : ℤ) ≤ i ∧ ((0 : ℕ) : ℤ) ≡ i [ZMOD 2]},
        rankENat K (R (ModuleCat.of K K) (pair (restr (fixed (⊤ : Subgroup Circle) X) A :
          Set (fixed (⊤ : Subgroup Circle) X))) i) ≤
      ∑' i : {i : ℕ | ((0 : ℕ) : ℤ) ≤ i ∧ ((0 : ℕ) : ℤ) ≡ i [ZMOD 2]},
        rankENat K (R (ModuleCat.of K K) (pair (A : Set X)) i) := by
  obtain ⟨m₀, hm₀⟩ := exists_fixed_circle_eq_zero K he hA hfin
  let d := m₀ + e + 2
  let V := EuclideanSpace ℂ (Fin d)
  have hd : finrank ℂ V = d := finrank_euclideanSpace_fin
  -- the inequality in the degree `m = k + q - 1`
  have key (k m : ℕ) (hk : k + 2 * d = m + 2) :
      rankENat K (R (ModuleCat.of K K) (balanced (Metric.sphere (0 : V) 1)
          (unionSub (fixed (⊤ : Subgroup Circle) X) A)) m) +
        ∑' i : {i : ℕ | (k : ℤ) ≤ i ∧ (k : ℤ) ≡ i [ZMOD 2]},
          rankENat K (R (ModuleCat.of K K) (pair (restr (fixed (⊤ : Subgroup Circle) X) A :
            Set (fixed (⊤ : Subgroup Circle) X))) i) ≤
      ∑' i : {i : ℕ | (k : ℤ) ≤ i ∧ (k : ℤ) ≡ i [ZMOD 2]},
        rankENat K (R (ModuleCat.of K K) (pair (A : Set X)) i) := by
    have hk' : (k : ℤ) + 2 * d = m + 2 := by exact_mod_cast hk
    have h₁ := rankENat_circle_split K V hd (by omega) (m := m) (by omega) he (by omega) hA
    have h₂ := rankENat_balanced_le_sum K V A hd (by omega) m
    have h₃ := rankENat_fixed_eq_sum K V (A := A) hd (by omega) m
    have h₄ := sum_even_degrees_eq_tsum hk' fun i hi ↦ hm₀ i (by omega)
    have h₅ := sum_even_degrees_le_tsum
      (f := fun i ↦ rankENat K (R (ModuleCat.of K K) (pair (A : Set X)) i)) hk'
    rw [← h₄, ← h₃, add_comm, ← h₁]
    exact h₂.trans h₅
  refine ⟨fun k ↦ ?_, (le_add_self).trans (key 0 (2 * d - 2) (by omega))⟩
  refine le_trans (add_le_add ?_ le_rfl) (key (k + 1) (k + 2 * d - 1) (by omega))
  exact le_rankENat_circle K V hd (by omega) (by omega) he (by omega) hA

end CircleCase

/-! ### The cyclic groups of prime order -/

section CyclicCase

variable (K : Type) [Field K] (p : ℕ) [Fact p.Prime] {X : Type} [TopologicalSpace X]
  [MulAction (Cg p) X] [ContinuousSMul (Cg p) X] {A : SubMulAction (Cg p) X}
  {L : GCWComplex (Cg p) (univ : Set X)} {e : ℕ}

/-- If the sum of the dimensions is finite, each group is finite dimensional. -/
theorem finite_of_tsum_lt_top {V : ℕ → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    (hfin : ∑' i, rankENat K (V i) < ⊤) (n : ℕ) : Module.Finite K (V n) :=
  finiteDimensional_of_rankENat_lt_top
    (((Finset.sum_singleton _ n).ge.trans (sum_le_tsum {n})).trans_lt hfin)

/-- **The vanishing in large degrees** for `G = ℤ/p`: if `dim ⊕ Hⁱ(X, A; K)` is finite, then the
cohomology of `(X^G, A^G)` vanishes in all large degrees. -/
theorem exists_fixed_cyclic_eq_zero (hK : (p : K) = 0) (he : L.skeletonLT e = univ)
    (hA : L.IsSubcomplex (A : Set X) ∅)
    (hfin : ∑' i, rankENat K (R (ModuleCat.of K K) (pair (A : Set X)) i) < ⊤) :
    ∃ m₀, ∀ i, m₀ ≤ i → rankENat K (R (ModuleCat.of K K) (pair (restr
      (fixed (⊤ : Subgroup (Cg p)) X) A : Set (fixed (⊤ : Subgroup (Cg p)) X))) i) = 0 := by
  obtain ⟨m₁, hm₁⟩ := exists_eq_zero_of_tsum_lt_top hfin
  refine ⟨m₁ + e + 1, fun i hi ↦ le_antisymm ?_ zero_le⟩
  have h₁ := rankENat_cyclic_split K p ℂ hK (finrank_self ℂ) zero_lt_one (m := i) (by omega) he
    (by omega) hA
  have h₂ := rankENat_cyclic_le K p ℂ (A := A) (finrank_self ℂ) zero_lt_one i
    (finite_of_tsum_lt_top K hfin)
  have h₃ := rankENat_cyclic_fixed K p ℂ (A := A) hK (finrank_self ℂ) zero_lt_one i
  have h₄ : ∑ j ∈ Finset.range (2 * 1) with j ≤ i,
      rankENat K (invariants (ModuleCat.of K K) A (i - j)) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ le_antisymm ?_ zero_le
    have hj' := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
    exact ((rankENat_mono le_top).trans_eq (rankENat_congr Submodule.topEquiv)).trans_eq
      (hm₁ (i - j) (by omega))
  have h₅ := ((le_self_add.trans h₁.ge).trans h₂).trans_eq h₄
  rw [h₃] at h₅
  exact (Finset.single_le_sum (f := fun j ↦ rankENat K (R (ModuleCat.of K K) (pair (restr
    (fixed (⊤ : Subgroup (Cg p)) X) A : Set (fixed (⊤ : Subgroup (Cg p)) X))) (i - j)))
      (s := (Finset.range (2 * 1)).filter fun j ↦ j ≤ i) (a := 0) (fun _ _ ↦ zero_le)
        (Finset.mem_filter.2 ⟨Finset.mem_range.2 two_pos, zero_le⟩)).trans h₅

/-- **The inequality** (T. tom Dieck, *Transformation Groups*, III.(6.6)) for `G = ℤ/p` and a field
`K` of characteristic `p`, from (6.2)–(6.5). -/
theorem orbit_add_fixed_le_cyclic (hK : (p : K) = 0) (he : L.skeletonLT e = univ)
    (hA : L.IsSubcomplex (A : Set X) ∅)
    (hfin : ∑' i, rankENat K (R (ModuleCat.of K K) (pair (A : Set X)) i) < ⊤) (k : ℕ) :
    rankENat K (R (ModuleCat.of K K)
          (pair (orbitSet (unionSub (fixed (⊤ : Subgroup (Cg p)) X) A))) k) +
        ∑' i : {i : ℕ | (k : ℤ) ≤ i}, rankENat K (R (ModuleCat.of K K) (pair (restr
          (fixed (⊤ : Subgroup (Cg p)) X) A : Set (fixed (⊤ : Subgroup (Cg p)) X))) i) ≤
      ∑' i : {i : ℕ | (k : ℤ) ≤ i}, rankENat K (invariants (ModuleCat.of K K) A i) := by
  obtain ⟨m₀, hm₀⟩ := exists_fixed_cyclic_eq_zero K p hK he hA hfin
  let d := m₀ + e + 2
  let V := EuclideanSpace ℂ (Fin d)
  let m := k + 2 * d - 1
  have hd : finrank ℂ V = d := finrank_euclideanSpace_fin
  have hk : k + 2 * d = m + 1 := by omega
  have hk' : (k : ℤ) + 2 * d = m + 1 := by exact_mod_cast hk
  have h₁ := rankENat_cyclic_split K p V hK hd (by omega) (m := m) (by omega) he (by omega) hA
  have h₂ := rankENat_cyclic_le K p V (A := A) hd (by omega) m (finite_of_tsum_lt_top K hfin)
  have h₃ := rankENat_cyclic_fixed K p V (A := A) hK hd (by omega) m
  have h₄ := sum_degrees_eq_tsum hk' fun i hi ↦ hm₀ i (by omega)
  have h₅ := sum_degrees_le_tsum
    (f := fun i ↦ rankENat K (invariants (ModuleCat.of K K) A i)) hk'
  have h₆ := le_rankENat_cyclic K p V hd (by omega) hk he (by omega)
    (isSubcomplex_unionSub hA ⊤) fun _ h ↦ Or.inl h
  rw [← h₄, ← h₃]
  refine (add_le_add h₆ le_rfl).trans ?_
  rw [add_comm, ← h₁]
  exact h₂.trans h₅

end CyclicCase

end TopComb.OrbitDimension
