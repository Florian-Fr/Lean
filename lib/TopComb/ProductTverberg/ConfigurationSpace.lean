module

public import TopComb.ColorfulIntersections.IteratedJoin
public import TopComb.Index.HomComplexConn
public import TopComb.Prime.DomainJoin

/-!
# The factors of the configuration space for arrays of vertices

The factors `configFactor p n i` of the configuration space consist of `p`-tuples `x` of nonnegative
vectors in `ℝ^n` with pairwise disjoint supports. They are invariant under the permutations of the
`p` vectors.

* `configFactor p n 0`: the sum of all entries of `x` is `p`. This is a copy of the deleted join of
  `p` simplices with `n` vertices, so it is `(n - 2)`-connected.
* `configFactor p n i` for `i ≠ 0`: every vector `x j` has sum `1`. This is the deleted product,
  which is `(n - p - 1)`-connected for `p ≤ n`.

The join of these spaces for `i = 0, …, m` is `((d + 1) (p - 1) - 1)`-connected if
`(m + 1) n > (d + m + 1) (p - 1)` (`isConnBelow_iteratedJoin_configFactor`). It takes the place of
the complex `T` in the proof of Theorem 1 of arXiv:2412.16055.
-/

@[expose] public section

noncomputable section

open Set TopologicalSpace AbstractSimplicialComplex

namespace TopComb.ProductTverberg

variable {p n m : ℕ}

/-- The `p`-tuples of nonnegative vectors in `ℝ^n` with pairwise disjoint supports for which the sum
of all entries is `p` and, if `i ≠ 0`, every vector has sum `1`. For `i = 0` this is a copy of the
deleted join, for `i ≠ 0` it is the deleted product of `p` simplices with `n` vertices. -/
def configFactor (p n : ℕ) (i : Fin (m + 1)) : Set (Fin p → Fin n → ℝ) :=
  {x | (∀ j w, 0 ≤ x j w) ∧ (∀ j k, j ≠ k → ∀ w, x j w = 0 ∨ x k w = 0) ∧
    ∑ j, ∑ w, x j w = p ∧ (i ≠ 0 → ∀ j, ∑ w, x j w = 1)}

theorem tupAct_mem_configFactor {i : Fin (m + 1)} (π : Equiv.Perm (Fin p)) {x : Fin p → Fin n → ℝ}
    (hx : x ∈ configFactor p n i) : tupAct π x ∈ configFactor p n i :=
  ⟨fun _ w => hx.1 _ w, fun _ _ hjk w => hx.2.1 _ _ (π.symm.injective.ne hjk) w,
    (Equiv.sum_comp π.symm fun j => ∑ w, x j w).trans hx.2.2.1, fun hi _ => hx.2.2.2 hi _⟩

/-- The permutations of the parts act on each factor. -/
instance (i : Fin (m + 1)) : MulAction (Equiv.Perm (Fin p)) (configFactor p n i) where
  smul π x := ⟨tupAct π x.1, tupAct_mem_configFactor π x.2⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem configFactor_smul_val {i : Fin (m + 1)} (π : Equiv.Perm (Fin p)) (x : configFactor p n i) :
    (π • x).1 = tupAct π x.1 :=
  rfl

instance (i : Fin (m + 1)) : ContinuousConstSMul (Equiv.Perm (Fin p)) (configFactor p n i) :=
  ⟨fun π => ((continuous_tupAct π).comp continuous_subtype_val).subtype_mk _⟩

/-- The factors with `i ≠ 0` are deleted products. -/
theorem configFactor_eq_DP {i : Fin (m + 1)} (hi : i ≠ 0) :
    configFactor p n i = DeletedProduct.DP (Fin n) (Fin p) := by
  ext x
  refine ⟨fun h => ⟨fun j => ⟨h.1 j, h.2.2.2 hi j⟩, h.2.1⟩,
    fun h => ⟨fun j => (h.1 j).1, h.2, ?_, fun _ j => (h.1 j).2⟩⟩
  simp [fun j => (h.1 j).2]

/-- The factors with `i ≠ 0` are `(n - p - 1)`-connected. -/
theorem isConnBelow_configFactor {i : Fin (m + 1)} (hi : i ≠ 0) (hpn : p ≤ n) :
    IsConnBelow (n - p) (configFactor p n i) := by
  rw [configFactor_eq_DP hi]
  have h := DeletedProduct.connGE_DP (V := Fin n) (C := Fin p) (by simpa using hpn)
  rw [Fintype.card_fin, Fintype.card_fin] at h
  exact h (n - p) (by omega)

/-- Nonnegative numbers with sum `1` on the vertices of a complex are the barycentric coordinates of
a point if the vertices with nonzero numbers form a face. -/
theorem exists_realization_coe_eq {ι : Type*} [Fintype ι] {K : AbstractSimplicialComplex ι}
    {f : ι → ℝ} (h0 : ∀ a, 0 ≤ f a) (h1 : ∑ a, f a = 1)
    (hK : (Finsupp.equivFunOnFinite.symm f).support ∈ K) : ∃ x : K.Realization, ⇑x.1 = f := by
  classical
  refine ⟨⟨Finsupp.equivFunOnFinite.symm f, mem_realization_iff.2 ⟨_, hK, ?_⟩⟩, rfl⟩
  rw [Finset.coe_image]
  refine mem_standardSimplex_iff.2 ⟨h0, ?_, subset_rfl⟩
  rwa [Finsupp.sum_fintype _ _ fun _ => rfl]

/-- A point of the join of `n + 1` copies of `Fin p` as a point of the first factor. -/
def joinToConfigFactor (x : (joinCx p n).Realization) :
    configFactor (m := m) p (n + 1) 0 :=
  ⟨fun j w => p * joinToJ x j w, by
    have hx := joinToJ_mem_J x
    refine ⟨fun j w => mul_nonneg (Nat.cast_nonneg _) (hx.1 j w), fun j k hjk w => ?_, ?_,
      fun h => absurd rfl h⟩
    · rcases mul_eq_zero.1 (disjoint_supp_iff.1 (hx.2.2 j k hjk) w) with h | h <;> simp [h]
    · simp only [← Finset.mul_sum, hx.2.1, mul_one]⟩

theorem continuous_joinToConfigFactor :
    Continuous (joinToConfigFactor (p := p) (n := n) (m := m)) := by
  refine Continuous.subtype_mk (continuous_pi fun j => continuous_pi fun w => ?_) _
  exact continuous_const.mul
    ((continuous_apply w).comp ((continuous_apply j).comp continuous_joinToJ))

theorem bijective_joinToConfigFactor (hp : 0 < p) :
    Function.Bijective (joinToConfigFactor (p := p) (n := n) (m := m)) := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  constructor
  · intro x y h
    refine Subtype.ext (Finsupp.ext fun ⟨w, j⟩ => ?_)
    have h1 := congrFun (congrFun (congrArg Subtype.val h) j) w
    exact mul_left_cancel₀ hp' h1
  · intro x
    let g (a : Σ _ : Fin (n + 1), Fin p) : ℝ := (p : ℝ)⁻¹ * x.1 a.2 a.1
    have hsum : ∑ a, g a = 1 := by
      change ∑ a : (Σ _ : Fin (n + 1), Fin p), (p : ℝ)⁻¹ * x.1 a.2 a.1 = 1
      rw [← Finset.mul_sum, Fintype.sum_sigma, Finset.sum_comm, x.2.2.2.1, inv_mul_cancel₀ hp']
    obtain ⟨y, hy⟩ := exists_realization_coe_eq (K := joinCx p n) (f := g)
      (fun a => mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (x.2.1 _ _)) hsum <| by
        refine TauCeti.mem_indexedJoin_iff.2 ⟨?_, ?_⟩
        · by_contra! h0
          rw [Finsupp.support_eq_empty, Equiv.symm_apply_eq] at h0
          rw [h0] at hsum
          simp at hsum
        · rintro ⟨w, j⟩ hj ⟨w', k⟩ hk (rfl : w = w')
          have hj' : x.1 j w ≠ 0 := right_ne_zero_of_mul (Finsupp.mem_support_iff.1 hj)
          have hk' : x.1 k w ≠ 0 := right_ne_zero_of_mul (Finsupp.mem_support_iff.1 hk)
          by_contra hjk
          rcases x.2.2.1 j k (fun h => hjk (by rw [h])) w with h | h
          exacts [hj' h, hk' h]
    refine ⟨y, Subtype.ext (funext fun j => funext fun w => ?_)⟩
    change (p : ℝ) * (y.1 : _ → ℝ) ⟨w, j⟩ = _
    rw [hy, mul_inv_cancel_left₀ hp']

/-- The first factor, a copy of the deleted join, is `(n - 1)`-connected for vectors in
`ℝ^(n + 1)`. -/
theorem isConnBelow_configFactor_zero (hp : 0 < p) :
    IsConnBelow n (configFactor (m := m) p (n + 1) 0) := by
  have : CompactSpace (joinCx p n).Realization :=
    (joinCx p n).compactSpace_realization_of_finite_faces (Set.toFinite _)
  exact (IsConnBelow.homeomorph_iff (continuous_joinToConfigFactor.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (bijective_joinToConfigFactor hp))) n).1 (isConnBelow_joinCx hp)

/-- The join of the factors `configFactor p n i` for `i = 0, …, m` is
`((p - 1) (d + 1) - 1)`-connected if `(d + m + 1) (p - 1) < (m + 1) n`. -/
theorem isConnBelow_iteratedJoin_configFactor {d : ℕ} (hp : 0 < p)
    (hn : (d + (m + 1)) * (p - 1) < (m + 1) * n) :
    IsConnBelow ((p - 1) * (d + 1)) (IteratedJoin fun i : Fin (m + 1) => configFactor p n i) := by
  have hpn : p ≤ n := by
    have h : (m + 1) * (p - 1) < (m + 1) * n :=
      (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans_lt hn
    have := Nat.lt_of_mul_lt_mul_left h
    omega
  obtain ⟨n, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by omega⟩
  have h := isConnBelow_iteratedJoin (X := fun i : Fin (m + 1) => configFactor p (n + 1) i)
    (a := Fin.cons n fun _ => n + 1 - p) fun i => by
      refine Fin.cases ?_ (fun i => ?_) i
      · exact isConnBelow_configFactor_zero hp
      · exact isConnBelow_configFactor (Fin.succ_ne_zero i) hpn
  refine h.mono ?_
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hpn
  obtain rfl : n = q + s := by omega
  rw [show q + s + 1 - (q + 1) = s by omega, Nat.add_sub_cancel]
  rw [Nat.add_sub_cancel] at hn
  ring_nf at hn ⊢
  omega

end TopComb.ProductTverberg
