module

public import TopComb.ColorfulIntersections.IteratedJoin
public import TopComb.ColorfulIntersections.TestMap
public import TopComb.Index.Use

/-!
# Colorful intersections and Tverberg partitions

`ColorfulIntersectionProperty.exists_hasTverbergPartition` is the main theorem of arXiv:2403.14909
(M. G. Dobbins, A. F. Holmsen, D. Lee, *Colorful intersections and Tverberg partitions*): let `k` be
a prime power, and let `C 0, …, C (m - 1)` be families of `n` convex sets in `ℝ^d` with the colorful
intersection property. If `n > (d / m + 1) (k - 1)`, one of the families has a Tverberg partition
into `k` parts. The case `m = 1` is Tverberg's theorem for convex sets.

The proof uses the configuration space method. If no family has such a partition, the test maps of
the families (`exists_testMap`) combine to an equivariant map from the join of `m` copies of the
deleted product of a simplex to the `k`-tuples of affine functions with sum `0`. By the colorful
intersection property the linear parts of these functions do not vanish simultaneously. The join is
`(m (n - k + 1) - 2)`-connected, so this contradicts Volovikov's theorem
(`exists_zero_of_connGE_of_map_W`).
-/

@[expose] public section

noncomputable section

open Function Set Module

namespace TopComb.ColorfulIntersections

/-- The theorem of Dobbins, Holmsen and Lee for families of finite sets in the coordinate space
`ℝ^d`. -/
private theorem exists_hasTverbergPartition_of_finite {d k m n : ℕ} (hk : IsPrimePow k)
    {P : Fin (m + 1) → Fin n → Set (Fin d → ℝ)} (hfin : ∀ i v, (P i v).Finite)
    (hP : ColorfulIntersectionProperty P) (hn : (d + (m + 1)) * (k - 1) < (m + 1) * n) :
    ∃ i, HasTverbergPartition (P i) k := by
  by_contra! hno
  have hk0 : 0 < k := hk.pos
  have hkn : k ≤ n := by
    have h : (m + 1) * (k - 1) < (m + 1) * n :=
      (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans_lt hn
    have := Nat.lt_of_mul_lt_mul_left h
    omega
  choose F hFc hF0 hFe hFpos using fun i => exists_testMap hk0 (hfin i) (hP.nonempty i) (hno i)
  let X : Fin (m + 1) → Type := fun _ => DeletedProduct.DP (Fin n) (Fin k)
  let G (z : IteratedJoin X) (j : Fin k) : (Fin d → ℝ) × ℝ :=
    ∑ i, z.weight i • F i (z.coord i) j
  have hGc : Continuous G := continuous_pi fun j => continuous_finsetSum _ fun i _ =>
    IteratedJoin.continuous_weight_smul (X := X) i ((continuous_apply j).comp (hFc i))
  have hG0 (z : IteratedJoin X) : ∑ j, G z j = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ => by rw [← Finset.smul_sum, hF0, smul_zero]
  have hGe (σ : Equiv.Perm (Fin k)) (z : IteratedJoin X) (j : Fin k) :
      G (σ • z) (σ j) = G z j := Finset.sum_congr rfl fun i _ => by
    rw [IteratedJoin.weight_smul_coord_smul σ z i fun x => F i x (σ j), hFe]
  have hGpos (z : IteratedJoin X) (j : Fin k) : ∃ y, 0 < affineEval y (G z j) := by
    choose ρ _ hρ using fun i => hFpos i (z.coord i)
    obtain ⟨y, hy⟩ := hP fun i => ρ i j
    refine ⟨y, ?_⟩
    have h (i) : 0 < affineEval y (F i (z.coord i) j) := hρ i j y (mem_iInter.1 hy i)
    obtain ⟨i, hi⟩ : ∃ i, z.weight i ≠ 0 := by
      by_contra! h0
      have := z.sum_weight
      rw [Finset.sum_eq_zero fun i _ => h0 i] at this
      exact zero_ne_one this
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
    exact Finset.sum_pos' (fun i _ => mul_nonneg (z.weight_nonneg i) (h i).le)
      ⟨i, Finset.mem_univ i, mul_pos (lt_of_le_of_ne (z.weight_nonneg i) hi.symm) (h i)⟩
  have hconn : ConnGE (IteratedJoin X) (((k : ℤ) - 1) * d - 1) := by
    have h1 : TopologicalSpace.IsConnBelow (n - k) (DeletedProduct.DP (Fin n) (Fin k)) := by
      have h := DeletedProduct.connGE_DP (V := Fin n) (C := Fin k) (by simpa using hkn)
      rw [Fintype.card_fin, Fintype.card_fin] at h
      exact h (n - k) (by omega)
    have h2 := isConnBelow_iteratedJoin (X := X) (a := fun _ => n - k) fun _ => h1
    rw [show ((k : ℤ) - 1) * d - 1 = (((k - 1) * d : ℕ) : ℤ) - 1 by
      push_cast [Nat.cast_sub hk0]; ring, connGE_sub_one_iff]
    refine h2.mono ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    obtain ⟨q, rfl⟩ : ∃ q, k = q + 1 := ⟨k - 1, by omega⟩
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hkn
    simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel] at hn ⊢
    ring_nf at hn ⊢
    omega
  obtain ⟨z, hz⟩ := exists_zero_of_connGE_of_map_W hk hconn (g := fun z j => (G z j).1)
    (continuous_pi fun j => continuous_fst.comp ((continuous_apply j).comp hGc))
    (fun z => by simpa [W, Prod.fst_sum] using congrArg Prod.fst (hG0 z))
    (fun σ z => funext fun j => by
      have h := hGe σ z (σ.symm j)
      rw [Equiv.apply_symm_apply] at h
      exact congrArg Prod.fst h)
  have hpos (j : Fin k) : 0 < (G z j).2 := by
    obtain ⟨y, hy⟩ := hGpos z j
    have h0 : (G z j).1 = 0 := congrFun hz j
    simpa [affineEval_apply, h0] using hy
  have hsum : ∑ j, (G z j).2 = 0 := by simpa [Prod.snd_sum] using congrArg Prod.snd (hG0 z)
  have : Nonempty (Fin k) := ⟨⟨0, hk0⟩⟩
  exact (Finset.sum_pos (fun j _ => hpos j) Finset.univ_nonempty).ne' hsum

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- **Colorful intersections and Tverberg partitions** (M. G. Dobbins, A. F. Holmsen, D. Lee;
Theorem 1.1 of arXiv:2403.14909). Let `k` be a prime power and let `C 0, …, C (m - 1)` be families
of `n` sets in a real vector space of dimension `d` with the colorful intersection property. If
`(d + m) (k - 1) < m n`, that is `n > (d / m + 1) (k - 1)`, one of the families has a Tverberg
partition into `k` parts.

In the paper the sets are convex and `m ≤ d`; the statement holds for arbitrary sets and all
`m`. -/
theorem ColorfulIntersectionProperty.exists_hasTverbergPartition {k m n : ℕ} (hk : IsPrimePow k)
    {C : Fin m → Fin n → Set E} (hC : ColorfulIntersectionProperty C)
    (hn : (finrank ℝ E + m) * (k - 1) < m * n) : ∃ i, HasTverbergPartition (C i) k := by
  obtain ⟨m, rfl⟩ : ∃ l, m = l + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by simp [h] at hn
  let e : E ≃ₗ[ℝ] (Fin (finrank ℝ E) → ℝ) := (finBasis ℝ E).equivFun
  choose p hp using hC
  obtain ⟨i, hi⟩ := exists_hasTverbergPartition_of_finite hk
    (P := fun i v => (fun a => e (p a)) '' {a | a i = v})
    (fun i v => (toFinite _).image _)
    (fun a => ⟨e (p a), mem_iInter.2 fun i => ⟨a, rfl, rfl⟩⟩) hn
  refine ⟨i, (hi.image e.symm.toLinearMap.toAffineMap).mono fun v => ?_⟩
  rintro _ ⟨_, ⟨a, rfl, rfl⟩, rfl⟩
  simpa using mem_iInter.1 (hp a) i

/-- Theorem 1.1 of arXiv:2403.14909 with the number of sets as in the paper: for `m ≥ 1` families
of `n > (d / m + 1) (k - 1)` sets with the colorful intersection property, where `k` is a prime
power, one of the families has a Tverberg partition into `k` parts. -/
theorem ColorfulIntersectionProperty.exists_hasTverbergPartition_of_div {k m n : ℕ}
    (hk : IsPrimePow k) (hm : 1 ≤ m) {C : Fin m → Fin n → Set E}
    (hC : ColorfulIntersectionProperty C)
    (hn : ((finrank ℝ E : ℝ) / m + 1) * (k - 1) < n) : ∃ i, HasTverbergPartition (C i) k := by
  refine hC.exists_hasTverbergPartition hk ?_
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h := mul_lt_mul_of_pos_left hn hm'
  rw [← mul_assoc, mul_add, mul_div_cancel₀ _ hm'.ne', mul_one] at h
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk.pos, Nat.cast_one]
  rw [← hk1] at h
  exact_mod_cast h

end TopComb.ColorfulIntersections
