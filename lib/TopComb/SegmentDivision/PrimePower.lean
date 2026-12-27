module

public import TopComb.SegmentDivision.ChessboardMap
public import TopComb.Combinatorics.Chessboard.Connectivity
public import TopComb.Index.GroupRelations

/-!
# Pseudo-equivariant maps of the simplex for prime powers

Let `n` be a prime power. A continuous self-map of the simplex with `n` vertices that is
pseudo-equivariant (`IsPseudoEquivariantOn`) takes the barycenter as a value: Theorem 4.1 of
S. Avvakumov, R. Karasev, *Envy-free division using mapping degree*, arXiv:1907.11183. In particular
this holds for maps that are equivariant on the boundary, the mapping form of Theorem 3.3.

* `exists_forall_apply_eq_of_isPseudoEquivariantOn`: a continuous pseudo-equivariant map from the
  simplex to `ℝ^n` has a value with equal coordinates;
* `exists_apply_eq_barycenter_of_isPseudoEquivariantOn`: Theorem 4.1;
* `exists_apply_eq_barycenter_of_isBoundaryEquivariantOn`: Theorem 3.3 for maps;
* `exists_apply_eq_barycenter_of_eq_prime_pow`: Theorem 4.1 for `n = p^k`, with `k = 0` allowed.

The proof in the paper counts partial mapping degrees. Here the statement is deduced from
Volovikov's theorem: the map induces a map from the chessboard complex with `2n - 1` rows and `n`
columns to `ℝ^n` that is equivariant for all permutations of the `n` columns
(`SegmentDivision/ChessboardMap.lean`). The complex is `(n - 2)`-connected (A. Björner, L. Lovász,
S. T. Vrećica, R. T. Živaljević). For a prime power `n` such a map has a value on the diagonal.

This chessboard complex, as a configuration space of divisions with an assignment of the parts, and
Volovikov's theorem are also used by G. Panina, R. Živaljević, *Envy-free division via configuration
spaces*, arXiv:2102.06886, Section 4, in their proof of the theorem on envy-free divisions. There
the argument is carried out with preferences; here it is carried out with maps.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.SegmentDivision

variable {n : ℕ}

/-- The chessboard complex with `2n - 1` rows and `n` columns is `(n - 2)`-connected. -/
theorem connGE_letterCx (hn : 1 ≤ n) :
    ConnGE (letterCx n (2 * n - 2)).Realization ((n : ℤ) - 2) := by
  refine (connGE_sigmaCx_zero n (2 * n - 2)).mono ?_
  have : min (2 * n - 2 + 1) (min n ((2 * n - 2 + 1 + n + 1) / 3)) = n := by omega
  rw [this]

/-- For a prime power `n`, every continuous map from the simplex with `n` vertices to `ℝ^n` that is
pseudo-equivariant has a value with equal coordinates. For self-maps of the simplex this is
Theorem 4.1 of arXiv:1907.11183. -/
theorem exists_forall_apply_eq_of_isPseudoEquivariantOn (hn : IsPrimePow n)
    {f : (Fin n → ℝ) → Fin n → ℝ} (hc : ContinuousOn f (simplex (Fin n)))
    (hf : IsPseudoEquivariantOn f (simplex (Fin n))) :
    ∃ x ∈ simplex (Fin n), ∀ i j, f x i = f x j := by
  by_contra! hne
  let g : (letterCx n (2 * n - 2)).Realization → Fin n → Fin 1 → ℝ :=
    fun x i _ => letterMap f x i - (n : ℝ)⁻¹ * ∑ j, letterMap f x j
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne_zero
  have hlc := continuous_letterMap (N := 2 * n - 2) hc hf
  have hg : Continuous g := by
    refine continuous_pi fun i => continuous_pi fun _ => ?_
    exact ((continuous_apply i).comp hlc).sub (continuous_const.mul
      (continuous_finsetSum _ fun j _ => (continuous_apply j).comp hlc))
  have hgW : ∀ x, g x ∈ Wne n 1 := by
    intro x
    refine ⟨?_, fun h0 => ?_⟩
    · show ∑ i, g x i = 0
      funext k
      simp only [g, Finset.sum_apply, Pi.zero_apply, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring
    · obtain ⟨y, hy, τ, hτ⟩ := exists_letterMap_eq f x
      have heq : ∀ i, letterMap f x i = (n : ℝ)⁻¹ * ∑ j, letterMap f x j := fun i =>
        sub_eq_zero.1 (congrFun (congrFun h0 i) 0)
      obtain ⟨i, j, hij⟩ := hne y hy
      have h := (heq (τ.symm i)).trans (heq (τ.symm j)).symm
      rw [hτ] at h
      exact hij (by simpa using h)
  refine not_connGE_of_map_Wne hn hg hgW (fun π x => ?_) ?_
  · funext i k
    simp only [g, letterMap_smul hf, tupAct_apply]
    congr 2
    exact Equiv.sum_comp π.symm (letterMap f x)
  · have := connGE_letterCx hn.one_lt.le
    convert this using 1
    push_cast
    ring

theorem eq_barycenter_of_forall_eq {y : Fin n → ℝ} (hy : ∑ i, y i = 1) (h : ∀ i j, y i = y j) :
    y = FairDivision.barycenter (Fin n) := by
  funext i
  have hs : (n : ℝ) * y i = 1 := by
    rw [← hy, Finset.sum_congr rfl fun j _ => h j i]
    simp
  simp only [FairDivision.barycenter, Fintype.card_fin]
  exact eq_inv_of_mul_eq_one_right hs

/-- **Theorem 4.1 of arXiv:1907.11183** (S. Avvakumov, R. Karasev). Let `n` be a prime power. Every
continuous self-map of the simplex with `n` vertices that is pseudo-equivariant takes the barycenter
as a value. -/
theorem exists_apply_eq_barycenter_of_isPseudoEquivariantOn (hn : IsPrimePow n)
    {f : (Fin n → ℝ) → Fin n → ℝ} (hc : ContinuousOn f (simplex (Fin n)))
    (hm : Set.MapsTo f (simplex (Fin n)) (simplex (Fin n)))
    (hf : IsPseudoEquivariantOn f (simplex (Fin n))) :
    ∃ x ∈ simplex (Fin n), f x = FairDivision.barycenter (Fin n) := by
  obtain ⟨x, hx, h⟩ := exists_forall_apply_eq_of_isPseudoEquivariantOn hn hc hf
  exact ⟨x, hx, eq_barycenter_of_forall_eq (hm hx).2 h⟩

/-- **Theorem 3.3 of arXiv:1907.11183**, in the form for maps. Let `n` be a prime power. Every
continuous self-map of the simplex with `n` vertices that is equivariant on the boundary takes the
barycenter as a value. -/
theorem exists_apply_eq_barycenter_of_isBoundaryEquivariantOn (hn : IsPrimePow n)
    {f : (Fin n → ℝ) → Fin n → ℝ} (hc : ContinuousOn f (simplex (Fin n)))
    (hm : Set.MapsTo f (simplex (Fin n)) (simplex (Fin n)))
    (hf : IsBoundaryEquivariantOn f (simplex (Fin n))) :
    ∃ x ∈ simplex (Fin n), f x = FairDivision.barycenter (Fin n) :=
  exists_apply_eq_barycenter_of_isPseudoEquivariantOn hn hc hm hf.isPseudoEquivariantOn

/-- Theorem 4.1 of arXiv:1907.11183 for `n = p^k` with a prime `p` and `k ≥ 0`. For `k = 0` the
simplex is a point. -/
theorem exists_apply_eq_barycenter_of_eq_prime_pow {p k : ℕ} (hp : p.Prime) (hn : n = p ^ k)
    {f : (Fin n → ℝ) → Fin n → ℝ} (hc : ContinuousOn f (simplex (Fin n)))
    (hm : Set.MapsTo f (simplex (Fin n)) (simplex (Fin n)))
    (hf : IsPseudoEquivariantOn f (simplex (Fin n))) :
    ∃ x ∈ simplex (Fin n), f x = FairDivision.barycenter (Fin n) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain rfl : n = 1 := by simpa using hn
    exact ⟨_, FairDivision.barycenter_mem, eq_barycenter_of_forall_eq
      (hm FairDivision.barycenter_mem).2 fun i j => by rw [Subsingleton.elim i j]⟩
  · exact exists_apply_eq_barycenter_of_isPseudoEquivariantOn
      (hn ▸ hp.isPrimePow.pow hk.ne') hc hm hf

end TopComb.SegmentDivision
