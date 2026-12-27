module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Data.Sym.Card
import TopComb.Convex.SteinitzInterior

/-!
# Finite subsets of `ℓ_p`

Every set of `n` points of `ℓ_p`, `1 ≤ p < ∞`, embeds isometrically in the space `ℓ_p^N` with
`N = n (n - 1) / 2`. For a function `x` on a finite set `V` consider the vector of the numbers
`|x(u) - x(v)|^p` over the pairs `{u, v}`. The sums of such vectors form a cone in a space of
dimension `N`, so by Carathéodory's theorem for cones `N` summands suffice. The sums of `N` summands
with a prescribed zero and prescribed bounds form a compact set, and this gives infinite sums.

## Main results

* `exists_sum_abs_sub_rpow_eq`: a finite sum `∑ |x_i(u) - x_i(v)|^p` can be written with `N`
  summands.
* `exists_sum_abs_sub_rpow_eq_of_hasSum`: the same for infinite sums.
* `exists_dist_eq_piLp`: `n` points of `ℓ_p` have a copy in `ℓ_p^N` with the same distances.

## References

* J. Matoušek, *Lectures on Discrete Geometry* (2002), Section 15.1 and Exercise 15.5.2.
-/

@[expose] public section

open Filter Module Topology
open scoped ENNReal

namespace TopComb.MetricEmbeddings

variable {V : Type*} [Fintype V] {p : ℝ}

/-- The unordered pairs of different elements of `V`. -/
abbrev OffDiag (V : Type*) : Type _ := {s : Sym2 V // ¬s.IsDiag}

/-- The vector of the numbers `|x(u) - x(v)|^p`. -/
private noncomputable def pairVec (p : ℝ) (x : V → ℝ) (s : OffDiag V) : ℝ :=
  Sym2.lift ⟨fun u v => |x u - x v| ^ p, fun u v => by simp only [abs_sub_comm]⟩ s.1

omit [Fintype V] in
private theorem pairVec_mk (x : V → ℝ) {u v : V} (h : ¬(s(u, v)).IsDiag) :
    pairVec p x ⟨s(u, v), h⟩ = |x u - x v| ^ p := rfl

omit [Fintype V] in
private theorem pairVec_smul (hp : 0 < p) {c : ℝ} (hc : 0 ≤ c) (x : V → ℝ) :
    pairVec p (c ^ p⁻¹ • x) = c • pairVec p x := by
  ext ⟨s, hs⟩
  induction s with | _ u v
  simp only [pairVec_mk, Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul]
  rw [Real.mul_rpow (abs_nonneg _) (abs_nonneg _), abs_of_nonneg (Real.rpow_nonneg hc _),
    Real.rpow_inv_rpow hc hp.ne']

/-- **Finite sums.** Every sum `∑ |x_i(u) - x_i(v)|^p` over finitely many functions `x_i` on a set
`V` with `n` elements can be written with `n (n - 1) / 2` functions, indexed by the pairs
(J. Matoušek, *Lectures on Discrete Geometry*, Exercise 15.5.2). -/
theorem exists_sum_abs_sub_rpow_eq [DecidableEq V] (hp : 0 < p) {ι : Type*} (s : Finset ι)
    (x : ι → V → ℝ) :
    ∃ y : OffDiag V → V → ℝ, ∀ u v,
      ∑ j, |y j u - y j v| ^ p = ∑ i ∈ s, |x i u - x i v| ^ p := by
  classical
  -- Carathéodory's theorem in the space of the functions on the pairs
  obtain ⟨G, hGs, hG, c, hc, hsum⟩ := exists_linearIndepOn_conic_combination
    (s.image fun i => pairVec p (x i))
    (fun w => ((s.filter fun i => pairVec p (x i) = w).card : ℝ)) fun _ _ => Nat.cast_nonneg _
  have hsum' : ∑ w ∈ G, c w • w = ∑ i ∈ s, pairVec p (x i) := by
    rw [hsum]
    have := Finset.sum_comp (s := s) (fun w : OffDiag V → ℝ => w) fun i => pairVec p (x i)
    rw [this]
    exact Finset.sum_congr rfl fun w _ => by rw [Nat.cast_smul_eq_nsmul]
  have hcard : Fintype.card G ≤ Fintype.card (OffDiag V) := by
    simpa using LinearIndependent.fintype_card_le_finrank hG
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  have hx : ∀ w : G, ∃ z : V → ℝ, pairVec p z = c w • (w : OffDiag V → ℝ) := fun w => by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (hGs w.2)
    exact ⟨_, by rw [pairVec_smul hp (hc w w.2).le (x i), hi]⟩
  choose z hz using hx
  refine ⟨Function.extend e z 0, fun u v => ?_⟩
  by_cases huv : u = v
  · simp [huv, Real.zero_rpow hp.ne']
  have h1 := congrFun hsum' ⟨s(u, v), by simpa using huv⟩
  simp only [Finset.sum_apply, pairVec_mk] at h1
  rw [← h1, ← Finset.sum_coe_sort G]
  refine (Fintype.sum_of_injective e e.injective _ _ (fun j hj => ?_) fun w => ?_).symm
  · rw [Function.extend_apply' _ _ _ (by simpa using hj)]
    simp [Real.zero_rpow hp.ne']
  · rw [e.injective.extend_apply, ← hz w, pairVec_mk]

/-- **Infinite sums.** Every convergent sum `∑ |x_i(u) - x_i(v)|^p` over a family of functions `x_i`
on a set `V` with `n` elements can be written with `n (n - 1) / 2` functions, indexed by the pairs
(J. Matoušek, *Lectures on Discrete Geometry*, Section 15.1). -/
theorem exists_sum_abs_sub_rpow_eq_of_hasSum [DecidableEq V] (hp : 0 < p) {ι : Type*}
    (x : ι → V → ℝ) {S : V → V → ℝ} (hS : ∀ u v, HasSum (fun i => |x i u - x i v| ^ p) (S u v)) :
    ∃ y : OffDiag V → V → ℝ, ∀ u v, ∑ j, |y j u - y j v| ^ p = S u v := by
  classical
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · exact ⟨fun _ _ => 0, fun u => isEmptyElim u⟩
  -- the compact set of the normalized families
  let B : ℝ := ∑ v, S v v₀ ^ p⁻¹
  have hS0 : ∀ u v, 0 ≤ S u v := fun u v =>
    (hS u v).nonneg fun i => Real.rpow_nonneg (abs_nonneg _) _
  let K : Set (OffDiag V → V → ℝ) := Set.pi Set.univ fun _ => Set.pi Set.univ fun _ =>
    Set.Icc (-B) B
  let Φ : (OffDiag V → V → ℝ) → V → V → ℝ := fun y u v => ∑ j, |y j u - y j v| ^ p
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hΦ : Continuous Φ := by
    refine continuous_pi fun u => continuous_pi fun v => continuous_finsetSum _ fun j _ => ?_
    exact Continuous.rpow_const (by fun_prop) fun _ => .inr hp.le
  have hclosed : IsClosed (Φ '' K) := (hK.image hΦ).isClosed
  have hlim : Tendsto (fun s : Finset ι => fun u v => ∑ i ∈ s, |x i u - x i v| ^ p) atTop
      (𝓝 S) := tendsto_pi_nhds.2 fun u => tendsto_pi_nhds.2 fun v => hS u v
  obtain ⟨y, -, hy⟩ : S ∈ Φ '' K := by
    refine hclosed.mem_of_tendsto hlim (Eventually.of_forall fun s => ?_)
    obtain ⟨y, hy⟩ := exists_sum_abs_sub_rpow_eq hp s x
    refine ⟨fun j v => y j v - y j v₀, ?_, ?_⟩
    · simp only [K, Set.mem_univ_pi]
      intro j v
      rw [Set.mem_Icc, ← abs_le]
      have h1 : |y j v - y j v₀| ^ p ≤ S v v₀ := by
        calc |y j v - y j v₀| ^ p ≤ ∑ j, |y j v - y j v₀| ^ p :=
              Finset.single_le_sum (f := fun j => |y j v - y j v₀| ^ p)
                (fun j _ => Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ j)
          _ = ∑ i ∈ s, |x i v - x i v₀| ^ p := hy v v₀
          _ ≤ S v v₀ := sum_le_hasSum s (fun i _ => Real.rpow_nonneg (abs_nonneg _) _) (hS v v₀)
      calc |y j v - y j v₀| ≤ S v v₀ ^ p⁻¹ :=
            (Real.le_rpow_inv_iff_of_pos (abs_nonneg _) (hS0 v v₀) hp).2 h1
        _ ≤ B := Finset.single_le_sum (f := fun v => S v v₀ ^ p⁻¹)
            (fun v _ => Real.rpow_nonneg (hS0 v v₀) _) (Finset.mem_univ v)
    · ext u v
      simp only [Φ, sub_sub_sub_cancel_right]
      exact hy u v
  exact ⟨y, fun u v => congrFun (congrFun hy u) v⟩

/-- **Finite subsets of `ℓ_p`.** For `1 ≤ p < ∞` every family of `n` points `f v` of `ℓ_p` has a
copy in `ℓ_p^N` with the same distances, where `N = n (n - 1) / 2`
(J. Matoušek, *Lectures on Discrete Geometry*, Section 15.1). -/
theorem exists_dist_eq_piLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {ι : Type*}
    (f : V → lp (fun _ : ι => ℝ) p) :
    ∃ g : V → PiLp p fun _ : Fin ((Fintype.card V).choose 2) => ℝ,
      ∀ u v, dist (g u) (g v) = dist (f u) (f v) := by
  classical
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  have hdist : ∀ u v, dist (f u) (f v) = (∑' i, |f u i - f v i| ^ p.toReal) ^ (1 / p.toReal) :=
    fun u v => by
      rw [dist_eq_norm, lp.norm_eq_tsum_rpow hp0]
      rfl
  have hsum : ∀ u v, HasSum (fun i => |f u i - f v i| ^ p.toReal)
      (∑' i, |f u i - f v i| ^ p.toReal) := fun u v => by
    have := (lp.memℓp (f u - f v)).summable hp0
    exact Summable.hasSum this
  obtain ⟨y, hy⟩ := exists_sum_abs_sub_rpow_eq_of_hasSum hp0 (fun i v => f v i) hsum
  have hcard : Fintype.card (OffDiag V) = (Fintype.card V).choose 2 := Sym2.card_subtype_not_diag
  let e : Fin ((Fintype.card V).choose 2) ≃ OffDiag V := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun v => WithLp.toLp p fun j => y (e j) v, fun u v => ?_⟩
  rw [PiLp.dist_eq_sum hp0, hdist, ← hy u v]
  congr 1
  exact e.sum_comp fun j => |y j u - y j v| ^ p.toReal

end TopComb.MetricEmbeddings
