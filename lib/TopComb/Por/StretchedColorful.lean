module

public import TopComb.Por.StretchedLeading
public import TopComb.Por.StretchedSeq

@[expose] public section

/-!
# Colorful partitions occur in the stretched moment curve

For every `r` and every subsequence of the stretched moment curve, a colorful coloring of
`(r - 1)(d + 1) + 1` points is a Tverberg partition (`occurs_stretchedPts_of_colorful`). This is
the direction of Pór's theorem (arXiv:1805.07197, Theorem 1.6) that `tverberg_of_ordQ` proves for
`q`-ordered sequences with `q > (r(d+1))!`. On the stretched moment curve the factor `q = 1`
suffices for every `r`: the lifted points are ordered (`ordered_su`), so the sorted bijection
`sortF c l` has the largest weight among the admissible bijections (`dom` with `q = 1`), the
weights are distinct (`eq_of_wt_eq`), and `sign_cramer` gives the sign of each Cramer coordinate.
-/

noncomputable section

open Finset Function Equiv Equiv.Perm

namespace TopComb

namespace StretchedTverberg

open OrdQTverberg

variable {r d : ℕ} {c : Pt r d → Fin r} {e : Pt r d → ℕ}

/-- The lifted stretched points are ordered: for `i < j` the ratio `u (t+1) / u t` grows. -/
theorem ordered_su (he : StrictMono e) (i j : Pt r d) (hij : i < j) (t : ℕ) :
    1 * (su d e i (t + 1) * su d e j t) < su d e j (t + 1) * su d e i t := by
  have hK : (d + 2) ^ e i < (d + 2) ^ e j := Nat.pow_lt_pow_right (by omega) (he hij)
  simp only [su, one_mul, ← pow_add]
  refine pow_lt_pow_right₀ (by norm_num) ?_
  nlinarith

/-- For a colorful coloring the sorted bijection has the largest weight. -/
theorem wt_lt_sortF (hr : 2 ≤ r) (hc : Colorful r d c) (he : StrictMono e) (l : Pt r d)
    {F : Cl r d → Rw r d} (hF : Bijective F) (hA : ∀ x, ent c (su d e) l (F x) x ≠ 0)
    (hne : F ≠ sortF c l) : wt e l F < wt e l (sortF c l) := by
  have hS : ∀ x, ent c (su d e) l (sortF c l x) x ≠ 0 := fun x =>
    (sortF_ent_pos (fun i t _ => su_pos i t) x).ne'
  have h := dom hr hc le_rfl (u := su d e) (fun i t _ => su_pos i t)
    (fun i j hij t _ => ordered_su he i j hij t) hF hne
  rw [one_mul, prod_eq_pow hA, prod_eq_pow hS, abs_of_pos (by positivity)] at h
  have hle : wt e l F ≤ wt e l (sortF c l) := (pow_le_pow_iff_right₀ (by norm_num)).1 h
  refine lt_of_le_of_ne hle fun h' => hne ?_
  exact eq_of_wt_eq he.injective hF (sortF_bij hr hc l) hA hS h'

/-- **Colorful colorings are Tverberg partitions** of every subsequence of the stretched moment
curve: positive weights with equal class sums of the lifted points. -/
theorem exists_pos_relation (hr : 2 ≤ r) (hc : Colorful r d c) (he : StrictMono e) :
    ∃ y : Pt r d → ℝ, (∀ i, 0 < y i) ∧ ∀ m m' : Fin r, ∀ t ≤ d,
      ∑ i with c i = m, y i * su d e i t = ∑ i with c i = m', y i * su d e i t := by
  obtain ⟨eqv⟩ : Nonempty (Cl r d ≃ Rw r d) := ⟨Fintype.equivOfCardEq (card_eq (by omega))⟩
  have hkey : ∀ l : Pt r d, 0 < ((sign (sigS eqv (sortF_bij hr hc l)) : ℤ) : ℝ) *
      (tvA c (su d e) eqv).cramer bvec (eqv (.inl l)) := fun l =>
    sign_cramer he.injective eqv l (sortF_bij hr hc l)
      (fun x => (sortF_ent_pos (fun i t _ => su_pos i t) x).ne')
      fun G hG hA hne => wt_lt_sortF hr hc he l hG hA hne
  refine ⟨fun i => ((sign (sigS eqv (sortF_bij hr hc 0)) : ℤ) : ℝ) *
    (tvA c (su d e) eqv).cramer bvec (eqv (.inl i)), fun i => ?_, fun m m' t ht => ?_⟩
  · have := hkey i
    rwa [sign_const hr hc eqv i] at this
  · simp only [mul_assoc, ← mul_sum]
    rw [row_sum eqv m (by omega), row_sum eqv m' (by omega)]

end StretchedTverberg

open StretchedTverberg

/-- On every subsequence `E` of `(r - 1)(d + 1) + 1` points of the stretched moment curve, the
convex hulls of the classes of a colorful coloring share a point. -/
theorem exists_mem_convexHull_of_colorful {r d N : ℕ} (hr : 1 ≤ r)
    (E : Fin ((r - 1) * (d + 1) + 1) ↪o Fin N) {c : Fin ((r - 1) * (d + 1) + 1) → Fin r}
    (hc : Colorful r d c) :
    ∃ p : Fin d → ℝ, ∀ j, p ∈ convexHull ℝ ((stretchedPts d N ∘ E) '' {k | c k = j}) := by
  rcases Nat.lt_or_ge r 2 with h1 | h2
  · obtain rfl : r = 1 := by omega
    exact ⟨stretchedPts d N (E 0), fun j => subset_convexHull ℝ _ ⟨0, Subsingleton.elim _ _, rfl⟩⟩
  set e : Fin ((r - 1) * (d + 1) + 1) → ℕ := fun i => E i with he
  have hmono : StrictMono e := fun i j h => E.strictMono h
  obtain ⟨y, hy, hrel⟩ := exists_pos_relation h2 hc hmono
  have hsu : ∀ i t, t ≤ d → su d e i t = lift (stretchedPts d N) (E i) t := fun i t ht => by
    rw [lift_stretchedPts d N (E i) ht]
    rfl
  set m0 : Fin r := c 0
  set W := ∑ i with c i = m0, y i with hW
  have hW0 : 0 < W := sum_pos (fun i _ => hy i) ⟨0, by simp [m0]⟩
  have hsum1 : ∀ m, ∑ i with c i = m, y i = W := fun m => by
    have := hrel m m0 0 (Nat.zero_le _)
    simpa [su] using this
  refine (exists_mem_convexHull_iff _ c).2 ⟨fun i => y i / W, fun i => (div_pos (hy i) hW0).le,
    fun m => ?_, fun m m' s => ?_⟩
  · rw [← sum_div, hsum1 m, div_self hW0.ne']
  · have h := hrel m m' ((s : ℕ) + 1) (by omega)
    have hx : ∀ i, (stretchedPts d N ∘ E) i s = su d e i ((s : ℕ) + 1) := fun i => by
      rw [hsu i _ (by omega), lift_succ]
      rfl
    simp only [hx, div_mul_eq_mul_div, ← sum_div]
    rw [h]

/-- **Colorful partitions occur in the stretched moment curve** (Pór's direction of
arXiv:1805.07197, Theorem 1.6, for every `r`): the first `(r - 1)(d + 1) + 1` points of
`stretchedPts d N` realize every colorful partition as a Tverberg partition. -/
theorem occurs_stretchedPts_of_colorful {r d N : ℕ} (hr : 1 ≤ r)
    (hN : (r - 1) * (d + 1) + 1 ≤ N) {c : Fin ((r - 1) * (d + 1) + 1) → Fin r}
    (hc : Colorful r d c) : Occurs c (stretchedPts d N) :=
  ⟨Fin.castLEOrderEmb hN, exists_mem_convexHull_of_colorful hr _ hc⟩

end TopComb
