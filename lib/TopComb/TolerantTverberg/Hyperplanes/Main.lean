module

public import TopComb.TolerantTverberg.Hyperplanes.Map

/-!
# Partitions of hyperplanes with tolerance

`N_hyp(t, d, r)` (`hypNumber r d t`) is the least `n` such that every family of `n` hyperplanes in
`ℝ^d` has a partition into `r` parts whose regression hulls have a common point after the deletion
of any `t` hyperplanes.

* `TopComb.TolerantTverberg.Guarantees.exists_partition_hyperplanes`: `n` vertices that suffice for
  continuous maps suffice for hyperplanes.
* `TopComb.TolerantTverberg.hypNumber_le_topNumber`: `N_hyp(t, d, r) ≤ N_top(r, d, t)`.
* `TopComb.TolerantTverberg.exists_partition_hyperplanes_of_le`: more hyperplanes also suffice.
* `TopComb.TolerantTverberg.exists_partition_hyperplanes_iff`: for `r ≥ 1`, a family of `n`
  hyperplanes always has such a partition exactly if `n ≥ N_hyp(t, d, r)`.
* `TopComb.TolerantTverberg.mul_le_hypNumber`: `r (t + 1) ≤ N_hyp(t, d, r)` for `d ≥ 1`.

Source: M. Kim, A. Lopez, J. Seo, P. Soberón, *Topological Tverberg theorems with tolerance*,
arXiv:2612.30206, Corollary 1.4.
-/

@[expose] public section

open Finset

namespace TopComb.TolerantTverberg

variable {r d t n : ℕ}

/-- If `n` vertices suffice for continuous maps, then every family of `n` hyperplanes in `ℝ^d` has
a partition into `r` parts whose regression hulls have a common point after the deletion of any `t`
hyperplanes. -/
theorem Guarantees.exists_partition_hyperplanes (h : Guarantees r d t n) (a : Fin n → Fin d → ℝ)
    (b : Fin n → ℝ) : ∃ c : Fin n → Fin r, ∀ Y : Finset (Fin n), #Y ≤ t →
      (⋂ j, regressionHull a b {i | c i = j ∧ i ∉ Y}).Nonempty := by
  obtain ⟨f, hf, hfY⟩ := exists_continuous_forall_image_face_subset_regressionHull a b
  obtain ⟨c, hc⟩ := h f hf.continuousOn
  exact ⟨c, fun Y hY => (hc Y hY).mono (Set.iInter_mono fun j => hfY _)⟩

/-- **Corollary 1.4 of arXiv:2612.30206, first statement:** `N_hyp(t, d, r) ≤ N_top(r, d, t)`. -/
theorem hypNumber_le_topNumber (r d t : ℕ) : hypNumber r d t ≤ topNumber r d t :=
  Nat.sInf_le fun a b _ => (guarantees_topNumber r d t).exists_partition_hyperplanes a b

/-- **More hyperplanes also suffice:** the additional ones can be put into any part. -/
theorem exists_partition_hyperplanes_of_le {m : ℕ} (hr : 1 ≤ r) (hmn : m ≤ n)
    (h : ∀ (a : Fin m → Fin d → ℝ) (b : Fin m → ℝ), (∀ i, a i ≠ 0) → ∃ c : Fin m → Fin r,
      ∀ Y : Finset (Fin m), #Y ≤ t →
        (⋂ j, regressionHull a b {i | c i = j ∧ i ∉ Y}).Nonempty)
    (a : Fin n → Fin d → ℝ) (b : Fin n → ℝ) (ha : ∀ i, a i ≠ 0) : ∃ c : Fin n → Fin r,
      ∀ Y : Finset (Fin n), #Y ≤ t →
        (⋂ j, regressionHull a b {i | c i = j ∧ i ∉ Y}).Nonempty := by
  classical
  let e : Fin m ↪ Fin n := (Fin.castLEEmb hmn)
  obtain ⟨c, hc⟩ := h (a ∘ e) (b ∘ e) fun i => ha _
  refine ⟨Function.extend e c fun _ => ⟨0, hr⟩, fun Y hY => ?_⟩
  obtain ⟨p, hp⟩ := hc (univ.filter fun i => e i ∈ Y)
    ((card_le_card_of_injOn e (by simp [Set.MapsTo]) e.injective.injOn).trans hY)
  refine ⟨p, Set.mem_iInter.2 fun j v hv => ?_⟩
  obtain ⟨i, ⟨hi, hi'⟩, h⟩ := Set.mem_iInter.1 hp j v hv
  exact ⟨e i, ⟨by rwa [e.injective.extend_apply], by simpa using hi'⟩, h⟩

/-- **The minimum is attained:** for `r ≥ 1` every family of `n` hyperplanes has a partition with
tolerance `t` exactly if `n ≥ N_hyp(t, d, r)`. -/
theorem exists_partition_hyperplanes_iff (hr : 1 ≤ r) :
    (∀ (a : Fin n → Fin d → ℝ) (b : Fin n → ℝ), (∀ i, a i ≠ 0) → ∃ c : Fin n → Fin r,
      ∀ Y : Finset (Fin n), #Y ≤ t →
        (⋂ j, regressionHull a b {i | c i = j ∧ i ∉ Y}).Nonempty) ↔ hypNumber r d t ≤ n := by
  refine ⟨fun h => Nat.sInf_le h, fun hn => exists_partition_hyperplanes_of_le hr hn ?_⟩
  exact Nat.sInf_mem (s := {n | ∀ (a : Fin n → Fin d → ℝ) (b : Fin n → ℝ),
    (∀ i, a i ≠ 0) → ∃ c : Fin n → Fin r, ∀ Y : Finset (Fin n), #Y ≤ t →
      (⋂ j, regressionHull a b {i | c i = j ∧ i ∉ Y}).Nonempty})
    ⟨_, fun a b _ => (guarantees_topNumber r d t).exists_partition_hyperplanes a b⟩

/-- **`r (t + 1) ≤ N_hyp(t, d, r)` for `d ≥ 1`**, since the regression hull of the empty family is
empty. -/
theorem mul_le_hypNumber (hd : 1 ≤ d) (r t : ℕ) : r * (t + 1) ≤ hypNumber r d t := by
  rcases r.eq_zero_or_pos with rfl | hr
  · simp
  obtain ⟨c, hc⟩ := (exists_partition_hyperplanes_iff (r := r) (d := d) (t := t) hr).2 le_rfl
    (fun _ => Pi.single ⟨0, hd⟩ 1) (fun _ => 0) (by simp)
  have hj : ∀ j : Fin r, t + 1 ≤ #{i | c i = j} := by
    intro j
    by_contra hcon
    obtain ⟨p, hp⟩ := hc {i | c i = j} (by omega)
    have h1 := Set.mem_iInter.1 hp j
    have h2 : {i | c i = j ∧ i ∉ ({i | c i = j} : Finset _)} = ∅ := by ext; simp
    rw [h2, regressionHull_empty hd] at h1
    exact h1
  calc r * (t + 1) = ∑ _j : Fin r, (t + 1) := by simp
    _ ≤ ∑ j : Fin r, #{i | c i = j} := sum_le_sum fun j _ => hj j
    _ = Fintype.card (Fin (hypNumber r d t)) := (card_eq_sum_card_fiberwise (by simp)).symm
    _ = hypNumber r d t := Fintype.card_fin _

end TopComb.TolerantTverberg
