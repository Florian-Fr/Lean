module

public import TopComb.TolerantTverberg.TopNumber
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Partitions with tolerance for maps to the line

* `TopComb.TolerantTverberg.guarantees_line`: `r t + 2 r - 1` vertices suffice for tolerance `t` and
  continuous maps to `ℝ^1`.
* `TopComb.TolerantTverberg.topNumber_line_le`: `N_top(r, 1, t) ≤ r t + 2 r - 1`.

The vertices are sorted by their values, and the vertex of rank `i` gets the label `i mod r`. Among
the smallest ranks that remain in the parts after a deletion let `b` be the largest one. Each part
has a remaining rank `≤ b`, and also one `≥ b` (`exists_rank_ge`). By the intermediate value theorem
the value of the vertex of rank `b` lies in the image of the face spanned by each part.

Source: M. Kim, A. Lopez, J. Seo, P. Soberón, *Topological Tverberg theorems with tolerance*,
arXiv:2612.30206, Section 1, where the bound is derived from the affine case of W. Mulzer, Y. Stein.
-/

@[expose] public section

open Finset

namespace TopComb.TolerantTverberg

/-- Let at most `t` of the ranks `0, …, r t + 2 r - 2` be deleted. If all remaining ranks congruent
to `j₀` are at least `b`, then for every `j` a rank `≥ b` congruent to `j` remains. -/
private theorem exists_rank_ge {r t n b : ℕ} (hn : n = r * t + 2 * r - 1) {Y : Finset (Fin n)}
    (hY : #Y ≤ t) (j₀ j : Fin r) (hb : ∀ i ∉ Y, (i : ℕ) % r = j₀ → b ≤ i) :
    ∃ i ∉ Y, (i : ℕ) % r = j ∧ b ≤ i := by
  by_contra! hcon
  have hj₀ := j₀.2
  have hj := j.2
  -- the `k`-th deleted rank is `r k + j₀`, or the next one congruent to `j` if `r k + j₀ ≥ b`
  let m : Fin (t + 1) → ℕ := fun k =>
    if r * k + j₀ < b then r * k + j₀ else if j₀ ≤ j then r * k + j else r * k + r + j
  have hk : ∀ k : Fin (t + 1), r * k ≤ r * t := fun k => Nat.mul_le_mul_left r (by omega)
  have hm : ∀ k, m k < n := by
    intro k
    have := hk k
    simp only [m, Fin.le_def]
    split_ifs <;> omega
  have hmod : ∀ (k : ℕ) (i : Fin r), (r * k + i) % r = i := fun k i => by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
  have hmod' : ∀ (k : ℕ) (i : Fin r), (r * k + r + i) % r = i := fun k i => by
    rw [← Nat.mul_succ, hmod]
  have hmY : ∀ k, (⟨m k, hm k⟩ : Fin n) ∈ Y := by
    intro k
    by_contra hkY
    by_cases h : r * k + j₀ < b
    · have h1 := hb _ hkY (by simp only [m, ite_eq_left h]; exact hmod _ _)
      simp only [m, ite_eq_left h] at h1
      omega
    · by_cases h' : j₀ ≤ j
      · have h1 := hcon _ hkY (by simp only [m, ite_eq_right h, ite_eq_left h']; exact hmod _ _)
        simp only [m, ite_eq_right h, ite_eq_left h'] at h1
        rw [Fin.le_def] at h'
        omega
      · have h1 := hcon _ hkY (by simp only [m, ite_eq_right h, ite_eq_right h']; exact hmod' _ _)
        simp only [m, ite_eq_right h, ite_eq_right h'] at h1
        omega
  have hinj : StrictMono m := by
    intro k k' hkk
    have h1 : r * (k + 1) ≤ r * k' := Nat.mul_le_mul_left r hkk
    rw [Nat.mul_succ] at h1
    simp only [m, Fin.le_def]
    split_ifs <;> omega
  have := card_le_card_of_injOn (s := univ) (t := Y) (fun k => (⟨m k, hm k⟩ : Fin n))
    (fun k _ => hmY k) fun k _ k' _ h => hinj.injective (congrArg Fin.val h)
  simp only [card_univ, Fintype.card_fin] at this
  omega

/-- **Maps to the line:** for every continuous map from the simplex with `r t + 2 r - 1` vertices to
`ℝ^1` there is a Tverberg `r`-partition with tolerance `t`. -/
theorem guarantees_line {r : ℕ} (hr : 1 ≤ r) (t : ℕ) : Guarantees r 1 t (r * t + 2 * r - 1) := by
  classical
  generalize hn : r * t + 2 * r - 1 = n
  intro f hf
  let g : Fin n → ℝ := fun v => f (Pi.single v 1) 0
  let σ : Equiv.Perm (Fin n) := Tuple.sort g
  have hσ : Monotone (g ∘ σ) := Tuple.monotone_sort g
  refine ⟨fun v => ⟨(σ.symm v : ℕ) % r, Nat.mod_lt _ hr⟩, fun Y hY => ?_⟩
  let Z : Finset (Fin n) := Y.map σ.symm.toEmbedding
  have hZ : ∀ i, i ∈ Z ↔ σ i ∈ Y := fun i => by simp [Z]
  have hZt : #Z ≤ t := by simpa [Z] using hY
  let S : Fin r → Finset (Fin n) := fun j => {i | i ∉ Z ∧ (i : ℕ) % r = j}
  have hS : ∀ j, (S j).Nonempty := fun j => by
    obtain ⟨i, hi, hi', -⟩ := exists_rank_ge (b := 0) hn.symm hZt j j fun _ _ _ => Nat.zero_le _
    exact ⟨i, by simp [S, hi, hi']⟩
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  obtain ⟨j₀, hj₀⟩ := Finite.exists_max fun j => (S j).min' (hS j)
  let b := (S j₀).min' (hS j₀)
  refine ⟨fun _ => g (σ b), Set.mem_iInter.2 fun j => ?_⟩
  obtain ⟨i, hi, hij, hbi⟩ := exists_rank_ge (b := b) hn.symm hZt j₀ j fun i hi hi' =>
    (S j₀).min'_le i (by simp [S, hi, hi'])
  have hmem : ∀ i ∈ S j, (Pi.single (σ i) 1 : Fin n → ℝ) ∈
      face {v | (⟨(σ.symm v : ℕ) % r, Nat.mod_lt _ hr⟩ : Fin r) = j ∧ v ∉ Y} := fun i hi => by
    refine single_mem_face ?_
    simpa [S, hZ, Fin.ext_iff, and_comm] using hi
  have hcont : ContinuousOn (fun x => f x 0)
      (face {v | (⟨(σ.symm v : ℕ) % r, Nat.mod_lt _ hr⟩ : Fin r) = j ∧ v ∉ Y}) :=
    (continuous_apply 0).comp_continuousOn (hf.mono (face_subset_simplex _))
  obtain ⟨x, hx, hxb⟩ := (convex_face _).isPreconnected.intermediate_value
    (hmem _ ((S j).min'_mem (hS j))) (hmem i (by simp [S, hi, hij])) hcont
    (show g (σ b) ∈ Set.Icc _ _ from ⟨hσ (hj₀ j), hσ hbi⟩)
  exact ⟨x, hx, funext fun k => by rw [Subsingleton.elim k 0]; exact hxb⟩

/-- **The bound for `d = 1`:** `N_top(r, 1, t) ≤ r t + 2 r - 1` for all `r` and `t`
(arXiv:2612.30206, Section 1). -/
theorem topNumber_line_le (r t : ℕ) : topNumber r 1 t ≤ r * t + 2 * r - 1 := by
  rcases r.eq_zero_or_pos with rfl | hr
  · have : Guarantees 0 1 t 0 := fun f _ => ⟨Fin.elim0, fun Y _ => by simp⟩
    exact this.topNumber_le.trans (Nat.zero_le _)
  · exact (guarantees_line hr t).topNumber_le

end TopComb.TolerantTverberg
