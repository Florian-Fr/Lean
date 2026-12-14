module

public import TopComb.Tverberg.Constraints.Projection
public import TopComb.Basic.Action
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Sarkaria's configuration

A configuration of points that shows the bound in the generalized van Kampen–Flores theorem
with `j`-wise disjoint faces to be necessary (Sarkaria; arXiv:1401.0690, before Theorem 6.3) and
the bound `(r-1)(d+2)+1` for faces of dimension less than `d` to be optimal (arXiv:2612.02152,
before Problem 9.3; arXiv:1702.05466, after the proof of Theorem 2.5).

Let `m = ⌊(r-1)/(j-1)⌋` and `N + 1 ≤ m(d+2)`. Place at most `m` of the `N + 1` points at each of
the `d + 2` locations `e₀ = 0, e₁, …, e_d` (the vertices of a `d`-simplex) and its barycenter `b`.
Then no `r` nonempty, `j`-wise disjoint sets of at most `k + 1 ≤ d` points have intersecting
convex hulls (`exists_sarkaria_config`).

Proof. A location carries at most `m` points, each in at most `j - 1` of the sets, so at most
`m(j-1) ≤ r - 1` sets use it (`exists_avoid`). Suppose `y` lies in all hulls. Some set avoids `b`,
and it uses at most `k + 1 ≤ d` of the `d + 1` vertices, so some barycentric coordinate `β_t(y)`
vanishes. For every set, `β_t(y)` is a nonnegative combination in which `b` enters with weight
`1/(d+1)`, so no set puts weight on `b`. Then any `t'` with `β_{t'}(y) > 0` is a location used by
all `r` sets, a contradiction.
-/

noncomputable section

open Finset

namespace TopComb

namespace Sarkaria

variable {d : ℕ}

/-- The barycentric coordinates with respect to the simplex with vertices `0, e₁, …, e_d`:
`β₀(y) = 1 - ∑ yₛ` and `β_{s+1}(y) = yₛ`. -/
def bary (t : Fin (d + 1)) (y : Fin d → ℝ) : ℝ :=
  Fin.cases (1 - ∑ s, y s) (fun s => y s) t

/-- The `d + 2` locations: the vertices `e₀ = 0, e₁, …, e_d` and the barycenter `b`
(location `d + 1`). -/
def loc (ℓ : Fin (d + 2)) : Fin d → ℝ := fun s =>
  if (ℓ : ℕ) = d + 1 then ((d : ℝ) + 1)⁻¹ else if (ℓ : ℕ) = s + 1 then 1 else 0

theorem sum_bary (y : Fin d → ℝ) : ∑ t, bary t y = 1 := by
  simp [bary, Fin.sum_univ_succ]

/-- Barycentric coordinates are affine. -/
theorem bary_sum {ι : Type*} [Fintype ι] (t : Fin (d + 1)) (x : ι → ℝ) (h1 : ∑ v, x v = 1)
    (p : ι → Fin d → ℝ) : bary t (∑ v, x v • p v) = ∑ v, x v * bary t (p v) := by
  cases t using Fin.cases with
  | zero =>
    simp only [bary, Fin.cases_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
      mul_one, Finset.sum_sub_distrib, h1, Finset.mul_sum]
    rw [Finset.sum_comm]
  | succ s =>
    simp [bary, Finset.sum_apply]

theorem bary_loc_last (t : Fin (d + 1)) : bary t (loc (Fin.last (d + 1))) = ((d : ℝ) + 1)⁻¹ := by
  cases t using Fin.cases with
  | zero =>
    simp only [bary, loc, Fin.val_last, ite_true, Fin.cases_zero, Finset.sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  | succ s => simp [bary, loc]

theorem bary_loc_castSucc (t u : Fin (d + 1)) :
    bary t (loc u.castSucc) = if u = t then 1 else 0 := by
  cases t using Fin.cases with
  | zero =>
    cases u using Fin.cases with
    | zero => simp [bary, loc]
    | succ s =>
      simp only [bary, loc, Fin.cases_zero, Fin.succ_ne_zero]
      have : (s : ℕ) ≠ d := by omega
      simp [this, Fin.val_inj]
  | succ s =>
    cases u using Fin.cases with
    | zero => simp [bary, loc, (Fin.succ_ne_zero s).symm]
    | succ s' =>
      have : (s' : ℕ) ≠ d := by omega
      simp [bary, loc, this, Fin.val_inj, Fin.succ_inj]

theorem bary_loc_nonneg (t : Fin (d + 1)) (ℓ : Fin (d + 2)) : 0 ≤ bary t (loc ℓ) := by
  cases ℓ using Fin.lastCases with
  | last => rw [bary_loc_last]; positivity
  | cast u => rw [bary_loc_castSucc]; split_ifs <;> norm_num

/-- `bary t (loc ℓ) ≠ 0` only at the barycenter and at the vertex `t`. -/
theorem eq_of_bary_loc_ne_zero {t : Fin (d + 1)} {ℓ : Fin (d + 2)} (h : bary t (loc ℓ) ≠ 0) :
    ℓ = Fin.last (d + 1) ∨ ℓ = t.castSucc := by
  cases ℓ using Fin.lastCases with
  | last => exact Or.inl rfl
  | cast u =>
    rw [bary_loc_castSucc] at h
    split_ifs at h with hu
    · exact Or.inr (by rw [hu])
    · exact absurd rfl h

end Sarkaria

open Sarkaria

/-- If every vertex lies in fewer than `j` of the sets `σ i` and at most `m` vertices have the
label `ℓ`, with `m(j-1) < r`, then some set has no vertex labelled `ℓ`. -/
theorem exists_avoid {r N j m L : ℕ} {σ : Fin r → Finset (Fin (N + 1))} (hσ : JWise j σ)
    (lab : Fin (N + 1) → Fin L) (hfib : ∀ ℓ, #{v | lab v = ℓ} ≤ m) (hm : m * (j - 1) < r)
    (ℓ : Fin L) : ∃ i, ∀ v ∈ σ i, lab v ≠ ℓ := by
  classical
  by_contra hcon
  push Not at hcon
  choose g hgσ hgl using hcon
  have hle : #(univ : Finset (Fin r)) ≤ (j - 1) * #({v | lab v = ℓ} : Finset (Fin (N + 1))) := by
    refine card_le_mul_card_image_of_maps_to (f := g) (fun i _ => by simp [hgl i]) _ ?_
    intro v _
    by_contra hlt
    push Not at hlt
    have h := hσ {i | g i = v} (by omega)
    have hv : v ∈ ⋂ i ∈ ({i | g i = v} : Finset (Fin r)), (σ i : Set (Fin (N + 1))) := by
      simp only [Set.mem_iInter, mem_filter, mem_univ, true_and]
      rintro i rfl
      exact hgσ i
    rw [h] at hv
    exact hv
  simp only [card_univ, Fintype.card_fin] at hle
  have := Nat.mul_le_mul_left (j - 1) (hfib ℓ)
  nlinarith

/-- **Sarkaria's configuration** (arXiv:1401.0690, before Theorem 6.3; arXiv:2612.02152, before
Problem 9.3): for `2 ≤ j`, `k < d`, `m = ⌊(r-1)/(j-1)⌋` and `N + 1 ≤ m(d+2)`, there are points
`p₀, …, p_N ∈ ℝ^d` such that no `r` nonempty, `j`-wise disjoint faces of `Δ_N` with at most
`k + 1` vertices each have intersecting images under the affine map with vertex images `p`. -/
theorem exists_sarkaria_config {r d N j k : ℕ} (hj : 2 ≤ j) (hk : k < d)
    (hN : N + 1 ≤ (r - 1) / (j - 1) * (d + 2)) :
    ∃ p : Fin (N + 1) → Fin d → ℝ, ∀ σ : Fin r → Finset (Fin (N + 1)),
      (∀ i, (σ i).Nonempty) → JWise j σ → (∀ i, #(σ i) ≤ k + 1) →
        ¬ ImagesMeet (affMap p) σ := by
  classical
  set m := (r - 1) / (j - 1) with hm
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hN; omega
    · exact h
  have hmr : m * (j - 1) < r := by
    have h1 : m * (j - 1) ≤ r - 1 := Nat.div_mul_le_self (r - 1) (j - 1)
    have h2 : 0 < m * (j - 1) := Nat.mul_pos hm0 (by omega)
    omega
  -- The label of a vertex: `v ↦ ⌊v/m⌋ ∈ Fin (d + 2)`.
  let lab : Fin (N + 1) → Fin (d + 2) := fun v =>
    ⟨(v : ℕ) / m, by
      rw [Nat.div_lt_iff_lt_mul hm0]
      have := v.isLt
      nlinarith⟩
  have hfib : ∀ ℓ, #({v | lab v = ℓ} : Finset (Fin (N + 1))) ≤ m := by
    intro ℓ
    calc #({v | lab v = ℓ} : Finset (Fin (N + 1)))
        ≤ #(range m) := by
          refine card_le_card_of_injOn (fun v => (v : ℕ) % m) (fun v _ => ?_) ?_
          · simp [Nat.mod_lt _ hm0]
          · intro v hv w hw hvw
            simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, lab, Fin.ext_iff] at hv hw
            have h1 := Nat.div_add_mod (v : ℕ) m
            have h2 := Nat.div_add_mod (w : ℕ) m
            simp only at hvw
            apply Fin.ext
            rw [← h1, ← h2, hv, hw, hvw]
      _ = m := card_range m
  refine ⟨fun v => loc (lab v), fun σ hne hσ hcard ⟨y, hy⟩ => ?_⟩
  choose x hxf hxy using hy
  have hx0 : ∀ i v, 0 ≤ x i v := fun i v => (hxf i).1.1 v
  have hx1 : ∀ i, ∑ v, x i v = 1 := fun i => (hxf i).1.2
  have hxs : ∀ i v, x i v ≠ 0 → v ∈ σ i := fun i v h => (hxf i).2 (mem_supp.2 h)
  -- `β_t(y)` as a nonnegative combination, for every face.
  have hb : ∀ i t, bary t y = ∑ v, x i v * bary t (loc (lab v)) := by
    intro i t
    rw [← hxy i]
    exact bary_sum t (x i) (hx1 i) _
  -- Some face avoids the barycenter.
  obtain ⟨i₀, hi₀⟩ := exists_avoid hσ lab hfib hmr (Fin.last (d + 1))
  -- It misses some vertex `t₀`.
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : Fin (d + 1), ∀ v ∈ σ i₀, lab v ≠ t₀.castSucc := by
    by_contra hcon
    push Not at hcon
    choose w hwσ hwl using hcon
    have hinj : Function.Injective w := fun a b hab => by
      have := hwl a
      rw [hab, hwl b] at this
      exact (Fin.castSucc_injective _ this).symm
    have := card_le_card_of_injOn w (s := univ) (t := σ i₀) (fun a _ => hwσ a)
      hinj.injOn
    simp only [card_univ, Fintype.card_fin] at this
    have := hcard i₀
    omega
  have hy0 : bary t₀ y = 0 := by
    rw [hb i₀ t₀]
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases hv : x i₀ v = 0
    · simp [hv]
    · have hvσ := hxs i₀ v hv
      have : bary t₀ (loc (lab v)) = 0 := by
        by_contra h
        rcases eq_of_bary_loc_ne_zero h with h' | h'
        · exact hi₀ v hvσ h'
        · exact ht₀ v hvσ h'
      simp [this]
  -- No face puts weight on the barycenter.
  have hlast : ∀ i v, lab v = Fin.last (d + 1) → x i v = 0 := by
    intro i v hv
    have hsum := hb i t₀
    rw [hy0, eq_comm, Finset.sum_eq_zero_iff_of_nonneg
      (fun v _ => mul_nonneg (hx0 i v) (bary_loc_nonneg _ _))] at hsum
    have := hsum v (mem_univ _)
    rw [hv, bary_loc_last] at this
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h (by positivity)
  -- A coordinate `β_{t₁}(y) ≠ 0` gives a vertex used by all faces.
  obtain ⟨t₁, ht₁⟩ : ∃ t₁ : Fin (d + 1), bary t₁ y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have := sum_bary y
    simp [hcon] at this
  obtain ⟨i₁, hi₁⟩ := exists_avoid hσ lab hfib hmr t₁.castSucc
  rw [hb i₁ t₁] at ht₁
  obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht₁
  have hxv : x i₁ v ≠ 0 := left_ne_zero_of_mul hv
  rcases eq_of_bary_loc_ne_zero (right_ne_zero_of_mul hv) with h | h
  · exact hxv (hlast i₁ v h)
  · exact hi₁ v (hxs i₁ v hxv) h

/-- Pairwise disjoint faces are `2`-wise disjoint. -/
theorem jWise_two_of_disjoint {r N : ℕ} {σ : Fin r → Finset (Fin (N + 1))}
    (h : ∀ i j, i ≠ j → Disjoint (σ i) (σ j)) : JWise 2 σ := by
  intro J hJ
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < #J)
  refine Set.eq_empty_iff_forall_notMem.2 fun v hv => ?_
  simp only [Set.mem_iInter] at hv
  exact Finset.disjoint_left.1 (h a b hab) (hv a ha) (hv b hb)

/-- **Sarkaria's configuration for pairwise disjoint faces** (`j = 2`): for `k < d` and
`N + 1 ≤ (r-1)(d+2)` there are points `p₀, …, p_N ∈ ℝ^d` such that no `r` nonempty, pairwise
disjoint faces of `Δ_N` with at most `k + 1` vertices each have intersecting images under the
affine map with vertex images `p`. -/
theorem exists_sarkaria_config_two {r d N k : ℕ} (hk : k < d) (hN : N + 1 ≤ (r - 1) * (d + 2)) :
    ∃ p : Fin (N + 1) → Fin d → ℝ, ∀ σ : Fin r → Finset (Fin (N + 1)),
      (∀ i, (σ i).Nonempty) → (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) →
        (∀ i, #(σ i) ≤ k + 1) → ¬ ImagesMeet (affMap p) σ := by
  obtain ⟨p, hp⟩ := exists_sarkaria_config (r := r) (j := 2) le_rfl hk (by simpa using hN)
  exact ⟨p, fun σ hne hd hc => hp σ hne (jWise_two_of_disjoint hd) hc⟩

end TopComb

end
