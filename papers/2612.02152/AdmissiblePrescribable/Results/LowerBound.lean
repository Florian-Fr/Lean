module

public import TopComb.Prescribable.Inputs
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TopComb.LinAlg.PerlesSigron

@[expose] public section

/-!
# A lower bound for prescribable tuples ([paper, Thm. 4.1])

If `dd` is topologically prescribable for `r` and `d`, then `dᵢ ≥ (r-1)(d-1)/r` for all `i`.

Proof (as in the paper): let `d₁ = min dᵢ` and let `g : Δ_N → ℝ^{d-1}` be affine with vertex images
in strong general position (`PerlesSigronStatement`; proved: `exists_strongGenPos`). The map
`f(x) = (g(x), dist(x, sk_{d₁} Δ_N))` is continuous. Disjoint faces `σᵢ` with a common image point
`y = f(xᵢ)` have `xᵢ ∈ sk_{d₁}` because the face of smallest dimension lies there and the last
coordinate is constant. So the supports of the `xᵢ` are `r` pairwise disjoint sets of at most
`d₁ + 1` vertices whose affine hulls under `g` meet, and strong general position gives
`r(d - 1 - d₁) ≤ d - 1`.

The formal proof runs this argument with `d₁` replaced by the given entry `dᵢ`: the point on `σᵢ`
still lies in `sk_{dᵢ} Δ_N`, so the same reasoning gives `r(d - 1 - dᵢ) ≤ d - 1` directly, and
no minimal entry has to be chosen. The skeleton is taken inside the nonnegative orthant,
`{z ≥ 0 | |supp z| ≤ dᵢ + 1}`, which is closed by `isClosed_nonneg_card_supp_le`.
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable
open TopComb

variable {r d : ℕ}

/-- For `x ∈ Δ_N`, the point `affMap p x` is a convex (in particular affine) combination of the
vertex images `p v` over the support of `x`, so it lies in their affine span. -/
theorem affMap_mem_affineSpan_supp {N n : ℕ} (p : Fin (N + 1) → Fin n → ℝ)
    {x : Fin (N + 1) → ℝ} (hx : x ∈ Simplex N) :
    affMap p x ∈ affineSpan ℝ (p '' (supp x : Set (Fin (N + 1)))) := by
  have hsum : ∑ v ∈ supp x, x v = 1 := by
    rw [← hx.2]
    exact Finset.sum_subset (subset_univ _) fun v _ hv => notMem_supp.1 hv
  have heq : affMap p x = (supp x).centerMass x p := by
    rw [Finset.centerMass, hsum, inv_one, one_smul, affMap]
    exact (Finset.sum_subset (subset_univ _) fun v _ hv => by
      rw [notMem_supp.1 hv, zero_smul]).symm
  rw [heq]
  exact convexHull_subset_affineSpan _ <|
    (supp x).centerMass_mem_convexHull (fun v _ => hx.1 v) (by rw [hsum]; exact one_pos)
      fun v hv => Set.mem_image_of_mem p hv

/-- The affine span of the images of a nonempty set of at most `k + 1` points in `ℝ^n` has
codimension at least `n - k`. -/
theorem sub_le_acodim_affineSpan {m n k : ℕ} (p : Fin m → Fin n → ℝ) {S : Finset (Fin m)}
    (hS : S.Nonempty) (hk : #S ≤ k + 1) :
    n - k ≤ acodim n (affineSpan ℝ (p '' (S : Set (Fin m)))) := by
  classical
  have hne : affineSpan ℝ (p '' (S : Set (Fin m))) ≠ ⊥ := by
    rw [ne_eq, affineSpan_eq_bot]
    exact ((Finset.coe_nonempty.2 hS).image p).ne_empty
  have hfin : Module.finrank ℝ (affineSpan ℝ (p '' (S : Set (Fin m)))).direction ≤ k := by
    rw [direction_affineSpan]
    obtain ⟨j, hj⟩ : ∃ j, #S = j + 1 := ⟨#S - 1, by have := hS.card_pos; omega⟩
    have h1 := finrank_vectorSpan_image_finset_le ℝ p S hj
    rw [Finset.coe_image] at h1
    omega
  simp only [acodim, hne, ↓reduceIte]
  omega

/-- **Theorem 4.1**: if `dd` is topologically Tverberg prescribable for `r` and `d`, then
`r dᵢ ≥ (r-1)(d-1)` for all `i`, given Perles–Sigron strong general position in `ℝ^{d-1}`.

Superseded by `Final.theorem_4_1` (`Results/Final.lean`), the final form. -/
theorem theorem_4_1 (ps : PerlesSigronStatement (d - 1)) {dd : Fin r → ℕ}
    (h : TopPrescribable r d dd) (i : Fin r) : (r - 1) * (d - 1) ≤ r * dd i := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at ps ⊢
  -- It suffices to show `r (n - dᵢ) ≤ n`.
  suffices key : r * (n - dd i) ≤ n by
    rcases le_or_gt n (dd i) with hle | hlt
    · exact Nat.mul_le_mul (Nat.sub_le r 1) hle
    · have hr : 1 ≤ r := i.pos
      zify [hlt.le, hr] at key ⊢
      nlinarith
  obtain ⟨N, hN⟩ := h
  obtain ⟨p, hp⟩ := ps (N + 1)
  -- The `dᵢ`-skeleton (in the nonnegative orthant) is closed.
  set Sk : Set (Fin (N + 1) → ℝ) := {z | (∀ v, 0 ≤ z v) ∧ #(supp z) ≤ dd i + 1}
  have hSk : IsClosed Sk := isClosed_nonneg_card_supp_le _
  -- The test map `f x = (affMap p x, dist(x, Sk))`.
  let f : (Fin (N + 1) → ℝ) → Fin (n + 1) → ℝ := fun x j =>
    if hj : (j : ℕ) < n then affMap p x ⟨j, hj⟩ else Metric.infDist x Sk
  have hf : Continuous f := by
    refine continuous_pi fun j => ?_
    by_cases hj : (j : ℕ) < n
    · simp only [f, hj, ↓reduceDIte, affMap, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      fun_prop
    · simp only [f, hj, ↓reduceDIte]
      exact Metric.continuous_infDist_pt _
  obtain ⟨σ, hσ, y, hy⟩ := hN f hf.continuousOn
  choose x hx hfx using hy
  -- The point on the face of dimension `≤ dᵢ` lies in the skeleton.
  have hxi : x i ∈ Sk := ⟨(hx i).1.1, (card_le_card (hx i).2).trans (hσ.1 i).2⟩
  -- The last coordinate of `y` is `0`, so all `x j` lie in the skeleton.
  have hxS : ∀ j, x j ∈ Sk := by
    intro j
    refine (hSk.mem_iff_infDist_zero ⟨_, hxi⟩).2 ?_
    have h1 := congrFun (hfx j) (Fin.last n)
    have h2 := congrFun (hfx i) (Fin.last n)
    simp only [f, Fin.val_last, lt_irrefl, ↓reduceDIte] at h1 h2
    rw [h1, ← h2]
    exact Metric.infDist_zero_of_mem hxi
  -- The affine parts agree.
  have hg : ∀ j, affMap p (x j) = affMap p (x i) := by
    intro j
    funext l
    have h1 := congrFun (hfx j) l.castSucc
    have h2 := congrFun (hfx i) l.castSucc
    simp only [f, Fin.val_castSucc, l.2, ↓reduceDIte] at h1 h2
    rw [h1, h2]
  -- The supports of the `x j` are pairwise disjoint and their affine hulls meet.
  have hdisj : ∀ j l, j ≠ l → Disjoint (supp (x j)) (supp (x l)) := fun j l hjl =>
    (hσ.2 j l hjl).mono (hx j).2 (hx l).2
  have hmem : ∀ j, affMap p (x i) ∈ affineSpan ℝ (p '' (supp (x j) : Set (Fin (N + 1)))) :=
    fun j => hg j ▸ affMap_mem_affineSpan_supp p (hx j).1
  have hinf : (⨅ j, affineSpan ℝ (p '' (supp (x j) : Set (Fin (N + 1))))) ≠ ⊥ := by
    intro hbot
    have := (AffineSubspace.mem_iInf_iff _ _).2 hmem
    rw [hbot] at this
    exact AffineSubspace.notMem_bot ℝ _ _ this
  have hle : acodim n (⨅ j, affineSpan ℝ (p '' (supp (x j) : Set (Fin (N + 1))))) ≤ n := by
    simp only [acodim, hinf, ↓reduceIte]
    omega
  rw [hp r (fun j => supp (x j)) hdisj, min_le_iff] at hle
  have hsum : ∑ j, acodim n (affineSpan ℝ (p '' (supp (x j) : Set (Fin (N + 1))))) ≤ n := by
    omega
  calc r * (n - dd i) = ∑ _j : Fin r, (n - dd i) := by simp
    _ ≤ ∑ j, acodim n (affineSpan ℝ (p '' (supp (x j) : Set (Fin (N + 1))))) :=
      sum_le_sum fun j _ =>
        sub_le_acodim_affineSpan p (supp_nonempty_of_mem_Simplex (hx j).1) (hxS j).2
    _ ≤ n := hsum

/-- **Theorem 4.1** (unconditional): if `dd` is topologically Tverberg prescribable for `r` and
`d`, then `r dᵢ ≥ (r-1)(d-1)` for all `i`.

Superseded by `Final.theorem_4_1` (`Results/Final.lean`), the final form. -/
theorem theorem_4_1' {r d : ℕ} {dd : Fin r → ℕ} (h : TopPrescribable r d dd) (i : Fin r) :
    (r - 1) * (d - 1) ≤ r * dd i :=
  theorem_4_1 (exists_strongGenPos _) h i

end AdmissiblePrescribable

end
