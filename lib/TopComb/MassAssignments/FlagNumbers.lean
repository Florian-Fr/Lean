module

public import TopComb.MassAssignments.BundleIota
public import TopComb.MassAssignments.FlagLines
public import TopComb.MassAssignments.FlagManifold
public import TopComb.MassAssignments.Tautological

/-!
# The numbers of the tautological bundles over flag manifolds

Let `V` be a Euclidean space of dimension `d`, and let `W 0 ≤ ⋯ ≤ W (k - 1)` be the tautological
bundles over the flag manifold of the flags of the dimensions `n 0 ≤ ⋯ ≤ n (k - 1)`, with
`n r ≥ r + 1` for every `r`; this is the case for strictly increasing positive numbers.

* `FlagManifold.prod_dualSW_ne_zero`: the product of the top dual classes `w̄_{d - n r}(W r)` is not
  zero. Over the space of the complete flags of `V` it divides the class `∏ y_i^i` for the classes
  `y_i` of the `d` lines of a complete flag;
* `eulerPowNotMemRel_flag_iff`, `isGreatest_iota_flag`, `bundleIota_flag`: the number
  `ι_k(W 0, …, W (k - 1))` is `ι_k(d, …, d)`;
* `eulerPowNotMemRel_flag`: the power `e_k^j` is not in the ideal of the relations for `j = 2^t + s`
  with `0 ≤ s < 2^t` and `d ≥ 2^{t+k-1} + s + 1`.

## References

* P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass assignments*, Doc. Math. 30 (2025),
  no. 1, 41–104, Corollary 2.10 (number of arXiv:2303.01085v2).
-/

@[expose] public section

noncomputable section

open Module TopComb.Height TopComb.ProjectionBundle
open TopComb.Postnikov (pull)

namespace TopComb.MassAssignments

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {k : ℕ} {n : Fin k → ℕ}

/-- Strictly increasing positive numbers `n 0 < n 1 < ⋯` satisfy `r < n r`. -/
theorem lt_apply_of_strictMono (hn : StrictMono n) (h0 : ∀ r, 0 < n r) (r : Fin k) :
    (r : ℕ) < n r := by
  obtain ⟨r, hr⟩ := r
  induction r with
  | zero => exact h0 _
  | succ r ih =>
    have h1 : n ⟨r, by omega⟩ < n ⟨r + 1, hr⟩ := hn (Fin.mk_lt_mk.2 (Nat.lt_succ_self r))
    have h2 := ih (by omega)
    simp only at h2 ⊢
    omega

/-- The sum of the first `n r` lines of a family of orthogonal lines with sum `V`, as a continuous
family of flags. -/
theorem exists_flag_of_lines {T : Type} [TopologicalSpace T] {m : ℕ}
    {L : Fin m → ProjectionBundle T V} {y : Fin m → H T 1}
    (hL : ∀ i, ∃ hr : (L i).HasRank 1, hr.sw 1 = y i) (ho : Orthogonal L)
    (hn : Monotone n) (hd : ∀ r, n r ≤ m) :
    ∃ g : C(T, FlagManifold V n), ∀ r, (FlagManifold.taut V n r).pullback g =
      orthSum L ho (Finset.univ.filter fun i => (i : ℕ) < n r) := by
  have hr : ∀ r, (orthSum L ho (Finset.univ.filter fun i : Fin m => (i : ℕ) < n r)).HasRank
      (n r) := fun r => by
    have h1 := hasRank_orthSum ho hL (Finset.univ.filter fun i : Fin m => (i : ℕ) < n r)
    rwa [Fin.card_filter_val_lt, min_eq_right (hd r)] at h1
  exact ⟨FlagManifold.ofBundles hr fun r s hrs x => orthSum_mono ho
    (Finset.monotone_filter_right _ fun i _ hi => lt_of_lt_of_le hi (hn hrs)) x,
    fun r => FlagManifold.pullback_ofBundles _ _ r⟩

/-- **The product of the top dual classes of the bundles of a flag.** For numbers
`n 0 ≤ ⋯ ≤ n (k - 1) ≤ d = dim V` with `n r ≥ r + 1` the product of the dual Stiefel–Whitney classes
`w̄_{d - n r}(W r)` of the tautological bundles over the flag manifold is not zero in the cohomology
with coefficients in `𝔽₂`. -/
theorem FlagManifold.prod_dualSW_ne_zero (hn : Monotone n) (h1 : ∀ r : Fin k, (r : ℕ) < n r)
    (hd : ∀ r, n r ≤ finrank ℝ V) :
    ∏ r, cls (finrank ℝ V - n r)
      ((FlagManifold.hasRank_taut (V := V) (n := n) r).dualSW (finrank ℝ V - n r)) ≠ 0 := by
  classical
  have := nontrivial_hRing (X := Unit)
  obtain ⟨T, _, f, L, y, hL, ho, hs, hne⟩ :=
    (hasRank_trivial (X := Unit) (V := V)).exists_lines (a := 1) one_ne_zero
  rw [map_one, one_mul] at hne
  obtain ⟨g, hg⟩ := exists_flag_of_lines hL ho hn hd
  intro h0
  have h2 := congrArg (pullRing g) h0
  rw [map_prod, map_zero] at h2
  let S : Fin k → Finset (Fin (finrank ℝ V)) := fun r =>
    Finset.univ.filter fun i => (i : ℕ) < n r
  have h3 : ∀ r, pullRing g (cls (finrank ℝ V - n r)
      ((FlagManifold.hasRank_taut (V := V) (n := n) r).dualSW (finrank ℝ V - n r))) =
      ∏ i ∈ (S r)ᶜ, cls 1 (y i) := fun r => by
    rw [HasRank.dualSW_eq_sw_compl, pullRing_cls, ← HasRank.sw_pullback]
    refine cls_sw_orthSum ho hL _ _ ?_ ?_
    · rw [← compl_orthSum ho (fun x v => hs x v), ← hg r]
      rfl
    · rw [Finset.card_compl, Fintype.card_fin, Fin.card_filter_val_lt, min_eq_right (hd r)]
  rw [Finset.prod_congr rfl fun r _ => h3 r] at h2
  have h4 : ∏ r, ∏ i ∈ (S r)ᶜ, cls 1 (y i) =
      ∏ i, cls 1 (y i) ^ (Finset.univ.filter fun r => n r ≤ (i : ℕ)).card := by
    have h5 : ∀ r, ∏ i ∈ (S r)ᶜ, cls 1 (y i) =
        ∏ i : Fin (finrank ℝ V), if n r ≤ (i : ℕ) then cls 1 (y i) else 1 := fun r => by
      rw [← Finset.prod_filter]
      refine Finset.prod_congr (Finset.ext fun i => ?_) fun _ _ => rfl
      simp [S]
    rw [Finset.prod_congr rfl fun r _ => h5 r, Finset.prod_comm]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_filter, Finset.prod_const]
  refine hne (zero_dvd_iff.1 ?_)
  rw [← h2, h4]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow _ ?_
  have h6 := Finset.card_le_card_of_injOn (s := Finset.univ.filter fun r => n r ≤ (i : ℕ))
    (t := Finset.range i) (fun r => (r : ℕ))
    (fun r hr => Finset.mem_coe.2 (Finset.mem_range.2
      ((h1 r).trans_le (Finset.mem_filter.1 (Finset.mem_coe.1 hr)).2)))
    fun r _ s _ h => Fin.ext h
  rwa [Finset.card_range] at h6

section Numbers

variable (V) in
/-- **The condition for the bundles of a flag.** For numbers `n 0 ≤ ⋯ ≤ n (k - 1) ≤ d = dim V` with
`n r ≥ r + 1` the power `e_k^j` is not in the ideal of the relations of the tautological bundles
over the flag manifold if and only if it is not in the ideal `(x₁^d, …, x_k^d)` of
`𝔽₂[x₁, …, x_k]`. -/
theorem eulerPowNotMemRel_flag_iff (hn : Monotone n) (h1 : ∀ r : Fin k, (r : ℕ) < n r)
    (hd : ∀ r, n r ≤ finrank ℝ V) (j : ℕ) :
    EulerPowNotMemRel
        (fun r => (FlagManifold.hasRank_taut (V := V) (n := n) r).swPoly) j ↔
      EulerPowNotMem (fun _ : Fin k => finrank ℝ V) j := by
  have h := eulerPowNotMemRel_swPoly_iff (E := FlagManifold.taut V n)
    (d := fun r => finrank ℝ V - n r) FlagManifold.hasRank_taut
    (fun r i hi => by rw [HasRank.dualSW_eq_sw_compl]; exact HasRank.sw_eq_zero _ hi)
    (FlagManifold.prod_dualSW_ne_zero hn h1 hd) j
  simpa only [Nat.add_sub_cancel' (hd _)] using h

/-- **The number of the bundles of a flag**, in the form of a maximum: for `k ≥ 1` and numbers
`n 0 ≤ ⋯ ≤ n (k - 1) ≤ d = dim V` with `n r ≥ r + 1` the number `ι_k(d, …, d)` is the largest `j`
such that `e_k^j` is not in the ideal of the relations of the tautological bundles over the flag
manifold. -/
theorem isGreatest_iota_flag (hk : 0 < k) (hn : Monotone n) (h1 : ∀ r : Fin k, (r : ℕ) < n r)
    (hd : ∀ r, n r ≤ finrank ℝ V) :
    IsGreatest {j | EulerPowNotMemRel
        (fun r => (FlagManifold.hasRank_taut (V := V) (n := n) r).swPoly) j}
      (iota fun _ : Fin k => finrank ℝ V) := by
  simp only [eulerPowNotMemRel_flag_iff V hn h1 hd]
  exact isGreatest_iota hk fun _ => ((h1 ⟨0, hk⟩).trans_le (hd _)).trans_le' (Nat.zero_le _)

variable (V) in
/-- **Corollary 2.10 of Blagojević and Crabb, *Many partitions of mass assignments* (2025)**: let
`0 < n 0 < n 1 < ⋯ < n (k - 1) ≤ d = dim V`, and let `W 0 ≤ ⋯ ≤ W (k - 1)` be the tautological
bundles over the flag manifold of the flags of these dimensions. Then
`ι_k(W 0, …, W (k - 1)) = ι_k(d, …, d)`. -/
theorem bundleIota_flag (hk : 0 < k) (hn : StrictMono n) (h0 : ∀ r, 0 < n r)
    (hd : ∀ r, n r ≤ finrank ℝ V) :
    bundleIota (E := FlagManifold.taut V n) FlagManifold.hasRank_taut =
      iota fun _ : Fin k => finrank ℝ V := by
  have h := isGreatest_iota_flag (V := V) hk hn.monotone (lt_apply_of_strictMono hn h0) hd
  rw [bundleIota, swIdeal_eq_relIdeal]
  exact h.csSup_eq

/-- **The condition of the partition theorem for the bundles of a flag.** Let
`n 0 ≤ ⋯ ≤ n (k - 1) ≤ d = dim V` with `n r ≥ r + 1`, and let `j = 2^t + s` with `0 ≤ s < 2^t` and
`d ≥ 2^{t+k-1} + s + 1`. Then the power `e_k^j` is not in the ideal of the relations of the
tautological bundles over the flag manifold. -/
theorem eulerPowNotMemRel_flag {t s : ℕ} (hn : Monotone n) (h1 : ∀ r : Fin k, (r : ℕ) < n r)
    (hd : ∀ r, n r ≤ finrank ℝ V) (hs : s < 2 ^ t) (h : 2 ^ (t + k - 1) + s + 1 ≤ finrank ℝ V) :
    EulerPowNotMemRel
      (fun r => (FlagManifold.hasRank_taut (V := V) (n := n) r).swPoly) (2 ^ t + s) :=
  (eulerPowNotMemRel_flag_iff V hn h1 hd _).2 (eulerPowNotMem_two_pow_add hs fun _ => h)

end Numbers

end TopComb.MassAssignments
