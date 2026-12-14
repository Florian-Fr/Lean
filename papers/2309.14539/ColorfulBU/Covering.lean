module

public import ColorfulBU.Basic
public import TopComb.Combinatorics.SignedMatching
public import TopComb.FairDivision.ClosedCover
public import TopComb.Index.Crosspolytope

@[expose] public section

/-!
# Colorful antipodal covers

Theorem 3.3 of arXiv:2309.14539 is proved using symmetric distance weights and a signed matching
argument. Normalizing each row gives probability weights. Borsuk–Ulam makes the signed column
sums equal; antipodal symmetry makes their common value nonnegative. The exclusion of opposite
signs in distinct rows then gives a matching. Compactness passes from thickenings to closed sets.
-/

noncomputable section

open Set Metric Filter Topology TopComb TopComb.Examples TopComb.FairDivision
open scoped BigOperators

namespace ColorfulBU

/-- The all-positive form of Theorem 3.3 of arXiv:2309.14539, indexed by cover rows. -/
theorem theorem_3_3_pos {d : ℕ}
    (A : Fin (d + 1) → Fin (d + 1) → Set (Sphere d))
    (hA : ∀ j i, IsClosed (A j i))
    (hcov : ∀ j x, ∃ i, x ∈ A j i ∨ -x ∈ A j i)
    (hdisj : ∀ j k i, j ≠ k → Disjoint (A j i) ((fun x => -x) ⁻¹' A k i)) :
    ∃ x : Sphere d, ∃ π : Equiv.Perm (Fin (d + 1)), ∀ j, x ∈ A j (π j) := by
  classical
  let N := Fin (d + 1)
  let Pair := {v : N × N × N // v.1 ≠ v.2.1}
  let B (v : Pair) := A v.1.1 v.1.2.2
  let B' (v : Pair) := (fun x : Sphere d => -x) ⁻¹' A v.1.2.1 v.1.2.2
  have hB (v : Pair) : IsClosed (B v) := hA _ _
  have hB' (v : Pair) : IsClosed (B' v) := (hA _ _).preimage continuous_neg
  obtain ⟨ε₀, hε₀, hsep⟩ := exists_thickenings_disjoint hB hB'
    (fun v => hdisj _ _ _ v.2)
  have hneg : Isometry (fun x : Sphere d => -x) := Isometry.of_dist_eq fun x y => by
    simp [Subtype.dist_eq, dist_neg_neg]
  have happrox (ε : ℝ) (hε : 0 < ε) :
      ∃ x : Sphere d, ∃ π : Equiv.Perm N, ∀ j, x ∈ thickening ε (A j (π j)) := by
    let δ := min ε ε₀
    have hδ : 0 < δ := lt_min hε hε₀
    let w (j i : N) (x : Sphere d) := preferenceWeight (A j i) δ x
    let W (j : N) (x : Sphere d) := ∑ i, (w j i x + w j i (-x))
    have hw (j i : N) (x : Sphere d) : 0 ≤ w j i x := preferenceWeight_nonneg _ _ _
    have hwcont (j i : N) : Continuous (w j i) := continuous_preferenceWeight _ _
    have hW (j : N) (x : Sphere d) : 0 < W j x := by
      obtain ⟨i, hi⟩ := hcov j x
      apply Finset.sum_pos' (fun k _ => add_nonneg (hw j k x) (hw j k (-x)))
      refine ⟨i, Finset.mem_univ _, ?_⟩
      rcases hi with hi | hi
      · exact add_pos_of_pos_of_nonneg (preferenceWeight_pos_of_mem hδ hi) (hw j i (-x))
      · exact add_pos_of_nonneg_of_pos (hw j i x) (preferenceWeight_pos_of_mem hδ hi)
    have hWcont (j : N) : Continuous (W j) :=
      continuous_finsetSum _ (fun i _ => (hwcont j i).add ((hwcont j i).comp continuous_neg))
    have hWneg (j : N) (x : Sphere d) : W j (-x) = W j x := by
      simp only [W, neg_neg, add_comm]
    let p (x : Sphere d) (j i : N) := w j i x / W j x
    have hp (x : Sphere d) (j i : N) : 0 ≤ p x j i := div_nonneg (hw j i x) (hW j x).le
    have hpcont (j i : N) : Continuous (fun x => p x j i) :=
      (hwcont j i).div (hWcont j) (fun x => (hW j x).ne')
    have hrow (x : Sphere d) (j : N) : ∑ i, (p x j i + p (-x) j i) = 1 := by
      simp only [p, hWneg, ← add_div, ← Finset.sum_div]
      exact div_self (hW j x).ne'
    have hopp (x : Sphere d) (j k i : N) (hjk : j ≠ k) (hpi : 0 < p x j i) :
        p (-x) k i = 0 := by
      apply le_antisymm _ (hp (-x) k i)
      by_contra hn
      have hqi : 0 < p (-x) k i := lt_of_not_ge hn
      have hwp := (div_pos_iff_of_pos_right (hW j x)).mp hpi
      have hwq := (div_pos_iff_of_pos_right (hW k (-x))).mp hqi
      obtain ⟨hne, hdist⟩ := preferenceWeight_pos_iff.mp hwp
      obtain ⟨hne', hdist'⟩ := preferenceWeight_pos_iff.mp hwq
      have hx : x ∈ thickening δ (A j i) :=
        (mem_thickening_iff_infDist_lt hne).mpr hdist
      have hne'' : ((fun x : Sphere d => -x) ⁻¹' A k i).Nonempty := by
        obtain ⟨y, hy⟩ := hne'
        exact ⟨-y, by simpa using hy⟩
      have hx' : x ∈ thickening δ ((fun x : Sphere d => -x) ⁻¹' A k i) := by
        rw [mem_thickening_iff_infDist_lt hne'']
        rw [← infDist_apply_of_involutive hneg neg_neg]
        exact hdist'
      exact Set.disjoint_left.mp (hsep δ (min_le_right _ _) ⟨(j, k, i), hjk⟩) hx hx'
    let f : C(Sphere d, N → ℝ) :=
      ⟨fun x i => ∑ j, (p x j i - p (-x) j i), continuous_pi fun i =>
        continuous_finsetSum _ fun j _ => (hpcont j i).sub ((hpcont j i).comp continuous_neg)⟩
    have hf : ∀ x, f (-x) = -f x := by
      intro x
      ext i
      simp only [f, ContinuousMap.coe_mk, neg_neg, Pi.neg_apply, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    obtain ⟨x, hx⟩ := theorem_2_1_c f hf
    have hex (y : Sphere d) (hy : ∀ i k, f y i = f y k) (ht : 0 ≤ f y 0) :
        ∃ π : Equiv.Perm N, ∀ j, y ∈ thickening ε (A j (π j)) := by
      obtain ⟨π, hπ⟩ := exists_perm_pos_of_signed_row_col_sums (p y) (p (-y))
        (hp y) (hp (-y)) (hrow y) (hopp y) (f y 0) ht (fun i => hy i 0)
      refine ⟨π, fun j => ?_⟩
      have hwj := (div_pos_iff_of_pos_right (hW j y)).mp (hπ j)
      obtain ⟨hne, hj⟩ := preferenceWeight_pos_iff.mp hwj
      exact thickening_mono (min_le_left _ _) _
        ((mem_thickening_iff_infDist_lt hne).mpr hj)
    by_cases ht : 0 ≤ f x 0
    · obtain ⟨π, hπ⟩ := hex x hx ht
      exact ⟨x, π, hπ⟩
    · have hnx : ∀ i k, f (-x) i = f (-x) k := by
        simp only [hf, Pi.neg_apply]
        exact fun i k => congrArg Neg.neg (hx i k)
      have hnt : 0 ≤ f (-x) 0 := by simp only [hf, Pi.neg_apply]; linarith
      obtain ⟨π, hπ⟩ := hex (-x) hnx hnt
      exact ⟨-x, π, hπ⟩
  let P (S T : Finset (N × N)) :=
    ∃ π : Equiv.Perm N, T = ∅ ∧ S = Finset.univ.image (fun j => (j, π j))
  obtain ⟨S, T, hP, x, hx, _⟩ := exists_of_forall_thickening
    (B := fun v : N × N => A v.1 v.2) (B' := fun _ => ∅)
    (fun v => hA _ _) (fun _ => isClosed_empty) P (fun ε hε => by
      obtain ⟨x, π, hπ⟩ := happrox ε hε
      refine ⟨Finset.univ.image (fun j => (j, π j)), ∅, ⟨π, rfl, rfl⟩, x, ?_, by simp⟩
      intro v hv
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      exact hπ j)
  obtain ⟨π, _, rfl⟩ := hP
  exact ⟨x, π, fun j => hx (j, π j) (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)⟩

/-- Theorem 3.3 of arXiv:2309.14539. A Boolean sign chooses membership of `x` or `-x` in each
column of the colorful closed cover. The permutation assigns one distinct row to every column. -/
theorem theorem_3_3 {d : ℕ}
    (A : Fin (d + 1) → Fin (d + 1) → Set (Sphere d))
    (hA : ∀ j i, IsClosed (A j i))
    (hcov : ∀ j x, ∃ i, x ∈ A j i ∨ -x ∈ A j i)
    (hdisj : ∀ j k i, j ≠ k → Disjoint (A j i) ((fun x => -x) ⁻¹' A k i))
    (s : Fin (d + 1) → Bool) :
    ∃ x : Sphere d, ∃ π : Equiv.Perm (Fin (d + 1)),
      ∀ i, if s i then x ∈ A (π i) i else -x ∈ A (π i) i := by
  classical
  let B (j i : Fin (d + 1)) :=
    if s i then A j i else (fun x : Sphere d => -x) ⁻¹' A j i
  have hB (j i : Fin (d + 1)) : IsClosed (B j i) := by
    dsimp [B]
    split_ifs
    · exact hA j i
    · exact (hA j i).preimage continuous_neg
  have hBcov (j : Fin (d + 1)) (x : Sphere d) : ∃ i, x ∈ B j i ∨ -x ∈ B j i := by
    obtain ⟨i, hi⟩ := hcov j x
    refine ⟨i, ?_⟩
    cases hsi : s i <;> simp only [B, hsi, Bool.false_eq_true, ite_false, ite_true,
      Set.mem_preimage, neg_neg]
    · exact hi.symm
    · exact hi
  have hBdisj (j k i : Fin (d + 1)) (hjk : j ≠ k) :
      Disjoint (B j i) ((fun x => -x) ⁻¹' B k i) := by
    apply Set.disjoint_left.mpr
    intro x hx hx'
    cases hsi : s i <;> simp only [B, hsi, Bool.false_eq_true, ite_false, ite_true,
      Set.mem_preimage, neg_neg] at hx hx'
    · exact Set.disjoint_left.mp (hdisj j k i hjk) hx (by simpa using hx')
    · exact Set.disjoint_left.mp (hdisj j k i hjk) hx hx'
  obtain ⟨x, π, hπ⟩ := theorem_3_3_pos B hB hBcov hBdisj
  refine ⟨x, π.symm, fun i => ?_⟩
  have hi := hπ (π.symm i)
  cases hsi : s i <;> simpa [B, hsi] using hi

/-- Theorem 3.2 of arXiv:2309.14539: an antipodal closed cover either contains an antipodal
pair in one set or realizes every prescribed choice of signs. -/
theorem theorem_3_2 {d : ℕ} (A : Fin (d + 1) → Set (Sphere d))
    (hA : ∀ i, IsClosed (A i)) (hcov : ∀ x, ∃ i, x ∈ A i ∨ -x ∈ A i)
    (s : Fin (d + 1) → Bool) :
    (∃ i, ∃ x : Sphere d, x ∈ A i ∧ -x ∈ A i) ∨
      ∃ x : Sphere d, ∀ i, if s i then x ∈ A i else -x ∈ A i := by
  classical
  by_cases hpair : ∃ i, ∃ x : Sphere d, x ∈ A i ∧ -x ∈ A i
  · exact Or.inl hpair
  · right
    obtain ⟨x, π, hx⟩ := theorem_3_3 (fun _ i => A i) (fun _ i => hA i)
      (fun _ x => hcov x) (fun _ _ i _ => Set.disjoint_left.mpr
        (fun x hx hx' => hpair ⟨i, x, hx, hx'⟩)) s
    exact ⟨x, hx⟩

end ColorfulBU
