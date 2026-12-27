module

public import TopComb.SegmentDivision.PrimePower
public import TopComb.SegmentDivision.PreferenceFunctions
public import Mathlib.Analysis.Convex.Birkhoff
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Envy-free divisions of a segment for prime powers

A segment is divided into `n` parts, and each of `n` persons has closed preferences
(`IsSegmentPreference`) under which an empty part may be preferred. If `n` is a prime power, then
there is an envy-free division: the parts can be assigned to the persons such that everybody is
satisfied. This is the result of Section 4 of S. Avvakumov, R. Karasev, *Envy-free division using
mapping degree*, arXiv:1907.11183.

* `hasEnvyFreeDivision_of_isPrimePow`: the theorem for prime powers;
  `hasEnvyFreeDivision_of_eq_prime_pow`: the same for `n = p^k`, with `k = 0` allowed;
* `hasEnvyFreeDivision_of_isBoundaryEquivariantPreference`: Gale's theorem with empty parts for
  preferences that are equivariant on the boundary (Theorem 3.3);
* `exists_forall_mem_of_isSegmentPreference`,
  `exists_forall_mem_of_isBoundaryEquivariantPreference`: the same for one family of sets, the form
  of the theorem of Knaster, Kuratowski and Mazurkiewicz;
* `exists_perm_forall_pos_of_isPseudoEquivariantOn`: the form for continuous weights.

For the proof the preference sets are approximated by continuous weights
(`SegmentDivision/PreferenceFunctions.lean`). The normalized weights are added over the persons, as
in Gale's theorem. By the theorem on pseudo-equivariant maps (`SegmentDivision/PrimePower.lean`) the
sum has a value with equal coordinates. There the normalized weights form a doubly stochastic
matrix, and Birkhoff's theorem gives an assignment. Compactness gives the statement for closed sets.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace TopComb.SegmentDivision

variable {n : ℕ}

/-- A doubly stochastic matrix has a permutation with positive entries. -/
theorem exists_perm_forall_pos_of_mem_doublyStochastic {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M ∈ doublyStochastic ℝ (Fin n)) : ∃ σ : Equiv.Perm (Fin n), ∀ j, 0 < M j (σ j) := by
  obtain ⟨w, hw, hw1, hwM⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  obtain ⟨σ, -, hσ⟩ : ∃ σ ∈ Finset.univ, 0 < w σ := by
    by_contra! h
    have := Finset.sum_nonpos h
    linarith
  refine ⟨σ, fun j => ?_⟩
  rw [← hwM, Matrix.sum_apply]
  refine Finset.sum_pos' (fun ρ _ => ?_) ⟨σ, Finset.mem_univ σ, ?_⟩
  · rw [Matrix.smul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
    split_ifs <;> simp [hw ρ]
  · simpa [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply] using hσ

/-- **Envy-free divisions for continuous weights.** Let `n` be a prime power and let `w j i x ≥ 0`
be the weight that person `j` gives to part `i` of the division `x`. If the weights of each person
are continuous and pseudo-equivariant, and for every `x` some weight is positive, then there are a
division and an assignment for which all persons give positive weight to their parts. -/
theorem exists_perm_forall_pos_of_isPseudoEquivariantOn (hn : IsPrimePow n)
    {w : Fin n → Fin n → (Fin n → ℝ) → ℝ} (hc : ∀ j i, ContinuousOn (w j i) (simplex (Fin n)))
    (h0 : ∀ j i, ∀ x ∈ simplex (Fin n), 0 ≤ w j i x)
    (hpos : ∀ j, ∀ x ∈ simplex (Fin n), ∃ i, 0 < w j i x)
    (hw : ∀ j, IsPseudoEquivariantOn (fun x i => w j i x) (simplex (Fin n))) :
    ∃ x ∈ simplex (Fin n), ∃ σ : Equiv.Perm (Fin n), ∀ j, 0 < w j (σ j) x := by
  let D : Fin n → (Fin n → ℝ) → ℝ := fun j x => ∑ i, w j i x
  have hD : ∀ j, ∀ x ∈ simplex (Fin n), 0 < D j x := fun j x hx => by
    obtain ⟨i, hi⟩ := hpos j x hx
    exact Finset.sum_pos' (fun k _ => h0 j k x hx) ⟨i, Finset.mem_univ i, hi⟩
  let f : (Fin n → ℝ) → Fin n → ℝ := fun x i => ∑ j, w j i x / D j x
  have hf : ContinuousOn f (simplex (Fin n)) := continuousOn_pi.2 fun i =>
    continuousOn_finsetSum _ fun j _ =>
      (hc j i).div (continuousOn_finsetSum _ fun k _ => hc j k) fun x hx => (hD j x hx).ne'
  have hfe : IsPseudoEquivariantOn f (simplex (Fin n)) := by
    intro π x hx hπ
    have h : ∀ j i, w j i (x ∘ π.symm) = w j (π.symm i) x := fun j i =>
      congrFun (hw j π x hx hπ) i
    funext i
    refine Finset.sum_congr rfl fun j _ => ?_
    have : D j (x ∘ π.symm) = D j x := by
      simp only [D, h]
      exact Equiv.sum_comp π.symm fun k => w j k x
    rw [this, h]
  obtain ⟨x, hx, heq⟩ := exists_forall_apply_eq_of_isPseudoEquivariantOn hn hf hfe
  have hrow : ∀ j, ∑ i, w j i x / D j x = 1 := fun j => by
    rw [← Finset.sum_div]
    exact div_self (hD j x hx).ne'
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne_zero
  have hcol : ∀ i, f x i = 1 := fun i => by
    have h₁ : ∑ k, f x k = n := by
      simp only [f]
      rw [Finset.sum_comm]
      simp [hrow]
    rw [Finset.sum_congr rfl fun k _ => heq k i] at h₁
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h₁
    exact mul_left_cancel₀ hn0 (h₁.trans (mul_one _).symm)
  obtain ⟨σ, hσ⟩ := exists_perm_forall_pos_of_mem_doublyStochastic
    (M := Matrix.of fun j i => w j i x / D j x) (mem_doublyStochastic_iff_sum.2
      ⟨fun j i => div_nonneg (h0 j i x hx) (hD j x hx).le, hrow, hcol⟩)
  exact ⟨x, hx, σ, fun j => (div_pos_iff_of_pos_right (hD j x hx)).1 (hσ j)⟩

/-- **Envy-free divisions with possibly empty parts** (S. Avvakumov, R. Karasev, arXiv:1907.11183,
Section 4, from Theorem 4.1). Let `n` be a prime power. If `n` persons have closed preferences for
the divisions of a segment into `n` parts, where empty parts may be preferred, then there is an
envy-free division. -/
theorem hasEnvyFreeDivision_of_isPrimePow (hn : IsPrimePow n)
    {A : Fin n → Fin n → Set (Fin n → ℝ)} (hA : ∀ j, IsSegmentPreference (A j)) :
    HasEnvyFreeDivision A := by
  let d : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  have hd : ∀ m, 0 < d m := fun m => by positivity
  have hex : ∀ m, ∃ x ∈ simplex (Fin n), ∃ σ : Equiv.Perm (Fin n),
      ∀ j, 0 < divisionWeight (d m) (A j (σ j)) x := fun m =>
    exists_perm_forall_pos_of_isPseudoEquivariantOn hn
      (w := fun j i => divisionWeight (d m) (A j i))
      (fun j i => (continuous_divisionWeight (hd m).le _).continuousOn)
      (fun j i x _ => divisionWeight_nonneg _ _)
      (fun j x hx =>
        ((hA j).exists_mem x hx).imp fun i hi => divisionWeight_pos_of_mem (hd m) hi hx)
      fun j => isPseudoEquivariantOn_divisionWeight (hd m).le (hA j)
  choose x hx σ hσ using hex
  obtain ⟨p, hp, φ, hφ, hlim⟩ := (compact_simplex (Fin n)).tendsto_subseq hx
  obtain ⟨τ, hτ⟩ := Filter.frequently_exists.1
    (Frequently.of_forall (f := atTop) fun m => ⟨σ (φ m), rfl⟩ :
      ∃ᶠ m in atTop, ∃ τ, σ (φ m) = τ)
  refine ⟨p, hp, τ, fun j => ?_⟩
  exact mem_of_frequently_divisionWeight_pos ((hA j).isClosed _) (d := d ∘ φ)
    (fun m => (hd _).le) (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
    (fun m => hx (φ m)) hlim (hτ.mono fun m hm => hm ▸ hσ (φ m) j)

/-- Envy-free divisions with possibly empty parts for `n = p^k` persons, with a prime `p` and
`k ≥ 0` (arXiv:1907.11183, Section 4). -/
theorem hasEnvyFreeDivision_of_eq_prime_pow {p k : ℕ} (hp : p.Prime) (hn : n = p ^ k)
    {A : Fin n → Fin n → Set (Fin n → ℝ)} (hA : ∀ j, IsSegmentPreference (A j)) :
    HasEnvyFreeDivision A := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain rfl : n = 1 := by simpa using hn
    refine ⟨_, FairDivision.barycenter_mem, 1, fun j => ?_⟩
    obtain ⟨i, hi⟩ := (hA j).exists_mem _ FairDivision.barycenter_mem
    rwa [Subsingleton.elim i ((1 : Equiv.Perm (Fin 1)) j)] at hi
  · exact hasEnvyFreeDivision_of_isPrimePow (hn ▸ hp.isPrimePow.pow hk.ne') hA

/-- **Theorem 3.3 of arXiv:1907.11183**, the case of Gale's theorem. Let `n` be a prime power. If
the closed preferences of `n` persons are equivariant on the boundary, where empty parts may be
preferred, then there is an envy-free division. -/
theorem hasEnvyFreeDivision_of_isBoundaryEquivariantPreference (hn : IsPrimePow n)
    {A : Fin n → Fin n → Set (Fin n → ℝ)} (hA : ∀ j, IsBoundaryEquivariantPreference (A j)) :
    HasEnvyFreeDivision A :=
  hasEnvyFreeDivision_of_isPrimePow hn fun j => (hA j).isSegmentPreference

/-- For a prime power `n`, the preference sets of one person have a common point: for some division
the person is satisfied with every part (arXiv:1907.11183, Section 4). -/
theorem exists_forall_mem_of_isSegmentPreference (hn : IsPrimePow n)
    {A : Fin n → Set (Fin n → ℝ)} (hA : IsSegmentPreference A) :
    ∃ x ∈ simplex (Fin n), ∀ i, x ∈ A i := by
  obtain ⟨x, hx, σ, hσ⟩ := hasEnvyFreeDivision_of_isPrimePow hn (A := fun _ => A) fun _ => hA
  exact ⟨x, hx, fun i => by simpa using hσ (σ.symm i)⟩

/-- **Theorem 3.3 of arXiv:1907.11183**, the case of the theorem of Knaster, Kuratowski and
Mazurkiewicz. Let `n` be a prime power. If `n` closed sets cover the simplex with `n` vertices and
are equivariant on the boundary, then they have a common point in the simplex. -/
theorem exists_forall_mem_of_isBoundaryEquivariantPreference (hn : IsPrimePow n)
    {A : Fin n → Set (Fin n → ℝ)} (hA : IsBoundaryEquivariantPreference A) :
    ∃ x ∈ simplex (Fin n), ∀ i, x ∈ A i :=
  exists_forall_mem_of_isSegmentPreference hn hA.isSegmentPreference

end TopComb.SegmentDivision
