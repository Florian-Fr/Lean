module

public import TopComb.BorsukUlam
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

/-!
# Reduction of cross-disjoint coverings to antipode-free indices

Let `A_i^{(j)} ⊆ Sᵈ` (colors `j ∈ C`, indices `i ∈ [m]`) be closed with
`A_i^{(j)} ∩ (−A_i^{(ℓ)}) = ∅` for `j ≠ ℓ`, and `⋃_i A_i^{(j)} = Sᵈ` for each `j`. A single
`A_i^{(j)}` may contain antipodal points. `exists_antipodeFree_refinement` (used for Corollary 3.3
of arXiv:2509.07247) replaces the family by closed sets `A'^{(j)}_p` and a map
`ρ` of indices with

* `A'^{(j)}_p ⊆ A^{(j)}_{ρ p}`, and the `A'^{(j)}_p` cover `Sᵈ` for each `j`;
* the union `⋃_j A'^{(j)}_p` contains no pair of antipodal points, for every `p`;
* if a point lies in `A'^{(j)}_p` and in `A'^{(ℓ)}_q` with `j ≠ ℓ` and `p ≠ q`, then
  `ρ p ≠ ρ q`; so `ρ` sends rainbow matchings of `A'` to rainbow matchings of `A` at the same point.

Construction: `Q_{ij} = A_i^{(j)} ∩ (−A_i^{(j)})` is compact and misses `A_i^{(ℓ)}` for `ℓ ≠ j`;
`V_{ij} ⊆ W_{ij}` are its open and closed `η`-neighbourhoods, with `W_{ij}` disjoint from these
sets. The indices of the refinement are `i` with `A'^{(j)}_i = A_i^{(j)} ∖ V_{ij}`, and `(i, j, a)`
with `A'^{(j)}_{(i,j,a)} = A_i^{(j)} ∩ W_{ij} ∩ L_a` and `A'^{(ℓ)}_{(i,j,a)} = ∅` for `ℓ ≠ j`,
where the `L_a = {±y_a ≥ 1/(d+1)}` are closed antipode-free caps covering `Sᵈ`.
-/

noncomputable section

open Set Metric

namespace TopComb.AntipodalCoincidence

open Examples

/-! ### Antipode-free caps -/

/-- The closed caps `{y | 1/(d+1) ≤ ± y_a}` of `Sᵈ`. -/
def cap (d : ℕ) (a : Fin (d + 1) × Bool) : Set (Sphere d) :=
  {y | (1 : ℝ) / (d + 1) ≤ if a.2 then y.1 a.1 else -y.1 a.1}

theorem isClosed_cap (d : ℕ) (a : Fin (d + 1) × Bool) : IsClosed (cap d a) := by
  unfold cap
  have hc : Continuous fun y : Sphere d => y.1 a.1 :=
    (PiLp.continuous_apply 2 _ a.1).comp continuous_subtype_val
  cases a.2
  · exact isClosed_le continuous_const hc.neg
  · exact isClosed_le continuous_const hc

theorem neg_notMem_cap {d : ℕ} {a : Fin (d + 1) × Bool} {y : Sphere d} (hy : y ∈ cap d a) :
    -y ∉ cap d a := by
  intro hn
  have hpos : (0 : ℝ) < 1 / (d + 1) := by positivity
  rcases a with ⟨a, _ | _⟩
  · have h1 : (1 : ℝ) / (d + 1) ≤ -y.1 a := hy
    have h2 : (1 : ℝ) / (d + 1) ≤ -(-y).1 a := hn
    change (1 : ℝ) / (d + 1) ≤ - -y.1 a at h2
    linarith
  · have h1 : (1 : ℝ) / (d + 1) ≤ y.1 a := hy
    have h2 : (1 : ℝ) / (d + 1) ≤ (-y).1 a := hn
    change (1 : ℝ) / (d + 1) ≤ -y.1 a at h2
    linarith

theorem exists_mem_cap {d : ℕ} (y : Sphere d) : ∃ a, y ∈ cap d a := by
  have hsum : ∑ i, y.1 i ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq y.1
    rw [mem_sphere_zero_iff_norm.1 y.2, one_pow] at h
    exact h.symm
  obtain ⟨i, hi⟩ : ∃ i, (1 : ℝ) / (d + 1) ≤ y.1 i ^ 2 := by
    by_contra! h
    have : ∑ i, y.1 i ^ 2 < ∑ _i : Fin (d + 1), (1 : ℝ) / (d + 1) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => h i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum] at this
    have h1 : ((d + 1 : ℕ) : ℝ) * (1 / (d + 1)) = 1 := by push_cast; field_simp
    linarith
  have hle : |y.1 i| ≤ 1 := by
    have : y.1 i ^ 2 ≤ 1 := by
      have := Finset.single_le_sum (f := fun j => y.1 j ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ i)
      linarith
    rw [← sq_le_one_iff_abs_le_one]
    exact this
  have hsq : y.1 i ^ 2 ≤ |y.1 i| := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (y.1 i)]
  rcases le_total 0 (y.1 i) with h | h
  · refine ⟨(i, true), ?_⟩
    change (1 : ℝ) / (d + 1) ≤ y.1 i
    rw [abs_of_nonneg h] at hsq
    linarith
  · refine ⟨(i, false), ?_⟩
    change (1 : ℝ) / (d + 1) ≤ -y.1 i
    rw [abs_of_nonpos h] at hsq
    linarith

/-! ### The reduction -/

variable {d M : ℕ} {C : Type} [Fintype C]

/-- Indices of the refinement: the original indices, and triples `(i, j, a)` of an index, a color
and a cap. -/
abbrev RefIdx (d M : ℕ) (C : Type) := Fin (M + 1) ⊕ (Fin (M + 1) × C × (Fin (d + 1) × Bool))

/-- `exists_antipodeFree_refinement` with the index type `RefIdx`. -/
theorem exists_antipodeFree_refinement' (A : C → Fin (M + 1) → Set (Sphere d))
    (hA : ∀ j i, IsClosed (A j i)) (hcov : ∀ j y, ∃ i, y ∈ A j i)
    (hC : ∀ i j ℓ, j ≠ ℓ → ∀ y, y ∈ A j i → -y ∉ A ℓ i) :
    ∃ (A' : C → RefIdx d M C → Set (Sphere d)) (ρ : RefIdx d M C → Fin (M + 1)),
      (∀ j p, IsClosed (A' j p)) ∧ (∀ j p, A' j p ⊆ A j (ρ p)) ∧ (∀ j y, ∃ p, y ∈ A' j p) ∧
      (∀ p j ℓ y, y ∈ A' j p → -y ∉ A' ℓ p) ∧
      (∀ y p q j ℓ, y ∈ A' j p → y ∈ A' ℓ q → j ≠ ℓ → ρ p = ρ q → p = q) := by
  classical
  -- the antipodal parts and the other colors
  let Q : Fin (M + 1) → C → Set (Sphere d) := fun i j => A j i ∩ (fun y => -y) ⁻¹' A j i
  let B : Fin (M + 1) → C → Set (Sphere d) := fun i j => ⋃ ℓ ∈ ({j}ᶜ : Finset C), A ℓ i
  have hQc : ∀ i j, IsCompact (Q i j) := fun i j =>
    ((hA j i).inter ((hA j i).preimage continuous_neg)).isCompact
  have hBc : ∀ i j, IsClosed (B i j) := fun i j =>
    isClosed_biUnion_finset fun ℓ _ => hA ℓ i
  have hQB : ∀ i j, Q i j ⊆ (B i j)ᶜ := by
    intro i j y hy hyB
    obtain ⟨ℓ, hℓ, hyℓ⟩ : ∃ ℓ ∈ ({j}ᶜ : Finset C), y ∈ A ℓ i := by
      simpa only [B, mem_iUnion, exists_prop] using hyB
    have hne : ℓ ≠ j := by simpa using hℓ
    exact hC i ℓ j hne y hyℓ hy.2
  have hη : ∀ i j, ∃ η, 0 < η ∧ cthickening η (Q i j) ⊆ (B i j)ᶜ := fun i j =>
    (hQc i j).exists_cthickening_subset_open (hBc i j).isOpen_compl (hQB i j)
  choose η hηpos hηB using hη
  let Vt : Fin (M + 1) → C → Set (Sphere d) := fun i j => thickening (η i j) (Q i j)
  let Wt : Fin (M + 1) → C → Set (Sphere d) := fun i j => cthickening (η i j) (Q i j)
  have hQV : ∀ i j, Q i j ⊆ Vt i j := fun i j => self_subset_thickening (hηpos i j) _
  have hVW : ∀ i j, Vt i j ⊆ Wt i j := fun i j => thickening_subset_cthickening _ _
  have hWA : ∀ i j ℓ, ℓ ≠ j → ∀ y, y ∈ Wt i j → y ∉ A ℓ i := by
    intro i j ℓ hℓ y hyW hyA
    refine hηB i j hyW ?_
    simp only [B, mem_iUnion, exists_prop]
    exact ⟨ℓ, by simpa using hℓ, hyA⟩
  -- the refined family
  let A' : C → RefIdx d M C → Set (Sphere d) := fun ℓ p =>
    match p with
    | Sum.inl i => A ℓ i \ Vt i ℓ
    | Sum.inr (i, j, a) => if ℓ = j then A j i ∩ Wt i j ∩ cap d a else ∅
  let ρ : RefIdx d M C → Fin (M + 1) := fun p =>
    match p with
    | Sum.inl i => i
    | Sum.inr (i, _, _) => i
  refine ⟨A', ρ, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ℓ (i | ⟨i, j, a⟩)
    · exact (hA ℓ i).sdiff isOpen_thickening
    · simp only [A']
      split_ifs
      · exact ((hA j i).inter isClosed_cthickening).inter (isClosed_cap d a)
      · exact isClosed_empty
  · rintro ℓ (i | ⟨i, j, a⟩) y hy
    · exact hy.1
    · simp only [A'] at hy
      split_ifs at hy with h
      · subst h; exact hy.1.1
      · exact absurd hy (notMem_empty y)
  · intro ℓ y
    obtain ⟨i, hi⟩ := hcov ℓ y
    by_cases hV : y ∈ Vt i ℓ
    · obtain ⟨a, ha⟩ := exists_mem_cap y
      refine ⟨Sum.inr (i, ℓ, a), ?_⟩
      simp only [A', ↓reduceIte]
      exact ⟨⟨hi, hVW i ℓ hV⟩, ha⟩
    · exact ⟨Sum.inl i, hi, hV⟩
  · rintro (i | ⟨i, j, a⟩) ℓ ℓ' y hy hn
    · -- an original index: antipodal points force equal colors, then `y ∈ Q ⊆ V`
      have hyA : y ∈ A ℓ i := hy.1
      have hnA : -y ∈ A ℓ' i := hn.1
      by_cases hl : ℓ = ℓ'
      · subst hl
        exact hy.2 (hQV i ℓ ⟨hyA, hnA⟩)
      · exact hC i ℓ ℓ' hl y hyA hnA
    · simp only [A'] at hy hn
      split_ifs at hy hn
      · exact neg_notMem_cap hy.2 hn.2
      all_goals simp_all
  · rintro y (i | ⟨i, j, a⟩) (i' | ⟨i', j', a'⟩) ℓ ℓ' hy hy' hne hρ
    · simp only [ρ] at hρ; rw [hρ]
    · exfalso
      simp only [A'] at hy'
      split_ifs at hy' with h
      · subst h
        simp only [ρ] at hρ
        subst hρ
        exact hWA i ℓ' ℓ hne y hy'.1.2 hy.1
      · exact notMem_empty y hy'
    · exfalso
      simp only [A'] at hy
      split_ifs at hy with h
      · subst h
        simp only [ρ] at hρ
        subst hρ
        exact hWA i ℓ ℓ' (Ne.symm hne) y hy.1.2 hy'.1
      · exact notMem_empty y hy
    · exfalso
      simp only [A'] at hy hy'
      split_ifs at hy hy' with h h'
      · subst h h'
        simp only [ρ] at hρ
        subst hρ
        exact hWA i ℓ ℓ' (Ne.symm hne) y hy.1.2 hy'.1.1
      all_goals simp_all

/-- **Reduction to antipode-free indices.** Let `A_i^{(j)} ⊆ Sᵈ` (`j ∈ C`,
`i ∈ [M + 1]`) be closed with `A_i^{(j)} ∩ (−A_i^{(ℓ)}) = ∅` for `j ≠ ℓ` and
`⋃_i A_i^{(j)} = Sᵈ` for every `j`. There are closed `A'^{(j)}_p` (`p ∈ [N + 1]`) and a map
`ρ : [N + 1] → [M + 1]` with `A'^{(j)}_p ⊆ A^{(j)}_{ρ p}`, `⋃_p A'^{(j)}_p = Sᵈ` for every `j`,
no antipodal pair in any `⋃_j A'^{(j)}_p`, and `ρ p ≠ ρ q` whenever a point lies in
`A'^{(j)}_p ∩ A'^{(ℓ)}_q` with `j ≠ ℓ`, `p ≠ q`. -/
theorem exists_antipodeFree_refinement (A : C → Fin (M + 1) → Set (Sphere d))
    (hA : ∀ j i, IsClosed (A j i)) (hcov : ∀ j y, ∃ i, y ∈ A j i)
    (hC : ∀ i j ℓ, j ≠ ℓ → ∀ y, y ∈ A j i → -y ∉ A ℓ i) :
    ∃ (N : ℕ) (A' : C → Fin (N + 1) → Set (Sphere d)) (ρ : Fin (N + 1) → Fin (M + 1)),
      (∀ j p, IsClosed (A' j p)) ∧ (∀ j p, A' j p ⊆ A j (ρ p)) ∧ (∀ j y, ∃ p, y ∈ A' j p) ∧
      (∀ p j ℓ y, y ∈ A' j p → -y ∉ A' ℓ p) ∧
      (∀ y p q j ℓ, y ∈ A' j p → y ∈ A' ℓ q → j ≠ ℓ → ρ p = ρ q → p = q) := by
  obtain ⟨A', ρ, h1, h2, h3, h4, h5⟩ := exists_antipodeFree_refinement' A hA hcov hC
  have hpos : 0 < Fintype.card (RefIdx d M C) :=
    Fintype.card_pos_iff.2 ⟨Sum.inl 0⟩
  let e : RefIdx d M C ≃ Fin (Fintype.card (RefIdx d M C) - 1 + 1) :=
    (Fintype.equivFin _).trans (finCongr (by omega))
  refine ⟨_, fun j p => A' j (e.symm p), fun p => ρ (e.symm p), fun j p => h1 j _,
    fun j p => h2 j _, fun j y => ?_, fun p j ℓ y => h4 _ j ℓ y, fun y p q j ℓ hp hq hne hρ =>
      e.symm.injective (h5 y _ _ j ℓ hp hq hne hρ)⟩
  obtain ⟨p, hp⟩ := h3 j y
  exact ⟨e p, by simpa using hp⟩

end TopComb.AntipodalCoincidence
