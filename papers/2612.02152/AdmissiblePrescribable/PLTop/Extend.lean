module

public import AdmissiblePrescribable.PLTop.Star
public import AdmissiblePrescribable.PL.Coboundary

@[expose] public section

/-!
# Extensions of codimension-one cells and `δ c_μ` ([paper, proof of Lemma 5.1])

Let `μ` be a cell of `Π_r^{d₁,…,d_r}(K)` of dimension `(r-1)d - 1`. The proof of Lemma 5.1 calls
an index `i` *extendable* if `μᵢ` has a superface `σᵢ = μᵢ ∪ {v}` such that
`μ₁ × ⋯ × σᵢ × ⋯ × μ_r` is a cell (`IsExtendable`, `extCell`). This file proves:

* `IsCell.exists_perm_dims`: the dimension vector of a top cell is a permutation of
  `(d₁, …, d_r)`, since `∑ dᵢ = (r-1)d`;
* `dims_eq_of_isExtendable`: [paper, proof of Lemma 5.1] "the dimensions `m₁, …, m_a` are
  equal", where `[a]` is the set of extendable indices;
* `cobdry_orbitCochain_extCell`: `(δ c_μ)(μ₁ × ⋯ × σᵢ × ⋯ × μ_r) = [σ : μ]`, the incidence sign;
  this is the coefficient of [paper, (eq:coboundary)];
* `cobdry_orbitCochain_eq_zero_of_forall`: `δ c_μ` vanishes off the orbits of the extensions;
* `cobdry_orbitCochain_eq_zero`: if no index is extendable, `δ c_μ = 0` ("if `a = 0` …");
* `eq_smul_orbitCochain`: an equivariant cochain supported on the orbit of `μ` is a multiple of
  `c_μ` ([paper, proof of Lemma 5.1, Step 3]: "`d(f, H, g)` is a multiple of `c_μ`").
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable

variable {r N d : ℕ}

/-- The extension `μ₁ × ⋯ × (μᵢ ∪ {v}) × ⋯ × μ_r` of `μ` at the index `i` by the vertex `v`. -/
def extCell (μ : Fin r → Finset (Fin (N + 1))) (i : Fin r) (v : Fin (N + 1)) :
    Fin r → Finset (Fin (N + 1)) :=
  Function.update μ i (insert v (μ i))

/-- The index `i` is extendable for `μ` [paper, (eq:is-max-face-of-Sigma)]. -/
def IsExtendable (K : Cx N) (dd : Fin r → ℕ) (μ : Fin r → Finset (Fin (N + 1))) (i : Fin r) :
    Prop :=
  ∃ v ∉ μ i, IsPiCell K dd (extCell μ i v)

theorem extCell_self (μ : Fin r → Finset (Fin (N + 1))) (i : Fin r) (v : Fin (N + 1)) :
    extCell μ i v i = insert v (μ i) := by
  simp [extCell]

theorem extCell_of_ne (μ : Fin r → Finset (Fin (N + 1))) {i j : Fin r} (v : Fin (N + 1))
    (h : j ≠ i) : extCell μ i v j = μ j := by
  simp [extCell, h]

theorem delFacet_extCell (μ : Fin r → Finset (Fin (N + 1))) (i : Fin r) {v : Fin (N + 1)}
    (hv : v ∉ μ i) : delFacet (extCell μ i v) i v = μ := by
  funext k
  by_cases hk : k = i
  · subst hk
    rw [delFacet_self, extCell_self, erase_insert hv]
  · rw [delFacet_of_ne _ _ hk, extCell_of_ne _ _ hk]

theorem prodDim_extCell {μ : Fin r → Finset (Fin (N + 1))} (hμ : ∀ j, (μ j).Nonempty)
    {i : Fin r} {v : Fin (N + 1)} (hv : v ∉ μ i) :
    prodDim (extCell μ i v) = prodDim μ + 1 := by
  have h2 : 2 ≤ #(extCell μ i v i) := by
    rw [extCell_self, card_insert_of_notMem hv]
    have := (hμ i).card_pos
    omega
  have h := prodDim_delFacet (by rw [extCell_self]; exact mem_insert_self v (μ i)) h2
  rw [delFacet_extCell μ i hv] at h
  omega

theorem incid_eq_one_or (ν : Fin r → Finset (Fin (N + 1))) (i : Fin r) (v : Fin (N + 1)) :
    incid ν i v = 1 ∨ incid ν i v = -1 := by
  unfold incid
  exact neg_one_pow_eq_or ℤ _

/-- A cell of dimension `∑ dᵢ` has dimension vector a permutation of `(d₁, …, d_r)`. -/
theorem IsCell.exists_perm_dims {K : Cx N} {dd : Fin r → ℕ} {ν : Fin r → Finset (Fin (N + 1))}
    (hν : IsCell K dd (∑ i, dd i) ν) : ∃ π : Equiv.Perm (Fin r), ∀ i, dims ν i = dd (π i) := by
  obtain ⟨⟨-, -, π, hπ⟩, hsum⟩ := hν
  have hle : ∀ i, dims ν i ≤ dd (π i) := fun i => by
    have : #(ν i) ≤ dd (π i) + 1 := hπ i
    simp only [dims]
    omega
  have heq : ∑ i, dims ν i = ∑ i, dd (π i) := by
    rw [Equiv.sum_comp π dd]
    exact hsum
  exact ⟨π, fun i => (sum_eq_sum_iff_of_le fun i _ => hle i).1 heq i (mem_univ i)⟩

/-- The cells of a `Π_r^{d₁,…,d_r}(K)` have dimension at most `∑ dᵢ`. -/
theorem IsPiCell.prodDim_le {K : Cx N} {dd : Fin r → ℕ} {ν : Fin r → Finset (Fin (N + 1))}
    (hν : IsPiCell K dd ν) : prodDim ν ≤ ∑ i, dd i := by
  obtain ⟨-, -, π, hπ⟩ := hν
  unfold prodDim
  calc ∑ i, dims ν i ≤ ∑ i, dd (π i) := sum_le_sum fun i _ => by
        have : #(ν i) ≤ dd (π i) + 1 := hπ i
        simp only [dims]
        omega
    _ = ∑ i, dd i := Equiv.sum_comp π dd

private theorem dims_extCell_self {μ : Fin r → Finset (Fin (N + 1))}
    (hμ : ∀ j, (μ j).Nonempty) {i : Fin r} {v : Fin (N + 1)} (hv : v ∉ μ i) :
    dims (extCell μ i v) i = dims μ i + 1 := by
  have := (hμ i).card_pos
  simp only [dims, extCell_self, card_insert_of_notMem hv]
  omega

private theorem sum_sq_dims_extCell {μ : Fin r → Finset (Fin (N + 1))}
    (hμ : ∀ j, (μ j).Nonempty) {i : Fin r} {v : Fin (N + 1)} (hv : v ∉ μ i) :
    ∑ k, dims (extCell μ i v) k ^ 2 + dims μ i ^ 2 =
      ∑ k, dims μ k ^ 2 + (dims μ i + 1) ^ 2 := by
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_univ i),
    dims_extCell_self hμ hv]
  have : ∑ k ∈ univ.erase i, dims (extCell μ i v) k ^ 2 = ∑ k ∈ univ.erase i, dims μ k ^ 2 :=
    sum_congr rfl fun k hk => by simp only [dims, extCell_of_ne _ _ (ne_of_mem_erase hk)]
  rw [this]
  ring

/-- If `i` is extendable for a cell `μ` of dimension `∑ dᵢ - 1`, then
`∑ₖ (dim μₖ)² + (dim μᵢ + 1)² = ∑ₖ dₖ² + (dim μᵢ)²`. -/
private theorem sum_sq_dims_of_isExtendable {K : Cx N} {dd : Fin r → ℕ}
    {μ : Fin r → Finset (Fin (N + 1))} (hμ : IsCell K dd (∑ i, dd i - 1) μ)
    (hpos : 0 < ∑ i, dd i) {i : Fin r} (hi : IsExtendable K dd μ i) :
    ∑ k, dims μ k ^ 2 + (dims μ i + 1) ^ 2 = ∑ k, dd k ^ 2 + dims μ i ^ 2 := by
  obtain ⟨v, hv, hcv⟩ := hi
  have hne := hμ.1.nonempty
  have hcell : IsCell K dd (∑ i, dd i) (extCell μ i v) :=
    ⟨hcv, by rw [prodDim_extCell hne hv, hμ.2]; omega⟩
  obtain ⟨π, hπ⟩ := hcell.exists_perm_dims
  have : ∑ k, dims (extCell μ i v) k ^ 2 = ∑ k, dd k ^ 2 := by
    simp only [hπ]
    exact Equiv.sum_comp π (fun k => dd k ^ 2)
  rw [← sum_sq_dims_extCell hne hv, this]

/-- [paper, proof of Lemma 5.1] For a cell `μ` of codimension one in `Π_r^{d₁,…,d_r}(K)`, all
extendable indices have the same dimension `m`. -/
theorem dims_eq_of_isExtendable {K : Cx N} {dd : Fin r → ℕ} {μ : Fin r → Finset (Fin (N + 1))}
    (hμ : IsCell K dd (∑ i, dd i - 1) μ) (hpos : 0 < ∑ i, dd i) {i j : Fin r}
    (hi : IsExtendable K dd μ i) (hj : IsExtendable K dd μ j) : dims μ i = dims μ j := by
  have h1 := sum_sq_dims_of_isExtendable hμ hpos hi
  have h2 := sum_sq_dims_of_isExtendable hμ hpos hj
  nlinarith

/-- The only facets of `μ₁ × ⋯ × (μᵢ ∪ {v}) × ⋯ × μ_r` in the orbit of `μ` is `μ` itself, obtained
by deleting `v` from the `i`-th factor. -/
theorem eq_of_delFacet_extCell_eq_tupAct {K : Cx N} {dd : Fin r → ℕ}
    {μ : Fin r → Finset (Fin (N + 1))} (hμ : IsPiCell K dd μ) {i : Fin r} {v : Fin (N + 1)}
    (hv : v ∉ μ i) {j : Fin r} {w : Fin (N + 1)} (hw : w ∈ extCell μ i v j)
    {π : Equiv.Perm (Fin r)} (h : delFacet (extCell μ i v) j w = tupAct π μ) :
    j = i ∧ w = v ∧ π = 1 := by
  have hne := hμ.nonempty
  have hsub : ∀ a b, μ a ⊆ μ b → a = b := fun a b hab => by
    by_contra hab'
    obtain ⟨x, hx⟩ := hne a
    exact disjoint_left.1 (hμ.2.1 a b hab') hx (hab hx)
  have hk : ∀ k, delFacet (extCell μ i v) j w k = μ (π.symm k) := fun k => by
    rw [h, tupAct_apply]
  have hfix : ∀ k, k ≠ i → k ≠ j → π.symm k = k := fun k hki hkj => by
    have := hk k
    rw [delFacet_of_ne _ _ hkj, extCell_of_ne _ _ hki] at this
    exact (hsub _ _ this.le).symm
  have hji : j = i := by
    by_contra hji
    have := hk i
    rw [delFacet_of_ne _ _ (Ne.symm hji), extCell_self] at this
    have hi' : π.symm i = i := (hsub _ _ (by rw [← this]; exact subset_insert v (μ i))).symm
    rw [hi'] at this
    exact hv (by rw [← this]; exact mem_insert_self v (μ i))
  subst hji
  have hj' : π.symm j = j := by
    by_contra hne'
    exact hne' (π.symm.injective (hfix (π.symm j) hne' hne'))
  have hwv : w = v := by
    by_contra hwv
    have := hk j
    rw [delFacet_self, extCell_self, hj'] at this
    exact hv (by rw [← this]; exact mem_erase.2 ⟨Ne.symm hwv, mem_insert_self v (μ j)⟩)
  refine ⟨rfl, hwv, ?_⟩
  ext k
  have hs : π.symm k = k := by
    by_cases hkj : k = j
    · rw [hkj, hj']
    · exact hfix k hkj hkj
  have := π.apply_symm_apply k
  rw [hs] at this
  rw [this, Equiv.Perm.one_apply]

/-- [paper, (eq:coboundary)] The value of `δ c_μ` on the extension of `μ` at `i` by `v` is the
incidence sign `[μ₁ × ⋯ × σᵢ × ⋯ × μ_r : μ] = ±1`. -/
theorem cobdry_orbitCochain_extCell {K : Cx N} {dd : Fin r → ℕ}
    {μ : Fin r → Finset (Fin (N + 1))} (hμ : IsPiCell K dd μ) (d : ℕ) {i : Fin r}
    {v : Fin (N + 1)} (hv : v ∉ μ i) (hν : IsPiCell K dd (extCell μ i v)) :
    cobdry K dd (orbitCochain d μ) (extCell μ i v) = incid (extCell μ i v) i v := by
  have hterm : ∀ j w, w ∈ extCell μ i v j → ¬ (j = i ∧ w = v) →
      orbitCochain d μ (delFacet (extCell μ i v) j w) = 0 := fun j w hw hne =>
    orbitCochain_of_forall_ne d fun π hπ =>
      hne ⟨(eq_of_delFacet_extCell_eq_tupAct hμ hv hw hπ.symm).1,
        (eq_of_delFacet_extCell_eq_tupAct hμ hv hw hπ.symm).2.1⟩
  have h2 : 2 ≤ #(extCell μ i v i) := by
    rw [extCell_self, card_insert_of_notMem hv]
    have := (hμ.nonempty i).card_pos
    omega
  have hvmem : v ∈ extCell μ i v i := by
    rw [extCell_self]
    exact mem_insert_self v (μ i)
  simp only [cobdry]
  rw [ite_eq_left hν]
  rw [sum_eq_single i (fun j _ hji => ?_) (fun hi => absurd (mem_univ i) hi)]
  · rw [sum_eq_single v (fun w hw hwv => ?_) (fun hv' => absurd hvmem hv')]
    · rw [ite_eq_left h2, delFacet_extCell μ i hv, orbitCochain_self hμ, mul_one]
    · rw [hterm i w hw fun h => hwv h.2, mul_zero, ite_self]
  · exact sum_eq_zero fun w hw => by rw [hterm j w hw fun h => hji h.1, mul_zero, ite_self]

/-- `δ c_μ` vanishes on every cell that is not in the orbit of an extension of `μ`. -/
theorem cobdry_orbitCochain_eq_zero_of_forall {K : Cx N} {dd : Fin r → ℕ}
    {μ : Fin r → Finset (Fin (N + 1))} (d : ℕ) {ν : Fin r → Finset (Fin (N + 1))}
    (h : ∀ (π : Equiv.Perm (Fin r)) (i : Fin r) (v : Fin (N + 1)), v ∉ μ i →
      ν ≠ tupAct π (extCell μ i v)) :
    cobdry K dd (orbitCochain d μ) ν = 0 := by
  by_cases hν : IsPiCell K dd ν
  · simp only [cobdry]
    rw [ite_eq_left hν]
    refine sum_eq_zero fun j _ => sum_eq_zero fun w hw => ?_
    rw [orbitCochain_of_forall_ne d, mul_zero, ite_self]
    intro π hπ
    have hk : ∀ k, μ (π.symm k) = delFacet ν j w k := fun k => by rw [← hπ, tupAct_apply]
    refine h π (π.symm j) w ?_ ?_
    · rw [hk j, delFacet_self]
      exact notMem_erase w (ν j)
    · funext k
      rw [tupAct_apply]
      by_cases hkj : k = j
      · subst hkj
        rw [extCell_self, hk k, delFacet_self, insert_erase hw]
      · rw [extCell_of_ne _ _ (fun h' => hkj (π.symm.injective h')), hk k,
          delFacet_of_ne _ _ hkj]
  · simp only [cobdry]
    rw [ite_eq_right hν]

/-- [paper, proof of Lemma 5.1] If no index of `μ` is extendable, then `δ c_μ = 0`. -/
theorem cobdry_orbitCochain_eq_zero {K : Cx N} {dd : Fin r → ℕ}
    {μ : Fin r → Finset (Fin (N + 1))} (d : ℕ) (h : ∀ i, ¬ IsExtendable K dd μ i) :
    cobdry K dd (orbitCochain d μ) = 0 := by
  funext ν
  rw [Pi.zero_apply]
  by_cases hν : IsPiCell K dd ν
  · refine cobdry_orbitCochain_eq_zero_of_forall d fun π i v hv hνeq => h i ⟨v, hv, ?_⟩
    rw [← isPiCell_tupAct_iff π, ← hνeq]
    exact hν
  · simp only [cobdry]
    rw [ite_eq_right hν]

/-- An equivariant cochain that vanishes off the orbit of the cell `μ` is `e(μ) • c_μ`. -/
theorem eq_smul_orbitCochain {K : Cx N} {dd : Fin r → ℕ} {μ : Fin r → Finset (Fin (N + 1))}
    (hμ : IsPiCell K dd μ) {d : ℕ} {e : Cochain r N} (he : IsEquivariant d e)
    (hsupp : ∀ ν, (∀ π : Equiv.Perm (Fin r), tupAct π μ ≠ ν) → e ν = 0) :
    e = e μ • orbitCochain d μ := by
  funext ν
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases hex : ∃ π : Equiv.Perm (Fin r), tupAct π μ = ν
  · obtain ⟨π, rfl⟩ := hex
    rw [he π μ, orbitCochain_tupAct hμ, mul_comm]
  · simp only [not_exists] at hex
    rw [hsupp ν hex, orbitCochain_of_forall_ne d hex, mul_zero]

end AdmissiblePrescribable

end
