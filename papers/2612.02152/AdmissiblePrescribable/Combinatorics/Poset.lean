module

public import AdmissiblePrescribable.Statement
public import TopComb.Combinatorics.Tuple

@[expose] public section

/-!
# The poset `Q` and the dimension of `𝓗` (Blueprint §3.2, Lemma 3.5)

Recall that `Q dd` consists of the `φ : Fin r → Fin (r + 1)` with values in `{0, 1}` (the paper's
`{1, 2}`) that lie above some `σ • φ₀`. We prove:

* equivariance of `Pre`, `P`, `Q`, `Qlt` under `tupAct`;
* `phi0 dd i = 0 ↔ dd i = k₁` (`phi0_eq_zero_iff`);
* Lemma 3.2 (`mem_Q_iff`, `bijOn_ofSet`, `pre_ofSet_iff`, `tupAct_ofSet`): `Q dd` corresponds
  to the subsets `S` of `Fin r` with `#S ≤ s dd`, via `S ↦ ofSet S` (`1` on `S`, `0` off `S`) with
  inverse `φ ↦ oneSet φ = {i | φ i = 1}`, order-reversingly and equivariantly;
* Lemma 3.3 (`card_chain_le`, `exists_chain`): chains in `Q_{≺1̂}` have at most `s dd` elements,
  and there is one with exactly `s dd` elements if `s dd ≥ 1`;
* Lemma 3.5 (`dimX_eq`, `dimY_eq`, `cellDim_eq`, `cellDim_eq_sum_dhat`): the dimension of `𝓗`.

Monotonicity of `dd` is not needed for any of these statements.
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable
open TopComb

variable {r : ℕ}

/-! ### Equivariance -/

section Equivariance

variable {dd : Fin r → ℕ} {φ ψ : Fin r → Fin (r + 1)}

@[simp] theorem pre_tupAct_iff (σ : Equiv.Perm (Fin r)) :
    Pre (tupAct σ φ) (tupAct σ ψ) ↔ Pre φ ψ := by
  simp only [Pre, tupAct_apply]
  exact ⟨fun h i => by simpa using h (σ i), fun h _ => h _⟩

theorem tupAct_mem_P (σ : Equiv.Perm (Fin r)) (h : φ ∈ P dd) : tupAct σ φ ∈ P dd := by
  obtain ⟨τ, hτ⟩ := h
  exact ⟨σ * τ, by rw [tupAct_mul]; exact (pre_tupAct_iff σ).2 hτ⟩

theorem tupAct_mem_Q (σ : Equiv.Perm (Fin r)) (h : φ ∈ Q dd) : tupAct σ φ ∈ Q dd :=
  ⟨tupAct_mem_P σ h.1, fun _ => h.2 _⟩

@[simp] theorem tupAct_mem_Q_iff (σ : Equiv.Perm (Fin r)) : tupAct σ φ ∈ Q dd ↔ φ ∈ Q dd :=
  ⟨fun h => by simpa using tupAct_mem_Q σ.symm h, tupAct_mem_Q σ⟩

@[simp] theorem tupAct_top (σ : Equiv.Perm (Fin r)) :
    tupAct σ (top : Fin r → Fin (r + 1)) = top :=
  rfl

@[simp] theorem tupAct_eq_top_iff (σ : Equiv.Perm (Fin r)) : tupAct σ φ = top ↔ φ = top :=
  ⟨fun h => (tupAct_inj σ).1 (h.trans (tupAct_top σ).symm), fun h => h ▸ tupAct_top σ⟩

theorem tupAct_mem_Qlt (σ : Equiv.Perm (Fin r)) (h : φ ∈ Qlt dd) : tupAct σ φ ∈ Qlt dd :=
  ⟨tupAct_mem_Q σ h.1, by rw [Ne, tupAct_eq_top_iff]; exact h.2⟩

@[simp] theorem tupAct_mem_Qlt_iff (σ : Equiv.Perm (Fin r)) :
    tupAct σ φ ∈ Qlt dd ↔ φ ∈ Qlt dd :=
  ⟨fun h => by simpa using tupAct_mem_Qlt σ.symm h, tupAct_mem_Qlt σ⟩

end Equivariance

/-! ### `φ₀` -/

/-- `φ₀(i)` is minimal (the paper's value `1`) iff `dd i = k₁`. -/
theorem phi0_eq_zero_iff {dd : Fin r → ℕ} {i : Fin r} : phi0 dd i = 0 ↔ dd i = k1 dd := by
  rw [eq_k1_iff i, Fin.ext_iff]
  simp [phi0, filter_eq_empty_iff]

theorem one_le_phi0_iff {dd : Fin r → ℕ} {i : Fin r} : 1 ≤ (phi0 dd i : ℕ) ↔ dd i ≠ k1 dd := by
  rw [Ne, ← phi0_eq_zero_iff, Fin.ext_iff, Fin.val_zero]
  omega

/-! ### Lemma 3.2: the structure of `Q` -/

/-- `S_φ = {i | φ i = 1}`, the paper's `φ⁻¹(2)` (Blueprint Lemma 3.2). -/
def oneSet (φ : Fin r → Fin (r + 1)) : Finset (Fin r) :=
  {i | (φ i : ℕ) = 1}

/-- The `{0, 1}`-valued tuple that is `1` on `S` and `0` off `S` (the paper's `2` and `1`); the
inverse of `φ ↦ S_φ` in Blueprint Lemma 3.2. -/
def ofSet (S : Finset (Fin r)) (i : Fin r) : Fin (r + 1) :=
  ⟨if i ∈ S then 1 else 0, by have := i.isLt; split <;> omega⟩

section OfSet

variable {dd : Fin r → ℕ} {φ ψ : Fin r → Fin (r + 1)} {S T : Finset (Fin r)}

@[simp] theorem val_ofSet (S : Finset (Fin r)) (i : Fin r) :
    (ofSet S i : ℕ) = if i ∈ S then 1 else 0 :=
  rfl

@[simp] theorem mem_oneSet {i : Fin r} : i ∈ oneSet φ ↔ (φ i : ℕ) = 1 := by
  simp [oneSet]

theorem val_ofSet_le_one (S : Finset (Fin r)) (i : Fin r) : (ofSet S i : ℕ) ≤ 1 := by
  rw [val_ofSet]
  split <;> omega

@[simp] theorem oneSet_ofSet (S : Finset (Fin r)) : oneSet (ofSet S) = S := by
  ext i
  simp only [mem_oneSet, val_ofSet]
  split <;> simp_all

theorem ofSet_oneSet (h : ∀ i, (φ i : ℕ) ≤ 1) : ofSet (oneSet φ) = φ := by
  funext i
  ext
  simp only [val_ofSet, mem_oneSet]
  have := h i
  split <;> omega

theorem ofSet_injective : Function.Injective (ofSet : Finset (Fin r) → Fin r → Fin (r + 1)) :=
  fun S T h => by rw [← oneSet_ofSet S, h, oneSet_ofSet]

@[simp] theorem ofSet_inj : ofSet S = ofSet T ↔ S = T :=
  ofSet_injective.eq_iff

@[simp] theorem ofSet_empty : ofSet (∅ : Finset (Fin r)) = top := by
  funext i
  ext
  simp [top]

@[simp] theorem ofSet_eq_top_iff : ofSet S = top ↔ S = ∅ := by
  rw [← ofSet_empty, ofSet_inj]

/-- Lemma 3.2, order: `ofSet` is order-reversing, `ofSet S ⪯ ofSet T ↔ T ⊆ S`. -/
theorem pre_ofSet_iff : Pre (ofSet S) (ofSet T) ↔ T ⊆ S := by
  simp only [Pre, Fin.le_iff_val_le_val, val_ofSet]
  constructor
  · intro h i hi
    have := h i
    by_contra hS
    simp only [hi, hS, ite_true, ite_false] at this
    omega
  · intro h i
    by_cases hT : i ∈ T
    · simp [hT, h hT]
    · simp [hT]

/-- For `{0, 1}`-valued `φ, ψ`: `φ ⪯ ψ ↔ S_ψ ⊆ S_φ` (Blueprint Lemma 3.2). -/
theorem pre_iff_oneSet_subset (hφ : ∀ i, (φ i : ℕ) ≤ 1) (hψ : ∀ i, (ψ i : ℕ) ≤ 1) :
    Pre φ ψ ↔ oneSet ψ ⊆ oneSet φ := by
  rw [← pre_ofSet_iff, ofSet_oneSet hφ, ofSet_oneSet hψ]

/-- Lemma 3.2, equivariance: `σ • ofSet S = ofSet (σ S)`. -/
theorem tupAct_ofSet (σ : Equiv.Perm (Fin r)) (S : Finset (Fin r)) :
    tupAct σ (ofSet S) = ofSet (S.map σ.toEmbedding) := by
  funext i
  ext
  simp [mem_map_equiv]

/-- Lemma 3.2, equivariance: `S_{σ • φ} = σ (S_φ)`. -/
theorem oneSet_tupAct (σ : Equiv.Perm (Fin r)) (φ : Fin r → Fin (r + 1)) :
    oneSet (tupAct σ φ) = (oneSet φ).map σ.toEmbedding := by
  ext i
  simp [mem_map_equiv]

/-- **Lemma 3.2** (structure of `Q`): `φ ∈ Q` iff `φ` is `{0, 1}`-valued and takes the value `1`
(the paper's `2`) at most `s` times. -/
theorem mem_Q_iff : φ ∈ Q dd ↔ (∀ i, (φ i : ℕ) ≤ 1) ∧ #(oneSet φ) ≤ s dd := by
  constructor
  · rintro ⟨⟨σ, hσ⟩, h1⟩
    refine ⟨h1, exists_perm_mapsTo_iff.1 ⟨σ.symm, fun i hi => ?_⟩⟩
    rw [mem_oneSet] at hi
    rw [mem_filter, ← one_le_phi0_iff]
    have := Fin.le_iff_val_le_val.1 (hσ i)
    rw [tupAct_apply] at this
    exact ⟨mem_univ _, by omega⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨π, hπ⟩ := exists_perm_mapsTo_iff.2 h2
    refine ⟨⟨π.symm, fun i => ?_⟩, h1⟩
    rw [tupAct_apply, Equiv.symm_symm, Fin.le_iff_val_le_val]
    by_cases hi : (φ i : ℕ) = 1
    · have := (mem_filter.1 (hπ i (mem_oneSet.2 hi))).2
      rw [← one_le_phi0_iff] at this
      omega
    · have := h1 i
      omega

theorem ofSet_mem_Q_iff : ofSet S ∈ Q dd ↔ #S ≤ s dd := by
  rw [mem_Q_iff, oneSet_ofSet]
  exact and_iff_right (val_ofSet_le_one S)

theorem ofSet_mem_Qlt_iff : ofSet S ∈ Qlt dd ↔ S.Nonempty ∧ #S ≤ s dd := by
  change ofSet S ∈ Q dd ∧ ofSet S ≠ top ↔ _
  rw [ofSet_mem_Q_iff, Ne, ofSet_eq_top_iff, ← not_nonempty_iff_eq_empty, not_not]
  exact and_comm

theorem mem_Qlt_iff : φ ∈ Qlt dd ↔ (∀ i, (φ i : ℕ) ≤ 1) ∧ (oneSet φ).Nonempty ∧
    #(oneSet φ) ≤ s dd := by
  constructor
  · intro h
    have h' := mem_Q_iff.1 h.1
    rw [← ofSet_oneSet h'.1, ofSet_mem_Qlt_iff] at h
    exact ⟨h'.1, h⟩
  · rintro ⟨h1, h2⟩
    rw [← ofSet_oneSet h1, ofSet_mem_Qlt_iff]
    exact h2

theorem top_mem_Q (dd : Fin r → ℕ) : (top : Fin r → Fin (r + 1)) ∈ Q dd := by
  rw [← ofSet_empty, ofSet_mem_Q_iff, card_empty]
  exact Nat.zero_le _

/-- **Lemma 3.2** (structure of `Q`): `S ↦ ofSet S` is a bijection from `{S | #S ≤ s}` onto
`Q`. -/
theorem bijOn_ofSet (dd : Fin r → ℕ) :
    Set.BijOn ofSet {S : Finset (Fin r) | #S ≤ s dd} (Q dd) :=
  ⟨fun _ hS => ofSet_mem_Q_iff.2 hS, ofSet_injective.injOn, fun φ hφ =>
    ⟨oneSet φ, (mem_Q_iff.1 hφ).2, ofSet_oneSet (mem_Q_iff.1 hφ).1⟩⟩

/-- **Lemma 3.2** for `Q_{≺1̂}`: `S ↦ ofSet S` is a bijection from `{S | 1 ≤ #S ≤ s}` onto
`Q_{≺1̂}`. -/
theorem bijOn_ofSet_Qlt (dd : Fin r → ℕ) :
    Set.BijOn ofSet {S : Finset (Fin r) | S.Nonempty ∧ #S ≤ s dd} (Qlt dd) :=
  ⟨fun _ hS => ofSet_mem_Qlt_iff.2 hS, ofSet_injective.injOn, fun φ hφ =>
    ⟨oneSet φ, (mem_Qlt_iff.1 hφ).2, ofSet_oneSet (mem_Qlt_iff.1 hφ).1⟩⟩

end OfSet

/-! ### Lemma 3.3: chains -/

section Chains

variable {dd : Fin r → ℕ}

/-- **Lemma 3.3**: a chain in `Q_{≺1̂}` has at most `s` elements. -/
theorem card_chain_le {τ : Finset (Fin r → Fin (r + 1))} (hτ : ∀ φ ∈ τ, φ ∈ Qlt dd)
    (hc : ∀ φ ∈ τ, ∀ ψ ∈ τ, Pre φ ψ ∨ Pre ψ φ) : #τ ≤ s dd := by
  have key : #τ ≤ #(Icc 1 (s dd)) := by
    refine card_le_card_of_injOn (fun φ => #(oneSet φ)) (fun φ hφ => ?_) (fun φ hφ ψ hψ h => ?_)
    · obtain ⟨-, h2, h3⟩ := mem_Qlt_iff.1 (hτ φ hφ)
      exact mem_Icc.2 ⟨h2.card_pos, h3⟩
    · have hφ1 := (mem_Qlt_iff.1 (hτ φ hφ)).1
      have hψ1 := (mem_Qlt_iff.1 (hτ ψ hψ)).1
      have h : #(oneSet φ) = #(oneSet ψ) := h
      rw [← ofSet_oneSet hφ1, ← ofSet_oneSet hψ1, ofSet_inj]
      rcases hc φ hφ ψ hψ with hp | hp
      · rw [pre_iff_oneSet_subset hφ1 hψ1] at hp
        exact (eq_of_subset_of_card_le hp h.le).symm
      · rw [pre_iff_oneSet_subset hψ1 hφ1] at hp
        exact eq_of_subset_of_card_le hp h.ge
  simpa using key

/-- For `j ≤ r`, the initial segment `{i | i < j}` of `Fin r` has `j` elements. -/
theorem card_initSeg {j : ℕ} (hj : j ≤ r) : #{i : Fin r | (i : ℕ) < j} = j := by
  rw [Fin.card_filter_val_lt]
  omega

/-- **Lemma 3.3**: if `s ≥ 1`, there is a chain in `Q_{≺1̂}` with exactly `s` elements, namely
the `ofSet {i | i < j}` for `1 ≤ j ≤ s`. -/
theorem exists_chain (hs : 1 ≤ s dd) :
    ∃ τ : Finset (Fin r → Fin (r + 1)), τ.Nonempty ∧ (∀ φ ∈ τ, φ ∈ Qlt dd) ∧
      (∀ φ ∈ τ, ∀ ψ ∈ τ, Pre φ ψ ∨ Pre ψ φ) ∧ #τ = s dd := by
  have hsr := s_le dd
  let I : ℕ → Finset (Fin r) := fun j => {i : Fin r | (i : ℕ) < j}
  have hI : ∀ j ∈ Icc 1 (s dd), #(I j) = j := fun j hj =>
    card_initSeg ((mem_Icc.1 hj).2.trans hsr)
  have hinj : Set.InjOn (fun j => ofSet (I j)) (Icc 1 (s dd) : Set ℕ) := by
    intro j hj j' hj' h
    simp only [ofSet_inj] at h
    rw [← hI j hj, ← hI j' hj', h]
  refine ⟨(Icc 1 (s dd)).image fun j => ofSet (I j), ?_, ?_, ?_, ?_⟩
  · exact (nonempty_Icc.2 hs).image _
  · simp only [mem_image]
    rintro _ ⟨j, hj, rfl⟩
    rw [ofSet_mem_Qlt_iff, ← card_pos, hI j hj]
    exact ⟨(mem_Icc.1 hj).1, (mem_Icc.1 hj).2⟩
  · simp only [mem_image]
    rintro _ ⟨j, -, rfl⟩ _ ⟨j', -, rfl⟩
    simp only [pre_ofSet_iff]
    rcases le_total j j' with h | h
    · exact Or.inr fun i hi => by simp only [I, mem_filter] at hi ⊢; exact ⟨hi.1, by omega⟩
    · exact Or.inl fun i hi => by simp only [I, mem_filter] at hi ⊢; exact ⟨hi.1, by omega⟩
  · rw [card_image_of_injOn hinj]
    simp

end Chains

/-! ### Lemma 3.5: the dimension of `𝓗` -/

/-- The `i`-th block `{v | v / (k + 1) = i}` of `k + 1` consecutive vertices has `k + 1`
elements, provided it fits into `{0, …, N}`. -/
theorem card_block {N k i : ℕ} (h : (i + 1) * (k + 1) ≤ N + 1) :
    #{v : Fin (N + 1) | (v : ℕ) / (k + 1) = i} = k + 1 := by
  rw [add_one_mul] at h
  refine Eq.trans ?_ (card_range (k + 1))
  symm
  refine card_bij (fun j hj => (⟨i * (k + 1) + j, by rw [mem_range] at hj; omega⟩ :
    Fin (N + 1))) (fun j hj => ?_) (fun j _ j' _ hjj => ?_) (fun v hv => ?_)
  · rw [mem_range] at hj
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    simp only
    rw [add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos k), Nat.div_eq_of_lt hj, zero_add]
  · simp only [Fin.mk.injEq] at hjj
    omega
  · rw [mem_filter] at hv
    refine ⟨(v : ℕ) % (k + 1), mem_range.2 (Nat.mod_lt _ (Nat.succ_pos k)), ?_⟩
    ext
    simp only
    rw [← hv.2]
    exact Nat.div_add_mod' _ _

/-- The dimension of the cell structure of `X_{N,k}` is `r k` when `r (k + 1) ≤ N + 1`
(Blueprint Lemma 3.5). -/
theorem dimX_eq {N k : ℕ} (h : r * (k + 1) ≤ N + 1) : dimX r N k = r * k := by
  classical
  let block : Fin r → Finset (Fin (N + 1)) := fun i => {v | (v : ℕ) / (k + 1) = i}
  have hblock : ∀ i, #(block i) = k + 1 := fun i =>
    card_block ((Nat.mul_le_mul_right (k + 1) i.isLt).trans h)
  have hdisj : ∀ i j, i ≠ j → Disjoint (block i) (block j) := fun i j hij =>
    disjoint_filter.2 fun _ _ h1 h2 => hij (Fin.ext (h1.symm.trans h2))
  have hmem : ∀ i, (block i).Nonempty ∧ #(block i) ≤ k + 1 := fun i =>
    ⟨card_pos.1 (by rw [hblock]; omega), (hblock i).le⟩
  have hsum : ∑ i, ((#(block i) : ℤ) - 1) = r * k := by
    simp [hblock]
  simp only [dimX]
  split_ifs with hne
  · apply le_antisymm
    · refine sup'_le _ _ fun σ hσ => ?_
      rw [mem_filter] at hσ
      calc ∑ i, ((#(σ i) : ℤ) - 1) ≤ ∑ _i : Fin r, (k : ℤ) :=
            sum_le_sum fun i _ => by have := (hσ.2.1 i).2; omega
        _ = r * k := by simp
    · rw [← hsum]
      exact le_sup' (fun σ : Fin r → Finset (Fin (N + 1)) => ∑ i, ((#(σ i) : ℤ) - 1))
        (mem_filter.2 ⟨mem_univ _, hmem, hdisj⟩)
  · exact absurd ⟨block, mem_filter.2 ⟨mem_univ _, hmem, hdisj⟩⟩ hne

/-- The dimension of the order complex `Δ(Q_{≺1̂})` is `s - 1`; this is `-1` (the empty complex)
when `s = 0` (Blueprint Lemma 3.5, via Lemma 3.3). -/
theorem dimY_eq (dd : Fin r → ℕ) : dimY dd = (s dd : ℤ) - 1 := by
  classical
  simp only [dimY]
  split_ifs with hne
  · have hs : 1 ≤ s dd := by
      obtain ⟨τ, hτ⟩ := hne
      rw [mem_filter] at hτ
      have := card_chain_le hτ.2.2.1 hτ.2.2.2
      have := hτ.2.1.card_pos
      omega
    apply le_antisymm
    · refine sup'_le _ _ fun τ hτ => ?_
      rw [mem_filter] at hτ
      have := card_chain_le hτ.2.2.1 hτ.2.2.2
      omega
    · obtain ⟨τ, h1, h2, h3, h4⟩ := exists_chain hs
      calc (s dd : ℤ) - 1 = (#τ : ℤ) - 1 := by rw [h4]
        _ ≤ _ := le_sup' (fun τ : Finset (Fin r → Fin (r + 1)) => (#τ : ℤ) - 1)
          (mem_filter.2 ⟨mem_univ _, h1, h2, h3⟩)
  · by_contra hs
    obtain ⟨τ, h1, h2, h3, -⟩ := exists_chain (dd := dd) (by omega)
    exact hne ⟨τ, mem_filter.2 ⟨mem_univ _, h1, h2, h3⟩⟩

/-- **Lemma 3.5** (dimension): if `r (k₁ + 1) ≤ N + 1`, then `dim 𝓗 = r k₁ + s`. -/
theorem cellDim_eq {N : ℕ} {dd : Fin r → ℕ} (h : r * (k1 dd + 1) ≤ N + 1) :
    cellDim r N dd = ((r * k1 dd + s dd : ℕ) : ℤ) := by
  rw [cellDim, dimX_eq h, dimY_eq]
  push_cast
  ring

/-- **Lemma 3.5** (dimension): if `r (k₁ + 1) ≤ N + 1`, then `dim 𝓗 = ∑ᵢ d̂ᵢ`. -/
theorem cellDim_eq_sum_dhat {N : ℕ} {dd : Fin r → ℕ} (h : r * (k1 dd + 1) ≤ N + 1) :
    cellDim r N dd = ((∑ i, dhat dd i : ℕ) : ℤ) := by
  rw [cellDim_eq h, sum_dhat]

/-- **Lemma 3.5** under the hypotheses of Theorem 1.3: if all `dᵢ ≤ d` and `r (d + 2) ≤ N`, then
`dim 𝓗 = ∑ᵢ d̂ᵢ`. -/
theorem cellDim_eq_sum_dhat_of_le {N d : ℕ} {dd : Fin r → ℕ} (hle : ∀ i, dd i ≤ d)
    (hN : r * (d + 2) ≤ N) : cellDim r N dd = ((∑ i, dhat dd i : ℕ) : ℤ) := by
  refine cellDim_eq_sum_dhat ?_
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    simp
  · have hk : k1 dd + 1 ≤ d + 2 := by
      have := (k1_le dd ⟨0, hr⟩).trans (hle _)
      omega
    have := Nat.mul_le_mul_left r hk
    omega

end AdmissiblePrescribable

end
