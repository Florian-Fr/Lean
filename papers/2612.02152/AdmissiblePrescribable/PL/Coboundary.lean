module

public import AdmissiblePrescribable.PL.Cochain

@[expose] public section

/-!
# The cellular coboundary of `Π_r^{d₁,…,d_r}(K)`

`δ c = c ∘ ∂` [paper, §5], for the cellular boundary of the product cells:
`∂(μ₁ × ⋯ × μ_r) = ∑ᵢ (-1)^{dim μ₁ + ⋯ + dim μᵢ₋₁} μ₁ × ⋯ × ∂μᵢ × ⋯ × μ_r` and
`∂[v₀, …, v_m] = ∑ⱼ (-1)^j [v₀, …, v̂ⱼ, …, v_m]` for `m ≥ 1` (`∂` of a vertex is `0`).
So `(δ c)(ν) = ∑_{(i, v)} incid ν i v · c (delFacet ν i v)` over the vertices `v` of factors
`νᵢ` of dimension `≥ 1`, where `delFacet ν i v` deletes `v` from `νᵢ` and
`incid ν i v = (-1)^{dim ν₁ + ⋯ + dim νᵢ₋₁ + pos(v)}`, `pos(v)` the position of `v` in `νᵢ`
(from `0`).

Sanity checks of the sign conventions, proved here:
* `IsEquivariant.cobdry`: `∂` commutes with the twisted action of `𝔖_r` on cells, so `δ` maps
  `C^m_{𝔖_r}(Π; ±ℤ)` to `C^{m+1}_{𝔖_r}(Π; ±ℤ)`;
* `cobdry_cobdry`: `δ ∘ δ = 0`.

`IsEqCoboundary K dd d m φ` (`φ = δ c` for an equivariant `m`-cochain `c`) is the vanishing of
`[φ] ∈ H^{m+1}_{𝔖_r}(Π; ±ℤ)`, as the cohomology of this cochain complex [tom Dieck, II.3].
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable

variable {r N : ℕ}

/-- The position (from `0`) of `v` in the increasing enumeration of `s`. -/
def vpos (s : Finset (Fin (N + 1))) (v : Fin (N + 1)) : ℕ :=
  #(s.filter (· < v))

/-- The incidence number `[ν : delFacet ν i v] = (-1)^{dim ν₁ + ⋯ + dim νᵢ₋₁ + pos(v)}`. -/
def incid (ν : Fin r → Finset (Fin (N + 1))) (i : Fin r) (v : Fin (N + 1)) : ℤ :=
  (-1) ^ ((∑ k ∈ univ.filter (· < i), dims ν k) + vpos (ν i) v)

/-- The facet of `ν` obtained by deleting the vertex `v` from the factor `νᵢ`. -/
def delFacet (ν : Fin r → Finset (Fin (N + 1))) (i : Fin r) (v : Fin (N + 1)) :
    Fin r → Finset (Fin (N + 1)) :=
  Function.update ν i ((ν i).erase v)

open scoped Classical in
/-- The coboundary `(δ c)(ν) = c(∂ν)` on the cells `ν` of `Π_r^{d₁,…,d_r}(K)`, and `0` off them. -/
def cobdry (K : Cx N) (dd : Fin r → ℕ) (c : Cochain r N) : Cochain r N := fun ν =>
  if IsPiCell K dd ν then
    ∑ i, ∑ v ∈ ν i, if 2 ≤ #(ν i) then incid ν i v * c (delFacet ν i v) else 0
  else 0

/-- `φ = δ c` for some equivariant `m`-cochain `c`: the class of the `(m+1)`-cochain `φ` vanishes
in `H^{m+1}_{𝔖_r}(Π_r^{d₁,…,d_r}(K); ±ℤ)`. -/
def IsEqCoboundary (K : Cx N) (dd : Fin r → ℕ) (d m : ℕ) (φ : Cochain r N) : Prop :=
  ∃ c : Cochain r N, IsCochain K dd m c ∧ IsEquivariant d c ∧ φ = cobdry K dd c

/-! ### Linearity -/

theorem cobdry_zero (K : Cx N) (dd : Fin r → ℕ) : cobdry K dd (0 : Cochain r N) = 0 := by
  funext ν
  simp [cobdry]

theorem cobdry_add (K : Cx N) (dd : Fin r → ℕ) (c c' : Cochain r N) :
    cobdry K dd (c + c') = cobdry K dd c + cobdry K dd c' := by
  funext ν
  simp only [cobdry, Pi.add_apply]
  split_ifs
  · rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  · simp

theorem cobdry_sub (K : Cx N) (dd : Fin r → ℕ) (c c' : Cochain r N) :
    cobdry K dd (c - c') = cobdry K dd c - cobdry K dd c' := by
  funext ν
  simp only [cobdry, Pi.sub_apply]
  split_ifs
  · rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  · simp

theorem cobdry_smul (K : Cx N) (dd : Fin r → ℕ) (a : ℤ) (c : Cochain r N) :
    cobdry K dd (a • c) = a • cobdry K dd c := by
  funext ν
  simp only [cobdry, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  · simp

/-! ### Facets -/

theorem delFacet_apply (ν : Fin r → Finset (Fin (N + 1))) (i j : Fin r) (v : Fin (N + 1)) :
    delFacet ν i v j = if j = i then (ν i).erase v else ν j := by
  simp [delFacet, Function.update_apply]

@[simp]
theorem delFacet_self (ν : Fin r → Finset (Fin (N + 1))) (i : Fin r) (v : Fin (N + 1)) :
    delFacet ν i v i = (ν i).erase v := by
  simp [delFacet]

theorem delFacet_of_ne (ν : Fin r → Finset (Fin (N + 1))) {i j : Fin r} (v : Fin (N + 1))
    (h : j ≠ i) : delFacet ν i v j = ν j := by
  simp [delFacet, h]

theorem delFacet_subset (ν : Fin r → Finset (Fin (N + 1))) (i j : Fin r) (v : Fin (N + 1)) :
    delFacet ν i v j ⊆ ν j := by
  rw [delFacet_apply]
  split_ifs with h
  · subst h
    exact erase_subset _ _
  · exact Subset.rfl

theorem delFacet_comm (ν : Fin r → Finset (Fin (N + 1))) (i i' : Fin r) (v v' : Fin (N + 1)) :
    delFacet (delFacet ν i v) i' v' = delFacet (delFacet ν i' v') i v := by
  by_cases h : i = i'
  · subst h
    simp only [delFacet, Function.update_idem, Function.update_self, erase_right_comm]
  · simp only [delFacet, Function.update_of_ne h, Function.update_of_ne (Ne.symm h)]
    exact Function.update_comm h _ _ _

theorem delFacet_tupAct (π : Equiv.Perm (Fin r)) (ν : Fin r → Finset (Fin (N + 1))) (j : Fin r)
    (v : Fin (N + 1)) : delFacet (tupAct π ν) (π j) v = tupAct π (delFacet ν j v) := by
  funext k
  by_cases hk : k = π j
  · subst hk
    simp
  · have : π.symm k ≠ j := fun h => hk (by rw [← h]; simp)
    rw [delFacet_of_ne _ _ hk, tupAct_apply, tupAct_apply, delFacet_of_ne _ _ this]

theorem dims_delFacet {ν : Fin r → Finset (Fin (N + 1))} {i : Fin r} {v : Fin (N + 1)}
    (hv : v ∈ ν i) : dims (delFacet ν i v) = Function.update (dims ν) i (dims ν i - 1) := by
  funext k
  by_cases hk : k = i
  · subst hk
    simp [dims, card_erase_of_mem hv]
  · simp [dims, delFacet_of_ne _ _ hk, hk]

theorem IsPiCell.delFacet {K : Cx N} {dd : Fin r → ℕ} {ν : Fin r → Finset (Fin (N + 1))}
    (h : IsPiCell K dd ν) {i : Fin r} {v : Fin (N + 1)} (hi : 2 ≤ #(ν i)) :
    IsPiCell K dd (delFacet ν i v) := by
  obtain ⟨hf, hd, hfit⟩ := h
  refine ⟨fun j => ?_, fun j k hjk => (hd j k hjk).mono (delFacet_subset ν i j v)
    (delFacet_subset ν i k v), hfit.mono (fun j => card_le_card (delFacet_subset ν i j v)) le_rfl⟩
  by_cases hj : j = i
  · subst hj
    rw [delFacet_self]
    refine K.down_closed _ (hf j) _ (erase_subset _ _) ?_
    rw [← card_pos]
    have := pred_card_le_card_erase (s := ν j) (a := v)
    omega
  · rw [delFacet_of_ne _ _ hj]
    exact hf j

theorem prodDim_delFacet {ν : Fin r → Finset (Fin (N + 1))} {i : Fin r} {v : Fin (N + 1)}
    (hv : v ∈ ν i) (hi : 2 ≤ #(ν i)) : prodDim (delFacet ν i v) + 1 = prodDim ν := by
  unfold prodDim
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_univ i)]
  have h1 : ∑ x ∈ univ.erase i, dims (delFacet ν i v) x = ∑ x ∈ univ.erase i, dims ν x :=
    sum_congr rfl fun k hk => by
      rw [dims_delFacet hv, Function.update_of_ne (ne_of_mem_erase hk)]
  rw [h1, dims_delFacet hv, Function.update_self]
  simp only [dims]
  omega

/-- `δ` raises the degree: it maps `m`-cochains to `(m+1)`-cochains. -/
theorem IsCochain.cobdry {K : Cx N} {dd : Fin r → ℕ} {m : ℕ} {c : Cochain r N}
    (h : IsCochain K dd m c) : IsCochain K dd (m + 1) (cobdry K dd c) := by
  intro μ hμ
  simp only [AdmissiblePrescribable.cobdry]
  split_ifs with hpi
  · refine sum_eq_zero fun i _ => sum_eq_zero fun v hv => ?_
    split_ifs with h2
    · rw [h _ fun hc => hμ ⟨hpi, ?_⟩, mul_zero]
      have := prodDim_delFacet hv h2
      rw [← this, hc.2]
    · rfl
  · rfl

/-! ### Sign bookkeeping -/

theorem neg_one_pow_mul_self (n : ℕ) : (-1 : ℤ) ^ n * (-1) ^ n = 1 := by
  rw [← mul_pow]
  simp

theorem neg_one_pow_mul_pred (k n : ℕ) (hk : 1 ≤ k) :
    (-1 : ℤ) ^ (k * n) * (-1) ^ ((k - 1) * n) = (-1) ^ n := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel, ← pow_add, show (k + 1) * n + k * n = n + 2 * (k * n) by ring,
    pow_add, pow_mul]
  simp

/-- The product of the block signs before and after lowering the `j`-th dimension by one. -/
theorem blockSign_mul_blockSign_update (m : Fin r → ℕ) (π : Equiv.Perm (Fin r)) (j : Fin r)
    (hm : 1 ≤ m j) :
    blockSign m π * blockSign (Function.update m j (m j - 1)) π =
      (∏ b, if j < b ∧ π b < π j then (-1 : ℤ) ^ m b else 1) *
        ∏ a, if a < j ∧ π j < π a then (-1 : ℤ) ^ m a else 1 := by
  have key : ∀ a b, ((if a < b ∧ π b < π a then (-1 : ℤ) ^ (m a * m b) else 1) *
      if a < b ∧ π b < π a then
        (-1 : ℤ) ^ (Function.update m j (m j - 1) a * Function.update m j (m j - 1) b) else 1) =
      (if a = j then (if j < b ∧ π b < π j then (-1 : ℤ) ^ m b else 1) else 1) *
        (if b = j then (if a < j ∧ π j < π a then (-1 : ℤ) ^ m a else 1) else 1) := by
    intro a b
    by_cases ha : a = j <;> by_cases hb : b = j
    · subst ha hb
      simp
    · subst ha
      simp only [Function.update_self, Function.update_of_ne hb, hb, ite_true, ite_false, mul_one]
      split_ifs <;> simp [neg_one_pow_mul_pred _ _ hm]
    · subst hb
      simp only [Function.update_self, Function.update_of_ne ha, ha, ite_true, ite_false, one_mul]
      split_ifs <;> simp [mul_comm (m a), neg_one_pow_mul_pred _ _ hm]
    · simp only [Function.update_of_ne ha, Function.update_of_ne hb, ha, hb, ite_false, mul_one]
      split_ifs <;> simp [neg_one_pow_mul_self]
  rw [blockSign, blockSign, ← prod_mul_distrib]
  rw [prod_congr rfl fun a _ => (prod_mul_distrib).symm]
  simp only [key]
  rw [prod_congr rfl fun a _ => prod_mul_distrib, prod_mul_distrib]
  congr 1
  · simp
  · rw [prod_comm]
    simp

theorem incid_tupAct_mul_blockSign {ν : Fin r → Finset (Fin (N + 1))} (π : Equiv.Perm (Fin r))
    {j : Fin r} {v : Fin (N + 1)} (hv : v ∈ ν j) (h2 : 2 ≤ #(ν j)) :
    incid (tupAct π ν) (π j) v * blockSign (dims (delFacet ν j v)) π =
      blockSign (dims ν) π * incid ν j v := by
  have hm : 1 ≤ dims ν j := by simp only [dims]; omega
  rw [dims_delFacet hv]
  have hprod := blockSign_mul_blockSign_update (dims ν) π j hm
  have hsq := blockSign_mul_self (Function.update (dims ν) j (dims ν j - 1)) π
  have hA' : incid (tupAct π ν) (π j) v =
      (∏ l, if π l < π j then (-1 : ℤ) ^ (dims ν l) else 1) * (-1) ^ (vpos (ν j) v) := by
    rw [incid, pow_add, ← prod_pow_eq_pow_sum, prod_filter, dims_tupAct]
    simp only [tupAct_apply, Equiv.symm_apply_apply]
    congr 1
    exact (Equiv.prod_comp π (fun k => if k < π j then (-1 : ℤ) ^ (dims ν (π.symm k)) else 1)).symm.trans
      (by simp)
  have hA : incid ν j v =
      (∏ l, if l < j then (-1 : ℤ) ^ (dims ν l) else 1) * (-1) ^ (vpos (ν j) v) := by
    rw [incid, pow_add, ← prod_pow_eq_pow_sum, prod_filter]
  have hP : (∏ l, if π l < π j then (-1 : ℤ) ^ (dims ν l) else 1) =
      (∏ b, if j < b ∧ π b < π j then (-1 : ℤ) ^ dims ν b else 1) *
        (∏ a, if a < j ∧ π j < π a then (-1 : ℤ) ^ dims ν a else 1) *
          ∏ l, if l < j then (-1 : ℤ) ^ (dims ν l) else 1 := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun l _ => ?_
    by_cases hl : l = j
    · subst hl
      simp
    · have hπ : π l ≠ π j := π.injective.ne hl
      rcases lt_or_gt_of_ne hl with h | h <;> rcases lt_or_gt_of_ne hπ with h' | h' <;>
        simp [h, h', h.not_gt, h'.not_gt, neg_one_pow_mul_self]
  rw [hA', hA]
  linear_combination ((-1 : ℤ) ^ (vpos (ν j) v) *
      blockSign (Function.update (dims ν) j (dims ν j - 1)) π) * hP +
    ((∏ l, if l < j then (-1 : ℤ) ^ (dims ν l) else 1) * (-1) ^ (vpos (ν j) v) *
      blockSign (dims ν) π) * hsq -
    ((∏ l, if l < j then (-1 : ℤ) ^ (dims ν l) else 1) * (-1) ^ (vpos (ν j) v) *
      blockSign (Function.update (dims ν) j (dims ν j - 1)) π) * hprod

/-! ### Sanity checks of the sign conventions -/

/-- `∂` is `𝔖_r`-equivariant for the action `π · [μ] = blockSign (dims μ) π · [π • μ]`, so `δ`
preserves equivariant cochains. -/
theorem IsEquivariant.cobdry {K : Cx N} {dd : Fin r → ℕ} {d : ℕ} {c : Cochain r N}
    (h : IsEquivariant d c) : IsEquivariant d (cobdry K dd c) := by
  intro π ν
  by_cases hν : IsPiCell K dd ν
  · have hν' : IsPiCell K dd (tupAct π ν) := (isPiCell_tupAct_iff π).2 hν
    simp only [AdmissiblePrescribable.cobdry]
    rw [ite_eq_left hν', ite_eq_left hν, mul_sum]
    refine (Equiv.sum_comp π _).symm.trans (sum_congr rfl fun j _ => ?_)
    simp only [tupAct_apply, Equiv.symm_apply_apply, mul_sum]
    refine sum_congr rfl fun v hv => ?_
    split_ifs with h2
    · rw [delFacet_tupAct, h π, twist, twist]
      have := incid_tupAct_mul_blockSign π hv h2
      linear_combination (((Equiv.Perm.sign π : ℤˣ) : ℤ) ^ d * c (delFacet ν j v)) * this
    · simp
  · have hν' : ¬ IsPiCell K dd (tupAct π ν) := fun h' => hν ((isPiCell_tupAct_iff π).1 h')
    simp only [AdmissiblePrescribable.cobdry]
    rw [ite_eq_right hν', ite_eq_right hν, mul_zero]

/-! ### `δ ∘ δ = 0` -/

theorem vpos_erase_of_lt {s : Finset (Fin (N + 1))} {v w : Fin (N + 1)} (hv : v ∈ s)
    (h : v < w) : vpos (s.erase v) w + 1 = vpos s w := by
  unfold vpos
  rw [filter_erase, card_erase_add_one]
  simp [hv, h]

theorem vpos_erase_of_gt {s : Finset (Fin (N + 1))} {v w : Fin (N + 1)} (h : w < v) :
    vpos (s.erase v) w = vpos s w := by
  unfold vpos
  rw [filter_erase, erase_eq_of_notMem]
  simp [h.not_gt]

theorem psum_delFacet_of_le {ν : Fin r → Finset (Fin (N + 1))} {i j : Fin r} (v : Fin (N + 1))
    (hij : i ≤ j) :
    ∑ k ∈ univ.filter (· < i), dims (delFacet ν j v) k = ∑ k ∈ univ.filter (· < i), dims ν k :=
  sum_congr rfl fun k hk => by
    have : k ≠ j := by
      simp only [mem_filter, mem_univ, true_and] at hk
      exact (lt_of_lt_of_le hk hij).ne
    simp only [dims, delFacet_of_ne _ _ this]

theorem psum_delFacet_of_lt {ν : Fin r → Finset (Fin (N + 1))} {i j : Fin r} {v : Fin (N + 1)}
    (hv : v ∈ ν j) (h2 : 2 ≤ #(ν j)) (hji : j < i) :
    ∑ k ∈ univ.filter (· < i), dims (delFacet ν j v) k + 1 =
      ∑ k ∈ univ.filter (· < i), dims ν k := by
  have hj : j ∈ univ.filter (· < i) := by simp [hji]
  rw [← add_sum_erase _ _ hj, ← add_sum_erase _ _ hj]
  have h1 : ∑ k ∈ (univ.filter (· < i)).erase j, dims (delFacet ν j v) k =
      ∑ k ∈ (univ.filter (· < i)).erase j, dims ν k :=
    sum_congr rfl fun k hk => by simp only [dims, delFacet_of_ne _ _ (ne_of_mem_erase hk)]
  rw [h1]
  simp only [dims, delFacet_self, card_erase_of_mem hv]
  omega

theorem incid_incid_of_lt {ν : Fin r → Finset (Fin (N + 1))} {i i' : Fin r} {v v' : Fin (N + 1)}
    (hv : v ∈ ν i) (h2 : 2 ≤ #(ν i)) (hii' : i < i') :
    incid ν i v * incid (delFacet ν i v) i' v' =
      -(incid ν i' v' * incid (delFacet ν i' v') i v) := by
  have hP := psum_delFacet_of_lt (i := i') hv h2 hii'
  simp only [incid, psum_delFacet_of_le v' hii'.le, delFacet_of_ne _ _ hii'.ne',
    delFacet_of_ne _ _ hii'.ne]
  rw [← hP]
  ring

theorem incid_incid_same {ν : Fin r → Finset (Fin (N + 1))} {i : Fin r} {v v' : Fin (N + 1)}
    (hv : v ∈ ν i) (hvv' : v < v') :
    incid ν i v * incid (delFacet ν i v) i v' =
      -(incid ν i v' * incid (delFacet ν i v') i v) := by
  have h1 := vpos_erase_of_lt hv hvv'
  have h2 := vpos_erase_of_gt (s := ν i) hvv'
  simp only [incid, psum_delFacet_of_le _ le_rfl, delFacet_self, h2]
  rw [← h1]
  ring

theorem incid_incid {ν : Fin r → Finset (Fin (N + 1))} {i i' : Fin r} {v v' : Fin (N + 1)}
    (hv : v ∈ ν i) (hv' : v' ∈ ν i') (h2 : 2 ≤ #(ν i)) (h2' : 2 ≤ #(ν i'))
    (hne : i = i' → v ≠ v') :
    incid ν i v * incid (delFacet ν i v) i' v' =
      -(incid ν i' v' * incid (delFacet ν i' v') i v) := by
  rcases lt_trichotomy i i' with h | rfl | h
  · exact incid_incid_of_lt hv h2 h
  · rcases lt_trichotomy v v' with h | rfl | h
    · exact incid_incid_same hv h
    · exact absurd rfl (hne rfl)
    · rw [incid_incid_same hv' h, neg_neg]
  · rw [incid_incid_of_lt hv' h2' h, neg_neg]

theorem delOK_symm {ν : Fin r → Finset (Fin (N + 1))} {i i' : Fin r} {v v' : Fin (N + 1)}
    (h : v ∈ ν i ∧ 2 ≤ #(ν i) ∧ v' ∈ delFacet ν i v i' ∧ 2 ≤ #(delFacet ν i v i')) :
    v' ∈ ν i' ∧ 2 ≤ #(ν i') ∧ v ∈ delFacet ν i' v' i ∧ 2 ≤ #(delFacet ν i' v' i) := by
  obtain ⟨hv, h2, hv', h2'⟩ := h
  by_cases hi : i' = i
  · subst hi
    rw [delFacet_self] at hv' h2' ⊢
    rw [mem_erase] at hv'
    rw [card_erase_of_mem hv] at h2'
    refine ⟨hv'.2, h2, mem_erase.2 ⟨fun h => hv'.1 h.symm, hv⟩, ?_⟩
    rw [card_erase_of_mem hv'.2]
    exact h2'
  · rw [delFacet_of_ne _ _ hi] at hv' h2'
    rw [delFacet_of_ne _ _ (Ne.symm hi)]
    exact ⟨hv', h2', hv, h2⟩

theorem dterm_antisymm (c : Cochain r N) (ν : Fin r → Finset (Fin (N + 1))) (i i' : Fin r)
    (v v' : Fin (N + 1)) :
    (if v ∈ ν i ∧ 2 ≤ #(ν i) ∧ v' ∈ delFacet ν i v i' ∧ 2 ≤ #(delFacet ν i v i') then
      incid ν i v * incid (delFacet ν i v) i' v' * c (delFacet (delFacet ν i v) i' v') else 0) =
    -(if v' ∈ ν i' ∧ 2 ≤ #(ν i') ∧ v ∈ delFacet ν i' v' i ∧ 2 ≤ #(delFacet ν i' v' i) then
      incid ν i' v' * incid (delFacet ν i' v') i v * c (delFacet (delFacet ν i' v') i v)
      else 0) := by
  by_cases h : v ∈ ν i ∧ 2 ≤ #(ν i) ∧ v' ∈ delFacet ν i v i' ∧ 2 ≤ #(delFacet ν i v i')
  · have h' := delOK_symm h
    rw [ite_eq_left h, ite_eq_left h', delFacet_comm ν i i' v v']
    have hne : i = i' → v ≠ v' := by
      rintro rfl rfl
      simp at h
    rw [incid_incid h.1 h'.1 h.2.1 h'.2.1 hne]
    ring
  · have h' : ¬ (v' ∈ ν i' ∧ 2 ≤ #(ν i') ∧ v ∈ delFacet ν i' v' i ∧
        2 ≤ #(delFacet ν i' v' i)) := fun h' => h (delOK_symm h')
    rw [ite_eq_right h, ite_eq_right h', neg_zero]

theorem cobdry_cobdry_apply {K : Cx N} {dd : Fin r → ℕ} (c : Cochain r N)
    {ν : Fin r → Finset (Fin (N + 1))} (hν : IsPiCell K dd ν) :
    cobdry K dd (cobdry K dd c) ν = ∑ p : Fin r × Fin (N + 1), ∑ q : Fin r × Fin (N + 1),
      if p.2 ∈ ν p.1 ∧ 2 ≤ #(ν p.1) ∧ q.2 ∈ delFacet ν p.1 p.2 q.1 ∧
          2 ≤ #(delFacet ν p.1 p.2 q.1) then
        incid ν p.1 p.2 * incid (delFacet ν p.1 p.2) q.1 q.2 *
          c (delFacet (delFacet ν p.1 p.2) q.1 q.2) else 0 := by
  conv_lhs => simp only [cobdry]
  rw [ite_eq_left hν, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  refine Eq.trans ?_ (sum_subset (subset_univ (ν i)) fun v _ hv =>
    sum_eq_zero fun q _ => ite_eq_right fun h => hv h.1)
  refine sum_congr rfl fun v hv => ?_
  by_cases h2 : 2 ≤ #(ν i)
  · rw [ite_eq_left h2, ite_eq_left (hν.delFacet h2), mul_sum, Fintype.sum_prod_type]
    refine sum_congr rfl fun i' _ => ?_
    rw [mul_sum]
    refine Eq.trans ?_ (sum_subset (subset_univ (delFacet ν i v i')) fun v' _ hv' =>
      ite_eq_right fun h => hv' h.2.2.1)
    refine sum_congr rfl fun v' hv' => ?_
    dsimp only
    by_cases h2' : 2 ≤ #(delFacet ν i v i')
    · rw [ite_eq_left h2', ite_eq_left (show v ∈ ν i ∧ 2 ≤ #(ν i) ∧ v' ∈ delFacet ν i v i' ∧
        2 ≤ #(delFacet ν i v i') from ⟨hv, h2, hv', h2'⟩), mul_assoc]
    · rw [ite_eq_right h2', ite_eq_right (show ¬ (v ∈ ν i ∧ 2 ≤ #(ν i) ∧
        v' ∈ delFacet ν i v i' ∧ 2 ≤ #(delFacet ν i v i')) from fun h => h2' h.2.2.2), mul_zero]
  · rw [ite_eq_right h2]
    exact (sum_eq_zero fun q _ => ite_eq_right fun h => h2 h.2.1).symm

theorem sum_sum_eq_zero_of_antisymm {α : Type*} [Fintype α] (T : α → α → ℤ)
    (h : ∀ p q, T p q = -T q p) : ∑ p, ∑ q, T p q = 0 := by
  have : ∑ p, ∑ q, T p q = -∑ p, ∑ q, T p q := by
    calc ∑ p, ∑ q, T p q = ∑ p, ∑ q, -T q p :=
          sum_congr rfl fun p _ => sum_congr rfl fun q _ => h p q
      _ = -∑ q, ∑ p, T q p := by rw [sum_comm]; simp only [sum_neg_distrib]
  linarith

/-- `δ ∘ δ = 0`. -/
theorem cobdry_cobdry (K : Cx N) (dd : Fin r → ℕ) (c : Cochain r N) :
    cobdry K dd (cobdry K dd c) = 0 := by
  funext ν
  by_cases hν : IsPiCell K dd ν
  · rw [cobdry_cobdry_apply c hν, Pi.zero_apply]
    exact sum_sum_eq_zero_of_antisymm _ fun p q => dterm_antisymm c ν p.1 q.1 p.2 q.2
  · conv_lhs => simp only [cobdry]
    rw [ite_eq_right hν, Pi.zero_apply]

end AdmissiblePrescribable

end
