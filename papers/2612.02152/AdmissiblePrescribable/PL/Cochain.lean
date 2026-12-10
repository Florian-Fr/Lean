module

public import AdmissiblePrescribable.Prescribable.Defs

@[expose] public section

/-!
# Equivariant cellular cochains of `Π_r^{d₁,…,d_r}(K)`

The `𝔖_r`-CW complex `Π = Π_r^{d₁,…,d_r}(K)` ([paper, Def. 2.1]; `PiK K dd` as a space) has one
cell `μ₁ × ⋯ × μ_r` for every `r`-tuple of pairwise disjoint faces of `K` whose dimensions fit
`(d₁, …, d_r)` up to a permutation (`IsPiCell`). The cell is oriented as a product of simplices,
each simplex `[v₀, …, v_m]` (vertices in increasing order) by its edge vectors
`v₁ - v₀, …, v_m - v₀`.

[paper, §5] makes `C_m(Π)` a `ℤ[𝔖_r]`-module through
`(i, i+1) · (⋯ × μᵢ × μᵢ₊₁ × ⋯) = (-1)^{dim μᵢ · dim μᵢ₊₁} (⋯ × μᵢ₊₁ × μᵢ × ⋯)`.
For a general permutation the sign is `blockSign (dims μ) π`, the sign of the block permutation
of the product coordinates: `π · [μ] = blockSign (dims μ) π · [π • μ]`, where
`(π • μ) i = μ (π⁻¹ i)` is `tupAct`. `blockSign_swap` recovers the formula above.

With the module `±ℤ` (`τ` acts by `(sign τ)^d`), a cochain `c` is equivariant iff
`c (π • μ) = (sign π)^d · blockSign (dims μ) π · c μ` (`IsEquivariant`). The factor is `twist`.

## Encoding

* A cochain is any function `(Fin r → Finset (Fin (N+1))) → ℤ` (`Cochain`). An `m`-cochain
  vanishes off the `m`-cells (`IsCochain`), so equalities of cochains are equalities of
  functions.
* `orbitCochain d μ` is the paper's `c_μ`: `1` at `μ`, extended equivariantly over the orbit of
  `μ` (the action on cells is free, `tupAct_eq_tupAct_iff`), and `0` elsewhere.
* `cnorm c = ∑_ν |c ν|` is the induction measure for [paper, Cor. 5.2]
  (`exists_cnorm_sub_orbitCochain_lt`).

The coboundary `δ` is in `PL/Coboundary.lean`.
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable

variable {r N : ℕ}

/-! ### Cells -/

/-- The dimensions `dim μᵢ = |μᵢ| - 1` of the factors of a cell. -/
def dims (μ : Fin r → Finset (Fin (N + 1))) : Fin r → ℕ :=
  fun i => #(μ i) - 1

/-- The dimension `∑ᵢ dim μᵢ` of the cell `μ₁ × ⋯ × μ_r`. -/
def prodDim (μ : Fin r → Finset (Fin (N + 1))) : ℕ :=
  ∑ i, dims μ i

/-- `μ₁ × ⋯ × μ_r` is a cell of `Π_r^{d₁,…,d_r}(K)`: the `μᵢ` are pairwise disjoint faces of `K`
with `dim μᵢ ≤ d_{π(i)}` for some permutation `π` (`Fits`, on vertex counts). -/
def IsPiCell (K : Cx N) (dd : Fin r → ℕ) (μ : Fin r → Finset (Fin (N + 1))) : Prop :=
  (∀ i, μ i ∈ K.faces) ∧ (∀ i j, i ≠ j → Disjoint (μ i) (μ j)) ∧ Fits (fun i => #(μ i)) dd

/-- `μ` is an `m`-cell of `Π_r^{d₁,…,d_r}(K)`. -/
def IsCell (K : Cx N) (dd : Fin r → ℕ) (m : ℕ) (μ : Fin r → Finset (Fin (N + 1))) : Prop :=
  IsPiCell K dd μ ∧ prodDim μ = m

theorem IsPiCell.nonempty {K : Cx N} {dd : Fin r → ℕ} {μ : Fin r → Finset (Fin (N + 1))}
    (h : IsPiCell K dd μ) (i : Fin r) : (μ i).Nonempty :=
  K.nonempty_of_mem _ (h.1 i)

theorem dims_tupAct (π : Equiv.Perm (Fin r)) (μ : Fin r → Finset (Fin (N + 1))) :
    dims (tupAct π μ) = tupAct π (dims μ) := by
  rfl

theorem prodDim_tupAct (π : Equiv.Perm (Fin r)) (μ : Fin r → Finset (Fin (N + 1))) :
    prodDim (tupAct π μ) = prodDim μ := by
  unfold prodDim
  rw [dims_tupAct, sum_tupAct]

private theorem IsPiCell.tupAct {K : Cx N} {dd : Fin r → ℕ} {μ : Fin r → Finset (Fin (N + 1))}
    (h : IsPiCell K dd μ) (π : Equiv.Perm (Fin r)) : IsPiCell K dd (tupAct π μ) := by
  refine ⟨fun i => h.1 (π.symm i), fun i j hij => h.2.1 _ _ ?_, ?_⟩
  · exact fun h' => hij (π.symm.injective h')
  · exact h.2.2.tupAct_left π

theorem isPiCell_tupAct_iff {K : Cx N} {dd : Fin r → ℕ} (π : Equiv.Perm (Fin r))
    {μ : Fin r → Finset (Fin (N + 1))} : IsPiCell K dd (tupAct π μ) ↔ IsPiCell K dd μ := by
  refine ⟨fun h => ?_, fun h => h.tupAct π⟩
  simpa using h.tupAct π⁻¹

theorem isCell_tupAct_iff {K : Cx N} {dd : Fin r → ℕ} {m : ℕ} (π : Equiv.Perm (Fin r))
    {μ : Fin r → Finset (Fin (N + 1))} : IsCell K dd m (tupAct π μ) ↔ IsCell K dd m μ := by
  unfold IsCell
  rw [isPiCell_tupAct_iff, prodDim_tupAct]

/-- The action of `𝔖_r` on cells is free: pairwise disjoint nonempty factors are distinct. -/
theorem tupAct_eq_tupAct_iff {K : Cx N} {dd : Fin r → ℕ} {μ : Fin r → Finset (Fin (N + 1))}
    (hμ : IsPiCell K dd μ) {π ρ : Equiv.Perm (Fin r)} :
    tupAct π μ = tupAct ρ μ ↔ π = ρ := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  by_contra hne
  have hne' : π.symm ≠ ρ.symm := fun h' => hne (by simpa using congrArg Equiv.symm h')
  obtain ⟨i, hi⟩ := DFunLike.ne_iff.1 hne'
  have heq : μ (π.symm i) = μ (ρ.symm i) := congrFun h i
  obtain ⟨x, hx⟩ := hμ.nonempty (π.symm i)
  exact Finset.disjoint_left.1 (hμ.2.1 _ _ hi) hx (heq ▸ hx)

/-! ### Orientation signs of the action -/

/-- The sign of the block permutation of `ℝ^{m₁} × ⋯ × ℝ^{m_r}` induced by `π`:
`(-1)^{∑ mᵢ mⱼ}` over the pairs `i < j` with `π j < π i`. -/
def blockSign (m : Fin r → ℕ) (π : Equiv.Perm (Fin r)) : ℤ :=
  ∏ i, ∏ j, if i < j ∧ π j < π i then (-1) ^ (m i * m j) else 1

/-- The paper's generator formula: the transposition `(i, i+1)` acts on `μ₁ × ⋯ × μ_r` with sign
`(-1)^{dim μᵢ · dim μᵢ₊₁}` [paper, §5, display before the definition of `C^m_{𝔖_r}`]. -/
theorem blockSign_swap (m : Fin r → ℕ) {i j : Fin r} (hij : (j : ℕ) = i + 1) :
    blockSign m (Equiv.swap i j) = (-1) ^ (m i * m j) := by
  have key : ∀ a b : Fin r,
      (a < b ∧ Equiv.swap i j b < Equiv.swap i j a) ↔ (a = i ∧ b = j) := by
    intro a b
    rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
    simp only [Fin.lt_def, Fin.ext_iff]
    split_ifs <;> omega
  unfold blockSign
  simp only [key, ite_and]
  rw [Finset.prod_eq_single i (fun a _ ha => by simp [ha]) (by simp)]
  simp

@[simp]
theorem blockSign_one (m : Fin r → ℕ) : blockSign m 1 = 1 := by
  refine Finset.prod_eq_one fun a _ => Finset.prod_eq_one fun b _ => ?_
  exact ite_eq_right_iff.2 fun h => absurd h.2 (lt_asymm h.1)

private theorem neg_one_pow_mul_self (k : ℕ) : (-1 : ℤ) ^ k * (-1) ^ k = 1 := by
  rw [← mul_pow]
  simp

/-- A double product over `Fin n × Fin n` with trivial diagonal only depends on the products
`F i j * F j i` over the pairs `i < j`. -/
private theorem prod_prod_eq_of_pair {M : Type*} [CommMonoid M] {n : ℕ}
    (F G : Fin n → Fin n → M) (hF : ∀ i, F i i = 1) (hG : ∀ i, G i i = 1)
    (h : ∀ i j, i < j → F i j * F j i = G i j * G j i) :
    ∏ i, ∏ j, F i j = ∏ i, ∏ j, G i j := by
  have key : ∀ H : Fin n → Fin n → M, (∀ i, H i i = 1) →
      ∏ i, ∏ j, H i j = ∏ i, ∏ j, if i < j then H i j * H j i else 1 := by
    intro H hH
    calc ∏ i, ∏ j, H i j
        = ∏ i, ∏ j, ((if i < j then H i j else 1) * (if j < i then H i j else 1)) := by
          refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
          rcases lt_trichotomy i j with hij | rfl | hij
          · simp [hij, hij.not_gt]
          · simp [hH]
          · simp [hij, hij.not_gt]
      _ = (∏ i, ∏ j, if i < j then H i j else 1) * ∏ i, ∏ j, if j < i then H i j else 1 := by
          simp only [Finset.prod_mul_distrib]
      _ = (∏ i, ∏ j, if i < j then H i j else 1) * ∏ i, ∏ j, if i < j then H j i else 1 := by
          rw [Finset.prod_comm (f := fun i j => if j < i then H i j else 1)]
      _ = ∏ i, ∏ j, if i < j then H i j * H j i else 1 := by
          simp only [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
          split_ifs <;> simp
  rw [key F hF, key G hG]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  split_ifs with hij
  · exact h i j hij
  · rfl

/-- `blockSign` is a cocycle, so `π · [μ] = blockSign (dims μ) π · [π • μ]` is an action. -/
theorem blockSign_mul (m : Fin r → ℕ) (ρ π : Equiv.Perm (Fin r)) :
    blockSign m (ρ * π) = blockSign (tupAct π m) ρ * blockSign m π := by
  have e2 : blockSign (tupAct π m) ρ = ∏ i, ∏ j,
      if π i < π j ∧ ρ (π j) < ρ (π i) then (-1 : ℤ) ^ (m i * m j) else 1 := by
    unfold blockSign
    symm
    refine Fintype.prod_equiv π _ _ fun i => ?_
    refine Fintype.prod_equiv π _ _ fun j => ?_
    simp only [tupAct_apply, Equiv.symm_apply_apply]
  rw [e2]
  unfold blockSign
  simp only [← Finset.prod_mul_distrib]
  apply prod_prod_eq_of_pair
  · intro i
    simp
  · intro i
    simp
  · intro i j hij
    have hs : (-1 : ℤ) ^ (m j * m i) = (-1) ^ (m i * m j) := by rw [Nat.mul_comm]
    have hab : π i ≠ π j := π.injective.ne hij.ne
    have hcd : ρ (π i) ≠ ρ (π j) := ρ.injective.ne hab
    simp only [Equiv.Perm.mul_apply, hs]
    rcases lt_or_gt_of_ne hab with hab | (hab : π j < π i) <;>
    rcases lt_or_gt_of_ne hcd with hcd | (hcd : ρ (π j) < ρ (π i)) <;>
    simp [hij, hij.not_gt, hab, hab.not_gt, hcd, hcd.not_gt, neg_one_pow_mul_self]

theorem blockSign_mul_self (m : Fin r → ℕ) (π : Equiv.Perm (Fin r)) :
    blockSign m π * blockSign m π = 1 := by
  unfold blockSign
  simp only [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ => ?_
  split_ifs
  · exact neg_one_pow_mul_self _
  · exact mul_one 1

/-- The sign by which `π` acts on the cochain values of an equivariant cochain at `μ`:
`(sign π)^d` from the module `±ℤ`, times the orientation sign `blockSign (dims μ) π`. -/
def twist (d : ℕ) (π : Equiv.Perm (Fin r)) (μ : Fin r → Finset (Fin (N + 1))) : ℤ :=
  ((Equiv.Perm.sign π : ℤˣ) : ℤ) ^ d * blockSign (dims μ) π

@[simp]
theorem twist_one (d : ℕ) (μ : Fin r → Finset (Fin (N + 1))) : twist d 1 μ = 1 := by
  simp [twist]

theorem twist_mul (d : ℕ) (ρ π : Equiv.Perm (Fin r)) (μ : Fin r → Finset (Fin (N + 1))) :
    twist d (ρ * π) μ = twist d ρ (tupAct π μ) * twist d π μ := by
  simp only [twist, Equiv.Perm.sign_mul, Units.val_mul, mul_pow, blockSign_mul, dims_tupAct]
  ring

theorem twist_mul_self (d : ℕ) (π : Equiv.Perm (Fin r)) (μ : Fin r → Finset (Fin (N + 1))) :
    twist d π μ * twist d π μ = 1 := by
  have h1 : ((Equiv.Perm.sign π : ℤˣ) : ℤ) * ((Equiv.Perm.sign π : ℤˣ) : ℤ) = 1 := by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  calc twist d π μ * twist d π μ
      = (((Equiv.Perm.sign π : ℤˣ) : ℤ) * ((Equiv.Perm.sign π : ℤˣ) : ℤ)) ^ d *
        (blockSign (dims μ) π * blockSign (dims μ) π) := by
        unfold twist
        ring
    _ = 1 := by rw [h1, blockSign_mul_self, one_pow, one_mul]

theorem twist_eq_one_or (d : ℕ) (π : Equiv.Perm (Fin r)) (μ : Fin r → Finset (Fin (N + 1))) :
    twist d π μ = 1 ∨ twist d π μ = -1 :=
  Int.eq_one_or_neg_one_of_mul_eq_one (twist_mul_self d π μ)

/-! ### Cochains -/

/-- Integer cochains on `Π_r^{d₁,…,d_r}(K)`: functions on tuples of vertex sets (cells). -/
abbrev Cochain (r N : ℕ) := (Fin r → Finset (Fin (N + 1))) → ℤ

/-- `c` is an `m`-cochain: it vanishes off the `m`-cells. -/
def IsCochain (K : Cx N) (dd : Fin r → ℕ) (m : ℕ) (c : Cochain r N) : Prop :=
  ∀ μ, ¬ IsCell K dd m μ → c μ = 0

/-- `c` is `𝔖_r`-equivariant as a homomorphism `C_m(Π) → ±ℤ`:
`c (π • μ) = (sign π)^d · blockSign (dims μ) π · c μ`. Together with `IsCochain` this defines
`C^m_{𝔖_r}(Π; ±ℤ)` [paper, §5]. -/
def IsEquivariant (d : ℕ) (c : Cochain r N) : Prop :=
  ∀ π μ, c (tupAct π μ) = twist d π μ * c μ

theorem IsCochain.zero {K : Cx N} {dd : Fin r → ℕ} {m : ℕ} : IsCochain K dd m (0 : Cochain r N) :=
  fun _ _ => rfl

theorem IsCochain.add {K : Cx N} {dd : Fin r → ℕ} {m : ℕ} {c c' : Cochain r N}
    (h : IsCochain K dd m c) (h' : IsCochain K dd m c') : IsCochain K dd m (c + c') := by
  intro μ hμ
  simp [h μ hμ, h' μ hμ]

theorem IsCochain.sub {K : Cx N} {dd : Fin r → ℕ} {m : ℕ} {c c' : Cochain r N}
    (h : IsCochain K dd m c) (h' : IsCochain K dd m c') : IsCochain K dd m (c - c') := by
  intro μ hμ
  simp [h μ hμ, h' μ hμ]

theorem IsCochain.smul {K : Cx N} {dd : Fin r → ℕ} {m : ℕ} {c : Cochain r N}
    (h : IsCochain K dd m c) (a : ℤ) : IsCochain K dd m (a • c) := by
  intro μ hμ
  simp [h μ hμ]

theorem IsEquivariant.zero {d : ℕ} : IsEquivariant d (0 : Cochain r N) := by
  intro π μ
  simp

theorem IsEquivariant.add {d : ℕ} {c c' : Cochain r N} (h : IsEquivariant d c)
    (h' : IsEquivariant d c') : IsEquivariant d (c + c') := by
  intro π μ
  simp only [Pi.add_apply, h π μ, h' π μ, mul_add]

theorem IsEquivariant.sub {d : ℕ} {c c' : Cochain r N} (h : IsEquivariant d c)
    (h' : IsEquivariant d c') : IsEquivariant d (c - c') := by
  intro π μ
  simp only [Pi.sub_apply, h π μ, h' π μ, mul_sub]

theorem IsEquivariant.smul {d : ℕ} {c : Cochain r N} (h : IsEquivariant d c) (a : ℤ) :
    IsEquivariant d (a • c) := by
  intro π μ
  simp only [Pi.smul_apply, smul_eq_mul, h π μ]
  ring

/-! ### The orbit cochains `c_μ` -/

open scoped Classical in
/-- `c_μ` [paper, §5]: the equivariant cochain with value `1` at `μ`, extended equivariantly over
the orbit `𝔖_r • μ`, and `0` off the orbit. -/
def orbitCochain (d : ℕ) (μ : Fin r → Finset (Fin (N + 1))) : Cochain r N := fun ν =>
  if h : ∃ π : Equiv.Perm (Fin r), tupAct π μ = ν then twist d h.choose μ else 0

theorem orbitCochain_tupAct {K : Cx N} {dd : Fin r → ℕ} {μ : Fin r → Finset (Fin (N + 1))}
    (hμ : IsPiCell K dd μ) (d : ℕ) (π : Equiv.Perm (Fin r)) :
    orbitCochain d μ (tupAct π μ) = twist d π μ := by
  unfold orbitCochain
  split_ifs with h
  · rw [(tupAct_eq_tupAct_iff hμ).1 h.choose_spec]
  · exact absurd ⟨π, rfl⟩ h

theorem orbitCochain_self {K : Cx N} {dd : Fin r → ℕ} {μ : Fin r → Finset (Fin (N + 1))}
    (hμ : IsPiCell K dd μ) (d : ℕ) : orbitCochain d μ μ = 1 := by
  simpa using orbitCochain_tupAct hμ d 1

theorem orbitCochain_of_forall_ne {μ ν : Fin r → Finset (Fin (N + 1))} (d : ℕ)
    (h : ∀ π : Equiv.Perm (Fin r), tupAct π μ ≠ ν) : orbitCochain d μ ν = 0 := by
  unfold orbitCochain
  split_ifs with h'
  · exact absurd h'.choose_spec (h _)
  · rfl

theorem isEquivariant_orbitCochain {K : Cx N} {dd : Fin r → ℕ}
    {μ : Fin r → Finset (Fin (N + 1))} (hμ : IsPiCell K dd μ) (d : ℕ) :
    IsEquivariant d (orbitCochain d μ) := by
  intro π ν
  by_cases hν : ∃ ρ : Equiv.Perm (Fin r), tupAct ρ μ = ν
  · obtain ⟨ρ, rfl⟩ := hν
    rw [← tupAct_mul, orbitCochain_tupAct hμ, orbitCochain_tupAct hμ, twist_mul]
  · simp only [not_exists] at hν
    rw [orbitCochain_of_forall_ne d hν, orbitCochain_of_forall_ne d, mul_zero]
    intro ρ hρ
    apply hν (π⁻¹ * ρ)
    rw [tupAct_mul, hρ, tupAct_inv_tupAct]

theorem isCochain_orbitCochain {K : Cx N} {dd : Fin r → ℕ} {m : ℕ}
    {μ : Fin r → Finset (Fin (N + 1))} (hμ : IsCell K dd m μ) (d : ℕ) :
    IsCochain K dd m (orbitCochain d μ) := by
  intro ν hν
  apply orbitCochain_of_forall_ne
  rintro π rfl
  exact hν ((isCell_tupAct_iff π).2 hμ)

/-! ### The induction measure of Corollary 5.2 -/

/-- `‖c‖ = ∑_ν |c ν|`, summed over all tuples (finitely many). -/
def cnorm (c : Cochain r N) : ℕ :=
  ∑ ν, (c ν).natAbs

theorem cnorm_eq_zero_iff {c : Cochain r N} : cnorm c = 0 ↔ c = 0 := by
  unfold cnorm
  rw [Finset.sum_eq_zero_iff]
  simp [funext_iff]

private theorem natAbs_sub_sign_lt {x : ℤ} (hx : x ≠ 0) :
    (x - if 0 < x then 1 else -1).natAbs < x.natAbs := by
  split_ifs with h <;> omega

/-- The step of [paper, Cor. 5.2]: a nonzero equivariant `m`-cochain `c` has an `m`-cell `μ` and a
sign `ε = ±1` with `‖c - ε c_μ‖ < ‖c‖` (take `μ` with `c μ ≠ 0` and `ε = sign (c μ)`). -/
theorem exists_cnorm_sub_orbitCochain_lt {K : Cx N} {dd : Fin r → ℕ} {m d : ℕ}
    {c : Cochain r N} (hc : IsCochain K dd m c) (he : IsEquivariant d c) (h0 : c ≠ 0) :
    ∃ μ, IsCell K dd m μ ∧ ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      cnorm (c - ε • orbitCochain d μ) < cnorm c := by
  obtain ⟨μ, hμ0⟩ : ∃ μ, c μ ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact h0 (funext h)
  have hμ : IsCell K dd m μ := by
    by_contra h
    exact hμ0 (hc μ h)
  have hlt := natAbs_sub_sign_lt hμ0
  refine ⟨μ, hμ, if 0 < c μ then 1 else -1, by split_ifs <;> simp, ?_⟩
  unfold cnorm
  apply Finset.sum_lt_sum
  · intro ν _
    by_cases hν : ∃ π : Equiv.Perm (Fin r), tupAct π μ = ν
    · obtain ⟨π, rfl⟩ := hν
      rw [Pi.sub_apply, Pi.smul_apply, orbitCochain_tupAct hμ.1, he π μ, smul_eq_mul,
        mul_comm _ (twist d π μ), ← mul_sub, Int.natAbs_mul, Int.natAbs_mul]
      exact Nat.mul_le_mul_left _ hlt.le
    · simp only [not_exists] at hν
      rw [Pi.sub_apply, Pi.smul_apply, orbitCochain_of_forall_ne d hν, smul_zero, sub_zero]
  · refine ⟨μ, Finset.mem_univ _, ?_⟩
    rw [Pi.sub_apply, Pi.smul_apply, orbitCochain_self hμ.1, smul_eq_mul, mul_one]
    exact hlt

end AdmissiblePrescribable

end
