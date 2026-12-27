module

public import TopComb.TensorRank.Basic
public import TopComb.TensorRank.WedgeContraction
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# A lower bound for the tensor rank of the determinant

Over every field `K` of characteristic `0` the determinant of `n × n` matrices is not a sum of fewer
than `n^(n-1) / (n-1)!` decomposable forms. This number is `n^n / n!`, which is at least
`e^(n-1) / √n` and is asymptotically `eⁿ / √(2πn)`.

The bound is stated in arXiv:2509.22333 for `K = ℝ` with reference to the work of Han, Ju and Kim,
arXiv:2503.12032, which uses representation theory. The proof here is an induction with exterior
powers. Let `V = Kⁿ`.

Let `Φ : A → M` be an injective linear map into a module with operators `uᵢ`, `cᵢ` that satisfy the
canonical anticommutation relations, with values in the part of degree `k`, and assume that
`c_{i₁} ⋯ c_{iₖ} Φ(a) = ∑ₜ (∏ⱼ w_{t,j}(iⱼ)) φₜ(a)` with `r` summands and linear maps `φₜ` of rank at
most `ρ`. Then `dim A * ∏_{j<k} C(n, j) ≤ r ρ ∏_{j<k} C(n-1, j)` (`finrank_mul_prod_choose_le`). For
the step from `k + 1` to `k`, the map
`A ⊗ ⋀ᵏ V → M ⊗ Λ`, `a ⊗ y ↦ ∑ᵢ cᵢ Φ(a) ⊗ (eᵢ ∧ y)` is injective by
`IsFermionic.eq_zero_of_transfer_eq_zero`, and it has a decomposition of the same kind with the maps
`φₜ ⊗ (w_{t,k} ∧ ·)`, whose rank is at most `ρ C(n-1, k)`. For the determinant, `A = K` and
`Φ(1) = e₁ ∧ ⋯ ∧ eₙ`.

## Main results

* `prod_choose_le_detRank_mul`: `∏_{j<n} C(n, j) ≤ detRank K n * ∏_{j<n} C(n-1, j)`;
* `pow_le_detRank_mul_factorial`: `n^(n-1) ≤ detRank K n * (n-1)!`;
* `pow_div_factorial_le_detRank`: `n^(n-1) / (n-1)! ≤ detRank K n`;
* `exp_div_sqrt_le_detRank`: `e^(n-1) / √n ≤ detRank K n` for `n ≥ 1`;
* `isEquivalent_pow_div_factorial`: `n^(n-1) / (n-1)!` is asymptotically equal to `eⁿ / √(2πn)`.
-/

@[expose] public section

noncomputable section

open Module TensorProduct Finset

universe v

namespace TopComb

namespace WedgeContraction

variable {K : Type v} [Field K] {n : ℕ}

/-- The rank of a tensor product of two linear maps is at most the product of the ranks. -/
theorem finrank_range_map_le {A B C D : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B]
    [Module K B] [AddCommGroup C] [Module K C] [AddCommGroup D] [Module K D]
    [FiniteDimensional K A] [FiniteDimensional K B] (f : A →ₗ[K] C) (g : B →ₗ[K] D) :
    finrank K (LinearMap.range (TensorProduct.map f g))
      ≤ finrank K (LinearMap.range f) * finrank K (LinearMap.range g) := by
  have h : TensorProduct.map f g = TensorProduct.map (LinearMap.range f).subtype
      (LinearMap.range g).subtype ∘ₗ TensorProduct.map f.rangeRestrict g.rangeRestrict := by
    rw [← TensorProduct.map_comp]
    rfl
  rw [h, ← finrank_tensorProduct (R := K) (S := K)]
  exact (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans
    (LinearMap.finrank_range_le _)

theorem prod_rTensor_ofFn {M P : Type*} [AddCommGroup M] [Module K M] [AddCommGroup P] [Module K P]
    (c : Fin n → End K M) {k : ℕ} (i : Fin k → Fin n) (x : M) (y : P) :
    (List.ofFn fun j => (c (i j)).rTensor P).prod (x ⊗ₜ y)
      = (List.ofFn fun j => c (i j)).prod x ⊗ₜ y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, mul_apply_eq_comp,
      ih fun j => i j.succ, mul_apply_eq_comp, LinearMap.rTensor_tmul]

theorem sum_smul_wedge (v : Fin n → K) (y : Ext K (Fin n)) :
    ∑ i, v i • wedge i y = ExteriorAlgebra.ι K v * y := by
  have h : ∑ i, v i • ExteriorAlgebra.ι K (Pi.single i (1 : K)) = ExteriorAlgebra.ι K v := by
    simp_rw [← map_smul, ← map_sum]
    congr 1
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← h, Finset.sum_mul]
  simp [wedge]

/-- The dimension bound behind the lower bound for the rank of the determinant; see the
introduction of this file. -/
theorem finrank_mul_prod_choose_le [CharZero K] (k : ℕ) {A M : Type v} [AddCommGroup A] [Module K A]
    [FiniteDimensional K A] [AddCommGroup M] [Module K M] {u c : Fin n → End K M}
    (h : IsFermionic u c) (Φ : A →ₗ[K] M) (hΦ : Function.Injective Φ)
    (hN : ∀ a, number u c (Φ a) = (k : K) • Φ a) {r ρ : ℕ} (w : Fin r → Fin k → Fin n → K)
    (φ : Fin r → A →ₗ[K] M) (hρ : ∀ t, finrank K (LinearMap.range (φ t)) ≤ ρ)
    (hdec : ∀ (i : Fin k → Fin n) (a : A), (List.ofFn fun j => c (i j)).prod (Φ a)
      = ∑ t, (∏ j, w t j (i j)) • φ t a) :
    finrank K A * ∏ j ∈ range k, n.choose j ≤ r * ρ * ∏ j ∈ range k, (n - 1).choose j := by
  induction k generalizing A M ρ with
  | zero =>
    let Ψ : A →ₗ[K] ∀ t, LinearMap.range (φ t) := LinearMap.pi fun t => (φ t).rangeRestrict
    have hΨ : Function.Injective Ψ := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro a ha
      apply hΦ
      have h₀ := hdec Fin.elim0 a
      simp only [List.ofFn_zero, List.prod_nil, one_apply_eq_self, univ_eq_empty, prod_empty,
        one_smul] at h₀
      rw [h₀, map_zero]
      exact sum_eq_zero fun t _ => congrArg Subtype.val (congrFun ha t)
    have := LinearMap.finrank_le_finrank_of_injective hΨ
    rw [finrank_pi_fintype] at this
    simpa using this.trans (sum_le_card_nsmul univ _ ρ fun t _ => hρ t)
  | succ k ih =>
    let S := ⋀[K]^k (Fin n → K)
    let Ψ : A ⊗[K] S →ₗ[K] M ⊗[K] Ext K (Fin n) :=
      transfer c ∘ₗ TensorProduct.map Φ S.subtype
    have hc := h.rTensor (Ext K (Fin n))
    have hinc : Function.Injective (TensorProduct.map Φ S.subtype) := by
      rw [← LinearMap.lTensor_comp_rTensor]
      exact (Module.Flat.lTensor_preserves_injective_linearMap _ S.injective_subtype).comp
        (Module.Flat.rTensor_preserves_injective_linearMap _ hΦ)
    have hΨ : Function.Injective Ψ := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      apply hinc
      rw [map_zero]
      refine h.eq_zero_of_transfer_eq_zero (q := k) ?_ ?_ hx
      · rw [← LinearMap.lTensor_comp_rTensor]
        exact ⟨_, rfl⟩
      · clear hx
        induction x with
        | add x y hx hy => simp only [map_add, hx, hy, smul_add]
        | tmul x y =>
          rw [TensorProduct.map_tmul, LinearMap.rTensor_tmul, hN, smul_tmul', Nat.cast_succ]
    have hNΨ : ∀ x, number (fun i => (u i).rTensor (Ext K (Fin n)))
        (fun i => (c i).rTensor (Ext K (Fin n))) (Ψ x) = (k : K) • Ψ x := by
      intro x
      induction x with
      | add x y hx hy => simp only [map_add, hx, hy, smul_add]
      | tmul x y =>
        have hnum : ∀ (m : M) (y : Ext K (Fin n)), number (fun i => (u i).rTensor (Ext K (Fin n)))
            (fun i => (c i).rTensor (Ext K (Fin n))) (m ⊗ₜ y) = number u c m ⊗ₜ y := by
          intro m y
          simp [number_apply, sum_tmul]
        simp only [Ψ, LinearMap.comp_apply, TensorProduct.map_tmul, transfer_tmul, map_sum, hnum,
          h.number_annihilate, hN, map_smul, smul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [smul_tmul', Nat.cast_succ, add_smul, one_smul, add_sub_cancel_right]
    let φ' : Fin r → A ⊗[K] S →ₗ[K] M ⊗[K] Ext K (Fin n) := fun t =>
      TensorProduct.map (φ t)
        (LinearMap.mulLeft K (ExteriorAlgebra.ι K (w t (Fin.last k))) ∘ₗ S.subtype)
    have hφ' : ∀ t, finrank K (LinearMap.range (φ' t)) ≤ ρ * (n - 1).choose k := fun t => by
      have hw := finrank_range_wedge_le (w t (Fin.last k)) k
      rw [Fintype.card_fin] at hw
      exact (finrank_range_map_le _ _).trans (Nat.mul_le_mul (hρ t) hw)
    have hdec' : ∀ (i : Fin k → Fin n) (x : A ⊗[K] S),
        (List.ofFn fun j => (c (i j)).rTensor (Ext K (Fin n))).prod (Ψ x)
          = ∑ t, (∏ j, w t j.castSucc (i j)) • φ' t x := by
      intro i x
      induction x with
      | add x y hx hy => simp only [map_add, hx, hy, smul_add, sum_add_distrib]
      | tmul a y =>
        have h₁ : ∀ l, (List.ofFn fun j => c (i j)).prod (c l (Φ a))
            = ∑ t, ((∏ j, w t j.castSucc (i j)) * w t (Fin.last k) l) • φ t a := by
          intro l
          have := hdec (Fin.snoc i l) a
          rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
            mul_apply_eq_comp] at this
          simpa only [Fin.snoc_castSucc, Fin.snoc_last, Fin.prod_univ_castSucc] using this
        simp only [Ψ, φ', LinearMap.comp_apply, TensorProduct.map_tmul, transfer_tmul, map_sum,
          prod_rTensor_ofFn, h₁, sum_tmul]
        rw [sum_comm]
        refine sum_congr rfl fun t _ => ?_
        rw [LinearMap.mulLeft_apply, ← sum_smul_wedge, tmul_sum, smul_sum]
        refine sum_congr rfl fun l _ => ?_
        rw [mul_smul, tmul_smul, smul_tmul', smul_tmul']
    have := ih hc Ψ hΨ hNΨ (fun t j => w t j.castSucc) φ' hφ' hdec'
    rw [finrank_tensorProduct, exteriorPower.finrank_eq, finrank_fin_fun] at this
    rw [prod_range_succ, prod_range_succ]
    linarith

theorem det_single_one : (Matrix.of fun i : Fin n => (Pi.single i 1 : Fin n → K)).det = 1 := by
  rw [← Matrix.det_one (n := Fin n) (R := K)]
  congr 1
  ext i j
  simp [Matrix.one_apply, Pi.single_apply, eq_comm]

/-- The vector `e₁ ∧ ⋯ ∧ eₙ`. -/
def topVector (K : Type v) [Field K] (n : ℕ) : Ext K (Fin n) :=
  ExteriorAlgebra.ιMulti K n fun i => Pi.single i 1

theorem topVector_mem : topVector K n ∈ ⋀[K]^n (Fin n → K) :=
  ExteriorAlgebra.ιMulti_range K n ⟨_, rfl⟩

theorem topVector_ne_zero : topVector K n ≠ 0 := by
  intro h
  have h₁ : exteriorPower.ιMulti K n (fun i : Fin n => (Pi.single i 1 : Fin n → K)) = 0 :=
    Subtype.ext h
  have h₂ := exteriorPower.alternatingMapLinearEquiv_apply_ιMulti
    (Matrix.detRowAlternating : (Fin n → K) [⋀^Fin n]→ₗ[K] K) fun i => Pi.single i 1
  rw [h₁, map_zero] at h₂
  have h₃ : (Matrix.detRowAlternating : (Fin n → K) [⋀^Fin n]→ₗ[K] K) (fun i => Pi.single i 1)
      = 1 := by
    exact det_single_one
  exact zero_ne_one (h₂.trans h₃)

/-- An alternating map in `n` variables from `Kⁿ` is a multiple of the determinant. -/
theorem alternatingMap_apply_eq_det_smul {N : Type*} [AddCommGroup N] [Module K N]
    (T : (Fin n → K) [⋀^Fin n]→ₗ[K] N) (x : Fin n → Fin n → K) :
    T x = (Matrix.of x).det • T fun i => Pi.single i 1 := by
  let D := (LinearMap.toSpanSingleton K N (T fun i => Pi.single i 1)).compAlternatingMap
    (Matrix.detRowAlternating : (Fin n → K) [⋀^Fin n]→ₗ[K] K)
  suffices T = D by
    conv_lhs => rw [this]
    rfl
  refine Basis.ext_alternating (Pi.basisFun K (Fin n)) fun v hv => ?_
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective v (Finite.injective_iff_bijective.1 hv)
  have h₁ : D (fun i => Pi.single i 1) = T fun i => Pi.single i 1 := by
    change (Matrix.of fun i : Fin n => (Pi.single i 1 : Fin n → K)).det •
      (T fun i => Pi.single i 1) = _
    rw [det_single_one, one_smul]
  have h₂ : (fun i => Pi.basisFun K (Fin n) (v i))
      = (fun i => (Pi.single i 1 : Fin n → K)) ∘ σ := by
    ext i j
    simp [σ]
  rw [h₂, AlternatingMap.map_perm, AlternatingMap.map_perm, h₁]

/-- The iterated contraction `d ↦ d₁ ⌟ (⋯ (dₙ ⌟ x))` as an alternating map. -/
def contrAlternating (x : Ext K (Fin n)) : (Fin n → K) [⋀^Fin n]→ₗ[K] Ext K (Fin n) :=
  (LinearMap.applyₗ x ∘ₗ (ExteriorAlgebra.lift K
    ⟨CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K (Fin n → K))), fun d =>
      LinearMap.ext fun x => CliffordAlgebra.contractLeft_contractLeft d x⟩).toLinearMap)
    |>.compAlternatingMap
    ((ExteriorAlgebra.ιMulti K n).compLinearMap (Pi.basisFun K (Fin n)).toDual)

theorem contrAlternating_single (x : Ext K (Fin n)) (i : Fin n → Fin n) :
    contrAlternating x (fun j => Pi.single (i j) 1) = (List.ofFn fun j => contr (i j)).prod x := by
  have h : ∀ l : Fin n, (Pi.basisFun K (Fin n)).toDual (Pi.single l 1) = LinearMap.proj l := by
    intro l
    refine (Pi.basisFun K (Fin n)).ext fun j => ?_
    rw [← Pi.basisFun_apply K (Fin n) l, Basis.toDual_apply]
    simp [Pi.single_apply]
  simp only [contrAlternating, LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
    AlternatingMap.compLinearMap_apply, h, ExteriorAlgebra.ιMulti_apply, AlgHom.toLinearMap_apply,
    map_list_prod, List.map_ofFn, LinearMap.applyₗ_apply_apply]
  congr 3
  ext j : 1
  exact ExteriorAlgebra.lift_ι_apply ..

end WedgeContraction

open WedgeContraction

variable (K : Type*) [Field K] [CharZero K] (n : ℕ)

/-- The rank of the determinant is at least `∏_{j<n} C(n, j) / C(n-1, j)`. -/
theorem prod_choose_le_detRank_mul :
    ∏ j ∈ range n, n.choose j ≤ detRank K n * ∏ j ∈ range n, (n - 1).choose j := by
  obtain ⟨b, g, hg⟩ := detRank_le_iff.1 (le_refl (detRank K n))
  let u : Ext K (Fin n) := contrAlternating (topVector K n) fun i => Pi.single i 1
  have h := finrank_mul_prod_choose_le (A := K) (ρ := 1) n isFermionic_ext
    (LinearMap.toSpanSingleton K _ (topVector K n))
    (smul_left_injective K topVector_ne_zero)
    (fun a => by simp [number_of_mem topVector_mem, smul_comm (n : K) a])
    (fun t j i => g t j (Pi.single i 1)) (fun t => LinearMap.toSpanSingleton K _ (b t • u))
    (fun t => (LinearMap.finrank_range_le _).trans (finrank_self K).le) fun i a => by
      rw [LinearMap.toSpanSingleton_apply, map_smul, ← contrAlternating_single,
        alternatingMap_apply_eq_det_smul, hg, sum_smul, smul_sum]
      refine sum_congr rfl fun t _ => ?_
      rw [LinearMap.toSpanSingleton_apply, smul_smul, smul_smul, smul_smul]
      congr 1
      change a * (b t * ∏ j, g t j (Pi.single (i j) 1)) = _
      ring
  simpa using h

theorem factorial_mul_prod_choose_pred (n : ℕ) :
    n.factorial * ∏ j ∈ range n, n.choose j = n ^ n * ∏ j ∈ range n, (n - 1).choose j := by
  have h : ∀ j ∈ range n, (n - j) * n.choose j = n * (n - 1).choose j := by
    intro j hj
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := mem_range.1 hj; omega⟩
    have := Nat.choose_mul_succ_eq m j
    rw [Nat.add_sub_cancel]
    linarith
  have h₂ : ∏ j ∈ range n, (n - j) = n.factorial := by
    rw [← Finset.prod_range_reflect, ← Finset.prod_range_add_one_eq_factorial]
    refine prod_congr rfl fun j hj => ?_
    have := mem_range.1 hj
    omega
  rw [← h₂, ← prod_mul_distrib, prod_congr rfl h, prod_mul_distrib, prod_const, card_range]

/-- `n^(n-1) ≤ detRank K n * (n-1)!` over every field of characteristic `0`. -/
theorem pow_le_detRank_mul_factorial : n ^ (n - 1) ≤ detRank K n * (n - 1).factorial := by
  rcases n with _ | n
  · have := prod_choose_le_detRank_mul K 0
    simpa using this
  have h₀ : 0 < ∏ j ∈ range (n + 1), n.choose j :=
    prod_pos fun j hj => Nat.choose_pos (Nat.lt_succ_iff.1 (mem_range.1 hj))
  have h₁ := Nat.mul_le_mul_left (n + 1).factorial (prod_choose_le_detRank_mul K (n + 1))
  rw [factorial_mul_prod_choose_pred, Nat.add_sub_cancel, ← mul_assoc] at h₁
  have h₂ := Nat.le_of_mul_le_mul_right h₁ h₀
  rw [Nat.factorial_succ, pow_succ', mul_assoc] at h₂
  rw [Nat.add_sub_cancel, mul_comm (detRank K (n + 1))]
  exact Nat.le_of_mul_le_mul_left h₂ n.succ_pos

/-- **Lower bound for the tensor rank of the determinant**: over every field `K` of characteristic
`0`, `n^(n-1) / (n-1)! ≤ detRank K n`. This is the inequality quoted after Definition 1.2 of
arXiv:2509.22333 for `K = ℝ`, from arXiv:2503.12032. -/
theorem pow_div_factorial_le_detRank :
    (n : ℝ) ^ (n - 1) / (n - 1).factorial ≤ detRank K n := by
  rw [div_le_iff₀ (by exact_mod_cast (n - 1).factorial_pos)]
  exact_mod_cast pow_le_detRank_mul_factorial K n

theorem pow_pred_div_factorial_pred {n : ℕ} (hn : n ≠ 0) :
    (n : ℝ) ^ (n - 1) / (n - 1).factorial = (n : ℝ) ^ n / n.factorial := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.factorial_succ, pow_succ', Nat.cast_mul,
    mul_div_mul_left]
  positivity

/-- The rank of the determinant grows at least exponentially: `e^(n-1) / √n ≤ detRank K n`. -/
theorem exp_div_sqrt_le_detRank {n : ℕ} (hn : n ≠ 0) :
    Real.exp (n - 1) / √n ≤ detRank K n := by
  refine le_trans ?_ (pow_div_factorial_le_detRank K n)
  rw [pow_pred_div_factorial_pred hn]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have h := Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  simp only [Function.comp_apply, Nat.succ_eq_add_one, zero_add, Stirling.stirlingSeq_one] at h
  have hN : (0 : ℝ) < (m.succ : ℕ) := by exact_mod_cast m.succ_pos
  rw [Nat.succ_eq_add_one] at hN ⊢
  generalize m + 1 = N at h hN
  rw [Stirling.stirlingSeq, div_le_div_iff₀ (by positivity) (by positivity),
    Real.sqrt_mul (by norm_num), div_pow] at h
  have h₁ : (N.factorial : ℝ) ≤ Real.exp 1 * (√N * ((N : ℝ) ^ N / Real.exp 1 ^ N)) :=
    le_of_mul_le_mul_right (h.trans_eq (by ring)) (by positivity : (0 : ℝ) < √2)
  have h₂ : Real.exp (N - 1) * Real.exp 1 = Real.exp 1 ^ N := by
    rw [← Real.exp_add, ← Real.exp_nat_mul, sub_add_cancel, mul_one]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc _ ≤ Real.exp (N - 1) * (Real.exp 1 * (√N * ((N : ℝ) ^ N / Real.exp 1 ^ N))) := by gcongr
    _ = _ := by
      rw [← mul_assoc, h₂]
      field_simp

/-- The lower bound `n^(n-1) / (n-1)!` is asymptotically equal to `eⁿ / √(2πn)`. -/
theorem isEquivalent_pow_div_factorial :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (n : ℝ) ^ (n - 1) / (n - 1).factorial)
      fun n : ℕ => Real.exp n / √(2 * Real.pi * n) := by
  have h := (Asymptotics.IsEquivalent.refl (u := fun n : ℕ => (n : ℝ) ^ n)
    (l := Filter.atTop)).div Stirling.factorial_isEquivalent_stirling
  refine (h.congr_left ?_).congr_right ?_
  · filter_upwards [Filter.eventually_ne_atTop 0] with n hn
    exact (pow_pred_div_factorial_pred hn).symm
  · filter_upwards [Filter.eventually_ne_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have h₂ : Real.exp n = Real.exp 1 ^ n := by rw [← Real.exp_nat_mul, mul_one]
    rw [Pi.div_apply, h₂, div_pow, mul_right_comm 2 (n : ℝ)]
    field_simp

end TopComb
