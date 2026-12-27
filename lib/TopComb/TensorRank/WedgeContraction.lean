module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.Flat.Basic

/-!
# Exterior multiplications and contractions on tensor products

Let `V = K^ι` with standard basis `eᵢ`, and let `Λ` be the exterior algebra of `V`, with the
exterior multiplications `wedge i : x ↦ eᵢ ∧ x` and the contractions `contr i` with the coordinate
forms. A module `M` with families of operators `u i`, `c i` that satisfy the same anticommutation
relations (`IsFermionic u c`) has the number operator `N = ∑ᵢ uᵢ cᵢ`; on `⋀ᵏ V` it is multiplication
by `k`. On `M ⊗ Λ` the operators
`F = ∑ᵢ cᵢ ⊗ (eᵢ ∧ ·)` and `E = ∑ᵢ uᵢ ⊗ contr i` satisfy `E F - F E = N ⊗ 1 - 1 ⊗ N`.

## Main results

* `IsFermionic.eq_zero_of_transfer_eq_zero`: over a field of characteristic `0`, the operator `F`
  is injective on the part of `M ⊗ ⋀^q V` on which `N ⊗ 1` is multiplication by `q + 1`. If
  `F x = 0`, then `F Eᵐ⁺¹ x = -(m + 1)² Eᵐ x`, and `E^(q+1) x = 0` because `E` lowers the degree in
  the second factor; hence `x = 0`.
* `finrank_range_wedge_le`: for `v ∈ Kⁿ` the map `⋀ᵏ Kⁿ → Λ`, `x ↦ v ∧ x`, has rank at most
  `(n - 1).choose k`.
-/

@[expose] public section

noncomputable section

open Module TensorProduct

namespace TopComb.WedgeContraction

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {M : Type*} [AddCommGroup M] [Module K M]

/-- The canonical anticommutation relations for two families `u`, `c` of operators. -/
structure IsFermionic (u c : ι → End K M) : Prop where
  /-- `cᵢ uⱼ + uⱼ cᵢ = δᵢⱼ` -/
  annihilate_create : ∀ i j x, c i (u j x) = (if i = j then x else 0) - u j (c i x)
  /-- `uᵢ uⱼ + uⱼ uᵢ = 0` -/
  create_create : ∀ i j x, u i (u j x) = -u j (u i x)
  /-- `cᵢ cⱼ + cⱼ cᵢ = 0` -/
  annihilate_annihilate : ∀ i j x, c i (c j x) = -c j (c i x)

/-- The number operator `∑ᵢ uᵢ cᵢ`. -/
def number (u c : ι → End K M) : End K M := ∑ i, u i ∘ₗ c i

omit [DecidableEq ι] in
theorem number_apply (u c : ι → End K M) (x : M) : number u c x = ∑ i, u i (c i x) := by
  simp [number]

/-- The exterior algebra of `K^ι`. -/
abbrev Ext (K : Type*) [Field K] (ι : Type*) := ExteriorAlgebra K (ι → K)

/-- Exterior multiplication by the `i`-th basis vector. -/
def wedge (i : ι) : End K (Ext K ι) := LinearMap.mulLeft K (ExteriorAlgebra.ι K (Pi.single i 1))

/-- Contraction with the `i`-th coordinate form. -/
def contr (i : ι) : End K (Ext K ι) :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K (ι → K))) (LinearMap.proj i)

omit [Fintype ι] [DecidableEq ι] in
theorem contr_ι_mul (i : ι) (v : ι → K) (x : Ext K ι) :
    contr i (ExteriorAlgebra.ι K v * x) = v i • x - ExteriorAlgebra.ι K v * contr i x :=
  CliffordAlgebra.contractLeft_ι_mul (Q := (0 : QuadraticForm K (ι → K))) (LinearMap.proj i) v x

omit [Fintype ι] [DecidableEq ι] in
theorem contr_algebraMap (i : ι) (a : K) : contr i (algebraMap K (Ext K ι) a) = 0 :=
  CliffordAlgebra.contractLeft_algebraMap (0 : QuadraticForm K (ι → K)) (LinearMap.proj i) a

omit [Fintype ι] [DecidableEq ι] in
theorem ι_mul_ι_mul (v w : ι → K) (x : Ext K ι) : ExteriorAlgebra.ι K v *
    (ExteriorAlgebra.ι K w * x) = -(ExteriorAlgebra.ι K w * (ExteriorAlgebra.ι K v * x)) := by
  have h : ExteriorAlgebra.ι K v * ExteriorAlgebra.ι K w
      + ExteriorAlgebra.ι K w * ExteriorAlgebra.ι K v = 0 :=
    CliffordAlgebra.ι_mul_ι_add_swap_of_isOrtho (Q := (0 : QuadraticForm K (ι → K)))
      (by simp [QuadraticMap.isOrtho_def])
  rw [← mul_assoc, ← mul_assoc, eq_neg_of_add_eq_zero_left h, neg_mul]

omit [Fintype ι] in
/-- The operators of the exterior algebra satisfy the anticommutation relations. -/
theorem isFermionic_ext : IsFermionic (wedge (K := K) (ι := ι)) contr where
  annihilate_create i j x := by
    simp only [wedge, LinearMap.mulLeft_apply, contr_ι_mul, Pi.single_apply]
    split_ifs <;> simp
  create_create i j x := ι_mul_ι_mul _ _ x
  annihilate_annihilate i j x := CliffordAlgebra.contractLeft_comm _ _ x

theorem number_ι_mul (v : ι → K) (x : Ext K ι) : number wedge contr (ExteriorAlgebra.ι K v * x)
    = ExteriorAlgebra.ι K v * x + ExteriorAlgebra.ι K v * number wedge contr x := by
  have h : ∑ i, v i • ExteriorAlgebra.ι K (Pi.single i (1 : K)) = ExteriorAlgebra.ι K v := by
    simp_rw [← map_smul, ← map_sum]
    congr 1
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  simp only [number_apply, wedge, LinearMap.mulLeft_apply, contr_ι_mul, mul_sub, mul_smul_comm,
    Finset.sum_sub_distrib, Finset.mul_sum]
  conv_rhs => rw [← h, Finset.sum_mul]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [h, ι_mul_ι_mul, neg_neg]

/-- The number operator is multiplication by `k` on `⋀ᵏ`. -/
theorem number_of_mem {k : ℕ} {x : Ext K ι} (hx : x ∈ ⋀[K]^k (ι → K)) :
    number wedge contr x = (k : K) • x := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r => simp [number_apply, contr_algebraMap]
  | add x y i hx hy h₁ h₂ => rw [map_add, h₁, h₂, smul_add]
  | mem_mul m hm i x hx h =>
    obtain ⟨v, rfl⟩ := hm
    rw [number_ι_mul, h, mul_smul_comm, Nat.cast_succ, add_smul, one_smul, add_comm]

omit [Fintype ι] [DecidableEq ι] in
/-- Contraction lowers the degree by one. -/
theorem contr_mem (i : ι) {k : ℕ} {x : Ext K ι} (hx : x ∈ ⋀[K]^(k + 1) (ι → K)) :
    contr i x ∈ ⋀[K]^k (ι → K) := by
  induction k generalizing x with
  | zero =>
    rw [ExteriorAlgebra.exteriorPower, zero_add, pow_one] at hx
    obtain ⟨v, rfl⟩ := hx
    have := contr_ι_mul i v (1 : Ext K ι)
    rw [mul_one, ← map_one (algebraMap K _), contr_algebraMap, mul_zero, sub_zero] at this
    rw [this, ExteriorAlgebra.exteriorPower, pow_zero]
    exact Submodule.smul_mem _ _ (by simp)
  | succ k ih =>
    rw [ExteriorAlgebra.exteriorPower, pow_succ'] at hx
    induction hx using Submodule.mul_induction_on' with
    | mem_mul_mem m hm y hy =>
      obtain ⟨v, rfl⟩ := hm
      rw [contr_ι_mul]
      refine Submodule.sub_mem _ (Submodule.smul_mem _ _ hy) ?_
      rw [ExteriorAlgebra.exteriorPower, pow_succ']
      exact Submodule.mul_mem_mul ⟨v, rfl⟩ (ih hy)
    | add x _ y _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂

omit [Fintype ι] [DecidableEq ι] in
theorem contr_of_mem_zero (i : ι) {x : Ext K ι} (hx : x ∈ ⋀[K]^0 (ι → K)) : contr i x = 0 := by
  rw [ExteriorAlgebra.exteriorPower, pow_zero] at hx
  obtain ⟨a, rfl⟩ := Submodule.mem_one.1 hx
  exact contr_algebraMap i a

namespace IsFermionic

variable {u c : ι → End K M}

theorem number_create (h : IsFermionic u c) (i : ι) (x : M) :
    number u c (u i x) = u i (number u c x) + u i x := by
  simp only [number_apply, h.annihilate_create, map_sub, Finset.sum_sub_distrib, map_sum]
  rw [sub_eq_neg_add, ← Finset.sum_neg_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by rw [h.create_create, neg_neg]
  · rw [Finset.sum_eq_single i] <;> simp +contextual

theorem number_annihilate (h : IsFermionic u c) (i : ι) (x : M) :
    number u c (c i x) = c i (number u c x) - c i x := by
  simp only [number_apply, h.annihilate_create, Finset.sum_sub_distrib, map_sum]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i), sub_sub_cancel_left,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [h.annihilate_annihilate, map_neg]

omit [Fintype ι] in
/-- The operators act on the first factor of a tensor product. -/
theorem rTensor (h : IsFermionic u c) (P : Type*) [AddCommGroup P] [Module K P] :
    IsFermionic (fun i => (u i).rTensor P) fun i => (c i).rTensor P where
  annihilate_create i j x := by
    induction x with
    | add x y hx hy => simp only [map_add, hx, hy]; split_ifs <;> abel
    | tmul x y =>
      simp only [LinearMap.rTensor_tmul, h.annihilate_create, sub_tmul]
      split_ifs <;> simp
  create_create i j x := by
    induction x with
    | add x y hx hy => simp only [map_add, hx, hy, neg_add]
    | tmul x y => simp only [LinearMap.rTensor_tmul, h.create_create i j, neg_tmul]
  annihilate_annihilate i j x := by
    induction x with
    | add x y hx hy => simp only [map_add, hx, hy, neg_add]
    | tmul x y => simp only [LinearMap.rTensor_tmul, h.annihilate_annihilate i j, neg_tmul]

end IsFermionic

/-- The operator `F = ∑ᵢ cᵢ ⊗ (eᵢ ∧ ·)` on `M ⊗ Λ`. -/
def transfer (c : ι → End K M) : End K (M ⊗[K] Ext K ι) := ∑ i, TensorProduct.map (c i) (wedge i)

/-- The operator `E = ∑ᵢ uᵢ ⊗ contr i` on `M ⊗ Λ`. -/
def cotransfer (u : ι → End K M) : End K (M ⊗[K] Ext K ι) := ∑ i, TensorProduct.map (u i) (contr i)

theorem transfer_tmul (c : ι → End K M) (x : M) (y : Ext K ι) :
    transfer c (x ⊗ₜ y) = ∑ i, c i x ⊗ₜ wedge i y := by
  simp [transfer, LinearMap.sum_apply]

omit [DecidableEq ι] in
theorem cotransfer_tmul (u : ι → End K M) (x : M) (y : Ext K ι) :
    cotransfer u (x ⊗ₜ y) = ∑ i, u i x ⊗ₜ contr i y := by
  simp [cotransfer, LinearMap.sum_apply]

/-- The difference `N ⊗ 1 - 1 ⊗ N` of the number operators of the two factors. -/
def weight (u c : ι → End K M) : End K (M ⊗[K] Ext K ι) :=
  (number u c).rTensor _ - (number wedge contr).lTensor M

theorem weight_tmul (u c : ι → End K M) (x : M) (y : Ext K ι) :
    weight u c (x ⊗ₜ y) = number u c x ⊗ₜ y - x ⊗ₜ number wedge contr y := by
  simp [weight]

variable {u c : ι → End K M}

/-- `E F - F E = N ⊗ 1 - 1 ⊗ N`. -/
theorem cotransfer_transfer (h : IsFermionic u c) (x : M ⊗[K] Ext K ι) :
    cotransfer u (transfer c x) = transfer c (cotransfer u x) + weight u c x := by
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | tmul x y =>
    simp only [transfer_tmul, cotransfer_tmul, weight_tmul, map_sum, number_apply, sum_tmul,
      tmul_sum]
    have h₁ : ∀ i j, u j (c i x) ⊗ₜ[K] contr j (wedge i y)
        = (if j = i then u j (c i x) ⊗ₜ y else 0) - u j (c i x) ⊗ₜ wedge i (contr j y) := by
      intro i j
      rw [isFermionic_ext.annihilate_create, tmul_sub]
      split_ifs <;> simp
    have h₂ : ∀ i j, c i (u j x) ⊗ₜ[K] wedge i (contr j y)
        = (if i = j then x ⊗ₜ wedge i (contr j y) else 0) - u j (c i x) ⊗ₜ wedge i (contr j y) := by
      intro i j
      rw [h.annihilate_create, sub_tmul]
      split_ifs <;> simp
    simp_rw [h₁, h₂, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    rw [Finset.sum_comm (f := fun i j => u j (c i x) ⊗ₜ[K] wedge i (contr j y))]
    simp only [Finset.mem_univ, ite_true]
    abel

/-- `E` raises the weight by `2`. -/
theorem weight_cotransfer (h : IsFermionic u c) (x : M ⊗[K] Ext K ι) :
    weight u c (cotransfer u x) = cotransfer u (weight u c x) + (2 : K) • cotransfer u x := by
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]; abel
  | tmul x y =>
    simp only [cotransfer_tmul, weight_tmul, map_sum, map_sub, h.number_create,
      isFermionic_ext.number_annihilate, add_tmul, tmul_sub, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, two_smul]
    abel

/-- The image of `M ⊗ ⋀^q` in `M ⊗ Λ`. -/
def degreePart (K M ι : Type*) [Field K] [AddCommGroup M] [Module K M] (q : ℕ) :
    Submodule K (M ⊗[K] Ext K ι) :=
  LinearMap.range ((⋀[K]^q (ι → K)).subtype.lTensor M)

omit [DecidableEq ι] in
theorem cotransfer_mem (u : ι → End K M) {q : ℕ} {x : M ⊗[K] Ext K ι}
    (hx : x ∈ degreePart K M ι (q + 1)) : cotransfer u x ∈ degreePart K M ι q := by
  obtain ⟨x, rfl⟩ := hx
  induction x with
  | add x y hx hy => simp only [map_add]; exact Submodule.add_mem _ hx hy
  | tmul x y =>
    simp only [LinearMap.lTensor_tmul, cotransfer_tmul]
    exact Submodule.sum_mem _ fun i _ => ⟨u i x ⊗ₜ ⟨contr i y, contr_mem i y.2⟩, rfl⟩

omit [DecidableEq ι] in
theorem cotransfer_of_mem_zero (u : ι → End K M) {x : M ⊗[K] Ext K ι}
    (hx : x ∈ degreePart K M ι 0) : cotransfer u x = 0 := by
  obtain ⟨x, rfl⟩ := hx
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | tmul x y => simp [cotransfer_tmul, contr_of_mem_zero _ y.2]

omit [DecidableEq ι] in
theorem cotransfer_pow_mem_zero (u : ι → End K M) (q : ℕ) {x : M ⊗[K] Ext K ι}
    (hx : x ∈ degreePart K M ι q) : (cotransfer u ^ (q + 1)) x = 0 := by
  induction q generalizing x with
  | zero => simpa using cotransfer_of_mem_zero u hx
  | succ q ih => rw [pow_succ, mul_apply_eq_comp]; exact ih (cotransfer_mem u hx)

/-- If `F x = 0` and `x` has weight `1`, then `F Eᵐ⁺¹ x = -(m + 1)² Eᵐ x`. -/
theorem transfer_cotransfer_pow (h : IsFermionic u c) {x : M ⊗[K] Ext K ι}
    (hF : transfer c x = 0) (hw : weight u c x = x) (m : ℕ) :
    transfer c ((cotransfer u ^ (m + 1)) x) = -((m + 1 : K) ^ 2) • (cotransfer u ^ m) x := by
  have hwm : ∀ m : ℕ, weight u c ((cotransfer u ^ m) x)
      = (2 * m + 1 : K) • (cotransfer u ^ m) x := by
    intro m
    induction m with
    | zero => simp [hw]
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, weight_cotransfer h, ih, map_smul, ← add_smul]
      congr 1
      push_cast
      ring
  induction m with
  | zero =>
    have := cotransfer_transfer h x
    rw [hF, map_zero, hw] at this
    simpa using eq_neg_of_add_eq_zero_left this.symm
  | succ m ih =>
    have := cotransfer_transfer h ((cotransfer u ^ (m + 1)) x)
    rw [ih, hwm, map_smul, ← mul_apply_eq_comp, ← pow_succ', ← mul_apply_eq_comp (cotransfer u),
      ← pow_succ'] at this
    rw [eq_sub_iff_add_eq.2 this.symm, ← sub_smul]
    congr 1
    push_cast
    ring

/-- **Injectivity of `F = ∑ᵢ cᵢ ⊗ (eᵢ ∧ ·)`.** Over a field of characteristic `0`, `F` is injective
on the part of `M ⊗ ⋀^q` on which `N ⊗ 1` is multiplication by `q + 1`. -/
theorem IsFermionic.eq_zero_of_transfer_eq_zero [CharZero K] (h : IsFermionic u c) {q : ℕ}
    {x : M ⊗[K] Ext K ι} (hx : x ∈ degreePart K M ι q)
    (hN : (number u c).rTensor _ x = (q + 1 : K) • x) (hF : transfer c x = 0) : x = 0 := by
  have hw : weight u c x = x := by
    have : (number wedge contr).lTensor M x = (q : K) • x := by
      obtain ⟨x, rfl⟩ := hx
      clear hN hF
      induction x with
      | add x y hx hy => simp only [map_add, hx, hy, smul_add]
      | tmul x y => simp [number_of_mem y.2]
    rw [weight, LinearMap.sub_apply, hN, this, ← sub_smul, add_sub_cancel_left, one_smul]
  have key : ∀ m : ℕ, (cotransfer u ^ m) x = 0 → x = 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      have := transfer_cotransfer_pow h hF hw m
      rw [hm, map_zero, eq_comm, smul_eq_zero, neg_eq_zero] at this
      exact ih (this.resolve_left (pow_ne_zero _ (by exact_mod_cast m.succ_ne_zero)))
  exact key _ (cotransfer_pow_mem_zero u q hx)

/-- If `p` is a projection along `v`, then `v ∧ p(x) = v ∧ x`. -/
theorem ι_mul_map {V : Type*} [AddCommGroup V] [Module K V] {v : V} {f : V →ₗ[K] K}
    {p : V →ₗ[K] V} (hp : ∀ w, p w = w - f w • v) (x : ExteriorAlgebra K V) :
    ExteriorAlgebra.ι K v * ExteriorAlgebra.map p x = ExteriorAlgebra.ι K v * x := by
  have anti : ∀ w : V, ExteriorAlgebra.ι K v * ExteriorAlgebra.ι K w
      = -(ExteriorAlgebra.ι K w * ExteriorAlgebra.ι K v) := fun w =>
    eq_neg_of_add_eq_zero_left (CliffordAlgebra.ι_mul_ι_add_swap_of_isOrtho
      (Q := (0 : QuadraticForm K V)) (by simp [QuadraticMap.isOrtho_def]))
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => exact congrArg _ (AlgHom.commutes _ r)
  | add x y hx hy => rw [map_add, mul_add, mul_add, hx, hy]
  | ι_mul x w hx =>
    change ExteriorAlgebra.ι K v * ExteriorAlgebra.map p (ExteriorAlgebra.ι K w * x)
      = ExteriorAlgebra.ι K v * (ExteriorAlgebra.ι K w * x)
    rw [map_mul, ExteriorAlgebra.map_apply_ι, hp, map_sub, map_smul, sub_mul, mul_sub,
      smul_mul_assoc, mul_smul_comm, ← mul_assoc (ExteriorAlgebra.ι K v) (ExteriorAlgebra.ι K v),
      ExteriorAlgebra.ι_sq_zero, zero_mul, smul_zero, sub_zero, ← mul_assoc, anti, neg_mul,
      mul_assoc, hx, ← mul_assoc, ← mul_assoc, anti, neg_mul]

omit [DecidableEq ι] in
/-- Exterior multiplication by a vector of `Kⁿ` has rank at most `(n - 1).choose k` on `⋀ᵏ Kⁿ`. -/
theorem finrank_range_wedge_le (v : ι → K) (k : ℕ) :
    finrank K (LinearMap.range (LinearMap.mulLeft K (ExteriorAlgebra.ι K v) ∘ₗ
      (⋀[K]^k (ι → K)).subtype)) ≤ (Fintype.card ι - 1).choose k := by
  by_cases hv : v = 0
  · subst hv
    have : LinearMap.mulLeft K (ExteriorAlgebra.ι K (0 : ι → K)) ∘ₗ
        (⋀[K]^k (ι → K)).subtype = 0 := by
      ext x; simp
    rw [this, LinearMap.range_zero, finrank_bot]
    exact Nat.zero_le _
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  replace hi : v i ≠ 0 := hi
  let f : (ι → K) →ₗ[K] K := (v i)⁻¹ • LinearMap.proj i
  let U : Submodule K (ι → K) := LinearMap.ker (LinearMap.proj i : (ι → K) →ₗ[K] K)
  let p : (ι → K) →ₗ[K] (ι → K) := LinearMap.id - f.smulRight v
  let p' : (ι → K) →ₗ[K] U := p.codRestrict U fun w => by
    simp only [U, p, f, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.smulRight_apply, LinearMap.smul_apply, LinearMap.proj_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hU : finrank K U ≤ Fintype.card ι - 1 := by
    have h₁ := LinearMap.finrank_range_add_finrank_ker (LinearMap.proj i : (ι → K) →ₗ[K] K)
    rw [LinearMap.range_eq_top.2 (LinearMap.proj_surjective i), finrank_top, finrank_self,
      finrank_fintype_fun_eq_card] at h₁
    change finrank K (LinearMap.ker _) ≤ _
    omega
  let g : ⋀[K]^k U →ₗ[K] Ext K ι := LinearMap.mulLeft K (ExteriorAlgebra.ι K v) ∘ₗ
    (ExteriorAlgebra.map U.subtype).toLinearMap ∘ₗ (⋀[K]^k U).subtype
  have hfac : LinearMap.mulLeft K (ExteriorAlgebra.ι K v) ∘ₗ (⋀[K]^k (ι → K)).subtype
      = g ∘ₗ exteriorPower.map k p' := by
    ext x
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, g,
      LinearMap.mulLeft_apply, Submodule.subtype_apply, AlgHom.toLinearMap_apply,
      exteriorPower.map_apply_ιMulti, exteriorPower.ιMulti_apply_coe,
      ExteriorAlgebra.map_apply_ιMulti]
    rw [← ι_mul_map (v := v) (f := f) (p := p) (fun w => by simp [p]),
      ExteriorAlgebra.map_apply_ιMulti]
    rfl
  rw [hfac]
  calc _ ≤ finrank K (LinearMap.range g) :=
        Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
    _ ≤ finrank K (⋀[K]^k U) := LinearMap.finrank_range_le g
    _ = (finrank K U).choose k := exteriorPower.finrank_eq ..
    _ ≤ _ := Nat.choose_le_choose k hU

end TopComb.WedgeContraction
