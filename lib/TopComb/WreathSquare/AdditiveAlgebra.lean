module

public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Finsupp.SumProd
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Tactic.Ring

/-!
# A basis from an exact sequence with an exchange of factors

Let `A` be a commutative algebra over a field `K` of characteristic two, `f ∈ A`, `M` a vector
space with an endomorphism `τ`, and let `p : A → M`, `t : M → A` be linear maps such that the
sequence `A --f--> A --p--> M --t--> A --f--> A` is exact and `p (t y) = y + τ y`. Suppose that `M`
has a basis `b ((i, j), e)`, `i, j ∈ I`, `e ∈ {0, 1}`, with `τ (b ((i, j), e)) = b ((j, i), e)`,
and that there are elements `P i ∈ A` with `p (P i) = b ((i, i), 0)` and
`t (b ((i, i), 1)) = P i f^k`, where `f^{k+1} = 0` (`IsSwapSequence`).

**Theorem** (`IsSwapSequence.basis`). For a linear order on `I` the elements `P i f^j`, `j ≤ k`, and
`t (b ((i, j), e))`, `i < j`, form a basis of `A`.

This is the algebraic part of the computation of the cohomology of `(X × X × S^k)/±`: `A` is the
cohomology of this space, `M` that of `X × X × S^k`, `f` the class of the double cover and `t` the
transfer.
-/

@[expose] public section

open Module

namespace TopComb.WreathSquare

variable {K A M I : Type*} [Field K] [CommRing A] [Algebra K A] [AddCommGroup M] [Module K M]

/-- The exact sequence of a double cover whose total space has a basis of classes that are permuted
by the deck transformation `τ`; the fixed classes `b ((i, i), 0)` are the images of elements `P i`,
and `t (b ((i, i), 1)) = P i f^k`. -/
structure IsSwapSequence (f : A) (k : ℕ) (p : A →ₗ[K] M) (t : M →ₗ[K] A) (τ : M →ₗ[K] M)
    (b : Basis ((I × I) × Fin 2) K M) (P : I → A) : Prop where
  /-- The composition of the two maps. -/
  p_t (y : M) : p (t y) = y + τ y
  /-- Exactness at the total space. -/
  t_p (x : A) : t (p x) = 0
  /-- Exactness at the base. -/
  mul_eq_zero {x : A} : f * x = 0 → ∃ y, t y = x
  /-- Transfers are annihilated by `f`. -/
  mul_t (y : M) : f * t y = 0
  /-- Exactness at the base, for the kernel of `p`. -/
  ker_p {x : A} : p x = 0 → ∃ y, f * y = x
  /-- Multiples of `f` vanish on the total space. -/
  p_mul (x : A) : p (f * x) = 0
  /-- The element `f` is nilpotent. -/
  pow_eq_zero : f ^ (k + 1) = 0
  /-- The deck transformation exchanges the indices. -/
  swap (i j : I) (e : Fin 2) : τ (b ((i, j), e)) = b ((j, i), e)
  /-- The classes `P i` lift the first family of fixed classes. -/
  p_P (i : I) : p (P i) = b ((i, i), 0)
  /-- The transfers of the second family of fixed classes. -/
  t_diag (i : I) : t (b ((i, i), 1)) = P i * f ^ k

namespace IsSwapSequence

/-- The pairs `i < j`. -/
abbrev Pairs (I : Type*) [LT I] : Type _ := {q : I × I // q.1 < q.2}

section Coordinates

variable (b : Basis ((I × I) × Fin 2) K M)

/-- Sums of the classes `b ((i, i), e)`. -/
noncomputable def diag (e : Fin 2) : (I →₀ K) →ₗ[K] M :=
  Finsupp.linearCombination K fun i ↦ b ((i, i), e)

/-- Sums of the classes `b ((i, j), e)` with `i < j`. -/
noncomputable def upper [LT I] : (Pairs I × Fin 2 →₀ K) →ₗ[K] M :=
  Finsupp.linearCombination K fun s ↦ b (s.1.1, s.2)

theorem repr_linearCombination_comp {S : Type*} (g : S → (I × I) × Fin 2) (c : S →₀ K) :
    b.repr (Finsupp.linearCombination K (fun s ↦ b (g s)) c) = c.mapDomain g := by
  have h := Finsupp.linearCombination_mapDomain (v' := b) K g c
  exact (congrArg b.repr h.symm).trans (b.repr_linearCombination _)

theorem repr_diag (c : I →₀ K) (e : Fin 2) (i : I) : b.repr (diag b e c) ((i, i), e) = c i := by
  rw [diag, repr_linearCombination_comp b fun i ↦ ((i, i), e)]
  exact Finsupp.mapDomain_apply_of_injective
    (fun i j h ↦ (Prod.mk_inj.mp (Prod.mk_inj.mp h).1).1) c i

theorem repr_diag_of_ne (c : I →₀ K) (e e' : Fin 2) {i j : I} (h : i ≠ j) :
    b.repr (diag b e c) ((i, j), e') = 0 := by
  rw [diag, repr_linearCombination_comp b fun i ↦ ((i, i), e)]
  refine Finsupp.mapDomain_of_notMem_range _ _ ?_
  rintro ⟨i', h'⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk_inj.mp (Prod.mk_inj.mp h').1
  exact h rfl

variable [LinearOrder I]

theorem repr_upper (v : Pairs I × Fin 2 →₀ K) (s : Pairs I × Fin 2) :
    b.repr (upper b v) (s.1.1, s.2) = v s := by
  rw [upper, repr_linearCombination_comp b fun s : Pairs I × Fin 2 ↦ (s.1.1, s.2)]
  exact Finsupp.mapDomain_apply_of_injective (f := fun s : Pairs I × Fin 2 ↦ (s.1.1, s.2))
    (fun s s' h ↦ Prod.ext (Subtype.ext (Prod.mk_inj.mp h).1) (Prod.mk_inj.mp h).2) v s

theorem repr_upper_swap (v : Pairs I × Fin 2 →₀ K) (s : Pairs I × Fin 2) :
    b.repr (upper b v) ((s.1.1.2, s.1.1.1), s.2) = 0 := by
  rw [upper, repr_linearCombination_comp b fun s : Pairs I × Fin 2 ↦ (s.1.1, s.2)]
  refine Finsupp.mapDomain_of_notMem_range _ _ ?_
  rintro ⟨s', h⟩
  have h1 : s'.1.1 = (s.1.1.2, s.1.1.1) := (Prod.mk_inj.mp h).1
  have h2 := s'.1.2
  rw [h1] at h2
  exact lt_asymm h2 s.1.2

/-- Every element is a sum of elements `b ((i, i), e)` and `b ((i, j), e)`, `i ≠ j`. -/
theorem exists_decomposition {τ : M →ₗ[K] M}
    (hτ : ∀ i j e, τ (b ((i, j), e)) = b ((j, i), e)) (y : M) :
    ∃ c₀ c₁ v v', y = diag b 0 c₀ + diag b 1 c₁ + upper b v + τ (upper b v') := by
  classical
  have hy : y ∈ Submodule.span K (Set.range b) := b.span_eq ▸ Submodule.mem_top
  induction hy using Submodule.span_induction with
  | zero => exact ⟨0, 0, 0, 0, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨c₀, c₁, v, v', rfl⟩ := hy
    obtain ⟨d₀, d₁, w, w', rfl⟩ := hz
    exact ⟨c₀ + d₀, c₁ + d₁, v + w, v' + w', by simp only [map_add]; abel⟩
  | smul r y _ hy =>
    obtain ⟨c₀, c₁, v, v', rfl⟩ := hy
    exact ⟨r • c₀, r • c₁, r • v, r • v', by simp only [map_smul, smul_add]⟩
  | mem y hy =>
    obtain ⟨⟨⟨i, j⟩, e⟩, rfl⟩ := hy
    rcases lt_trichotomy i j with h | rfl | h
    · refine ⟨0, 0, Finsupp.single (⟨(i, j), h⟩, e) 1, 0, ?_⟩
      simp [upper]
    · fin_cases e
      · exact ⟨Finsupp.single i 1, 0, 0, 0, by simp [diag]⟩
      · exact ⟨0, Finsupp.single i 1, 0, 0, by simp [diag]⟩
    · refine ⟨0, 0, 0, Finsupp.single (⟨(j, i), h⟩, e) 1, ?_⟩
      simp [upper, hτ]

end Coordinates

variable {f : A} {k : ℕ} {p : A →ₗ[K] M} {t : M →ₗ[K] A} {τ : M →ₗ[K] M}
  {b : Basis ((I × I) × Fin 2) K M} {P : I → A}

/-- Sums of the elements `P i`. -/
noncomputable def lift (K : Type*) {A I : Type*} [Field K] [CommRing A] [Algebra K A] (P : I → A) :
    (I →₀ K) →ₗ[K] A := Finsupp.linearCombination K P

variable (H : IsSwapSequence f k p t τ b P)

include H

theorem repr_swap (y : M) (i j : I) (e : Fin 2) :
    b.repr (τ y) ((i, j), e) = b.repr y ((j, i), e) := by
  have : Finsupp.lapply ((i, j), e) ∘ₗ b.repr.toLinearMap ∘ₗ τ =
      Finsupp.lapply ((j, i), e) ∘ₗ b.repr.toLinearMap := by
    refine b.ext fun s ↦ ?_
    obtain ⟨⟨i', j'⟩, e'⟩ := s
    classical
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, H.swap, Basis.repr_self,
      Finsupp.lapply_apply, Finsupp.single_apply, Prod.mk.injEq]
    simp only [and_comm (a := j' = i)]
  exact LinearMap.congr_fun this y

theorem p_lift (c : I →₀ K) : p (lift K P c) = diag b 0 c := by
  have : p ∘ₗ lift K P = diag b 0 := Finsupp.lhom_ext' fun i ↦ LinearMap.ext_ring (by
    simp [lift, diag, H.p_P])
  exact LinearMap.congr_fun this c

theorem t_diag_one (c : I →₀ K) : t (diag b 1 c) = lift K P c * f ^ k := by
  have : t ∘ₗ diag b 1 = LinearMap.mulRight K (f ^ k) ∘ₗ lift K P :=
    Finsupp.lhom_ext' fun i ↦ LinearMap.ext_ring (by simp [lift, diag, H.t_diag])
  exact LinearMap.congr_fun this c

theorem t_diag_zero (c : I →₀ K) : t (diag b 0 c) = 0 := by rw [← H.p_lift, H.t_p]

/-- If `y = ∑ c_i b ((i, i), 0) + ∑ d_i b ((i, i), 1) + u + τ u'` is invariant, with sums `u`, `u'`
of elements `b ((i, j), e)`, `i < j`, then `u = u'`. -/
theorem add_eq_zero_of_invariant [LinearOrder I] {c₀ c₁ : I →₀ K} {v v' : Pairs I × Fin 2 →₀ K}
    {y : M} (hy : y = diag b 0 c₀ + diag b 1 c₁ + upper b v + τ (upper b v')) (h : y + τ y = 0) :
    v + v' = 0 := by
  ext s
  have h1 (s : (I × I) × Fin 2) : b.repr y s + b.repr (τ y) s = 0 := by
    rw [← Finsupp.add_apply, ← map_add, h, map_zero, Finsupp.zero_apply]
  have h2 := h1 (s.1.1, s.2)
  have hs := s.1.2
  rw [show s.1.1 = (s.1.1.1, s.1.1.2) from rfl, H.repr_swap, hy] at h2
  simp only [map_add, Finsupp.add_apply, repr_diag_of_ne b _ _ _ hs.ne,
    repr_diag_of_ne b _ _ _ hs.ne', H.repr_swap, repr_upper_swap] at h2
  simpa [repr_upper] using h2

variable [CharP K 2]

omit H in
theorem add_self (K : Type*) {M : Type*} [Field K] [CharP K 2] [AddCommGroup M] [Module K M]
    (y : M) : y + y = 0 := by
  rw [← two_smul K y, CharTwo.two_eq_zero, zero_smul]

theorem t_swap (y : M) : t (τ y) = t y := by
  have h := H.t_p (t y)
  rw [H.p_t, map_add] at h
  exact add_left_cancel (h.trans (add_self K (t y)).symm)

/-- A sum of classes `b ((i, i), 0)` is not of the form `y + τ y`. -/
theorem eq_zero_of_diag_eq {c : I →₀ K} {y : M} (h : diag b 0 c = y + τ y) : c = 0 := by
  ext i
  rw [← repr_diag b c 0 i, h, map_add, Finsupp.add_apply, H.repr_swap, CharTwo.add_self_eq_zero]
  rfl

/-- The transfer of an element `y` is the sum of a multiple of `f^k` and of transfers of elements
`b ((i, j), e)`, `i < j`. The second part is zero if `y` is invariant. -/
theorem exists_t_eq [LinearOrder I] (y : M) : ∃ c v, t y = lift K P c * f ^ k + t (upper b v) ∧
    (y + τ y = 0 → v = 0) := by
  obtain ⟨c₀, c₁, v, v', hy⟩ := exists_decomposition b H.swap y
  refine ⟨c₁, v + v', ?_, H.add_eq_zero_of_invariant hy⟩
  rw [hy, map_add, map_add, map_add, H.t_swap, H.t_diag_zero, H.t_diag_one, zero_add, add_assoc,
    ← map_add t, ← map_add]

/-- The powers `f^j`, `j ≤ k`, are injective on the sums of the elements `P i`, modulo multiples of
`f`. -/
theorem eq_zero_of_pow_mul [LinearOrder I] {j : ℕ} (hj : j ≤ k) {c : I →₀ K} {w : A}
    (h : f ^ j * (lift K P c + f * w) = 0) : c = 0 := by
  induction j generalizing w with
  | zero =>
    refine H.eq_zero_of_diag_eq (y := 0) ?_
    rw [pow_zero, one_mul] at h
    have h1 := congrArg p h
    rw [map_add, H.p_mul, add_zero, H.p_lift, map_zero] at h1
    rw [h1, map_zero, add_zero]
  | succ j ih =>
    rw [pow_succ', mul_assoc] at h
    obtain ⟨y, hy⟩ := H.mul_eq_zero h
    have h1 := congrArg p hy
    rw [H.p_t] at h1
    cases j with
    | zero =>
      rw [pow_zero, one_mul, map_add, H.p_mul, add_zero, H.p_lift] at h1
      exact H.eq_zero_of_diag_eq h1.symm
    | succ j =>
      rw [pow_succ', mul_assoc, H.p_mul] at h1
      -- `y` is invariant, so its transfer is a sum of the elements `P i f^k`
      obtain ⟨c₁, v, h3, hv⟩ := H.exists_t_eq y
      rw [hv h1, map_zero, map_zero, add_zero] at h3
      rw [h3] at hy
      refine ih (by omega) (w := w + f ^ (k - (j + 2)) * lift K P c₁) ?_
      have h4 : f ^ (j + 1) * (f * (f ^ (k - (j + 2)) * lift K P c₁)) = lift K P c₁ * f ^ k := by
        rw [← mul_assoc, ← mul_assoc, ← pow_succ, ← pow_add, mul_comm]
        congr 2
        omega
      rw [mul_add f, ← add_assoc, mul_add, ← hy, h4]
      exact add_self K _

/-! ### The basis -/

/-- The elements `P i f^j`, `j ≤ k`, and `t (b ((i, j), e))`, `i < j`. -/
noncomputable def family {K A M I : Type*} [Field K] [CommRing A] [Algebra K A] [AddCommGroup M]
    [Module K M] [LT I] (f : A) (k : ℕ) (t : M →ₗ[K] A) (b : Basis ((I × I) × Fin 2) K M)
    (P : I → A) : (I × Fin (k + 1)) ⊕ (Pairs I × Fin 2) → A :=
  Sum.elim (fun s ↦ P s.1 * f ^ (s.2 : ℕ)) fun s ↦ t (b (s.1.1, s.2))

theorem coefficients_eq_zero [LinearOrder I] (n m : ℕ) (hn : m + n ≤ k + 1)
    (c : ℕ → I →₀ K) (h : f ^ m * ∑ j ∈ Finset.range n, f ^ j * lift K P (c j) = 0) :
    ∀ j < n, c j = 0 := by
  induction n generalizing m c with
  | zero => exact fun j hj ↦ (Nat.not_lt_zero j hj).elim
  | succ n ih =>
    have h1 : ∑ j ∈ Finset.range (n + 1), f ^ j * lift K P (c j) = lift K P (c 0) +
        f * ∑ j ∈ Finset.range n, f ^ j * lift K P (c (j + 1)) := by
      rw [Finset.sum_range_succ', pow_zero, one_mul, add_comm, Finset.mul_sum]
      simp only [pow_succ', mul_assoc]
    rw [h1] at h
    have h0 : c 0 = 0 := H.eq_zero_of_pow_mul (by omega) h
    rw [h0, map_zero, zero_add, ← mul_assoc, ← pow_succ] at h
    have h2 := ih (m + 1) (by omega) (fun j ↦ c (j + 1)) h
    rintro (_ | j) hj
    · exact h0
    · exact h2 j (by omega)

theorem linearIndependent_family [LinearOrder I] :
    LinearIndependent K (family f k t b P) := by
  rw [linearIndependent_iff]
  intro g hg
  obtain ⟨⟨a, v⟩, rfl⟩ := (Finsupp.sumFinsuppLEquivProdFinsupp K).symm.surjective g
  -- the coefficients of `f^j`
  let C (j : ℕ) : (I × Fin (k + 1) →₀ K) →ₗ[K] I →₀ K :=
    Finsupp.lsum K fun s ↦ if (s.2 : ℕ) = j then Finsupp.lsingle s.1 else 0
  have hC (i : I) (j : Fin (k + 1)) : C j a i = a (i, j) := by
    have : Finsupp.lapply i ∘ₗ C j = Finsupp.lapply (i, j) := by
      refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext_ring ?_
      classical
      obtain ⟨i', j'⟩ := s
      by_cases h : j' = j
      · subst h
        simp [C, Finsupp.single_apply]
      · simp [C, h, Fin.val_inj]
    exact LinearMap.congr_fun this a
  have h1 : Finsupp.linearCombination K (fun s : I × Fin (k + 1) ↦ P s.1 * f ^ (s.2 : ℕ)) a =
      ∑ j ∈ Finset.range (k + 1), f ^ j * lift K P (C j a) := by
    have : Finsupp.linearCombination K (fun s : I × Fin (k + 1) ↦ P s.1 * f ^ (s.2 : ℕ)) =
        ∑ j ∈ Finset.range (k + 1), LinearMap.mulLeft K (f ^ j) ∘ₗ lift K P ∘ₗ C j := by
      refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext_ring ?_
      simp only [LinearMap.comp_apply, LinearMap.sum_apply]
      rw [Finset.sum_eq_single_of_mem (s.2 : ℕ) (Finset.mem_range.mpr s.2.2)]
      · simp [C, lift, mul_comm]
      · intro j _ hj
        simp [C, hj.symm]
    rw [this, LinearMap.sum_apply]
    rfl
  have h2 : Finsupp.linearCombination K (fun s : Pairs I × Fin 2 ↦ t (b (s.1.1, s.2))) v =
      t (upper b v) := by
    rw [upper, Finsupp.apply_linearCombination]
    rfl
  have h3 : ∑ j ∈ Finset.range (k + 1), f ^ j * lift K P (C j a) + t (upper b v) = 0 := by
    rw [← h1, ← h2, ← hg]
    have : (Finsupp.linearCombination K (family f k t b P)) ∘ₗ
        (Finsupp.sumFinsuppLEquivProdFinsupp K).symm.toLinearMap =
          LinearMap.coprod
            (Finsupp.linearCombination K fun s : I × Fin (k + 1) ↦ P s.1 * f ^ (s.2 : ℕ))
            (Finsupp.linearCombination K fun s : Pairs I × Fin 2 ↦ t (b (s.1.1, s.2))) := by
      refine LinearMap.prod_ext ?_ ?_ <;>
        refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext_ring ?_
      · have h : (Finsupp.sumFinsuppLEquivProdFinsupp K).symm (Finsupp.single s 1, 0) =
            (Finsupp.single (.inl s) 1 : (I × Fin (k + 1)) ⊕ (Pairs I × Fin 2) →₀ K) := by
          ext (s' | s') <;> simp [Finsupp.single_apply]
        simp [h, family]
      · have h : (Finsupp.sumFinsuppLEquivProdFinsupp K).symm (0, Finsupp.single s 1) =
            (Finsupp.single (.inr s) 1 : (I × Fin (k + 1)) ⊕ (Pairs I × Fin 2) →₀ K) := by
          ext (s' | s') <;> simp [Finsupp.single_apply]
        simp [h, family]
    exact (LinearMap.congr_fun this (a, v)).symm
  have h4 : p (∑ j ∈ Finset.range (k + 1), f ^ j * lift K P (C j a)) = diag b 0 (C 0 a) := by
    rw [Finset.sum_range_succ', map_add, map_sum, Finset.sum_eq_zero, zero_add, pow_zero, one_mul,
      H.p_lift]
    exact fun j _ ↦ by rw [pow_succ', mul_assoc, H.p_mul]
  have h5 := congrArg p h3
  rw [map_add, h4, H.p_t, map_zero] at h5
  have h6 : C 0 a = 0 := H.eq_zero_of_diag_eq (y := upper b v)
    (add_right_cancel (h5.trans (add_self K _).symm))
  rw [h6, map_zero, zero_add] at h5
  have h7 : v = 0 := by
    simpa using H.add_eq_zero_of_invariant (c₀ := 0) (c₁ := 0) (v := v) (v' := 0) (by simp) h5
  rw [h7, map_zero, map_zero, add_zero] at h3
  have h8 := H.coefficients_eq_zero (k + 1) 0 (by omega) (fun j ↦ C j a)
    (by rw [h3, mul_zero])
  have h9 : a = 0 := by
    ext s
    rw [← hC, h8 _ s.2.2]
    rfl
  rw [h7, h9]
  exact map_zero (Finsupp.sumFinsuppLEquivProdFinsupp K).symm

theorem span_family [LinearOrder I] : ⊤ ≤ Submodule.span K (Set.range (family f k t b P)) := by
  let S := Submodule.span K (Set.range (family f k t b P))
  have hP (c : I →₀ K) (j : ℕ) : lift K P c * f ^ j ∈ S := by
    by_cases hj : j < k + 1
    · induction c using Finsupp.induction_linear with
      | zero => rw [map_zero, zero_mul]; exact S.zero_mem
      | add c d hc hd => rw [map_add, add_mul]; exact S.add_mem hc hd
      | single i r =>
        rw [lift, Finsupp.linearCombination_single, smul_mul_assoc]
        exact S.smul_mem r (Submodule.subset_span ⟨.inl (i, ⟨j, hj⟩), rfl⟩)
    · rw [pow_eq_zero_of_le (not_lt.mp hj) H.pow_eq_zero, mul_zero]
      exact S.zero_mem
  have hu (v : Pairs I × Fin 2 →₀ K) : t (upper b v) ∈ S := by
    induction v using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero]; exact S.zero_mem
    | add c d hc hd => rw [map_add, map_add]; exact S.add_mem hc hd
    | single s r =>
      rw [upper, Finsupp.linearCombination_single, map_smul]
      exact S.smul_mem r (Submodule.subset_span ⟨.inr s, rfl⟩)
  have ht (y : M) : t y ∈ S := by
    obtain ⟨c, v, h, -⟩ := H.exists_t_eq y
    rw [h]
    exact S.add_mem (hP c k) (hu v)
  have hf (x : A) (hx : x ∈ S) : f * x ∈ S := by
    induction hx using Submodule.span_induction with
    | zero => rw [mul_zero]; exact S.zero_mem
    | add x y _ _ hx hy => rw [mul_add]; exact S.add_mem hx hy
    | smul r x _ hx => rw [mul_smul_comm]; exact S.smul_mem r hx
    | mem x hx =>
      obtain ⟨⟨i, j⟩ | s, rfl⟩ := hx
      · have h := hP (Finsupp.single i 1) (j + 1)
        rw [lift, Finsupp.linearCombination_single, one_smul] at h
        change f * (P i * f ^ (j : ℕ)) ∈ S
        rwa [mul_left_comm, ← pow_succ']
      · change f * t _ ∈ S
        rw [H.mul_t]
        exact S.zero_mem
  -- every element is a sum of an element of `S` and a multiple of `f`
  have key (x : A) : ∃ y ∈ S, ∃ z, x = y + f * z := by
    obtain ⟨c₀, c₁, v, v', hx⟩ := exists_decomposition b H.swap (p x)
    have h1 : p x + τ (p x) = 0 := by rw [← H.p_t, H.t_p, map_zero]
    have h2 := H.add_eq_zero_of_invariant hx h1
    have h3 : v = v' := add_right_cancel (h2.trans (add_self K v').symm)
    subst h3
    have h4 := H.t_p x
    rw [hx, map_add, map_add, map_add, H.t_swap, H.t_diag_zero, H.t_diag_one, zero_add, add_assoc,
      add_self K, add_zero] at h4
    have h5 : c₁ = 0 := H.eq_zero_of_pow_mul le_rfl (w := 0) (by
      rw [mul_zero, add_zero, mul_comm, h4])
    rw [h5, map_zero, add_zero, add_assoc, ← H.p_t, ← H.p_lift, ← map_add] at hx
    obtain ⟨z, hz⟩ := H.ker_p (x := x - (lift K P c₀ + t (upper b v)))
      (by rw [map_sub, hx, sub_self])
    refine ⟨lift K P c₀ + t (upper b v), S.add_mem ?_ (hu v), z, ?_⟩
    · simpa using hP c₀ 0
    · rw [hz, add_sub_cancel]
  have key' (n : ℕ) (x : A) : ∃ y ∈ S, ∃ z, x = y + f ^ n * z := by
    induction n with
    | zero => exact ⟨0, S.zero_mem, x, by simp⟩
    | succ n ih =>
      obtain ⟨y, hy, z, hz⟩ := ih
      obtain ⟨y', hy', z', hz'⟩ := key z
      have hn (n : ℕ) : f ^ n * y' ∈ S := by
        induction n with
        | zero => simpa using hy'
        | succ n ih => rw [pow_succ', mul_assoc]; exact hf _ ih
      exact ⟨y + f ^ n * y', S.add_mem hy (hn n), z', by rw [hz, hz', pow_succ]; ring⟩
  rintro x -
  obtain ⟨y, hy, z, rfl⟩ := key' (k + 1) x
  rw [H.pow_eq_zero, zero_mul, add_zero]
  exact hy

/-- **The basis** of the elements `P i f^j`, `j ≤ k`, and `t (b ((i, j), e))`, `i < j`. -/
noncomputable def basis [LinearOrder I] : Basis ((I × Fin (k + 1)) ⊕ (Pairs I × Fin 2)) K A :=
  Basis.mk H.linearIndependent_family H.span_family

theorem coe_basis [LinearOrder I] : ⇑H.basis = family f k t b P := Basis.coe_mk _ _

end IsSwapSequence

end TopComb.WreathSquare
