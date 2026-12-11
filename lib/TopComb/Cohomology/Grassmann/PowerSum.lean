module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant

public section

/-!
# Rectangular coefficients of power sums

A rectangular coefficient for a power sum of any positive degree.
Moving an exponent by `d` preserves its residue. Among the rows of each
residue, admissible moves preserve the strict order of the quotients.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/GrassmannPowerSum.lean`.
-/

noncomputable section
namespace TopComb.Geometry.Borel
open Finset MvPolynomial TauCeti

private def ordered {n : ℕ} (ρ q : Fin n → ℕ) : Prop :=
  ∀ ⦃i j⦄, i < j → ρ i = ρ j → q j < q i

private def exponents {n : ℕ} (d : ℕ) (ρ q : Fin n → ℕ) (i : Fin n) := ρ i + d*q i

private def coefficient {n : ℕ} (d : ℕ) (ρ q t : Fin n → ℕ) (m : ℕ) : ℚ :=
  (psum (Fin n) ℚ d ^ m * alternant (Fin n) ℚ (exponents d ρ q)).coeff
    (Finsupp.equivFunOnFinite.symm (exponents d ρ t))

private theorem split_exp {d a b p q : ℕ} (ha : a<d) (hb : b<d) (e : a+d*p=b+d*q) :
    a=b ∧ p=q := by
  have h := congrArg (· % d) e
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at h
  subst b
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel e)⟩

private theorem coeff_zero {n d : ℕ} {ρ q t : Fin n → ℕ} (hr : ∀ i, ρ i<d)
    (hq : ordered ρ q) (ht : ordered ρ t) :
    coefficient d ρ q t 0 = if q=t then 1 else 0 := by
  classical
  simp only [coefficient,pow_zero,one_mul]
  split_ifs with e
  · subst t
    suffices hinj : Function.Injective (exponents d ρ q) by
      simpa using coeff_alternant_of_injective (R := ℚ) hinj (1 : Equiv.Perm (Fin n))
    intro i j he
    obtain ⟨hρ,hq'⟩ := split_exp (hr i) (hr j) he
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim ((hq h hρ).ne hq'.symm)
    · exact h
    · exact False.elim ((hq h hρ.symm).ne hq')
  · rw [coeff_alternant]
    apply sum_eq_zero
    intro τ hτ
    have eq : (exponents d ρ t) ∘ τ = exponents d ρ q := by
      simpa using (mem_filter.mp hτ).2
    have row (i : Fin n) : ρ (τ i)=ρ i ∧ t (τ i)=q i :=
      split_exp (hr _) (hr _) (congrFun eq i)
    have fixed (i : Fin n) : τ i=i := by
      induction i using WellFoundedLT.induction with
      | ind i ih =>
        by_contra ne
        have lo : i<τ i := lt_of_le_of_ne (le_of_not_gt fun h =>
          ne (τ.injective (ih _ h))) (Ne.symm ne)
        have back : i<τ.symm i := by
          by_contra! he
          rcases he.lt_or_eq with h | h
          · have := ih _ h
            rw [Equiv.apply_symm_apply] at this
            exact h.ne this.symm
          · exact ne ((congrArg τ h.symm).trans (Equiv.apply_symm_apply τ i))
        have a := row (τ.symm i)
        rw [Equiv.apply_symm_apply] at a
        have b := row i
        have := hq back a.1
        have := ht lo b.1.symm
        omega
    exact (e (funext fun i => by simpa [fixed i] using (row i).2.symm)).elim

private theorem step {n d : ℕ} (hd : 0<d) (ρ q t : Fin n → ℕ) (m : ℕ) :
    coefficient d ρ q t (m+1) = ∑ j ∈ univ.filter (fun j =>
      ∀ i, exponents d ρ q i ≠ exponents d ρ q j+d),
      coefficient d ρ (Function.update q j (q j+1)) t m := by
  classical
  simp only [coefficient, pow_succ, mul_assoc, psum_mul_alternant_eq_sum_filter hd, mul_sum, coeff_sum]
  apply sum_congr rfl
  intro j _
  congr 2
  apply congrArg (fun z => psum (Fin n) ℚ d ^ m * z)
  apply congrArg (alternant (Fin n) ℚ)
  funext i
  by_cases h : i=j
  · subst i; simp [exponents,Nat.mul_succ]; omega
  · simp [exponents,Function.update_of_ne h]

private theorem raised {n d : ℕ} {ρ q : Fin n → ℕ} (hq : ordered ρ q) {j : Fin n}
    (free : ∀ i, exponents d ρ q i ≠ exponents d ρ q j+d) :
    ordered ρ (Function.update q j (q j+1)) := by
  intro u v huv hc
  by_cases hv : v=j
  · subst v
    rw [Function.update_self,Function.update_of_ne huv.ne]
    have old := hq huv hc
    have ne : q u ≠ q j+1 := fun e => free u (by simp [exponents,hc,e,Nat.mul_succ,Nat.add_assoc])
    omega
  · rw [Function.update_of_ne hv]
    have old := hq huv hc
    by_cases hu : u=j
    · subst u; rw [Function.update_self]; omega
    · rwa [Function.update_of_ne hu]

private theorem nonneg {n d : ℕ} {ρ q t : Fin n → ℕ} (hd : 0<d) (hr : ∀ i, ρ i<d)
    (hq : ordered ρ q) (ht : ordered ρ t) (m : ℕ) : 0 ≤ coefficient d ρ q t m := by
  induction m generalizing q with
  | zero => rw [coeff_zero hr hq ht]; split <;> norm_num
  | succ m ih =>
    rw [step hd]
    exact sum_nonneg fun j hj => ih (raised hq (mem_filter.mp hj).2)

private theorem positive {n d : ℕ} {ρ q t : Fin n → ℕ} (hd : 0<d) (hr : ∀ i, ρ i<d)
    (hq : ordered ρ q) (ht : ordered ρ t) (hle : ∀ i, q i ≤ t i)
    (m : ℕ) (hm : ∑ i, (t i-q i)=m) : 0 < coefficient d ρ q t m := by
  classical
  induction m generalizing q with
  | zero =>
    have eq : q=t := funext fun i => by
      have := single_le_sum (f := fun j => t j-q j) (fun _ _ => Nat.zero_le _) (mem_univ i)
      have := hle i
      omega
    rw [coeff_zero hr hq ht,ite_eq_left eq]; norm_num
  | succ m ih =>
    let s := univ.filter (fun i => q i<t i)
    have hs : s.Nonempty := by
      by_contra! he
      have eq (i) : q i=t i := (hle i).antisymm (le_of_not_gt fun h =>
        notMem_empty i (he ▸ (mem_filter.mpr ⟨mem_univ _,h⟩ : i∈s)))
      simp [eq] at hm
    let j := s.min' hs
    have hj := (mem_filter.mp (min'_mem s hs)).2
    change q j<t j at hj
    have free (i) : exponents d ρ q i ≠ exponents d ρ q j + d := by
      intro e
      have ee : ρ i + d*q i = ρ j + d*(q j+1) := by simpa [exponents,Nat.mul_succ,Nat.add_assoc] using e
      obtain ⟨hc,he⟩ := split_exp (hr i) (hr j) ee
      rcases lt_trichotomy i j with h | h | h
      · have hi : i ∉ s := fun hi => (not_le.mpr h) (min'_le s i hi)
        have hti : t i ≤ q i := le_of_not_gt (fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩))
        have := ht h hc
        omega
      · subst i; omega
      · have := hq h hc.symm; omega
    let u := Function.update q j (q j+1)
    have hle' (i) : u i ≤ t i := by
      by_cases h : i=j
      · subst i; simpa [u] using hj
      · simpa [u,Function.update_of_ne h] using hle i
    have hsum : ∑ i, (t i-u i)=m := by
      rw [←add_sum_erase _ _ (mem_univ j)] at hm ⊢
      have he : ∑ i ∈ univ.erase j, (t i-u i) = ∑ i ∈ univ.erase j, (t i-q i) :=
        sum_congr rfl fun i hi => by simp [u,Function.update_of_ne (mem_erase.mp hi).1]
      rw [he]
      simp only [u,Function.update_self]
      omega
    rw [step hd]
    exact sum_pos' (fun _ h => nonneg hd hr (raised hq (mem_filter.mp h).2) ht _)
      ⟨j,mem_filter.mpr ⟨mem_univ _,free⟩,ih (raised hq free) hle' hsum⟩

/-- The rectangular coefficient of the `d`-th power sum is positive when the
width of the rectangle is a multiple of `d`. -/
theorem power_sum_rectangle_coeff_pos (d a b : ℕ) (hd : 0<d) :
    0 < (psum (Fin b) ℚ d ^ (a*b) * alternant (Fin b) ℚ (fun i => b-1-i)).coeff
      (Finsupp.equivFunOnFinite.symm fun i : Fin b => b-1-i.val+d*a) := by
  let δ (i : Fin b) := b-1-i.val
  let ρ (i : Fin b) := δ i % d
  let q (i : Fin b) := δ i / d
  have hρ (i) : ρ i<d := Nat.mod_lt _ hd
  have hq : ordered ρ q := by
    intro i j hij hc
    have hi := Nat.mod_add_div (δ i) d
    have hj := Nat.mod_add_div (δ j) d
    have lt : δ j<δ i := by have := j.isLt; change i.val<j.val at hij; dsimp [δ]; omega
    change δ i % d = δ j % d at hc
    change δ j / d < δ i / d
    by_contra! le
    have := Nat.mul_le_mul_left d le
    omega
  let t (i : Fin b) := q i+a
  have ht : ordered ρ t := fun _ _ h hc => Nat.add_lt_add_right (hq h hc) _
  have h := positive hd hρ hq ht (fun i => Nat.le_add_right _ _) (a*b) (by simp [t,Nat.mul_comm])
  have e₁ : exponents d ρ q = δ := funext fun i => Nat.mod_add_div _ _
  have e₂ : exponents d ρ t = fun i => δ i+d*a := by
    funext i
    change ρ i + d*(q i+a) = δ i + d*a
    rw [Nat.mul_add,←Nat.add_assoc,←congrFun e₁ i]
    rfl
  simpa only [coefficient,e₁,e₂,δ] using h

end TopComb.Geometry.Borel
