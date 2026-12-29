module

public import TopComb.SimonProductTverberg.PrimeBlocks
public import Mathlib.Data.Finsupp.MonomialOrder
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder

@[expose] public section

/-!
# Odd-prime geometric Euler coefficients

For an odd prime, choose one linear form from each pair of opposite nonzero coefficient
vectors, by requiring the highest nonzero coefficient to lie in the lower positive half.
The colexicographic leading monomial of the product gives the geometric exponents of
Simon, Theorem 1.3, arXiv:2608.02979v2.
-/

noncomputable section

open MvPolynomial Finset

namespace TopComb.SimonProductTverberg

/-- A representative of a pair of opposite nonzero vectors. -/
def OddRep {p ell : ℕ} (a : Fin ell → ZMod p) : Prop :=
  ∃ i : Fin ell, 0 < (a i).val ∧ (a i).val ≤ (p-1)/2 ∧
    ∀ j, i < j → a j = 0

/-- One representative from each pair of opposite nonzero characters. -/
abbrev OddReps (p ell : ℕ) := {a : Fin ell → ZMod p // OddRep a}

instance (p ell : ℕ) [NeZero p] : Fintype (OddReps p ell) :=
  Fintype.ofFinite _

/-- The real Euler polynomial in odd characteristic. Each linear factor represents a
two-dimensional real rotation representation. -/
def oddEulerPolynomial (p ell : ℕ) [NeZero p] : MvPolynomial (Fin ell) (ZMod p) :=
  ∏ a : OddReps p ell, ∑ i, MvPolynomial.C (a.val i) * MvPolynomial.X i

variable {p ell : ℕ} [NeZero p]

omit [NeZero p] in
theorem OddRep.ne_zero {a : Fin ell → ZMod p} (ha : OddRep a) : a ≠ 0 := by
  obtain ⟨i, hi, -, -⟩ := ha
  intro h
  simp [h] at hi

/-- The highest nonzero index is well-defined on our representative set. -/
def oddPivot (a : OddReps p ell) : Fin ell := Classical.choose a.2

omit [NeZero p] in
theorem oddPivot_spec (a : OddReps p ell) :
    0 < (a.val (oddPivot a)).val ∧ (a.val (oddPivot a)).val ≤ (p-1)/2 ∧
      ∀ j, oddPivot a < j → a.val j = 0 :=
  Classical.choose_spec a.2

omit [NeZero p] in
theorem oddPivot_eq (a : OddReps p ell) {i : Fin ell}
    (hi : a.val i ≠ 0) (htop : ∀ j, i < j → a.val j = 0) :
    oddPivot a = i := by
  have hp := oddPivot_spec a
  rcases lt_trichotomy (oddPivot a) i with h | h | h
  · exact (hi (hp.2.2 i h)).elim
  · exact h
  · have hc := htop (oddPivot a) h
    simp [hc] at hp

/-- Every nonzero coefficient vector or its negative is the designated representative. -/
theorem oddRep_or_neg (hp : Odd p) (a : Fin ell → ZMod p) (ha : a ≠ 0) :
    OddRep a ∨ OddRep (-a) := by
  classical
  let S : Finset (Fin ell) := univ.filter fun i => a i ≠ 0
  have hn : S.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
    exact ⟨i, by simpa [S] using hi⟩
  let i := S.max' hn
  have hi : a i ≠ 0 := by simpa [S] using Finset.max'_mem S hn
  have htop (j : Fin ell) (hj : i < j) : a j = 0 := by
    by_contra hne
    exact (not_lt_of_ge (Finset.le_max' S j (by simpa [S] using hne))) hj
  have hv := ZMod.val_pos.mpr hi
  have hlt := ZMod.val_lt (a i)
  by_cases hlow : (a i).val ≤ (p-1)/2
  · exact Or.inl ⟨i, hv, hlow, htop⟩
  · refine Or.inr ⟨i, ?_, ?_, fun j hj => by simp [htop j hj]⟩
    · exact ZMod.val_pos.mpr (neg_ne_zero.mpr hi)
    · change (-a i).val ≤ (p-1)/2
      rw [ZMod.neg_val, ite_eq_right hi]
      obtain ⟨q,hq⟩ := hp
      omega

/-- Opposite nonzero representatives cannot both occur, for odd p. -/
theorem oddRep_not_neg (hp : Odd p) {a : Fin ell → ZMod p} (ha : OddRep a) :
    ¬ OddRep (-a) := by
  rintro ⟨j,hj,hjlow,hjtop⟩
  obtain ⟨i,hi,hilow,hitop⟩ := ha
  have hjne : a j ≠ 0 := by
    intro h
    simp [h] at hj
  have hine : a i ≠ 0 := ZMod.val_pos.mp hi
  have hij : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · exact (hjne (hitop j h)).elim
    · exact h
    · have hc := hjtop i h
      exact (hine (neg_eq_zero.mp hc)).elim
  subst j
  change (-a i).val ≤ (p-1)/2 at hjlow
  rw [ZMod.neg_val, ite_eq_right hine] at hjlow
  have hlt := ZMod.val_lt (a i)
  obtain ⟨q,hq⟩ := hp
  omega

/-- The colexicographic monomial order, with larger indices having higher priority. -/
def oddColex (ell : ℕ) : MonomialOrder (Fin ell) where
  syn := Colex (Fin ell →₀ ℕ)
  toSyn := { toEquiv := toColex, map_add' := fun _ _ => rfl }
  toSyn_monotone := Finsupp.toColex_monotone

/-- The linear form with coefficients `a`. -/
def oddLinear (a : Fin ell → ZMod p) : MvPolynomial (Fin ell) (ZMod p) :=
  ∑ i, MvPolynomial.C (a i) * MvPolynomial.X i

omit [NeZero p] in
private theorem coeff_oddLinear (a : Fin ell → ZMod p) (i : Fin ell) :
    (oddLinear a).coeff (Finsupp.single i 1) = a i := by
  classical
  simp only [oddLinear, C_mul_X_eq_monomial, coeff_sum, coeff_monomial]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    have h : Finsupp.single j (1 : ℕ) ≠ Finsupp.single i 1 := by
      intro h
      have hh := congrArg (fun s : Fin ell →₀ ℕ => s j) h
      simp [hj] at hh
    simp [h]
  · simp

omit [NeZero p] in
private theorem degree_oddLinear (a : OddReps p ell) :
    (oddColex ell).degree (oddLinear a.val) = Finsupp.single (oddPivot a) 1 := by
  classical
  let i := oddPivot a
  have hi : a.val i ≠ 0 := ZMod.val_pos.mp (oddPivot_spec a).1
  refine (oddColex ell).toSyn.injective (le_antisymm ?_ ?_)
  · refine (oddColex ell).degree_le_iff.2 fun e he => ?_
    have hn : (oddLinear a.val).coeff e ≠ 0 := MvPolynomial.mem_support_iff.1 he
    have hex : ∃ j : Fin ell, Finsupp.single j 1 = e ∧ a.val j ≠ 0 := by
      by_contra! h
      apply hn
      simp only [oddLinear, C_mul_X_eq_monomial, coeff_sum, coeff_monomial]
      apply Finset.sum_eq_zero
      intro j _
      split_ifs with hj
      · exact h j hj
      · rfl
    obtain ⟨j,rfl,hj⟩ := hex
    have hjle : j ≤ i := by
      by_contra h
      exact hj ((oddPivot_spec a).2.2 j (lt_of_not_ge h))
    change toColex (Finsupp.single j (1 : ℕ)) ≤ toColex (Finsupp.single i 1)
    rcases hjle.lt_or_eq with h | rfl
    · refine le_of_lt (Finsupp.Colex.lt_iff.2 ⟨i, ?_, ?_⟩)
      · intro l hl
        simp [show l ≠ i from ne_of_gt hl, show l ≠ j from ne_of_gt (h.trans hl)]
      · simp [show i ≠ j from ne_of_gt h]
    · exact le_rfl
  · exact (oddColex ell).le_degree (MvPolynomial.mem_support_iff.2 (by rw [coeff_oddLinear]; exact hi))

omit [NeZero p] in
private theorem oddLinear_ne_zero (a : OddReps p ell) : oddLinear a.val ≠ 0 := by
  intro h
  have hi := coeff_oddLinear a.val (oddPivot a)
  rw [h] at hi
  simp at hi
  exact (ZMod.val_pos.mp (oddPivot_spec a).1) hi.symm



/-- A vector with pivot i is equivalent to its lower i coefficients and one nonzero
coefficient in the lower half. -/
def pivotFiberEquiv (i : Fin ell) :
    {a : OddReps p ell // oddPivot a = i} ≃
      (Fin (i : ℕ) → ZMod p) × Fin ((p-1)/2) := by
  classical
  let mk (z : (Fin (i : ℕ) → ZMod p) × Fin ((p-1)/2)) (j : Fin ell) : ZMod p :=
    if h : j < i then z.1 ⟨j.val,h⟩
    else if j = i then ((z.2.val+1 : ℕ) : ZMod p) else 0
  have hval (z : (Fin (i : ℕ) → ZMod p) × Fin ((p-1)/2)) :
      (mk z i).val = z.2.val + 1 := by
    have hp := NeZero.pos p
    have hz := z.2.isLt
    simp only [mk, lt_irrefl, dite_false, ite_true]
    exact ZMod.val_natCast_of_lt (by omega)
  have htop (z : (Fin (i : ℕ) → ZMod p) × Fin ((p-1)/2)) :
      ∀ j, i < j → mk z j = 0 := fun j hj => by simp [mk, not_lt_of_ge hj.le, ne_of_gt hj]
  have hrep (z : (Fin (i : ℕ) → ZMod p) × Fin ((p-1)/2)) : OddRep (mk z) :=
    ⟨i, by rw [hval]; omega, by rw [hval]; exact z.2.isLt, htop z⟩
  let mk' (z : (Fin (i : ℕ) → ZMod p) × Fin ((p-1)/2)) :
      {a : OddReps p ell // oddPivot a = i} :=
    ⟨⟨mk z, hrep z⟩, oddPivot_eq _ (ZMod.val_pos.mp (by rw [hval]; omega)) (htop z)⟩
  have hpos (a : {a : OddReps p ell // oddPivot a = i}) : 0 < (a.val.val i).val := by
    simpa only [a.2] using (oddPivot_spec a.val).1
  have hlow (a : {a : OddReps p ell // oddPivot a = i}) :
      (a.val.val i).val ≤ (p-1)/2 := by
    simpa only [a.2] using (oddPivot_spec a.val).2.1
  let lower (a : {a : OddReps p ell // oddPivot a = i}) :
      (Fin (i : ℕ) → ZMod p) × Fin ((p-1)/2) :=
    (fun j => a.val.val ⟨j.val, j.isLt.trans i.isLt⟩,
      ⟨(a.val.val i).val-1, by have := hpos a; have := hlow a; omega⟩)
  refine ⟨lower,mk',?_,?_⟩
  · intro a
    apply Subtype.ext
    apply Subtype.ext
    funext j
    change mk (lower a) j = a.val.val j
    by_cases h : j < i
    · simp [mk, h, lower]
    · by_cases he : j = i
      · subst j
        have hs : (a.val.val i).val - 1 + 1 = (a.val.val i).val := by have := hpos a; omega
        apply ZMod.val_injective p
        rw [hval]
        exact hs
      · have hj : i < j := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm he)
        have hj' : oddPivot a.val < j := by simpa only [a.2] using hj
        have hz := (oddPivot_spec a.val).2.2 j hj'
        simp [mk, h, he, hz]
  · intro z
    apply Prod.ext
    · funext j
      change mk z ⟨j.val,j.isLt.trans i.isLt⟩ = z.1 j
      have hj : (⟨j.val,j.isLt.trans i.isLt⟩ : Fin ell) < i := j.isLt
      simp [mk,hj]
    · apply Fin.ext
      change (mk z i).val - 1 = z.2.val
      rw [hval]
      omega

/-- Coordinates in the inverse of the pivot-fiber equivalence. -/
theorem pivotFiberEquiv_symm_apply (i : Fin ell)
    (z : (Fin (i : ℕ) → ZMod p) × Fin ((p-1)/2)) (j : Fin ell) :
    ((pivotFiberEquiv i).symm z).val.val j =
      if h : j < i then z.1 ⟨j.val,h⟩
      else if j = i then ((z.2.val+1 : ℕ) : ZMod p) else 0 := by
  classical
  rfl

/-- The number of forms with greatest support index i. -/
theorem card_oddPivot_fiber (i : Fin ell) :
    Nat.card {a : OddReps p ell // oddPivot a = i} = ((p-1)/2)*p^i.val := by
  rw [Nat.card_congr (pivotFiberEquiv i)]
  simp [Nat.card_eq_fintype_card, ZMod.card, mul_comm]

/-- The colexicographic leading exponent of the Euler polynomial. -/
theorem oddEuler_degree (hp : Nat.Prime p) :
    (oddColex ell).degree (oddEulerPolynomial p ell) =
      Finsupp.equivFunOnFinite.symm (fun i => ((p-1)/2)*p^i.val) := by
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  classical
  change (oddColex ell).degree (∏ a : OddReps p ell, oddLinear a.val) = _
  rw [MonomialOrder.degree_prod (fun a _ => oddLinear_ne_zero a)]
  simp_rw [degree_oddLinear]
  ext i
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply, Finsupp.coe_equivFunOnFinite_symm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [← Fintype.card_subtype]
  simpa [Nat.card_eq_fintype_card] using card_oddPivot_fiber (p := p) i

/-- The Euler polynomial is nonzero over the prime field. -/
theorem oddEuler_ne_zero (hp : Nat.Prime p) : oddEulerPolynomial p ell ≠ 0 := by
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  exact Finset.prod_ne_zero_iff.2 fun a _ => oddLinear_ne_zero a

/-- The geometric coefficient in Theorem 1.3 is nonzero. We write it in terms of
d times the half-prime-power exponents; for odd p this is d(p−1)p^i/2. -/
theorem oddEuler_pow_geometric_coeff (hp : Nat.Prime p) (d : ℕ) :
    (oddEulerPolynomial p ell ^ d).coeff
      (Finsupp.equivFunOnFinite.symm (fun i => d * ((p-1)/2) * p^i.val)) ≠ 0 := by
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  have hdeg : (oddColex ell).degree (oddEulerPolynomial p ell ^ d) =
      Finsupp.equivFunOnFinite.symm (fun i => d * ((p-1)/2) * p^i.val) := by
    rw [MonomialOrder.degree_pow, oddEuler_degree hp]
    ext i
    simp [mul_assoc]
  rw [← hdeg]
  exact MonomialOrder.coeff_degree_ne_zero_iff.2 (pow_ne_zero _ (oddEuler_ne_zero hp))



/-- The chosen representative of a nonzero coefficient vector. -/
private def normalizeOdd (hp : Odd p) (a : Fin ell → ZMod p) (ha : a ≠ 0) : OddReps p ell := by
  classical
  exact if h : OddRep a then ⟨a,h⟩ else ⟨-a, (oddRep_or_neg hp a ha).resolve_left h⟩

private theorem normalizeOdd_spec (hp : Odd p) (a : Fin ell → ZMod p) (ha : a ≠ 0) :
    (normalizeOdd hp a ha).val = a ∨ (normalizeOdd hp a ha).val = -a := by
  classical
  unfold normalizeOdd
  split_ifs <;> simp

private theorem oddRep_eq_of_sign (hp : Odd p) (a b : OddReps p ell)
    (h : a.val = b.val ∨ a.val = -b.val) : a = b := by
  rcases h with h | h
  · exact Subtype.ext h
  · exact (oddRep_not_neg hp b.2 (h ▸ a.2)).elim

private def permuteOdd (hp : Odd p) (σ : Equiv.Perm (Fin ell)) (a : OddReps p ell) :
    OddReps p ell :=
  normalizeOdd hp (a.val ∘ σ.symm) (by
    intro h; exact a.2.ne_zero (funext fun i => by
      have hi := congrFun h (σ i)
      simpa [Function.comp_def] using hi))

private theorem permuteOdd_spec (hp : Odd p) (σ : Equiv.Perm (Fin ell))
    (a : OddReps p ell) :
    (permuteOdd hp σ a).val = a.val ∘ σ.symm ∨
      (permuteOdd hp σ a).val = -(a.val ∘ σ.symm) :=
  normalizeOdd_spec _ _ _

private theorem permuteOdd_symm (hp : Odd p) (σ : Equiv.Perm (Fin ell))
    (a : OddReps p ell) :
    permuteOdd hp σ.symm (permuteOdd hp σ a) = a := by
  apply oddRep_eq_of_sign hp
  rcases permuteOdd_spec hp σ a with h | h <;>
    rcases permuteOdd_spec hp σ.symm (permuteOdd hp σ a) with h' | h'
  · left
    rw [h', h]
    simp [Function.comp_assoc]
  · right
    rw [h', h]
    simp [Function.comp_assoc]
  · right
    rw [h', h]
    funext i
    simp [Function.comp_def]
  · left
    rw [h', h]
    funext i
    simp [Function.comp_def]

private def permuteOddEquiv (hp : Odd p) (σ : Equiv.Perm (Fin ell)) :
    OddReps p ell ≃ OddReps p ell :=
  ⟨permuteOdd hp σ, permuteOdd hp σ.symm, permuteOdd_symm hp σ,
    fun a => by simpa using permuteOdd_symm hp σ.symm a⟩

omit [NeZero p] in
private theorem rename_oddLinear (σ : Equiv.Perm (Fin ell)) (a : Fin ell → ZMod p) :
    rename σ (oddLinear a) = oddLinear (a ∘ σ.symm) := by
  simp only [oddLinear, map_sum, map_mul, rename_C, rename_X]
  exact Fintype.sum_equiv σ _ _ fun i => by simp

omit [NeZero p] in
private theorem oddLinear_neg (a : Fin ell → ZMod p) :
    oddLinear (-a) = -oddLinear a := by simp [oddLinear]

private def permuteSign (σ : Equiv.Perm (Fin ell)) (a : OddReps p ell) : ZMod p := by
  classical
  exact if OddRep (a.val ∘ σ.symm) then 1 else -1

omit [NeZero p] in
private theorem permuteSign_ne_zero (hp : Nat.Prime p)
    (σ : Equiv.Perm (Fin ell)) (a : OddReps p ell) :
    permuteSign σ a ≠ 0 := by
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  classical
  unfold permuteSign
  split_ifs <;> simp

private theorem oddLinear_permute (hp : Odd p) (σ : Equiv.Perm (Fin ell))
    (a : OddReps p ell) :
    oddLinear (permuteOdd hp σ a).val =
      MvPolynomial.C (permuteSign σ a) * rename σ (oddLinear a.val) := by
  classical
  rw [rename_oddLinear]
  unfold permuteOdd normalizeOdd permuteSign
  split_ifs <;> simp [oddLinear_neg]

/-- Renaming the variables of the odd Euler polynomial changes it by a nonzero scalar,
because a renamed representative is either the chosen representative or its negative. -/
theorem exists_oddEuler_rename_scalar (hp : Nat.Prime p) (hodd : Odd p)
    (σ : Equiv.Perm (Fin ell)) :
    ∃ c : ZMod p, c ≠ 0 ∧ oddEulerPolynomial p ell =
      C c * rename σ (oddEulerPolynomial p ell) := by
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  classical
  refine ⟨∏ a : OddReps p ell, permuteSign σ a,
    Finset.prod_ne_zero_iff.2 fun a _ => permuteSign_ne_zero hp σ a, ?_⟩
  have hprod : (∏ a : OddReps p ell, oddLinear (permuteOdd hodd σ a).val) =
      oddEulerPolynomial p ell := by
    change _ = ∏ a : OddReps p ell, oddLinear a.val
    exact Fintype.prod_equiv (permuteOddEquiv hodd σ) _ _ fun _ => rfl
  calc
    oddEulerPolynomial p ell =
        ∏ a : OddReps p ell, oddLinear (permuteOdd hodd σ a).val := hprod.symm
    _ = ∏ a : OddReps p ell,
        C (permuteSign σ a) * rename σ (oddLinear a.val) := by
          simp_rw [oddLinear_permute hodd σ]
    _ = C (∏ a : OddReps p ell, permuteSign σ a) *
        rename σ (oddEulerPolynomial p ell) := by
          change _ = C (∏ a : OddReps p ell, permuteSign σ a) *
            rename σ (∏ a : OddReps p ell, oddLinear a.val)
          rw [Finset.prod_mul_distrib, map_prod, map_prod]

/-- All permutations of the geometric exponents have nonzero coefficients. -/
theorem oddEuler_pow_geometric_coeff_perm (hp : Nat.Prime p) (hodd : Odd p)
    (d : ℕ) (σ : Equiv.Perm (Fin ell)) :
    (oddEulerPolynomial p ell ^ d).coeff
      (Finsupp.equivFunOnFinite.symm (fun i => d * ((p-1)/2) * p^(σ i).val)) ≠ 0 := by
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  let α := Finsupp.equivFunOnFinite.symm (fun i : Fin ell => d * ((p-1)/2) * p^i.val)
  have hα : α.mapDomain σ.symm =
      Finsupp.equivFunOnFinite.symm (fun i => d * ((p-1)/2) * p^(σ i).val) := by
    ext i
    have h := Finsupp.mapDomain_apply_of_injective σ.symm.injective α (σ i)
    simp [α]
  rw [← hα]
  obtain ⟨c,hc,hEq⟩ := exists_oddEuler_rename_scalar hp hodd σ.symm
  nth_rw 1 [hEq]
  rw [mul_pow, ← map_pow, ← map_pow, coeff_C_mul, coeff_rename_mapDomain _ σ.symm.injective]
  exact mul_ne_zero (pow_ne_zero _ hc) (oddEuler_pow_geometric_coeff hp d)

end TopComb.SimonProductTverberg
