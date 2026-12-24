/-
Copyright (c) 2026 The TopComb contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TopComb.KTheory.AdamsOperations.CyclicClasses

/-!
# The Adams operations of prime degree on `K(X)`

For a prime `p` the Adams operation `ψᵖ : K(X) → K(X)` is constructed by cyclic powers: for a
vector bundle `E`, the class `ψᵖ[E]` is the difference of the classes of the invariant part and of
the `ζ`-isotypic part of `E^{⊗p}` under the cyclic group `ℤ/p`, `ζ = exp(2πi/p)`.

* `TopComb.KTheory.adamsPsi p : K X →+* K X`: the operation, a ring homomorphism;
* `TopComb.KTheory.pull_adamsPsi`: naturality;
* `TopComb.KTheory.adamsPsi_comm`: `ψᵖ ψ^q = ψ^q ψᵖ` for different primes `p` and `q`;
* `TopComb.KTheory.exists_adamsPsi_sub_pow_eq`: `ψᵖ(x) ≡ xᵖ` modulo `p`;
* `TopComb.KTheory.adamsPsi_familyClass_eq_pow`: `ψᵖ(L) = Lᵖ` for line bundles.

## References

* M. F. Atiyah, *Power operations in K-theory*, Quart. J. Math. Oxford 17 (1966), 165–193.
-/

@[expose] public section

noncomputable section

namespace TopComb.KTheory

open Matrix Finset
open scoped Kronecker

variable {X : Type*} [TopologicalSpace X] {ι κ : Type*} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] (p : ℕ) [Fact p.Prime]

/-- The class `ψᵖ[E]` of the bundle `E` of a family of projections: the difference of the classes
of the invariant part and of the `ζ`-isotypic part of `E^{⊗p}`. -/
def psiClass (P : X → Matrix ι ι ℂ) : K X := cyclicClass p P 0 - cyclicClass p P 1

variable {p} {P : X → Matrix ι ι ℂ} {Q : X → Matrix κ κ ℂ}

theorem psiClass_eq_of_mvnEquiv (hP : IsProjFamily P) (hQ : IsProjFamily Q) (h : MvNEquiv P Q) :
    psiClass p P = psiClass p Q := by
  rw [psiClass, psiClass, cyclicClass_eq_of_mvnEquiv hP hQ h, cyclicClass_eq_of_mvnEquiv hP hQ h]

theorem psiClass_add {Q : X → Matrix ι ι ℂ} (hP : IsProjFamily P) (hQ : IsProjFamily Q)
    (h : ∀ x, P x * Q x = 0) : psiClass p (fun x ↦ P x + Q x) = psiClass p P + psiClass p Q := by
  obtain ⟨n, hn⟩ := exists_cyclicClass_add (p := p) hP hQ h
  rw [psiClass, hn, hn, psiClass, psiClass]
  ring

theorem psiClass_kronecker (hP : IsProjFamily P) (hQ : IsProjFamily Q) :
    psiClass p (fun x ↦ P x ⊗ₖ Q x) = psiClass p P * psiClass p Q := by
  have h1 (a : ZMod p) : ∑ b, cyclicClass p P b * cyclicClass p Q (a - b) =
      cyclicClass p P 1 * ∑ b, cyclicClass p Q b + psiClass p P * cyclicClass p Q a := by
    have h2 (b : ZMod p) : cyclicClass p P b * cyclicClass p Q (a - b) = cyclicClass p P 1 *
        cyclicClass p Q (a - b) + if b = 0 then psiClass p P * cyclicClass p Q a else 0 := by
      split_ifs with hb
      · rw [hb, sub_zero, psiClass]
        ring
      · rw [cyclicClass_eq_one hP hb, add_zero]
    rw [sum_congr rfl fun b _ ↦ h2 b, sum_add_distrib, sum_ite_eq' univ, ite_eq_left (mem_univ _),
      ← mul_sum]
    congr 2
    exact Fintype.sum_equiv (Equiv.subLeft a) _ _ fun _ ↦ rfl
  rw [psiClass, cyclicClass_kronecker hP hQ, cyclicClass_kronecker hP hQ, h1, h1, psiClass,
    psiClass]
  ring

/-! ### Tensor powers and line bundles -/

omit [DecidableEq ι] in
theorem familyClass_tmul_comp {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (hP : IsProjFamily P) (e : α ≃ β) :
    familyClass (fun x ↦ tmul fun _ : β ↦ P x) = familyClass (fun x ↦ tmul fun _ : α ↦ P x) := by
  rw [← (familyClass_reindex (.tmul fun _ : α ↦ hP) (e.arrowCongr (Equiv.refl ι))).2]
  congr 1
  funext x
  ext i j
  simp only [tmul_apply, reindex_apply, submatrix_apply]
  exact (Fintype.prod_equiv e _ _ fun a ↦ rfl).symm

/-- The class of the `n`-th tensor power of a bundle is the `n`-th power of its class. -/
theorem familyClass_tmul_fin (hP : IsProjFamily P) (n : ℕ) :
    familyClass (fun x ↦ tmul fun _ : Fin n ↦ P x) = familyClass P ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, ← familyClass_one (X := X) (ι := Fin 0 → ι)]
    congr 1
  | succ n ih =>
    rw [pow_succ', ← ih, ← familyClass_kronecker hP (.tmul fun _ ↦ hP),
      ← (familyClass_reindex (.tmul fun _ : Fin (n + 1) ↦ hP) (Fin.consEquiv fun _ ↦ ι).symm).2]
    congr 1
    funext x
    ext i j
    simp [tmul_apply, Fin.prod_univ_succ, Fin.consEquiv]

theorem familyClass_tmul_eq_pow (hP : IsProjFamily P) :
    familyClass (fun x ↦ tmul fun _ : ZMod p ↦ P x) = familyClass P ^ p := by
  rw [familyClass_tmul_comp hP (ZMod.finEquiv p).toEquiv, familyClass_tmul_fin hP]

/-- If `ℤ/p` acts trivially on `E^{⊗p}`, then `ψᵖ[E] = [E]ᵖ`. -/
theorem psiClass_eq_pow (hP : IsProjFamily P) (h : ∀ x (k : ZMod p),
    tmul (fun _ ↦ P x) * cyc p ι k = tmul fun _ ↦ P x) : psiClass p P = familyClass P ^ p := by
  have h1 (a : ZMod p) (x : X) : cyclicPart p P a x = if a = 0 then tmul (fun _ ↦ P x) else 0 := by
    rw [cyclicPart, isotypic, Matrix.mul_smul, Matrix.mul_sum]
    have h2 (k : ZMod p) : tmul (fun _ ↦ P x) * rootChar p (-(a * k)) • cyc p ι k =
        rootChar p (k * -a) • tmul fun _ ↦ P x := by
      rw [Matrix.mul_smul, h, mul_neg, mul_comm a]
    rw [sum_congr rfl fun k _ ↦ h2 k, ← sum_smul, sum_rootChar, smul_smul]
    simp only [neg_eq_zero]
    split_ifs
    · rw [inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero), one_smul]
    · rw [mul_zero, zero_smul]
  have h2 : cyclicPart p P 0 = fun x ↦ tmul fun _ ↦ P x :=
    funext fun x ↦ (h1 0 x).trans (ite_eq_left rfl)
  have h3 : cyclicPart p P 1 = fun x ↦ 0 := funext fun x ↦ (h1 1 x).trans (ite_eq_right one_ne_zero)
  rw [psiClass, cyclicClass, cyclicClass, h2, h3, familyClass_zero, sub_zero,
    familyClass_tmul_eq_pow hP]

/-- For the bundle of a family `v vᴴ` of projections onto lines, `ψᵖ[L] = [L]ᵖ`. -/
theorem psiClass_eq_pow_of_line (hP : IsProjFamily P)
    (h : ∀ x, ∃ v : ι → ℂ, P x = vecMulVec v (star v)) : psiClass p P = familyClass P ^ p := by
  refine psiClass_eq_pow hP fun x k ↦ ?_
  obtain ⟨v, hv⟩ := h x
  ext i j
  rw [cyc, mul_permMat_apply, tmul_apply, tmul_apply, hv]
  simp only [vecMulVec_apply, prod_mul_distrib]
  congr 1
  exact Fintype.prod_equiv (Equiv.addRight k).symm _ _ fun a ↦ rfl

/-! ### The operation -/

variable (p) in
/-- The operation `ψᵖ` on classes of families of projections. -/
def adamsPsiVect : Vect X →+* K X where
  toFun := Quotient.lift (s := mvnSetoid X) (fun a ↦ psiClass p fun x ↦ a.2 x) fun a b h ↦
    psiClass_eq_of_mvnEquiv (isProjFamily_proj a.2) (isProjFamily_proj b.2) h
  map_one' := by
    change psiClass p (fun x ↦ Proj.one X 1 x) = 1
    have h1 : IsProjFamily (fun x ↦ Proj.one X 1 x) := isProjFamily_proj _
    rw [psiClass_eq_pow h1 fun x k ↦ ?_, familyClass_proj, Proj.toK_one, Nat.cast_one, one_pow]
    ext i j
    rw [cyc, mul_permMat_apply]
    exact congrArg _ (Subsingleton.elim _ _)
  map_mul' a b := by
    induction a using Vect.ind with
    | h N P =>
    induction b using Vect.ind with
    | h M Q =>
    change psiClass p (fun x ↦ P.kron Q x) = psiClass p (fun x ↦ P x) * psiClass p fun x ↦ Q x
    have hP := isProjFamily_proj P
    have hQ := isProjFamily_proj Q
    rw [← psiClass_kronecker hP hQ]
    exact (psiClass_eq_of_mvnEquiv (hP.kronecker hQ) (isProjFamily_proj _)
      (Proj.mvnEquiv_kronecker P Q)).symm
  map_zero' := by
    change psiClass p (fun x ↦ Proj.zero X 0 x) = 0
    have h1 : IsProjFamily (fun x ↦ Proj.zero X 0 x) := isProjFamily_proj _
    have h2 := psiClass_add (p := p) h1 h1 fun x ↦ by simp
    have h3 : (fun x ↦ Proj.zero X 0 x + Proj.zero X 0 x) = fun x ↦ Proj.zero X 0 x := by
      funext x
      simp
    rw [h3] at h2
    exact left_eq_add.1 h2
  map_add' a b := by
    induction a using Vect.ind with
    | h N P =>
    induction b using Vect.ind with
    | h M Q =>
    change psiClass p (fun x ↦ P.blockSum Q x) = psiClass p (fun x ↦ P x) + psiClass p fun x ↦ Q x
    have hP := isProjFamily_proj P
    have hQ := isProjFamily_proj Q
    have hP' : IsProjFamily fun x ↦ Matrix.fromBlocks (P x) 0 0 (0 : Mat M) :=
      ⟨Continuous.matrix_fromBlocks P.continuous continuous_const continuous_const continuous_const,
        fun x ↦ by rw [fromBlocks_multiply]; simp [P.mul_self],
        fun x ↦ by rw [fromBlocks_conjTranspose]; simp [P.conjTranspose_eq]⟩
    have hQ' : IsProjFamily fun x ↦ Matrix.fromBlocks (0 : Mat N) 0 0 (Q x) :=
      ⟨Continuous.matrix_fromBlocks continuous_const continuous_const continuous_const Q.continuous,
        fun x ↦ by rw [fromBlocks_multiply]; simp [Q.mul_self],
        fun x ↦ by rw [fromBlocks_conjTranspose]; simp [Q.conjTranspose_eq]⟩
    have h0 (x : X) : Matrix.fromBlocks (P x) 0 0 (0 : Mat M) *
        Matrix.fromBlocks (0 : Mat N) 0 0 (Q x) = 0 := by
      rw [fromBlocks_multiply]
      simp
    have h1 := psiClass_add (p := p) hP' hQ' h0
    have h2 : (fun x ↦ Matrix.fromBlocks (P x) 0 0 (0 : Mat M) +
        Matrix.fromBlocks (0 : Mat N) 0 0 (Q x)) = fun x ↦ Matrix.fromBlocks (P x) 0 0 (Q x) := by
      funext x
      rw [fromBlocks_add]
      simp
    rw [psiClass_eq_of_mvnEquiv hP' hP (mvnEquiv_fromBlocks_zero P.continuous P.mul_self
      P.conjTranspose_eq), psiClass_eq_of_mvnEquiv hQ' hQ ((Proj.mvnEquiv_fromBlocks
        (Proj.zero X N) Q).trans (Proj.mvnEquiv_zero_blockSum _ _)), h2] at h1
    rw [← h1]
    exact (psiClass_eq_of_mvnEquiv (h2 ▸ hP'.add hQ' h0) (isProjFamily_proj _)
      (Proj.mvnEquiv_fromBlocks P Q)).symm

variable (p) in
/-- **The Adams operation `ψᵖ`** on `K(X)`, for a prime `p`, a ring homomorphism. -/
def adamsPsi : K X →+* K X := K.liftRingHom (adamsPsiVect p)

theorem adamsPsi_toK {N : ℕ} (P : Proj X N) : adamsPsi p P.toK = psiClass p fun x ↦ P x :=
  K.liftRingHom_toK _ _

theorem adamsPsi_familyClass (hP : IsProjFamily P) :
    adamsPsi p (familyClass P) = psiClass p P := by
  obtain ⟨N, R, h1, h2⟩ := hP.exists_proj
  rw [h2, adamsPsi_toK, psiClass_eq_of_mvnEquiv hP (isProjFamily_proj R) h1]

/-- For the class of a line bundle, `ψᵖ(L) = Lᵖ`. -/
theorem adamsPsi_familyClass_eq_pow (hP : IsProjFamily P)
    (h : ∀ x, ∃ v : ι → ℂ, P x = vecMulVec v (star v)) :
    adamsPsi p (familyClass P) = familyClass P ^ p := by
  rw [adamsPsi_familyClass hP, psiClass_eq_pow_of_line hP h]

/-- **Naturality** of the Adams operations. -/
theorem pull_adamsPsi {Y : Type*} [TopologicalSpace Y] (f : C(Y, X)) (a : K X) :
    pull f (adamsPsi p a) = adamsPsi p (pull f a) := by
  suffices h : (pull f).comp (adamsPsi p) = (adamsPsi p).comp (pull f) from DFunLike.congr_fun h a
  refine K.ringHom_ext fun P ↦ ?_
  have hP := isProjFamily_proj P
  rw [RingHom.comp_apply, RingHom.comp_apply, pull_toK, adamsPsi_toK, adamsPsi_toK, psiClass,
    map_sub, cyclicClass, cyclicClass, pull_familyClass (isProjFamily_cyclicPart hP _),
    pull_familyClass (isProjFamily_cyclicPart hP _)]
  rfl

/-- **The Adams operation `ψᵖ` is congruent to the `p`-th power** modulo `p`. -/
theorem exists_adamsPsi_sub_pow_eq (a : K X) : ∃ b, adamsPsi p a - a ^ p = (p : ℤ) • b := by
  obtain ⟨N, P, n, rfl⟩ := K.exists_eq_toK_sub_natCast a
  have hp : p.Prime := Fact.out
  have hP := isProjFamily_proj P
  have h1 : P.toK ^ p = adamsPsi p P.toK + p * cyclicClass p (fun x ↦ P x) 1 := by
    rw [← familyClass_proj, ← familyClass_tmul_eq_pow (p := p) hP, familyClass_tmul_eq_sum hP,
      familyClass_proj, adamsPsi_toK, psiClass, ← add_sum_erase _ _ (mem_univ (0 : ZMod p)),
      sum_congr rfl fun b hb ↦ cyclicClass_eq_one hP (ne_of_mem_erase hb), sum_const,
      card_erase_of_mem (mem_univ _), card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_pred hp.pos]
    ring
  obtain ⟨c, hc⟩ := exists_add_pow_prime_eq hp (P.toK - (n : K X)) n
  rw [sub_add_cancel] at hc
  obtain ⟨m, hm⟩ : (p : ℤ) ∣ (n : ℤ) ^ p - n := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  have hm' : (n : K X) ^ p - n = p * m := by exact_mod_cast congrArg (Int.cast : ℤ → K X) hm
  refine ⟨(P.toK - (n : K X)) * n * c + m - cyclicClass p (fun x ↦ P x) 1, ?_⟩
  rw [map_sub, map_natCast, zsmul_eq_mul, Int.cast_natCast]
  linear_combination h1 * (-1) + hc + hm'

/-! ### Commutation -/

section Commutation

variable {q : ℕ} [Fact q.Prime]

/-- The action of `ℤ/q` on `E^{⊗(ℤ/p × ℤ/q)}` by translations of the second factor. -/
def cycInner (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (ι : Type*) [DecidableEq ι]
    (k : ZMod q) : Matrix (ZMod p → ZMod q → ι) (ZMod p → ZMod q → ι) ℂ :=
  tmul fun _ ↦ cyc q ι k

theorem isCyclicRep_cycInner : IsCyclicRep (cycInner p q ι) where
  map_zero := by
    simp only [cycInner, (isCyclicRep_cyc q ι).map_zero, tmul_one]
  map_add k l := by
    simp only [cycInner, (isCyclicRep_cyc q ι).map_add, tmul_mul_tmul]
  conjTranspose k := by
    simp only [cycInner, conjTranspose_tmul, (isCyclicRep_cyc q ι).conjTranspose]

theorem rootChar_sum {α : Type*} (s : Finset α) (f : α → ZMod q) :
    rootChar q (∑ i ∈ s, f i) = ∏ i ∈ s, rootChar q (f i) :=
  map_prod (rootChar q).toMonoidHom (fun i ↦ Multiplicative.ofAdd (f i)) s

theorem isotypic_cycInner (b : ZMod q) : isotypic (cycInner p q ι) b =
    ∑ s : ZMod p → ZMod q with ∑ i, s i = b, tmul fun i ↦ isotypic (cyc q ι) (s i) := by
  refine isotypic_eq_sum _ (fun s : ZMod p → ZMod q ↦ ∑ i, s i) (fun k ↦ ?_) b
  rw [cycInner, (isCyclicRep_cyc q ι).eq_sum k, tmul_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [tmul_smul, sum_mul, rootChar_sum]

variable (p q) in
/-- The class of the isotypic part of `E^{⊗(ℤ/p × ℤ/q)}` under both cyclic groups. -/
def bicyclicClass (P : X → Matrix ι ι ℂ) (a : ZMod p) (b : ZMod q) : K X :=
  familyClass fun x ↦ (tmul fun _ : ZMod p ↦ tmul fun _ : ZMod q ↦ P x) *
    (isotypic (cycInner p q ι) b * isotypic (cyc p (ZMod q → ι)) a)

theorem cyc_mul_isotypic_cycInner (k : ZMod p) (b : ZMod q) :
    cyc p (ZMod q → ι) k * isotypic (cycInner p q ι) b =
      isotypic (cycInner p q ι) b * cyc p (ZMod q → ι) k :=
  mul_isotypic_of_comm (fun l ↦ (tmul_const_mul_cyc (cyc q ι l) k).symm) b

/-- The bicyclic classes do not depend on the order of the two primes. -/
theorem bicyclicClass_symm (hP : IsProjFamily P) (a : ZMod p) (b : ZMod q) :
    bicyclicClass p q P a b = bicyclicClass q p P b a := by
  let e : (ZMod p → ZMod q → ι) ≃ (ZMod q → ZMod p → ι) := Equiv.piComm _
  have hT : IsProjFamily fun x ↦ tmul fun _ : ZMod p ↦ tmul fun _ : ZMod q ↦ P x :=
    .tmul fun _ ↦ .tmul fun _ ↦ hP
  have h1 (k : ZMod q) : reindex e e (cycInner p q ι k) = cyc q (ZMod p → ι) k := by
    ext i j
    simp only [reindex_apply, submatrix_apply, cycInner, tmul_apply, cyc, permMat_apply,
      prod_ite_zero, prod_const_one]
    refine if_congr ?_ rfl rfl
    simp only [mem_univ, true_implies, funext_iff]
    exact forall_comm
  have h2 (k : ZMod p) : reindex e e (cyc p (ZMod q → ι) k) = cycInner q p ι k := by
    ext i j
    simp only [reindex_apply, submatrix_apply, cycInner, tmul_apply, cyc, permMat_apply,
      prod_ite_zero, prod_const_one]
    refine if_congr ?_ rfl rfl
    simp only [mem_univ, true_implies, funext_iff]
    exact forall_comm
  have h3 (x : X) : reindex e e (tmul fun _ : ZMod p ↦ tmul fun _ : ZMod q ↦ P x) =
      tmul fun _ : ZMod q ↦ tmul fun _ : ZMod p ↦ P x := by
    ext i j
    simp only [reindex_apply, submatrix_apply, tmul_apply]
    exact prod_comm
  have hU := isCyclicRep_cycInner (p := p) (q := q) (ι := ι)
  have hV := isCyclicRep_cyc p (ZMod q → ι)
  have hE : isotypic (cycInner p q ι) b * isotypic (cyc p (ZMod q → ι)) a =
      isotypic (cyc p (ZMod q → ι)) a * isotypic (cycInner p q ι) b :=
    mul_isotypic_of_comm (fun k ↦ (cyc_mul_isotypic_cycInner k b).symm) a
  have h4 : IsProjFamily fun _ : X ↦
      isotypic (cycInner p q ι) b * isotypic (cyc p (ZMod q → ι)) a :=
    (isProjFamily_const (by rw [hU.isotypic_mul_isotypic, ite_eq_left rfl])
      (hU.conjTranspose_isotypic b)).mul
      (isProjFamily_const (by rw [hV.isotypic_mul_isotypic, ite_eq_left rfl])
        (hV.conjTranspose_isotypic a)) fun _ ↦ hE
  have h5 : IsProjFamily fun x ↦ (tmul fun _ : ZMod p ↦ tmul fun _ : ZMod q ↦ P x) *
      (isotypic (cycInner p q ι) b * isotypic (cyc p (ZMod q → ι)) a) := by
    refine hT.mul h4 fun x ↦ ?_
    rw [← Matrix.mul_assoc, mul_isotypic_of_comm (U' := cycInner p q ι) (fun k ↦ ?_) b,
      Matrix.mul_assoc, mul_isotypic_of_comm (tmul_const_mul_cyc _) a, Matrix.mul_assoc]
    simp only [cycInner]
    rw [tmul_mul_tmul, tmul_mul_tmul]
    exact congrArg _ (funext fun _ ↦ tmul_const_mul_cyc (P x) k)
  rw [bicyclicClass, ← (familyClass_reindex h5 e).2, bicyclicClass]
  congr 1
  funext x
  rw [hE, reindex_mul, reindex_mul, h3, reindex_isotypic, reindex_isotypic, funext h1, funext h2]

/-- The bicyclic classes and the iterated isotypic parts. -/
theorem exists_bicyclicClass_eq (hP : IsProjFamily P) (hpq : p ≠ q) (b : ZMod q) :
    ∃ n : K X, ∀ a, bicyclicClass p q P a b =
      cyclicClass p (cyclicPart q P (b * (p : ZMod q)⁻¹)) a + n := by
  have hpq' : (p : ZMod q) ≠ 0 := fun h ↦ hpq <| ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).1
    ((ZMod.natCast_eq_zero_iff _ _).1 h)).symm
  obtain ⟨n, hn⟩ := exists_familyClass_cyclicSum (p := p) (B := fun t : ZMod q ↦ cyclicPart q P t)
    (isProjFamily_cyclicPart hP) (fun s t hst x ↦ by
      rw [cyclicPart, cyclicPart, mul_isotypic_of_comm (tmul_const_mul_cyc (P x)) t,
        Matrix.mul_assoc, ← Matrix.mul_assoc (isotypic _ s),
        (isCyclicRep_cyc q ι).isotypic_mul_isotypic, ite_eq_right hst, Matrix.zero_mul,
        Matrix.mul_zero]) (fun s ↦ ∑ i, s i = b) (fun s hs k ↦ by
      rw [← hs]
      exact Fintype.sum_equiv (Equiv.addRight k) _ _ fun _ ↦ rfl)
  refine ⟨n, fun a ↦ ?_⟩
  have h1 : ({t | ∑ _i : ZMod p, t = b} : Finset (ZMod q)) = {b * (p : ZMod q)⁻¹} := by
    ext t
    simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mem_filter, mem_univ, true_and,
      mem_singleton]
    rw [eq_mul_inv_iff_mul_eq₀ hpq', mul_comm]
  have h2 := hn a
  rw [h1, sum_singleton] at h2
  rw [← h2, bicyclicClass]
  congr 1
  funext x
  rw [isotypic_cycInner, ← Matrix.mul_assoc, Matrix.mul_sum]
  simp only [tmul_mul_tmul]
  rfl

theorem adamsPsi_adamsPsi_toK (hpq : p ≠ q) {N : ℕ} (P : Proj X N) :
    adamsPsi p (adamsPsi q P.toK) =
      bicyclicClass p q (fun x ↦ P x) 0 0 - bicyclicClass p q (fun x ↦ P x) 1 0 -
        (bicyclicClass p q (fun x ↦ P x) 0 1 - bicyclicClass p q (fun x ↦ P x) 1 1) := by
  have hP := isProjFamily_proj P
  have hpq' : (p : ZMod q)⁻¹ ≠ 0 := inv_ne_zero fun h ↦ hpq <|
    ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).1 ((ZMod.natCast_eq_zero_iff _ _).1 h)).symm
  obtain ⟨n, hn⟩ := exists_bicyclicClass_eq hP hpq 0
  obtain ⟨m, hm⟩ := exists_bicyclicClass_eq hP hpq 1
  rw [hn, hn, hm, hm, zero_mul, one_mul, adamsPsi_toK, psiClass, ← cyclicClass_eq_one hP hpq',
    map_sub, cyclicClass, cyclicClass, adamsPsi_familyClass (isProjFamily_cyclicPart hP _),
    adamsPsi_familyClass (isProjFamily_cyclicPart hP _), psiClass, psiClass]
  ring

/-- **The Adams operations commute**: `ψᵖ ψ^q = ψ^q ψᵖ` for different primes `p` and `q`. -/
theorem adamsPsi_comm (hpq : p ≠ q) (a : K X) :
    adamsPsi p (adamsPsi q a) = adamsPsi q (adamsPsi p a) := by
  suffices h : (adamsPsi p).comp (adamsPsi q) = (adamsPsi q).comp (adamsPsi p (X := X)) from
    DFunLike.congr_fun h a
  refine K.ringHom_ext fun P ↦ ?_
  have hP := isProjFamily_proj P
  rw [RingHom.comp_apply, RingHom.comp_apply, adamsPsi_adamsPsi_toK hpq,
    adamsPsi_adamsPsi_toK hpq.symm, bicyclicClass_symm (p := p) hP 0 0,
    bicyclicClass_symm (p := p) hP 0 1, bicyclicClass_symm (p := p) hP 1 0,
    bicyclicClass_symm (p := p) hP 1 1]
  ring

end Commutation

end TopComb.KTheory
