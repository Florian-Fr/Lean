/-
Copyright (c) 2026 The TopComb contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TopComb.KTheory.AdamsOperations.CyclicPowers
public import TopComb.KTheory.AdamsOperations.ProjectionFamilies

/-!
# The isotypic parts of the cyclic powers of a family of projections

Let `p` be a prime and let `P` be a continuous family of projections on a space `X`, the vector
bundle `E`. The cyclic group `ℤ/p` acts on `E^{⊗p}`, and `E^{⊗p}` splits into the isotypic parts
`E^{⊗p} e_a`, `a ∈ ℤ/p`. This file computes their classes in `K(X)`.

* `TopComb.KTheory.cyclicPart`, `TopComb.KTheory.cyclicClass`: the family `E^{⊗p} e_a` and its
  class;
* `TopComb.KTheory.cyclicClass_eq_of_mvnEquiv`: isomorphic bundles;
* `TopComb.KTheory.cyclicClass_eq_one`: the classes for `a ≠ 0` are equal;
* `TopComb.KTheory.exists_familyClass_cyclicSum`: the mixed terms of the power of an orthogonal
  sum contribute equally to all isotypic parts;
* `TopComb.KTheory.cyclicClass_kronecker`: tensor products.

## References

* M. F. Atiyah, *Power operations in K-theory*, Quart. J. Math. Oxford 17 (1966), 165–193.
-/

@[expose] public section

noncomputable section

namespace TopComb.KTheory

open Matrix Finset
open scoped Kronecker

variable {X : Type*} [TopologicalSpace X] {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]

/-! ### Isotypic parts of families -/

section General

variable {R : X → Matrix κ κ ℂ} {R' : X → Matrix μ μ ℂ}

omit [DecidableEq κ] in
theorem isProjFamily_const {e : Matrix κ κ ℂ} (h : e * e = e) (h' : eᴴ = e) :
    IsProjFamily (fun _ : X ↦ e) :=
  ⟨continuous_const, fun _ ↦ h, fun _ ↦ h'⟩

omit [DecidableEq κ] [DecidableEq μ] in
/-- Two families `R e` and `R' e'` which are intertwined by a partial isometry have the same
class. -/
theorem familyClass_mul_eq (hR : IsProjFamily R) (hR' : IsProjFamily R') {e : Matrix κ κ ℂ}
    {e' : Matrix μ μ ℂ} (he : e * e = e) (he₁ : eᴴ = e) (he' : e' * e' = e') (he₁' : e'ᴴ = e')
    (hc : ∀ x, R x * e = e * R x) (hc' : ∀ x, R' x * e' = e' * R' x) {v : X → Matrix μ κ ℂ}
    (hv : Continuous v) (h1 : ∀ x, (v x)ᴴ * v x = R x) (h2 : ∀ x, v x * (v x)ᴴ = R' x)
    (h : ∀ x, v x * e = e' * v x) :
    familyClass (fun x ↦ R x * e) = familyClass (fun x ↦ R' x * e') := by
  refine familyClass_eq_of_isometry (hR.mul (isProjFamily_const he he₁) hc)
    (hR'.mul (isProjFamily_const he' he₁') hc') (v := fun x ↦ v x * e)
    (hv.matrix_mul continuous_const) (fun x ↦ ?_) (fun x ↦ ?_)
  · rw [conjTranspose_mul, he₁, Matrix.mul_assoc, ← Matrix.mul_assoc _ (v x), h1, hc,
      ← Matrix.mul_assoc, he]
  · rw [conjTranspose_mul, he₁, Matrix.mul_assoc, ← Matrix.mul_assoc e, he, ← Matrix.mul_assoc, h,
      Matrix.mul_assoc, h2, hc']

variable {p : ℕ} [NeZero p] {U : ZMod p → Matrix κ κ ℂ} {U' : ZMod p → Matrix μ μ ℂ}

theorem isProjFamily_mul_isotypic (hR : IsProjFamily R) (hU : IsCyclicRep U)
    (hc : ∀ x k, R x * U k = U k * R x) (a : ZMod p) :
    IsProjFamily (fun x ↦ R x * isotypic U a) :=
  hR.mul (isProjFamily_const (by rw [hU.isotypic_mul_isotypic, ite_eq_left rfl])
    (hU.conjTranspose_isotypic a)) fun x ↦ mul_isotypic_of_comm (hc x) a

theorem familyClass_isotypic_eq (hR : IsProjFamily R) (hR' : IsProjFamily R')
    (hU : IsCyclicRep U) (hU' : IsCyclicRep U') (hc : ∀ x k, R x * U k = U k * R x)
    (hc' : ∀ x k, R' x * U' k = U' k * R' x) {v : X → Matrix μ κ ℂ}
    (hv : Continuous v) (h1 : ∀ x, (v x)ᴴ * v x = R x) (h2 : ∀ x, v x * (v x)ᴴ = R' x)
    {a b : ZMod p} (h : ∀ x, v x * isotypic U a = isotypic U' b * v x) :
    familyClass (fun x ↦ R x * isotypic U a) = familyClass (fun x ↦ R' x * isotypic U' b) :=
  familyClass_mul_eq hR hR' (by rw [hU.isotypic_mul_isotypic, ite_eq_left rfl])
    (hU.conjTranspose_isotypic a) (by rw [hU'.isotypic_mul_isotypic, ite_eq_left rfl])
    (hU'.conjTranspose_isotypic b) (fun x ↦ mul_isotypic_of_comm (hc x) a)
    (fun x ↦ mul_isotypic_of_comm (hc' x) b) hv h1 h2 h

omit [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ] in
theorem reindex_isotypic (e : κ ≃ μ) (a : ZMod p) :
    reindex e e (isotypic U a) = isotypic (fun k ↦ reindex e e (U k)) a := by
  ext i j
  simp [isotypic, reindex_apply, Matrix.sum_apply]

omit [DecidableEq κ] [DecidableEq μ] in
theorem reindex_mul (e : κ ≃ μ) (A B : Matrix κ κ ℂ) :
    reindex e e (A * B) = reindex e e A * reindex e e B := by
  simp [reindex_apply]

end General

/-! ### Cyclic powers -/

omit [DecidableEq ι] in
theorem IsProjFamily.tmul {α : Type*} [Fintype α] [DecidableEq α] {A : α → X → Matrix ι ι ℂ}
    (h : ∀ a, IsProjFamily (A a)) : IsProjFamily (fun x ↦ tmul fun a ↦ A a x) :=
  ⟨continuous_tmul fun a ↦ (h a).continuous, fun x ↦ by
    rw [tmul_mul_tmul]
    exact congrArg _ (funext fun a ↦ (h a).mul_self x), fun x ↦ by
    rw [conjTranspose_tmul]
    exact congrArg _ (funext fun a ↦ (h a).conjTranspose x)⟩

variable (p : ℕ) [NeZero p]

/-- The isotypic part `E^{⊗p} e_a` of the `p`-th tensor power of the bundle `E` of a family of
projections. -/
def cyclicPart (P : X → Matrix ι ι ℂ) (a : ZMod p) (x : X) :
    Matrix (ZMod p → ι) (ZMod p → ι) ℂ :=
  tmul (fun _ ↦ P x) * isotypic (cyc p ι) a

/-- The class of the isotypic part `E^{⊗p} e_a`. -/
def cyclicClass (P : X → Matrix ι ι ℂ) (a : ZMod p) : K X := familyClass (cyclicPart p P a)

variable {p} {P : X → Matrix ι ι ℂ} {Q : X → Matrix κ κ ℂ}

theorem tmul_const_mul_cyc (A : Matrix κ ι ℂ) (k : ZMod p) :
    tmul (fun _ ↦ A) * cyc p ι k = cyc p κ k * tmul fun _ ↦ A :=
  (cyc_mul_tmul k fun _ ↦ A).symm

theorem isProjFamily_cyclicPart (hP : IsProjFamily P) (a : ZMod p) :
    IsProjFamily (cyclicPart p P a) :=
  isProjFamily_mul_isotypic (.tmul fun _ ↦ hP) (isCyclicRep_cyc p ι)
    (fun x k ↦ tmul_const_mul_cyc (P x) k) a

theorem cyclicClass_eq_of_mvnEquiv (hP : IsProjFamily P) (hQ : IsProjFamily Q)
    (h : MvNEquiv P Q) (a : ZMod p) : cyclicClass p P a = cyclicClass p Q a := by
  obtain ⟨-, -, v, hv, h1, h2⟩ := h
  refine familyClass_isotypic_eq (.tmul fun _ ↦ hP) (.tmul fun _ ↦ hQ) (isCyclicRep_cyc p ι)
    (isCyclicRep_cyc p κ) (fun x k ↦ tmul_const_mul_cyc (P x) k)
    (fun x k ↦ tmul_const_mul_cyc (Q x) k) (v := fun x ↦ tmul fun _ ↦ v x)
    (continuous_tmul fun _ ↦ hv) (fun x ↦ ?_) (fun x ↦ ?_)
    fun x ↦ mul_isotypic_of_comm (tmul_const_mul_cyc (v x)) a
  · rw [conjTranspose_tmul, tmul_mul_tmul, h1]
  · rw [conjTranspose_tmul, tmul_mul_tmul, h2]

theorem familyClass_tmul_eq_sum (hP : IsProjFamily P) :
    familyClass (fun x ↦ tmul fun _ : ZMod p ↦ P x) = ∑ a, cyclicClass p P a := by
  simp only [cyclicClass]
  rw [← (familyClass_sum (isProjFamily_cyclicPart hP) (fun a b hab x ↦ ?_) univ).2]
  · congr 1
    funext x
    simp only [cyclicPart]
    rw [← Matrix.mul_sum, (isCyclicRep_cyc p ι).sum_isotypic, Matrix.mul_one]
  · rw [cyclicPart, cyclicPart, mul_isotypic_of_comm (tmul_const_mul_cyc (P x)) b, Matrix.mul_assoc,
      ← Matrix.mul_assoc (isotypic _ a), (isCyclicRep_cyc p ι).isotypic_mul_isotypic,
      ite_eq_right hab, Matrix.zero_mul, Matrix.mul_zero]

theorem conjTranspose_permMat_mul_self (σ : Equiv.Perm (ZMod p)) :
    (permMat ι σ)ᴴ * permMat ι σ = 1 ∧ permMat ι σ * (permMat ι σ)ᴴ = 1 := by
  constructor
  · rw [conjTranspose_permMat, permMat_mul, inv_mul_cancel, permMat_one]
  · rw [conjTranspose_permMat, permMat_mul, mul_inv_cancel, permMat_one]

theorem permMat_mul_cyc {σ : Equiv.Perm (ZMod p)} {a : ZMod p} (hσ : ∀ x, σ x = a * x)
    (k : ZMod p) : permMat ι σ * cyc p ι k = cyc p ι (a * k) * permMat ι σ := by
  rw [cyc, cyc, permMat_mul, permMat_mul]
  congr 1
  ext x
  simp [hσ, mul_add]

/-- The permutation `x ↦ a x` of `ℤ/p` exchanges the isotypic parts for `a` and `1`. -/
theorem permMat_mul_isotypic {σ : Equiv.Perm (ZMod p)} {a : ZMod p} (hσ : ∀ x, σ x = a * x) :
    permMat ι σ * isotypic (cyc p ι) a = isotypic (cyc p ι) 1 * permMat ι σ := by
  rw [isotypic, isotypic, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  refine congrArg _ (Fintype.sum_equiv σ _ _ fun k ↦ ?_)
  rw [Matrix.mul_smul, permMat_mul_cyc hσ, Matrix.smul_mul, hσ, one_mul]

/-- **The nontrivial isotypic parts have the same class.** -/
theorem cyclicClass_eq_one [Fact p.Prime] (hP : IsProjFamily P) {a : ZMod p} (ha : a ≠ 0) :
    cyclicClass p P a = cyclicClass p P 1 := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (ZMod p), ∀ x, σ x = a * x := ⟨Equiv.mulLeft₀ a ha, fun _ ↦ rfl⟩
  obtain ⟨h4, h4'⟩ := conjTranspose_permMat_mul_self (ι := ι) σ
  have h2 := permMat_mul_isotypic (ι := ι) hσ
  have h3 (A : Matrix ι ι ℂ) : tmul (fun _ ↦ A) * permMat ι σ = permMat ι σ * tmul fun _ ↦ A :=
    (permMat_mul_tmul σ fun _ ↦ A).symm
  generalize permMat ι σ = W at h2 h3 h4 h4'
  have hT : IsProjFamily fun x ↦ tmul fun _ : ZMod p ↦ P x := .tmul fun _ ↦ hP
  have hc (x : X) (k : ZMod p) := tmul_const_mul_cyc (P x) k
  refine familyClass_isotypic_eq hT hT (isCyclicRep_cyc p ι) (isCyclicRep_cyc p ι) hc hc
    (v := fun x ↦ W * tmul fun _ ↦ P x)
    (continuous_const.matrix_mul hT.continuous) (fun x ↦ ?_) (fun x ↦ ?_) (fun x ↦ ?_)
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ W, h4,
      Matrix.one_mul, hT.conjTranspose, hT.mul_self]
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Wᴴ,
      hT.conjTranspose, hT.mul_self, ← Matrix.mul_assoc, ← h3, Matrix.mul_assoc, h4',
      Matrix.mul_one]
  · rw [Matrix.mul_assoc, mul_isotypic_of_comm (hc x) a, ← Matrix.mul_assoc, h2,
      Matrix.mul_assoc]

/-! ### Orthogonal sums -/

/-- **The mixed terms.** Let `B_t`, `t ∈ T`, be pairwise orthogonal families of projections and let
`S` be a set of functions `s : ℤ/p → T` which is invariant under translations. Then the class of
the isotypic part of `∑_{s ∈ S} ⊗_i B_{s(i)}` is the sum of the classes of the isotypic parts of
the powers of those `B_t` with `t` constant in `S`, up to a class which does not depend on the
isotypic part. -/
theorem exists_familyClass_cyclicSum [Fact p.Prime] {T : Type*} [Fintype T] [DecidableEq T]
    {B : T → X → Matrix ι ι ℂ} (hB : ∀ t, IsProjFamily (B t))
    (h : ∀ s t, s ≠ t → ∀ x, B s x * B t x = 0) (S : (ZMod p → T) → Prop) [DecidablePred S]
    (hS : ∀ s, S s → ∀ k, S fun a ↦ s (a + k)) :
    ∃ n : K X, ∀ a, familyClass (fun x ↦ (∑ s with S s, tmul fun i ↦ B (s i) x) *
      isotypic (cyc p ι) a) = ∑ t with S fun _ ↦ t, cyclicClass p (B t) a + n := by
  classical
  let w (s : ZMod p → T) (x : X) := tmul fun i ↦ B (s i) x
  have hw (s) : IsProjFamily (w s) := .tmul fun i ↦ hB (s i)
  have hw' (s t) (hst : s ≠ t) (x) : w s x * w t x = 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hst
    exact (tmul_mul_tmul _ _).trans (tmul_eq_zero (a := i) (h _ _ hi x))
  have hc (s) (k : ZMod p) (x) : w s x * cyc p ι k = cyc p ι k * w (fun a ↦ s (a + k)) x := by
    rw [cyc_mul_tmul]
    simp only [sub_add_cancel]
    rfl
  let G (s : ZMod p → T) : Prop := ∃ t, s = fun _ ↦ t
  have hG (s) (k : ZMod p) : G (fun a ↦ s (a + k)) ↔ G s := by
    refine ⟨fun ⟨t, ht⟩ ↦ ⟨t, funext fun a ↦ ?_⟩, fun ⟨t, ht⟩ ↦ ⟨t, by rw [ht]⟩⟩
    simpa using congrFun ht (a - k)
  have hS' (s) (k : ZMod p) : S (fun a ↦ s (a + k)) ↔ S s :=
    ⟨fun hs ↦ by simpa using hS _ hs (-k), fun hs ↦ hS s hs k⟩
  let N : Finset (ZMod p → T) := {s | S s ∧ ¬ G s}
  let R (x : X) := ∑ s ∈ N, w s x
  have hR : IsProjFamily R := (familyClass_sum hw hw' N).1
  -- translations permute the functions in `N`
  have hN {M : Type _} [AddCommMonoid M] (k : ZMod p) (f : (ZMod p → T) → M) :
      ∑ s ∈ N, f (fun a ↦ s (a + k)) = ∑ s ∈ N, f s := by
    refine sum_nbij' (fun s a ↦ s (a + k)) (fun s a ↦ s (a - k)) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro s hs
      simpa [N, hS', hG] using hs
    · intro s hs
      simpa [N, sub_eq_add_neg, hS', hG] using hs
    · intro s _
      simp
    · intro s _
      simp
  have hRc (x) (k : ZMod p) : R x * cyc p ι k = cyc p ι k * R x := by
    simp only [R]
    rw [Matrix.sum_mul, sum_congr rfl fun s _ ↦ hc s k x, ← Matrix.mul_sum,
      hN k fun s ↦ w s x]
  obtain ⟨d, hd⟩ := exists_phase (p := p) T
  have hRa (a : ZMod p) : familyClass (fun x ↦ R x * isotypic (cyc p ι) a) =
      familyClass (fun x ↦ R x * isotypic (cyc p ι) 0) := by
    let D (x : X) := ∑ s ∈ N, rootChar p (a * d s) • w s x
    have hD (x) (k : ZMod p) : D x * cyc p ι k =
        rootChar p (a * k) • (cyc p ι k * D x) := by
      simp only [D]
      rw [Matrix.sum_mul, ← hN k fun s ↦ rootChar p (a * d s) • w s x, Matrix.mul_sum, smul_sum]
      refine sum_congr rfl fun s hs ↦ ?_
      rw [Matrix.smul_mul, hc, Matrix.mul_smul, smul_smul, ← AddChar.map_add_eq_mul,
        hd s (mem_filter.1 hs).2.2 k]
      congr 2
      ring
    have hD' (x) : (D x)ᴴ = ∑ s ∈ N, rootChar p (-(a * d s)) • w s x := by
      simp only [D]
      rw [conjTranspose_sum]
      exact sum_congr rfl fun s _ ↦ by rw [conjTranspose_smul, star_rootChar, (hw s).conjTranspose]
    have hDD (x) (f g : (ZMod p → T) → ZMod p) (hfg : ∀ s, f s + g s = 0) :
        (∑ s ∈ N, rootChar p (f s) • w s x) * ∑ s ∈ N, rootChar p (g s) • w s x = R x := by
      rw [Matrix.sum_mul]
      refine sum_congr rfl fun s hs ↦ ?_
      rw [Matrix.mul_sum, sum_eq_single_of_mem s hs]
      · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← AddChar.map_add_eq_mul, hfg,
          AddChar.map_zero_eq_one, one_smul, (hw s).mul_self]
      · intro t _ hts
        rw [Matrix.smul_mul, Matrix.mul_smul, hw' s t (Ne.symm hts), smul_zero, smul_zero]
    refine familyClass_isotypic_eq hR hR (isCyclicRep_cyc p ι) (isCyclicRep_cyc p ι) hRc hRc
      (v := D) (continuous_finsetSum _ fun s _ ↦
        ((hw s).continuous.const_smul (rootChar p (a * d s))).congr fun _ ↦ rfl) (fun x ↦ ?_)
      (fun x ↦ ?_) (fun x ↦ ?_)
    · rw [hD']
      exact hDD x _ _ fun s ↦ neg_add_cancel _
    · rw [hD']
      exact hDD x _ _ fun s ↦ add_neg_cancel _
    · simpa using mul_isotypic_of_twist (hD x) a
  refine ⟨familyClass (fun x ↦ R x * isotypic (cyc p ι) 0), fun a ↦ ?_⟩
  have hcp := fun t ↦ isProjFamily_cyclicPart (p := p) (hB t) a
  have hE (x) (s : ZMod p → T) (hs : s ∈ N) (t : T) :
      w (fun _ ↦ t) x * w s x = 0 := hw' _ _ (fun e ↦ (mem_filter.1 hs).2.2 ⟨t, e.symm⟩) x
  have ho : ∀ s t, s ≠ t → ∀ x, cyclicPart p (B s) a x * cyclicPart p (B t) a x = 0 := by
    intro s t hst x
    rw [cyclicPart, cyclicPart, mul_isotypic_of_comm (tmul_const_mul_cyc (B s x)) a,
      Matrix.mul_assoc, ← Matrix.mul_assoc (tmul _), tmul_mul_tmul,
      tmul_eq_zero (a := 0) (h s t hst x), Matrix.zero_mul, Matrix.mul_zero]
  have hsum := familyClass_sum hcp ho {t | S fun _ ↦ t}
  simp only [cyclicClass]
  rw [← hRa a, ← hsum.2, ← familyClass_add hsum.1 (isProjFamily_mul_isotypic hR
    (isCyclicRep_cyc p ι) hRc a)]
  · congr 1
    funext x
    have h1 : ∑ t with S fun _ ↦ t, cyclicPart p (B t) a x =
        (∑ s with S s ∧ G s, w s x) * isotypic (cyc p ι) a := by
      rw [Matrix.sum_mul]
      refine sum_bij (fun t _ ↦ fun _ ↦ t) ?_ ?_ ?_ fun _ _ ↦ rfl
      · intro t ht
        exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 ht).2, t, rfl⟩
      · intro t _ t' _ e
        exact congrFun e 0
      · intro s hs
        obtain ⟨hs, t, rfl⟩ := (mem_filter.1 hs).2
        exact ⟨t, by simpa using hs, rfl⟩
    rw [h1, ← Matrix.add_mul]
    congr 1
    rw [← filter_filter, ← sum_filter_add_sum_filter_not _ G]
    simp only [R, N, filter_filter]
    rfl
  · intro x
    rw [Matrix.sum_mul]
    refine sum_eq_zero fun t _ ↦ ?_
    rw [cyclicPart, mul_isotypic_of_comm (tmul_const_mul_cyc (B t x)) a, Matrix.mul_assoc,
      ← Matrix.mul_assoc (tmul _), Matrix.mul_sum, sum_eq_zero fun s hs ↦ hE x s hs t,
      Matrix.zero_mul, Matrix.mul_zero]

/-- The isotypic parts of the powers of a sum of two orthogonal families. -/
theorem exists_cyclicClass_add [Fact p.Prime] {Q : X → Matrix ι ι ℂ} (hP : IsProjFamily P)
    (hQ : IsProjFamily Q) (h : ∀ x, P x * Q x = 0) : ∃ n : K X, ∀ a,
      cyclicClass p (fun x ↦ P x + Q x) a = cyclicClass p P a + cyclicClass p Q a + n := by
  obtain ⟨n, hn⟩ := exists_familyClass_cyclicSum (p := p) (B := fun t : Bool ↦ if t then P else Q)
    (by rintro (_ | _) <;> simpa) (by
      rintro (_ | _) (_ | _) hst x
      · exact absurd rfl hst
      · exact hP.mul_eq_zero_symm hQ (h x)
      · exact h x
      · exact absurd rfl hst) (fun _ ↦ True) fun _ _ _ ↦ trivial
  refine ⟨n, fun a ↦ ?_⟩
  have h1 := hn a
  simp only [filter_true, Fintype.sum_bool] at h1
  refine Eq.trans ?_ h1
  refine congrArg familyClass (funext fun x ↦ congrArg (· * isotypic (cyc p ι) a) ?_)
  refine Eq.trans ?_ (tmul_sum (α := ZMod p) fun t : Bool ↦ (if t then P else Q) x)
  simp

/-! ### Tensor products -/

/-- The isotypic parts of the power of a tensor product. -/
theorem cyclicClass_kronecker (hP : IsProjFamily P) (hQ : IsProjFamily Q) (a : ZMod p) :
    cyclicClass p (fun x ↦ P x ⊗ₖ Q x) a = ∑ b, cyclicClass p P b * cyclicClass p Q (a - b) := by
  let e : (ZMod p → ι × κ) ≃ (ZMod p → ι) × (ZMod p → κ) := Equiv.arrowProdEquivProdArrow _ _ _
  have h1 (k : ZMod p) : reindex e e (cyc p (ι × κ) k) = cyc p ι k ⊗ₖ cyc p κ k := by
    ext ⟨i, i'⟩ ⟨j, j'⟩
    simp only [reindex_apply, submatrix_apply, kronecker_apply, cyc, permMat_apply, ← ite_and,
      mul_ite, mul_one, mul_zero]
    refine if_congr ?_ rfl rfl
    simp only [funext_iff, e, Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk,
      Function.comp_apply, Prod.ext_iff]
    exact forall_and.trans and_comm
  have h2 (k : ZMod p) : cyc p ι k ⊗ₖ cyc p κ k = ∑ s : ZMod p × ZMod p,
      rootChar p ((s.1 + s.2) * k) • (isotypic (cyc p ι) s.1 ⊗ₖ isotypic (cyc p κ) s.2) := by
    conv_lhs => rw [(isCyclicRep_cyc p ι).eq_sum k, (isCyclicRep_cyc p κ).eq_sum k]
    ext i j
    change (∑ b, rootChar p (b * k) • isotypic (cyc p ι) b) i.1 j.1 *
      (∑ b, rootChar p (b * k) • isotypic (cyc p κ) b) i.2 j.2 = _
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [sum_mul_sum, ← sum_product', univ_product_univ]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [add_mul, AddChar.map_add_eq_mul, kroneckerMap_apply]
    ring
  have h3 (x) : reindex e e (cyclicPart p (fun x ↦ P x ⊗ₖ Q x) a x) =
      ∑ b, cyclicPart p P b x ⊗ₖ cyclicPart p Q (a - b) x := by
    rw [cyclicPart, reindex_mul, reindex_isotypic, funext h1, isotypic_eq_sum _ _ h2,
      Matrix.mul_sum]
    refine sum_bij' (fun s _ ↦ s.1) (fun b _ ↦ (b, a - b)) (by simp) (by simp) ?_ (by simp) ?_
    · rintro ⟨b, c⟩ hs
      have : b + c = a := by simpa using hs
      simp [← this]
    · rintro ⟨b, c⟩ hs
      have : b + c = a := by simpa using hs
      rw [cyclicPart, cyclicPart, mul_kronecker_mul, ← this, add_sub_cancel_left]
      congr 1
      ext i j
      simp [reindex_apply, tmul_apply, prod_mul_distrib, e, Equiv.arrowProdEquivProdArrow]
  have h4 := familyClass_reindex (isProjFamily_cyclicPart (p := p) (hP.kronecker hQ) a) e
  rw [cyclicClass, ← h4.2, funext h3, (familyClass_sum (fun b ↦ (isProjFamily_cyclicPart hP
    b).kronecker (isProjFamily_cyclicPart hQ (a - b))) (fun b c hbc x ↦ ?_) univ).2]
  · exact sum_congr rfl fun b _ ↦
      familyClass_kronecker (isProjFamily_cyclicPart hP b) (isProjFamily_cyclicPart hQ (a - b))
  · rw [← mul_kronecker_mul, cyclicPart, cyclicPart,
      mul_isotypic_of_comm (tmul_const_mul_cyc (P x)) c, Matrix.mul_assoc,
      ← Matrix.mul_assoc (isotypic _ b), (isCyclicRep_cyc p ι).isotypic_mul_isotypic,
      ite_eq_right hbc, Matrix.zero_mul, Matrix.mul_zero, zero_kronecker]

end TopComb.KTheory
