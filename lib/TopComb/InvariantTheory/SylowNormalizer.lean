module

public import TopComb.InvariantTheory.TranslationNormalizer
public import TopComb.InvariantTheory.Unitriangular
public import Mathlib.GroupTheory.RegularWreathProduct

@[expose] public section

/-!
# Triangular permutations and the Weyl group in the Sylow subgroup

A permutation `σ` of `(ℤ/n)^m` is *triangular* if for every `k` the difference `σ(x)_k - x_k`
depends only on the coordinates `x_i` with `i < k`. The triangular permutations form a subgroup
`triangularPerms n m`.

* `mem_triangularPerms_succ_iff`: a permutation of `ℤ/n × (ℤ/n)^m` is triangular if and only if it
  is of the form `(i, e) ↦ (a + i, τ_{a+i}(e))` with triangular permutations `τ_j`. For `n = 2`
  this is the inductive description `(S × S) ⋊ ℤ/2` of the Sylow 2-subgroup `S` of the symmetric
  group on `2^m` letters.
* `triangularPermsEquiv`: the group of triangular permutations is the iterated regular wreath
  product of `ℤ/n`.
* `triangularSylow`: for a prime `p` it is a Sylow `p`-subgroup of the group of all permutations of
  `(ℤ/p)^m`.
* `weylTriangularEquiv`: the Weyl group of the group of translations in the group of triangular
  permutations is the group of lower triangular matrices with ones on the diagonal. For `n = 2`
  this is Lemma 7.24 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler,
  *Equivariant cohomology of configuration spaces mod 2*, arXiv:2004.12350, which goes back to
  Huỳnh Mùi, *Modular invariant theory and cohomology algebras of symmetric groups* (1975).
-/

noncomputable section

open Equiv Subgroup

namespace TopComb.InvariantTheory

variable (n m : ℕ)

/-- **The triangular permutations** of `(ℤ/n)^m`: the permutations `σ` for which the difference
`σ(x)_k - x_k` depends only on the coordinates `x_i` with `i < k`. -/
def triangularPerms : Subgroup (Perm (Fin m → ZMod n)) where
  carrier := {σ | ∀ k x y, (∀ i < k, x i = y i) → σ x k - x k = σ y k - y k}
  one_mem' k x y _ := by simp
  mul_mem' {σ τ} hσ hτ k x y h := by
    have h1 : ∀ i < k, τ x i = τ y i := fun i hi => by
      have h2 := hτ i x y fun j hj => h j (hj.trans hi)
      rw [h i hi] at h2
      exact sub_left_injective h2
    have h3 := hσ k (τ x) (τ y) h1
    have h4 := hτ k x y h
    rw [Perm.mul_apply, Perm.mul_apply]
    linear_combination h3 + h4
  inv_mem' {σ} hσ k x y h := by
    have key : ∀ j : ℕ, ∀ i : Fin m, (i : ℕ) = j → i < k → σ⁻¹ x i = σ⁻¹ y i := by
      intro j
      induction j using Nat.strong_induction_on with
      | _ j ih =>
        intro i hij hik
        have h1 := hσ i (σ⁻¹ x) (σ⁻¹ y) fun l hl =>
          ih l (hij ▸ hl) l rfl (hl.trans hik)
        have hx : σ (σ⁻¹ x) = x := σ.apply_symm_apply x
        have hy : σ (σ⁻¹ y) = y := σ.apply_symm_apply y
        rw [hx, hy, h i hik] at h1
        exact sub_right_injective h1
    have h1 := hσ k (σ⁻¹ x) (σ⁻¹ y) fun i hi => key i i rfl hi
    have hx : σ (σ⁻¹ x) = x := σ.apply_symm_apply x
    have hy : σ (σ⁻¹ y) = y := σ.apply_symm_apply y
    rw [hx, hy] at h1
    linear_combination -h1

variable {n m}

theorem mem_triangularPerms {σ : Perm (Fin m → ZMod n)} : σ ∈ triangularPerms n m ↔
    ∀ k x y, (∀ i < k, x i = y i) → σ x k - x k = σ y k - y k := Iff.rfl

/-- Translations are triangular. -/
theorem translations_le_triangularPerms :
    translations (Fin m → ZMod n) ≤ triangularPerms n m := fun σ hσ k x y _ => by
  rw [mem_translations.1 hσ x, mem_translations.1 hσ y]
  simp

/-! ### The iterated wreath product -/

/-- The first coordinate and the others, with the first coordinate as the second factor. -/
def splitFirst (n m : ℕ) :
    (Fin m → ZMod n) × Multiplicative (ZMod n) ≃ (Fin (m + 1) → ZMod n) where
  toFun p := Fin.cons p.2.toAdd p.1
  invFun x := (Fin.tail x, Multiplicative.ofAdd (x 0))
  left_inv p := by simp
  right_inv x := by simp

/-- The action of the wreath product of the group of triangular permutations with `ℤ/n` on
`(ℤ/n)^(m+1)`: the element `(τ, a)` acts by `(i, e) ↦ (a + i, τ_{a+i}(e))`. -/
def wreathPerm (n m : ℕ) : RegularWreathProduct (triangularPerms n m) (Multiplicative (ZMod n)) →*
    Perm (Fin (m + 1) → ZMod n) :=
  (splitFirst n m).permCongrHom.toMonoidHom.comp (RegularWreathProduct.toPerm _ _ _)

theorem wreathPerm_cons (w : RegularWreathProduct (triangularPerms n m) (Multiplicative (ZMod n)))
    (i : ZMod n) (e : Fin m → ZMod n) :
    wreathPerm n m w (Fin.cons i e) = Fin.cons (w.right.toAdd + i)
      ((w.left (w.right * Multiplicative.ofAdd i) : Perm (Fin m → ZMod n)) e) := by
  change splitFirst n m (w • ((splitFirst n m).symm (Fin.cons i e))) = _
  have h : (splitFirst n m).symm (Fin.cons i e) = (e, Multiplicative.ofAdd i) := by
    rw [Equiv.symm_apply_eq]
    rfl
  rw [h]
  rfl

theorem wreathPerm_injective : Function.Injective (wreathPerm n m) :=
  ((splitFirst n m).permCongrHom.injective).comp (RegularWreathProduct.toPermInj _ _ _)

/-- The first coordinate of the image under a triangular permutation. -/
private theorem apply_zero_of_mem {σ : Perm (Fin (m + 1) → ZMod n)}
    (hσ : σ ∈ triangularPerms n (m + 1)) (x : Fin (m + 1) → ZMod n) : σ x 0 = σ 0 0 + x 0 := by
  have h := hσ 0 x 0 fun i hi => absurd hi (Fin.not_lt_zero i)
  rw [Pi.zero_apply, sub_zero] at h
  exact sub_eq_iff_eq_add.1 h

private theorem apply_cons_of_mem {σ : Perm (Fin (m + 1) → ZMod n)}
    (hσ : σ ∈ triangularPerms n (m + 1)) (i : ZMod n) (e : Fin m → ZMod n) :
    σ (Fin.cons i e) = Fin.cons (σ 0 0 + i) (Fin.tail (σ (Fin.cons i e))) := by
  conv_lhs => rw [← Fin.cons_self_tail (σ (Fin.cons i e)), apply_zero_of_mem hσ, Fin.cons_zero]

theorem range_wreathPerm : (wreathPerm n m).range = triangularPerms n (m + 1) := by
  ext σ
  constructor
  · rintro ⟨w, rfl⟩ k x y h
    rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y, wreathPerm_cons, wreathPerm_cons]
    induction k using Fin.cases with
    | zero => simp
    | succ k =>
      rw [h 0 (Fin.succ_pos k)]
      simp only [Fin.cons_succ]
      exact (w.left _).2 k (Fin.tail x) (Fin.tail y) fun i hi =>
        h i.succ (Fin.succ_lt_succ_iff.2 hi)
  · intro hσ
    have hinv : ∀ z : Fin (m + 1) → ZMod n, σ (σ.symm z) = z := σ.apply_symm_apply
    -- The permutations of the last `m` coordinates.
    let τ (i : ZMod n) : Perm (Fin m → ZMod n) :=
      { toFun := fun e => Fin.tail (σ (Fin.cons (i - σ 0 0) e))
        invFun := fun e => Fin.tail (σ.symm (Fin.cons i e))
        left_inv := fun e => by
          have h := apply_cons_of_mem hσ (i - σ 0 0) e
          rw [add_sub_cancel] at h
          beta_reduce
          rw [← h, σ.symm_apply_apply, Fin.tail_cons]
        right_inv := fun e => by
          have h0 := apply_zero_of_mem hσ (σ.symm (Fin.cons i e))
          rw [hinv, Fin.cons_zero] at h0
          have h : Fin.cons (i - σ 0 0) (Fin.tail (σ.symm (Fin.cons i e))) =
              σ.symm (Fin.cons i e) := by
            conv_rhs => rw [← Fin.cons_self_tail (σ.symm (Fin.cons i e))]
            rw [← sub_eq_iff_eq_add'.2 h0]
          beta_reduce
          rw [h, hinv, Fin.tail_cons] }
    have hτ (i : ZMod n) : τ i ∈ triangularPerms n m := fun k x y h => by
      have h1 := hσ k.succ (Fin.cons (i - σ 0 0) x) (Fin.cons (i - σ 0 0) y) fun j hj => by
        induction j using Fin.cases with
        | zero => simp
        | succ j => simpa using h j (Fin.succ_lt_succ_iff.1 hj)
      simp only [Fin.cons_succ] at h1
      exact h1
    refine ⟨⟨fun q => ⟨τ q.toAdd, hτ _⟩, Multiplicative.ofAdd (σ 0 0)⟩, Equiv.ext fun x => ?_⟩
    rw [← Fin.cons_self_tail x, wreathPerm_cons, apply_cons_of_mem hσ]
    congr 1
    change Fin.tail (σ (Fin.cons (σ 0 0 + x 0 - σ 0 0) (Fin.tail x))) = _
    rw [add_sub_cancel_left]

/-- **The inductive description of the triangular permutations**: a permutation of `(ℤ/n)^(m+1)` is
triangular if and only if it is of the form `(i, e) ↦ (a + i, τ_{a+i}(e))` with triangular
permutations `τ_j` of `(ℤ/n)^m`. -/
theorem mem_triangularPerms_succ_iff {σ : Perm (Fin (m + 1) → ZMod n)} :
    σ ∈ triangularPerms n (m + 1) ↔ ∃ (a : ZMod n) (τ : ZMod n → triangularPerms n m),
      ∀ i e, σ (Fin.cons i e) = Fin.cons (a + i) ((τ (a + i) : Perm (Fin m → ZMod n)) e) := by
  rw [← range_wreathPerm]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w.right.toAdd, fun i => w.left (Multiplicative.ofAdd i),
      fun i e => wreathPerm_cons w i e⟩
  · rintro ⟨a, τ, h⟩
    refine ⟨⟨fun q => τ q.toAdd, Multiplicative.ofAdd a⟩, Equiv.ext fun x => ?_⟩
    rw [← Fin.cons_self_tail x, wreathPerm_cons, h]
    rfl

/-- The group of triangular permutations of `(ℤ/n)^(m+1)` is the regular wreath product of the
group of triangular permutations of `(ℤ/n)^m` with `ℤ/n`. -/
def triangularPermsSuccEquiv (n m : ℕ) : triangularPerms n (m + 1) ≃*
    RegularWreathProduct (triangularPerms n m) (Multiplicative (ZMod n)) :=
  ((MonoidHom.ofInjective wreathPerm_injective).trans
    (MulEquiv.subgroupCongr range_wreathPerm)).symm

/-- **The group of triangular permutations of `(ℤ/n)^m` is the `m`-fold iterated regular wreath
product of `ℤ/n`.** -/
def triangularPermsEquiv (n : ℕ) :
    ∀ m, triangularPerms n m ≃* IteratedWreathProduct (Multiplicative (ZMod n)) m
  | 0 =>
    { toFun := fun _ => 1
      invFun := fun _ => 1
      left_inv := fun σ => Subsingleton.elim _ _
      right_inv := fun x => by
        change PUnit at x
        rfl
      map_mul' := fun _ _ => (one_mul _).symm }
  | m + 1 => (triangularPermsSuccEquiv n m).trans
      (RegularWreathProduct.congr (triangularPermsEquiv n m) (MulEquiv.refl _))

theorem card_triangularPerms (n m : ℕ) [NeZero n] :
    Nat.card (triangularPerms n m) = n ^ ∑ i ∈ Finset.range m, n ^ i := by
  have h : Nat.card (Multiplicative (ZMod n)) = n := Nat.card_zmod n
  rw [Nat.card_congr (triangularPermsEquiv n m).toEquiv, IteratedWreathProduct.card, h]

/-- **The group of triangular permutations is a Sylow subgroup** of the group of all permutations of
the set `(ℤ/p)^m`, for a prime `p`. -/
def triangularSylow (p m : ℕ) [hp : Fact p.Prime] : Sylow p (Perm (Fin m → ZMod p)) :=
  Sylow.ofCard (triangularPerms p m) (by
    have h : Nat.card (Fin m → ZMod p) = p ^ m := by simp
    rw [card_triangularPerms, Nat.card_perm, h, ← Nat.multiplicity_eq_factorization hp.out,
      Nat.Prime.multiplicity_factorial_pow hp.out])

@[simp]
theorem coe_triangularSylow (p m : ℕ) [Fact p.Prime] :
    (triangularSylow p m : Subgroup (Perm (Fin m → ZMod p))) = triangularPerms p m := rfl

/-! ### The Weyl group -/

section Weyl

variable (p m : ℕ) [Fact p.Prime]

variable {p m} in
/-- An invertible matrix acts by a triangular permutation if and only if it is lower triangular with
ones on the diagonal. -/
theorem glPerm_mem_triangularPerms {A : GL (Fin m) (ZMod p)} :
    glPerm p (Fin m) A ∈ triangularPerms p m ↔ A ∈ lowerUnitriangular (Fin m) (ZMod p) := by
  constructor
  · intro h
    have key (k j : Fin m) (hkj : k ≤ j) :
        (A : Matrix (Fin m) (Fin m) (ZMod p)) k j = (Pi.single j 1 : Fin m → ZMod p) k := by
      have h1 := h k (Pi.single j 1) 0 fun i hi => by
        rw [Pi.single_eq_of_ne (hi.trans_le hkj).ne, Pi.zero_apply]
      rw [glPerm_apply, glPerm_apply, Matrix.mulVec_zero, Matrix.mulVec_single_one,
        Pi.zero_apply, sub_zero, sub_eq_zero] at h1
      exact h1
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · rw [key i i le_rfl, Pi.single_eq_same]
    · rw [key i j hij.le, Pi.single_eq_of_ne hij.ne]
  · intro hA k x y h
    rw [glPerm_apply, glPerm_apply, sub_eq_sub_iff_sub_eq_sub, ← Pi.sub_apply, ← Matrix.mulVec_sub,
      Matrix.mulVec, dotProduct, Finset.sum_eq_single k]
    · rw [hA.1 k, one_mul, Pi.sub_apply]
    · intro j _ hjk
      rcases hjk.lt_or_gt with hj | hj
      · rw [Pi.sub_apply, h j hj, sub_self, mul_zero]
      · rw [hA.2 k j hj, zero_mul]
    · exact fun h => absurd (Finset.mem_univ k) h

theorem translations_le_range_subtype : translations (Fin m → ZMod p) ≤
    (triangularPerms p m).subtype.range := by
  rw [range_subtype]
  exact translations_le_triangularPerms

/-- **The Weyl group in the Sylow subgroup**: the Weyl group `N_S(T)/T` of the group `T` of
translations of `(ℤ/p)^m` in the Sylow `p`-subgroup `S` of triangular permutations is the group of
lower triangular matrices over `𝔽_p` with ones on the diagonal. For `p = 2` this is Lemma 7.24 of
arXiv:2004.12350. -/
def weylTriangularEquiv :
    ((translations (Fin m → ZMod p)).subgroupOf (triangularPerms p m)).WeylGroup ≃*
      lowerUnitriangular (Fin m) (ZMod p) :=
  (weylEquiv (triangularPerms p m).subtype (translations_le_range_subtype p m)).trans
    (MulEquiv.subgroupCongr (by
      ext A
      rw [mem_comap, range_subtype, glPerm_mem_triangularPerms]))

variable {p m} in
/-- The class of a triangular permutation `σ` in the normalizer corresponds to the matrix of the
linear map `x ↦ σ x - σ 0`. -/
theorem mulVec_weylTriangularEquiv_mk (σ : normalizer
      ((translations (Fin m → ZMod p)).subgroupOf (triangularPerms p m) :
        Set (triangularPerms p m)))
    (x : Fin m → ZMod p) :
    ((weylTriangularEquiv p m (Subgroup.WeylGroup.mk σ) : GL (Fin m) (ZMod p)) :
        Matrix (Fin m) (Fin m) (ZMod p)).mulVec x =
      (σ.1 : Perm (Fin m → ZMod p)) x - (σ.1 : Perm (Fin m → ZMod p)) 0 :=
  mulVec_weylEquiv_mk (triangularPerms p m).subtype (translations_le_range_subtype p m) σ x

end Weyl

end TopComb.InvariantTheory
