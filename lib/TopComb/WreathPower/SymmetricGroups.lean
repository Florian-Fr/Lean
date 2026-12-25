module

public import TopComb.WreathPower.ElementaryAbelian
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Algebra.CharP.CharAndCard

@[expose] public section

/-!
# Detection for the symmetric groups

Let `p` be a prime number.

* `WreathPower.eq_zero_of_coeffRes_elementary`: **a class of `Hⁿ(B𝔖(α); 𝔽_p)`, for a finite set
  `α`, is zero if its restrictions to all elementary abelian `p`-subgroups of the symmetric group
  are zero.** This is Theorem 7.21 of arXiv:2004.12350.
* `WreathPower.eq_zero_of_coeffRes_translations`: **a class of `Hⁿ(B𝔖_{p^m}; 𝔽_p)`, `m ≥ 1`, is
  zero if its restrictions to the group `E_m` of the translations of `(ℤ/p)^m` and to the product
  of `p` copies of `𝔖_{p^{m-1}}` are zero.** This is Theorem 7.20 (1) of arXiv:2004.12350.
* `WreathPower.detectedByElementary_sylow_perm`: the Sylow `p`-subgroups of `𝔖_{p^m}` are detected
  by their elementary abelian `p`-subgroups.
* `WreathPower.eq_zero_of_coeffRes_cyclic_wreath`: the case `m = 2` of Theorem 7.20 (2), for the
  Sylow subgroup `ℤ/p ≀ ℤ/p` of `𝔖_{p²}`.

The reference is P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück, G. M. Ziegler, *Equivariant
cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350.
-/

noncomputable section

open Equiv TauCeti
open TopComb.Postnikov (H)
open TopComb.GroupRestriction (coeffRes)
open TopComb.InvariantTheory (translations mem_translations)

namespace TopComb.WreathPower

variable {p : ℕ}

/-! ### The wreath product in the symmetric group -/

section Permutations

variable (p) (m : ℕ)

/-- The points of `(ℤ/p)^{m+1}` as pairs of a point of `(ℤ/p)^m` and the first coordinate. -/
def consLetters : (Fin m → ZMod p) × Multiplicative (ZMod p) ≃ (Fin (m + 1) → ZMod p) where
  toFun x := Fin.cons x.2.toAdd x.1
  invFun x := (Fin.tail x, .ofAdd (x 0))
  left_inv _ := rfl
  right_inv x := Fin.cons_self_tail x

/-- **The wreath product** `𝔖_{p^m} ≀ ℤ/p` in `𝔖_{p^{m+1}}`. -/
def wreathPerm : Perm (Fin m → ZMod p) ≀ᵣ Multiplicative (ZMod p) →*
    Perm (Fin (m + 1) → ZMod p) :=
  (consLetters p m).permCongrHom.toMonoidHom.comp
    (RegularWreathProduct.toPerm (Perm (Fin m → ZMod p)) (Multiplicative (ZMod p))
      (Fin m → ZMod p))

/-- **The product of `p` copies of `𝔖_{p^m}`** in `𝔖_{p^{m+1}}`: the first coordinate is fixed, and
a permutation of the other coordinates that depends on the first coordinate is applied. -/
def blockHom : (ZMod p → Perm (Fin m → ZMod p)) →* Perm (Fin (m + 1) → ZMod p) where
  toFun σ :=
    { toFun := fun x => Fin.cons (x 0) (σ (x 0) (Fin.tail x))
      invFun := fun x => Fin.cons (x 0) ((σ (x 0)).symm (Fin.tail x))
      left_inv := fun x => by
        change (Fin.cons (x 0) ((σ (x 0)).symm (σ (x 0) (Fin.tail x))) : Fin (m + 1) → ZMod p) = x
        rw [Equiv.symm_apply_apply, Fin.cons_self_tail]
      right_inv := fun x => by
        change (Fin.cons (x 0) (σ (x 0) ((σ (x 0)).symm (Fin.tail x))) : Fin (m + 1) → ZMod p) = x
        rw [Equiv.apply_symm_apply, Fin.cons_self_tail] }
  map_one' := Equiv.ext fun x => Fin.cons_self_tail x
  map_mul' _ _ := rfl

/-- The product of `𝔖_{p^m}` with the translations of the first coordinate. -/
def diagonalPerm : Perm (Fin m → ZMod p) × Multiplicative (ZMod p) →*
    Perm (Fin (m + 1) → ZMod p) := (wreathPerm p m).comp (diagonalWreathHom _ p)

variable {p m}

theorem diagonalPerm_apply (x : Perm (Fin m → ZMod p) × Multiplicative (ZMod p))
    (y : Fin (m + 1) → ZMod p) :
    diagonalPerm p m x y = Fin.cons (x.2.toAdd + y 0) (x.1 (Fin.tail y)) := rfl

theorem blockHom_apply (σ : ZMod p → Perm (Fin m → ZMod p)) (y : Fin (m + 1) → ZMod p) :
    blockHom p m σ y = Fin.cons (y 0) (σ (y 0) (Fin.tail y)) := rfl

theorem wreathPerm_comp_baseHom : (wreathPerm p m).comp (baseHom _ p) =
    (blockHom p m).comp
      { toFun := fun σ i => σ (.ofAdd i)
        map_one' := rfl
        map_mul' := fun _ _ => rfl } := by
  refine MonoidHom.ext fun σ => Equiv.ext fun y => ?_
  change (Fin.cons (0 + y 0) (σ (1 * .ofAdd (y 0)) (Fin.tail y)) : Fin (m + 1) → ZMod p) =
    Fin.cons (y 0) (σ (.ofAdd (y 0)) (Fin.tail y))
  rw [zero_add, one_mul]

theorem wreathPerm_injective : Function.Injective (wreathPerm p m) :=
  (consLetters p m).permCongrHom.injective.comp (RegularWreathProduct.toPermInj _ _ _)

theorem blockHom_injective : Function.Injective (blockHom p m) := by
  intro σ τ h
  refine funext fun i => Equiv.ext fun x => ?_
  have := congrArg Fin.tail (Equiv.congr_fun h (Fin.cons i x))
  exact this

end Permutations

/-! ### Orders and indices -/

section Index

variable [hp : Fact p.Prime]

theorem factorization_factorial_prime_pow (m : ℕ) :
    (p - 1) * (p ^ m).factorial.factorization p + 1 = p ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Nat.factorization_factorial_mul hp.out, mul_add, add_right_comm, ih,
      ← one_add_mul, Nat.add_sub_cancel' hp.out.one_le]

/-- **The index of the wreath product** `𝔖_{p^m} ≀ ℤ/p` in `𝔖_{p^{m+1}}` is prime to `p`. -/
theorem not_dvd_index_wreathPerm (m : ℕ) : ¬ p ∣ (wreathPerm p m).range.index := by
  have h := (wreathPerm p m).range.index_mul_card
  rw [← Nat.card_congr (MonoidHom.ofInjective (wreathPerm_injective (p := p) (m := m))).toEquiv,
    RegularWreathProduct.card, Nat.card_perm, Nat.card_perm, Nat.card_fun, Nat.card_fun,
    Nat.card_fin, Nat.card_fin, Nat.card_zmod, show Nat.card (Multiplicative (ZMod p)) = p from
      Nat.card_zmod p] at h
  have h₀ : (wreathPerm p m).range.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have h₁ : (p ^ m).factorial ^ p ≠ 0 := pow_ne_zero _ (Nat.factorial_ne_zero _)
  have h₂ := congrArg (fun N => N.factorization p) h
  rw [Nat.factorization_mul h₀ (mul_ne_zero h₁ hp.out.ne_zero), Nat.factorization_mul h₁
    hp.out.ne_zero, Nat.factorization_pow, pow_succ', Nat.factorization_factorial_mul hp.out] at h₂
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hp.out.factorization_self] at h₂
  have h₃ := factorization_factorial_prime_pow (p := p) m
  have h₄ : p * (p ^ m).factorial.factorization p =
      (p - 1) * (p ^ m).factorial.factorization p + (p ^ m).factorial.factorization p := by
    rw [← add_one_mul, Nat.sub_add_cancel hp.out.one_le]
  intro hd
  have := (hp.out.dvd_iff_one_le_factorization h₀).1 hd
  omega

/-- The binomial coefficient `n` over `pᵗ` is prime to `p` for `pᵗ ≤ n < pᵗ⁺¹`. -/
theorem not_dvd_choose_prime_pow (t : ℕ) : ∀ {n : ℕ}, p ^ t ≤ n → n < p ^ (t + 1) →
    ¬ p ∣ n.choose (p ^ t) := by
  induction t with
  | zero =>
    intro n h₁ h₂ h
    rw [pow_zero, Nat.choose_one_right] at h
    rw [pow_zero] at h₁
    rw [zero_add, pow_one] at h₂
    exact absurd (Nat.le_of_dvd h₁ h) (by omega)
  | succ t ih =>
    intro n h₁ h₂ h
    have hpos := hp.out.pos
    have h₃ := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := p ^ (t + 1))
      (p := p)
    rw [pow_succ', Nat.mul_mod_right, Nat.mul_div_cancel_left _ hpos, Nat.choose_zero_right,
      one_mul] at h₃
    rw [pow_succ'] at h
    refine ih ((Nat.le_div_iff_mul_le hpos).2 (by rwa [← pow_succ]))
      ((Nat.div_lt_iff_lt_mul hpos).2 (by rwa [← pow_succ])) ((h₃.dvd_iff dvd_rfl).1 h)

/-- The index of `𝔖(α) × 𝔖(β)` in `𝔖(α ⊕ β)` is a binomial coefficient. -/
theorem index_range_sumCongrHom (α β : Type) [Finite α] [Finite β] :
    (Perm.sumCongrHom α β).range.index =
      (Nat.card α + Nat.card β).choose (Nat.card α) := by
  have h := (Perm.sumCongrHom α β).range.index_mul_card
  rw [← Nat.card_congr (MonoidHom.ofInjective Perm.sumCongrHom_injective).toEquiv, Nat.card_prod,
    Nat.card_perm, Nat.card_perm, Nat.card_perm, Nat.card_sum,
    ← Nat.add_choose_mul_factorial_mul_factorial, mul_assoc] at h
  rw [Nat.choose_symm_add]
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) h

end Index

/-! ### Elementary abelian subgroups -/

section Quillen

variable [hp : Fact p.Prime] {F : Type} [Field F] [CharP F p]

theorem detectedByElementary_perm_prime_pow (m : ℕ) :
    DetectedByElementary F p (Perm (Fin m → ZMod p)) := by
  induction m with
  | zero => exact detectedByElementary_of_subsingleton
  | succ m ih =>
    exact ih.wreath.of_index_ne_zero wreathPerm_injective fun h =>
      not_dvd_index_wreathPerm m ((CharP.cast_eq_zero_iff F p _).1 h)

/-- **The iterated wreath product** `ℤ/p ≀ ⋯ ≀ ℤ/p`, which is the Sylow subgroup of `𝔖_{p^m}`, is
detected by its elementary abelian `p`-subgroups. -/
theorem detectedByElementary_iteratedWreathProduct (m : ℕ) :
    DetectedByElementary F p (IteratedWreathProduct (Multiplicative (ZMod p)) m) := by
  induction m with
  | zero => exact detectedByElementary_of_subsingleton (G := PUnit)
  | succ m ih => exact ih.wreath

/-- The Sylow `p`-subgroups of the symmetric group on `p^m` letters are detected by their elementary
abelian `p`-subgroups. -/
theorem detectedByElementary_sylow_perm {α : Type} [Finite α] {m : ℕ} (hα : Nat.card α = p ^ m)
    (P : Sylow p (Perm α)) : DetectedByElementary F p P :=
  (detectedByElementary_iteratedWreathProduct m).of_mulEquiv
    (P.mulEquivIteratedWreathProduct p m α hα (Multiplicative (ZMod p)) (Nat.card_zmod p)).symm

/-- **The cohomology of the symmetric groups** is detected by the elementary abelian
`p`-subgroups. -/
theorem detectedByElementary_perm (α : Type) [Finite α] : DetectedByElementary F p (Perm α) := by
  have key : ∀ (n : ℕ) (α : Type) [Finite α], Nat.card α = n →
      DetectedByElementary F p (Perm α) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro α _ hα
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have := (Nat.card_eq_zero.1 hα).resolve_right (not_infinite_iff_finite.2 ‹_›)
        exact detectedByElementary_of_subsingleton
      have h₁ : p ^ Nat.log p n ≤ n := Nat.pow_log_le_self p hn.ne'
      have h₂ : n < p ^ (Nat.log p n + 1) := Nat.lt_pow_succ_log_self hp.out.one_lt n
      rcases h₁.eq_or_lt with h | h
      · have e : (Fin (Nat.log p n) → ZMod p) ≃ α :=
          (Finite.equivFinOfCardEq (by rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin, h])).trans
            (Finite.equivFinOfCardEq hα).symm
        exact (detectedByElementary_perm_prime_pow _).of_mulEquiv e.permCongrHom
      · have hpos : 0 < p ^ Nat.log p n := pow_pos hp.out.pos _
        have e : Fin (p ^ Nat.log p n) ⊕ Fin (n - p ^ Nat.log p n) ≃ α :=
          (Finite.equivFinOfCardEq (by
            rw [Nat.card_sum, Nat.card_fin, Nat.card_fin, Nat.add_sub_cancel' h₁])).trans
            (Finite.equivFinOfCardEq hα).symm
        have h₃ := (ih _ h (Fin (p ^ Nat.log p n)) (Nat.card_fin _)).prod
          (ih _ (by omega) (Fin (n - p ^ Nat.log p n)) (Nat.card_fin _))
        refine (h₃.of_index_ne_zero Perm.sumCongrHom_injective fun h₄ => ?_).of_mulEquiv
          e.permCongrHom
        rw [index_range_sumCongrHom, Nat.card_fin, Nat.card_fin, Nat.add_sub_cancel' h₁] at h₄
        exact not_dvd_choose_prime_pow _ h₁ h₂ ((CharP.cast_eq_zero_iff F p _).1 h₄)
  exact key _ α rfl

/-- **Detection by elementary abelian subgroups.** Let `α` be a finite set. A class of
`Hⁿ(B𝔖(α); 𝔽_p)` is zero if its restrictions to all elementary abelian `p`-subgroups are zero. This
is Theorem 7.21 of arXiv:2004.12350, a theorem of Quillen. -/
theorem eq_zero_of_coeffRes_elementary {α : Type} [Finite α] {n : ℕ}
    {x : H (classifyingSpace (Perm α)) (ModuleCat.of (ZMod p) (ZMod p)) n}
    (hx : ∀ A : Subgroup (Perm α), (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) → (∀ a ∈ A, a ^ p = 1) →
      coeffRes _ A.subtype n x = 0) : x = 0 :=
  (detectedByElementary_perm (F := ZMod p) (p := p) α).eq_zero_of_coeffRes
    fun A => hx A.1 A.2.1 A.2.2

end Quillen

/-! ### The translations and the blocks -/

section Translations

variable [hp : Fact p.Prime] {F : Type} [Field F] [CharP F p]

/-- The exchange of the first two coordinates. -/
def swapCoordinates (p m : ℕ) : Perm (Fin (m + 2) → ZMod p) :=
  (Equiv.swap (0 : Fin (m + 2)) 1).arrowCongr (Equiv.refl (ZMod p))

omit hp in
/-- The product of the blocks with the translations of the first coordinate is conjugate to a
subgroup of the product of the larger blocks. -/
theorem diagonalPerm_blockHom {m : ℕ} (σ : ZMod p → Perm (Fin m → ZMod p))
    (c : Multiplicative (ZMod p)) :
    diagonalPerm p (m + 1) (blockHom p m σ, c) = swapCoordinates p m *
      blockHom p (m + 1) (fun i => diagonalPerm p m (σ i, c)) * (swapCoordinates p m)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  refine Equiv.ext fun x => ?_
  have hs : ∀ y : Fin (m + 2) → ZMod p, swapCoordinates p m y =
      Fin.cons (y 1) (Fin.cons (y 0) (Fin.tail (Fin.tail y))) := by
    intro y
    funext i
    change y ((Equiv.swap (0 : Fin (m + 2)) 1).symm i) = _
    rw [Equiv.symm_swap]
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
    · rw [Equiv.swap_apply_left]
      rfl
    · change y (Equiv.swap 0 1 1) = _
      rw [Equiv.swap_apply_right]
      rfl
    · rw [Equiv.swap_apply_of_ne_of_ne (b := 1) (Fin.succ_ne_zero _) fun h =>
        Fin.succ_ne_zero i (Fin.succ_injective _ h)]
      rfl
  change diagonalPerm p (m + 1) (blockHom p m σ, c) (swapCoordinates p m x) =
    swapCoordinates p m (blockHom p (m + 1) (fun i => diagonalPerm p m (σ i, c)) x)
  rw [hs, hs]
  rfl

/-- The product of the translations with the translations of the first coordinate. -/
theorem diagonalPerm_mem_translations {m : ℕ} {σ : Perm (Fin m → ZMod p)}
    (hσ : σ ∈ translations (Fin m → ZMod p)) (c : Multiplicative (ZMod p)) :
    diagonalPerm p m (σ, c) ∈ translations (Fin (m + 1) → ZMod p) := by
  refine mem_translations.2 fun x => funext fun i => ?_
  rw [Pi.add_apply, diagonalPerm_apply, diagonalPerm_apply]
  refine Fin.cases ?_ (fun i => ?_) i
  · change c.toAdd + x 0 = c.toAdd + 0 + x 0
    rw [add_zero]
  · exact congrFun (mem_translations.1 hσ (Fin.tail x)) i

/-- **Detection by the translations and the blocks**, for the group cohomology. -/
theorem eq_zero_of_trivialRes_translations (m : ℕ) : ∀ {n : ℕ}
    {x : groupCohomology (Rep.trivial F (Perm (Fin (m + 1) → ZMod p)) F) n},
    trivialRes F (translations (Fin (m + 1) → ZMod p)).subtype n x = 0 →
      trivialRes F (blockHom p m) n x = 0 → x = 0 := by
  -- the reduction to the product with the cyclic group
  have red : ∀ (m : ℕ) {n : ℕ}
      {x : groupCohomology (Rep.trivial F (Perm (Fin (m + 1) → ZMod p)) F) n},
      trivialRes F (blockHom p m) n x = 0 → trivialRes F (diagonalPerm p m) n x = 0 → x = 0 := by
    intro m n x h₁ h₂
    refine eq_zero_of_trivialRes_of_index wreathPerm_injective (fun h =>
      not_dvd_index_wreathPerm m ((CharP.cast_eq_zero_iff F p _).1 h))
      (eq_zero_of_trivialRes_wreath ?_ ?_)
    · rw [← trivialRes_comp, wreathPerm_comp_baseHom, trivialRes_comp, h₁, map_zero]
    · rw [← trivialRes_comp]
      exact h₂
  induction m with
  | zero =>
    intro n x h₁ h₂
    refine red 0 h₂ (trivialRes_eq_zero_of_mem _ (fun g => ?_) h₁)
    refine diagonalPerm_mem_translations (σ := g.1) (mem_translations.2 fun x => ?_) g.2
    exact Subsingleton.elim _ _
  | succ m ih =>
    intro n x h₁ h₂
    refine red (m + 1) h₂ ?_
    have hD : Detects F fun S : {S : Subgroup (Perm (Fin (m + 1) → ZMod p)) //
        S = translations (Fin (m + 1) → ZMod p) ∨ S = (blockHom p m).range} => S.1.subtype :=
      fun n y hy => ih (hy ⟨_, .inl rfl⟩)
        (trivialRes_eq_zero_of_mem (blockHom p m).range (fun σ => ⟨σ, rfl⟩) (hy ⟨_, .inr rfl⟩))
    refine hD.prod (Multiplicative (ZMod p)) n _ ?_
    rintro ⟨S, rfl | rfl⟩
    · rw [← trivialRes_comp]
      exact trivialRes_eq_zero_of_mem (φ := (diagonalPerm p (m + 1)).comp
        ((Subgroup.subtype _).prodMap (.id _))) _
        (fun g => diagonalPerm_mem_translations g.1.2 g.2) h₁
    · rw [← trivialRes_comp]
      have h₃ := trivialRes_range_subtype_eq_zero blockHom_injective h₂
      let ψ : (blockHom p m).range × Multiplicative (ZMod p) →* Perm (Fin (m + 2) → ZMod p) :=
        (MulAut.conj (swapCoordinates p m)⁻¹).toMonoidHom.comp ((diagonalPerm p (m + 1)).comp
          ((Subgroup.subtype _).prodMap (.id _)))
      refine trivialRes_eq_zero_of_conj (φ := ψ) (swapCoordinates p m) (fun g => ?_)
        (trivialRes_eq_zero_of_mem _ (fun g => ?_) h₃)
      · change _ = swapCoordinates p m * ((swapCoordinates p m)⁻¹ * _ * (swapCoordinates p m)⁻¹⁻¹) *
          (swapCoordinates p m)⁻¹
        group
      · obtain ⟨⟨_, σ, rfl⟩, c⟩ := g
        refine ⟨fun i => diagonalPerm p m (σ i, c), ?_⟩
        change _ = (swapCoordinates p m)⁻¹ * diagonalPerm p (m + 1) (blockHom p m σ, c) *
          (swapCoordinates p m)⁻¹⁻¹
        rw [diagonalPerm_blockHom]
        group

/-- **Detection by the translations and the blocks.** Let `m ≥ 1`, here `m + 1`. A class of
`Hⁿ(B𝔖_{p^{m+1}}; 𝔽_p)`, for the symmetric group of the set `(ℤ/p)^{m+1}`, is zero if its
restrictions to the elementary abelian group of the translations and to the product of `p` copies of
`𝔖_{p^m}` are zero. This is Theorem 7.20 (1) of arXiv:2004.12350. -/
theorem eq_zero_of_coeffRes_translations {m n : ℕ}
    {x : H (classifyingSpace (Perm (Fin (m + 1) → ZMod p))) (ModuleCat.of (ZMod p) (ZMod p)) n}
    (h₁ : coeffRes _ (translations (Fin (m + 1) → ZMod p)).subtype n x = 0)
    (h₂ : coeffRes _ (blockHom p m) n x = 0) : x = 0 :=
  (coeffEquiv (ZMod p) _ n).map_eq_zero_iff.1
    (eq_zero_of_trivialRes_translations m ((coeffRes_eq_zero_iff _ n x).1 h₁)
      ((coeffRes_eq_zero_iff _ n x).1 h₂))

/-- **The Sylow subgroup of `𝔖_{p²}`**: a class of `Hⁿ(B(ℤ/p ≀ ℤ/p); 𝔽_p)` is zero if its
restrictions to the base group `(ℤ/p)^p` and to the elementary abelian group `ℤ/p × ℤ/p` of the
translations of `(ℤ/p)²` are zero. This is the case `m = 2` of Theorem 7.20 (2) of
arXiv:2004.12350. -/
theorem eq_zero_of_coeffRes_cyclic_wreath {n : ℕ}
    {x : H (classifyingSpace (Multiplicative (ZMod p) ≀ᵣ Multiplicative (ZMod p)))
      (ModuleCat.of (ZMod p) (ZMod p)) n}
    (h₁ : coeffRes _ (diagonalWreathHom (Multiplicative (ZMod p)) p) n x = 0)
    (h₂ : coeffRes _ (baseHom (Multiplicative (ZMod p)) p) n x = 0) : x = 0 :=
  eq_zero_of_coeffRes_wreath h₂ h₁

end Translations

end TopComb.WreathPower
