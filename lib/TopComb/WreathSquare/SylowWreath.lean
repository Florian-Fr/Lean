module

public import TopComb.WreathSquare.TowerQuotient
public import Mathlib.GroupTheory.RegularWreathProduct
public import Mathlib.GroupTheory.Sylow

@[expose] public section

/-!
# The iterated wreath product as a Sylow 2-subgroup of the symmetric group

Let `𝒮_0 = 1` and `𝒮_{m+1} = (𝒮_m × 𝒮_m) ⋊ ℤ/2` (`WreathTower.IteratedWreath`). A homomorphism
`G → Sym(α)` induces a homomorphism of the wreath product `(G × G) ⋊ ℤ/2` to `Sym(α ⊕ α)`
(`WreathSquare.sumPermHom`): a pair of elements of `G` permutes the two blocks, and the generator of
`ℤ/2` exchanges them. By recursion this gives a homomorphism `ι_m : 𝒮_m → Sym(2^m)`
(`WreathTower.sylowHom`), which is described by formula (13) in Definition 2.1 of
P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück, G. M. Ziegler, *Equivariant cohomology of
configuration spaces mod 2* (2021), arXiv:2004.12350:

* `sylowHom_pair_inl`, `sylowHom_pair_inr`, `sylowHom_swap_inl`, `sylowHom_swap_inr`:
  the formulas for `ι_{m+1}(h₁, h₂)` and `ι_{m+1}(ω)` on the two blocks;
* `sylowHom_injective`, `card_iteratedWreath`: `ι_m` is injective, and `𝒮_m` has `2^(2^m - 1)`
  elements;
* `iteratedWreathSylow`: **the image of `ι_m` is a Sylow 2-subgroup of the symmetric group on `2^m`
  letters.**
-/

noncomputable section

open Equiv

namespace TopComb

namespace WreathSquare

variable {G α : Type} [Group G]

/-- The homomorphism `ℤ/2 → Sym(α ⊕ α)` that sends the generator to the exchange of the blocks. -/
def blockSwapHom (α : Type) : ℤˣ →* Perm (α ⊕ α) where
  toFun u := if u = 1 then 1 else sumComm α α
  map_one' := ite_eq_left rfl
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      ext x <;> simp

theorem blockSwapHom_neg_one : blockSwapHom α (-1) = sumComm α α := rfl

/-- **The action of the wreath product on two blocks.** For a homomorphism `f : G → Sym(α)` this is
the homomorphism `(G × G) ⋊ ℤ/2 → Sym(α ⊕ α)` for which `(h₁, h₂)` acts by `f h₁` on the first block
and by `f h₂` on the second one, and the generator of `ℤ/2` exchanges the blocks. -/
def sumPermHom (f : G →* Perm α) : Wreath G →* Perm (α ⊕ α) :=
  SemidirectProduct.lift ((Perm.sumCongrHom α α).comp (f.prodMap f)) (blockSwapHom α) fun u ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl
    · rw [map_one, map_one, map_one]
      rfl
    · refine MonoidHom.ext fun h ↦ Equiv.ext fun x ↦ ?_
      rcases x with x | x <;> rfl

variable (f : G →* Perm α)

@[simp] theorem sumPermHom_inl (h : G × G) :
    sumPermHom f (SemidirectProduct.inl h) = sumCongr (f h.1) (f h.2) :=
  SemidirectProduct.lift_inl _ _ _ h

@[simp] theorem sumPermHom_inr_neg_one :
    sumPermHom f (SemidirectProduct.inr (-1)) = sumComm α α :=
  SemidirectProduct.lift_inr _ _ _ _

theorem sumPermHom_injective [Nonempty α] (hf : Function.Injective f) :
    Function.Injective (sumPermHom f) := by
  refine (injective_iff_map_eq_one _).mpr ?_
  rintro ⟨h, u⟩ hg
  have h0 : sumPermHom f ⟨h, u⟩ = sumCongr (f h.1) (f h.2) * blockSwapHom α u := rfl
  rw [h0] at hg
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [map_one, mul_one] at hg
    have h1 : (f.prodMap f) h = 1 :=
      Perm.sumCongrHom_injective (hg.trans (map_one (Perm.sumCongrHom α α)).symm)
    have h2 := Prod.mk_inj.mp h1
    exact SemidirectProduct.ext (Prod.ext (hf (h2.1.trans (map_one f).symm))
      (hf (h2.2.trans (map_one f).symm))) rfl
  · obtain ⟨a⟩ := ‹Nonempty α›
    exact absurd (DFunLike.congr_fun hg (.inl a)) Sum.inr_ne_inl

/-- The wreath product `(G × G) ⋊ ℤ/2` has `2 |G|²` elements. -/
theorem card_wreath : Nat.card (Wreath G) = Nat.card G ^ 2 * 2 := by
  rw [Nat.card_congr (SemidirectProduct.equivProd (φ := swapAut G)), Nat.card_prod, Nat.card_prod,
    Nat.card_eq_fintype_card (α := ℤˣ), Fintype.card_units_int, sq]

end WreathSquare

namespace WreathTower

open WreathSquare

instance (m : ℕ) : Finite (IteratedWreath m) := by
  induction m with
  | zero => exact inferInstanceAs (Finite PUnit)
  | succ m ih =>
    exact Finite.of_equiv _ (SemidirectProduct.equivProd (φ := swapAut (IteratedWreath m))).symm

/-- The group `𝒮_m` has `2^(2^m - 1)` elements. -/
theorem card_iteratedWreath (m : ℕ) : Nat.card (IteratedWreath m) = 2 ^ (2 ^ m - 1) := by
  induction m with
  | zero => exact Nat.card_unique (α := PUnit)
  | succ m ih =>
    refine (card_wreath (G := IteratedWreath m)).trans ?_
    have := Nat.one_le_two_pow (n := m)
    rw [ih, ← pow_mul, ← pow_succ, pow_succ 2 m]
    congr 1
    omega

/-- The decomposition of `2^(m+1)` letters into two blocks of `2^m` letters: the letter `i` of the
first block is `i`, and the letter `i` of the second block is `i + 2^m`. -/
def blocks (m : ℕ) : Fin (2 ^ m) ⊕ Fin (2 ^ m) ≃ Fin (2 ^ (m + 1)) :=
  finSumFinEquiv.trans (finCongr (by omega))

theorem val_blocks_inl {m : ℕ} (i : Fin (2 ^ m)) : (blocks m (.inl i) : ℕ) = i := rfl

theorem val_blocks_inr {m : ℕ} (i : Fin (2 ^ m)) : (blocks m (.inr i) : ℕ) = i + 2 ^ m :=
  add_comm _ _

/-- **The embedding `ι_m : 𝒮_m → Sym(2^m)`** of Definition 2.1 of arXiv:2004.12350, by recursion on
`m`. -/
def sylowHom : ∀ m, IteratedWreath m →* Perm (Fin (2 ^ m))
  | 0 => 1
  | m + 1 => (blocks m).permCongrHom.toMonoidHom.comp (sumPermHom (sylowHom m))

/-- The first line of formula (13) of arXiv:2004.12350, on the first block. -/
theorem sylowHom_pair_inl {m : ℕ} (h₁ h₂ : IteratedWreath m) (i : Fin (2 ^ m)) :
    sylowHom (m + 1) (pair h₁ h₂) (blocks m (.inl i)) = blocks m (.inl (sylowHom m h₁ i)) := by
  change blocks m (sumPermHom (sylowHom m) (SemidirectProduct.inl (h₁, h₂))
    ((blocks m).symm (blocks m (.inl i)))) = _
  rw [symm_apply_apply, sumPermHom_inl]
  rfl

/-- The first line of formula (13) of arXiv:2004.12350, on the second block. -/
theorem sylowHom_pair_inr {m : ℕ} (h₁ h₂ : IteratedWreath m) (i : Fin (2 ^ m)) :
    sylowHom (m + 1) (pair h₁ h₂) (blocks m (.inr i)) = blocks m (.inr (sylowHom m h₂ i)) := by
  change blocks m (sumPermHom (sylowHom m) (SemidirectProduct.inl (h₁, h₂))
    ((blocks m).symm (blocks m (.inr i)))) = _
  rw [symm_apply_apply, sumPermHom_inl]
  rfl

/-- The second line of formula (13) of arXiv:2004.12350, on the first block. -/
theorem sylowHom_swap_inl {m : ℕ} (i : Fin (2 ^ m)) :
    sylowHom (m + 1) (swap m) (blocks m (.inl i)) = blocks m (.inr i) := by
  change blocks m (sumPermHom (sylowHom m) (SemidirectProduct.inr (-1))
    ((blocks m).symm (blocks m (.inl i)))) = _
  rw [symm_apply_apply, sumPermHom_inr_neg_one]
  rfl

/-- The second line of formula (13) of arXiv:2004.12350, on the second block. -/
theorem sylowHom_swap_inr {m : ℕ} (i : Fin (2 ^ m)) :
    sylowHom (m + 1) (swap m) (blocks m (.inr i)) = blocks m (.inl i) := by
  change blocks m (sumPermHom (sylowHom m) (SemidirectProduct.inr (-1))
    ((blocks m).symm (blocks m (.inr i)))) = _
  rw [symm_apply_apply, sumPermHom_inr_neg_one]
  rfl

/-- The elements of `𝒮_{m+1}` are the pairs `(h₁, h₂)` and the products `(h₁, h₂) ω`. -/
theorem exists_pair_or_pair_mul_swap {m : ℕ} (g : IteratedWreath (m + 1)) :
    ∃ h₁ h₂ : IteratedWreath m, g = pair h₁ h₂ ∨ g = pair h₁ h₂ * swap m := by
  obtain ⟨⟨h₁, h₂⟩, u⟩ := (g : Wreath (IteratedWreath m))
  have h := (SemidirectProduct.inl_left_mul_inr_right
    (⟨(h₁, h₂), u⟩ : Wreath (IteratedWreath m))).symm
  refine ⟨h₁, h₂, ?_⟩
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact .inl rfl
  · exact .inr h

/-- The homomorphism `ι_m` is injective. -/
theorem sylowHom_injective : ∀ m, Function.Injective (sylowHom m)
  | 0 => Function.injective_of_subsingleton (α := PUnit) _
  | m + 1 => (blocks m).permCongrHom.injective.comp (sumPermHom_injective _ (sylowHom_injective m))

theorem isPGroup_range_sylowHom (m : ℕ) : IsPGroup 2 (sylowHom m).range :=
  IsPGroup.of_card (n := 2 ^ m - 1) (by
    rw [← Nat.card_congr (MonoidHom.ofInjective (sylowHom_injective m)).toEquiv,
      card_iteratedWreath])

/-- The image of `ι_m` has odd index in the symmetric group on `2^m` letters. -/
theorem odd_index_range_sylowHom (m : ℕ) : Odd (sylowHom m).range.index := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  rintro ⟨c, hc⟩
  have h1 := (sylowHom m).range.card_mul_index
  rw [← Nat.card_congr (MonoidHom.ofInjective (sylowHom_injective m)).toEquiv,
    card_iteratedWreath, hc, Nat.card_perm, Nat.card_fin, ← mul_assoc, ← pow_succ] at h1
  have h2 : FiniteMultiplicity 2 (2 ^ m).factorial :=
    Nat.finiteMultiplicity_iff.mpr ⟨by decide, Nat.factorial_pos _⟩
  have h3 := h2.le_multiplicity_of_pow_dvd (Dvd.intro c h1)
  have h5 := Nat.Prime.multiplicity_factorial_pow (n := m) Nat.prime_two
  have h6 : ∑ i ∈ Finset.range m, 2 ^ i = 2 ^ m - 1 := by
    rw [Nat.geomSum_eq (le_refl 2), Nat.div_one]
  omega

/-- **The image of the iterated wreath product `𝒮_m` is a Sylow 2-subgroup of the symmetric group on
`2^m` letters**; see Definition 2.1 of arXiv:2004.12350. -/
def iteratedWreathSylow (m : ℕ) : Sylow 2 (Perm (Fin (2 ^ m))) :=
  (isPGroup_range_sylowHom m).toSylow fun h ↦
    Nat.not_even_iff_odd.mpr (odd_index_range_sylowHom m) (even_iff_two_dvd.mpr h)

@[simp] theorem coe_iteratedWreathSylow (m : ℕ) :
    ((iteratedWreathSylow m : Sylow 2 (Perm (Fin (2 ^ m)))) : Subgroup (Perm (Fin (2 ^ m)))) =
      (sylowHom m).range := rfl

end WreathTower

end TopComb
