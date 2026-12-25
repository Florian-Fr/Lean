module

public import TopComb.InvariantTheory.SylowNormalizer
public import TopComb.WreathPower.PowerClass
public import TopComb.WreathPower.SymmetricGroups

@[expose] public section

/-!
# A class of the Sylow subgroup that the translations and the blocks do not detect

Let `p` be a prime number and let `S_m = triangularPerms p m` be the Sylow `p`-subgroup of the
symmetric group of `(ℤ/p)^m` that consists of the triangular permutations. It contains the
elementary abelian group `E_m` of the translations and the product of `p` copies of `S_{m-1}`, which
permute the blocks of constant first coordinate.

* `WreathPower.exists_character`: for `m ≥ 2` there is a homomorphism `S_m → ℤ/p` with a section
  that is trivial on `E_m`, the sum of all shifts of the last coordinate.
* `WreathPower.exists_ne_zero_triangularPerms`: **for `m ≥ 3` there is a nonzero class of
  `H^{2p+2}(BS_m; 𝔽_p)` whose restrictions to `E_m` and to the product of `p` copies of `S_{m-1}`
  are zero.** So these two subgroups do not detect the cohomology of `S_m`.

For `m ≤ 2` the two subgroups detect the cohomology (`WreathPower.eq_zero_of_coeffRes_cyclic_wreath`
for `m = 2`), and for all `m` the symmetric group itself is detected by the corresponding subgroups
(`WreathPower.eq_zero_of_coeffRes_translations`). The statement concerns Theorem 7.20 (2) of
P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück, G. M. Ziegler, *Equivariant cohomology of
configuration spaces mod 2* (2021), arXiv:2004.12350.
-/

noncomputable section

open Equiv TauCeti
open TopComb.Postnikov (H)
open TopComb.GroupRestriction (coeffRes)
open TopComb.InvariantTheory (translations mem_translations translationHom triangularPerms
  mem_triangularPerms translations_le_triangularPerms triangularPermsSuccEquiv)

namespace TopComb.WreathPower

variable {p : ℕ}

/-! ### Subgroups of the group of triangular permutations -/

section Subgroups

variable (p) (m : ℕ)

/-- **The product of `p` copies of `S_m`** in `S_{m+1}`: the first coordinate is fixed, and a
triangular permutation of the other coordinates that depends on the first coordinate is applied. -/
def triangularBlockHom : (ZMod p → triangularPerms p m) →* triangularPerms p (m + 1) :=
  ((blockHom p m).comp ((triangularPerms p m).subtype.compLeft (ZMod p))).codRestrict _
    fun σ k x y h => by
      change (Fin.cons (x 0) ((σ (x 0)).1 (Fin.tail x)) : Fin (m + 1) → ZMod p) k - x k =
        (Fin.cons (y 0) ((σ (y 0)).1 (Fin.tail y)) : Fin (m + 1) → ZMod p) k - y k
      induction k using Fin.cases with
      | zero => rw [Fin.cons_zero, Fin.cons_zero, sub_self, sub_self]
      | succ k =>
        rw [Fin.cons_succ, Fin.cons_succ, h 0 (Fin.succ_pos k)]
        exact (σ (y 0)).2 k (Fin.tail x) (Fin.tail y) fun i hi => h _ (Fin.succ_lt_succ_iff.2 hi)

theorem triangularBlockHom_coe (σ : ZMod p → triangularPerms p m) :
    (triangularBlockHom p m σ : Perm (Fin (m + 1) → ZMod p)) = blockHom p m fun i => σ i := rfl

variable {p m}

theorem coe_triangularPermsSuccEquiv_symm
    (w : triangularPerms p m ≀ᵣ Multiplicative (ZMod p)) :
    ((triangularPermsSuccEquiv p m).symm w : Perm (Fin (m + 1) → ZMod p)) =
      InvariantTheory.wreathPerm p m w := rfl

/-- The blocks are the base group of the wreath product. -/
theorem triangularBlockHom_eq (σ : ZMod p → triangularPerms p m) :
    triangularBlockHom p m σ =
      (triangularPermsSuccEquiv p m).symm (baseHom _ p fun i => σ i.toAdd) := by
  refine Subtype.ext (Equiv.ext fun x => ?_)
  rw [coe_triangularPermsSuccEquiv_symm, ← Fin.cons_self_tail x, InvariantTheory.wreathPerm_cons,
    triangularBlockHom_coe, blockHom_apply]
  change _ = (Fin.cons (0 + x 0) ((σ (0 + x 0)).1 (Fin.tail x)) : Fin (m + 1) → ZMod p)
  rw [zero_add]
  rfl

/-- The translations as triangular permutations. -/
def translationTriangular (p m : ℕ) : Multiplicative (Fin m → ZMod p) →* triangularPerms p m :=
  (translationHom (Fin m → ZMod p)).codRestrict _ fun e =>
    translations_le_triangularPerms ⟨e, rfl⟩

/-- The translations are the product of the translations of the last coordinates with the
translations of the first coordinate. -/
theorem eq_symm_of_mem_translations {σ : triangularPerms p (m + 1)}
    (hσ : σ.1 ∈ translations (Fin (m + 1) → ZMod p)) :
    σ = (triangularPermsSuccEquiv p m).symm (diagonalWreathHom _ p
      (translationTriangular p m (.ofAdd (Fin.tail (σ.1 0))), .ofAdd (σ.1 0 0))) := by
  refine Subtype.ext (Equiv.ext fun x => ?_)
  rw [coe_triangularPermsSuccEquiv_symm, mem_translations.1 hσ]
  conv_rhs => rw [← Fin.cons_self_tail x, InvariantTheory.wreathPerm_cons]
  refine funext fun i => Fin.cases ?_ (fun i => ?_) i
  · rfl
  · rfl

end Subgroups

/-! ### The character -/

section Character

variable {G : Type} [Group G] [NeZero p]

/-- **The sum of a character** over the factors of the base group of a wreath product. -/
def sumCharacter (a : G →* Multiplicative (ZMod p)) :
    G ≀ᵣ Multiplicative (ZMod p) →* Multiplicative (ZMod p) where
  toFun w := ∏ i, a (w.left i)
  map_one' := Finset.prod_eq_one fun _ _ => a.map_one
  map_mul' v w := by
    change ∏ i, a (v.left i * w.left (v.right⁻¹ * i)) = _
    rw [Finset.prod_congr rfl fun i _ => a.map_mul _ _, Finset.prod_mul_distrib]
    exact congrArg (_ * ·) (Equiv.prod_comp (Equiv.mulLeft v.right⁻¹) fun i => a (w.left i))

theorem sumCharacter_baseHom_single [DecidableEq (Multiplicative (ZMod p))]
    (a : G →* Multiplicative (ZMod p)) (g : G) :
    sumCharacter a (baseHom G p (Pi.mulSingle 1 g)) = a g := by
  change ∏ i, a (Pi.mulSingle (M := fun _ => G) 1 g i) = a g
  rw [Finset.prod_eq_single 1 (fun i _ hi => by rw [Pi.mulSingle_eq_of_ne hi, map_one])
    fun h => absurd (Finset.mem_univ _) h, Pi.mulSingle_eq_same]

theorem sumCharacter_diagonal (a : G →* Multiplicative (ZMod p))
    (x : G × Multiplicative (ZMod p)) : sumCharacter a (diagonalWreathHom G p x) = 1 := by
  change ∏ _i : Multiplicative (ZMod p), a x.1 = 1
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_multiplicative, ZMod.card]
  refine Multiplicative.toAdd.injective ?_
  change p • (a x.1).toAdd = 0
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- **The character of the group of triangular permutations** of `(ℤ/p)^{m+1}`: there is a
homomorphism `a` to `ℤ/p` with a section `s`; it is trivial on the translations if `m ≥ 1`. -/
theorem exists_character (m : ℕ) : ∃ (a : triangularPerms p (m + 1) →* Multiplicative (ZMod p))
    (s : Multiplicative (ZMod p) →* triangularPerms p (m + 1)), (∀ i, a (s i) = i) ∧
      (1 ≤ m → ∀ σ, σ.1 ∈ translations (Fin (m + 1) → ZMod p) → a σ = 1) := by
  classical
  induction m with
  | zero =>
    exact ⟨RegularWreathProduct.rightHom.comp (triangularPermsSuccEquiv p 0).toMonoidHom,
      (triangularPermsSuccEquiv p 0).symm.toMonoidHom.comp RegularWreathProduct.inl,
      fun i => congrArg RegularWreathProduct.right
        ((triangularPermsSuccEquiv p 0).apply_symm_apply _),
      fun h => absurd h (by omega)⟩
  | succ m ih =>
    obtain ⟨a, s, hs, -⟩ := ih
    refine ⟨(sumCharacter a).comp (triangularPermsSuccEquiv p (m + 1)).toMonoidHom,
      (triangularPermsSuccEquiv p (m + 1)).symm.toMonoidHom.comp ((baseHom _ p).comp
        ((MonoidHom.mulSingle (fun _ : Multiplicative (ZMod p) => triangularPerms p (m + 1))
          1).comp s)), fun i => ?_, fun _ σ hσ => ?_⟩
    · refine (congrArg (sumCharacter a) ((triangularPermsSuccEquiv p (m + 1)).apply_symm_apply
        _)).trans ((sumCharacter_baseHom_single a (s i)).trans (hs i))
    · rw [eq_symm_of_mem_translations hσ]
      exact (congrArg (sumCharacter a) ((triangularPermsSuccEquiv p (m + 1)).apply_symm_apply
        _)).trans (sumCharacter_diagonal a _)

end Character

/-! ### The class -/

section Example

variable [hp : Fact p.Prime]

/-- **A class that is not detected by the translations and the blocks.** Let `m ≥ 3`, here `m + 1`
with `m ≥ 2`, and let `S_m` be the Sylow `p`-subgroup of the symmetric group of `(ℤ/p)^m` that
consists of the triangular permutations. There is a nonzero class of `H^{2p+2}(BS_m; 𝔽_p)` whose
restrictions to the elementary abelian group `E_m` of the translations and to the product of `p`
copies of `S_{m-1}` are zero. -/
theorem exists_ne_zero_triangularPerms {m : ℕ} (hm : 2 ≤ m) :
    ∃ x : H (classifyingSpace (triangularPerms p (m + 1))) (ModuleCat.of (ZMod p) (ZMod p))
        (2 * p + 2),
      x ≠ 0 ∧ coeffRes _ (Subgroup.inclusion
        (translations_le_triangularPerms (n := p) (m := m + 1))) _ x = 0 ∧
          coeffRes _ (triangularBlockHom p m) _ x = 0 := by
  obtain ⟨m, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
  obtain ⟨a, s, hs, ha⟩ := exists_character (p := p) m
  obtain ⟨x, h₀, h₁, h₂⟩ := exists_ne_zero_of_character a s hs
  let E := triangularPermsSuccEquiv p (m + 1)
  have hE : ∀ (n : ℕ) (y : groupCohomology (Rep.trivial (ZMod p) _ (ZMod p)) n),
      trivialRes (ZMod p) E.symm.toMonoidHom n (trivialRes (ZMod p) E.toMonoidHom n y) = y := by
    intro n y
    rw [← trivialRes_comp, show E.toMonoidHom.comp E.symm.toMonoidHom = .id _ from
      MonoidHom.ext E.apply_symm_apply]
    exact CategoryTheory.ConcreteCategory.congr_hom (groupCohomology.map_id (n := n)) y
  refine ⟨(coeffEquiv (ZMod p) _ _).symm (trivialRes (ZMod p) E.toMonoidHom _ x), ?_, ?_, ?_⟩
  · rw [Ne, LinearEquiv.map_eq_zero_iff]
    intro h
    exact h₀ (by rw [← hE _ x, h, map_zero])
  · rw [coeffRes_eq_zero_iff, LinearEquiv.apply_symm_apply, ← trivialRes_comp]
    let θ : translations (Fin (m + 1 + 1) → ZMod p) →*
        Multiplicative (Fin (m + 1) → ZMod p) × Multiplicative (ZMod p) :=
      { toFun := fun σ => (.ofAdd (Fin.tail (σ.1 0)), .ofAdd (σ.1 0 0))
        map_one' := rfl
        map_mul' := fun σ τ => by
          have h : (σ * τ).1 0 = σ.1 0 + τ.1 0 := mem_translations.1 σ.2 (τ.1 0)
          rw [h]
          rfl }
    have e : E.toMonoidHom.comp (Subgroup.inclusion translations_le_triangularPerms) =
        ((diagonalWreathHom _ p).comp ((translationTriangular p (m + 1)).prodMap (.id _))).comp
          θ := MonoidHom.ext fun σ => by
      change E (Subgroup.inclusion translations_le_triangularPerms σ) = _
      rw [eq_symm_of_mem_translations
        (σ := Subgroup.inclusion translations_le_triangularPerms σ) σ.2]
      exact E.apply_symm_apply _
    rw [e, trivialRes_comp, h₂ (translationTriangular p (m + 1))
      fun e => ha (by omega) _ ⟨e, rfl⟩, map_zero]
  · rw [coeffRes_eq_zero_iff, LinearEquiv.apply_symm_apply, ← trivialRes_comp]
    have e : E.toMonoidHom.comp (triangularBlockHom p (m + 1)) = (baseHom _ p).comp
        { toFun := fun σ i => σ i.toAdd
          map_one' := rfl
          map_mul' := fun _ _ => rfl } := MonoidHom.ext fun σ => by
      change E (triangularBlockHom p (m + 1) σ) = _
      rw [triangularBlockHom_eq]
      exact E.apply_symm_apply _
    rw [e, trivialRes_comp, h₁, map_zero]

end Example

end TopComb.WreathPower
