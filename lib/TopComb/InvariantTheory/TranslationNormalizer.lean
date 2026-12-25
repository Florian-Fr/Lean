module

public import PaperLib.RepresentationTheory.BurnsideRing.OrbitType
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.GroupTheory.QuotientGroup.Basic

@[expose] public section

/-!
# The normalizer of the group of translations

Let `E` be an abelian group with `n E = 0`. The translations of `E` form a subgroup
`translations E` of the group of permutations of `E`; for `E = (ℤ/2)^m` it is the regular
elementary abelian subgroup of the symmetric group on `2^m` letters.

* `apply_add_of_mem_normalizer`: a permutation `σ` in the normalizer is affine,
  `σ (x + y) = σ x - σ 0 + σ y`; its linear part is `linearPart σ : x ↦ σ x - σ 0`, and
  conjugation by `σ` sends the translation by `e` to the translation by `linearPart σ e`
  (`conj_addLeft`).
* `weylEquiv`: let `G` be a group that acts on `E = (ℤ/n)^ι` by a homomorphism `φ` to the
  permutations whose image contains the translations, and let `H` be the preimage of the group of
  translations. The Weyl group `N_G(H)/H` is isomorphic, by the linear part, to the group of
  those matrices in `GL ι (ℤ/n)` that act on `E` as elements of the image of `φ`.
* `weylPermEquiv`: the Weyl group of the group of translations in the group of all permutations of
  `(ℤ/n)^ι` is `GL ι (ℤ/n)`. For `n = 2` this is Lemma 7.25 of P. V. M. Blagojević, F. R. Cohen,
  M. C. Crabb, W. Lück and G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2*,
  arXiv:2004.12350; see also A. Adem and R. J. Milgram, *Cohomology of finite groups*, Example
  III.2.7.
-/

noncomputable section

open Equiv Subgroup

namespace TopComb.InvariantTheory

private theorem inv_apply {α : Type*} (σ : Perm α) (x : α) : σ⁻¹ (σ x) = x :=
  σ.symm_apply_apply x

private theorem apply_inv {α : Type*} (σ : Perm α) (x : α) : σ (σ⁻¹ x) = x :=
  σ.apply_symm_apply x

/-! ### Translations -/

section Translations

variable (E : Type*) [AddCommGroup E]

/-- The homomorphism that sends `e` to the translation by `e`. -/
def translationHom : Multiplicative E →* Perm E where
  toFun e := Equiv.addLeft e.toAdd
  map_one' := by ext x; simp
  map_mul' a b := by ext x; simp

/-- **The group of translations** of an abelian group `E`, a subgroup of the group of permutations
of `E`. -/
def translations : Subgroup (Perm E) := (translationHom E).range

variable {E}

theorem addLeft_mem_translations (e : E) : Equiv.addLeft e ∈ translations E :=
  ⟨Multiplicative.ofAdd e, rfl⟩

theorem mem_translations {σ : Perm E} : σ ∈ translations E ↔ ∀ x, σ x = σ 0 + x := by
  constructor
  · rintro ⟨e, rfl⟩ x
    simp [translationHom]
  · exact fun h => ⟨Multiplicative.ofAdd (σ 0), Equiv.ext fun x => (h x).symm⟩

/-- A permutation that normalizes the group of translations is affine. -/
theorem apply_add_of_mem_normalizer {σ : Perm E}
    (hσ : σ ∈ normalizer (translations E : Set (Perm E))) (x y : E) :
    σ (x + y) = σ x - σ 0 + σ y := by
  have h := mem_translations.1 ((mem_normalizer_iff.1 hσ _).1 (addLeft_mem_translations x))
  have h1 (z : E) := h (σ z)
  simp only [Perm.mul_apply, inv_apply, Equiv.coe_addLeft] at h1
  have h0 := h1 0
  rw [add_zero] at h0
  rw [h1 y, h0]
  abel

/-- The group of translations is its own centralizer. -/
theorem centralizer_translations :
    centralizer (translations E : Set (Perm E)) = translations E := by
  ext σ
  rw [mem_centralizer_iff, mem_translations]
  constructor
  · intro h x
    have := DFunLike.congr_fun (h _ (addLeft_mem_translations x)) 0
    simp only [Perm.mul_apply, Equiv.coe_addLeft, add_zero] at this
    rw [← this, add_comm]
  · rintro h _ ⟨e, rfl⟩
    ext x
    simp only [translationHom, MonoidHom.coe_mk, OneHom.coe_mk, Perm.mul_apply, Equiv.coe_addLeft]
    rw [h x, h (e.toAdd + x)]
    abel

variable (n : ℕ) [Module (ZMod n) E]

/-- The linear part `x ↦ σ x - σ 0` of a permutation that normalizes the group of
translations. -/
def linearPart : normalizer (translations E : Set (Perm E)) →* (E ≃ₗ[ZMod n] E) where
  toFun σ :=
    { AddMonoidHom.toZModLinearMap n
        (AddMonoidHom.mk' (fun x => σ.1 x - σ.1 0) fun x y => by
          rw [apply_add_of_mem_normalizer σ.2]
          abel) with
      invFun := fun x => σ.1⁻¹ x - σ.1⁻¹ 0
      left_inv := fun x => by
        have h := apply_add_of_mem_normalizer (inv_mem σ.2) (σ.1 x - σ.1 0) (σ.1 0)
        rw [sub_add_cancel, inv_apply, inv_apply, add_zero] at h
        exact h.symm
      right_inv := fun x => by
        have h := apply_add_of_mem_normalizer σ.2 (σ.1⁻¹ x - σ.1⁻¹ 0) (σ.1⁻¹ 0)
        rw [sub_add_cancel, apply_inv, apply_inv, add_zero] at h
        exact h.symm }
  map_one' := by
    ext x
    change x - 0 = x
    rw [sub_zero]
  map_mul' σ τ := by
    ext x
    change σ.1 (τ.1 x) - σ.1 (τ.1 0) = σ.1 (τ.1 x - τ.1 0) - σ.1 0
    have h := apply_add_of_mem_normalizer σ.2 (τ.1 x - τ.1 0) (τ.1 0)
    rw [sub_add_cancel] at h
    rw [h]
    abel

@[simp]
theorem linearPart_apply (σ : normalizer (translations E : Set (Perm E))) (x : E) :
    linearPart n σ x = σ.1 x - σ.1 0 := rfl

/-- Conjugation by an element of the normalizer sends the translation by `e` to the translation by
the image of `e` under the linear part. -/
theorem conj_addLeft (σ : normalizer (translations E : Set (Perm E))) (e : E) :
    σ.1 * Equiv.addLeft e * σ.1⁻¹ = Equiv.addLeft (linearPart n σ e) := by
  ext x
  simp only [Perm.mul_apply, Equiv.coe_addLeft, linearPart_apply]
  rw [apply_add_of_mem_normalizer σ.2, apply_inv]

theorem ker_linearPart :
    (linearPart (E := E) n).ker =
      (translations E).subgroupOf (normalizer (translations E : Set (Perm E))) := by
  ext σ
  rw [MonoidHom.mem_ker, mem_subgroupOf, mem_translations]
  constructor
  · intro h x
    have := LinearEquiv.congr_fun h x
    rw [linearPart_apply, FunLike.coe_one_eq_id, id, sub_eq_iff_eq_add] at this
    rw [this, add_comm]
  · intro h
    ext x
    rw [linearPart_apply, h x]
    simp

variable (E) in
/-- The linear automorphisms of `E` as permutations. -/
def linearPerm : (E ≃ₗ[ZMod n] E) →* Perm E where
  toFun A := A.toEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem linearPerm_apply (A : E ≃ₗ[ZMod n] E) (x : E) : linearPerm E n A x = A x := rfl

/-- Linear automorphisms normalize the group of translations. -/
theorem linearPerm_mem_normalizer (A : E ≃ₗ[ZMod n] E) :
    linearPerm E n A ∈ normalizer (translations E : Set (Perm E)) := by
  have h : (linearPerm E n).range ≤ normalizer (translations E : Set (Perm E)) := by
    rw [le_normalizer_iff]
    rintro _ ⟨B, rfl⟩ _ ⟨e, rfl⟩
    refine mem_translations.2 fun x => ?_
    simp only [translationHom, MonoidHom.coe_mk, OneHom.coe_mk, Perm.mul_apply, Equiv.coe_addLeft,
      ← map_inv, linearPerm_apply, map_add, map_zero, add_zero]
    congr 1
    exact B.apply_symm_apply x
  exact h ⟨A, rfl⟩

theorem linearPart_linearPerm (A : E ≃ₗ[ZMod n] E) :
    linearPart n ⟨linearPerm E n A, linearPerm_mem_normalizer n A⟩ = A := by
  ext x
  rw [linearPart_apply]
  simp

/-- An element of the normalizer is the product of a translation and its linear part. -/
theorem eq_addLeft_mul_linearPerm (σ : normalizer (translations E : Set (Perm E))) :
    σ.1 = Equiv.addLeft (σ.1 0) * linearPerm E n (linearPart n σ) := by
  ext x
  simp

end Translations

/-! ### Weyl groups -/

section Weyl

variable (n : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The group `GL ι (ℤ/n)` as the group of linear automorphisms of `(ℤ/n)^ι`. -/
def glEquiv : GL ι (ZMod n) ≃* ((ι → ZMod n) ≃ₗ[ZMod n] (ι → ZMod n)) :=
  Matrix.GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _)

@[simp]
theorem glEquiv_apply (A : GL ι (ZMod n)) (x : ι → ZMod n) :
    glEquiv n ι A x = (A : Matrix ι ι (ZMod n)).mulVec x := rfl

/-- The action of `GL ι (ℤ/n)` on `(ℤ/n)^ι` by permutations. -/
def glPerm : GL ι (ZMod n) →* Perm (ι → ZMod n) :=
  (linearPerm _ n).comp (glEquiv n ι).toMonoidHom

@[simp]
theorem glPerm_apply (A : GL ι (ZMod n)) (x : ι → ZMod n) :
    glPerm n ι A x = (A : Matrix ι ι (ZMod n)).mulVec x := rfl

variable {n ι}
variable {G : Type*} [Group G] (φ : G →* Perm (ι → ZMod n))
  (hφ : translations (ι → ZMod n) ≤ φ.range)

/-- The matrix of the linear part of the permutation `φ g`, for `g` in the normalizer of the
preimage of the group of translations. -/
def weylMatrix : normalizer ((translations (ι → ZMod n)).comap φ : Set G) →* GL ι (ZMod n) :=
  ((glEquiv n ι).symm.toMonoidHom.comp (linearPart n)).comp
    ((φ.comp (normalizer ((translations (ι → ZMod n)).comap φ : Set G)).subtype).codRestrict
      (normalizer (translations (ι → ZMod n) : Set (Perm (ι → ZMod n)))) fun g => by
        have h : (g : G) ∈
            (normalizer (translations (ι → ZMod n) : Set (Perm (ι → ZMod n)))).comap φ := by
          rw [comap_normalizer_eq_of_le_range hφ]
          exact g.2
        exact h)

/-- The permutation `φ g` is the affine map with matrix `weylMatrix φ hφ g`. -/
theorem mulVec_weylMatrix (g : normalizer ((translations (ι → ZMod n)).comap φ : Set G))
    (x : ι → ZMod n) :
    (weylMatrix φ hφ g : Matrix ι ι (ZMod n)).mulVec x = φ g.1 x - φ g.1 0 := by
  rw [← glEquiv_apply]
  simp only [weylMatrix, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    MulEquiv.apply_symm_apply]
  rfl

/-- The kernel of the matrix of the linear part consists of the preimages of the translations. -/
theorem ker_weylMatrix : (weylMatrix φ hφ).ker =
    ((translations (ι → ZMod n)).comap φ).subgroupOf
      (normalizer ((translations (ι → ZMod n)).comap φ : Set G)) := by
  ext g
  rw [MonoidHom.mem_ker, mem_subgroupOf, mem_comap, mem_translations]
  constructor
  · intro h x
    have := mulVec_weylMatrix φ hφ g x
    rw [h, Units.val_one, Matrix.one_mulVec, eq_sub_iff_add_eq] at this
    rw [← this, add_comm]
  · intro h
    apply (glEquiv n ι).injective
    ext x : 1
    rw [glEquiv_apply, mulVec_weylMatrix, h x, map_one]
    simp

/-- The matrices of the linear parts are the matrices that act as elements of the image of `φ`. -/
theorem range_weylMatrix : (weylMatrix φ hφ).range = φ.range.comap (glPerm n ι) := by
  ext A
  rw [mem_comap]
  constructor
  · rintro ⟨g, rfl⟩
    have h : glPerm n ι (weylMatrix φ hφ g) = Equiv.addLeft (-φ g.1 0) * φ g.1 := by
      ext x : 1
      rw [glPerm_apply, mulVec_weylMatrix, Perm.mul_apply, Equiv.coe_addLeft, sub_eq_neg_add]
    rw [h]
    exact mul_mem (hφ (addLeft_mem_translations _)) ⟨g.1, rfl⟩
  · rintro ⟨g, hg⟩
    have hn : g ∈ normalizer ((translations (ι → ZMod n)).comap φ : Set G) := by
      rw [← comap_normalizer_eq_of_le_range hφ, mem_comap, hg]
      exact linearPerm_mem_normalizer n _
    refine ⟨⟨g, hn⟩, (glEquiv n ι).injective ?_⟩
    ext x : 1
    rw [glEquiv_apply, mulVec_weylMatrix, hg, glPerm_apply, glPerm_apply, Matrix.mulVec_zero,
      sub_zero, glEquiv_apply]

/-- **The Weyl group of the group of translations.** Let the group `G` act on `(ℤ/n)^ι` by
permutations such that the image contains all translations, and let `H` be the preimage of the
group of translations. By the linear part of the permutations, the Weyl group `N_G(H)/H` is
isomorphic to the group of the matrices in `GL ι (ℤ/n)` whose action is that of an element of
`G`. -/
def weylEquiv : ((translations (ι → ZMod n)).comap φ).WeylGroup ≃*
    (φ.range.comap (glPerm n ι)) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_weylMatrix φ hφ).symm).trans
    ((QuotientGroup.quotientKerEquivRange (weylMatrix φ hφ)).trans
      (MulEquiv.subgroupCongr (range_weylMatrix φ hφ)))

theorem coe_weylEquiv_mk (g : normalizer ((translations (ι → ZMod n)).comap φ : Set G)) :
    (weylEquiv φ hφ (Subgroup.WeylGroup.mk g) : GL ι (ZMod n)) = weylMatrix φ hφ g := rfl

/-- The class of `g` acts on `(ℤ/n)^ι` as the linear part of `φ g`. -/
theorem mulVec_weylEquiv_mk (g : normalizer ((translations (ι → ZMod n)).comap φ : Set G))
    (x : ι → ZMod n) :
    ((weylEquiv φ hφ (Subgroup.WeylGroup.mk g) : GL ι (ZMod n)) : Matrix ι ι (ZMod n)).mulVec x =
      φ g.1 x - φ g.1 0 :=
  mulVec_weylMatrix φ hφ g x

variable (n ι)

omit [Fintype ι] [DecidableEq ι] in
theorem translations_le_range_id : translations (ι → ZMod n) ≤
    (MonoidHom.id (Perm (ι → ZMod n))).range := by
  rw [MonoidHom.range_eq_top.2 Function.surjective_id]
  exact le_top

/-- **The Weyl group of the regular elementary abelian subgroup of the symmetric group**: the Weyl
group `N(T)/T` of the group `T` of translations of `(ℤ/n)^ι` in the group of all permutations is
`GL ι (ℤ/n)`. For `n = 2` and `ι = {1, …, m}` this is Lemma 7.25 of arXiv:2004.12350. -/
def weylPermEquiv : (translations (ι → ZMod n)).WeylGroup ≃* GL ι (ZMod n) :=
  (weylEquiv (MonoidHom.id (Perm (ι → ZMod n))) (translations_le_range_id n ι)).trans
    ((MulEquiv.subgroupCongr (by
      rw [MonoidHom.range_eq_top.2 Function.surjective_id, comap_top])).trans topEquiv)

variable {n ι}

/-- The class of a permutation `σ` in the normalizer corresponds to the matrix of the linear map
`x ↦ σ x - σ 0`. -/
theorem mulVec_weylPermEquiv_mk
    (σ : normalizer (translations (ι → ZMod n) : Set (Perm (ι → ZMod n)))) (x : ι → ZMod n) :
    (weylPermEquiv n ι (Subgroup.WeylGroup.mk σ) : Matrix ι ι (ZMod n)).mulVec x =
      σ.1 x - σ.1 0 :=
  mulVec_weylEquiv_mk (MonoidHom.id _) (translations_le_range_id n ι) σ x

/-- The class of `σ` acts on the translations by conjugation: `σ` conjugates the translation by
`e` to the translation by `A e`, for the matrix `A` of the class. -/
theorem conj_addLeft_eq_weylPermEquiv
    (σ : normalizer (translations (ι → ZMod n) : Set (Perm (ι → ZMod n)))) (e : ι → ZMod n) :
    σ.1 * Equiv.addLeft e * σ.1⁻¹ =
      Equiv.addLeft ((weylPermEquiv n ι (Subgroup.WeylGroup.mk σ) :
        Matrix ι ι (ZMod n)).mulVec e) := by
  rw [mulVec_weylPermEquiv_mk, conj_addLeft n, linearPart_apply]

end Weyl

end TopComb.InvariantTheory
