module

public import TopComb.InvariantTheory.SylowNormalizer
public import TopComb.WreathSquare.ElementaryAbelianExample
public import TopComb.WreathSquare.SylowGroupCohomology

/-!
# Detection of group cohomology and Weyl groups (Sections 7.4.1–7.4.3)

The results on group cohomology are stated for the prime `p = 2`. The cohomology `H*(G; 𝔽₂)` of a
group is the cohomology of the classifying space `TauCeti.classifyingSpace G`, and `groupRes φ n` is
the restriction `Hⁿ(G; 𝔽₂) → Hⁿ(K; 𝔽₂)` along a homomorphism `φ : K → G`. The isomorphisms
`cohomologyTwoEquiv` with the group cohomology of Mathlib are natural; Theorems 7.20 (1) and 7.21
are also stated for the latter. The wreath product `G ≀ ℤ/2 = (G × G) ⋊ ℤ/2` is `Wreath G`; the
letters of `𝔖_{2^m}` are the elements of `Fin (2 ^ m)`, and the regular elementary abelian subgroup
`E_m ⊆ 𝔖_{2^m}` is the image of `regularHom m`.

* Lemma 7.19, Theorems 7.20 (1) and 7.21;
* Theorem 7.20 (2): it holds for `m ≤ 2`; for `m ≥ 3` there is a class of degree 3 that restricts to
  zero on both subgroups, see `theorem_7_20_2_example`. For all `m` the Sylow subgroup `𝒮_{2^m}` is
  detected by `𝒮_{2^{m-1}} × 𝒮_{2^{m-1}}` and `𝒮_{2^{m-1}} × ℤ/2`, and by its elementary abelian
  subgroups;
* Lemma 7.22 (ii) in cohomology, Lemma 7.23, and the Weyl groups of Lemmas 7.24 and 7.25.
-/

@[expose] public section

noncomputable section

open TopComb TopComb.Height TopComb.GroupCohomologyTwo TopComb.WreathTower
open TopComb.InvariantTheory TopComb.WreathSquare
open TauCeti (classifyingSpace)
open Equiv (Perm)

namespace ConfigurationSpacesModTwo

variable {G : Type} [Group G] {m n : ℕ}

/-! ### Detection -/

/-- **Lemma 7.19** for `p = 2`. For a finite group `G` the cohomology of `G ≀ ℤ/2` is detected by
the subgroups `G × G` and `G × ℤ/2`, the second one embedded by `(g, u) ↦ (g, g) u`. -/
theorem lemma_7_19 [Finite G] {x : H (classifyingSpace (Wreath G)) n}
    (h₁ : groupRes (SemidirectProduct.inl : G × G →* Wreath G) n x = 0)
    (h₂ : groupRes (wreathDiagonal G) n x = 0) : x = 0 :=
  eq_zero_of_groupRes_wreath h₁ h₂

/-- **Theorem 7.20 (1)** for `p = 2`. The cohomology `H*(𝔖_{2^m}; 𝔽₂)`, `m ≥ 1`, is detected by the
regular elementary abelian subgroup `E_m` and by `𝔖_{2^{m-1}} × 𝔖_{2^{m-1}}`; the number `m` is
written as `m + 1`. -/
theorem theorem_7_20_1 {x : H (classifyingSpace (Perm (Fin (2 ^ (m + 1))))) n}
    (h₁ : groupRes (regularHom (m + 1)) n x = 0) (h₂ : groupRes (permPair m) n x = 0) : x = 0 :=
  eq_zero_of_groupRes_perm_two_pow m h₁ h₂

/-- **Theorem 7.20 (1)** for `p = 2`, for the group cohomology of Mathlib. -/
theorem theorem_7_20_1_group {x : cohomologyTwo (Perm (Fin (2 ^ (m + 1)))) n}
    (h₁ : cohomologyTwoRes (regularHom (m + 1)) n x = 0)
    (h₂ : cohomologyTwoRes (permPair m) n x = 0) : x = 0 :=
  eq_zero_of_cohomologyTwoRes_perm_two_pow h₁ h₂

/-- **Theorem 7.20 (2)** for `p = 2` and `m ≤ 2`: the cohomology of the Sylow 2-subgroup `𝒮_{2^m}`
is detected by `E_m` and `𝒮_{2^{m-1}} × 𝒮_{2^{m-1}}`; the number `m` is written as `m + 1`. The text
states this for all `m ≥ 1`; see `theorem_7_20_2_example` for `m ≥ 3` and `theorem_7_20_2_wreath`,
`theorem_7_20_2_elementary` for two families that detect the cohomology for all `m`. -/
theorem theorem_7_20_2 (hm : m ≤ 1) {x : H (classifyingSpace (IteratedWreath (m + 1))) n}
    (h₁ : groupRes (SemidirectProduct.inl :
      IteratedWreath m × IteratedWreath m →* Wreath (IteratedWreath m)) n x = 0)
    (h₂ : groupRes (elementaryHom (m + 1)) n x = 0) : x = 0 :=
  eq_zero_of_groupRes_elementaryHom_of_le hm h₁ h₂

/-- **The case `m ≥ 3` of Theorem 7.20 (2)**, `p = 2`; the number `m` is written as `m + 1`. There
is a class `x ≠ 0` in `H³(𝒮_{2^m}; 𝔽₂)` that restricts to zero on `𝒮_{2^{m-1}} × 𝒮_{2^{m-1}}` and on
`E_m`. -/
theorem theorem_7_20_2_example (hm : 2 ≤ m) :
    ∃ x : H (classifyingSpace (IteratedWreath (m + 1))) 3, x ≠ 0 ∧
      groupRes (SemidirectProduct.inl :
        IteratedWreath m × IteratedWreath m →* Wreath (IteratedWreath m)) 3 x = 0 ∧
      groupRes (elementaryHom (m + 1)) 3 x = 0 :=
  exists_ne_zero_of_groupRes_eq_zero hm

/-- **Detection of `H*(𝒮_{2^m}; 𝔽₂)` for all `m ≥ 1`**, by `𝒮_{2^{m-1}} × 𝒮_{2^{m-1}}` and
`𝒮_{2^{m-1}} × ℤ/2`; the number `m` is written as `m + 1`. This is Lemma 7.19 for `𝒮_{2^{m-1}}`. -/
theorem theorem_7_20_2_wreath {x : H (classifyingSpace (IteratedWreath (m + 1))) n}
    (h₁ : groupRes (SemidirectProduct.inl :
      IteratedWreath m × IteratedWreath m →* Wreath (IteratedWreath m)) n x = 0)
    (h₂ : groupRes (wreathDiagonal (IteratedWreath m)) n x = 0) : x = 0 :=
  eq_zero_of_groupRes_iteratedWreath h₁ h₂

/-- **Detection of `H*(𝒮_{2^m}; 𝔽₂)` for all `m`** by the elementary abelian 2-subgroups. -/
theorem theorem_7_20_2_elementary {x : H (classifyingSpace (IteratedWreath m)) n}
    (hx : ∀ A : Subgroup (IteratedWreath m), (∀ a ∈ A, a * a = 1) → groupRes A.subtype n x = 0) :
    x = 0 :=
  detected_iteratedWreath m n x hx

/-- **Theorem 7.21** for `p = 2`. The cohomology `H*(𝔖_n; 𝔽₂)` is detected by the elementary abelian
2-subgroups of `𝔖_n`. -/
theorem theorem_7_21 {N : ℕ} {x : H (classifyingSpace (Perm (Fin N))) n}
    (hx : ∀ A : Subgroup (Perm (Fin N)), (∀ a ∈ A, a * a = 1) → groupRes A.subtype n x = 0) :
    x = 0 :=
  detected_perm N n x hx

/-- **Theorem 7.21** for `p = 2`, for the group cohomology of Mathlib. -/
theorem theorem_7_21_group {N : ℕ} {x : cohomologyTwo (Perm (Fin N)) n}
    (hx : ∀ A : Subgroup (Perm (Fin N)), (∀ a ∈ A, a * a = 1) →
      cohomologyTwoRes A.subtype n x = 0) : x = 0 :=
  eq_zero_of_cohomologyTwoRes_perm hx

/-- **Restriction to a Sylow 2-subgroup** (Section 7.4.1): it is a monomorphism in mod-2 cohomology.
-/
theorem restriction_sylow [Finite G] (P : Sylow 2 G) (n : ℕ) :
    Function.Injective (groupRes P.toSubgroup.subtype n) :=
  groupRes_sylow_injective P n

/-! ### The image of a restriction -/

/-- **Lemma 7.22 (ii)** in cohomology with coefficients `𝔽₂`: conjugation by an element of `G`
induces the identity of `H*(G; 𝔽₂)`. The text has the homotopy of the maps of `BG`. -/
theorem lemma_7_22_2 (a : G) (n : ℕ) (x : H (classifyingSpace G) n) :
    groupRes (MulAut.conj a : G →* G) n x = x :=
  groupRes_conj a n x

/-- **Lemma 7.23** for the coefficients `M = 𝔽₂`. The image of the restriction
`H*(G; 𝔽₂) → H*(S; 𝔽₂)` to a subgroup `S` lies in the invariants of the Weyl group `N_G(S)/S`: the
elements of the normalizer act by conjugation, and the elements of `S` act trivially. -/
theorem lemma_7_23 (S : Subgroup G) (n : ℕ) :
    (∀ (a : Subgroup.normalizer (S : Set G)) (x : H (classifyingSpace G) n),
      groupRes (S.normalizerMonoidHom a : S →* S) n (groupRes S.subtype n x) =
        groupRes S.subtype n x) ∧
    ∀ (a : S) (y : H (classifyingSpace S) n), groupRes (MulAut.conj a : S →* S) n y = y :=
  ⟨fun a x ↦ groupRes_normalizer S a n x, fun a y ↦ groupRes_conj a n y⟩

/-! ### Weyl groups of the elementary abelian subgroup -/

/-- **Lemma 7.24.** Let `T` be the group of translations of `𝔽₂^m`, the regular elementary abelian
subgroup, and let `S` be the Sylow 2-subgroup of the group of permutations of `𝔽₂^m` that consists
of the permutations `σ` for which `σ(x)_k - x_k` depends only on the coordinates `x_i` with `i < k`.
Then `T ⊆ S`, and the Weyl group `N_S(T)/T` is isomorphic to the group `L_m(𝔽₂)`; the class of `σ`
corresponds to the matrix of `x ↦ σ(x) - σ(0)`. -/
theorem lemma_7_24 (m : ℕ) :
    translations (Fin m → ZMod 2) ≤ (triangularSylow 2 m).toSubgroup ∧
    ∃ Φ : ((translations (Fin m → ZMod 2)).subgroupOf (triangularPerms 2 m)).WeylGroup ≃*
        lowerUnitriangular (Fin m) (ZMod 2),
      ∀ σ x, ((Φ (Subgroup.WeylGroup.mk σ) : Matrix.GeneralLinearGroup (Fin m) (ZMod 2)) :
        Matrix (Fin m) (Fin m) (ZMod 2)).mulVec x =
          (σ.1 : Perm (Fin m → ZMod 2)) x - (σ.1 : Perm (Fin m → ZMod 2)) 0 :=
  ⟨translations_le_triangularPerms, weylTriangularEquiv 2 m, mulVec_weylTriangularEquiv_mk⟩

/-- **Lemma 7.25.** Let `T` be the group of translations of `𝔽₂^m`, the regular elementary abelian
subgroup of the group of permutations of the `2^m` elements of `𝔽₂^m`. The Weyl group `N(T)/T` is
isomorphic to `GL_m(𝔽₂)`; the class of `σ` corresponds to the matrix of `x ↦ σ(x) - σ(0)`. -/
theorem lemma_7_25 (m : ℕ) :
    ∃ Φ : (translations (Fin m → ZMod 2)).WeylGroup ≃* Matrix.GeneralLinearGroup (Fin m) (ZMod 2),
      ∀ σ x, (Φ (Subgroup.WeylGroup.mk σ) : Matrix (Fin m) (Fin m) (ZMod 2)).mulVec x =
        σ.1 x - σ.1 0 :=
  ⟨weylPermEquiv 2 (Fin m), mulVec_weylPermEquiv_mk⟩

end ConfigurationSpacesModTwo
