module

public import TopComb.WreathSquare.SignGroupCohomology

/-!
# The restriction from the symmetric group to the regular elementary abelian subgroup

Let `E_m = (ℤ/2)^m ⊆ 𝔖_{2^m}` be the subgroup of the translations of `(ℤ/2)^m`, and let
`w_{m,r} ∈ H^{2^m-2^r}(𝔖_{2^m}; 𝔽₂)` be the Stiefel–Whitney class of the permutation representation
of `𝔖_{2^m}` on `ℝ^{2^m}`.

* `WreathTower.linSubst_symmetricRestriction`: the image of the restriction
  `H*(𝔖_{2^m}; 𝔽₂) → H*(E_m; 𝔽₂) = 𝔽₂[y_1, …, y_m]` consists of invariants of `GL_m(𝔽₂)`, because
  every linear automorphism of `(ℤ/2)^m` is a permutation of `(ℤ/2)^m`;
* `WreathTower.range_symmetricRestriction`, `WreathTower.range_symmetricRestriction_eq_adjoin`:
  **the image is the ring `𝔽₂[y_1, …, y_m]^{GL_m(𝔽₂)} = 𝔽₂[d_{m,0}, …, d_{m,m-1}]` of Dickson
  invariants**;
* `WreathTower.algebraicIndependent_dicksonClass`, `WreathTower.isCompl_ker_symmetricRestriction`:
  **`H*(𝔖_{2^m}; 𝔽₂)` is the direct sum of the polynomial ring `𝔽₂[w_{m,0}, …, w_{m,m-1}]` and of
  the kernel of the restriction to `E_m`**.

This is Lemma 3.12 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück, G. M. Ziegler,
*Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350.
-/

@[expose] public section

noncomputable section

open Module TauCeti Equiv
open TopComb.Height TopComb.InvariantTheory TopComb.InvariantTheory.ModTwo

namespace TopComb.WreathTower

open GroupCohomologyTwo

variable (m : ℕ)

/-! ### Linear automorphisms as permutations -/

/-- The inclusion of `(ℤ/2)^m` as the group of translations into the symmetric group on `2^m`
letters. -/
def signsPermHom : (Fin m → ℤˣ) →* Perm (Fin (2 ^ m)) := (regularHom m).comp (signsHom m)

/-- The restriction to `E_m` in terms of the group `(ℤ/2)^m` and the isomorphism
`H*((ℤ/2)^m; 𝔽₂) = 𝔽₂[y_1, …, y_m]`. -/
theorem symmetricRestriction_eq_signsRingEquiv
    (z : HRing (classifyingSpace (Perm (Fin (2 ^ m))))) :
    symmetricRestriction m z = signsRingEquiv m (groupResRing (signsPermHom m) z) := by
  refine (infiniteProjectiveEquiv m).injective ?_
  rw [infiniteProjectiveEquiv_apply, infiniteProjectiveEquiv_apply, aeval_signsRingEquiv,
    ← pullRing_ofPi_torusEquiv, torusEquiv_symmetricRestriction,
    pullRing_freeModelRingEquiv _ (isQuotientCoveringMap_signsProj m) (signsHom m) (ofSpheres m)
      (ofSpheres_smul m) _ fun s ↦ (elementaryProj_ofSpheres m s).symm]
  exact congrArg _ (groupResRing_comp (regularHom m) (signsHom m) z).symm

/-- The permutation of the `2^m` letters given by a linear automorphism of `(ℤ/2)^m`. -/
def linearLetterPerm (g : GL (Fin m) F) : Perm (Fin (2 ^ m)) :=
  (signsEquiv m).permCongr (.ofBijective _ (matrixHom_bijective g))

theorem linearLetterPerm_signsEquiv (g : GL (Fin m) F) (e : Fin m → ℤˣ) :
    linearLetterPerm m g (signsEquiv m e) = signsEquiv m (matrixHom (g : Matrix _ _ F) e) := by
  rw [linearLetterPerm, permCongr_apply, symm_apply_apply]
  rfl

/-- A linear automorphism of `(ℤ/2)^m` is the conjugation by the corresponding permutation. -/
theorem signsPermHom_matrixHom (g : GL (Fin m) F) (e : Fin m → ℤˣ) :
    signsPermHom m (matrixHom (g : Matrix _ _ F) e) =
      linearLetterPerm m g * signsPermHom m e * (linearLetterPerm m g)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  refine Perm.ext fun x ↦ ?_
  obtain ⟨e', rfl⟩ := (signsEquiv m).surjective x
  rw [Perm.mul_apply, Perm.mul_apply, linearLetterPerm_signsEquiv]
  refine (signsEquiv_mul m _ _).symm.trans ?_
  rw [← map_mul, ← linearLetterPerm_signsEquiv]
  exact congrArg _ (signsEquiv_mul m e e')

/-- **The restrictions to `E_m` of the classes of the symmetric group are invariant** under the
linear substitutions of the variables. -/
theorem linSubst_symmetricRestriction (g : GL (Fin m) F)
    (z : HRing (classifyingSpace (Perm (Fin (2 ^ m))))) :
    linSubst (g : Matrix _ _ F) (symmetricRestriction m z) = symmetricRestriction m z := by
  rw [symmetricRestriction_eq_signsRingEquiv, ← signsRingEquiv_groupResRing_matrixHom,
    ← groupResRing_comp, groupResRing_eq_of_conj (φ := signsPermHom m) (linearLetterPerm m g)
      (signsPermHom_matrixHom m g)]

/-! ### The image of the restriction -/

/-- **The class `w_{m,r} ∈ H^{2^m-2^r}(𝔖_{2^m}; 𝔽₂)`**, the Stiefel–Whitney class of degree
`2^m - 2^r` of the permutation representation of `𝔖_{2^m}` on `ℝ^{2^m}`. -/
def dicksonClass (r : Fin m) : HRing (classifyingSpace (Perm (Fin (2 ^ m)))) :=
  cls (2 ^ m - 2 ^ (r : ℕ)) (permClass (2 ^ m) (2 ^ m - 2 ^ (r : ℕ)))

/-- The class `w_{m,r}` restricts to the Dickson invariant `d_{m,r}`. -/
theorem symmetricRestriction_dicksonClass (r : Fin m) :
    symmetricRestriction m (dicksonClass m r) = dicksonInvariant (Fin m) (ZMod 2) r :=
  symmetricRestriction_permClass m r.isLt.le

/-- **The image of the restriction `H*(𝔖_{2^m}; 𝔽₂) → H*(E_m; 𝔽₂)`** is the ring
`𝔽₂[y_1, …, y_m]^{GL_m(𝔽₂)}`. This is the first part of Lemma 3.12 of arXiv:2004.12350. -/
theorem range_symmetricRestriction :
    (symmetricRestriction m).range = invariants (⊤ : Subgroup (GL (Fin m) (ZMod 2))) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨z, rfl⟩ g -
    exact linSubst_symmetricRestriction m g z
  · rw [invariants_top]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨r, rfl⟩
    exact ⟨dicksonClass m r, symmetricRestriction_dicksonClass m r⟩

/-- The image of the restriction `H*(𝔖_{2^m}; 𝔽₂) → H*(E_m; 𝔽₂)` is generated by the Dickson
invariants `d_{m,0}, …, d_{m,m-1}`. -/
theorem range_symmetricRestriction_eq_adjoin :
    (symmetricRestriction m).range =
      Algebra.adjoin F (Set.range fun r : Fin m ↦ dicksonInvariant (Fin m) (ZMod 2) r) :=
  (range_symmetricRestriction m).trans (invariants_top m)

/-- The classes `w_{m,0}, …, w_{m,m-1}` are algebraically independent. -/
theorem algebraicIndependent_dicksonClass : AlgebraicIndependent F (dicksonClass m) := by
  refine .of_comp (symmetricRestriction m) ?_
  rw [show ⇑(symmetricRestriction m) ∘ dicksonClass m =
    fun r : Fin m ↦ dicksonInvariant (Fin m) (ZMod 2) r from
      funext (symmetricRestriction_dicksonClass m)]
  exact algebraicIndependent_dicksonInvariant m

/-- **The subalgebra of `H*(𝔖_{2^m}; 𝔽₂)` that is generated by the classes `w_{m,r}`** is the
polynomial ring `𝔽₂[w_{m,0}, …, w_{m,m-1}]`. -/
def dicksonClassEquiv :
    MvPolynomial (Fin m) F ≃ₐ[F] Algebra.adjoin F (Set.range (dicksonClass m)) :=
  (algebraicIndependent_dicksonClass m).aevalEquiv

theorem symmetricRestriction_aeval_dicksonClass (p : MvPolynomial (Fin m) F) :
    symmetricRestriction m (MvPolynomial.aeval (dicksonClass m) p) =
      MvPolynomial.aeval (fun r : Fin m ↦ dicksonInvariant (Fin m) (ZMod 2) r) p := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  exact congrArg (fun s ↦ MvPolynomial.aeval s p) (funext (symmetricRestriction_dicksonClass m))

/-- The restriction to `E_m` of a class of `𝔖_{2^m}` is a polynomial in the Dickson invariants. -/
theorem exists_symmetricRestriction_eq_aeval
    (z : HRing (classifyingSpace (Perm (Fin (2 ^ m))))) :
    ∃ p : MvPolynomial (Fin m) F, symmetricRestriction m z =
      MvPolynomial.aeval (fun r : Fin m ↦ dicksonInvariant (Fin m) (ZMod 2) r) p := by
  have h : symmetricRestriction m z ∈ (MvPolynomial.aeval (R := F)
      fun r : Fin m ↦ dicksonInvariant (Fin m) (ZMod 2) r).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval, ← range_symmetricRestriction_eq_adjoin]
    exact ⟨z, rfl⟩
  exact h.imp fun _ ↦ Eq.symm

/-- **`H*(𝔖_{2^m}; 𝔽₂) = 𝔽₂[w_{m,0}, …, w_{m,m-1}] ⊕ ker(H*(𝔖_{2^m}; 𝔽₂) → H*(E_m; 𝔽₂))`.** This is
formula (48) in Lemma 3.12 of arXiv:2004.12350. -/
theorem isCompl_ker_symmetricRestriction :
    IsCompl (Algebra.adjoin F (Set.range (dicksonClass m))).toSubmodule
      (LinearMap.ker (symmetricRestriction m).toLinearMap) := by
  constructor
  · refine Submodule.disjoint_def.mpr fun x hx h0 ↦ ?_
    obtain ⟨p, rfl⟩ : ∃ p, MvPolynomial.aeval (dicksonClass m) p = x := by
      have : x ∈ (MvPolynomial.aeval (R := F) (dicksonClass m)).range := by
        rw [← Algebra.adjoin_range_eq_range_aeval]
        exact hx
      exact this
    have h1 := (symmetricRestriction_aeval_dicksonClass m p).symm.trans h0
    rw [(algebraicIndependent_dicksonInvariant m).eq_zero_of_aeval_eq_zero p h1, map_zero]
  · refine codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)
    obtain ⟨p, hp⟩ := exists_symmetricRestriction_eq_aeval m x
    refine Submodule.mem_sup.mpr ⟨MvPolynomial.aeval (dicksonClass m) p, ?_,
      x - MvPolynomial.aeval (dicksonClass m) p, ?_, add_sub_cancel _ _⟩
    · change _ ∈ Algebra.adjoin F (Set.range (dicksonClass m))
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨p, rfl⟩
    · exact (map_sub _ _ _).trans (sub_eq_zero.mpr
        (hp.trans (symmetricRestriction_aeval_dicksonClass m p).symm))

end TopComb.WreathTower
