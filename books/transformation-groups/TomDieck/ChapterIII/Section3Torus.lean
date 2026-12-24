module

public import TopComb.ClassifyingSpaces.CircleActions.TorusFixedPoints

/-!
# Chapter III, Section 3. Localization for actions of tori

The group is a torus `T = (S¹)ᵏ` and `K` is a field of characteristic zero; the book uses the
rational numbers. The set `S ⊆ H^*(BT; K)` consists of the products of the classes of nontrivial
characters of `T`, that is of the Euler classes of the complex representations without trivial
summand. Borel cohomology is the singular cohomology ring of `(ET × X)/T`, where `ET` is Milnor's
join. The space `X` is a `T`-complex of bounded dimension, and finite orbit type means that finitely
many subgroups occur as isotropy groups.
-/

@[expose] public section

noncomputable section

open Set MulAction TauCeti TensorProduct
open TopComb TopComb.TorusBorel

namespace TomDieck

variable {k : ℕ} {X : Type} [TopologicalSpace X] [MulAction (Fin k → Circle) X]
  [ContinuousSMul (Fin k → Circle) X] (K : Type) [Field K] [CharZero K]
  (L : GCWComplex (Fin k → Circle) (univ : Set X)) {d : ℕ} (hd : L.skeletonLT d = univ)
  (hfin : (range (stabilizer (Fin k → Circle) : X → Subgroup (Fin k → Circle))).Finite)

/-- **The denominators in Theorem (3.13)** (pp. 195-196) for a torus are nonzero classes. -/
theorem theorem_III_3_13_torus_denominators
    {s : BaseRing K k} (hs : s ∈ characterDenominators K k) : s ≠ 0 :=
  ne_zero_of_mem_characterDenominators hs

include L hd hfin

omit [CharZero K] in
/-- **Theorem (3.13)** (p. 196) for a torus. The inclusion of the fixed point set induces an
isomorphism `S⁻¹ H_T(X) ≅ S⁻¹ H_T(X^T)`. -/
theorem theorem_III_3_13_torus : Function.Bijective
    (LocalizedModule.map (characterDenominators K k)
      (restriction K (fixedSetSubMulAction (Fin k → Circle) X)).toLinearMap) :=
  (isLocalIso_of_complex L K hd hfin).bijective_map

omit [CharZero K] in
/-- **Theorem (3.13)** (p. 196) for a torus, on elements. One element of `S` annihilates the kernel
and the cokernel of the restriction `H_T(X) → H_T(X^T)`. -/
theorem theorem_III_3_13_torus_elements :
    ∃ s ∈ characterDenominators K k,
      (∀ x, restriction K (fixedSetSubMulAction (Fin k → Circle) X) x = 0 → s • x = 0) ∧
        ∀ y, ∃ x, restriction K (fixedSetSubMulAction (Fin k → Circle) X) x = s • y :=
  isLocalIso_of_complex L K hd hfin

omit [CharZero K] in
/-- **Theorem (3.13)** (p. 196) for a torus in terms of the cohomology of the fixed point set. There
is an isomorphism `e : H^*(BT) ⊗ H^*(X^T) ≅ H_T(X^T)` of `H^*(BT)`-algebras, given by the products
of the pullbacks, and an isomorphism `S⁻¹ H_T(X) ≅ S⁻¹ (H^*(BT) ⊗ H^*(X^T))` of modules over
`S⁻¹ H^*(BT)` which is the restriction to `X^T` followed by the inverse of `e`. -/
theorem theorem_III_3_13_torus_tensor :
    ∃ (e : (BaseRing K k ⊗[K]
          CohomologyRing K (TopCat.of (fixedSetSubMulAction (Fin k → Circle) X)))
            ≃ₐ[BaseRing K k] BorelRing K k (fixedSetSubMulAction (Fin k → Circle) X))
      (Φ : LocalizedModule (characterDenominators K k) (BorelRing K k X)
        ≃ₗ[Localization (characterDenominators K k)]
          LocalizedModule (characterDenominators K k) (BaseRing K k ⊗[K]
            CohomologyRing K (TopCat.of (fixedSetSubMulAction (Fin k → Circle) X)))),
      (∀ r x, e (r ⊗ₜ x) = baseMap K k _ r *
        cohomologyRingMap (TopCat.ofHom (trivialProjection (fixedSet_smul X))) x) ∧
      ∀ x s, Φ (LocalizedModule.mk x s) = LocalizedModule.mk
        (e.symm (restriction K (fixedSetSubMulAction (Fin k → Circle) X) x)) s := by
  obtain ⟨e, he⟩ := exists_trivialTensorEquiv
    (F := fixedSetSubMulAction (Fin k → Circle) X) (fixedSet_smul X) K
  obtain ⟨Φ, hΦ⟩ := (isLocalIso_of_complex L K hd hfin).exists_localizedTensorEquiv
  exact ⟨e, Φ, he, fun x s ↦ hΦ e he x _ s (e.apply_symm_apply _).symm⟩

/-- **Proposition (3.14)** (p. 196) for a torus. The following are equivalent: `X` has a fixed
point; the projection `X_T → BT` has a section; the pullback `H^n(BT) → H^n_T(X)` is injective for all
`n`. -/
theorem proposition_III_3_14_torus :
    List.TFAE [(fixedPoints (Fin k → Circle) X).Nonempty,
      ∃ σ : C(MilnorJoin.Base (Fin k → Circle), JoinBorel.Space (Fin k → Circle) X),
        (JoinBorel.proj (Fin k → Circle) X).comp σ = ContinuousMap.id _,
      ∀ n, Function.Injective (JoinBorel.basePull (G := Fin k → Circle) K X n)] :=
  fixedPoint_section_injective K L hd hfin

end TomDieck
