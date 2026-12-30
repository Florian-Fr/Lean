module

public import TopComb.Cohomology.RegularCoverHomology
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Noncompact
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Topology.Algebra.ProperAction.Basic

/-!
# The homology of `E ⧸ Γ` for a finite subgroup of a path connected group

Let `E` be a path connected Hausdorff topological group and `Γ` a finite subgroup. The right
translations by `Γ` are homotopic to the identity, hence `Γ` acts trivially on the homology of `E`,
and the results of `TopComb.Cohomology.RegularCoverHomology` apply to the cover `E → E ⧸ Γ`:

* `FiniteSubgroup.groupHomology_eq_zero`: if `E` is a manifold of dimension at most `n + 1` with
  `H_i(E; ℤ) = 0` for `0 < i ≤ n` and `H_{n+1}(E; ℤ)` torsion free, then `H_{n+2}(Γ; ℤ) = 0`.
* `FiniteSubgroup.nsmul_homology_quotient_eq_zero`: if `Γ` is perfect and `H_i(E; ℤ) = 0` for
  `0 < i ≤ n` and for `i = n + 2`, then every annihilator of `H_{n+2}(Γ; ℤ)` annihilates
  `H_{n+2}(E ⧸ Γ; ℤ)`.

## References

* K. S. Brown, *Cohomology of Groups*, GTM 87, Chapter VII, Section 7.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits groupHomology TopComb.SpherePeriod TauCeti AlgebraicTopology Module

namespace TopComb

/-- An element that can be joined to the identity acts trivially on homology. -/
theorem homologyRep_apply_of_homotopic {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] {g : G}
    (h : (⟨fun x => g • x, continuous_const_smul g⟩ : C(X, X)).Homotopic (.id X)) (n : ℕ)
    (x : (homologyRep G ℤ X n).V) : (homologyRep G ℤ X n).ρ g x = x := by
  obtain ⟨H⟩ := h
  have h1 : SSet.homologyMap (TopCat.toSSet.map (smulTop G X g)) (ModuleCat.of ℤ ℤ) n = 𝟙 _ := by
    have h2 := TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (f := smulTop G X g) (g := 𝟙 (TopCat.of X)) H (ModuleCat.of ℤ ℤ) n
    refine h2.trans ?_
    rw [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id]
    rfl
  exact congrArg (fun f => f.hom x) h1

/-- Isomorphic groups have the same homology with trivial integral coefficients. -/
def groupHomologyTrivialCongr {G H : Type} [Group G] [Group H] (e : G ≃* H) (n : ℕ) :
    groupHomology (Rep.trivial ℤ G ℤ) n ≅ groupHomology (Rep.trivial ℤ H ℤ) n :=
  groupHomology.mapIso (A := Rep.trivial ℤ G ℤ) (B := Rep.trivial ℤ H ℤ) e (LinearEquiv.refl ℤ ℤ)
    (fun _ => rfl) n

namespace FiniteSubgroup

open RegularCover

variable {E : Type} [TopologicalSpace E] [Group E] [IsTopologicalGroup E] [PathConnectedSpace E]
  (Γ : Subgroup E)

theorem homologyRep_op_apply (n : ℕ) (g : Γ.op) (x : (homologyRep Γ.op ℤ E n).V) :
    (homologyRep Γ.op ℤ E n).ρ g x = x := by
  refine homologyRep_apply_of_homotopic ?_ n x
  let p := PathConnectedSpace.somePath (MulOpposite.unop g.1) 1
  exact ⟨{
    toFun := fun q => q.2 * p q.1
    continuous_toFun := by fun_prop
    map_zero_left := fun x => by rw [p.source]; rfl
    map_one_left := fun x => by rw [p.target, mul_one]; rfl }⟩

variable [T2Space E] [hΓ : Finite Γ]

omit [PathConnectedSpace E] in
theorem isQuotientCoveringMap :
    IsQuotientCoveringMap (⟨QuotientGroup.mk, QuotientGroup.continuous_mk⟩ : C(E, E ⧸ Γ)) Γ.op :=
  Γ.isQuotientCoveringMap (Set.toFinite _).isDiscrete

instance finite_op : Finite Γ.op := Finite.of_equiv Γ Γ.equivOp

/-- A subgroup and its opposite are isomorphic by inversion. -/
def equivOp : Γ ≃* Γ.op := Γ.mulEquivOpMop.trans (MulEquiv.inv' Γ.op).symm

omit [PathConnectedSpace E] in
/-- The quotient of a manifold by a finite subgroup has no homology above the dimension. -/
theorem isZero_homology_quotient {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [ChartedSpace V E] {k : ℕ} (hk : finrank ℝ V < k) :
    IsZero (intHomology (E ⧸ Γ) k) := by
  have : IsClosed (Γ : Set E) := (Set.toFinite _).isClosed
  let c := isQuotientCoveringMap Γ
  let : ChartedSpace V (E ⧸ Γ) := c.isCoveringMap.isLocalHomeomorph.chartedSpace c.surjective
  exact isZero_singularHomology_of_lt (E := V) (ModuleCat.of ℤ ℤ) rfl hk

/-- **A finite subgroup of a highly connected Lie group of small dimension**: let `E` be a path
connected topological group that is a manifold of dimension at most `n + 1`, with
`H_i(E; ℤ) = 0` for `0 < i ≤ n` and torsion free `H_{n+1}(E; ℤ)`. Then `H_{n+2}(Γ; ℤ) = 0` for every
finite subgroup `Γ`. -/
theorem groupHomology_eq_zero {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [ChartedSpace V E] {n : ℕ} (hV : finrank ℝ V ≤ n + 1)
    (hE : ∀ i, 0 < i → i ≤ n → IsZero (intHomology E i))
    (hf : ∀ (r : ℕ) (x : intHomology E (n + 1)), r ≠ 0 → r • x = 0 → x = 0)
    (x : groupHomology (Rep.trivial ℤ Γ ℤ) (n + 2)) : x = 0 := by
  let e := (groupHomologyTrivialCongr (equivOp Γ) (n + 2)).toLinearEquiv
  apply e.injective
  rw [map_zero]
  exact RegularCover.groupHomology_eq_zero (isQuotientCoveringMap Γ) hE
    (homologyRep_op_apply Γ (n + 1)) hf (isZero_homology_quotient Γ (V := V) (by omega)) (e x)

omit [T2Space E] hΓ in
/-- **Annihilators of the homology of the base** `B` of a cover `E → B` with the right translations
by a finite perfect subgroup `Γ` as deck transformations, for `E` a path connected topological group
with `H_i(E; ℤ) = 0` for `0 < i ≤ n` and for `i = n + 2`. -/
theorem nsmul_homology_base_eq_zero {B : Type} [TopologicalSpace B] {q : C(E, B)}
    (c : IsQuotientCoveringMap q Γ.op) {n : ℕ}
    (hE : ∀ i, 0 < i → i ≤ n → IsZero (intHomology E i)) (h₂ : IsZero (intHomology E (n + 2)))
    (hG : commutator Γ = ⊤) {r : ℕ}
    (hr : ∀ x : groupHomology (Rep.trivial ℤ Γ ℤ) (n + 2), r • x = 0)
    (x : intHomology B (n + 2)) : r • x = 0 := by
  have hG' : commutator Γ.op = ⊤ := by
    have h := Subgroup.map_commutator (⊤ : Subgroup Γ) ⊤ (equivOp Γ).toMonoidHom
    have ht : (⊤ : Subgroup Γ).map (equivOp Γ).toMonoidHom = ⊤ :=
      Subgroup.map_top_of_surjective _ (equivOp Γ).surjective
    rw [ht, ← commutator_def, hG, ht] at h
    exact h.symm
  refine RegularCover.nsmul_homology_eq_zero c hE h₂
    (homologyRep_op_apply Γ (n + 1)) hG' (fun y => ?_) x
  let e := (groupHomologyTrivialCongr (equivOp Γ) (n + 2)).toLinearEquiv
  apply e.symm.injective
  rw [map_nsmul, map_zero]
  exact hr _

/-- Annihilators of the homology of `E ⧸ Γ` for a finite perfect subgroup `Γ`. -/
theorem nsmul_homology_quotient_eq_zero {n : ℕ}
    (hE : ∀ i, 0 < i → i ≤ n → IsZero (intHomology E i)) (h₂ : IsZero (intHomology E (n + 2)))
    (hG : commutator Γ = ⊤) {r : ℕ}
    (hr : ∀ x : groupHomology (Rep.trivial ℤ Γ ℤ) (n + 2), r • x = 0)
    (x : intHomology (E ⧸ Γ) (n + 2)) : r • x = 0 :=
  nsmul_homology_base_eq_zero Γ (isQuotientCoveringMap Γ) hE h₂ hG hr x

end FiniteSubgroup

end TopComb
