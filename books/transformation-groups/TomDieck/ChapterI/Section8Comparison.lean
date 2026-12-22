module

public import TopComb.TransformationGroups.BorelComparisonChange

/-!
# Chapter I, Section 8. The comparison theorem

T. tom Dieck, *Transformation Groups* (1987), I(8.19), pp. 62–64.
We work in one universe for the group, the representing spaces, and test spaces.
Write `Q X = X/G` and `P X = EG ×_G X`. The three sets in the comparison are as follows.

* `A G N M` consists of natural transformations `[−,N]_G → [P(−),M]` on `G`-spaces
  which are bijections on numerable principal spaces.
* `B G N M` consists of natural bijections on numerable principal spaces with target
  `[Q(−),M]`. The equivalent presentation `Restricted` retains the target `[P(−),M]`.
* `BorelComparison.C G N M` is the set of classes `[u] : [P N,M]` for which
  `(p_N,u) : P N → BG × M` is a homotopy equivalence. We also give the equivalent
  descriptions by homotopy classes over `BG` and fibre homotopy equivalences.

The naturality equations are imposed on all continuous equivariant maps, with values
in homotopy classes. The last assertion forgets the action on `N`.
-/

@[expose] public section

noncomputable section

open TopComb TopComb.BorelComparison TopComb.MilnorJoin TauCeti
open EquivariantHomotopyClasses

namespace TomDieck

universe u

variable {G N M : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace N] [TopologicalSpace M] [MulAction G N] [ContinuousSMul G N]

/-- **Proposition I.(8.19)** (pp. 62–64). Natural bijections between the three
comparison sets. Their composite evaluates a transformation on the identity,
and a transformation gives an ordinary homotopy equivalence `M ≃ N`. -/
theorem proposition_I_8_19 :
    (∃ (ab : A G N M ≃ B G N M) (bc : B G N M ≃ BorelComparison.C G N M),
      ∀ a, (bc (ab a)).val = a.app N (mk (EquivariantMap.id G N))) ∧
    (Nonempty (A G N M) → Nonempty (ContinuousMap.HomotopyEquiv M N)) := by
  refine ⟨⟨restrictEquiv, principalEquiv, fun a => ?_⟩, nonempty_homotopyEquiv⟩
  rw [principalEquiv_restrict]
  rfl

omit [ContinuousSMul G N] in
/-- **I.(8.19), restriction.** On a principal space the first bijection is
characterized by precomposition with `P X → X/G`. -/
theorem proposition_I_8_19_restrict (a : A G N M)
    {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    (hX : IsNumerablePrincipal G X) (c : EquivariantHomotopyClasses G X N) :
    ((restrictEquiv a).app X hX c).comp (Classes.mk (r G X)) = a.app X c ∧
      (restrictionEquiv a).app X hX c = a.app X c :=
  ⟨(rEquiv hX).apply_symm_apply _, restrictionEquiv_apply a hX c⟩

/-- **I.(8.19), evaluation.** The second comparison evaluates the bijection on
the projection `EG × N → N`. The inverse correspondence acts by composition. -/
theorem proposition_I_8_19_evaluation (b : B G N M) (a : A G N M)
    {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    (f : EquivariantMap G X N) :
    (principalEquiv b).val = b.app (MilnorJoin G × N) prod_principal (mk (snd G N)) ∧
      (evaluateEquiv a).val.comp (Classes.mk (BorelComparison.map f)) = a.app X (mk f) :=
  ⟨principalEquiv_apply b, evaluateEquiv_natural a f⟩

/-- **I.(8.19), naturality.** Changing the representing spaces by ordinary homotopy
equivalences, equivariantly in the first variable, commutes with both bijections. -/
theorem proposition_I_8_19_natural {N' M' : Type u} [TopologicalSpace N'] [TopologicalSpace M']
    [MulAction G N'] [ContinuousSMul G N']
    (s : ContinuousMap.HomotopyEquiv N' N) (hs : ∀ (g : G) x, s (g • x) = g • s x)
    (t : ContinuousMap.HomotopyEquiv M M') (a : A G N M) (b : B G N M) :
    restrictEquiv (A.change s hs t a) = B.change s hs t (restrictEquiv a) ∧
      principalEquiv (B.change s hs t b) =
        BorelComparison.C.change s hs t (principalEquiv b) :=
  ⟨restrict_natural s hs t a, principal_natural s hs t b⟩

/-- **I.(8.19), the triangle over `BG`.** The classes over `BG` in the homotopy
category and the fibre homotopy classes of equivalences both give the same set. -/
theorem proposition_I_8_19_over :
    ∃ (i : FiberClasses G N M ≃ OverClasses G N M)
      (j : OverClasses G N M ≃ BorelComparison.C G N M),
      ∀ v : ComparisonMap G N M,
        (i (Quotient.mk (comparisonSetoid G N M) v)).val = Classes.mk v.toFun ∧
        (j (i (Quotient.mk (comparisonSetoid G N M) v))).val =
          Classes.mk (ContinuousMap.snd.comp v.toFun) := by
  refine ⟨forgetFiberEquiv, overClassesEquiv, fun v => ⟨forgetFiberEquiv_mk v, ?_⟩⟩
  exact congrArg (Classes.comp (Classes.mk ContinuousMap.snd)) (forgetFiberEquiv_mk v)

/-- **I.(8.19), fibrewise criterion.** The comparison is invertible over `BG` and
its restriction at any fixed parameter of `EG` is a homotopy equivalence. -/
theorem proposition_I_8_19_fiber (f : C(P G N, M)) (e : MilnorJoin G) :
    (Tests (Classes.mk f) ↔ ∃ v : ComparisonMap G N M, v.toFun = (p G N).prodMk f) ∧
    (IsComparison (Classes.mk f) → ∃ w : ContinuousMap.HomotopyEquiv N M,
      ∀ n, w n = f (BalancedProduct.mk G e n)) :=
  ⟨tests_iff_fiber f, fun h => comparison_at f h e⟩

/-- **I.(8.19), invariance.** The maps appearing in the naturality squares are
bijections even for an ordinary equivalence with just its forward map equivariant. -/
theorem proposition_I_8_19_invariance {N' M' : Type u} [TopologicalSpace N'] [TopologicalSpace M']
    [MulAction G N'] [ContinuousSMul G N']
    (s : ContinuousMap.HomotopyEquiv N' N) (hs : ∀ (g : G) x, s (g • x) = g • s x)
    (t : ContinuousMap.HomotopyEquiv M M') :
    Function.Bijective (A.change s hs t) ∧ Function.Bijective (B.change s hs t) ∧
      Function.Bijective (BorelComparison.C.change s hs t) :=
  ⟨A.change_bijective s hs t, B.change_bijective s hs t, BorelComparison.C.change_bijective s hs t⟩

end TomDieck
