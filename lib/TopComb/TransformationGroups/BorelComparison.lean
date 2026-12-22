module

public import TopComb.TransformationGroups.BorelComparisonYoneda

/-!
# The natural bijections of tom Dieck I(8.19)

A natural transformation is completely determined by its value on the identity of
the representing space. For the transformations that are bijective on principal
spaces, exactly those classes occur whose pairing with the Borel projection is a
homotopy equivalence. The equivalent fibrewise description is developed separately.
-/

@[expose] public section

noncomputable section

open TauCeti

namespace TopComb.BorelComparison

open MilnorJoin EquivariantHomotopyClasses

universe u

/-- The set `C(N,M)` in its second-coordinate description. Pairing a representative
`u` with `p_N` gives a map `P N → BG × M` over `BG`. -/
def C (G N M : Type u) [Group G] [TopologicalSpace G] [TopologicalSpace N]
    [TopologicalSpace M] [MulAction G N] := {u : Classes (P G N) M // IsComparison u}

variable {G N M : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace N] [TopologicalSpace M] [MulAction G N] [ContinuousSMul G N]

/-- Evaluation on the identity of `N`. -/
def evaluate (a : A G N M) : Classes (P G N) M := a.app N (mk (EquivariantMap.id G N))

/-- Yoneda's formula gives every component of a transformation. -/
theorem evaluate_comp (a : A G N M) {X : Type u} [TopologicalSpace X]
    [MulAction G X] [ContinuousSMul G X] (c : EquivariantHomotopyClasses G X N) :
    (evaluate a).comp (PMap c) = a.app X c := by
  induction c using EquivariantHomotopyClasses.ind with
  | _ f => exact (a.natural f (mk (EquivariantMap.id G N))).symm

/-- Evaluation lands precisely in the comparison classes. -/
theorem evaluate_comparison (a : A G N M) : IsComparison (evaluate a) := by
  apply (tests_iff_comparison _).mp
  intro X _ _ _ hX
  simpa only [evaluate_comp] using (a.bijective hX)

/-- A comparison class acts on equivariant homotopy classes by pullback along `P f`. -/
def ofClass (v : C G N M) : A G N M where
  app _ _ _ _ c := v.val.comp (PMap c)
  natural := by
    intro X Y _ _ _ _ _ _ f c
    induction c using EquivariantHomotopyClasses.ind with
    | _ k => rw [precomp_mk, PMap_mk, PMap_mk, Classes.comp_assoc, Classes.comp_mk, map_comp]
  bijective := fun hX => (tests_iff_comparison _).mpr v.property _ hX

/-- Evaluation on `id_N` identifies the natural transformations bijective on
principal spaces with the comparison classes. -/
def evaluateEquiv : A G N M ≃ C G N M where
  toFun a := ⟨evaluate a, evaluate_comparison a⟩
  invFun := ofClass
  left_inv a := by
    apply A.ext
    funext X _ _ _ c
    exact evaluate_comp a c
  right_inv v := by
    apply Subtype.ext
    change v.val.comp (PMap (mk (EquivariantMap.id G N))) = v.val
    rw [PMap_mk, map_id, Classes.comp_id]

/-- **Tom Dieck I(8.19), second bijection.** Apply the natural bijection on the
principal object `EG × N` to the second projection. -/
def principalEquiv : B G N M ≃ C G N M := restrictEquiv.symm.trans evaluateEquiv

theorem principalEquiv_apply (b : B G N M) :
    (principalEquiv b).val = b.app (MilnorJoin G × N) prod_principal (mk (snd G N)) := rfl

/-- Compatibility of the three identifications. -/
theorem principalEquiv_restrict (a : A G N M) :
    principalEquiv (restrictEquiv a) = evaluateEquiv a := by
  exact congrArg evaluateEquiv (restrictEquiv.symm_apply_apply a)

/-- Under the bijection, pullback along a `G`-map computes its image under the
corresponding natural transformation. -/
theorem evaluateEquiv_natural (a : A G N M) {X : Type u} [TopologicalSpace X]
    [MulAction G X] [ContinuousSMul G X] (f : EquivariantMap G X N) :
    (evaluateEquiv a).val.comp (Classes.mk (map f)) = a.app X (mk f) :=
  evaluate_comp a (mk f)

end TopComb.BorelComparison
