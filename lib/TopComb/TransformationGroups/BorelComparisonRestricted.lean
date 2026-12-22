module

public import TopComb.TransformationGroups.BorelComparisonOver

/-!
# The Borel and orbit formulations on principal spaces

On `G-Bun`, the natural bijections into `[P(−),M]` and those into `[Q(−),M]`
correspond by precomposition with the projection to the orbit space. This also
expresses the first bijection of I(8.19) as literal restriction along the inclusion
of principal spaces.
-/

@[expose] public section

noncomputable section

namespace TopComb.BorelComparison

open MilnorJoin EquivariantHomotopyClasses

universe u

/-- The principal-space version written with the Borel functor. -/
@[ext]
structure Restricted (G N M : Type u) [Group G] [TopologicalSpace G] [TopologicalSpace N]
    [TopologicalSpace M] [MulAction G N] where
  app : ∀ (X : Type u) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X],
    IsNumerablePrincipal G X → (EquivariantHomotopyClasses G X N ≃ Classes (P G X) M)
  natural : ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction G X] [MulAction G Y] [ContinuousSMul G X] [ContinuousSMul G Y]
    (hX : IsNumerablePrincipal G X) (hY : IsNumerablePrincipal G Y)
    (f : EquivariantMap G X Y) (c : EquivariantHomotopyClasses G Y N),
    app X hX (precomp f c) = (app Y hY c).comp (Classes.mk (map f))

variable {G N M : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace N] [TopologicalSpace M] [MulAction G N]

/-- On `G-Bun`, precomposition by `r` changes the orbit target to the Borel target. -/
def borelRestricted (b : B G N M) : Restricted G N M where
  app X _ _ _ hX := (b.app X hX).trans (rEquiv hX)
  natural := by
    intro X Y _ _ _ _ _ _ hX hY f c
    change (b.app X hX (precomp f c)).comp (Classes.mk (r G X)) =
      ((b.app Y hY c).comp (Classes.mk (r G Y))).comp (Classes.mk (map f))
    rw [b.natural hX hY, Classes.comp_assoc, Classes.comp_assoc,
      Classes.comp_mk, Classes.comp_mk, r_natural]

/-- On `G-Bun` the two targets are naturally isomorphic. -/
def restrictedEquiv : B G N M ≃ Restricted G N M where
  toFun := borelRestricted
  invFun d := {
    app := fun X _ _ _ hX => (d.app X hX).trans (rEquiv hX).symm
    natural := by
      intro X Y _ _ _ _ _ _ hX hY f c
      change (rEquiv hX).symm (d.app X hX (precomp f c)) =
        ((rEquiv hY).symm (d.app Y hY c)).comp (Classes.mk (orbitMap f))
      apply (rEquiv hX).injective
      rw [Equiv.apply_symm_apply, d.natural hX hY, rEquiv_apply, Classes.comp_assoc,
        Classes.comp_mk, ← r_natural, ← Classes.comp_mk, ← Classes.comp_assoc, ← rEquiv_apply hY,
        Equiv.apply_symm_apply] }
  left_inv b := by
    apply B.ext
    funext X _ _ _ hX
    apply Equiv.ext
    intro c
    exact (rEquiv hX).symm_apply_apply (b.app X hX c)
  right_inv d := by
    apply Restricted.ext
    funext X _ _ _ hX
    apply Equiv.ext
    intro c
    exact (rEquiv hX).apply_symm_apply (d.app X hX c)

/-- Restriction along `G-Bun → G-Top` is a bijection. -/
def restrictionEquiv : A G N M ≃ Restricted G N M := restrictEquiv.trans restrictedEquiv

/-- On any principal test space the restricted component is the original one. -/
theorem restrictionEquiv_apply (a : A G N M) {X : Type u} [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] (hX : IsNumerablePrincipal G X) (c : EquivariantHomotopyClasses G X N) :
    (restrictionEquiv a).app X hX c = a.app X c :=
  (rEquiv hX).apply_symm_apply (a.app X c)

end TopComb.BorelComparison
