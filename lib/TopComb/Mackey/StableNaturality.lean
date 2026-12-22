module

public import TopComb.Mackey.StableSplitting

/-!
# Naturality of the stable restriction map

A morphism of Mackey functors induces maps of relative family quotients. The stable
restriction map of IV (10.16) commutes with these maps.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

namespace TopComb.MackeyFunctor

open FinGSet BurnsideRing BurnsideOver BurnsideCat

universe u

variable {G : Type u} [Group G] [Finite G] {M N : MackeyFunctor.{u, u, u} G}
  {p : ℕ} [Fact p.Prime] {H : Subgroup G} (hH : ¬ p ∣ Nat.card H.WeylGroup)

/-- A morphism of Mackey functors commutes with both restriction and transfer. -/
structure Hom (M N : MackeyFunctor.{u, u, u} G) where
  app : ∀ S, M.obj S →+ N.obj S
  app_pull : ∀ {S T} (f : S ⟶ T) (x : M.obj T), app S (M.pull f x) = N.pull f (app T x)
  app_push : ∀ {S T} (f : S ⟶ T) (x : M.obj S), app T (M.push f x) = N.push f (app S x)

namespace Hom

variable (φ : Hom M N)

theorem app_burnsideAct (S : Action FintypeCat.{u} G) (a : BurnsideOver G S.V) (x : M.obj S) :
    φ.app S (M.burnsideAct S a x) = N.burnsideAct S a (φ.app S x) := by
  have h := induction_classOver (F₁ := (φ.app S).comp
    ((AddMonoidHom.eval x).comp (M.burnsideAct S)))
    (F₂ := (AddMonoidHom.eval (φ.app S x)).comp (N.burnsideAct S)) fun Y f => by
      change φ.app S (M.burnsideAct S (classOver Y.V (toHom f)) x) =
        N.burnsideAct S (classOver Y.V (toHom f)) (φ.app S x)
      rw [burnsideAct_classOver, burnsideAct_classOver, AddMonoidHom.comp_apply,
        AddMonoidHom.comp_apply, app_push, app_pull]
  exact DFunLike.congr_fun h a

/-- Morphisms are automatically A(G)-linear. -/
def linear (S : Action FintypeCat.{u} G) : M.obj S →ₗ[BurnsideRing G] N.obj S :=
  { φ.app S with map_smul' := fun a x => φ.app_burnsideAct S (scalarsAt S a) x }

/-- The induced map on localized Mackey values. -/
def loc (p : ℕ) [Fact p.Prime] (S : Action FintypeCat.{u} G) :
    M.pValue p S →ₗ[PLocal G p] N.pValue p S :=
  LocalizedModule.map (pSubmonoid G p) (φ.linear S)

theorem loc_pull {S T : Action FintypeCat.{u} G} (f : S ⟶ T) (x : M.pValue p T) :
    φ.loc p S (M.locPull (pSubmonoid G p) f x) =
      N.locPull (pSubmonoid G p) f (φ.loc p T x) := by
  induction x using LocalizedModule.induction_on with
  | h x d =>
    simp only [loc, locPull, LocalizedModule.map_mk]
    exact congrArg (fun y => LocalizedModule.mk y d) (φ.app_pull f x)

theorem loc_push {S T : Action FintypeCat.{u} G} (f : S ⟶ T) (x : M.pValue p S) :
    φ.loc p T (M.locPush (pSubmonoid G p) f x) =
      N.locPush (pSubmonoid G p) f (φ.loc p S x) := by
  induction x using LocalizedModule.induction_on with
  | h x d =>
    simp only [loc, locPush, LocalizedModule.map_mk]
    exact congrArg (fun y => LocalizedModule.mk y d) (φ.app_push f x)

/-- The component on stable relative classes is induced at G/H. -/
def stable : M.stableBlock hH →ₗ[PLocal G p] N.stableBlock hH :=
  ((relativeMap hH (φ.loc p (quotObj G H))).comp (M.stableBlock hH).subtype).codRestrict _
    fun y => by
      rw [mem_stableBlock, LinearMap.comp_apply, relativeInclusion_relativeMap, mem_stableValues,
        ← loc_pull, ← loc_pull]
      exact congrArg (φ.loc p _) ((M.mem_stableValues _).mp ((M.mem_stableBlock hH).mp y.2))

/-- Naturality of IV (10.16) in the Mackey functor. -/
theorem stable_blockRestriction (x : M.pValue p (point G)) :
    φ.stable hH (M.blockRestriction hH x) = N.blockRestriction hH (φ.loc p (point G) x) := by
  apply Subtype.ext
  change relativeMap hH (φ.loc p (quotObj G H)) (M.blockRestriction hH x).val = _
  rw [blockRestriction_apply, relativeMap_relativeProjection, loc_pull, blockRestriction_apply]

/-- The weighted section is natural as well. -/
theorem loc_weightedTransfer (y : M.stableBlock hH) :
    φ.loc p (point G) (M.weightedTransfer hH y) = N.weightedTransfer hH (φ.stable hH y) := by
  rw [weightedTransfer_apply, map_smul, loc_push, weightedTransfer_apply]
  change _ = blockWeight hH • N.locPush _ _ (relativeInclusion hH _
    (relativeMap hH (φ.loc p (quotObj G H)) y.val))
  rw [relativeInclusion_relativeMap]

end Hom

end TopComb.MackeyFunctor
