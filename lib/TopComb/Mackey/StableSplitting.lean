module

public import TopComb.Mackey.Localization
public import TopComb.BurnsideRing.FamilyModules

/-!
# Stable elements and the p-local splitting of a Mackey functor

Finite-group Mackey version of tom Dieck, *Transformation Groups*, IV (10.16)–(10.17).
The component at H is restriction to G/H followed by multiplication by e(H). The target
consists of relative family classes whose pullbacks along the two projections
agree. Transfer, weighted by the inverse of [G/H] on the block, is a section.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

namespace TopComb.MackeyFunctor

open FinGSet BurnsideRing

universe u

variable {G : Type u} [Group G] [Finite G] (M : MackeyFunctor.{u, u, u} G)
  {p : ℕ} [Fact p.Prime] {H : Subgroup G} (hH : ¬ p ∣ Nat.card H.WeylGroup)

/-- The p-local Mackey value at S. -/
abbrev pValue (p : ℕ) [Fact p.Prime] (S : Action FintypeCat.{u} G) :=
  M.locValue (pSubmonoid G p) S

/-- The stable relative family classes at G/H, defined by equality on the fibre square. -/
def stableBlock : Submodule (PLocal G p) (relativeModule H p (M.pValue p (quotObj G H))) :=
  LinearMap.ker
    (relativeMap hH (M.locPull (pSubmonoid G p) (left (quotObj G H))) -
      relativeMap hH (M.locPull (pSubmonoid G p) (right (quotObj G H))))

lemma mem_stableBlock {y : relativeModule H p (M.pValue p (quotObj G H))} :
    y ∈ M.stableBlock hH ↔
      relativeInclusion hH _ y ∈ M.stableValues (pSubmonoid G p) (quotObj G H) := by
  rw [stableBlock, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero,
    ← (relativeInclusion_injective hH).eq_iff, relativeInclusion_relativeMap,
    relativeInclusion_relativeMap, mem_stableValues]

/-- IV (10.16) in the Mackey functor setting. -/
def blockRestriction : M.pValue p (point G) →ₗ[PLocal G p] M.stableBlock hH :=
  ((relativeProjection hH _).comp
    (M.locPull (pSubmonoid G p) (terminal.from (quotObj G H)))).codRestrict _ fun x => by
      rw [mem_stableBlock, LinearMap.comp_apply, relativeInclusion_relativeProjection]
      exact Submodule.smul_mem _ _ (M.locPull_mem_stableValues _ _ x)

lemma blockRestriction_apply (x : M.pValue p (point G)) :
    (M.blockRestriction hH x).val =
      relativeProjection hH _ (M.locPull (pSubmonoid G p) (terminal.from (quotObj G H)) x) := rfl

/-- The section given by transfer and the block inverse of [G/H]. -/
def weightedTransfer : M.stableBlock hH →ₗ[PLocal G p] M.pValue p (point G) :=
  blockWeight hH • (M.locPush (pSubmonoid G p) (terminal.from (quotObj G H))).comp
    ((relativeInclusion hH _).comp (M.stableBlock hH).subtype)

lemma weightedTransfer_apply (y : M.stableBlock hH) :
    M.weightedTransfer hH y = blockWeight hH •
      M.locPush (pSubmonoid G p) (terminal.from (quotObj G H))
        (relativeInclusion hH _ y.val) := rfl

/-- IV (10.17)(ii), split surjectivity by weighted induction. -/
theorem blockRestriction_weightedTransfer (y : M.stableBlock hH) :
    M.blockRestriction hH (M.weightedTransfer hH y) = y := by
  apply Subtype.ext
  rw [blockRestriction_apply, weightedTransfer_apply, map_smul,
    locPull_locPush_of_stable _ _ ((M.mem_stableBlock hH).mp y.2)]
  change relativeProjection hH _ (blockWeight hH •
    algebraMap (BurnsideRing G) (PLocal G p) (classOf (G ⧸ H)) • relativeInclusion hH _ y.val) = _
  rw [classOf_quotient, ← mul_smul]
  change relativeProjection hH _ (blockIdempotent hH • relativeInclusion hH _ y.val) = _
  rw [block_smul_relativeInclusion, relativeProjection_relativeInclusion]

/-- In the other order the composite is the projection e(H). -/
theorem weightedTransfer_blockRestriction (x : M.pValue p (point G)) :
    M.weightedTransfer hH (M.blockRestriction hH x) = blockIdempotent hH • x := by
  rw [weightedTransfer_apply, blockRestriction_apply, relativeInclusion_relativeProjection,
    map_smul, locPush_locPull_point,
    smul_comm (blockWeight hH) (blockIdempotent hH)]
  change blockIdempotent hH • blockWeight hH •
    algebraMap (BurnsideRing G) (PLocal G p) (classOf (G ⧸ H)) • x = _
  rw [classOf_quotient, ← mul_smul (blockWeight hH), ← mul_smul]
  exact congrArg (· • x) (isIdempotentElem_blockIdempotent hH).eq

/-- IV (10.17)(i). The component r_H exhibits its target as localization at q(H,p). -/
theorem isLocalizedModule_blockRestriction :
    IsLocalizedModule (primeIdeal H p).primeCompl
      ((M.blockRestriction hH).restrictScalars (BurnsideRing G)) :=
  isLocalizedModule_of_block hH _ (M.weightedTransfer hH)
    (M.blockRestriction_weightedTransfer hH) (M.weightedTransfer_blockRestriction hH)

/-- The isomorphism induced by r_H after localization. -/
def localizedBlockEquiv :
    LocalizedModule (primeIdeal H p).primeCompl (M.pValue p (point G)) ≃ₗ[BurnsideRing G]
      M.stableBlock hH := by
  letI := M.isLocalizedModule_blockRestriction hH
  exact IsLocalizedModule.iso (primeIdeal H p).primeCompl
    ((M.blockRestriction hH).restrictScalars (BurnsideRing G))

lemma localizedBlockEquiv_mk (x : M.pValue p (point G)) :
    M.localizedBlockEquiv hH (LocalizedModule.mk x 1) = M.blockRestriction hH x := by
  let := M.isLocalizedModule_blockRestriction hH
  exact IsLocalizedModule.iso_mk_one (primeIdeal H p).primeCompl
    ((M.blockRestriction hH).restrictScalars (BurnsideRing G)) x

/-- IV (10.17)(iii). Simultaneous restriction to the stable summands. -/
def stableBlockProductEquiv (p : ℕ) [Fact p.Prime] :
    M.pValue p (point G) ≃ₗ[PLocal G p] ∀ i : DefiningClass G p, M.stableBlock i.2 :=
  splitBlockProductEquiv (G := G) (p := p) (X := M.pValue p (point G))
    (Y := fun i => ↥(M.stableBlock i.2)) (fun i => M.blockRestriction i.2)
    (fun i => M.weightedTransfer i.2)
    (fun i => M.blockRestriction_weightedTransfer i.2)
    (fun i => M.weightedTransfer_blockRestriction i.2)

lemma stableBlockProductEquiv_apply (x : M.pValue p (point G)) (i : DefiningClass G p) :
    M.stableBlockProductEquiv p x i = M.blockRestriction i.2 x := rfl

end TopComb.MackeyFunctor
