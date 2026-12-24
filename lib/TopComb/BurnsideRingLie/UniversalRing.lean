module

public import TopComb.BurnsideRingLie.UniversalGroup
public import TopComb.EulerCharacteristicBundles.RetractRing
public import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
# The Burnside ring as the reduction of the ring of compact `G`-ENRs

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), display IV.(2.3) and Proposition IV.(2.4)
(p. 241), for the ring `U'(G)` of compact `G`-ENRs over a compact Lie group `G`.

* `EulerClassGroup.toBurnsideRingHom G`: the canonical homomorphism of rings `v : U'(G) → A(G)`,
  `u'(X) ↦ [X]`;
* `EulerClassGroup.ker_toBurnsideRingHom`: the kernel of `v` is the nilradical of `U'(G)`.
-/

@[expose] public section

noncomputable section

namespace TopComb

namespace EulerClassGroup

attribute [local instance] finiteFixedOrbits_of_fact

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

variable (G) in
/-- **The canonical homomorphism of rings `v : U'(G) → A(G)`** (tom Dieck, *Transformation Groups*,
display IV.(2.3) (p. 241)), `u'(X) ↦ [X]`. -/
def toBurnsideRingHom : EulerClassGroup G →+* LieBurnsideRing G :=
  { toBurnsideRing G with
    map_one' := toBurnsideRing_point
    map_mul' := fun x y => by
      change toBurnsideRing G (x * y) = toBurnsideRing G x * toBurnsideRing G y
      rw [← mulHom_eq_mul, toBurnsideRing_mulHom] }

/-- `v(u'(X)) = [X]`. -/
theorem toBurnsideRingHom_of (X : CompactGENR G) :
    toBurnsideRingHom G (of X) = LieBurnsideRing.ofGENR X := toBurnsideRing_of X

/-- `v : U'(G) → A(G)` is surjective. -/
theorem toBurnsideRingHom_surjective : Function.Surjective (toBurnsideRingHom G) :=
  toBurnsideRing_surjective

/-- **The kernel of `v : U'(G) → A(G)` is the nilradical of `U'(G)`** (tom Dieck, *Transformation
Groups*, Proposition IV.(2.4) (p. 241)). -/
theorem ker_toBurnsideRingHom :
    RingHom.ker (toBurnsideRingHom G) = nilradical (EulerClassGroup G) := by
  ext x
  rw [RingHom.mem_ker, mem_nilradical]
  refine (toBurnsideRing_eq_zero_iff x).trans (exists_congr fun k => ?_)
  have h : ∀ k, (mulHom G x)^[k] (of point) = x ^ k := fun k => by
    induction k with
    | zero => rw [pow_zero]; rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, mulHom_eq_mul, pow_succ']
  rw [h]

end EulerClassGroup

end TopComb
