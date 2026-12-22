module

public import TopComb.EquivariantHomotopy.HomotopyRepresentation
public import TopComb.GCW.WhiteheadSets

/-!
# Restricting equivariant homotopy equivalences to fixed spaces

The dimension function of tom Dieck II(10.3) depends only on the
equivariant homotopy class of the space. Restriction uses the same two
maps and the two given equivariant homotopies for every subgroup.
-/

@[expose] public section

namespace TopComb

open MulAction
open scoped unitInterval

variable {G X Y : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
  [TopologicalSpace Y] [MulAction G Y]

/-- Restrict a homotopy through equivariant maps to the fixed spaces. -/
theorem IsGHomotopic.fixed {f f' : GMap G X Y} (h : IsGHomotopic G f.1 f'.1)
    (H : Subgroup G) :
    (fixedSetMap f.1 f.2 H).Homotopic (fixedSetMap f'.1 f'.2 H) := by
  obtain ⟨F, hF, h₀, h₁⟩ := h
  have hf (p : I × fixedPoints H X) : F (p.1, p.2.val) ∈ fixedPoints H Y := by
    intro g
    change (g : G) • F (p.1, p.2.val) = _
    rw [← hF, show (g : G) • p.2.val = p.2.val from p.2.property g]
  exact ⟨⟨⟨fun p => ⟨_, hf p⟩, (F.continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩,
    fun x => Subtype.ext (h₀ x), fun x => Subtype.ext (h₁ x)⟩⟩

/-- The fixed-space equivalence induced by equivariant homotopy inverses. -/
def fixedHomotopyEquiv (f : GMap G X Y) (g : GMap G Y X)
    (hX : IsGHomotopic G (g.1.comp f.1) (ContinuousMap.id X))
    (hY : IsGHomotopic G (f.1.comp g.1) (ContinuousMap.id Y)) (H : Subgroup G) :
    ContinuousMap.HomotopyEquiv (fixedPoints H X) (fixedPoints H Y) where
  toFun := fixedSetMap f.1 f.2 H
  invFun := fixedSetMap g.1 g.2 H
  left_inv := hX.fixed (f := g.comp f) (f' := GMap.id) H
  right_inv := hY.fixed (f := f.comp g) (f' := GMap.id) H

/-- Equivariant homotopy invariance of the dimension function. -/
theorem HomotopyRep.HasDimensions.homotopy_invariant [TopologicalSpace G]
    {d d' : Subgroup G → ℕ}
    (hd : HomotopyRep.HasDimensions X d) (hd' : HomotopyRep.HasDimensions Y d')
    (f : GMap G X Y) (g : GMap G Y X)
    (hX : IsGHomotopic G (g.1.comp f.1) (ContinuousMap.id X))
    (hY : IsGHomotopic G (f.1.comp g.1) (ContinuousMap.id Y)) (H : Subgroup G)
    (hc : IsClosed (H : Set G)) : d H = d' H :=
  hd.congr hd' H hc (fixedHomotopyEquiv f g hX hY H)

end TopComb
