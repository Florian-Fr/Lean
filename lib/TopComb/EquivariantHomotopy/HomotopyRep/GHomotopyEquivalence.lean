module

public import TopComb.EquivariantHomotopy.FixedHomotopy
public import TopComb.EquivariantHomotopy.HomotopyRep.PairJoinAssoc

/-!
# Equivariant homotopy types and the join

The G-homotopy type of `X * Y` depends only on the G-homotopy types of the factors, and the join
is associative and commutative on G-homotopy types (tom Dieck, *Transformation Groups*, II §10,
p. 169).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction
open scoped unitInterval

namespace TopComb

/-- Two G-spaces have the same G-homotopy type. -/
def GHomotopyEquivalent (G X Y : Type*) [Group G] [TopologicalSpace X] [MulAction G X]
    [TopologicalSpace Y] [MulAction G Y] : Prop :=
  ∃ (f : GMap G X Y) (g : GMap G Y X), IsGHomotopic G (g.1.comp f.1) (ContinuousMap.id X) ∧
    IsGHomotopic G (f.1.comp g.1) (ContinuousMap.id Y)

variable {G X Y Z X' Y' : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
  [TopologicalSpace Y] [MulAction G Y] [TopologicalSpace Z] [MulAction G Z]
  [TopologicalSpace X'] [MulAction G X'] [TopologicalSpace Y'] [MulAction G Y']

namespace GHomotopyEquivalent

theorem of_homeomorph (e : X ≃ₜ Y) (he : ∀ (g : G) x, e (g • x) = g • e x) :
    GHomotopyEquivalent G X Y := by
  let f : GMap G X Y := ⟨⟨e, e.continuous⟩, he⟩
  let k : GMap G Y X := ⟨⟨e.symm, e.symm.continuous⟩, fun g y => by
    change e.symm _ = g • e.symm y
    rw [e.symm_apply_eq, he, e.apply_symm_apply]⟩
  have h₁ : k.1.comp f.1 = ContinuousMap.id X := ContinuousMap.ext e.symm_apply_apply
  have h₂ : f.1.comp k.1 = ContinuousMap.id Y := ContinuousMap.ext e.apply_symm_apply
  refine ⟨f, k, ?_, ?_⟩
  · rw [h₁]
    exact IsGHomotopic.refl (GMap.id : GMap G X X)
  · rw [h₂]
    exact IsGHomotopic.refl (GMap.id : GMap G Y Y)

variable (G X) in
theorem refl : GHomotopyEquivalent G X X := of_homeomorph (Homeomorph.refl X) fun _ _ => rfl

theorem symm (h : GHomotopyEquivalent G X Y) : GHomotopyEquivalent G Y X := by
  obtain ⟨f, g, h₁, h₂⟩ := h
  exact ⟨g, f, h₂, h₁⟩

theorem trans (h : GHomotopyEquivalent G X Y) (h' : GHomotopyEquivalent G Y Z) :
    GHomotopyEquivalent G X Z := by
  obtain ⟨f, g, h₁, h₂⟩ := h
  obtain ⟨f', g', h₁', h₂'⟩ := h'
  refine ⟨f'.comp f, g.comp g', ?_, ?_⟩
  · exact ((h₁'.comp_right f).comp_left g).trans h₁
  · exact ((h₂.comp_right g').comp_left f').trans h₂'

/-- The fixed spaces of G-homotopy equivalent spaces are homotopy equivalent. -/
theorem fixed (h : GHomotopyEquivalent G X Y) (H : Subgroup G) :
    Nonempty (ContinuousMap.HomotopyEquiv (fixedPoints H X) (fixedPoints H Y)) := by
  obtain ⟨f, g, h₁, h₂⟩ := h
  exact ⟨fixedHomotopyEquiv f g h₁ h₂ H⟩

/-- Dimension functions are carried along G-homotopy equivalences. -/
theorem hasDimensions [TopologicalSpace G] {d : Subgroup G → ℕ} (h : GHomotopyEquivalent G X Y)
    (hd : HomotopyRep.HasDimensions Y d) : HomotopyRep.HasDimensions X d := fun H hc =>
  ⟨(h.fixed H).some.trans (hd H hc).some⟩

end GHomotopyEquivalent

namespace PairJoin

/-- The join of two G-maps. -/
def gmap (f : GMap G X X') (g : GMap G Y Y') : GMap G (PairJoin X Y) (PairJoin X' Y') :=
  ⟨map f.1 g.1, fun k _ => ext rfl (fun _ _ => f.2 k _) fun _ _ => g.2 k _⟩

theorem map_gHomotopic {f f' : C(X, X')} {g g' : C(Y, Y')} (hf : IsGHomotopic G f f')
    (hg : IsGHomotopic G g g') : IsGHomotopic G (map f g) (map f' g') := by
  obtain ⟨F, hF, hF0, hF1⟩ := hf
  obtain ⟨K, hK, hK0, hK1⟩ := hg
  exact ⟨mapHomotopy F K, fun k t _ => ext rfl (fun _ _ => hF k t _) fun _ _ => hK k t _,
    fun _ => ext rfl (fun _ _ => hF0 _) fun _ _ => hK0 _,
    fun _ => ext rfl (fun _ _ => hF1 _) fun _ _ => hK1 _⟩

/-- The G-homotopy type of the join depends only on those of the factors (p. 169). -/
theorem gHomotopyEquivalent (h : GHomotopyEquivalent G X X') (h' : GHomotopyEquivalent G Y Y') :
    GHomotopyEquivalent G (PairJoin X Y) (PairJoin X' Y') := by
  obtain ⟨f, g, h₁, h₂⟩ := h
  obtain ⟨f', g', h₁', h₂'⟩ := h'
  exact ⟨gmap f f', gmap g g', map_gHomotopic h₁ h₁', map_gHomotopic h₂ h₂'⟩

variable (G X Y Z)

theorem comm_gHomotopyEquivalent : GHomotopyEquivalent G (PairJoin X Y) (PairJoin Y X) :=
  .of_homeomorph (comm X Y) fun _ _ => rfl

theorem assoc_gHomotopyEquivalent :
    GHomotopyEquivalent G (PairJoin (PairJoin X Y) Z) (PairJoin X (PairJoin Y Z)) :=
  .of_homeomorph (assoc X Y Z) smul_assocFun

end PairJoin

end TopComb
