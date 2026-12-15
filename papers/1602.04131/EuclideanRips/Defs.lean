module

public import EuclideanRips.Local
public import TopComb.Homotopy.Triad
public import TopComb.Combinatorics.Pseudomanifold.Normal

/-!
# The projection onto the shadow and the conjectures of Section 7

Definition 1.2 of arXiv:1602.04131: the projection `p : |R(X)| → S(X)` with its codomain
restricted to the shadow is `projShadow`.

The connected maps of Section 2 (`TopComb.IsZeroConnected`, `TopComb.IsOneConnected`) are in
`TopComb.Homotopy.Triad`, and the normal pseudomanifolds of Section 6
(`TopComb.Pseudomanifold.IsNormalPseudomanifold`, built from the library's
`IsConnectedComplex` and `HasConnectedLinks`) in `TopComb.Combinatorics.Pseudomanifold.Normal`.

Section 7: Conjectures 7.1 and 7.2 as propositions; no proof is asserted.
-/

@[expose] public section

noncomputable section

open Set TopComb

namespace EuclideanRips

/-! ### The projection onto the shadow -/

section Projection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The projection `p : |R(X)| → S(X)` of Definition 1.2 of arXiv:1602.04131, with its codomain
restricted to the shadow. -/
def projShadow (X : Finset E) : C(Nerve.Poly (Rips X 1), shadow X 1) where
  toFun x := ⟨proj X 1 x, range_proj X 1 ▸ Set.mem_range_self x⟩
  continuous_toFun := (continuous_proj X 1).subtype_mk _

@[simp] theorem coe_projShadow_apply (X : Finset E) (x : Nerve.Poly (Rips X 1)) :
    (projShadow X x : E) = proj X 1 x :=
  rfl

end Projection

/-! ### Section 7 -/

/-- Conjecture 7.1 of arXiv:1602.04131: for every finite `X ⊆ ℝ³` and `v ∈ X`, the inclusion
`S(X_v) ↪ S(X^v) ∩ S(X − v)` is `1`-connected. A proposition; no proof is asserted. -/
def Conjecture_7_1 : Prop :=
  open Classical in
  ∀ (X : Finset (EuclideanSpace ℝ (Fin 3))) (v : EuclideanSpace ℝ (Fin 3)), v ∈ X →
    IsOneConnected (⟨Set.inclusion (shadow_linkPts_subset X v),
      continuous_inclusion (shadow_linkPts_subset X v)⟩ :
        C(shadow (linkPts X v) 1, ↥(shadow (starPts X v) 1 ∩ shadow (X.erase v) 1)))

/-- Conjecture 7.2 of arXiv:1602.04131: for every finite `X ⊆ ℝⁿ`, the projection
`p : |R(X)| → S(X)` is injective on fundamental groups. A proposition; no proof is asserted. -/
def Conjecture_7_2 : Prop :=
  ∀ (n : ℕ) (X : Finset (EuclideanSpace ℝ (Fin n))) (x : Nerve.Poly (Rips X 1)),
    Function.Injective (FundamentalGroup.map (projShadow X) x)

end EuclideanRips
