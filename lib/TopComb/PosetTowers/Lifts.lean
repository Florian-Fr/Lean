module

public import TopComb.PosetTowers.Homology
public import TopComb.PosetTowers.Resolution

/-!
# Lifts of differentials and the correction term

Diagram (9) of arXiv:2505.08755. Only the first three projective modules of
the left resolution, the first two of the middle resolution and the first
of the right resolution enter the block maps. Lifting their composite into
the left relations produces the correction without extending the resolutions.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules
open scoped Classical

universe u

namespace TopComb.PosetTowers

variable {P : Type u} [Preorder P] {k : Type} [Field k]

variable {S : Segment P k}

/-- The relevant part of diagram (9) of arXiv:2505.08755. -/
structure Lifts (S : Segment P k) where
  /-- Right projective generators. -/
  U : Generators S.R
  /-- Middle projective resolution. -/
  V : Resolution S.C
  /-- Left projective resolution. -/
  W : Resolution S.L
  /-- Lift of the incoming differential on generators. -/
  d : U.G ⟶ V.G
  /-- Lift of the outgoing differential on generators. -/
  e : V.G ⟶ W.G
  /-- Lift of the outgoing differential on relations. -/
  r : V.R ⟶ W.R
  lift_d : ∀ s x, (V.α.app s).hom ((d.app s).hom x) = (S.d.app s).hom ((U.α.app s).hom x)
  lift_e : ∀ s x, (W.α.app s).hom ((e.app s).hom x) = (S.e.app s).hom ((V.α.app s).hom x)
  lift_r : ∀ s x, (W.p.app s).hom ((r.app s).hom x) = (e.app s).hom ((V.p.app s).hom x)

/-- Lift the composite of the two maps on generators into the left relations. -/
structure Correction (F : Lifts S) where
  /-- Correction column, equation (15). -/
  θ : F.U.G ⟶ F.W.R
  homotopy : ∀ s x, (F.W.p.app s).hom ((θ.app s).hom x) =
    (F.e.app s).hom ((F.d.app s).hom x)

namespace Lifts

/-- Partial lifts for any given projective resolutions. -/
theorem nonempty (U : Generators S.R) (V : Resolution S.C) (W : Resolution S.L) :
    ∃ F : Lifts S, F.U = U ∧ F.V = V ∧ F.W = W := by
  obtain ⟨d, hd⟩ := U.graded.factor (U.α ≫ S.d) V.α (fun s _ => V.onto s _)
  obtain ⟨e, he⟩ := V.graded.factor (V.α ≫ S.e) W.α (fun s _ => W.onto s _)
  have hr (s) (x) : ((V.p ≫ e).app s).hom x ∈ LinearMap.range (W.p.app s).hom := by
    rw [W.first s, LinearMap.mem_ker, comp_val, he, comp_val, V.first.zero, map_zero]
  obtain ⟨r, h⟩ := V.rel.factor _ W.p hr
  exact ⟨⟨U, V, W, d, e, r, hd, he, h⟩, rfl, rfl, rfl⟩

/-- Existence of the correction in (15) of arXiv:2505.08755 for arbitrary lifts. -/
theorem correction (F : Lifts S) : Nonempty (Correction F) := by
  have h (s) (x) : ((F.d ≫ F.e).app s).hom x ∈ LinearMap.range (F.W.p.app s).hom := by
    rw [F.W.first s, LinearMap.mem_ker, comp_val, F.lift_e, F.lift_d, S.zero]
  obtain ⟨θ, hθ⟩ := F.U.graded.factor _ F.W.p h
  exact ⟨⟨θ, hθ⟩⟩

/-- The choices of projectives and lifts can be made for any finite segment. -/
def ofFinite [Finite P] (hR : IsPointwiseFinite S.R) (hC : IsPointwiseFinite S.C)
    (hL : IsPointwiseFinite S.L) : Lifts S :=
  (nonempty (S := S) (Generators.ofFinite hR)
    (Resolution.ofFinite hC) (Resolution.ofFinite hL)).choose

end Lifts

end TopComb.PosetTowers
