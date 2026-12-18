module

public import MetricReconstruction.PersistenceRank
public import MetricReconstruction.PersistenceStability

@[expose] public section

/-!
# Finite-rank windows of q-tame persistence modules

A positive shift of a q-tame module has pointwise finite-dimensional image.
Taking this image gives a pointwise finite-dimensional persistence module
whose ranks are the ranks of the original module with the targets shifted.
It is interleaved with the original module. Off-diagonal rectangles have
nonnegative rank differences, additive under splitting the birth or death range.
-/

noncomputable section

open CategoryTheory PaperLib.CategoryTheory
open scoped NNReal ENNReal

namespace MetricReconstruction

variable {k : Type*} [Field k]

/-- A persistence module is q-tame if its maps across a strict increase in
scale have finite-dimensional image. -/
def IsQTamePersistenceModule (V : ℝ≥0 ⥤ ModuleCat k) : Prop :=
  ∀ ⦃s t : ℝ≥0⦄ (h : s < t), Module.Finite k ((V.map (homOfLE h.le)).hom.range)

/-- The structure maps of a persistence module to its translate by `δ`. -/
def persistenceShiftMap (V : ℝ≥0 ⥤ ModuleCat k) (δ : ℝ≥0) :
    V ⟶ PaperLib.CategoryTheory.Preorder.shiftFunctor δ ⋙ V where
  app s := V.map (homOfLE (le_add_of_nonneg_right (zero_le : 0 ≤ δ) : s ≤ s + δ))
  naturality s t f := by
    dsimp
    rw [← V.map_comp, ← V.map_comp]
    congr 1

/-- The pointwise image of the shift map, recording classes that survive a
shift of length `δ`. -/
def persistenceShiftImage (V : ℝ≥0 ⥤ ModuleCat k) (δ : ℝ≥0) : ℝ≥0 ⥤ ModuleCat k :=
  persistenceImage (persistenceShiftMap V δ)

theorem IsQTamePersistenceModule.finite_shiftImage_obj {V : ℝ≥0 ⥤ ModuleCat k}
    (hV : IsQTamePersistenceModule V) {δ : ℝ≥0} (hδ : 0 < δ) (t : ℝ≥0) :
    Module.Finite k ((persistenceShiftImage V δ).obj t) :=
  hV (lt_add_of_pos_right t hδ)

set_option backward.isDefEq.respectTransparency false in
/-- The shifted image is interleaved with the original persistence module. -/
def persistenceShiftImageInterleaving (V : ℝ≥0 ⥤ ModuleCat k) (δ : ℝ≥0) :
    Interleaving V (persistenceShiftImage V δ) (zero_le : 0 ≤ δ) := by
  let f := persistenceShiftMap V δ
  let q := persistenceToImage f
  let ι := persistenceFromImage f
  refine
    { φ := fun t => f.app t ≫ q.app (t + δ)
      ψ := ι.app
      naturality_φ := ?_
      naturality_ψ := ?_
      φ_ψ := ?_
      ψ_φ := ?_ }
  · intro s t h
    rw [← Category.assoc, f.naturality (homOfLE h), Category.assoc]
    change f.app s ≫ (V.map (homOfLE (add_le_add_left h δ)) ≫ q.app (t + δ)) = _
    rw [q.naturality (homOfLE (add_le_add_left h δ))]
    rfl
  · intro s t h
    exact ι.naturality (homOfLE h)
  · intro t
    rw [Category.assoc, ← NatTrans.comp_app, persistenceToImage_comp_fromImage]
    change V.map (homOfLE _) ≫ V.map (homOfLE _) = _
    rw [← V.map_comp]
    rfl
  · intro t
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    change (V.map (homOfLE (le_add_of_nonneg_right (zero_le : 0 ≤ δ) : t + δ + δ ≤ t + δ + δ + δ))).hom
      ((V.map (homOfLE (le_add_of_nonneg_right (zero_le : 0 ≤ δ) : t + δ ≤ t + δ + δ))).hom z.val)
      = (V.map (homOfLE (show t + δ ≤ t + δ + δ + δ from
        (le_add_of_nonneg_right (zero_le : 0 ≤ δ)).trans (le_add_of_nonneg_right (zero_le : 0 ≤ δ))))).hom z.val
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← V.map_comp]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- Ranks of the shifted image are original ranks with the target shifted
to the right. -/
theorem persistenceRank_shiftImage (V : ℝ≥0 ⥤ ModuleCat k) (δ : ℝ≥0)
    {s t : ℝ≥0} (h : s ≤ t) :
    persistenceRank (persistenceShiftImage V δ) h =
      persistenceRank V (h.trans (le_add_of_nonneg_right (zero_le : 0 ≤ δ))) := by
  let f := persistenceShiftMap V δ
  let g := (persistenceImage f).map (homOfLE h)
  let q := (persistenceToImage f).app s
  let ι := (persistenceFromImage f).app t
  have he : q ≫ g ≫ ι = V.map (homOfLE (h.trans (le_add_of_nonneg_right (zero_le : 0 ≤ δ)))) := by
    change (persistenceToImage f).app s ≫ (persistenceImage f).map (homOfLE h) ≫
      (persistenceFromImage f).app t = V.map (homOfLE (h.trans (le_add_of_nonneg_right (zero_le : 0 ≤ δ))))
    rw [← Category.assoc, ← (persistenceToImage f).naturality (homOfLE h), Category.assoc,
      ← NatTrans.comp_app, persistenceToImage_comp_fromImage]
    change V.map (homOfLE h) ≫ V.map (homOfLE _) = _
    rw [← V.map_comp]
    rfl
  unfold persistenceRank
  change Module.finrank k g.hom.range = _
  rw [← he, ← Category.assoc, ModuleCat.hom_comp, LinearMap.range_comp, ModuleCat.hom_comp,
    LinearMap.range_comp_of_range_eq_top g.hom
      (LinearMap.range_eq_top_of_surjective _ (persistenceToImage_surjective f s))]
  exact (Submodule.equivMapOfInjective ι.hom (persistenceFromImage_injective f t)
    g.hom.range).finrank_eq

/-- Four-corner nonnegativity for rectangles strictly separated from the
diagonal in the persistence diagram. Only the image ranks are required
to be finite. -/
theorem IsQTamePersistenceModule.fourCorner {V : ℝ≥0 ⥤ ModuleCat k}
    (hV : IsQTamePersistenceModule V) {a b c d : ℝ≥0}
    (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d) :
    persistenceRank V (hab.trans hbc.le) + persistenceRank V (hbc.le.trans hcd) ≤
      persistenceRank V hbc.le + persistenceRank V ((hab.trans hbc.le).trans hcd) := by
  let δ := c - b
  have hδ : 0 < δ := tsub_pos_of_lt hbc
  let W := persistenceShiftImage V δ
  have (t : ℝ≥0) : Module.Finite k (W.obj t) := hV.finite_shiftImage_obj hδ t
  have hc : b + δ = c := by rw [add_comm, tsub_add_cancel_of_le hbc.le]
  have hd : (d - δ) + δ = d :=
    tsub_add_cancel_of_le ((tsub_le_self : c - b ≤ c).trans hcd)
  have hbd : b ≤ d - δ := by
    apply le_of_add_le_add_right (a := δ)
    rw [hc, hd]
    exact hcd
  have h := persistenceRank_fourCorner W hab le_rfl hbd
  dsimp only [W] at h
  simp_rw [persistenceRank_shiftImage] at h
  -- Transport the rank proofs along the equalities of the target scales.
  have h₁ (t : ℝ≥0) (e : b + δ = t) (h' : a ≤ t) :
      persistenceRank V (hab.trans (le_add_of_nonneg_right (zero_le : 0 ≤ δ))) =
        persistenceRank V h' := by
    subst t
    rfl
  have h₂ (t : ℝ≥0) (e : b + δ = t) (h' : b ≤ t) :
      persistenceRank V (le_add_of_nonneg_right (zero_le : 0 ≤ δ) : b ≤ b + δ) =
        persistenceRank V h' := by
    subst t
    rfl
  have h₃ (s t : ℝ≥0) (hs : s ≤ d - δ) (e : (d - δ) + δ = t) (h' : s ≤ t) :
      persistenceRank V (hs.trans (le_add_of_nonneg_right (zero_le : 0 ≤ δ))) =
        persistenceRank V h' := by
    subst t
    rfl
  rw [h₁ c hc (hab.trans hbc.le), h₂ c hc hbc.le,
    h₃ b d hbd hd (hbc.le.trans hcd),
    h₃ a d (hab.trans hbd) hd ((hab.trans hbc.le).trans hcd)] at h
  exact h

/-- The rank difference for the rectangle with birth range `(a,b]` and
death range `(c,d]`, strictly separated from the diagonal by `b < c`. -/
def persistenceRectangleCount (V : ℝ≥0 ⥤ ModuleCat k) {a b c d : ℝ≥0}
    (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d) : ℕ :=
  ((persistenceRank V hbc.le : ℤ) + persistenceRank V ((hab.trans hbc.le).trans hcd) -
    persistenceRank V (hab.trans hbc.le) - persistenceRank V (hbc.le.trans hcd)).toNat

/-- In a q-tame module the rectangle count is the integer rank difference. -/
theorem persistenceRectangleCount_cast {V : ℝ≥0 ⥤ ModuleCat k}
    (hV : IsQTamePersistenceModule V) {a b c d : ℝ≥0}
    (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d) :
    (persistenceRectangleCount V hab hbc hcd : ℤ) =
      (persistenceRank V hbc.le : ℤ) + persistenceRank V ((hab.trans hbc.le).trans hcd) -
        persistenceRank V (hab.trans hbc.le) - persistenceRank V (hbc.le.trans hcd) := by
  have h := hV.fourCorner hab hbc hcd
  exact Int.toNat_of_nonneg (by omega)

/-- Rectangle counts add under a split of the birth range. -/
theorem persistenceRectangleCount_add_birth {V : ℝ≥0 ⥤ ModuleCat k}
    (hV : IsQTamePersistenceModule V) {a b₁ b₂ c d : ℝ≥0}
    (ha : a ≤ b₁) (hb : b₁ ≤ b₂) (hbc : b₂ < c) (hcd : c ≤ d) :
    persistenceRectangleCount V (ha.trans hb) hbc hcd =
      persistenceRectangleCount V ha (hb.trans_lt hbc) hcd +
        persistenceRectangleCount V hb hbc hcd := by
  apply Int.ofNat_inj.mp
  push_cast [persistenceRectangleCount_cast hV]
  ring

/-- Rectangle counts add under a split of the death range. -/
theorem persistenceRectangleCount_add_death {V : ℝ≥0 ⥤ ModuleCat k}
    (hV : IsQTamePersistenceModule V) {a b c d₁ d₂ : ℝ≥0}
    (hab : a ≤ b) (hbc : b < c) (hc : c ≤ d₁) (hd : d₁ ≤ d₂) :
    persistenceRectangleCount V hab hbc (hc.trans hd) =
      persistenceRectangleCount V hab hbc hc +
        persistenceRectangleCount V hab (hbc.trans_le hc) hd := by
  apply Int.ofNat_inj.mp
  push_cast [persistenceRectangleCount_cast hV]
  ring

end MetricReconstruction
