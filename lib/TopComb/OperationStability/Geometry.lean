module

public import TopComb.OperationStability.Interleaving

/-!
# Stability for open and closed Rips filtrations and the ambient Čech filtration

All estimates use extended distances, so neither compactness nor nonemptiness is
required. A correspondence controls both conventions for Rips simplices. For ambient
Čech complexes the witness can be kept fixed, giving the sharper constant one.
-/

@[expose] public section

noncomputable section

open CategoryTheory PaperLib.CategoryTheory
open TopComb.Persistence Metric
open scoped Classical ENNReal NNReal

universe u v w

namespace TopComb.OperationStability

section Rips

variable (X : Type u) [MetricSpace X]

/-- Open Rips simplices, with no simplices at nonpositive parameters. -/
def strictRips (a : ℝ) : PreAbstractSimplicialComplex X where
  faces := {σ | σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, dist x y < a}
  isRelLowerSet_faces := fun {_} hs =>
    ⟨hs.1, fun _ ht hn => ⟨hn, fun x hx y hy => hs.2 x (ht hx) y (ht hy)⟩⟩

theorem monotone_strictRips : Monotone (strictRips X) :=
  fun _ _ h _ hs => ⟨hs.1, fun x hx y hy => (hs.2 x hx y hy).trans_le h⟩

theorem mem_strictRips {r : ℝ} {s : Finset X} :
    s ∈ strictRips X r ↔ s.Nonempty ∧ diam (s : Set X) < r := by
  by_cases hr : 0 < r
  · exact AbstractSimplicialComplex.mem_vietorisRipsComplex_iff_diam_lt (hr := hr)
  · constructor
    · intro hs
      obtain ⟨x,hx⟩ := hs.1
      exact (hr (dist_nonneg.trans_lt (hs.2 x hx x hx))).elim
    · exact fun h => (hr (diam_nonneg.trans_lt h.2)).elim

/-- The filtration of §2.4.1 of arXiv:2503.17130. -/
abbrev openRips : ℝ ⥤ TopCat.{u} :=
  filteredRealization (strictRips X) (monotone_strictRips X)

/-- Definition 22 of arXiv:2212.01633, extended by the empty complex below zero. -/
abbrev closedRips : ℝ ⥤ TopCat.{u} :=
  filteredRealization (ripsComplex (dist : X → X → ℝ)) (monotone_ripsComplex _)

end Rips

variable {C : Type v} [Category.{w} C] (F : TopCat.{u} ⥤ C)

section

variable {X Y : Type u} [MetricSpace X] [MetricSpace Y]

theorem strict_shift {S : Set (X × Y)} {δ : ℝ}
    (h : ∀ p ∈ S, ∀ q ∈ S, dist p.2 q.2 ≤ dist p.1 q.1 + δ) :
    IsShiftSimplicial S (strictRips X) (strictRips Y) δ := by
  intro a σ hσ τ hτ hy
  refine ⟨hτ, fun y hy' z hz' => ?_⟩
  obtain ⟨x, hx, hxy⟩ := hy y hy'
  obtain ⟨x', hx', hxy'⟩ := hy z hz'
  exact (h _ hxy _ hxy').trans_lt (add_lt_add_left (hσ.2 x hx x' hx') δ)

/-- Passing from a bound for each correspondence to the extended Gromov–Hausdorff bound. -/
theorem le_gh_of_distortion {b : ℝ≥0∞}
    (h : ∀ S : Set (X × Y), IsCorrespondence S → ∀ δ : ℝ, 0 ≤ δ →
      (∀ p ∈ S, ∀ q ∈ S, |dist p.1 q.1 - dist p.2 q.2| ≤ δ) → b ≤ ENNReal.ofReal δ) :
    b ≤ 2 * correspondenceEGHDist X Y := by
  rw [correspondenceEGHDist_def, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  refine le_iInf₂ fun S hS => ?_
  by_cases hs : edistortion S = ⊤
  · rw [hs]; exact le_top
  refine (h S hS _ ENNReal.toReal_nonneg ?_).trans_eq (ENNReal.ofReal_toReal hs)
  intro p hp q hq
  have he := edist_dist_le_edistortion hp hq
  rw [edist_dist, Real.dist_eq] at he
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
    (he.trans_eq (ENNReal.ofReal_toReal hs).symm)

end

/-- Stability for the strict diameter convention. -/
theorem openRips_le (hF : Invariant F) (X Y : Type u) [MetricSpace X] [MetricSpace Y] :
    dI (openRips X ⋙ F) (openRips Y ⋙ F) ≤ 2 * correspondenceEGHDist X Y := by
  refine le_gh_of_distortion fun S hS δ hδ h => ?_
  refine dI_le_of_shift F _ _ hF hS hδ (strict_shift ?_) (strict_shift ?_)
  · intro p hp q hq
    linarith [(abs_le.mp (h p hp q hq)).1]
  · intro p hp q hq
    have hh := (abs_le.mp (h p.swap hp q.swap hq)).2
    simp only [Prod.fst_swap, Prod.snd_swap] at hh
    linarith

/-- Stability for the weak diameter inequality. -/
theorem closedRips_le (hF : Invariant F) (X Y : Type u) [MetricSpace X] [MetricSpace Y] :
    dI (closedRips X ⋙ F) (closedRips Y ⋙ F) ≤ 2 * correspondenceEGHDist X Y := by
  refine le_gh_of_distortion fun S hS δ hδ h => ?_
  refine dI_le_of_shift F _ _ hF hS hδ (isShiftSimplicial_rips ?_) (isShiftSimplicial_rips ?_)
  · intro p hp q hq
    linarith [(abs_le.mp (h p hp q hq)).1]
  · intro p hp q hq
    have hh := (abs_le.mp (h p.swap hp q.swap hq)).2
    simp only [Prod.fst_swap, Prod.snd_swap] at hh
    linarith

variable {E : Type u} [MetricSpace E]

/-- Ambient Čech complexes for closed balls with arbitrary centers of intersection. -/
abbrev cech (X : Set E) : ℝ ⥤ TopCat.{u} :=
  filteredRealization (ambientCechComplex X Set.univ) (monotone_dowkerComplex _)

/-- The ambient Čech estimate at radius scale. -/
theorem cech_le (hF : Invariant F) (X Y : Set E) :
    dI (cech X ⋙ F) (cech Y ⋙ F) ≤ hausdorffEDist X Y := by
  by_contra! ht
  obtain ⟨δ,hδ,hd,hlt⟩ := ENNReal.lt_iff_exists_real_btwn.mp ht
  have hS := isCorrespondence_of_hausdorffEDist_lt hd
  have hT := isCorrespondence_diagonal (Set.univ : Set E)
  refine hlt.not_ge (dI_le_of_shift F _ _ hF hS hδ
    (isShiftSimplicial_dowker hT.exists_right ?_)
    (isShiftSimplicial_dowker hT.exists_right ?_))
  · rintro ⟨x,y⟩ h ⟨z,w⟩ (rfl : z = w)
    have hx : dist (x : E) y < δ := h
    change dist (y : E) z ≤ dist (x : E) z + δ
    linarith [(abs_le.mp (abs_dist_sub_le (x : E) y z)).1]
  · rintro ⟨y,x⟩ h ⟨z,w⟩ (rfl : z = w)
    have hx : dist (x : E) y < δ := h
    change dist (x : E) z ≤ dist (y : E) z + δ
    linarith [(abs_le.mp (abs_dist_sub_le (x : E) y z)).2]

end TopComb.OperationStability
