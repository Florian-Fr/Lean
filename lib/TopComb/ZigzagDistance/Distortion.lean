module

public import TopComb.ZigzagDistance.Restriction

/-!
# A hierarchy of persistence distortion distances

Corollary 6 of arXiv:1903.08298 with arbitrary basepoint sets and any
collection of homological degrees. The distance uses a Hausdorff comparison
of the diagrams over all basepoints, matching bars within each degree.
-/

@[expose] public section

noncomputable section

open Set TopComb.PersistenceModules
open scoped Classical NNReal ENNReal

namespace TopComb.ZigzagDistance

variable {A B C D : Type*}

theorem cut_twice {J W : Set ℝ} (h : J ⊆ W) (X : A → Set ℝ) :
    cut (cut X W) J = cut X J :=
  funext fun _ => (inter_assoc _ _ _).trans (congrArg _ (inter_eq_self_of_subset_right h))

/-- Restriction from a larger to a smaller window cannot increase cost. -/
theorem nested {J W : Set ℝ} (h : J ⊆ W) (hJ : J.OrdConnected) (hW : W.OrdConnected)
    {X : A → Set ℝ} {Y : B → Set ℝ}
    (hX : ∀ i, (X i).OrdConnected) (hY : ∀ i, (Y i).OrdConnected) :
    bottleneckDist (cut X J) (cut Y J) ≤ bottleneckDist (cut X W) (cut Y W) := by
  rw [← cut_twice h X, ← cut_twice h Y]
  exact bottleneck_cut (cut_connected hX hW) (cut_connected hY hW) hJ

/-- Hausdorff formula on a cost function between two families of diagrams. -/
def hausdorff (d : A → B → ℝ≥0∞) :=
  max (⨆ a, ⨅ b, d a b) (⨆ b, ⨅ a, d a b)

theorem hausdorff_mono {d d' : A → B → ℝ≥0∞} (h : ∀ a b, d a b ≤ d' a b) :
    hausdorff d ≤ hausdorff d' :=
  max_le_max (iSup_mono fun a => iInf_mono (h a))
    (iSup_mono fun b => iInf_mono fun a => h a b)

/-- One barcode for each basepoint and homological degree. -/
structure Family (A D : Type*) where
  /-- Occurrence indices may depend on both the point and the degree. -/
  Label : A → D → Type*
  /-- Real bars. -/
  bars : ∀ a d, Label a d → Set ℝ
  connected : ∀ a d i, (bars a d i).OrdConnected

variable (X : Family A D) (Y : Family B D)

/-- Local distortion in a window, using separate matchings by degree. -/
def distortion (W : Set ℝ) : ℝ≥0∞ :=
  hausdorff fun a b => ⨆ d, bottleneckDist (cut (X.bars a d) W) (cut (Y.bars b d) W)

/-- The global distortion, using the uncut barcodes. -/
def globalDistortion : ℝ≥0∞ :=
  hausdorff fun a b => ⨆ d, bottleneckDist (X.bars a d) (Y.bars b d)

theorem distortion_le_global {W : Set ℝ} (hW : W.OrdConnected) :
    distortion X Y W ≤ globalDistortion X Y :=
  hausdorff_mono fun a b => iSup_mono fun d =>
    bottleneck_cut (X.connected a d) (Y.connected b d) hW

/-- Corollary 6 of arXiv:1903.08298, applied in particular to the real
point sets of metric graphs and the two degrees zero and one. -/
theorem distortion_mono {r r' : ℝ} (h : r ≤ r') :
    distortion X Y (Icc 0 r) ≤ distortion X Y (Icc 0 r') :=
  hausdorff_mono fun a b => iSup_mono fun d =>
    nested (Icc_subset_Icc le_rfl h) ordConnected_Icc ordConnected_Icc
      (X.connected a d) (Y.connected b d)

end TopComb.ZigzagDistance
