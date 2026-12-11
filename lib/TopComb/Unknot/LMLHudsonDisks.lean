module

public import TopComb.Unknot.LMLHudsonShear

@[expose] public section

/-!
# Moving a disk while protecting a standard disk

In the base of the meridian induction, the remaining source is a second disk disjoint from the
disk already matched. Straighten a missing line by a box shear. The second disk then has nonzero
horizontal normal projection everywhere, so a single ambient move supported in a graph cap
realizes its prescribed parametrization while fixing the first disk.
-/

noncomputable section

open Set Metric Module TopComb

namespace TopComb.MW.LML

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev chartImage {B : Set E} {C : Set F} (e : PLEquiv B C) (X : Set E) : Set F :=
  {w | ∃ z : B, z.val ∈ X ∧ w = (e.toHomeomorph z).val}

/-- Change coordinates for a disk move relative to the ambient boundary and a protected set. -/
theorem diskMove_of_chart {n l : ℕ} {B X Y K : Set E} {C K' : Set F} (e : PLEquiv B C)
    (hX : IsProperBallPair n l B X) (hY : IsProperBallPair n l B Y) (f : PLEquiv X Y)
    (hfix : ∀ x : X, x.val ∈ plBoundary n B → (f.toHomeomorph x).val = x.val)
    (protect : ∀ x : B, x.val ∈ K → (e.toHomeomorph x).val ∈ K')
    (move : ∀ (pX : IsProperBallPair n l C (chartImage e X))
        (_pY : IsProperBallPair n l C (chartImage e Y)) (g : PLEquiv (chartImage e X) (chartImage e Y)),
      (∀ y : chartImage e X, y.val ∈ plBoundary n C → (g.toHomeomorph y).val = y.val) →
      ∃ V : PLEquiv C C, (∀ y : C, y.val ∈ plBoundary n C ∨ y.val ∈ K' → V.toHomeomorph y = y) ∧
        ∀ y : chartImage e X, (V.toHomeomorph ⟨y, pX.1.2.2 y.2⟩).val = (g.toHomeomorph y).val) :
    ∃ U : PLEquiv B B, (∀ x : B, x.val ∈ plBoundary n B ∨ x.val ∈ K → U.toHomeomorph x = x) ∧
      ∀ x : X, (U.toHomeomorph ⟨x, hX.1.2.2 x.2⟩).val = (f.toHomeomorph x).val := by
  let ix := e.restrictPair hX.1.2.2 (e.image_subset X) (e.mapsPair_image X)
  let iy := e.restrictPair hY.1.2.2 (e.image_subset Y) (e.mapsPair_image Y)
  let g := ix.symm.trans (f.trans iy)
  have eqX (x : X) : (⟨ix.toHomeomorph x, e.image_subset X (ix.toHomeomorph x).2⟩ : C) =
      e.toHomeomorph ⟨x, hX.1.2.2 x.2⟩ :=
    Subtype.ext (PLEquiv.restrictPair_apply e hX.1.2.2 (e.image_subset X) (e.mapsPair_image X) x)
  have eqY (y : Y) : (⟨iy.toHomeomorph y, e.image_subset Y (iy.toHomeomorph y).2⟩ : C) =
      e.toHomeomorph ⟨y, hY.1.2.2 y.2⟩ :=
    Subtype.ext (PLEquiv.restrictPair_apply e hY.1.2.2 (e.image_subset Y) (e.mapsPair_image Y) y)
  have eqG (x : X) : g.toHomeomorph (ix.toHomeomorph x) = iy.toHomeomorph (f.toHomeomorph x) := by
    change iy.toHomeomorph (f.toHomeomorph (ix.toHomeomorph.symm (ix.toHomeomorph x))) = _
    rw [Homeomorph.symm_apply_apply]
  obtain ⟨V, vb, vg⟩ := move
    (hX.of_pairPLHomeomorphic (e.image_subset X) ⟨e, e.mapsPair_image X⟩)
    (hY.of_pairPLHomeomorphic (e.image_subset Y) ⟨e, e.mapsPair_image Y⟩) g (by
      intro y hy
      obtain ⟨x, rfl⟩ := ix.toHomeomorph.surjective y
      have hy' := congrArg (fun u : C => u.val) (eqX x)
      have xb := (e.image_plBoundary hX.1.1 ⟨x, hX.1.2.2 x.2⟩).1 (hy' ▸ hy)
      rw [eqG]
      exact congrArg Subtype.val (((eqY (f.toHomeomorph x)).trans
        (congrArg e.toHomeomorph (Subtype.ext (hfix x xb)))).trans (eqX x).symm))
  refine ⟨(e.trans V).trans e.symm, fun x hx => ?_, fun x => ?_⟩
  · change e.toHomeomorph.symm (V.toHomeomorph (e.toHomeomorph x)) = x
    rw [vb _ (hx.imp ((e.image_plBoundary hX.1.1 x).2) (protect x)),
      Homeomorph.symm_apply_apply]
  · have vpx : V.toHomeomorph (e.toHomeomorph ⟨x, hX.1.2.2 x.2⟩) =
        e.toHomeomorph ⟨f.toHomeomorph x, hY.1.2.2 (f.toHomeomorph x).2⟩ := by
      calc
        _ = _ := congrArg V.toHomeomorph (eqX x).symm
        _ = _ := Subtype.ext ((vg (ix.toHomeomorph x)).trans (congrArg Subtype.val (eqG x)))
        _ = _ := eqY (f.toHomeomorph x)
    change (e.toHomeomorph.symm (V.toHomeomorph (e.toHomeomorph _))).val = _
    rw [vpx, Homeomorph.symm_apply_apply]

/-- The coordinate meridian with `b` tangential coordinates in the height box. -/
abbrev flatDisk (b c : ℕ) : Set ((Fin (b + c) → ℝ) × ℝ) :=
  {z | splitR b c z.1 = 0 ∧ z.2 = 0}

/-- A chart preserving the standard meridian in which every point of a sheet with zero
horizontal normal component already lies on the meridian. -/
theorem exists_missing_vertical_chart {b c : ℕ} {r : ℤ} (hd : r < c)
    {S : Set ((Fin (b+c) → ℝ) × ℝ)} (hDim : DimLE S r) :
    ∃ e : PLEquiv (heightBox (b+c) (-1) 1) (heightBox (b+c) (-1) 1),
      e.MapsPair (flatDisk b c) (flatDisk b c) ∧
      (∀ z, (e.toHomeomorph z).val.2 = z.val.2) ∧
      ∀ z, z.val ∈ S → splitR b c (e.toHomeomorph z).val.1 = 0 → z.val ∈ flatDisk b c := by
  let B := heightBox (b + c) (-1) 1
  let π := ((splitR b c).comp (ContinuousLinearMap.fst ℝ (Fin (b+c) → ℝ) ℝ)).prod
    (ContinuousLinearMap.snd ℝ (Fin (b+c) → ℝ) ℝ)
  obtain ⟨a, small, misses⟩ := exists_missing_small_slope hd
    (hDim.image π.toLinearMap.toAffineMap)
  let d := Fin.append (0 : Fin b → ℝ) a
  have hsmall (j : Fin (b+c)) : |d j| ≤ 1/3 := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · norm_num [d]
    · simpa [d] using small i
  obtain ⟨e, he⟩ := exists_straighten_slope d hsmall
  have slopes (z : B) : splitR b c (e.toHomeomorph z).val.1 = 0 ↔
      splitR b c z.val.1 = z.val.2 • a := by
    constructor
    · intro h
      funext j
      have eq := (he z).2.1 (Fin.natAdd b j) |>.1 (congrFun h j)
      simpa [d, splitR] using eq
    · intro h
      funext j
      apply ((he z).2.1 (Fin.natAdd b j)).2
      simpa [d, splitR] using congrFun h j
  refine ⟨e, fun z => ?_, fun z => (he z).1, fun z hz hn => ?_⟩
  · change (_ = 0 ∧ _ = 0) ↔ _ = 0 ∧ _ = 0
    rw [slopes, (he z).1]
    by_cases ht : z.val.2 = 0 <;> simp [ht]
  · have hz' := (slopes z).1 hn
    by_cases ht : z.val.2 = 0
    · exact ⟨by rwa [ht, zero_smul] at hz', ht⟩
    · exact False.elim (misses z.val.2 ht ⟨z, hz, Prod.ext hz' rfl⟩)

/-- A boundary-fixing ambient move of the second disk keeping the entire coordinate meridian
fixed. The finite affine dimension of the disks is below the horizontal normal rank. -/
theorem exists_move_rel_flatDisk {b c l : ℕ} (hl : 0 < l) (hd : l < c) (hc : l + 3 ≤ b + c + 1)
    (unknot : UnknotBallStmt l) {X Y : Set ((Fin (b + c) → ℝ) × ℝ)}
    (hX : IsProperBallPair (b + c + 1) l (heightBox (b + c) (-1) 1) X)
    (hY : IsProperBallPair (b + c + 1) l (heightBox (b + c) (-1) 1) Y)
    (hDim : DimLE (X ∪ Y) l) (dis : Disjoint (X ∪ Y) (flatDisk b c)) (f : PLEquiv X Y)
    (fix : ∀ z : X, z.val ∈ plBoundary (b+c+1) (heightBox (b+c) (-1) 1) → (f.toHomeomorph z).val = z.val) :
    ∃ U : PLEquiv (heightBox (b+c) (-1) 1) (heightBox (b+c) (-1) 1),
      (∀ z, z.val ∈ plBoundary (b+c+1) (heightBox (b+c) (-1) 1) ∨ z.val ∈ flatDisk b c →
        U.toHomeomorph z = z) ∧
        ∀ z : X, (U.toHomeomorph ⟨z, hX.1.2.2 z.2⟩).val = (f.toHomeomorph z).val := by
  let B := heightBox (b+c) (-1) 1
  obtain ⟨e, he, _, miss⟩ := exists_missing_vertical_chart (by exact_mod_cast hd) hDim
  apply diskMove_of_chart (K' := flatDisk b c) e hX hY f fix
  · exact fun z => (he z).2
  · intro pX pY g gfix
    apply exists_move_away_from_flat hl hc unknot (splitR b c) pX pY _ g gfix
    intro w hw htail
    obtain ⟨z, hz, rfl⟩ : ∃ z : B, z.val ∈ X ∪ Y ∧ w = (e.toHomeomorph z).val := by
      rcases hw with ⟨z, hx, rfl⟩ | ⟨z, hy, rfl⟩
      · exact ⟨z, Or.inl hx, rfl⟩
      · exact ⟨z, Or.inr hy, rfl⟩
    exact disjoint_left.1 dis hz (miss z hz htail)

end TopComb.MW.LML
