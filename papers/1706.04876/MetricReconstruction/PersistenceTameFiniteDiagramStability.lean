module

public import MetricReconstruction.PersistenceTameGridMatching
public import MetricReconstruction.PersistenceTameDiagramApproximation
public import MetricReconstruction.PersistenceTameDiagramMatching
public import MetricReconstruction.PersistenceTameFiniteDiagram

@[expose] public section

/-!
# Bottleneck stability for eventually zero q-tame persistence

Finite grid samples approximate the canonical diagrams and the original
persistence modules. Comparing the finite barcodes and taking the limit
gives the bottleneck bound. Padding includes bars of birth zero.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits PaperLib.CategoryTheory
open scoped NNReal ENNReal

namespace MetricReconstruction

universe u

variable {k : Type u} [Field k] {V W : ℝ≥0 ⥤ ModuleCat.{u} k}

private theorem persistenceRank_eq_zero_of_source {s t : ℝ≥0} (h : s ≤ t)
    (hz : IsZero (V.obj s)) : persistenceRank V h = 0 := by
  have hm : V.map (homOfLE h) = 0 := hz.eq_of_src _ _
  rw [persistenceRank, hm, ModuleCat.hom_zero, LinearMap.range_zero]
  exact finrank_bot k _

private theorem le_birth_of_zeroBelow {L : ℝ≥0} (hz : ∀ t < L, IsZero (V.obj t))
    {p : ℝ≥0 × ℝ≥0} (hp : 0 < persistencePointMultiplicity V p) : L ≤ p.1 := by
  by_contra! h
  have hpos := persistencePointMultiplicity_pos_imp V hp
  obtain ⟨b, hb, hb'⟩ := exists_between (lt_min h hpos.2)
  have hbL := hb'.trans_le (min_le_left _ _)
  have hbD := hb'.trans_le (min_le_right _ _)
  obtain ⟨c, hc, hc'⟩ := exists_between hbD
  have hd : p.2 < p.2 + 1 := lt_add_of_pos_right _ zero_lt_one
  let R : PersistenceDiagramRectangle := ⟨0, b, c, p.2 + 1, zero_le, hc, hc'.le.trans hd.le⟩
  have hR : R.Contains p := ⟨hpos.1, hb, hc', hd⟩
  have hzero₁ := hz 0 (hpos.1.trans h)
  have hzero₂ := hz b hbL
  have he : R.count V = 0 := by
    unfold PersistenceDiagramRectangle.count persistenceRectangleCount
    rw [persistenceRank_eq_zero_of_source _ hzero₁, persistenceRank_eq_zero_of_source _ hzero₂]
    simp only [persistenceRank_eq_zero_of_source _ hzero₁,
      persistenceRank_eq_zero_of_source _ hzero₂, Int.natCast_zero, add_zero, sub_zero, Int.toNat_zero]
  exact hp.not_ge ((persistencePointMultiplicity_le_count V hR).trans_eq he)

private theorem gridBarcode_birth_gt_one_of_zeroBelow {J : Type} [Finite J]
    {bars : J → PersistenceBar} {L δ : ℝ≥0} (hδ : 0 < δ) (hδL : δ < L)
    (hz : ∀ t < L, IsZero (V.obj t)) (birth : J → ℕ)
    (hb : ∀ j, (bars j).birth = (birth j : ℝ≥0) * δ)
    (e : barModule k bars ≅ persistenceUniformGridFloor δ ⋙ persistenceShiftImage V δ)
    (j : J) : 1 < birth j := by
  by_contra! hn
  let a := birth j
  have ha : (a : ℝ≥0) * δ < L := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) zero_le).trans_lt
    (by simpa only [Nat.cast_one, one_mul] using hδL)
  have hr := persistenceRank_eq_of_iso e (show (a : ℝ≥0) * δ ≤ a * δ from le_rfl)
  rw [persistenceRank_grid_shiftImage V hδ (le_refl a), persistenceRank_eq_zero_of_source _ (hz _ ha),
    persistenceRank_barModule] at hr
  have hn' : Nonempty {i : J // (bars i).birth ≤ (a : ℝ≥0) * δ ∧
      (((a : ℝ≥0) * δ : ℝ≥0) : ℝ≥0∞) < (bars i).death} :=
    ⟨⟨j, (hb j).le, (hb j) ▸ (bars j).birth_lt_death⟩⟩
  exact ((Finite.card_pos_iff.mpr hn').ne' hr)

/-- For an eventually zero q-tame module that vanishes below a positive
scale, finite barcodes approximate both the module and its canonical diagram. -/
theorem exists_finiteBarcode_matching_interiorDiagram_of_qTame
    (hV : IsQTamePersistenceModule V) {L₀ L₁ : ℝ≥0} (hL₀ : 0 < L₀)
    (hz₀ : ∀ t < L₀, IsZero (V.obj t)) (hz₁ : ∀ t, L₁ ≤ t → IsZero (V.obj t))
    {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ (J : Type) (_ : Finite J) (bars : J → PersistenceBar),
      (∀ j, (bars j).death ≠ ⊤) ∧
      Nonempty (Interleaving V (barModule k bars) (zero_le : 0 ≤ ε)) ∧
      Nonempty (PersistencePartialMatching (persistenceInteriorDiagramBar V) bars ε) := by
  obtain ⟨δ, hδ, hδ', hc⟩ := exists_persistenceDiagramGridClean_lt hV (lt_min hL₀ (half_pos hε))
  have hδL := hδ'.trans_le (min_le_left _ _)
  have hδε : δ + δ ≤ ε := calc
    _ ≤ ε / 2 + ε / 2 := add_le_add (hδ'.le.trans (min_le_right _ _)) (hδ'.le.trans (min_le_right _ _))
    _ = ε := by ring
  obtain ⟨J, hJ, bars, hends, ⟨e⟩⟩ := hV.exists_shiftImage_gridBarcode hz₁ hδ
  choose birth death hpos hb hd using hends
  have hfinite (j : J) : (bars j).death ≠ ⊤ := by
    rw [hd j]
    exact ENNReal.coe_ne_top
  have hbirth := gridBarcode_birth_gt_one_of_zeroBelow hδ hδL hz₀ birth hb e
  have hmin (a : PersistenceInteriorDiagramLabel V) : δ ≤ a.1.val.1 :=
    hδL.le.trans (le_birth_of_zeroBelow hz₀ a.1.property)
  obtain ⟨m⟩ := nonempty_persistencePartialMatching_interiorDiagram_gridBarcode
    hV bars hδ hc hmin birth death hb hd hbirth hpos e
  let I := ((persistenceShiftImageInterleaving V δ).trans
    (persistenceUniformGridInterleaving (persistenceShiftImage V δ) hδ)).trans (Interleaving.ofIso e.symm)
  exact ⟨J, hJ, bars, hfinite, ⟨I.mono (by simpa only [add_zero] using hδε)⟩,
    ⟨m.mono (le_self_add.trans hδε)⟩⟩

/-- Interleaving bounds the bottleneck distance of interior diagrams when
the q-tame modules are zero below positive scales and above finite scales. -/
theorem persistenceInteriorDiagramBottleneckDistance_le_interleavingDist
    (hV : IsQTamePersistenceModule V) (hW : IsQTamePersistenceModule W)
    {LV₀ LW₀ LV₁ LW₁ : ℝ≥0} (hLV₀ : 0 < LV₀) (hLW₀ : 0 < LW₀)
    (hVz₀ : ∀ t < LV₀, IsZero (V.obj t)) (hWz₀ : ∀ t < LW₀, IsZero (W.obj t))
    (hVz₁ : ∀ t, LV₁ ≤ t → IsZero (V.obj t)) (hWz₁ : ∀ t, LW₁ ≤ t → IsZero (W.obj t)) :
    persistenceBottleneckDistance (persistenceInteriorDiagramBar V) (persistenceInteriorDiagramBar W) ≤
      interleavingDist (AddMonoidHom.id NNReal) monotone_id V W := by
  apply persistenceBottleneckDistance_le_of_approximations
  intro ε hε
  obtain ⟨A, hA, barsA, hAfin, ⟨IA⟩, ⟨mA⟩⟩ :=
    exists_finiteBarcode_matching_interiorDiagram_of_qTame hV hLV₀ hVz₀ hVz₁ hε
  obtain ⟨B, hB, barsB, hBfin, ⟨IB⟩, ⟨mB⟩⟩ :=
    exists_finiteBarcode_matching_interiorDiagram_of_qTame hW hLW₀ hWz₀ hWz₁ hε
  exact ⟨A, B, barsA, barsB, persistenceBottleneckDistance_le_of_matching mA,
    persistenceBottleneckDistance_le_of_matching mB.symm,
    persistenceBottleneckDistance_le_of_finite_approximants barsA barsB hAfin hBfin IA IB⟩

/-- An interleaving between eventually zero q-tame modules gives a matching
of the finite-death diagrams, including birth-zero labels, at the same shift. -/
theorem nonempty_persistenceFiniteDiagramMatching_of_interleaving
    (hV : IsQTamePersistenceModule V) (hW : IsQTamePersistenceModule W)
    {LV LW : ℝ≥0} (hVz : ∀ t, LV ≤ t → IsZero (V.obj t)) (hWz : ∀ t, LW ≤ t → IsZero (W.obj t))
    {δ : ℝ≥0} (I : Interleaving V W (zero_le : 0 ≤ δ)) :
    Nonempty (PersistencePartialMatching (persistenceFiniteDiagramBar V) (persistenceFiniteDiagramBar W) δ) := by
  have h₀ := persistenceInteriorDiagramBottleneckDistance_le_interleavingDist hV.padAtZero hW.padAtZero
    zero_lt_one zero_lt_one (fun _ h => isZero_persistencePadAtZero_obj V h)
    (fun _ h => isZero_persistencePadAtZero_obj W h)
    (fun _ h => isZero_persistencePadAtZero_obj_of_eventuallyZero V hVz h)
    (fun _ h => isZero_persistencePadAtZero_obj_of_eventuallyZero W hWz h)
  have h₁ := interleavingDist_le_of_interleaving (σ := AddMonoidHom.id NNReal)
    (hσ := monotone_id) (persistencePadAtZeroInterleaving I)
  obtain ⟨m⟩ := (nonempty_persistencePartialMatching_iff_bottleneckDistance_le
    (persistenceInteriorDiagramBar_locallyFinite (persistencePadAtZero V) hV.padAtZero)
    (persistenceInteriorDiagramBar_locallyFinite (persistencePadAtZero W) hW.padAtZero)).mpr (h₀.trans h₁)
  exact ⟨persistenceFiniteDiagramMatching_of_padAtZero V W m⟩

/-- The bottleneck distance of the canonical finite-death diagrams of two
eventually zero q-tame modules is bounded by their interleaving distance. -/
theorem persistenceFiniteDiagramBottleneckDistance_le_interleavingDist
    (hV : IsQTamePersistenceModule V) (hW : IsQTamePersistenceModule W)
    {LV LW : ℝ≥0} (hVz : ∀ t, LV ≤ t → IsZero (V.obj t)) (hWz : ∀ t, LW ≤ t → IsZero (W.obj t)) :
    persistenceBottleneckDistance (persistenceFiniteDiagramBar V) (persistenceFiniteDiagramBar W) ≤
      interleavingDist (AddMonoidHom.id NNReal) monotone_id V W := by
  apply le_sInf
  rintro _ ⟨δ, ⟨I⟩, rfl⟩
  obtain ⟨m⟩ := nonempty_persistenceFiniteDiagramMatching_of_interleaving hV hW hVz hWz I
  exact persistenceBottleneckDistance_le_of_matching m

end MetricReconstruction
