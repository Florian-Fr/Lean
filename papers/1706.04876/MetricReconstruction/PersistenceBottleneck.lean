module

public import MetricReconstruction.PersistenceDelay
public import MetricReconstruction.PersistenceEpimorphismMatching
public import MetricReconstruction.PersistenceImageBarcode
public import MetricReconstruction.PersistenceInterleavingMatching
public import MetricReconstruction.PersistenceStability

@[expose] public section

/-!
# Bottleneck matching through a persistence image

The quotient onto the image preserves births and the inclusion of the image
preserves deaths. Pairing their common interval labels combines the two bounds.
-/

noncomputable section

open CategoryTheory
open scoped NNReal ENNReal

namespace MetricReconstruction

variable {k : Type*} [Field k] {A B J : Type} [Finite A] [Finite B] [Finite J]

/-- An image barcode and a shifted kernel and image bound yield a bottleneck
matching on the original scales. -/
theorem nonempty_persistencePartialMatching_of_delayedMorphism
    (barsA : A → PersistenceBar) (barsB : B → PersistenceBar) (imageBars : J → PersistenceBar)
    (δ : ℝ≥0)
    (f : barModule k (fun a => (barsA a).delay δ) ⟶ barModule k barsB)
    (e : barModule k imageBars ≅ persistenceImage f)
    (hA : ∀ a, (barsA a).death ≠ ⊤) (hB : ∀ b, (barsB b).death ≠ ⊤)
    (hJ : ∀ j, (imageBars j).death ≠ ⊤)
    (hkill : ∀ t (x : (barModule k (fun a => (barsA a).delay δ)).obj t),
      (f.app t).hom x = 0 →
        barTransition k (fun a => (barsA a).delay δ) t (t + (δ + δ)) x = 0)
    (hlift : ∀ t (y : (barModule k barsB).obj t),
      ∃ x : (barModule k (fun a => (barsA a).delay δ)).obj (t + (δ + δ)),
        (f.app (t + (δ + δ))).hom x = barTransition k barsB t (t + (δ + δ)) y) :
    Nonempty (PersistencePartialMatching barsA barsB δ) := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  let := Fintype.ofFinite J
  let q := persistenceToImage f ≫ e.inv
  let m := e.hom ≫ persistenceFromImage f
  have hq (t : ℝ≥0) : Function.Surjective (q.app t).hom :=
    (e.app t).toLinearEquiv.symm.surjective.comp (persistenceToImage_surjective f t)
  have hm (t : ℝ≥0) : Function.Injective (m.app t).hom :=
    (persistenceFromImage_injective f t).comp (e.app t).toLinearEquiv.injective
  have hf (t : ℝ≥0) (x : (barModule k (fun a => (barsA a).delay δ)).obj t) :
      (m.app t).hom ((q.app t).hom x) = (f.app t).hom x := by
    have hx := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (e.app t).inv_hom_id)
      (((persistenceToImage f).app t).hom x)
    change ((persistenceFromImage f).app t).hom
      ((e.hom.app t).hom ((e.inv.app t).hom (((persistenceToImage f).app t).hom x))) = _
    rw [show (e.hom.app t).hom ((e.inv.app t).hom (((persistenceToImage f).app t).hom x)) =
      (((persistenceToImage f).app t).hom x) from hx]
    rfl
  have hAdelay (a : A) : ((barsA a).delay δ).death ≠ ⊤ := by
    change (barsA a).death + (δ : ℝ≥0∞) ≠ ⊤
    rw [← ENNReal.coe_toNNReal (hA a), ← ENNReal.coe_add]
    exact ENNReal.coe_ne_top
  obtain ⟨iq, hqb, hqd⟩ :=
    exists_inducedMatching_of_surjective_barModule q hq hAdelay hJ (δ + δ) (fun t x hx => by
      apply hkill t x
      rw [← hf t x, hx, map_zero])
  obtain ⟨im, hmb, hmd⟩ :=
    exists_inducedMatching_of_injective_barModule imageBars barsB m hm hJ hB (δ + δ) (fun t y => by
      obtain ⟨x, hx⟩ := hlift t y
      refine ⟨(q.app (t + (δ + δ))).hom x, ?_⟩
      rwa [hf])
  exact ⟨persistencePartialMatching_of_induced barsA barsB imageBars δ iq im
    (fun j => ⟨(hqb j).1.symm, (hqb j).2⟩) hmb hqd hmd⟩

/-- An interleaving of finite barcodes with finite deaths gives a bottleneck
matching at the interleaving shift. -/
theorem nonempty_persistencePartialMatching_of_interleaving
    (barsA : A → PersistenceBar) (barsB : B → PersistenceBar) {δ : ℝ≥0}
    (I : PaperLib.CategoryTheory.Interleaving (barModule k barsA) (barModule k barsB)
      (show 0 ≤ δ from zero_le))
    (hA : ∀ a, (barsA a).death ≠ ⊤) (hB : ∀ b, (barsB b).death ≠ ⊤) :
    Nonempty (PersistencePartialMatching barsA barsB δ) := by
  let f := delayBarModuleNatTrans I.φNatTrans
  obtain ⟨J, hJ, imageBars, ⟨e⟩⟩ := persistenceImage_existsBarcode f
  let m := e.hom ≫ persistenceFromImage f
  have hm (r : ℝ≥0) : Function.Injective (m.app r).hom :=
    (persistenceFromImage_injective f r).comp (e.app r).toLinearEquiv.injective
  have hJfin := persistenceBar_ne_top_of_injective_barModule m hm hB
  exact nonempty_persistencePartialMatching_of_delayedMorphism barsA barsB imageBars δ f e hA hB
    hJfin (fun t x hx => delayBarModuleNatTrans_interleaving_kernel I t x hx)
    (fun t y => delayBarModuleNatTrans_interleaving_lift I t y)

/-- For finite barcodes with finite deaths, bottleneck distance is bounded above
by the interleaving distance of their interval-sum modules. -/
theorem persistenceBottleneckDistance_le_interleavingDist
    (barsA : A → PersistenceBar) (barsB : B → PersistenceBar)
    (hA : ∀ a, (barsA a).death ≠ ⊤) (hB : ∀ b, (barsB b).death ≠ ⊤)
    (k : Type*) [Field k] :
    persistenceBottleneckDistance barsA barsB ≤
      PaperLib.CategoryTheory.interleavingDist (AddMonoidHom.id NNReal) monotone_id
        (barModule k barsA) (barModule k barsB) := by
  rw [PaperLib.CategoryTheory.interleavingDist_def]
  apply le_sInf
  rintro _ ⟨δ, ⟨I⟩, rfl⟩
  exact persistenceBottleneckDistance_le_of_matching
    (nonempty_persistencePartialMatching_of_interleaving barsA barsB I hA hB).some


end MetricReconstruction
