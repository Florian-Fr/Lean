module

public import GHSpheres.KatzCarrier
public import TopComb.Nerve.FiberLemma

/-!
# Carriers on a barycentric subdivision

A chain of faces is assigned the set associated to its least face by an
order-reversing assignment. Its realization under the subdivision homeomorphism
is supported on its greatest face.
-/

@[expose] public section

noncomputable section
namespace GHSpheres.Katz

open AbstractSimplicialComplex PreAbstractSimplicialComplex
open TauCeti.SetLike TauCeti.PreAbstractSimplicialComplex
open scoped Classical

variable {ι : Type*} {K L : AbstractSimplicialComplex ι}

abbrev sd (K : AbstractSimplicialComplex ι) :=
  barycentricSubdivision K.toPreAbstractSimplicialComplex

abbrev baryHomeo (K : AbstractSimplicialComplex ι) :=
  barycentricSubdivisionRealizationHomeomorph K

theorem bary_support (x : (sd K).Realization) :
    ∃ s ∈ x.1.support, (baryHomeo K x).1.support = s.1 ∧ ∀ u ∈ x.1.support, u.1 ⊆ s.1 := by
  obtain ⟨hn, hc⟩ := mem_barycentricSubdivision_iff.mp (support_mem _ x)
  obtain ⟨s, hs, hm⟩ := hc.exists_isGreatest x.1.support.finite_toSet hn
  refine ⟨s, hs, ?_, fun u hu => face_le_iff.mp (hm hu)⟩
  rw [baryHomeo, barycentricSubdivisionRealizationHomeomorph_apply,
    barycentricSubdivisionRealizationMap_val]
  exact support_barycentricSubdivisionLinearMap_eq_greatest K
    (Realization.nonneg _ x) hs (fun _ h => hm h)

def antitoneCarrier (K : AbstractSimplicialComplex ι) {Y : Type*} [TopologicalSpace Y]
    (U : Finset ι → Set Y) (hmono : ∀ s ∈ K, ∀ t ∈ K, s ⊆ t → U t ⊆ U s)
    (hc : ∀ s ∈ K, ContractibleSpace (U s)) : Carrier (sd K) Y where
  sets σ := {y | ∃ s ∈ σ, y ∈ U s.1}
  mono _ _ h _ := fun ⟨s, hs, hy⟩ => ⟨s, h hs, hy⟩
  contractible σ h := by
    obtain ⟨hn, ht⟩ := mem_barycentricSubdivision_iff.mp h
    obtain ⟨s, hs, hm⟩ := ht.exists_isLeast σ.finite_toSet hn
    have he : {y | ∃ t ∈ σ, y ∈ U t.1} = U s.1 := by
      ext y
      exact ⟨fun ⟨t, ht, hy⟩ => hmono _ s.2 _ t.2 (face_le_iff.mp (hm ht)) hy,
        fun hy => ⟨s, hs, hy⟩⟩
    rw [he]
    exact hc _ s.2

def pushFace (h : K ≤ L) : Face K →o Face L :=
  ⟨fun s => ⟨s.val, h s.property⟩, fun _ _ h => h⟩

def sdMap (h : K ≤ L) : C((sd K).Realization, (sd L).Realization) :=
  (TauCeti.AbstractSimplicialComplex.orderComplexMap (pushFace h)).realizationMap

theorem sdMap_val (h : K ≤ L) (x : (sd K).Realization) :
    (sdMap h x).1 = Finsupp.mapDomain (pushFace h) x.1 := by
  have e := SimplicialMap.realizationMap_val
    (TauCeti.AbstractSimplicialComplex.orderComplexMap (pushFace h)) x
  rw [TauCeti.AbstractSimplicialComplex.coe_orderComplexMap] at e
  exact e

theorem sdMap_support (h : K ≤ L) (x : (sd K).Realization) (s : Face L)
    (hs : s ∈ (sdMap h x).1.support) : ∃ t ∈ x.1.support, t.1 = s.1 := by
  rw [sdMap_val] at hs
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hs)
  exact ⟨t, ht, rfl⟩

theorem bary_sdMap (h : K ≤ L) (x : (sd K).Realization) :
    baryHomeo L (sdMap h x) = realizationMap h (baryHomeo K x) := by
  apply Subtype.ext
  rw [realizationMap_val, baryHomeo, baryHomeo, barycentricSubdivisionRealizationHomeomorph_apply,
    barycentricSubdivisionRealizationHomeomorph_apply, barycentricSubdivisionRealizationMap_val,
    barycentricSubdivisionRealizationMap_val]
  rw [sdMap_val]
  ext v
  rw [barycentricSubdivisionLinearMap_apply, barycentricSubdivisionLinearMap_apply]
  exact Finsupp.sum_mapDomain_index (s := x.1) (f := pushFace h)
    (h := fun t r => r * if v ∈ t.val then (t.val.card : ℝ)⁻¹ else 0)
    (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

end GHSpheres.Katz
