module

public import GHSpheres.KatzPoset

/-!
# Joining a subcomplex to the order complex of its complementary faces

Barycentric subdivision identifies the subcomplex below a missing face with
the original subcomplex restricted to the vertices of that face. These
identifications commute with inclusions. Hence the hypothesis of the poset
splitting can be checked on the original realization.
-/

@[expose] public section

noncomputable section

namespace GHSpheres.Katz.Split

open TopComb.Nerve AbstractSimplicialComplex PreAbstractSimplicialComplex
open TauCeti.AbstractSimplicialComplex TauCeti.SetLike
open scoped ContinuousMap

variable {ι : Type*} {K : AbstractSimplicialComplex ι}
  {M N : PreAbstractSimplicialComplex ι}

/-- The lower set of faces of `K` belonging to a subcomplex. -/
def low (K : AbstractSimplicialComplex ι) (M : PreAbstractSimplicialComplex ι) :
    Set (Face K) := {s | s.1 ∈ M}

private theorem low_le (K : AbstractSimplicialComplex ι) (M : PreAbstractSimplicialComplex ι) :
    chains (low K M) ≤ (orderComplex (Face K)).toPreAbstractSimplicialComplex :=
  fullSub_le ..

private def sd : (orderComplex (Face K)).Realization ≃ₜ K.Realization :=
  barycentricSubdivisionRealizationHomeomorph K

private theorem sd_mem (M : PreAbstractSimplicialComplex ι)
    (x : (orderComplex (Face K)).Realization) :
    x.1.support ∈ chains (low K M) ↔ (sd x).1.support ∈ M := by
  rw [chains, mem_fullSub, mem_toPreAbstractSimplicialComplex, and_iff_right (support_mem _ x)]
  exact (Set.ext_iff.mp
    (preimage_barycentricSubdivisionRealizationHomeomorph_setOf_support_mem K M) x).symm

/-- The full order complex on faces in the subcomplex realizes the subcomplex. -/
private def face_poly (hm : M ≤ K.toPreAbstractSimplicialComplex) :
    Poly (chains (low K M)) ≃ₜ Poly M :=
  ((chains (low K M)).topRealizationHomeomorph (low_le K M)).trans
    ((sd.subtype (sd_mem M)).trans (M.topRealizationHomeomorph hm).symm)

private theorem face_poly_val (hm : M ≤ K.toPreAbstractSimplicialComplex)
    (x : Poly (chains (low K M))) :
    (face_poly hm x).1.1 =
      (sd (((chains (low K M)).topRealizationHomeomorph (low_le K M) x).1)).1 :=
  Finsupp.ext fun i => congrFun (M.topRealizationHomeomorph_symm_val hm
    ((sd.subtype (sd_mem M)) ((chains (low K M)).topRealizationHomeomorph (low_le K M) x))) i


private theorem face_poly_natural (hm : M ≤ K.toPreAbstractSimplicialComplex)
    (hn : N ≤ K.toPreAbstractSimplicialComplex)
    {x : Poly (chains (low K M))} {y : Poly (chains (low K N))} :
    (face_poly hm x).1 = (face_poly hn y).1 ↔ x.1 = y.1 := by
  let u := (chains (low K M)).topRealizationHomeomorph (low_le K M) x
  let v := (chains (low K N)).topRealizationHomeomorph (low_le K N) y
  have hu : u.1.1 = x.1.1 := Finsupp.ext fun i =>
    congrFun ((chains (low K M)).topRealizationHomeomorph_val (low_le K M) x) i
  have hv : v.1.1 = y.1.1 := Finsupp.ext fun i =>
    congrFun ((chains (low K N)).topRealizationHomeomorph_val (low_le K N) y) i
  rw [Subtype.ext_iff, face_poly_val hm, face_poly_val hn, ← Subtype.ext_iff,
    sd.injective.eq_iff, Subtype.ext_iff, hu, hv, Subtype.ext_iff]

/-- A homotopy equivalence given by an inclusion remains one on the induced
subcomplexes of the barycentric subdivision. -/
theorem face_inclusion (hm : M ≤ K.toPreAbstractSimplicialComplex)
    (hn : N ≤ K.toPreAbstractSimplicialComplex) (h : InclusionHomotopyEquiv M N) :
    InclusionHomotopyEquiv (chains (low K M)) (chains (low K N)) := by
  obtain ⟨e, he⟩ := h
  refine ⟨(face_poly hm).toHomotopyEquiv.trans
    (e.trans (face_poly hn).symm.toHomotopyEquiv), ?_⟩
  intro x
  apply (face_poly_natural hn hm).mp
  change (face_poly hn ((face_poly hn).symm (e.toFun (face_poly hm x)))).1 = _
  rw [Homeomorph.apply_symm_apply]
  exact he _


/-- The lower factor of the join is homeomorphic to the subcomplex. -/
theorem low_homeomorph (h : M ≤ K.toPreAbstractSimplicialComplex) :
    Nonempty ((orderComplex (low K M)).Realization ≃ₜ Poly M) := by
  classical
  let e := OrderEmbedding.subtype (fun s => s ∈ low K M)
  have he : Set.range e = low K M :=
    Set.ext fun s => ⟨by rintro ⟨t, rfl⟩; exact t.2, fun h => ⟨⟨s, h⟩, rfl⟩⟩
  refine ⟨(orderComplexHomeomorph e).trans ((congrHomeomorph ?_).trans (face_poly h))⟩
  rw [he]
  rfl

/-- Join splitting at a subcomplex. Each face outside the subcomplex sees the
whole homotopy type of the subcomplex on its own vertices. -/
theorem face_join (M : PreAbstractSimplicialComplex ι)
    (hm : M ≤ K.toPreAbstractSimplicialComplex)
    (hc : ∀ s ∈ K, s ∉ M → InclusionHomotopyEquiv (fullSub M (↑s : Set ι)) M) :
    Nonempty (K.Realization ≃ₕ
      ((orderComplex (low K M)).join (orderComplex ((low K M)ᶜ : Set (Face K)))).Realization) := by
  have hl : IsLowerSet (low K M) := by
    intro s t hts hs
    exact (M.isRelLowerSet_faces hs).2 hts (K.isRelLowerSet_faces t.2).1
  refine ⟨sd.symm.toHomotopyEquiv.trans (join (low K M) hl ?_).some⟩
  intro s hs
  have he : Set.Iic s ∩ low K M = low K (fullSub M (↑s.1 : Set ι)) := by
    ext t
    exact ⟨fun h => ⟨h.2, Finset.coe_subset.mpr h.1⟩,
      fun h => ⟨Finset.coe_subset.mp h.2, h.1⟩⟩
  rw [he]
  exact face_inclusion ((fullSub_le ..).trans hm) hm (hc _ s.2 hs)

end GHSpheres.Katz.Split
