module

public import GHSpheres.KatzCarrier
public import TopComb.Nerve.Gluing

/-!
# Comparing nested complexes for Remark 5.7

An inclusion is a homotopy equivalence if one can assign contractible carriers
on both sides. The gluing criterion for contractibility of a union allows one
side of a mixed chain to be replaced by a cone on a smaller subcomplex.
-/

@[expose] public section

noncomputable section

namespace GHSpheres.Katz

open TopComb TopComb.Nerve AbstractSimplicialComplex PreAbstractSimplicialComplex
open scoped ContinuousMap unitInterval

variable {ι : Type*} {K L : AbstractSimplicialComplex ι}

private theorem carrier_exists {P : AbstractSimplicialComplex ι}
    (D : Finset ι → PreAbstractSimplicialComplex ι)
    (hle : ∀ s ∈ L, D s ≤ P.toPreAbstractSimplicialComplex)
    (hm : ∀ s ∈ L, ∀ t ∈ L, s ⊆ t → D s ≤ D t)
    (hc : ∀ s ∈ L, ContractibleSpace (Poly (D s))) :
    ∃ C : Carrier L P.Realization, ∀ s, C.sets s = poly P (D s) :=
  ⟨{ sets := fun s => poly P (D s)
     mono := fun {s t} hs ht hst => poly_mono P (hm s hs t ht hst)
     contractible := fun s hs => by
       have := hc s hs
       exact (polyHomeomorph (D s) (hle s hs)).symm.contractibleSpace }, fun _ => rfl⟩

/-- Two contractible carriers certify that an inclusion of complexes is a homotopy
equivalence. The smaller carrier takes values in the subcomplex. -/
theorem inclusion_of_carriers (h : K ≤ L)
    (D F : Finset ι → PreAbstractSimplicialComplex ι)
    (hd : ∀ s ∈ L, D s ≤ K.toPreAbstractSimplicialComplex)
    (hf : ∀ s ∈ L, F s ≤ L.toPreAbstractSimplicialComplex)
    (hdf : ∀ s ∈ L, D s ≤ F s)
    (hmd : ∀ s ∈ L, ∀ t ∈ L, s ⊆ t → D s ≤ D t)
    (hmf : ∀ s ∈ L, ∀ t ∈ L, s ⊆ t → F s ≤ F t)
    (hcd : ∀ s ∈ L, ContractibleSpace (Poly (D s)))
    (hcf : ∀ s ∈ L, ContractibleSpace (Poly (F s)))
    (hds : ∀ s ∈ K, s ∈ D s) (hfs : ∀ s ∈ L, s ∈ F s) :
    ∃ e : K.Realization ≃ₕ L.Realization, ⇑e.toFun = realizationMap h := by
  obtain ⟨C, hc⟩ := carrier_exists D hd hmd hcd
  obtain ⟨B, hb⟩ := carrier_exists F hf hmf hcf
  obtain ⟨g, hg⟩ := C.exists_map
  let i : C(K.Realization, L.Realization) := ⟨realizationMap h, continuous_realizationMap h⟩
  have hi (x : K.Realization) : (i x).1 = x.1 := realizationMap_val h x
  have hh (y : L.Realization) : (g y).1.support ∈ D y.1.support := by
    have hy := hg y
    rw [hc] at hy
    exact hy
  let A : Carrier K K.Realization :=
    ⟨C.sets, fun hs ht hst => C.mono (h hs) (h ht) hst,
      fun s hs => C.contractible s (h hs)⟩
  refine ⟨⟨i, g, A.homotopic ?_ ?_, B.homotopic ?_ ?_⟩, rfl⟩
  · intro x
    change g (i x) ∈ C.sets x.1.support
    rw [← hi x]
    exact hg (i x)
  · intro x
    change x ∈ C.sets x.1.support
    rw [hc]
    exact hds _ (support_mem K x)
  · intro y
    rw [hb]
    change (i (g y)).1.support ∈ F y.1.support
    rw [hi]
    exact hdf _ (support_mem L y) (hh y)
  · intro y
    rw [hb]
    exact hfs _ (support_mem L y)


/-- Glue a contractible subcomplex to a subcomplex equivalent to the intersection.
The equivalence has to be the inclusion of the intersection. -/
theorem contractible_union {M N : PreAbstractSimplicialComplex ι}
    (hm : ContractibleSpace (Poly M))
    (h : ∃ e : Poly (M ⊓ N) ≃ₕ Poly N, IsInclusion e.toFun) :
    ContractibleSpace (Poly (M ⊔ N)) := by
  obtain ⟨e, he⟩ := h
  let A := {p : Poly N | p.1.1.support ∈ M}
  let j : A ≃ₜ Poly (M ⊓ N) :=
    { toFun := fun p => ⟨p.1.1, p.2, p.1.2⟩
      invFun := fun p => ⟨⟨p.1, p.2.2⟩, p.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let k := j.toHomotopyEquiv.trans e
  have hk : k.toFun = ContinuousMap.subtypeVal A :=
    ContinuousMap.ext fun p => Subtype.ext (he (j p))
  have ha : TauCeti.HasHomotopyExtensionProperty A := hasHomotopyExtensionProperty_support_mem M N
  obtain ⟨r, -, ⟨H⟩⟩ := ha.exists_strong_deformation_retraction k.invFun
    (by rw [← hk]; exact k.left_inv) (by rw [← hk]; exact k.right_inv)
  let v := polyInclusion (P := N) (Q := M ⊔ N) le_sup_right
  have hv : Topology.IsClosedEmbedding v :=
    Topology.IsClosedEmbedding.inclusion (poly_mono ⊤ le_sup_right)
      ((isClosed_poly_top N).preimage continuous_subtype_val)
  let U := {p : Poly (M ⊔ N) | p.1.1.support ∈ M}
  have hu : IsClosed U := (isClosed_poly_top M).preimage continuous_subtype_val
  have hs : ∀ p, v p ∈ U → p ∈ A := fun _ h => h
  have hc : U ∪ Set.range v = Set.univ := by
    ext p
    exact iff_true_intro (Or.imp_right (fun hp => ⟨⟨p.1, hp⟩, rfl⟩) p.2)
  let f := H.toContinuousMap
  have hf : ∀ t, ∀ p ∈ A, f (t, p) = p := fun t p hp => H.eq_fst t hp
  let G := hv.attachDeformation hu hs hc f hf
  have hg (p : Poly (M ⊔ N)) : G (1, p) ∈ U := by
    rcases (hc.symm ▸ Set.mem_univ p : p ∈ U ∪ Set.range v) with hp | ⟨a, rfl⟩
    · rw [Topology.IsClosedEmbedding.attachDeformation_apply_of_mem hv hu hs hc f hf 1 hp]
      exact hp
    · rw [Topology.IsClosedEmbedding.attachDeformation_apply, show f (1, a) = (r a).1 from
        H.apply_one a]
      exact (r a).2
  let u := polyInclusion (P := M) (Q := M ⊔ N) le_sup_left
  let g : C(Poly (M ⊔ N), Poly M) :=
    ⟨fun p => ⟨(G (1, p)).1, hg p⟩, (continuous_subtype_val.comp
      (G.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  have H' : (ContinuousMap.id _).Homotopic (u.comp g) :=
    ⟨⟨G, hv.attachDeformation_zero hu hs hc f hf (fun a => H.apply_zero a), fun _ => rfl⟩⟩
  rw [contractible_iff_id_nullhomotopic]
  obtain ⟨z⟩ := (inferInstance : Nonempty (Poly M))
  exact ⟨u z, H'.trans ((ContinuousMap.Homotopic.refl u).comp
    (homotopic_of_contractibleSpace g (.const _ z)))⟩

end GHSpheres.Katz
