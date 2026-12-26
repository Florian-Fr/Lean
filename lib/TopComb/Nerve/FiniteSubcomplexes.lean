module

public import TopComb.Connectivity.CompactSubsets
public import TopComb.Rips.Hausmann
public import TopComb.Simplicial.SimpleHomotopy

/-!
# Contractibility of infinite simplicial complexes from finite sets of faces

* `TopComb.Nerve.contractibleSpace_poly_of_collapsible`: the polyhedron of a collapsible complex is
  contractible.
* `TopComb.Nerve.cwType_poly`: the polyhedron of a simplicial complex has the homotopy type of a CW
  complex.
* `TopComb.Nerve.contractibleSpace_poly_of_finite_faces`: **if every finite set of faces of a
  nonempty simplicial complex lies in a contractible subcomplex, then the complex is contractible.**
  A compact subset of the polyhedron meets only finitely many open simplices, so the homotopy groups
  vanish, and Whitehead's theorem applies.
-/

@[expose] public section

open Set Topology AbstractSimplicialComplex PreAbstractSimplicialComplex
open TauCeti.SetLike
open scoped ContinuousMap

namespace TopComb.Nerve

variable {ι : Type*}

/-- The polyhedron of a collapsible simplicial complex is contractible. -/
theorem contractibleSpace_poly_of_collapsible {K : PreAbstractSimplicialComplex ι}
    (hK : Collapsible K) : ContractibleSpace (Poly K) := by
  obtain ⟨v, hv⟩ := collapsible_iff.mp hK
  obtain ⟨e⟩ := nonempty_homotopyEquiv_of_collapsesTo hv
  let x : Poly (point v) := ⟨vertex ⊤ v, (mem_poly _).mpr (by
    rw [support_vertex]
    exact mem_point.mpr rfl)⟩
  have : Unique (Poly (point v)) :=
    { default := x
      uniq := fun y => Subtype.ext (Realization.eq_vertex_of_support_eq _ _
        (mem_point.mp ((mem_poly _).mp y.2))) }
  exact e.contractibleSpace

/-- The polyhedron of a simplicial complex has the homotopy type of a CW complex. -/
theorem cwType_poly (K : PreAbstractSimplicialComplex ι) : TauCeti.CWType (Poly K) :=
  have := cwType_realization (PreCx.toCx K)
  (PreCx.polyHomeomorph ⊤ (PreAbstractSimplicialComplex.le_top K)).symm.cwType

/-- **Contractibility from finite sets of faces.** If every finite set of faces of a nonempty
simplicial complex `K` is contained in a contractible subcomplex, then `K` is contractible. -/
theorem contractibleSpace_poly_of_finite_faces {K : PreAbstractSimplicialComplex ι}
    (hne : ∃ σ, σ ∈ K) (h : ∀ V : Set (Finset ι), V.Finite → (∀ σ ∈ V, σ ∈ K) →
      ∃ L ≤ K, (∀ σ ∈ V, σ ∈ L) ∧ ContractibleSpace (Poly L)) : ContractibleSpace (Poly K) := by
  have := cwType_poly K
  have : Nonempty (Poly K) := by
    obtain ⟨σ, hσ⟩ := hne
    obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hσ).1
    refine ⟨⟨vertex ⊤ v, (mem_poly _).mpr ?_⟩⟩
    rw [support_vertex]
    exact (K.isRelLowerSet_faces hσ).2 (Finset.singleton_subset_iff.mpr hv)
      (Finset.singleton_nonempty v)
  refine contractibleSpace_of_isCompact_subset_nullhomotopic fun s hs => ?_
  obtain ⟨V, hV⟩ := exists_finset_support_subset_of_isCompact (hs.image continuous_subtype_val)
  obtain ⟨L, hLK, hL, hc⟩ := h {σ | σ ⊆ V ∧ σ ∈ K}
    ((Finset.finite_toSet V.powerset).subset fun σ hσ => Finset.mem_powerset.mpr hσ.1)
    fun σ hσ => hσ.2
  refine ⟨{x | x.1 ∈ poly ⊤ L}, fun x hx =>
    (mem_poly _).mpr (hL _ ⟨hV _ (mem_image_of_mem _ hx), (mem_poly _).mp x.2⟩), ?_⟩
  let f : C({x : Poly K | x.1 ∈ poly ⊤ L}, Poly L) :=
    ⟨fun x => ⟨x.1.1, x.2⟩, by fun_prop⟩
  let g : C(Poly L, Poly K) :=
    ⟨fun x => ⟨x.1, (mem_poly _).mpr (hLK ((mem_poly _).mp x.2))⟩, by fun_prop⟩
  have hid := (contractible_iff_id_nullhomotopic (Poly L)).mp hc
  exact (hid.comp_right g).comp_left f

end TopComb.Nerve
