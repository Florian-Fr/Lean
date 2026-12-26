module

public import TopComb.Carriers.Fibers
public import TopComb.Hocolim.HomotopyLemma
public import TopComb.Hocolim.NerveDiagramBase
public import TopComb.Hocolim.ProjectionCW

/-!
# The nerve theorem for infinite covers by subcomplexes

Let a complex be the union of a family of subcomplexes, indexed by an arbitrary set, such that every
nonempty intersection of finitely many of them is contractible. Then the complex is homotopy
equivalent to the nerve of the family.

* `TopComb.Carriers.nonempty_homotopyEquiv_subcomplexNerve`: the nerve theorem for simplicial
  complexes and a family of subcomplexes, some of which may be empty.
* `TopComb.Carriers.nonempty_homotopyEquiv_nerve_of_cover`: the same with the sets
  `poly K (A i)` in the realization of `K` and the nerve of this family of sets.
* `TopComb.Carriers.exists_homotopyEquiv_nerve_of_subcomplexes`: the nerve theorem for coverings of
  a CW complex by subcomplexes, with a description of the homotopy equivalence through the homotopy
  colimit of the nerve diagram.

No finiteness is needed: a simplex may lie in infinitely many members of the family. The faces of
the nerve are the *finite* nonempty sets of indices whose members have a common point, so that the
nerve is a simplicial complex in all cases.

For simplicial complexes the proof uses the relation "`σ` is a face of `A i` for all `i ∈ J`"
between the faces `σ` of the complex and the faces `J` of the nerve, and
`TopComb.Nerve.nonempty_homotopyEquiv_of_relation`. The faces `J` related to `σ` form a directed
poset. For finite covers of a CW complex the theorem is
`TopComb.Nerve.nonempty_homotopyEquiv_nerve_of_subcomplexes`, for open covers of paracompact spaces
it is in `TopComb.Nerve.NerveLemma`, and a version for finite covers with `n`-connected
intersections is in `TopComb.Nerve.Generalized`.

## References

* K. Borsuk, *On the imbedding of systems of compacta in simplicial complexes*, Fund. Math. 35
  (1948).
* A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995, Theorem 10.6.
-/

@[expose] public section

open Set AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.SetLike TopComb.Nerve
open TauCeti.AbstractSimplicialComplex PaperLib.AbstractSimplicialComplex
open scoped ContinuousMap

namespace TopComb.Carriers

variable {V ι : Type*}

/-! ### Simplicial complexes -/

/-- The nerve of a family `A` of simplicial complexes on the same vertex set: a nonempty finite set
`J` of indices is a face if the complexes `A i` with `i ∈ J` have a common face. -/
def subcomplexNerve (A : ι → PreAbstractSimplicialComplex V) : PreAbstractSimplicialComplex ι where
  faces := {J | J.Nonempty ∧ ∃ σ, ∀ i ∈ J, σ ∈ A i}
  isRelLowerSet_faces := fun _ hJ => ⟨hJ.1, fun _ hIJ hI =>
    ⟨hI, let ⟨σ, hσ⟩ := hJ.2; ⟨σ, fun i hi => hσ i (hIJ hi)⟩⟩⟩

theorem mem_subcomplexNerve {A : ι → PreAbstractSimplicialComplex V} {J : Finset ι} :
    J ∈ subcomplexNerve A ↔ J.Nonempty ∧ ∃ σ, ∀ i ∈ J, σ ∈ A i := Iff.rfl

/-- The common faces of the complexes `A i` with `i ∈ J`. -/
def commonFaces (A : ι → PreAbstractSimplicialComplex V) (J : Finset ι) :
    PreAbstractSimplicialComplex V where
  faces := {σ | σ.Nonempty ∧ ∀ i ∈ J, σ ∈ A i}
  isRelLowerSet_faces := fun _ hσ => ⟨hσ.1, fun _ hτσ hτ =>
    ⟨hτ, fun i hi => ((A i).isRelLowerSet_faces (hσ.2 i hi)).2 hτσ hτ⟩⟩

theorem mem_commonFaces {A : ι → PreAbstractSimplicialComplex V} {J : Finset ι} {σ : Finset V} :
    σ ∈ commonFaces A J ↔ σ.Nonempty ∧ ∀ i ∈ J, σ ∈ A i := Iff.rfl

/-- The polyhedron of the common faces is the intersection of the polyhedra. -/
theorem poly_commonFaces (K : AbstractSimplicialComplex V) (A : ι → PreAbstractSimplicialComplex V)
    (J : Finset ι) : poly K (commonFaces A J) = ⋂ i ∈ J, poly K (A i) := by
  ext x
  rw [mem_poly, mem_commonFaces, mem_iInter₂]
  exact ⟨fun h => h.2, fun h => ⟨(K.isRelLowerSet_faces (support_mem K x)).1, h⟩⟩

/-- **The nerve theorem for simplicial complexes** (K. Borsuk, *On the imbedding of systems of
compacta in simplicial complexes*, Fund. Math. 35 (1948); A. Björner, *Topological methods*,
Handbook of Combinatorics, 1995, Theorem 10.6 (i)). Let `A` be a family of subcomplexes of a
simplicial complex `K` such that every face of `K` is a face of some `A i`. If for every face `J` of
the nerve the intersection of the `A i` with `i ∈ J` is contractible, then `K` is homotopy
equivalent to the nerve. The family and the complex may be infinite, and a face of `K` may be a face
of infinitely many of the subcomplexes. -/
theorem nonempty_homotopyEquiv_subcomplexNerve {K : PreAbstractSimplicialComplex V}
    (A : ι → PreAbstractSimplicialComplex V) (hA : ∀ i, A i ≤ K) (hcover : ∀ σ ∈ K, ∃ i, σ ∈ A i)
    (hcontr : ∀ J ∈ subcomplexNerve A, ContractibleSpace (Poly (commonFaces A J))) :
    Nonempty (Poly K ≃ₕ Poly (subcomplexNerve A)) := by
  classical
  obtain ⟨e⟩ := nonempty_homotopyEquiv_of_relation
    (R := fun (σ : Face K) (J : Face (subcomplexNerve A)) => ∀ i ∈ J.1, σ.1 ∈ A i)
    (fun {σ τ J I} (h : τ.1 ⊆ σ.1) (h' : I.1 ⊆ J.1) hR i hi =>
      ((A i).isRelLowerSet_faces (hR i (h' hi))).2 h (K.isRelLowerSet_faces τ.2).1)
    (fun σ => by
      obtain ⟨i, hi⟩ := hcover σ.1 σ.2
      have : Nonempty {J : Face (subcomplexNerve A) // ∀ i ∈ J.1, σ.1 ∈ A i} :=
        ⟨⟨⟨{i}, Finset.singleton_nonempty i, σ.1, fun j hj => Finset.mem_singleton.1 hj ▸ hi⟩,
          fun j hj => Finset.mem_singleton.1 hj ▸ hi⟩⟩
      have : IsDirectedOrder {J : Face (subcomplexNerve A) // ∀ i ∈ J.1, σ.1 ∈ A i} := ⟨by
        rintro ⟨⟨J, hJ⟩, hσJ⟩ ⟨⟨I, hI⟩, hσI⟩
        have h : ∀ i ∈ J ∪ I, σ.1 ∈ A i := fun i hi =>
          (Finset.mem_union.1 hi).elim (hσJ i) (hσI i)
        exact ⟨⟨⟨J ∪ I, hJ.1.mono Finset.subset_union_left, σ.1, h⟩, h⟩,
          (Finset.subset_union_left : J ⊆ J ∪ I), (Finset.subset_union_right : I ⊆ J ∪ I)⟩⟩
      exact contractibleSpace_orderComplex_of_isDirected)
    (fun J => by
      have := hcontr J.1 J.2
      let e : {σ : Face K // ∀ i ∈ J.1, σ.1 ∈ A i} ≃o Face (commonFaces A J.1) :=
        { toFun := fun σ => ⟨σ.1.1, (K.isRelLowerSet_faces σ.1.2).1, σ.2⟩
          invFun := fun σ => ⟨⟨σ.1, hA _ (σ.2.2 _ J.2.1.choose_spec)⟩, σ.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := Iff.rfl }
      exact ((orderComplexHomeomorphOfOrderIso e).trans
        (orderComplexFaceHomeomorph _)).contractibleSpace)
  exact ⟨(orderComplexFaceHomeomorph K).symm.toHomotopyEquiv.trans
    (e.trans (orderComplexFaceHomeomorph _).toHomotopyEquiv)⟩

/-- **The nerve theorem for simplicial complexes**, for the realizations (K. Borsuk, *On the
imbedding of systems of compacta in simplicial complexes*, Fund. Math. 35 (1948); A. Björner,
*Topological methods*, Handbook of Combinatorics, 1995, Theorem 10.6 (i)). Let `K` be a simplicial
complex, and let the polyhedra of a family `A` of nonempty subcomplexes cover `|K|`. If every
nonempty intersection of finitely many of these polyhedra is contractible, then `|K|` is homotopy
equivalent to the nerve of the cover. The complex and the family may be infinite. -/
theorem nonempty_homotopyEquiv_nerve_of_cover (K : AbstractSimplicialComplex V)
    (A : ι → PreAbstractSimplicialComplex V) (hA : ∀ i, A i ≤ K.toPreAbstractSimplicialComplex)
    (hne : ∀ i, (poly K (A i)).Nonempty) (hcover : ⋃ i, poly K (A i) = univ)
    (hcontr : ∀ J : Finset ι, J.Nonempty → (⋂ i ∈ J, poly K (A i)).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ J, poly K (A i))) :
    Nonempty (K.Realization ≃ₕ (nerve (fun i => poly K (A i)) hne).Realization) := by
  classical
  have hface : ∀ σ ∈ K, ∃ x : K.Realization, x.1.support = σ := fun σ hσ => by
    refine ⟨faceInclusion K ⟨σ, hσ⟩ ⟨_, faceBarycenter_mem K ⟨σ, hσ⟩⟩, ?_⟩
    ext v
    rw [faceInclusion_val, Finsupp.mem_support_iff, faceBarycenter_apply]
    have : (σ.card : ℝ) ≠ 0 := by exact_mod_cast (K.isRelLowerSet_faces hσ).1.card_pos.ne'
    split_ifs with h <;> simp [h, this]
  have hN : (nerve (fun i => poly K (A i)) hne).toPreAbstractSimplicialComplex =
      subcomplexNerve A := by
    refine SetLike.ext fun J => ?_
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      AbstractSimplicialComplex.mem_nerve_iff, mem_subcomplexNerve]
    refine and_congr_right fun ⟨j, hj⟩ => ⟨fun ⟨x, hx⟩ => ⟨x.1.support, fun i hi =>
      mem_iInter₂.1 hx i hi⟩, fun ⟨σ, hσ⟩ => ?_⟩
    obtain ⟨x, hx⟩ := hface σ (hA j (hσ j hj))
    exact ⟨x, mem_iInter₂.2 fun i hi => (mem_poly K).2 (hx ▸ hσ i hi)⟩
  obtain ⟨e⟩ := nonempty_homotopyEquiv_subcomplexNerve A hA (fun σ hσ => by
    obtain ⟨x, rfl⟩ := hface σ hσ
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover.ge (mem_univ x))
    exact ⟨i, hi⟩) fun J hJ => by
      have hle : commonFaces A J ≤ K.toPreAbstractSimplicialComplex := fun σ hσ =>
        hA _ (hσ.2 _ hJ.1.choose_spec)
      rw [← contractibleSpace_poly_iff hle, poly_commonFaces]
      obtain ⟨σ, hσ⟩ := hJ.2
      obtain ⟨x, hx⟩ := hface σ (hA _ (hσ _ hJ.1.choose_spec))
      exact hcontr J hJ.1 ⟨x, mem_iInter₂.2 fun i hi => (mem_poly K).2 (hx ▸ hσ i hi)⟩
  rw [← hN] at e
  exact ⟨(realizationHomeomorph K).toHomotopyEquiv.trans
    (e.trans (realizationHomeomorph _).symm.toHomotopyEquiv)⟩

/-! ### CW complexes -/

section CW

open Topology TrispDiagram

universe u

/-- **The nerve theorem for CW complexes** (A. Björner, *Topological methods*, Handbook of
Combinatorics, 1995, Theorem 10.6 (i), for regular cell complexes). Let a CW complex `X` be covered
by a family of nonempty subcomplexes `A i` such that every nonempty intersection of finitely many of
them is contractible. Then `X` is homotopy equivalent to the nerve. More precisely, let `H` be the
homotopy colimit of the nerve diagram. Its two projections to `X` and to the nerve are homotopy
equivalences. The covering may be infinite, and it need not be locally finite. -/
theorem exists_homotopyEquiv_nerve_of_subcomplexes {ι X : Type u} [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] (A : ι → CWComplex.Subcomplex (univ : Set X))
    (hne : ∀ i, (A i : Set X).Nonempty) (hcover : ⋃ i, (A i : Set X) = univ)
    (hcontr : ∀ J : Finset ι, J.Nonempty → (⋂ i ∈ J, (A i : Set X)).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ J, (A i : Set X))) :
    ∃ (p : hocolim (nerveDiagram (nerve _ hne) fun i => (A i : Set X)) ≃ₕ X)
      (q : hocolim (nerveDiagram (nerve _ hne) fun i => (A i : Set X)) ≃ₕ
        (nerve _ hne).Realization),
      p.toFun = nerveProj (nerve _ hne) (fun i => (A i : Set X)) ∧
      q.toFun = nerveBase (nerve _ hne) fun i => (A i : Set X) := by
  obtain ⟨p, hp⟩ := exists_homotopyEquiv_nerveProj_of_iUnion_subcomplex (K := nerve _ hne) hcover
    fun J hJ h => AbstractSimplicialComplex.mem_nerve_iff.2 ⟨hJ, h⟩
  have : ∀ v, ContractibleSpace ((nerveDiagram (nerve _ hne) fun i => (A i : Set X)).obj v) :=
    fun v => by
      let J : Face (nerve (fun i => (A i : Set X)) hne) := v.obj 0
      have hJ := AbstractSimplicialComplex.mem_nerve_iff.1 J.2
      exact hcontr J.1 hJ.1 hJ.2
  obtain ⟨q, hq⟩ := TrispDiagram.exists_homotopyEquiv_baseProjection
    (nerveDiagram (nerve _ hne) fun i => (A i : Set X))
  refine ⟨p, q.trans (subdivisionSpaceHomeomorph _).toHomotopyEquiv, hp, ?_⟩
  ext1 z
  rw [nerveBase_eq]
  exact congrArg (subdivisionSpaceHomeomorph _) (ContinuousMap.congr_fun hq z)

end CW

end TopComb.Carriers
