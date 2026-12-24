module

public import TopComb.Hocolim.SubspaceDiagram
public import PaperLib.AlgebraicTopology.SimplicialComplex.MetricComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph

/-!
# The nerve diagram of a covering

Let `U : ι → Set X` be a family of subsets of a topological space `X` and let `K` be a simplicial
complex on the index set `ι`, for example the nerve of `U`. The *nerve diagram*
`TopComb.nerveDiagram K U` is the diagram over the order complex of the face poset of `K`, that is,
over the barycentric subdivision of `K`, that has the space `⋂ i ∈ S, U i` at the face `S`, and the
inclusions as maps `S → T` for `T ⊂ S`.

If `U` covers `X` and `K` contains the nerve of `U`, then the colimit of the nerve diagram maps
bijectively to `X`, and this map is a homeomorphism exactly when the topology of `X` is coherent
with `U`. This holds for open coverings and for locally finite closed coverings.

The homotopy colimit has a projection `TopComb.nerveBase` to the realization of `K` and a projection
`TopComb.nerveProj` to `X`. Its points are the pairs `(b, x)` of a point `b` of `|K|` and a point
`x` of `X` that lies in `U i` for every vertex `i` of the carrier of `b`.

## Main statements

* `TopComb.isHomeomorph_nerveColimMap_iff`, `TopComb.isHomeomorph_nerveColimMap_of_isOpen`,
  `TopComb.isHomeomorph_nerveColimMap_of_isClosed`: the colimit of the nerve diagram;
* `TopComb.nerveHocolim_ext`, `TopComb.exists_nerveHocolim`: the points of the homotopy colimit;
* `TopComb.continuous_nerveHocolim`: continuity of maps into the homotopy colimit.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Section 15.4.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Convexity Topology Filter TauCeti TauCeti.SetLike Set
open TauCeti.AbstractSimplicialComplex AbstractSimplicialComplex TopComb.Simplicial

namespace TopComb

open GluingData ArrowPicture TrispDiagram

open scoped ContinuousMap

/-! ### Coherent topologies -/

/-- The topology of a space is coherent with every open covering. -/
theorem isCoherentWith_range_of_isOpen {X ι : Type*} [TopologicalSpace X] {U : ι → Set X}
    (hU : ∀ i, IsOpen (U i)) (hc : ⋃ i, U i = univ) : IsCoherentWith (range U) :=
  .of_nhds fun x => by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hc.symm ▸ mem_univ x)
    exact ⟨U i, ⟨i, rfl⟩, (hU i).mem_nhds hi⟩

/-- The topology of a space is coherent with every locally finite closed covering. -/
theorem isCoherentWith_range_of_isClosed {X ι : Type*} [TopologicalSpace X] {U : ι → Set X}
    (hf : LocallyFinite U) (hU : ∀ i, IsClosed (U i)) (hc : ⋃ i, U i = univ) :
    IsCoherentWith (range U) :=
  .of_isClosed fun t ht => by
    have h : t = ⋃ i, U i ∩ t := by rw [← iUnion_inter, hc, univ_inter]
    rw [h]
    refine (hf.subset fun i => inter_subset_left).isClosed_iUnion fun i => ?_
    have := (hU i).isClosedMap_subtype_val _ (ht _ ⟨i, rfl⟩)
    rwa [Subtype.image_preimage_coe] at this

/-! ### The diagram -/

variable {ι X : Type u} [TopologicalSpace X] (K : AbstractSimplicialComplex ι) (U : ι → Set X)

/-- The intersection of the sets `U i` for the vertices `i` of a face. -/
def faceInter (S : Face K) : Set X := ⋂ i ∈ S.1, U i

variable {K U} in
omit [TopologicalSpace X] in
theorem mem_faceInter {S : Face K} {x : X} : x ∈ faceInter K U S ↔ ∀ i ∈ S.1, x ∈ U i :=
  mem_iInter₂

omit [TopologicalSpace X] in
theorem antitone_faceInter : Antitone (faceInter K U) :=
  fun _ _ h _ hx => mem_faceInter.mpr fun i hi => mem_faceInter.mp hx i (h hi)

/-- **The nerve diagram of a family of sets** `U` over the barycentric subdivision of a complex `K`
on the index set: the space at the face `S` is `⋂ i ∈ S, U i`, and the maps are the inclusions. -/
def nerveDiagram : TrispDiagram (ofPoset (Face K)).nerve TopCat.{u} :=
  (subspaceDiagram (antitone_faceInter K U)).toTrisp

/-! ### The colimit -/

/-- The map of the colimit of the nerve diagram to the space that is induced by the inclusions. -/
def nerveColimMap : colim (nerveDiagram K U) ⟶ TopCat.of X :=
  subspaceColimMap (antitone_faceInter K U)

variable {K U}

/-- **The colimit of the nerve diagram of a covering**: if `K` contains the nerve of the covering
`U`, then the map of the colimit to the space is a continuous bijection. -/
theorem bijective_nerveColimMap (hc : ⋃ i, U i = univ)
    (hK : ∀ S : Finset ι, S.Nonempty → (⋂ i ∈ S, U i).Nonempty → S ∈ K) :
    Function.Bijective (nerveColimMap K U) := by
  classical
  refine ⟨injective_subspaceColimMap _ fun x S T hS hT => ?_, range_eq_univ.mp ?_⟩
  · have hx : ∀ i ∈ S.1 ∪ T.1, x ∈ U i := fun i hi => (Finset.mem_union.mp hi).elim
      (mem_faceInter.mp hS i) (mem_faceInter.mp hT i)
    have hne : (S.1 ∪ T.1).Nonempty := (K.isRelLowerSet_faces S.2).1.mono Finset.subset_union_left
    exact ⟨⟨S.1 ∪ T.1, hK _ hne ⟨x, mem_iInter₂.mpr hx⟩⟩, Finset.subset_union_left,
      Finset.subset_union_right, mem_faceInter.mpr hx⟩
  · refine (range_subspaceColimMap _).trans (eq_univ_of_forall fun x => ?_)
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hc.symm ▸ mem_univ x)
    exact mem_iUnion.mpr ⟨⟨{i}, K.singleton_mem i⟩, mem_faceInter.mpr fun j hj =>
      Finset.mem_singleton.mp hj ▸ hi⟩

/-- **The colimit of the nerve diagram of a covering is the space** if and only if the topology of
the space is coherent with the covering. -/
theorem isHomeomorph_nerveColimMap_iff (hc : ⋃ i, U i = univ)
    (hK : ∀ S : Finset ι, S.Nonempty → (⋂ i ∈ S, U i).Nonempty → S ∈ K) :
    IsHomeomorph (nerveColimMap K U) ↔ IsCoherentWith (range U) := by
  have h : IsCoherentWith (range (faceInter K U)) ↔ IsCoherentWith (range U) := by
    constructor
    · refine fun h => h.enlarge ?_
      rintro _ ⟨S, rfl⟩
      obtain ⟨i, hi⟩ := (K.isRelLowerSet_faces S.2).1
      exact ⟨U i, ⟨i, rfl⟩, fun x hx => mem_faceInter.mp hx i hi⟩
    · refine fun h => h.mono ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨⟨{i}, K.singleton_mem i⟩, by simp [faceInter]⟩
  rw [← h]
  have hb := bijective_nerveColimMap hc hK
  refine isHomeomorph_subspaceColimMap_iff _ ?_ fun x S T hS hT => ?_
  · exact (range_subspaceColimMap (antitone_faceInter K U)).symm.trans (range_eq_univ.mpr hb.2)
  · classical
    have hx : ∀ i ∈ S.1 ∪ T.1, x ∈ U i := fun i hi => (Finset.mem_union.mp hi).elim
      (mem_faceInter.mp hS i) (mem_faceInter.mp hT i)
    have hne : (S.1 ∪ T.1).Nonempty := (K.isRelLowerSet_faces S.2).1.mono Finset.subset_union_left
    exact ⟨⟨S.1 ∪ T.1, hK _ hne ⟨x, mem_iInter₂.mpr hx⟩⟩, Finset.subset_union_left,
      Finset.subset_union_right, mem_faceInter.mpr hx⟩

/-- The colimit of the nerve diagram of an open covering is the space. -/
theorem isHomeomorph_nerveColimMap_of_isOpen (hU : ∀ i, IsOpen (U i)) (hc : ⋃ i, U i = univ)
    (hK : ∀ S : Finset ι, S.Nonempty → (⋂ i ∈ S, U i).Nonempty → S ∈ K) :
    IsHomeomorph (nerveColimMap K U) :=
  (isHomeomorph_nerveColimMap_iff hc hK).mpr (isCoherentWith_range_of_isOpen hU hc)

/-- The colimit of the nerve diagram of a locally finite closed covering is the space. -/
theorem isHomeomorph_nerveColimMap_of_isClosed (hf : LocallyFinite U) (hU : ∀ i, IsClosed (U i))
    (hc : ⋃ i, U i = univ) (hK : ∀ S : Finset ι, S.Nonempty → (⋂ i ∈ S, U i).Nonempty → S ∈ K) :
    IsHomeomorph (nerveColimMap K U) :=
  (isHomeomorph_nerveColimMap_iff hc hK).mpr (isCoherentWith_range_of_isClosed hf hU hc)

/-! ### The points of the homotopy colimit -/

variable (K) in
/-- The homeomorphism between the realization of the order complex of the face poset of `K` and the
realization of `K`, which sends a face to its barycenter. -/
def faceSubdivision : (orderComplex (Face K)).Realization ≃ₜ K.Realization :=
  barycentricSubdivisionRealizationHomeomorph K

/-- The carrier of the image of a point of the subdivision is the union of the faces that occur in
the point. -/
theorem mem_support_faceSubdivision {a : (orderComplex (Face K)).Realization} {i : ι} :
    i ∈ (faceSubdivision K a).1.support ↔ ∃ S ∈ a.1.support, i ∈ S.1 := by
  classical
  have h : (faceSubdivision K a).1 i =
      ∑ S ∈ a.1.support, a.1 S * if i ∈ S.1 then (S.1.card : ℝ)⁻¹ else 0 := by
    refine (congrArg (fun b : K.Realization => b.1 i)
      (barycentricSubdivisionRealizationHomeomorph_apply K a)).trans ?_
    refine (congrArg (fun b : ι →₀ ℝ => b i)
      (barycentricSubdivisionRealizationMap_val K a)).trans ?_
    refine (barycentricSubdivisionLinearMap_apply K a.1 i).trans (Finset.sum_congr rfl ?_)
    intro S _
    congr
  have hn : ∀ S ∈ a.1.support, 0 ≤ a.1 S * if i ∈ S.1 then (S.1.card : ℝ)⁻¹ else 0 :=
    fun S _ => mul_nonneg (Realization.nonneg _ a S) (by split_ifs <;> positivity)
  rw [Finsupp.mem_support_iff, h, Ne, Finset.sum_eq_zero_iff_of_nonneg hn]
  push Not
  refine exists_congr fun S => and_congr_right fun hS => ?_
  rw [Finsupp.mem_support_iff] at hS
  by_cases hi : i ∈ S.1
  · have : (S.1.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨i, hi⟩).ne'
    simp [hi, hS, this]
  · simp [hi]

variable (K U)

/-- **The projection of the homotopy colimit of the nerve diagram to the complex**, whose
barycentric subdivision is the base of the diagram. -/
def nerveBase : C(hocolim (nerveDiagram K U), K.Realization) :=
  (⟨faceSubdivision K, (faceSubdivision K).continuous⟩ : C(_, _)).comp
    (subspaceBase (antitone_faceInter K U))

/-- **The projection of the homotopy colimit of the nerve diagram to the space.** -/
def nerveProj : C(hocolim (nerveDiagram K U), X) := subspaceProj (antitone_faceInter K U)

theorem nerveProj_eq :
    TopCat.ofHom (nerveProj K U) = fiberProjection (nerveDiagram K U) ≫ nerveColimMap K U := rfl

variable {K U}

/-- If the colimit of the nerve diagram is the space `X` and the projection of the homotopy colimit
to `X` is a homotopy equivalence, then the projection to the colimit is a homotopy equivalence. -/
theorem exists_homotopyEquiv_fiberProjection (h : IsHomeomorph (nerveColimMap K U))
    (hp : ∃ e : hocolim (nerveDiagram K U) ≃ₕ X, e.toFun = nerveProj K U) :
    ∃ e : hocolim (nerveDiagram K U) ≃ₕ colim (nerveDiagram K U),
      e.toFun = (fiberProjection (nerveDiagram K U)).hom := by
  obtain ⟨e, he⟩ := hp
  refine ⟨e.trans h.homeomorph.symm.toHomotopyEquiv, ContinuousMap.ext fun z => ?_⟩
  refine (congrArg h.homeomorph.symm (ContinuousMap.congr_fun he z)).trans ?_
  exact h.homeomorph.symm_apply_apply _

theorem nerveProj_mem (z : hocolim (nerveDiagram K U)) {i : ι}
    (hi : i ∈ (nerveBase K U z).1.support) : nerveProj K U z ∈ U i := by
  obtain ⟨S, hS, hi⟩ := mem_support_faceSubdivision.mp hi
  exact mem_faceInter.mp (subspaceProj_mem z hS) i hi

/-- A point of the homotopy colimit of the nerve diagram is determined by its projections. -/
theorem nerveHocolim_ext {z z' : hocolim (nerveDiagram K U)}
    (h₁ : nerveBase K U z = nerveBase K U z') (h₂ : nerveProj K U z = nerveProj K U z') : z = z' :=
  subspaceHocolim_ext ((faceSubdivision K).injective h₁) h₂

/-- **The points of the homotopy colimit of the nerve diagram** are the pairs `(b, x)` of a point
`b` of the complex and a point `x` of the space that lies in `U i` for all vertices `i` of the
carrier of `b`. -/
theorem exists_nerveHocolim (b : K.Realization) (x : X) (h : ∀ i ∈ b.1.support, x ∈ U i) :
    ∃ z : hocolim (nerveDiagram K U), nerveBase K U z = b ∧ nerveProj K U z = x := by
  obtain ⟨z, h₁, h₂⟩ := exists_subspaceHocolim (antitone_faceInter K U)
    ((faceSubdivision K).symm b) x fun S hS => mem_faceInter.mpr fun i hi => h i (by
      rw [← (faceSubdivision K).apply_symm_apply b]
      exact mem_support_faceSubdivision.mpr ⟨S, hS, hi⟩)
  exact ⟨z, (congrArg (faceSubdivision K) h₁).trans ((faceSubdivision K).apply_symm_apply b), h₂⟩

/-- The point of the homotopy colimit of the nerve diagram with given projections. -/
def nerveMk (b : K.Realization) (x : X) (h : ∀ i ∈ b.1.support, x ∈ U i) :
    hocolim (nerveDiagram K U) := (exists_nerveHocolim b x h).choose

@[simp]
theorem nerveBase_nerveMk (b : K.Realization) (x : X) (h : ∀ i ∈ b.1.support, x ∈ U i) :
    nerveBase K U (nerveMk b x h) = b := (exists_nerveHocolim b x h).choose_spec.1

@[simp]
theorem nerveProj_nerveMk (b : K.Realization) (x : X) (h : ∀ i ∈ b.1.support, x ∈ U i) :
    nerveProj K U (nerveMk b x h) = x := (exists_nerveHocolim b x h).choose_spec.2

/-- **Continuity into the homotopy colimit of the nerve diagram.** A map `F` into the homotopy
colimit is continuous if its projection to `X` and the barycentric coordinates of its projection to
`|K|` are continuous, and if every point has a neighbourhood `W` and a finite set `T` of indices
such that the points of `F(W)` have a projection to `|K|` that is supported on `T` and a projection
to `X` that lies in `U i` for all `i ∈ T`. -/
theorem continuous_nerveHocolim {Z : Type*} [TopologicalSpace Z]
    {F : Z → hocolim (nerveDiagram K U)} (hp : Continuous fun z => nerveProj K U (F z))
    (hb : ∀ i, Continuous fun z => (nerveBase K U (F z)).1 i)
    (hloc : ∀ z, ∃ T : Finset ι, ∀ᶠ y in 𝓝 z, (nerveBase K U (F y)).1.support ⊆ T ∧
      ∀ i ∈ T, nerveProj K U (F y) ∈ U i) : Continuous F := by
  classical
  have hc : Continuous fun z => nerveBase K U (F z) :=
    continuous_realization_of_eventually_support_subset hb fun z =>
      (hloc z).imp fun T hT => hT.mono fun _ h => h.1
  have hs : ∀ z, subspaceBase (antitone_faceInter K U) (F z) =
      (faceSubdivision K).symm (nerveBase K U (F z)) := fun z =>
    ((faceSubdivision K).symm_apply_apply _).symm
  refine continuous_subspaceHocolim hp (fun S => ?_) fun z => ?_
  · simp only [hs]
    exact (continuous_apply S).comp ((continuous_realization_coe _).comp
      ((faceSubdivision K).symm.continuous.comp hc))
  · obtain ⟨T, hT⟩ := hloc z
    refine ⟨T.powerset.subtype (· ∈ K), hT.mono fun y hy => ⟨fun S hS => ?_, fun S hS => ?_⟩⟩
    · exact Finset.mem_subtype.mpr (Finset.mem_powerset.mpr fun i hi =>
        hy.1 (mem_support_faceSubdivision.mpr ⟨S, hS, hi⟩))
    · exact mem_faceInter.mpr fun i hi =>
        hy.2 i (Finset.mem_powerset.mp (Finset.mem_subtype.mp hS) hi)

end TopComb
