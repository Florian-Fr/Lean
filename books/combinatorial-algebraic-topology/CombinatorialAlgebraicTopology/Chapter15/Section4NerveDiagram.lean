module

public import TopComb.Hocolim.GluingExample
public import TopComb.Hocolim.NerveDiagramBase
public import TopComb.Hocolim.ProjectionCofibration
public import TopComb.Hocolim.ProjectionGluing
public import TopComb.Nerve.OpenGluing

/-!
# Chapter 15, Sections 4 and 5: nerve diagrams, the projection lemma, the gluing lemma

D. N. Kozlov, *Combinatorial Algebraic Topology*, Sections 15.4.1, 15.4.2 and 15.5.1, pp. 267, 268,
271 and 272: the nerve of a covering, the nerve diagram and its colimit, partitions of unity, the
projection lemma, and the gluing lemma with its proof by homotopy colimits.

A covering of a space `X` is a family `U : ι → Set X` of nonempty sets with `⋃ i, U i = univ`
(p. 266). Its nerve is `nerve U hU`, where `hU` states that the members are nonempty. The nerve
diagram is a diagram over the trisp `(ofPoset (Face N)).nerve` of the barycentric subdivision of the
nerve `N`; its simplices are the chains of faces of `N`. The colimit, the homotopy colimit and the
projection `p_f` are `colim`, `hocolim` and `fiberProjection`. The map of the colimit to `X` is
`nerveColimMap`, and its composition with `p_f` is `nerveProj`.
-/

@[expose] public noncomputable section

open AbstractSimplicialComplex Set TopComb Topology CategoryTheory TauCeti.SetLike unitInterval
open TopComb.ArrowPicture TopComb.TrispDiagram Convexity
open scoped ContinuousMap

namespace CombinatorialAlgebraicTopology

universe u v

/-! ### The nerve and the nerve diagram -/

section NerveDiagram

variable {X ι : Type u} (U : ι → Set X) (hU : ∀ i, (U i).Nonempty)

/-- **Definition 15.14** (p. 267). The nerve of a covering `U` is the simplicial complex whose set
of vertices is the index set, and whose simplices are the nonempty finite sets `S` of indices such
that `⋂ i ∈ S, U i` is nonempty. -/
theorem definition_15_14 :
    (∀ i, {i} ∈ nerve U hU) ∧
      ∀ S : Finset ι, S ∈ nerve U hU ↔ S.Nonempty ∧ (⋂ i ∈ S, U i).Nonempty :=
  ⟨(nerve U hU).singleton_mem, fun _ => mem_nerve_iff⟩

variable [TopologicalSpace X]

/-- **Definition 15.15** (p. 267). The nerve diagram of a covering `U`: a diagram of spaces over the
barycentric subdivision of the nerve. -/
def coveringDiagram : TrispDiagram (ofPoset (Face (nerve U hU))).nerve TopCat.{u} :=
  nerveDiagram (nerve U hU) U

/-- **Definition 15.15** (p. 267): the space of the trisp over which the nerve diagram is defined is
homeomorphic to the realization of the nerve. -/
def coveringBaseHomeomorph :
    (ofPoset (Face (nerve U hU))).nerve.Space ≃ₜ (nerve U hU).Realization :=
  subdivisionSpaceHomeomorph (nerve U hU)

/-- **Definition 15.15** (p. 267): the space of the nerve diagram at a simplex `S` of the nerve is
`⋂ i ∈ S, U i`. -/
theorem definition_15_15 (S : Face (nerve U hU)) :
    (coveringDiagram U hU).obj (vertexOf (A := ofPoset (Face (nerve U hU))) S) =
      TopCat.of ↥(⋂ i ∈ S.1, U i) := rfl

/-- **Definition 15.15** (p. 267): the map `D(S₁ → S₂)` of the nerve diagram, for `S₂ ⊂ S₁`, is the
inclusion of `⋂ i ∈ S₁, U i` into `⋂ i ∈ S₂, U i`. -/
theorem definition_15_15_map {S₁ S₂ : Face (nerve U hU)} (h : S₂ < S₁) :
    (coveringDiagram U hU).map
        (arrowEdge (A := ofPoset (Face (nerve U hU))) (a := S₁) (b := S₂) (posetArrow h)) =
      TopCat.ofHom ⟨inclusion (antitone_faceInter (nerve U hU) U h.le), continuous_inclusion _⟩ :=
  Diagram.toTrisp_map_arrowEdge (A := ofPoset (Face (nerve U hU)))
    (subspaceDiagram (antitone_faceInter (nerve U hU) U)) (posetArrow h)

variable {U} (hc : ⋃ i, U i = univ)

include hc

/-- The text before **Definition 15.16** (p. 267), `colim D = X`: the inclusions induce a continuous
bijection of the colimit of the nerve diagram with `X`. -/
theorem definition_15_15_colimit : Function.Bijective (nerveColimMap (nerve U hU) U) :=
  bijective_nerveColimMap hc fun _ hS h => mem_nerve_iff.mpr ⟨hS, h⟩

/-- The text before **Definition 15.16** (p. 267), `colim D = X`: the bijection of the colimit of
the nerve diagram with `X` is a homeomorphism if and only if the topology of `X` is coherent with
the covering, that is, a subset of `X` is open if its intersections with the sets `U i` are open in
`U i`. -/
theorem definition_15_15_colimit_iff :
    IsHomeomorph (nerveColimMap (nerve U hU) U) ↔ IsCoherentWith (range U) :=
  isHomeomorph_nerveColimMap_iff hc fun _ hS h => mem_nerve_iff.mpr ⟨hS, h⟩

/-- The text before **Definition 15.16** (p. 267), `colim D = X`, for open coverings. -/
theorem definition_15_15_colimit_open (ho : ∀ i, IsOpen (U i)) :
    IsHomeomorph (nerveColimMap (nerve U hU) U) :=
  isHomeomorph_nerveColimMap_of_isOpen ho hc fun _ hS h => mem_nerve_iff.mpr ⟨hS, h⟩

/-- The text before **Definition 15.16** (p. 267), `colim D = X`, for locally finite closed
coverings. -/
theorem definition_15_15_colimit_closed (hf : LocallyFinite U) (hU' : ∀ i, IsClosed (U i)) :
    IsHomeomorph (nerveColimMap (nerve U hU) U) :=
  isHomeomorph_nerveColimMap_of_isClosed hf hU' hc fun _ hS h => mem_nerve_iff.mpr ⟨hS, h⟩

omit hc in
/-- An example for the text before **Definition 15.16** (p. 267): for the covering of the real line
by its points, the bijection of the colimit of the nerve diagram with the line is not a
homeomorphism. -/
theorem definition_15_15_colimit_example :
    ⋃ x : ℝ, ({x} : Set ℝ) = univ ∧
      ¬ IsHomeomorph
        (nerveColimMap (nerve (fun x : ℝ => {x}) singleton_nonempty) fun x => {x}) := by
  have hc : ⋃ x : ℝ, ({x} : Set ℝ) = univ := iUnion_of_singleton ℝ
  refine ⟨hc, fun h => ?_⟩
  have h := (definition_15_15_colimit_iff singleton_nonempty hc).mp h
  refine not_isOpen_singleton (0 : ℝ) (h.isOpen_of_forall_induced _ ?_)
  rintro _ ⟨x, rfl⟩
  exact isOpen_discrete _

end NerveDiagram

/-! ### Partitions of unity -/

section Partition

variable {X : Type u} [TopologicalSpace X] {ι : Type v}

/-- **Definition 15.16** (p. 267). A partition of unity for a locally finite open covering `U` is a
family of continuous maps `φ i : X → [0, 1]` such that the closed support of `φ i` lies in `U i`,
and `∑ i, φ i x = 1` for all `x`. -/
structure IsPartitionOfUnityFor (U : ι → Set X) (φ : ι → C(X, I)) : Prop where
  tsupport_subset : ∀ i, tsupport (fun x => (φ i x : ℝ)) ⊆ U i
  sum_eq_one : ∀ x, ∑ᶠ i, (φ i x : ℝ) = 1

/-- **Definition 15.16** (p. 267), the second part. A partition of unity subordinate to an open
covering `U` is a partition of unity for a locally finite open refinement `V` of `U`. -/
def IsPartitionOfUnitySubordinateTo {κ : Type*} (U : ι → Set X) (φ : κ → C(X, I)) : Prop :=
  ∃ V : κ → Set X, (∀ j, IsOpen (V j)) ∧ ⋃ j, V j = univ ∧ LocallyFinite V ∧
    (∀ j, ∃ i, V j ⊆ U i) ∧ IsPartitionOfUnityFor V φ

/-- **Definition 15.16** (p. 267): for a locally finite covering `U`, the partitions of unity for
`U` are the partitions of unity `ψ : PartitionOfUnity ι X` with `ψ.IsSubordinate U`. -/
theorem definition_15_16 {U : ι → Set X} (hf : LocallyFinite U) (φ : ι → C(X, I)) :
    IsPartitionOfUnityFor U φ ↔
      ∃ ψ : PartitionOfUnity ι X, ψ.IsSubordinate U ∧ ∀ i x, ψ i x = φ i x := by
  constructor
  · intro h
    exact ⟨{
      toFun := fun i => ⟨fun x => (φ i x : ℝ), continuous_subtype_val.comp (φ i).continuous⟩
      locallyFinite' := hf.subset fun i => (subset_tsupport _).trans (h.tsupport_subset i)
      nonneg' := fun i x => (φ i x).2.1
      sum_eq_one' := fun x _ => h.sum_eq_one x
      sum_le_one' := fun x => (h.sum_eq_one x).le }, h.tsupport_subset, fun _ _ => rfl⟩
  · rintro ⟨ψ, hψ, h⟩
    have he : ∀ i, (fun x => (φ i x : ℝ)) = ψ i := fun i => funext fun x => (h i x).symm
    refine ⟨fun i => by rw [he]; exact hψ i, fun x => ?_⟩
    rw [← ψ.sum_eq_one (mem_univ x)]
    exact finsum_congr fun i => (h i x).symm

/-- **Definition 15.16** (p. 267), the second part: a partition of unity subordinate to an open
covering `U` is given by a partition of unity `ψ : PartitionOfUnity κ X`, and the closed support of
every function lies in a member of `U`. -/
theorem definition_15_16_subordinate {κ : Type*} {U : ι → Set X} {φ : κ → C(X, I)}
    (h : IsPartitionOfUnitySubordinateTo U φ) :
    ∃ ψ : PartitionOfUnity κ X, (∀ j x, ψ j x = φ j x) ∧ ∀ j, ∃ i, tsupport (ψ j) ⊆ U i := by
  obtain ⟨V, -, -, hf, hr, hφ⟩ := h
  obtain ⟨ψ, hψ, he⟩ := (definition_15_16 hf φ).mp hφ
  refine ⟨ψ, he, fun j => ?_⟩
  obtain ⟨i, hi⟩ := hr j
  exact ⟨i, (hψ j).trans hi⟩

/-- The text after **Definition 15.16** (p. 267), the normalization: let `U` be a locally finite
covering, and let `φ i : X → [0, 1]` be continuous maps such that the closed support of `φ i` lies
in `U i` and the sum `∑ i, φ i x` is nowhere zero. Then the quotients of the functions `φ i` by
their sum form a partition of unity for `U`. -/
theorem definition_15_16_normalization {U : ι → Set X} (hf : LocallyFinite U) (φ : ι → C(X, I))
    (hφ : ∀ i, tsupport (fun x => (φ i x : ℝ)) ⊆ U i) (hs : ∀ x, ∑ᶠ i, (φ i x : ℝ) ≠ 0) :
    ∃ ψ : ι → C(X, I), IsPartitionOfUnityFor U ψ ∧
      ∀ i x, (ψ i x : ℝ) = φ i x / ∑ᶠ j, (φ j x : ℝ) := by
  have hl : LocallyFinite fun i => Function.support fun x => (φ i x : ℝ) :=
    hf.subset fun i => (subset_tsupport _).trans (hφ i)
  have hc : ∀ i, Continuous fun x => (φ i x : ℝ) := fun i =>
    continuous_subtype_val.comp (φ i).continuous
  have hsc : Continuous fun x => ∑ᶠ j, (φ j x : ℝ) := continuous_finsum hc hl
  have hfin : ∀ x, (Function.support fun i => (φ i x : ℝ)).Finite := fun x => hl.point_finite x
  have hle : ∀ i x, (φ i x : ℝ) ≤ ∑ᶠ j, (φ j x : ℝ) := fun i x =>
    single_le_finsum i (hfin x) fun j => (φ j x).2.1
  have hs₀ : ∀ x, 0 ≤ ∑ᶠ j, (φ j x : ℝ) := fun x => finsum_nonneg fun j => (φ j x).2.1
  refine ⟨fun i => ⟨fun x => ⟨φ i x / ∑ᶠ j, (φ j x : ℝ), div_nonneg (φ i x).2.1 (hs₀ x),
    div_le_one_of_le₀ (hle i x) (hs₀ x)⟩, ((hc i).div hsc hs).subtype_mk _⟩, ⟨fun i => ?_,
      fun x => ?_⟩, fun _ _ => rfl⟩
  · refine (closure_mono ?_).trans (hφ i)
    intro x hx h
    exact hx (by simp only [ContinuousMap.coe_mk, h, zero_div])
  · change ∑ᶠ i, (φ i x : ℝ) / ∑ᶠ j, (φ j x : ℝ) = 1
    simp only [div_eq_mul_inv]
    rw [← finsum_mul, mul_inv_cancel₀ (hs x)]

end Partition

/-! ### The projection lemma -/

section Projection

variable {X ι : Type u} [TopologicalSpace X] {U : ι → Set X} (hU : ∀ i, (U i).Nonempty)

/-- **Theorem 15.19** (projection lemma, p. 268). Let `U` be an open covering of a paracompact
Hausdorff space `X`, and let `D` be the nerve diagram of `U`. Then the colimit of `D` is `X`, and
the projection `p_f : hocolim D → colim D` is a homotopy equivalence. The covering need not be
locally finite. -/
theorem theorem_15_19 [ParacompactSpace X] [T2Space X] (ho : ∀ i, IsOpen (U i))
    (hc : ⋃ i, U i = univ) :
    IsHomeomorph (nerveColimMap (nerve U hU) U) ∧
      ∃ e : hocolim (coveringDiagram U hU) ≃ₕ colim (coveringDiagram U hU),
        e.toFun = (fiberProjection (coveringDiagram U hU)).hom :=
  have h := definition_15_15_colimit_open hU hc ho
  ⟨h, exists_homotopyEquiv_fiberProjection h
    (exists_homotopyEquiv_nerveProj_of_isOpen ho hc fun _ hS h => mem_nerve_iff.mpr ⟨hS, h⟩)⟩

/-- **Theorem 15.19** (projection lemma, p. 268) for the projection to `X`, which is the composition
of `p_f` and of the homeomorphism of the colimit with `X`. -/
theorem theorem_15_19_space [ParacompactSpace X] [T2Space X] (ho : ∀ i, IsOpen (U i))
    (hc : ⋃ i, U i = univ) :
    ∃ e : hocolim (coveringDiagram U hU) ≃ₕ X,
      ∀ z, e z = nerveColimMap (nerve U hU) U (fiberProjection (coveringDiagram U hU) z) := by
  obtain ⟨e, he⟩ := exists_homotopyEquiv_nerveProj_of_isOpen (K := nerve U hU) ho hc
    fun _ hS h => mem_nerve_iff.mpr ⟨hS, h⟩
  exact ⟨e, fun z => ContinuousMap.congr_fun he z⟩

/-- **Theorem 15.19** (projection lemma, p. 268) for locally finite open coverings of normal spaces.
-/
theorem theorem_15_19_normal [NormalSpace X] (ho : ∀ i, IsOpen (U i)) (hc : ⋃ i, U i = univ)
    (hf : LocallyFinite U) :
    ∃ e : hocolim (coveringDiagram U hU) ≃ₕ colim (coveringDiagram U hU),
      e.toFun = (fiberProjection (coveringDiagram U hU)).hom :=
  exists_homotopyEquiv_fiberProjection (definition_15_15_colimit_open hU hc ho)
    (exists_homotopyEquiv_nerveProj_of_locallyFinite hf ho hc
      fun _ hS h => mem_nerve_iff.mpr ⟨hS, h⟩)

/-- The proof of **Theorem 15.19** (p. 268), the encoding of the points: the points of `hocolim D`
are the pairs `(α, β)` of a point `α` of the nerve, in the interior of a simplex `σ`, and a point
`β` of `⋂ i ∈ σ, U i`. The point `α` is the image under the base projection, and `β` is the image
under the projection to `X`. No condition on the covering is needed. -/
theorem theorem_15_19_points :
    BijOn (fun z => (coveringBaseHomeomorph U hU (baseProjection (coveringDiagram U hU) z),
        nerveProj (nerve U hU) U z)) univ
      {p | ∀ i ∈ p.1.1.support, p.2 ∈ U i} := by
  have hb := nerveBase_eq (nerve U hU) U
  refine ⟨fun z _ i hi => ?_, fun z _ z' _ h => ?_, fun p hp => ?_⟩
  · exact nerveProj_mem z ((congrArg (fun b => i ∈ b.1.support) (hb z)).mpr hi)
  · exact nerveHocolim_ext ((hb z).trans ((congrArg Prod.fst h).trans (hb z').symm))
      (congrArg Prod.snd h)
  · obtain ⟨z, h₁, h₂⟩ := exists_nerveHocolim p.1 p.2 hp
    exact ⟨z, mem_univ z, Prod.ext ((hb z).symm.trans h₁) h₂⟩

/-- The proof of **Theorem 15.19** (p. 268), the map `g(x) = (∑ i, φ i x • v i, x)`: for an open
covering `U` and a partition of unity `φ` for `U`, the map `g`, which is called the Segal map in
Figure 15.4 and in Section 15.5.1, is a homotopy inverse of the projection to `X`. No condition on
the space is needed. -/
theorem theorem_15_19_segal (ho : ∀ i, IsOpen (U i)) (φ : PartitionOfUnity ι X)
    (hφ : φ.IsSubordinate U) :
    ∃ e : hocolim (coveringDiagram U hU) ≃ₕ X, e.toFun = nerveProj (nerve U hU) U ∧
      ∀ x, nerveProj (nerve U hU) U (e.invFun x) = x ∧
        ∀ i, (coveringBaseHomeomorph U hU
          (baseProjection (coveringDiagram U hU) (e.invFun x))).1 i = φ i x := by
  obtain ⟨e, he, hi⟩ := exists_homotopyEquiv_nerveProj_of_partitionOfUnity (K := nerve U hU) φ ho hφ
    fun _ hS h => mem_nerve_iff.mpr ⟨hS, h⟩
  refine ⟨e, he, fun x => ⟨?_, fun i => ?_⟩⟩
  · rw [hi]
    exact nerveProj_segalMap _ _ _ _ _ _ x
  · refine (congrArg (fun b => b.1 i) (nerveBase_eq (nerve U hU) U _)).symm.trans ?_
    rw [hi]
    exact nerveBase_segalMap_apply _ _ _ _ _ _ x i

/-- **Remark 15.20** (p. 268), the first statement: the projection lemma for coverings of CW
complexes by subcomplexes. The covering may be infinite and need not be locally finite. -/
theorem remark_15_20 [T2Space X] [CWComplex (univ : Set X)]
    (A : ι → RelCWComplex.Subcomplex (univ : Set X)) (hA : ∀ i, (A i : Set X).Nonempty)
    (hc : ⋃ i, (A i : Set X) = univ) :
    ∃ e : hocolim (coveringDiagram (fun i => (A i : Set X)) hA) ≃ₕ X,
      e.toFun = nerveProj (nerve (fun i => (A i : Set X)) hA) fun i => (A i : Set X) :=
  exists_homotopyEquiv_nerveProj_of_iUnion_subcomplex hc fun _ hS h => mem_nerve_iff.mpr ⟨hS, h⟩

/-- **Remark 15.20** (p. 268), the second statement: the projection lemma for finite closed
coverings such that the inclusions of all intersections of at least one member are cofibrations,
that is, the pairs `(X, ⋂ i ∈ J, U i)` are NDR-pairs. -/
theorem remark_15_20_cofibrations [Finite ι] (hUc : ∀ i, IsClosed (U i))
    (hcof : ∀ J : Finset ι, J.Nonempty → TauCeti.HasHomotopyExtensionProperty (⋂ i ∈ J, U i))
    (hc : ⋃ i, U i = univ) :
    ∃ e : hocolim (coveringDiagram U hU) ≃ₕ colim (coveringDiagram U hU),
      e.toFun = (fiberProjection (coveringDiagram U hU)).hom :=
  exists_homotopyEquiv_fiberProjection
    (definition_15_15_colimit_closed hU hc (locallyFinite_of_finite U) hUc)
    (exists_homotopyEquiv_nerveProj_of_cofibration hUc hcof hc
      fun _ hS h => mem_nerve_iff.mpr ⟨hS, h⟩)

end Projection

/-! ### The gluing lemma -/

section Gluing

/-- **Theorem 15.25** (gluing lemma, p. 271). Let `A` and `B` be open in `X = A ∪ B`, let `C` and
`D` be open in `Y = C ∪ D`, and let `X` and `Y` be normal spaces. If the map `f : X → Y` restricts
to homotopy equivalences `A → C`, `B → D` and `A ∩ B → C ∩ D`, then `f` is a homotopy equivalence.
-/
theorem theorem_15_25 {X : Type u} [TopologicalSpace X] [NormalSpace X] {Y : Type v}
    [TopologicalSpace Y] [NormalSpace Y] {f : C(X, Y)} {A B : Set X} {C D : Set Y}
    (hAo : IsOpen A) (hBo : IsOpen B) (hCo : IsOpen C) (hDo : IsOpen D) (hX : A ∪ B = univ)
    (hY : C ∪ D = univ) (hA : IsHomotopyEquivOn f A C) (hB : IsHomotopyEquivOn f B D)
    (hAB : IsHomotopyEquivOn f (A ∩ B) (C ∩ D)) : ∃ e : X ≃ₕ Y, e.toFun = f :=
  Nerve.exists_homotopyEquiv_of_isOpen_union hAo hBo hCo hDo hX hY hA hB hAB

/-- An example for **Theorem 15.25** (p. 271) that shows why a condition on `Y` is assumed: a map
from the circle to a space `Y` with finitely many points that satisfies the other assumptions of the
theorem, while the circle and `Y` are not homotopy equivalent. -/
theorem theorem_15_25_example :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (f : C(Metric.sphere (0 : ℂ) 1, Y))
      (A B : Set (Metric.sphere (0 : ℂ) 1)) (C D : Set Y), Finite Y ∧ IsOpen A ∧ IsOpen B ∧
        IsOpen C ∧ IsOpen D ∧ A ∪ B = univ ∧ C ∪ D = univ ∧ IsHomotopyEquivOn f A C ∧
          IsHomotopyEquivOn f B D ∧ IsHomotopyEquivOn f (A ∩ B) (C ∩ D) ∧
            IsEmpty (Metric.sphere (0 : ℂ) 1 ≃ₕ Y) :=
  exists_isOpen_union_isEmpty_homotopyEquiv

variable {X Y ι : Type u} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)} {U : ι → Set X}
  {V : ι → Set Y}

/-- **Theorem 15.25** (gluing lemma, p. 271) for coverings with an arbitrary index set: let `U` and
`V` be open coverings of the paracompact Hausdorff spaces `X` and `Y`. If the map `f : X → Y`
restricts to homotopy equivalences `⋂ i ∈ S, U i → ⋂ i ∈ S, V i` for all nonempty finite sets `S` of
indices, then `f` is a homotopy equivalence. -/
theorem theorem_15_25_coverings [ParacompactSpace X] [T2Space X] [ParacompactSpace Y] [T2Space Y]
    (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, IsOpen (V i)) (hX : ⋃ i, U i = univ)
    (hY : ⋃ i, V i = univ)
    (hf : ∀ S : Finset ι, S.Nonempty → IsHomotopyEquivOn f (⋂ i ∈ S, U i) (⋂ i ∈ S, V i)) :
    ∃ e : X ≃ₕ Y, e.toFun = f :=
  exists_homotopyEquiv_of_isOpen_iUnion hU hV hX hY hf

/-- The proof of **Theorem 15.25** (p. 272), the nerve diagrams: if `f` restricts to homotopy
equivalences of the intersections, then the two coverings have the same nerve, so that the nerve
diagrams are defined over the same trisp. -/
theorem theorem_15_25_nerve (hU : ∀ i, (U i).Nonempty) (hV : ∀ i, (V i).Nonempty)
    (hf : ∀ S : Finset ι, S.Nonempty → IsHomotopyEquivOn f (⋂ i ∈ S, U i) (⋂ i ∈ S, V i)) :
    nerve V hV = nerve U hU := by
  refine SetLike.ext fun S => ?_
  rw [mem_nerve_iff, mem_nerve_iff]
  refine and_congr_right fun hS => ?_
  obtain ⟨e, -⟩ := hf S hS
  exact ⟨fun ⟨y, hy⟩ => ⟨_, (e.symm ⟨y, hy⟩).2⟩, fun ⟨x, hx⟩ => ⟨_, (e ⟨x, hx⟩).2⟩⟩

/-- The proof of **Theorem 15.25** (p. 272), the map `hocolim F : hocolim D₁ → hocolim D₂` of the
homotopy colimits of the nerve diagrams that is induced by `f` is a homotopy equivalence. The nerve
diagram `D₂` of `V` is written over the nerve of `U`, which is the nerve of `V` by
`theorem_15_25_nerve`. -/
theorem theorem_15_25_hocolim (hU : ∀ i, (U i).Nonempty) (hfU : ∀ i, MapsTo f (U i) (V i))
    (hf : ∀ S : Finset ι, S.Nonempty → IsHomotopyEquivOn f (⋂ i ∈ S, U i) (⋂ i ∈ S, V i)) :
    ∃ e : hocolim (coveringDiagram U hU) ≃ₕ hocolim (nerveDiagram (nerve U hU) V),
      e.toFun = (hocolimMap (nerveDiagramMap (nerve U hU) hfU)).hom :=
  exists_homotopyEquiv_hocolimMap_nerveDiagramMap hfU fun S hS => hf S (mem_nerve_iff.mp hS).1

/-- The proof of **Theorem 15.25** (p. 272), the commutative diagram: the map `f` is the composition
`p_f ∘ hocolim F ∘ s₁` of the Segal map `s₁` of a partition of unity `φ` for the open covering `U`,
of the map of homotopy colimits, and of the projection to `Y`. -/
theorem theorem_15_25_composition (hU : ∀ i, (U i).Nonempty) (hfU : ∀ i, MapsTo f (U i) (V i))
    (ho : ∀ i, IsOpen (U i)) (φ : PartitionOfUnity ι X) (hφ : φ.IsSubordinate U) :
    ((nerveProj (nerve U hU) V).comp (hocolimMap (nerveDiagramMap (nerve U hU) hfU)).hom).comp
      (segalMap φ ho hφ (.id X) (fun i => mapsTo_id (U i))
        fun _ hS h => mem_nerve_iff.mpr ⟨hS, h⟩) = f :=
  nerveProj_hocolimMap_segalMap hfU φ ho hφ _

/-- **Theorem 15.25** (gluing lemma, p. 271) for coverings of CW complexes by subcomplexes, as in
Remark 15.26, with an arbitrary index set. -/
theorem theorem_15_25_subcomplexes [T2Space X] [CWComplex (univ : Set X)] [T2Space Y]
    [CWComplex (univ : Set Y)] {A : ι → RelCWComplex.Subcomplex (univ : Set X)}
    {C : ι → RelCWComplex.Subcomplex (univ : Set Y)} (hX : ⋃ i, (A i : Set X) = univ)
    (hY : ⋃ i, (C i : Set Y) = univ)
    (hf : ∀ S : Finset ι, S.Nonempty →
      IsHomotopyEquivOn f (⋂ i ∈ S, (A i : Set X)) (⋂ i ∈ S, (C i : Set Y))) :
    ∃ e : X ≃ₕ Y, e.toFun = f :=
  exists_homotopyEquiv_of_iUnion_subcomplex hX hY hf

end Gluing

end CombinatorialAlgebraicTopology
