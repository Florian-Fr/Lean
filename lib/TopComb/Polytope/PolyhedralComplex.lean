module

public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Analysis.PolyhedralBanach.Polytope

import PaperLib.Analysis.PolyhedralBanach.FacePoly
import TauCeti.Analysis.Convex.StdSimplex

/-!
# Polyhedral complexes

* `CellUnion 𝒞`: the union of a family `𝒞` of subsets of a topological space `E`, with the weak
  topology: a set is open if and only if its intersection with every member of `𝒞` is open in that
  member (`CellUnion.isOpen_iff`, `CellUnion.isClosed_iff`). For a finite family of closed sets this
  is the topology of a subspace of `E` (`CellUnion.isClosedEmbedding_coe`). A subfamily that meets
  every member of `𝒞` in a finite union of its own members gives a closed subspace
  (`CellUnion.isClosedEmbedding_inclusion`).
* `GeometricPolyhedralComplex E`: a set of nonempty polytopes in a normed space `E` that contains
  the nonempty faces of its members and in which two members meet in a common face. The empty
  polytope is left out.
* `PolyhedralComplex X`: a structure of a polyhedral complex on a topological space `X`. Every cell
  `c` has a polytope `K.polytope c` and an injective characteristic map `K.map c` to `X`. Every
  nonempty face of the polytope of `c` is identified with the polytope of a cell `d` by a
  homeomorphism that preserves faces and dimensions and is compatible with the characteristic maps.
  Every point of `X` lies in the image of the relative interior of exactly one polytope, and a set
  is closed if its preimages under all characteristic maps are closed.
* `PolyhedralComplex.isClosedEmbedding_map`: the characteristic maps are closed embeddings.
  `PolyhedralComplex.skeletonLT n`: the union of the cells of dimension less than `n`, a closed set
  (`isClosed_skeletonLT`). The next skeleton arises by attaching the polytopes of dimension `n`
  along their relative boundaries: `preimage_skeletonLT`, `mem_skeletonLT_succ_iff`,
  `isClosed_iff_of_subset_skeletonLT_succ`; and a set is closed if and only if its intersections
  with the skeleta are closed (`isClosed_iff_skeletonLT`).
* `GeometricPolyhedralComplex.toPolyhedralComplex`: a geometric polyhedral complex in `ℝ^N` is a
  polyhedral complex.
* `PolyhedralComplex.restrict`: a set of cells that contains the faces of its members gives a
  polyhedral complex on the union of these cells, a closed set (`isClosed_carrier`).
  `PolyhedralComplex.induced S`: the subcomplex of the cells whose vertices all lie in `S`.
* `IsGeometricSimplex`, `IsGeometricCube`, `IsProductOfSimplices`: polytopes that are simplices,
  affine images of cubes, and affine images of products of simplices.
* `simplices K`: the simplices of a `Geometry.SimplicialComplex`, as sets. The union of the
  simplices with the weak topology is `CellUnion (simplices K)`; a subcomplex gives a closed
  subspace (`isClosedEmbedding_inclusion_simplices`).

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Subsections 2.2.3 and 2.2.4,
  pp. 23–28.
-/

@[expose] public section

noncomputable section

open Set Topology

namespace TopComb

/-! ### Unions of families of sets -/

section CellUnion

variable {E : Type*}

/-- The union of a family of subsets of a topological space, with the weak topology. -/
def CellUnion (𝒞 : Set (Set E)) : Type _ := ↥(⋃₀ 𝒞)

namespace CellUnion

variable {𝒞 𝒟 : Set (Set E)}

/-- The inclusion of a member of the family into the union. -/
def incl (s : 𝒞) (x : s.1) : CellUnion 𝒞 := ⟨x.1, mem_sUnion_of_mem x.2 s.2⟩

/-- The inclusion of a member of the family is injective. -/
theorem incl_injective (s : 𝒞) : Function.Injective (incl s) := fun _ _ h =>
  Subtype.ext (congrArg (fun z : ↥(⋃₀ 𝒞) => z.1) h)

/-- The map of unions for a subfamily. -/
def inclusion (h : 𝒞 ⊆ 𝒟) (x : CellUnion 𝒞) : CellUnion 𝒟 := ⟨x.1, sUnion_subset_sUnion h x.2⟩

variable [TopologicalSpace E]

/-- The weak topology. -/
instance : TopologicalSpace (CellUnion 𝒞) := ⨆ s : 𝒞, .coinduced (incl s) inferInstance

/-- A subset of the union is open if and only if its preimage in every member is open. -/
theorem isOpen_iff {A : Set (CellUnion 𝒞)} : IsOpen A ↔ ∀ s : 𝒞, IsOpen (incl s ⁻¹' A) := by
  simp only [isOpen_iSup_iff, isOpen_coinduced]

/-- A subset of the union is closed if and only if its preimage in every member is closed. -/
theorem isClosed_iff {A : Set (CellUnion 𝒞)} : IsClosed A ↔ ∀ s : 𝒞, IsClosed (incl s ⁻¹' A) := by
  simp only [isClosed_iSup_iff, isClosed_coinduced]

/-- The inclusion of a member of the family is continuous. -/
theorem continuous_incl (s : 𝒞) : Continuous (incl s) :=
  continuous_def.2 fun _ hA => isOpen_iff.1 hA s

/-- A map on the union is continuous if and only if it is continuous on every member. -/
theorem continuous_iff {Y : Type*} [TopologicalSpace Y] {f : CellUnion 𝒞 → Y} :
    Continuous f ↔ ∀ s, Continuous (f ∘ incl s) :=
  ⟨fun h s => h.comp (continuous_incl s), fun h => continuous_def.2 fun _ hA =>
    isOpen_iff.2 fun s => hA.preimage (h s)⟩

/-- The weak topology is finer than the topology of a subspace. -/
theorem continuous_coe : Continuous fun x : CellUnion 𝒞 => (x.1 : E) :=
  continuous_iff.2 fun _ => continuous_subtype_val

/-- For a finite family of closed sets the weak topology is the topology of a subspace. -/
theorem isClosedEmbedding_coe (hfin : 𝒞.Finite) (hcl : ∀ s ∈ 𝒞, IsClosed s) :
    IsClosedEmbedding fun x : CellUnion 𝒞 => (x.1 : E) := by
  refine .of_continuous_injective_isClosedMap continuous_coe (fun _ _ h => Subtype.ext h)
    fun A hA => ?_
  have h : (fun x : CellUnion 𝒞 => (x.1 : E)) '' A =
      ⋃ s ∈ 𝒞, {x : E | ∃ h : x ∈ s, ∃ hs : s ∈ 𝒞, incl ⟨s, hs⟩ ⟨x, h⟩ ∈ A} := by
    ext x
    simp only [mem_image, mem_iUnion]
    constructor
    · rintro ⟨⟨x, s, hs, hx⟩, hA, rfl⟩
      exact ⟨s, hs, hx, hs, hA⟩
    · rintro ⟨s, hs, hx, hs', hxA⟩
      exact ⟨incl ⟨s, hs⟩ ⟨x, hx⟩, hxA, rfl⟩
  rw [h]
  refine hfin.isClosed_biUnion fun s hs => ?_
  convert (hcl s hs).isClosedMap_subtype_val _ (isClosed_iff.1 hA ⟨s, hs⟩) using 1
  ext x
  simp [hs]

/-- If a subfamily `𝒞` of a family `𝒟` consists of closed sets and meets every member of `𝒟` in a
finite union of members of `𝒞`, then the union of `𝒞` is a closed subspace of the union of `𝒟`. -/
theorem isClosedEmbedding_inclusion (h : 𝒞 ⊆ 𝒟) (hcl : ∀ s ∈ 𝒞, IsClosed s)
    (hfin : ∀ t ∈ 𝒟, ∃ 𝒯 ⊆ 𝒞, 𝒯.Finite ∧ ⋃₀ 𝒞 ∩ t ⊆ ⋃₀ 𝒯) :
    IsClosedEmbedding (inclusion h) := by
  refine .of_continuous_injective_isClosedMap (continuous_iff.2 fun s => ?_)
    (fun x y hxy => Subtype.ext (congrArg (fun z : ↥(⋃₀ 𝒟) => z.1) hxy)) fun A hA => ?_
  · exact continuous_incl (𝒞 := 𝒟) ⟨s.1, h s.2⟩
  · refine isClosed_iff.2 fun t => ?_
    obtain ⟨𝒯, h𝒯, hf, hcov⟩ := hfin t.1 t.2
    have hset : incl t ⁻¹' (inclusion h '' A) = ⋃ s ∈ 𝒯, Subtype.val ⁻¹'
        {x : E | ∃ hx : x ∈ s, ∃ hs : s ∈ 𝒞, incl ⟨s, hs⟩ ⟨x, hx⟩ ∈ A} := by
      ext x
      simp only [mem_preimage, mem_image, mem_iUnion, mem_ofPred_eq]
      constructor
      · rintro ⟨y, hy, hyx⟩
        have hyx' : y.1 = x.1 := congrArg (fun z : ↥(⋃₀ 𝒟) => z.1) hyx
        obtain ⟨s, hs, hxs⟩ := hcov ⟨hyx' ▸ y.2, x.2⟩
        refine ⟨s, hs, hxs, h𝒯 hs, ?_⟩
        convert hy using 1
        exact Subtype.ext hyx'.symm
      · rintro ⟨s, -, hx, hs, hA⟩
        exact ⟨_, hA, rfl⟩
    rw [hset]
    refine hf.isClosed_biUnion fun s hs => IsClosed.preimage continuous_subtype_val ?_
    convert (hcl s (h𝒯 hs)).isClosedMap_subtype_val _ (isClosed_iff.1 hA ⟨s, h𝒯 hs⟩) using 1
    ext x
    simp [h𝒯 hs]

end CellUnion

end CellUnion

/-! ### Geometric polyhedral complexes -/

section Geometric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (E) in
/-- A **geometric polyhedral complex** in `E`: a set of nonempty convex polytopes that contains the
nonempty faces of its members and in which the intersection of two members is a face of each. -/
structure GeometricPolyhedralComplex where
  /-- The polytopes of the complex. -/
  cells : Set (Set E)
  nonempty {P : Set E} : P ∈ cells → P.Nonempty
  isPolytope {P : Set E} : P ∈ cells → Convex.IsPolytope P
  mem_of_isFace {P F : Set E} : P ∈ cells → Convex.IsFace P F → F.Nonempty → F ∈ cells
  isFace_inter {P Q : Set E} : P ∈ cells → Q ∈ cells → Convex.IsFace P (P ∩ Q)

/-- A point of a polytope lies in the relative interior if and only if it lies in no proper face. -/
theorem mem_intrinsicInterior_iff [FiniteDimensional ℝ E] {P : Set E} (hP : Convex.IsPolytope P)
    {x : E} (hx : x ∈ P) :
    x ∈ intrinsicInterior ℝ P ↔ ∀ F, Convex.IsFace P F → x ∈ F → F = P := by
  rw [← Convex.eq_minimalFace_iff_mem_intrinsicInterior hP (Convex.isFace_self P) hx]
  constructor
  · intro h F hF hxF
    exact hF.subset.antisymm (h.trans_subset (Convex.minimalFace_subset hF hxF))
  · intro h
    exact (h _ (Convex.isFace_minimalFace hP hx) (Convex.mem_minimalFace P x)).symm

namespace GeometricPolyhedralComplex

variable (Γ : GeometricPolyhedralComplex E)

/-- The union of the polytopes, with the weak topology. -/
abbrev Space : Type _ := CellUnion Γ.cells

/-- The union of the polytopes of a subcomplex is a closed subspace. -/
theorem isClosedEmbedding_inclusion {Γ Γ' : GeometricPolyhedralComplex E}
    (h : Γ'.cells ⊆ Γ.cells) : IsClosedEmbedding (CellUnion.inclusion h) := by
  refine CellUnion.isClosedEmbedding_inclusion h
    (fun P hP => (Γ'.isPolytope hP).isCompact.isClosed) fun Q hQ =>
      ⟨{F ∈ Γ'.cells | Convex.IsFace Q F}, sep_subset _ _,
        (Γ.isPolytope hQ).finite_faces.subset fun F hF => hF.2, ?_⟩
  rintro x ⟨⟨P, hP, hxP⟩, hxQ⟩
  refine ⟨P ∩ Q, ⟨Γ'.mem_of_isFace hP (Γ.isFace_inter (h hP) hQ) ⟨x, hxP, hxQ⟩, ?_⟩, hxP, hxQ⟩
  rw [inter_comm]
  exact Γ.isFace_inter hQ (h hP)

end GeometricPolyhedralComplex

end Geometric

/-! ### Polyhedral complexes -/

universe u v

/-- A structure of a **polyhedral complex** on a topological space `X`. The cells are glued from
convex polytopes. Every nonempty face of the polytope of a cell is identified with the polytope of a
cell by a homeomorphism that preserves faces and dimensions. -/
structure PolyhedralComplex (X : Type u) [TopologicalSpace X] where
  /-- The cells. -/
  Cell : Type v
  /-- The dimension of the space that contains the polytope of a cell. -/
  ambientDim : Cell → ℕ
  /-- The polytope of a cell. -/
  polytope (c : Cell) : Set (EuclideanSpace ℝ (Fin (ambientDim c)))
  isPolytope (c : Cell) : Convex.IsPolytope (polytope c)
  nonempty (c : Cell) : (polytope c).Nonempty
  /-- The characteristic map of a cell. -/
  map (c : Cell) : C(polytope c, X)
  map_injective (c : Cell) : Function.Injective (map c)
  exists_face (c : Cell) (F : Set (EuclideanSpace ℝ (Fin (ambientDim c)))) :
    Convex.IsFace (polytope c) F → F.Nonempty → ∃ (d : Cell) (h : polytope d ≃ₜ F),
      (∀ G ⊆ polytope d, Convex.IsFace (polytope d) G ↔
        Convex.IsFace (polytope c) ((fun y => (h y).1) '' (Subtype.val ⁻¹' G))) ∧
      Convex.affineDim (polytope d) = Convex.affineDim F ∧
      ∀ (y : polytope d) (hy : (h y).1 ∈ polytope c), map d y = map c ⟨(h y).1, hy⟩
  existsUnique_cell (x : X) :
    ∃! c : Cell, ∃ y : polytope c, y.1 ∈ intrinsicInterior ℝ (polytope c) ∧ map c y = x
  isClosed_of_preimage (A : Set X) : (∀ c, IsClosed (map c ⁻¹' A)) → IsClosed A

namespace PolyhedralComplex

variable {X : Type u} [TopologicalSpace X] (K : PolyhedralComplex.{u, v} X)

/-- The dimension of a cell. -/
def dim (c : K.Cell) : ℕ := Convex.affineDim (K.polytope c)

/-- The closed cell of `c`, the image of the characteristic map. -/
def closedCell (c : K.Cell) : Set X := range (K.map c)

/-- The open cell of `c`, the image of the relative interior of the polytope. -/
def openCell (c : K.Cell) : Set X := K.map c '' {y | y.1 ∈ intrinsicInterior ℝ (K.polytope c)}

/-- `K.IsFaceMap c d f`: the map `f` identifies the polytope of the cell `d` with a face of the
polytope of the cell `c`. -/
structure IsFaceMap (c d : K.Cell) (f : K.polytope d → K.polytope c) : Prop where
  isClosedEmbedding : IsClosedEmbedding f
  isFace_iff : ∀ G ⊆ K.polytope d, Convex.IsFace (K.polytope d) G ↔
    Convex.IsFace (K.polytope c) ((fun y => (f y).1) '' (Subtype.val ⁻¹' G))
  affineDim_eq : Convex.affineDim (K.polytope d) = Convex.affineDim (range fun y => (f y).1)
  map_eq : ∀ y, K.map d y = K.map c (f y)

variable {K}

instance (c : K.Cell) : CompactSpace (K.polytope c) :=
  isCompact_iff_compactSpace.1 ((K.isPolytope c).isCompact)

/-- Every nonempty face of the polytope of a cell is the image of a face map. -/
theorem exists_isFaceMap (c : K.Cell) {F : Set (EuclideanSpace ℝ (Fin (K.ambientDim c)))}
    (hF : Convex.IsFace (K.polytope c) F) (hne : F.Nonempty) :
    ∃ d f, K.IsFaceMap c d f ∧ range (fun y => (f y).1) = F := by
  obtain ⟨d, h, h1, h2, h3⟩ := K.exists_face c F hF hne
  have hr : range (fun y => (h y).1) = F := by
    ext x
    exact ⟨by rintro ⟨y, rfl⟩; exact (h y).2, fun hx => ⟨h.symm ⟨x, hx⟩, by simp⟩⟩
  refine ⟨d, fun y => ⟨(h y).1, hF.subset (h y).2⟩, ⟨?_, h1, ?_, fun y => h3 y _⟩, hr⟩
  · refine Continuous.isClosedEmbedding ?_ fun y y' hy => ?_
    · exact (continuous_subtype_val.comp h.continuous).subtype_mk _
    · exact h.injective (Subtype.ext (congrArg (fun z : K.polytope c => z.1) hy))
  · rw [h2, hr]

/-- Every point of the polytope of `c` is the image of a point of the relative interior of a
polytope under a face map, whose image is the minimal face of the point. -/
theorem exists_isFaceMap_of_mem (c : K.Cell) (y : K.polytope c) :
    ∃ d f, K.IsFaceMap c d f ∧ range (fun u => (f u).1) = Convex.minimalFace (K.polytope c) y.1 ∧
      ∃ u : K.polytope d, u.1 ∈ intrinsicInterior ℝ (K.polytope d) ∧ f u = y := by
  have hP := K.isPolytope c
  obtain ⟨d, f, hf, hr⟩ := exists_isFaceMap c (Convex.isFace_minimalFace hP y.2)
    (Convex.minimalFace_nonempty _ _)
  obtain ⟨u, hu⟩ : y.1 ∈ range (fun u => (f u).1) := hr ▸ Convex.mem_minimalFace _ _
  refine ⟨d, f, hf, hr, u, ?_, Subtype.ext hu⟩
  rw [mem_intrinsicInterior_iff (K.isPolytope d) u.2]
  intro G hG huG
  have h1 : Convex.minimalFace (K.polytope c) y.1 ⊆
      (fun y => (f y).1) '' (Subtype.val ⁻¹' G) :=
    Convex.minimalFace_subset ((hf.isFace_iff G hG.subset).1 hG) ⟨u, huG, hu⟩
  refine hG.subset.antisymm fun z hz => ?_
  obtain ⟨w, hw, hwz⟩ := h1 (hr ▸ mem_range_self (f := fun u => (f u).1) ⟨z, hz⟩)
  have := hf.isClosedEmbedding.injective (Subtype.ext hwz)
  subst this
  exact hw

/-- Two points of polytopes with the same image in `X` come from a common point of the relative
interior of a polytope. -/
theorem exists_common_face {c d : K.Cell} {y : K.polytope c} {z : K.polytope d}
    (h : K.map c y = K.map d z) : ∃ e f g, K.IsFaceMap c e f ∧ K.IsFaceMap d e g ∧
      range (fun u => (f u).1) = Convex.minimalFace (K.polytope c) y.1 ∧
      range (fun u => (g u).1) = Convex.minimalFace (K.polytope d) z.1 ∧
      ∃ u : K.polytope e, u.1 ∈ intrinsicInterior ℝ (K.polytope e) ∧ f u = y ∧ g u = z := by
  obtain ⟨e, f, hf, hfr, u, hu, hfu⟩ := exists_isFaceMap_of_mem c y
  obtain ⟨e', g, hg, hgr, u', hu', hgu⟩ := exists_isFaceMap_of_mem d z
  have h1 : K.map e u = K.map c y := by rw [hf.map_eq, hfu]
  have h2 : K.map e' u' = K.map c y := by rw [hg.map_eq, hgu, h]
  obtain rfl := (K.existsUnique_cell (K.map c y)).unique ⟨u, hu, h1⟩ ⟨u', hu', h2⟩
  obtain rfl := K.map_injective e (h1.trans h2.symm)
  exact ⟨e, f, g, hf, hg, hfr, hgr, u, hu, hfu, hgu⟩

private theorem isClosed_of_finite_cover {Y ι : Type*} [TopologicalSpace Y] {T : Set Y} {I : Set ι}
    (hI : I.Finite) {S : ι → Set Y} (hT : T ⊆ ⋃ i ∈ I, S i)
    (h : ∀ i ∈ I, ∃ C, IsClosed C ∧ S i ⊆ C ∧ C ⊆ T) : IsClosed T := by
  choose! C h1 h2 h3 using h
  have : T = ⋃ i ∈ I, C i := by
    refine Subset.antisymm (hT.trans (iUnion₂_mono h2)) (iUnion₂_subset h3)
  rw [this]
  exact hI.isClosed_biUnion h1

/-- The characteristic maps are closed embeddings. -/
theorem isClosedEmbedding_map (c : K.Cell) : IsClosedEmbedding (K.map c) := by
  refine .of_continuous_injective_isClosedMap (K.map c).continuous (K.map_injective c)
    fun B hB => K.isClosed_of_preimage _ fun d => ?_
  refine isClosed_of_finite_cover
    ((K.isPolytope d).finite_faces.prod (K.isPolytope c).finite_faces)
    (S := fun p => {y | ∃ b ∈ B, K.map c b = K.map d y ∧
      Convex.minimalFace (K.polytope d) y.1 = p.1 ∧
        Convex.minimalFace (K.polytope c) b.1 = p.2}) ?_ ?_
  · rintro y ⟨b, hb, hby⟩
    exact mem_iUnion₂.2 ⟨(_, _), ⟨Convex.isFace_minimalFace (K.isPolytope d) y.2,
      Convex.isFace_minimalFace (K.isPolytope c) b.2⟩, b, hb, hby, rfl, rfl⟩
  · rintro ⟨F, G⟩ -
    by_cases hne : {y | ∃ b ∈ B, K.map c b = K.map d y ∧
      Convex.minimalFace (K.polytope d) y.1 = F ∧
        Convex.minimalFace (K.polytope c) b.1 = G}.Nonempty
    · obtain ⟨y, b, hb, hby, hF, hG⟩ := hne
      obtain ⟨e, f, g, hf, hg, hfr, hgr, -⟩ := exists_common_face hby
      refine ⟨g '' (f ⁻¹' B), hg.isClosedEmbedding.isClosedMap _
        (hB.preimage hf.isClosedEmbedding.continuous), ?_, ?_⟩
      · rintro y' ⟨b', hb', hby', hF', hG'⟩
        change _ = F at hF'
        change _ = G at hG'
        obtain ⟨u, hu⟩ : b'.1 ∈ range fun u => (f u).1 := by
          rw [hfr, hG, ← hG']
          exact Convex.mem_minimalFace _ _
        obtain ⟨u', hu'⟩ : y'.1 ∈ range fun u => (g u).1 := by
          rw [hgr, hF, ← hF']
          exact Convex.mem_minimalFace _ _
        have hu := Subtype.ext hu
        have hu' := Subtype.ext hu'
        have : u = u' := K.map_injective e (by rw [hf.map_eq, hg.map_eq, hu, hu', hby'])
        exact ⟨u, by rwa [mem_preimage, hu], this ▸ hu'⟩
      · rintro _ ⟨u, hu, rfl⟩
        exact ⟨f u, hu, by rw [← hf.map_eq, ← hg.map_eq]⟩
    · exact ⟨∅, isClosed_empty, fun y hy => (hne ⟨y, hy⟩).elim, empty_subset _⟩

/-! ### Unions of cells and skeleta -/

variable (K) in
/-- The union of the closed cells of a set of cells. -/
def carrier (T : Set K.Cell) : Set X := ⋃ c ∈ T, K.closedCell c

/-- A point lies in the carrier of a set of cells if and only if it lies in one of
the closed cells. -/
theorem mem_carrier {T : Set K.Cell} {x : X} : x ∈ K.carrier T ↔ ∃ c ∈ T, x ∈ K.closedCell c := by
  simp [carrier]

/-- A subset of a union of closed cells is closed if its preimages under the characteristic maps of
these cells are closed. -/
theorem isClosed_of_subset_carrier {T : Set K.Cell} {A : Set X} (hA : A ⊆ K.carrier T)
    (h : ∀ c ∈ T, IsClosed (K.map c ⁻¹' A)) : IsClosed A := by
  refine K.isClosed_of_preimage _ fun d => ?_
  refine isClosed_of_finite_cover (K.isPolytope d).finite_faces
    (S := fun F => {y | K.map d y ∈ A ∧ Convex.minimalFace (K.polytope d) y.1 = F}) ?_ ?_
  · exact fun y hy => mem_iUnion₂.2
      ⟨_, Convex.isFace_minimalFace (K.isPolytope d) y.2, hy, rfl⟩
  · intro F _
    by_cases hne : {y | K.map d y ∈ A ∧ Convex.minimalFace (K.polytope d) y.1 = F}.Nonempty
    · obtain ⟨y, hy, hF⟩ := hne
      obtain ⟨c, hc, z, hz⟩ := mem_carrier.1 (hA hy)
      obtain ⟨e, f, g, hf, hg, -, hgr, -⟩ := exists_common_face hz
      refine ⟨g '' (f ⁻¹' (K.map c ⁻¹' A)), hg.isClosedEmbedding.isClosedMap _
        ((h c hc).preimage hf.isClosedEmbedding.continuous), ?_, ?_⟩
      · rintro y' ⟨hy', hF'⟩
        obtain ⟨u, hu⟩ : y'.1 ∈ range fun u => (g u).1 := by
          rw [hgr, hF, ← hF']
          exact Convex.mem_minimalFace _ _
        have hu := Subtype.ext hu
        refine ⟨u, ?_, hu⟩
        rwa [mem_preimage, mem_preimage, ← hf.map_eq, hg.map_eq, hu]
      · rintro _ ⟨u, hu, rfl⟩
        rwa [mem_preimage, mem_preimage, ← hf.map_eq, hg.map_eq] at hu
    · exact ⟨∅, isClosed_empty, fun y hy => (hne ⟨y, hy⟩).elim, empty_subset _⟩

/-- The carrier of a set of cells contains its closed cells. -/
theorem closedCell_subset_carrier {T : Set K.Cell} {c : K.Cell} (hc : c ∈ T) :
    K.closedCell c ⊆ K.carrier T :=
  fun _ hx => mem_carrier.2 ⟨c, hc, hx⟩

/-- A union of closed cells is closed. -/
theorem isClosed_carrier (T : Set K.Cell) : IsClosed (K.carrier T) := by
  refine isClosed_of_subset_carrier Subset.rfl fun c hc => ?_
  rw [preimage_eq_univ_iff.2 (closedCell_subset_carrier hc)]
  exact isClosed_univ

variable (K) in
/-- The union of the cells of dimension less than `n`. -/
def skeletonLT (n : ℕ) : Set X := K.carrier {c | K.dim c < n}

/-- The skeletons are closed. -/
theorem isClosed_skeletonLT (n : ℕ) : IsClosed (K.skeletonLT n) := isClosed_carrier _

/-- The polytope of a cell of dimension `n` meets the union of the cells of smaller dimension in its
relative boundary. -/
theorem preimage_skeletonLT {c : K.Cell} {n : ℕ} (hc : K.dim c = n) :
    K.map c ⁻¹' K.skeletonLT n = {y | y.1 ∉ intrinsicInterior ℝ (K.polytope c)} := by
  have hP := K.isPolytope c
  ext y
  have hF := Convex.isFace_minimalFace hP y.2
  constructor
  · intro hy hint
    obtain ⟨d, hd, z, hz⟩ := mem_carrier.1 hy
    obtain ⟨e, f, g, hf, hg, hfr, hgr, -⟩ := exists_common_face hz.symm
    have h1 := (mem_intrinsicInterior_iff hP y.2).1 hint _ hF (Convex.mem_minimalFace _ _)
    have h2 : Convex.affineDim (K.polytope c) = Convex.affineDim (range fun u => (g u).1) := by
      rw [← h1, ← hfr, ← hf.affineDim_eq, hg.affineDim_eq]
    rw [hgr] at h2
    have h3 := Convex.affineDim_mono (Convex.minimalFace_subset_self z.2)
    exact absurd hd (not_lt.2 ((hc.symm.trans h2).le.trans h3))
  · intro hint
    obtain ⟨d, f, hf, hfr, u, -, hu⟩ := exists_isFaceMap_of_mem c y
    refine mem_carrier.2 ⟨d, ?_, u, by rw [hf.map_eq, hu]⟩
    rw [mem_ofPred_eq, dim, hf.affineDim_eq, hfr, ← hc]
    refine Convex.affineDim_lt_of_isFace_ne (hP.convex) hF (Convex.minimalFace_nonempty _ _)
      fun h => hint ?_
    exact (Convex.eq_minimalFace_iff_mem_intrinsicInterior hP (Convex.isFace_self _) y.2).1 h.symm

/-- The points of the skeleton that are added in step `n` are those of the open cells of dimension
`n`. -/
theorem mem_skeletonLT_succ_iff {n : ℕ} {x : X} :
    x ∈ K.skeletonLT (n + 1) ↔ x ∈ K.skeletonLT n ∨ ∃ c, K.dim c = n ∧ x ∈ K.openCell c := by
  constructor
  · intro hx
    obtain ⟨c, hc, y, rfl⟩ := mem_carrier.1 hx
    rcases Nat.lt_succ_iff_lt_or_eq.1 hc with h | h
    · exact Or.inl (mem_carrier.2 ⟨c, h, y, rfl⟩)
    · by_cases hy : y.1 ∈ intrinsicInterior ℝ (K.polytope c)
      · exact Or.inr ⟨c, h, y, hy, rfl⟩
      · exact Or.inl ((preimage_skeletonLT h).ge hy)
  · rintro (hx | ⟨c, hc, y, -, rfl⟩)
    · obtain ⟨c, hc, h⟩ := mem_carrier.1 hx
      exact mem_carrier.2 ⟨c, Nat.lt_succ_of_lt hc, h⟩
    · exact mem_carrier.2 ⟨c, hc.trans_lt n.lt_succ_self, y, rfl⟩

/-- A subset of the union of the cells of dimension at most `n` is closed if and only if its
intersection with the union of the cells of smaller dimension is closed and its preimages in the
polytopes of dimension `n` are closed. -/
theorem isClosed_iff_of_subset_skeletonLT_succ {n : ℕ} {A : Set X}
    (hA : A ⊆ K.skeletonLT (n + 1)) :
    IsClosed A ↔ IsClosed (A ∩ K.skeletonLT n) ∧ ∀ c, K.dim c = n → IsClosed (K.map c ⁻¹' A) := by
  refine ⟨fun h => ⟨h.inter (isClosed_skeletonLT n), fun c _ => h.preimage (K.map c).continuous⟩,
    fun h => isClosed_of_subset_carrier hA fun c hc => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc | hc
  · convert h.1.preimage (K.map c).continuous using 1
    ext y
    have : K.map c y ∈ K.skeletonLT n := mem_carrier.2 ⟨c, hc, y, rfl⟩
    simp [this]
  · exact h.2 c hc

/-- A set is closed if and only if its intersections with the skeleta are closed. -/
theorem isClosed_iff_skeletonLT {A : Set X} :
    IsClosed A ↔ ∀ n, IsClosed (A ∩ K.skeletonLT n) := by
  refine ⟨fun h n => h.inter (isClosed_skeletonLT n), fun h => K.isClosed_of_preimage _ fun c => ?_⟩
  convert (h (K.dim c + 1)).preimage (K.map c).continuous using 1
  ext y
  have : K.map c y ∈ K.skeletonLT (K.dim c + 1) := mem_carrier.2 ⟨c, Nat.lt_succ_self _, y, rfl⟩
  simp [this]

variable (K) in
/-- The complex is the union of its skeletons. -/
theorem iUnion_skeletonLT : ⋃ n, K.skeletonLT n = univ := by
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨c, ⟨y, -, rfl⟩, -⟩ := K.existsUnique_cell x
  exact mem_iUnion.2 ⟨K.dim c + 1, mem_carrier.2 ⟨c, Nat.lt_succ_self _, y, rfl⟩⟩

/-- Every set of vertices is closed: the union of the cells of dimension `0` is discrete. -/
theorem isClosed_of_subset_skeletonLT_one {A : Set X} (hA : A ⊆ K.skeletonLT 1) : IsClosed A := by
  refine isClosed_of_subset_carrier hA fun c hc => ?_
  have h0 : vectorSpan ℝ (K.polytope c) = ⊥ := Submodule.finrank_eq_zero.1 (Nat.lt_one_iff.1 hc)
  have : Subsingleton (K.polytope c) :=
    ((vectorSpan_eq_bot_iff_subsingleton ℝ).1 h0).coe_sort
  exact (Set.Subsingleton.finite subsingleton_of_subsingleton).isClosed

/-! ### Subcomplexes -/

variable (K) in
/-- A set of cells that contains every cell which lies in one of its members gives a polyhedral
complex on the union of its cells. -/
def restrict (T : Set K.Cell)
    (hT : ∀ c ∈ T, ∀ d, K.closedCell d ⊆ K.closedCell c → d ∈ T) :
    PolyhedralComplex.{u, v} (K.carrier T) where
  Cell := T
  ambientDim c := K.ambientDim c.1
  polytope c := K.polytope c.1
  isPolytope c := K.isPolytope c.1
  nonempty c := K.nonempty c.1
  map c := ⟨fun y => ⟨K.map c.1 y, mem_carrier.2 ⟨c.1, c.2, y, rfl⟩⟩,
    (K.map c.1).continuous.subtype_mk _⟩
  map_injective c _ _ h := K.map_injective c.1 (congrArg Subtype.val h)
  exists_face c F hF hne := by
    obtain ⟨d, h, h1, h2, h3⟩ := K.exists_face c.1 F hF hne
    refine ⟨⟨d, hT c.1 c.2 d ?_⟩, h, h1, h2, fun y hy => Subtype.ext (h3 y hy)⟩
    rintro _ ⟨y, rfl⟩
    exact ⟨_, (h3 y (hF.subset (h y).2)).symm⟩
  existsUnique_cell x := by
    obtain ⟨c, ⟨y, hy, hyx⟩, huniq⟩ := K.existsUnique_cell x.1
    have hc : c ∈ T := by
      obtain ⟨d, hd, z, hz⟩ := mem_carrier.1 x.2
      obtain ⟨e, f, g, hf, hg, -, -, u, hu, -, hgu⟩ := exists_common_face (hyx.trans hz.symm)
      obtain rfl := huniq e ⟨u, hu, by rw [hg.map_eq, hgu, hz]⟩
      refine hT d hd e ?_
      rintro _ ⟨w, rfl⟩
      exact ⟨g w, (hg.map_eq w).symm⟩
    refine ⟨⟨c, hc⟩, ⟨y, hy, Subtype.ext hyx⟩, ?_⟩
    rintro ⟨d, hd⟩ ⟨z, hz, hzx⟩
    exact Subtype.ext (huniq d ⟨z, hz, congrArg Subtype.val hzx⟩)
  isClosed_of_preimage A hA := by
    have h : IsClosed (Subtype.val '' A) := by
      refine isClosed_of_subset_carrier (T := T) (by simp) fun c hc => ?_
      convert hA ⟨c, hc⟩ using 1
      ext y
      constructor
      · rintro ⟨a, ha, hay⟩
        have h' : (⟨K.map c y, mem_carrier.2 ⟨c, hc, y, rfl⟩⟩ : K.carrier T) = a :=
          Subtype.ext hay.symm
        rw [← h'] at ha
        exact ha
      · exact fun hy => ⟨_, hy, rfl⟩
    rw [← preimage_image_eq A Subtype.val_injective]
    exact h.preimage continuous_subtype_val

variable (K) in
/-- The set of vertices of a cell: the images of the extreme points of its polytope. -/
def vertexSet (c : K.Cell) : Set X :=
  K.map c '' {y | y.1 ∈ (K.polytope c).extremePoints ℝ}

/-- A cell that lies in another one has its vertices among those of the other one. -/
theorem vertexSet_mono {c d : K.Cell} (h : K.closedCell d ⊆ K.closedCell c) :
    K.vertexSet d ⊆ K.vertexSet c := by
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨y, hy⟩ := h ⟨v, rfl⟩
  obtain ⟨e, f, g, hf, hg, hfr, hgr, -⟩ := exists_common_face hy
  refine ⟨y, ?_, hy⟩
  rw [mem_ofPred_eq, ← Convex.affineDim_minimalFace_eq_zero_iff (K.isPolytope c) y.2, ← hfr,
    ← hf.affineDim_eq, hg.affineDim_eq, hgr,
    Convex.affineDim_minimalFace_eq_zero_iff (K.isPolytope d) v.2]
  exact hv

variable (K) in
/-- The cells whose vertices all lie in `S`. -/
def inducedCells (S : Set X) : Set K.Cell := {c | K.vertexSet c ⊆ S}

variable (K) in
/-- The **induced subcomplex** on a set `S` of vertices: the cells whose vertices all lie in `S`. -/
def induced (S : Set X) : PolyhedralComplex.{u, v} (K.carrier (K.inducedCells S)) :=
  K.restrict (K.inducedCells S) fun _ hc _ hd => (vertexSet_mono hd).trans hc

end PolyhedralComplex

/-- A geometric polyhedral complex in `ℝ^N` is a polyhedral complex. -/
def GeometricPolyhedralComplex.toPolyhedralComplex {N : ℕ}
    (Γ : GeometricPolyhedralComplex (EuclideanSpace ℝ (Fin N))) : PolyhedralComplex Γ.Space where
  Cell := Γ.cells
  ambientDim _ := N
  polytope P := P.1
  isPolytope P := Γ.isPolytope P.2
  nonempty P := Γ.nonempty P.2
  map P := ⟨CellUnion.incl P, CellUnion.continuous_incl P⟩
  map_injective P := CellUnion.incl_injective P
  exists_face P F hF hne := by
    refine ⟨⟨F, Γ.mem_of_isFace P.2 hF hne⟩, Homeomorph.refl _, fun G hG => ?_, rfl,
      fun _ _ => rfl⟩
    have h : (fun y : F => y.1) '' (Subtype.val ⁻¹' G) = G := by
      rw [Subtype.image_preimage_coe, inter_eq_right.2 hG]
    change _ ↔ Convex.IsFace P.1 ((fun y : F => y.1) '' (Subtype.val ⁻¹' G))
    rw [h]
    exact ⟨fun h' => Convex.IsFace.trans (Γ.isPolytope P.2) hF h',
      fun h' => IsExposed.mono h' hF.subset hG⟩
  existsUnique_cell x := by
    obtain ⟨x, P, hP, hx⟩ := x
    have hPp := Γ.isPolytope hP
    refine ⟨⟨_, Γ.mem_of_isFace hP (Convex.isFace_minimalFace hPp hx)
      (Convex.minimalFace_nonempty _ _)⟩, ⟨⟨x, Convex.mem_minimalFace _ _⟩,
        Convex.mem_intrinsicInterior_minimalFace hPp hx, rfl⟩, ?_⟩
    have key : ∀ Q ∈ Γ.cells, ∀ R ∈ Γ.cells, x ∈ intrinsicInterior ℝ Q →
        x ∈ intrinsicInterior ℝ R → Q ⊆ R := by
      intro Q hQ R hR hxQ hxR
      have h1 := intrinsicInterior_subset hxQ
      have h2 := intrinsicInterior_subset hxR
      exact inter_eq_left.1 ((mem_intrinsicInterior_iff (Γ.isPolytope hQ) h1).1 hxQ _
        (Γ.isFace_inter hQ hR) ⟨h1, h2⟩)
    rintro ⟨Q, hQ⟩ ⟨y, hy, hyx⟩
    have hyx' : y.1 = x := congrArg (fun z : ↥(⋃₀ Γ.cells) => z.1) hyx
    have hxQ : x ∈ intrinsicInterior ℝ Q := hyx' ▸ hy
    have hF := Γ.mem_of_isFace hP (Convex.isFace_minimalFace hPp hx)
      (Convex.minimalFace_nonempty _ _)
    have hxF := Convex.mem_intrinsicInterior_minimalFace hPp hx
    exact Subtype.ext ((key _ hQ _ hF hxQ hxF).antisymm (key _ hF _ hQ hxF hxQ))
  isClosed_of_preimage _ hA := CellUnion.isClosed_iff.2 hA

/-! ### Simplices, cubes and products of simplices -/

section Shapes

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A set is a geometric simplex if it is the convex hull of finitely many, but at least one,
affinely independent points. -/
def IsGeometricSimplex (P : Set E) : Prop :=
  ∃ (n : ℕ) (p : Fin (n + 1) → E), AffineIndependent ℝ p ∧ convexHull ℝ (range p) = P

/-- A set is a geometric cube if it is the image of a cube `[0, 1]^n` under an injective affine
map. -/
def IsGeometricCube (P : Set E) : Prop :=
  ∃ (n : ℕ) (f : (Fin n → ℝ) →ᵃ[ℝ] E), Function.Injective f ∧ f '' Icc 0 1 = P

/-- The product of the standard simplices with vertex sets `Fin (n i + 1)`. -/
def simplexProduct {k : ℕ} (n : Fin k → ℕ) : Set (∀ i, Fin (n i + 1) → ℝ) :=
  {x | ∀ i, (∀ j, 0 ≤ x i j) ∧ ∑ j, x i j = 1}

/-- A set is a product of simplices if it is the image of a product of finitely many standard
simplices under an affine map that is injective on the product. -/
def IsProductOfSimplices (P : Set E) : Prop :=
  ∃ (k : ℕ) (n : Fin k → ℕ) (f : (∀ i, Fin (n i + 1) → ℝ) →ᵃ[ℝ] E),
    InjOn f (simplexProduct n) ∧ f '' simplexProduct n = P

/-- A cube is a product of intervals, hence of simplices. -/
theorem IsGeometricCube.isProductOfSimplices {P : Set E} (h : IsGeometricCube P) :
    IsProductOfSimplices P := by
  obtain ⟨n, f, hf, rfl⟩ := h
  let g : (∀ _ : Fin n, Fin 2 → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    LinearMap.pi fun i => (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).comp
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin 2 → ℝ) i)
  have hg : ∀ x i, g x i = x i 1 := fun _ _ => rfl
  refine ⟨n, fun _ => 1, f.comp g.toAffineMap, fun x hx y hy hxy => ?_, ?_⟩
  · have h1 : ∀ i, x i 1 = y i 1 := fun i => congrFun (hf hxy) i
    funext i j
    have hx' := (hx i).2
    have hy' := (hy i).2
    rw [Fin.sum_univ_two] at hx' hy'
    fin_cases j
    · change x i 0 = y i 0
      linarith [h1 i]
    · exact h1 i
  · rw [AffineMap.coe_comp, image_comp]
    congr 1
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨fun i => (hx i).1 1, fun i => ?_⟩
      have hx' := (hx i).2
      rw [Fin.sum_univ_two] at hx'
      change x i 1 ≤ 1
      linarith [(hx i).1 0]
    · intro hz
      refine ⟨fun i => ![1 - z i, z i], fun i => ⟨fun j => ?_, by simp⟩, rfl⟩
      fin_cases j
      exacts [sub_nonneg.2 (hz.2 i), hz.1 i]

/-- A simplex is a product of simplices with one factor. -/
theorem IsGeometricSimplex.isProductOfSimplices {P : Set E} (h : IsGeometricSimplex P) :
    IsProductOfSimplices P := by
  obtain ⟨n, p, hp, rfl⟩ := h
  let L : (Fin (n + 1) → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ p
  have hL : ∀ x, L x = ∑ j, x j • p j := fun x => Fintype.linearCombination_apply ℝ p x
  let g : (∀ _ : Fin 1, Fin (n + 1) → ℝ) →ₗ[ℝ] E :=
    L.comp (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => Fin (n + 1) → ℝ) 0)
  have hg : ∀ x, g x = L (x 0) := fun _ => rfl
  refine ⟨1, fun _ => n, g.toAffineMap, fun x hx y hy hxy => ?_, ?_⟩
  · have h1 : ∑ j, x 0 j • p j = ∑ j, y 0 j • p j := by
      rw [← hL, ← hL, ← hg, ← hg]
      exact hxy
    have h2 := affineIndependent_iff.1 hp Finset.univ (fun j => x 0 j - y 0 j)
      (by rw [Finset.sum_sub_distrib, (hx 0).2, (hy 0).2, sub_self])
      (by simp only [sub_smul, Finset.sum_sub_distrib, h1, sub_self])
    funext i j
    rw [Subsingleton.elim i 0]
    exact sub_eq_zero.1 (h2 j (Finset.mem_univ j))
  · have hr : range p = L '' ((fun j => Pi.single j (1 : ℝ)) '' univ) := by
      rw [image_univ, ← range_comp]
      congr 1
      funext j
      simp [hL, Pi.single_apply]
    rw [hr, ← L.image_convexHull]
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x 0, TauCeti.mem_convexHull_pi_single_iff.2 ⟨(hx 0).1, (hx 0).2, by simp⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have hx' := TauCeti.mem_convexHull_pi_single_iff.1 hx
      exact ⟨fun _ => x, fun _ => ⟨hx'.1, hx'.2.1⟩, rfl⟩

end Shapes

/-! ### Geometric simplicial complexes -/

section Simplicial

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The finite affinely independent sets are determined by their convex hulls. -/
theorem eq_of_convexHull_eq {A B : Finset E} (hA : AffineIndependent ℝ ((↑) : A → E))
    (hB : AffineIndependent ℝ ((↑) : B → E))
    (h : convexHull ℝ (A : Set E) = convexHull ℝ (B : Set E)) : A = B := by
  have key : ∀ C : Finset E, AffineIndependent ℝ ((↑) : C → E) →
      (convexHull ℝ (C : Set E)).extremePoints ℝ = C := by
    intro C hC
    refine extremePoints_convexHull_subset.antisymm fun x hx => ?_
    have hx' : x ∈ C := hx
    refine mem_extremePoints_iff_left.2 ⟨subset_convexHull ℝ _ hx, fun y hy z hz hxyz => ?_⟩
    obtain ⟨u, hu0, hu1, huy⟩ := Finset.mem_convexHull'.1 hy
    obtain ⟨v, hv0, hv1, hvz⟩ := Finset.mem_convexHull'.1 hz
    obtain ⟨a, b, ha, hb, hab, habx⟩ := hxyz
    classical
    have hw := affineIndependent_iff.1 hC Finset.univ
      (fun c => a * u c + b * v c - if (c : E) = x then 1 else 0) ?_ ?_
    · have hu : ∀ c ∈ C, c ≠ x → u c = 0 := fun c hc hcx => by
        have h := hw ⟨c, hc⟩ (Finset.mem_univ _)
        rw [ite_eq_right hcx, sub_zero] at h
        have h1 := mul_nonneg ha.le (hu0 c hc)
        have h2 := mul_nonneg hb.le (hv0 c hc)
        exact (mul_eq_zero.1 (by linarith : a * u c = 0)).resolve_left ha.ne'
      rw [Finset.sum_eq_single x (fun c hc hcx => hu c hc hcx) fun h => (h hx').elim] at hu1
      rw [Finset.sum_eq_single x (fun c hc hcx => by rw [hu c hc hcx, zero_smul])
        fun h => (h hx').elim, hu1, one_smul] at huy
      exact huy.symm
    · rw [Finset.sum_coe_sort C fun c => a * u c + b * v c - if c = x then 1 else 0]
      simp [Finset.sum_add_distrib, ← Finset.mul_sum, hu1, hv1, hab, hx']
    · rw [Finset.sum_coe_sort C fun c => (a * u c + b * v c - if c = x then 1 else 0) • c]
      simp only [sub_smul, add_smul, mul_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.smul_sum, huy, hvz, habx, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
        hx', ite_true, sub_self]
  exact Finset.coe_injective (by rw [← key A hA, ← key B hB, h])

/-- A geometric simplex is the convex hull of a nonempty finite affinely independent set. -/
theorem isGeometricSimplex_iff {P : Set E} : IsGeometricSimplex P ↔
    ∃ A : Finset E, A.Nonempty ∧ AffineIndependent ℝ ((↑) : A → E) ∧
      convexHull ℝ (A : Set E) = P := by
  classical
  constructor
  · rintro ⟨n, p, hp, rfl⟩
    refine ⟨Finset.univ.image p, Finset.univ_nonempty.image p, ?_, by simp⟩
    have h := hp.range
    rwa [← image_univ, ← Finset.coe_univ, ← Finset.coe_image] at h
  · rintro ⟨A, hA, hind, rfl⟩
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hA.card_ne_zero
    let e : Fin (n + 1) ≃ A := (Finset.equivFinOfCardEq hn).symm
    refine ⟨n, fun i => (e i : E), hind.comp_embedding e.toEmbedding, ?_⟩
    congr 1
    rw [show (fun i => (e i : E)) = Subtype.val ∘ e from rfl, e.surjective.range_comp]
    simp

/-- `IsSubsimplex τ σ`: the set `σ` is the convex hull of a finite affinely independent set, and
`τ` is the convex hull of a subset of it. The empty set is allowed. -/
def IsSubsimplex (τ σ : Set E) : Prop :=
  ∃ A : Finset E, AffineIndependent ℝ ((↑) : A → E) ∧ convexHull ℝ (A : Set E) = σ ∧
    ∃ B ⊆ A, convexHull ℝ (B : Set E) = τ

/-- The simplices of a geometric simplicial complex, as subsets of the ambient space. -/
def simplices (K : Geometry.SimplicialComplex ℝ E) : Set (Set E) :=
  {σ | ∃ s ∈ K.faces, convexHull ℝ (s : Set E) = σ}

/-- The union of the simplices is the space of the simplicial complex. -/
theorem sUnion_simplices (K : Geometry.SimplicialComplex ℝ E) : ⋃₀ simplices K = K.space := by
  ext x
  simp [simplices, Geometry.SimplicialComplex.mem_space_iff]

/-- The simplices of a subcomplex are simplices of the complex. -/
theorem simplices_mono {K L : Geometry.SimplicialComplex ℝ E} (h : L ≤ K) :
    simplices L ⊆ simplices K := fun _ ⟨s, hs, hσ⟩ => ⟨s, h hs, hσ⟩

end Simplicial

/-- The union of the simplices of a subcomplex is a closed subspace of the union of the simplices,
in the weak topology. -/
theorem isClosedEmbedding_inclusion_simplices {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K L : Geometry.SimplicialComplex ℝ E} (h : L ≤ K) :
    IsClosedEmbedding (CellUnion.inclusion (simplices_mono h)) := by
  refine CellUnion.isClosedEmbedding_inclusion _ ?_ ?_
  · rintro _ ⟨s, -, rfl⟩
    exact s.finite_toSet.isClosed_convexHull ℝ
  · rintro _ ⟨s, hs, rfl⟩
    refine ⟨(fun t : Finset E => convexHull ℝ (t : Set E)) '' {t | t ⊆ s ∧ t ∈ L.faces}, ?_, ?_, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨t, ht.2, rfl⟩
    · exact (s.powerset.finite_toSet.subset fun t ht => by simpa using ht.1).image _
    · classical
      rintro x ⟨⟨_, ⟨t, ht, rfl⟩, hxt⟩, hxs⟩
      have hx : x ∈ convexHull ℝ ((t ∩ s : Finset E) : Set E) := by
        rw [Finset.coe_inter, ← K.convexHull_inter_convexHull (h ht) hs]
        exact ⟨hxt, hxs⟩
      refine ⟨_, ⟨t ∩ s, ⟨Finset.inter_subset_right, L.down_closed ht Finset.inter_subset_left ?_⟩,
        rfl⟩, hx⟩
      exact Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨x, hx⟩)

/-- A **cubical complex**: a polyhedral complex whose cells are cubes. -/
def PolyhedralComplex.IsCubical {X : Type u} [TopologicalSpace X] (K : PolyhedralComplex.{u, v} X) :
    Prop := ∀ c, IsGeometricCube (K.polytope c)

/-- A **prodsimplicial complex**: a polyhedral complex whose cells are products of simplices. -/
def PolyhedralComplex.IsProdsimplicial {X : Type u} [TopologicalSpace X]
    (K : PolyhedralComplex.{u, v} X) : Prop := ∀ c, IsProductOfSimplices (K.polytope c)

end TopComb
