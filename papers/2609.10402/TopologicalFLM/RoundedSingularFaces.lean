module

public import TopologicalFLM.SheetRounding
public import TopologicalFLM.TupleDifferential

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.Sheets.Rounding
open TopComb

open Set Topology Height Height.DoubleCover CategoryTheory TauCeti Convexity
open scoped Simplicial
variable {V : Type} [LinearOrder V] {K : AbstractSimplicialComplex V} (t : Involution K)

abbrev small := (TopCat.of (QuotientSpace t)).smallSingularSubcomplex (chart t)

def vertices {n : ℕ} (a : (Sing K.Realization) _⦋n⦌) : List V :=
  List.ofFn fun i => rounded t (vertexAt a i)

theorem vertices_length {n : ℕ} (a : (Sing K.Realization) _⦋n⦌) : (vertices t a).length = n+1 :=
  List.length_ofFn

theorem vertices_face {n : ℕ} (a : (Sing K.Realization) _⦋n+1⦌) (i : Fin (n+2)) :
    vertices t ((Sing K.Realization).δ i a) = (vertices t a).eraseIdx i.val := by
  rw [vertices,vertices,Tuples.erase_ofFn]
  apply congrArg List.ofFn
  funext j
  exact congrArg (rounded t) (vertexAt_face a (SimplexCategory.δ i) j)

theorem vertices_lifts {n : ℕ} (a b : (Sing K.Realization) _⦋n⦌)
    (e : (singMap (OrbitCover.projection t.map)).app _ a = (singMap (OrbitCover.projection t.map)).app _ b) :
    vertices t a = vertices t b ∨ vertices t a = (vertices t b).map t.s := by
  let := OrbitCover.signs t.map t.map_involutive
  let := t.principal_cover.toContinuousConstSMul
  obtain ⟨g,hg⟩ := (IsQuotientCoveringMap.toSSet_map_app_eq_iff
    (p := TopCat.ofHom (OrbitCover.projection t.map)) t.principal_cover a b).1 e
  rw [←hg]
  rcases Int.units_eq_one_or g with rfl | rfl
  · exact Or.inl (congrArg (vertices t) (one_smul ℤˣ b))
  · right
    rw [vertices,vertices,List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    exact rounded_flip t (vertexAt b i)

/-- Every small singular simplex has a lift whose rounded vertices lie in a single face. -/
theorem carried_lift [Finite V] {n : ℕ} (σ : (small t : SSet) _⦋n⦌) :
    ∃ a : (Sing K.Realization) _⦋n⦌, (singMap (OrbitCover.projection t.map)).app _ a = σ.val ∧
      (vertices t a).toFinset ∈ K := by
  let X := TopCat.of (QuotientSpace t)
  obtain ⟨x,hx⟩ := (TopCat.mem_smallSingularSubcomplex_iff X (chart t) σ.val).1 σ.property
  let f := X.toSSetObjEquiv _ σ.val
  let e : region t x ≃ₜ chart t x := (embedding t x).toIsEmbedding.toHomeomorph
  let f' : C(_,chart t x) := ⟨fun z => ⟨f z,hx (mem_range_self z)⟩,f.continuous.subtype_mk _⟩
  let g : C(_,K.Realization) := ⟨fun z => (e.symm (f' z)).val,
    continuous_subtype_val.comp (e.symm.continuous.comp f'.continuous)⟩
  let a := ((TopCat.of K.Realization).toSSetObjEquiv _).symm g
  refine ⟨a,?_,?_⟩
  · apply (X.toSSetObjEquiv _).injective
    apply ContinuousMap.ext
    intro z
    rw [TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app,ContinuousMap.comp_apply]
    change OrbitCover.projection t.map ((TopCat.of K.Realization).toSSetObjEquiv _ a z) = f z
    rw [show (TopCat.of K.Realization).toSSetObjEquiv _ a = g from Equiv.apply_symm_apply _ _]
    exact congrArg Subtype.val (e.apply_symm_apply (f' z))
  · have sub : (vertices t a).toFinset ⊆ x.val.support := by
      intro v hv
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hv)
      apply rounded_mem t (x := x)
      change (TopCat.of K.Realization).toSSetObjEquiv _ a (StdSimplex.single i) ∈ _
      rw [show (TopCat.of K.Realization).toSSetObjEquiv _ a = g from Equiv.apply_symm_apply _ _]
      exact (e.symm (f' (StdSimplex.single i))).property
    apply K.isRelLowerSet_faces.mem_of_le (K.support_mem x) sub
    exact ⟨rounded t (vertexAt a 0),List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨0,rfl⟩)⟩

end TopologicalFLM.Algorithms.Sheets.Rounding
