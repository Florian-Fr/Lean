import RandomThresholds.TopologyFlagMod2Code
import RandomThresholds.LocalGlobalFlagClosedAtlas
import RandomThresholds.FlagLowerAssembly
import RandomThresholds.LocalGlobalRelativeAtlas

/-! A root tag consists of the genuine original singleton vertices.
Every root vertex belongs to the actual support of every mod-two
filling, hence to its chosen original-lift test label range. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace RandomThresholds
open Finset TriComplex AbstractSimplicialComplex PlanarEnumeration
open scoped Classical
noncomputable section

namespace TriComplex
variable {V E F : Type} [Fintype V] [Fintype E] [Fintype F]
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable (X : TriComplex V E F)

theorem actualCycle_boundary_dart_nonzero {m : ℕ} (C : X.ActualCycle m) (i : Fin m) :
    X.mod2WordChain (List.ofFn C.darts) (C.darts i).1≠0 := by
  have hn : ((List.ofFn C.darts).map Prod.fst).Nodup := by
    rw [List.map_ofFn]
    exact List.nodup_ofFn.mpr C.edges_injective
  rw [X.mod2WordChain_apply_nonzero_iff hn]
  exact List.mem_map.mpr ⟨C.darts i,List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩

theorem actualCycle_vertex_in_mod2_support {m : ℕ} (C : X.ActualCycle m)
    (x : F→ZMod 2) (hx : X.boundary2 x=X.mod2WordChain (List.ofFn C.darts)) (i : Fin m) :
    C.vertices i∈X.supportLabels {f | x f≠0} := by
  let e := (C.darts i).1
  have hz : X.boundary2 x e≠0 := by rw [hx]; exact X.actualCycle_boundary_dart_nonzero C i
  have hs : ∃ f : F,x f≠0 ∧ X.incident e f := by
    by_contra hn
    apply hz
    change (∑ f : F,x f • X.faceChain f) e=0
    rw [Finset.sum_apply]
    apply sum_eq_zero
    intro f _
    by_cases hf : x f=0
    · simp [hf]
    · have hi : ¬X.incident e f := fun h=>hn ⟨f,hf,h⟩
      simp only [Pi.smul_apply,(X.faceChain_apply_eq_zero_iff f e).mpr hi,smul_zero]
  obtain ⟨f,hf,j,hj⟩ := hs
  apply (X.supportLabels_mem_iff _ _).mpr
  refine ⟨⟨e,f,hf,j,hj⟩,(C.darts i).2,?_⟩
  exact C.starts i
end TriComplex

variable {n : ℕ} (G : SimpleGraph (Fin n)) (P : MergePartition (Fin n))
noncomputable local instance : Fintype (OriginalEdge (FlagQK G P)) := Fintype.ofFinite _
noncomputable local instance : Fintype (FlagQFace G P) := Fintype.ofFinite _
variable (C : FlagSquareData G.cliqueComplex)
variable (hi : Function.Injective (P.classLabel ∘ C.vertices))

/-- An original root vertex outside exceptional classes is present
literally in the original lift of the filling support, not merely
as a quotient class label. -/
theorem flag_root_vertex_in_original_tests
    (x : FlagQFace G P→ZMod 2)
    (hx : (FlagQX G P).boundary2 x=(FlagQX G P).mod2WordChain
      (List.ofFn ((C.project _ P.classLabel hi).cycle _).darts))
    (hD : ∀ i, C.vertices i∉partitionExceptionalLabels P) (i : Fin 4) :
    C.vertices i∈flagTestLabels G P (mod2FillSupport x) := by
  let A := (C.project _ P.classLabel hi).cycle _
  have h := (FlagQX G P).actualCycle_vertex_in_mod2_support A x hx i
  have hs : (↑(mod2FillSupport x):Set (FlagQFace G P))={f | x f≠0} := by
    ext f
    simp [mod2FillSupport]
  rw [← hs,← flagTestLabels_projected G P (mod2FillSupport x)] at h
  change P.classLabel (C.vertices i)∈(flagTestLabels G P (mod2FillSupport x)).image P.classLabel at h
  obtain ⟨v,hv,hcls⟩ := mem_image.mp h
  have hb := (P.classLabel_eq_iff v (C.vertices i)).mp hcls
  have hsingleton := P.block_singleton_of_nonexceptional (hD i)
  have hmem := P.mem_block v
  rw [hb,hsingleton] at hmem
  exact (mem_singleton.mp hmem) ▸ hv

theorem flag_root_test_label_range_contains (S : Finset (Fin n))
    (hS : S.card=4) (hC : ∀ i,C.vertices i∈S)
    (x : FlagQFace G P→ZMod 2)
    (hx : (FlagQX G P).boundary2 x=(FlagQX G P).mod2WordChain
      (List.ofFn ((C.project _ P.classLabel hi).cycle _).darts))
    (hD : Disjoint S (partitionExceptionalLabels P)) :
    S⊆flagTestLabels G P (mod2FillSupport x) := by
  have hsub : univ.image C.vertices⊆S := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact hC i
  have hcard : (univ.image C.vertices).card=4 := by
    rw [card_image_of_injective _ C.injective,card_univ,Fintype.card_fin]
  have he := eq_of_subset_of_card_le hsub (by rw [hcard,hS])
  rw [← he]
  intro v hv
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  exact flag_root_vertex_in_original_tests G P C hi x hx
    (fun i=> fun hn=>Finset.disjoint_left.mp hD (hC i) hn) i

/-- Exact tag positions for an arbitrary supplied atlas label list.
For the root choose its four original vertices themselves. -/
theorem exists_rootAtlasTag_of_subset {n W b : ℕ} (l : Fin W→Fin n)
    (v : Fin b→Fin n) (h : ∀ i,v i∈univ.image l) :
    ∃ tag : Fin b→Fin W, l ∘ tag=v ∧ rootAtlasTag tag l=univ.image v := by
  have hh (i : Fin b) : ∃ j : Fin W,l j=v i := by
    obtain ⟨j,_,hj⟩ := mem_image.mp (h i)
    exact ⟨j,hj⟩
  choose tag ht using hh
  have he : l ∘ tag=v := funext ht
  exact ⟨tag,he,by rw [rootAtlasTag,he]⟩

#print axioms TriComplex.actualCycle_vertex_in_mod2_support
#print axioms flag_root_test_label_range_contains
#print axioms exists_rootAtlasTag_of_subset
end
end RandomThresholds
