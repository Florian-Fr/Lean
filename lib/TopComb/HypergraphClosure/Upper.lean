module

public import TopComb.Persistence.GeometricComplexes

/-!
# Upper closure of a finite multihypergraph

Definitions 4 and 6 and Proposition 9 of arXiv:2409.18310v2.
Edge labels are independent of their incident sets, so parallel edges
and empty edges are allowed. Faces are nonempty, and the ambient set
can contain isolated vertices.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.Persistence
open scoped Classical

namespace TopComb.HypergraphClosure

/-- A finite multihypergraph in Definition 4. -/
structure MHyp where
  /-- Ambient vertex set. -/
  V : Type
  /-- Hyperedge labels. -/
  E : Type
  /-- Vertices incident with each edge. -/
  inc : E → Set V
  [finiteV : Finite V]
  [finiteE : Finite E]

attribute [instance] MHyp.finiteV MHyp.finiteE

/-- A morphism takes each edge onto the vertices of its assigned edge. -/
structure MHyp.Arrow (H K : MHyp) where
  /-- Map on vertices. -/
  vertex : H.V → K.V
  /-- Map on edge labels. -/
  edge : H.E → K.E
  comm (e : H.E) : vertex '' H.inc e = K.inc (edge e)

/-- Componentwise composition as in Definition 4. -/
instance : Category MHyp where
  Hom := MHyp.Arrow
  id H := ⟨id,id,fun _ => Set.image_id _⟩
  comp f g := ⟨g.vertex ∘ f.vertex, g.edge ∘ f.edge, fun e => by
    exact (Set.image_image (f := f.vertex) (g := g.vertex) _).symm.trans
      ((congrArg (Set.image g.vertex) (f.comm e)).trans (g.comm _))⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Finite simplicial complexes with a specified ground set. -/
structure Simp where
  /-- Ambient set. -/
  V : Type
  /-- Nonempty faces, closed under nonempty subsets. -/
  faces : PreAbstractSimplicialComplex V
  [finiteV : Finite V]

attribute [instance] Simp.finiteV

/-- Maps on ground sets taking faces to faces. -/
instance : Category Simp where
  Hom K L := {f : K.V → L.V // ∀ σ ∈ K.faces, σ.image f ∈ L.faces}
  id K := ⟨id,fun _ h => by simpa using h⟩
  comp f g := ⟨g.val ∘ f.val, fun σ h => by
    rw [← Finset.image_image]
    exact g.property _ (f.property σ h)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

namespace MHyp

/-- Transpose of the incidence relation. -/
def dual (H : MHyp) : MHyp := ⟨H.E,H.V,fun x => {e | x ∈ H.inc e}⟩

theorem dual_dual (H : MHyp) : H.dual.dual = H := rfl

/-- Dissimilarity zero exactly at the incidences. -/
def weight (H : MHyp) (v : H.V) (e : H.E) : ℝ := if v ∈ H.inc e then 0 else 1

/-- The upper closure in Section 2.2.2. -/
def upper (H : MHyp) : Simp := ⟨H.V,dowkerComplex H.weight 0⟩

theorem mem_upper {H : MHyp} {σ : Finset H.V} :
    σ ∈ H.upper.faces ↔ σ.Nonempty ∧ ∃ e, ∀ v ∈ σ, v ∈ H.inc e := by
  change σ ∈ dowkerComplex H.weight 0 ↔ _
  have he (x : H.V) (e : H.E) : H.weight x e ≤ 0 ↔ x ∈ H.inc e := by
    by_cases h : x ∈ H.inc e <;> simp [weight,h]
  simp only [mem_dowkerComplex,he]

/-- Nerve with the edge labels as its ambient set. -/
def nerve (H : MHyp) : Simp where
  V := H.E
  faces :=
    { faces := {σ | σ.Nonempty ∧ (⋂ e ∈ σ, H.inc e).Nonempty}
      isRelLowerSet_faces := by
        rintro σ ⟨hn,x,hx⟩
        refine ⟨hn, fun τ ht ht' => ⟨ht',x,?_⟩⟩
        exact Set.mem_iInter₂.mpr fun e he => Set.mem_iInter₂.mp hx e (ht he) }

/-- The nerve and the upper closure of the dual have the same labeled faces. -/
theorem nerve_eq (H : MHyp) : H.nerve = H.dual.upper := by
  have he : H.nerve.faces = H.dual.upper.faces := by
    apply PreAbstractSimplicialComplex.ext
    ext σ
    change (σ.Nonempty ∧ (⋂ e ∈ σ, H.inc e).Nonempty) ↔ σ ∈ H.dual.upper.faces
    exact (and_congr_right fun _ => exists_congr fun _ => Set.mem_iInter₂).trans
      (mem_upper (H := H.dual) (σ := σ)).symm
  change Simp.mk H.E H.nerve.faces = Simp.mk H.E H.dual.upper.faces
  exact congrArg (fun K => Simp.mk H.E K) he

theorem map_upper {H K : MHyp} (f : H.Arrow K) (σ : Finset H.V) (hs : σ ∈ H.upper.faces) :
    σ.image f.vertex ∈ K.upper.faces := by
  obtain ⟨hn,e,he⟩ := mem_upper.mp hs
  refine mem_upper.mpr ⟨hn.image _,f.edge e,?_⟩
  intro y hy
  rw [← f.comm e]
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  exact Set.mem_image_of_mem _ (he x hx)

end MHyp

/-- **Proposition 9.** Upper closure is a functor. -/
def upperClosure : MHyp ⥤ Simp where
  obj H := H.upper
  map f := ⟨MHyp.Arrow.vertex f, MHyp.map_upper f⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end TopComb.HypergraphClosure
