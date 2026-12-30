module

public import TopComb.SurfaceRadon.BundleSelection

@[expose] public section

/-!
# Almost embeddings of dense bipartite graphs from Radon-free sets

Let `cl` be a closure operator on a topological space `X` and `P` a Radon-free set for `cl`
(`RadonFreeOn`: the closures of two disjoint nonempty subsets of `P` are disjoint). If among any
`B + 1` points of `P` some two are joined by a path in the closure of these points
(`ConnectedPairProperty`), then the bundles of `TopComb.SurfaceRadon.exists_dense_bundles` route a
dense bipartite graph through `X`.

* `IsAlmostEmbedding`: points of the realization with disjoint supports have different images.
* `radonFree_dense_almostEmbedding`: a continuous almost embedding of the geometric
  realization of a bipartite graph with parts of size `m` and a positive proportion of all edges.
* `radonFree_dense_almostEmbedding_of_le`: if `(B + 1) m ≤ |P|`, there is such a graph with edge
  set `E`, `2 m² ≤ B (B + 1) |E|`.
* `radonFree_bound_of_dense_obstruction`: a dense-graph obstruction gives an upper bound on the
  size of Radon-free sets.
* `connectedPair_of_componentBound`: a bound on the number of components gives the connected
  pair property.
-/

noncomputable section
open Finset
namespace TopComb.SurfaceRadon
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

section Graph
variable {m : ℕ}

/-- The two-element face of an edge `(i, j)`. -/
def edgeFace (ij : Fin m × Fin m) : Finset (Vertex m) :=
  {Sum.inl ij.1,Sum.inr ij.2}

@[simp] theorem edgeFace_card (ij : Fin m × Fin m) : (edgeFace ij).card=2 := by
  simp [edgeFace]

theorem edgeFace_injective : Function.Injective (edgeFace (m := m)) := by
  intro e f h
  have hleft : Sum.inl e.1 ∈ edgeFace f := h ▸ (by simp [edgeFace])
  have hright : Sum.inr e.2 ∈ edgeFace f := h ▸ (by simp [edgeFace])
  exact Prod.ext (by simpa [edgeFace] using hleft) (by simpa [edgeFace] using hright)

/-- The simplicial complex of a bipartite graph with edge set `E`. -/
def graphCx (E : Finset (Fin m × Fin m)) : AbstractSimplicialComplex (Vertex m) where
  faces := {s | (∃ v, s={v}) ∨ ∃ ij ∈ E, s=edgeFace ij}
  isRelLowerSet_faces := by
    rintro s (⟨v,rfl⟩|⟨ij,hij,rfl⟩)
    · refine ⟨by simp,fun t ht hne => Or.inl ⟨v,?_⟩⟩
      exact (Finset.subset_singleton_iff.mp ht).resolve_left hne.ne_empty
    · refine ⟨by simp [edgeFace],fun t ht hne => ?_⟩
      have hc := Finset.card_le_card ht
      rw [edgeFace_card] at hc
      by_cases h1 : t.card=1
      · exact Or.inl (Finset.card_eq_one.mp h1)
      · have hp := Finset.card_pos.mpr hne
        have ht' : (edgeFace ij).card ≤ t.card := by rw [edgeFace_card]; omega
        exact Or.inr ⟨ij,hij,Finset.eq_of_subset_of_card_le ht ht'⟩
  singleton_mem v := Or.inl ⟨v,rfl⟩

variable {Y : Type*} [TopologicalSpace Y]
variable (E : Finset (Fin m × Fin m)) (point : Vertex m → Y)
variable (paths : ∀ ij ∈ E, Path (point (Sum.inl ij.1)) (point (Sum.inr ij.2)))

/-- The barycentric coordinate of a point of the realization at a vertex `v`. -/
def graphParam (x : (graphCx E).Realization) (v : Vertex m) : unitInterval :=
  ⟨x.1 v,⟨AbstractSimplicialComplex.Realization.nonneg _ x
      v,AbstractSimplicialComplex.Realization.le_one _ x v⟩⟩

theorem graphParam_continuous (v : Vertex m) : Continuous (fun x => graphParam E x v) :=
  (((continuous_apply v).comp (graphCx E).continuous_realization_coe)).subtype_mk _

/-- The map on the realization of a graph given by points at the vertices and paths along the
edges. -/
def graphValue (x : (graphCx E).Realization) : Y := by
  classical
  exact if h : ∃ ij ∈ E, x.1.support = edgeFace ij then
    paths (Classical.choose h) (Classical.choose_spec h).1
      (graphParam E x (Sum.inr (Classical.choose h).2))
  else point (Classical.choose ((graphCx E).isRelLowerSet_faces.prop_of_mem ((graphCx
      E).support_mem x)))

theorem graphValue_vertex (v : Vertex m) :
    graphValue E point paths ((graphCx E).vertex v) = point v := by
  classical
  unfold graphValue
  have hn : ¬∃ ij ∈ E, ((graphCx E).vertex v).1.support = edgeFace ij := by
    rintro ⟨ij,hij,he⟩
    have h := congrArg Finset.card he
    simp only [AbstractSimplicialComplex.support_vertex,Finset.card_singleton,edgeFace_card] at h
    omega
  rw [dite_eq_right hn]
  congr 1
  have h := Classical.choose_spec ((graphCx E).isRelLowerSet_faces.prop_of_mem
    ((graphCx E).support_mem ((graphCx E).vertex v)))
  simpa only [AbstractSimplicialComplex.support_vertex,Finset.mem_singleton] using h

theorem graphValue_edge (ij : Fin m × Fin m) (hij : ij ∈ E)
    (x : (graphCx E).Realization) (hx : x.1.support ⊆ edgeFace ij) :
    graphValue E point paths x = paths ij hij (graphParam E x (Sum.inr ij.2)) := by
  classical
  by_cases h : x.1.support = edgeFace ij
  · have h' : ∃ e ∈ E, x.1.support = edgeFace e := ⟨ij,hij,h⟩
    unfold graphValue
    rw [dite_eq_left h']
    have he : Classical.choose h' = ij :=
      edgeFace_injective ((Classical.choose_spec h').2.symm.trans h)
    exact congrArg (fun e : {e // e ∈ E} => paths e.1 e.2 (graphParam E x (Sum.inr e.1.2)))
      (show (⟨Classical.choose h',(Classical.choose_spec h').1⟩ : {e // e ∈ E})
          = ⟨ij,hij⟩ from Subtype.ext he)
  · have hcard := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hx,h⟩)
    have hpos := Finset.card_pos.mpr ((graphCx E).isRelLowerSet_faces.prop_of_mem ((graphCx
        E).support_mem x))
    rw [edgeFace_card] at hcard
    obtain ⟨v,hv⟩ := Finset.card_eq_one.mp (show x.1.support.card=1 by omega)
    have hvm : v ∈ edgeFace ij := hx (by rw [hv]; simp)
    have hxv := AbstractSimplicialComplex.Realization.eq_vertex_of_support_eq _ x hv
    rw [hxv,graphValue_vertex]
    simp only [edgeFace,Finset.mem_insert,Finset.mem_singleton] at hvm
    rcases hvm with rfl|rfl
    · have he : graphParam E ((graphCx E).vertex (Sum.inl ij.1)) (Sum.inr ij.2) = 0 := by
        apply Subtype.ext
        simp [graphParam]
      rw [he,Path.source]
    · have he : graphParam E ((graphCx E).vertex (Sum.inr ij.2)) (Sum.inr ij.2) = 1 := by
        apply Subtype.ext
        simp [graphParam]
      rw [he,Path.target]

theorem graphValue_continuous : Continuous (graphValue E point paths) := by
  apply AbstractSimplicialComplex.continuous_iff_faceInclusion.mpr
  intro σ
  have hsup (y : AbstractSimplicialComplex.StandardSimplex σ.1) :
      (AbstractSimplicialComplex.faceInclusion (graphCx E) σ y).1.support ⊆ σ.1 := by
    rw [AbstractSimplicialComplex.faceInclusion_val]
    exact AbstractSimplicialComplex.StandardSimplex.support_subset y
  rcases σ.property with ⟨v,hv⟩|⟨ij,hij,hface⟩
  · apply Continuous.congr (f := fun _ : AbstractSimplicialComplex.StandardSimplex σ.1 => point v)
      continuous_const
    intro y
    let x := AbstractSimplicialComplex.faceInclusion (graphCx E) σ y
    have hx : x.1.support ⊆ {v} := by rw [← hv]; exact hsup y
    have hne := (graphCx E).isRelLowerSet_faces.prop_of_mem ((graphCx E).support_mem x)
    have he : x.1.support = {v} := (Finset.subset_singleton_iff.mp hx).resolve_left hne.ne_empty
    change point v = graphValue E point paths x
    rw [AbstractSimplicialComplex.Realization.eq_vertex_of_support_eq _ x he,graphValue_vertex]
  · apply Continuous.congr (f := fun y : AbstractSimplicialComplex.StandardSimplex σ.1 =>
      paths ij hij (graphParam E (AbstractSimplicialComplex.faceInclusion (graphCx E) σ y) (Sum.inr
          ij.2)))
      ((paths ij hij).continuous.comp ((graphParam_continuous E _).comp
        (AbstractSimplicialComplex.continuous_faceInclusion (graphCx E) σ)))
    intro y
    exact (graphValue_edge E point paths ij hij _ (by rw [← hface]; exact hsup y)).symm

/-- `graphValue` as a continuous map. -/
def graphContinuousMap : C((graphCx E).Realization,Y) :=
  ⟨graphValue E point paths,graphValue_continuous E point paths⟩

end Graph

section AlmostEmbedding
variable {m a b : ℕ} {X : Type*} [TopologicalSpace X]
variable (cl : ClosureOperator (Set X)) (lab : Slot m a b → X)
variable (ha : 0<a) (hb : 0<b) (π : Equiv.Perm (Slot m a b))

/-- The continuous map of the bundle graph through the marked points and the bundle paths. -/
def bundleMap :
    C((graphCx (bundleEdges cl lab ha hb π)).Realization,X) :=
  graphContinuousMap (bundleEdges cl lab ha hb π) (markedPoint lab ha hb π)
    (bundleRoute cl lab ha hb π)

theorem bundleMap_carried
    (x : (graphCx (bundleEdges cl lab ha hb π)).Realization) :
    bundleMap cl lab ha hb π x ∈ carrier cl lab π (x.1.support : Set (Vertex m)) := by
  have hs := (graphCx (bundleEdges cl lab ha hb π)).support_mem x
  rcases hs with ⟨v,hv⟩|⟨ij,hij,he⟩
  · rw [hv]
    have hx := AbstractSimplicialComplex.Realization.eq_vertex_of_support_eq _ x hv
    change graphValue _ _ _ x ∈ _
    rw [hx,graphValue_vertex]
    exact markedPoint_mem_carrier cl lab ha hb π v (by simp)
  · change graphValue _ _ _ x ∈ _
    rw [graphValue_edge _ _ _ ij hij x (by rw [he])]
    have h := bundleRoute_carried cl lab ha hb π ij hij
      ⟨graphParam (bundleEdges cl lab ha hb π) x (Sum.inr ij.2),rfl⟩
    rw [he]
    simpa [edgeFace] using h

/-- `f` is an almost embedding: points of the realization with disjoint supports have different
images. -/
def IsAlmostEmbedding {V : Type*}
    (G : AbstractSimplicialComplex V) (f : C(G.Realization,X)) : Prop :=
  ∀ x y : G.Realization, Disjoint x.1.support y.1.support → f x ≠ f y

theorem bundleMap_almostEmbedding (hlab : Function.Injective lab)
    (hRadon : RadonFreeOn cl (Set.range lab)) :
    IsAlmostEmbedding (graphCx (bundleEdges cl lab ha hb π)) (bundleMap cl lab ha hb π) := by
  intro x y hd hxy
  have hx := (graphCx (bundleEdges cl lab ha hb π)).isRelLowerSet_faces.prop_of_mem
    ((graphCx (bundleEdges cl lab ha hb π)).support_mem x)
  have hy := (graphCx (bundleEdges cl lab ha hb π)).isRelLowerSet_faces.prop_of_mem
    ((graphCx (bundleEdges cl lab ha hb π)).support_mem y)
  have h := carrier_disjoint cl lab ha hb π hlab hRadon hx.to_set hy.to_set
    (Finset.disjoint_coe.mpr hd)
  exact Set.disjoint_left.mp h (bundleMap_carried cl lab ha hb π x)
    (hxy ▸ bundleMap_carried cl lab ha hb π y)

/-- The support-separation formulation implies separation of the images
of every two disjoint closed simplices of the graph. -/
theorem almostEmbedding_face_separation {V : Type*}
    (G : AbstractSimplicialComplex V) (f : C(G.Realization,X))
    (hf : IsAlmostEmbedding G f) {s t : Finset V} (hd : Disjoint s t) :
    Disjoint (f '' {x : G.Realization | x.1.support ⊆ s})
      (f '' {y : G.Realization | y.1.support ⊆ t}) := by
  rw [Set.disjoint_left]
  rintro z ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  exact hf x y (hd.mono hx hy) he.symm

include ha hb in
theorem exists_dense_bundle_map
    (hlab : Function.Injective lab) (hRadon : RadonFreeOn cl (Set.range lab))
    (hpair : ConnectedPairProperty cl (Set.range lab) (a+b)) :
    ∃ E : Finset (Fin m × Fin m), 2*m*m ≤ ((a+b)*(a+b-1))*E.card ∧
      ∃ f : C((graphCx E).Realization,X), IsAlmostEmbedding (graphCx E) f := by
  obtain ⟨ρ,hρ⟩ := exists_dense_bundles cl lab ha hb hlab hpair
  exact ⟨bundleEdges cl lab ha hb ρ,hρ,bundleMap cl lab ha hb ρ,
    bundleMap_almostEmbedding cl lab ha hb ρ hlab hRadon⟩

end AlmostEmbedding

section Radon
variable {X : Type*} [TopologicalSpace X] (cl : ClosureOperator (Set X))

/-- The weak Paták-type hypothesis is exactly existence of one
connected pair among each B+1 points, in their closure.  Neither a
uniform bound on connected components of larger sets nor connected
carriers for whole bundles is required. -/
theorem radonFree_dense_almostEmbedding (P : Finset X) (B m : ℕ) (hB : 1 ≤ B)
    (hcard : P.card=(B+1)*m) (hRadon : RadonFreeOn cl (P : Set X))
    (hpair : ConnectedPairProperty cl (P : Set X) (B+1)) :
    ∃ E : Finset (Fin m × Fin m), 2*m*m ≤ B*(B+1)*E.card ∧
      ∃ f : C((graphCx E).Realization,X), IsAlmostEmbedding (graphCx E) f := by
  classical
  let a := (B+1)/2
  let b := B+1-a
  have ha : 0<a := by dsimp [a]; omega
  have hb : 0<b := by dsimp [a,b]; omega
  have hab : a+b=B+1 := by dsimp [a,b]; omega
  have heq : Fintype.card (Slot m a b) = Fintype.card P := by
    rw [Fintype.card_coe,hcard,Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,
      Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,← Nat.mul_add,hab,Nat.mul_comm]
  let e : Slot m a b ≃ P := Fintype.equivOfCardEq heq
  let lab : Slot m a b → X := fun s => (e s).1
  have hlab : Function.Injective lab := fun _ _ h => e.injective (Subtype.ext h)
  have hrange : Set.range lab = (P : Set X) := by
    ext x
    constructor
    · rintro ⟨s,rfl⟩
      exact (e s).property
    · intro hx
      exact ⟨e.symm ⟨x,hx⟩,congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)⟩
  have hR : RadonFreeOn cl (Set.range lab) := by rwa [hrange]
  have hp : ConnectedPairProperty cl (Set.range lab) (a+b) := by rwa [hrange,hab]
  obtain ⟨E,he,f,hf⟩ := exists_dense_bundle_map cl lab ha hb hlab hR hp
  refine ⟨E,?_,f,hf⟩
  rw [hab, Nat.add_sub_cancel, Nat.mul_comm (B+1) B] at he
  exact he

/-- The exact density normalization used by the surface dense-graph theorem. -/
theorem bundle_density_normalized (B m e : ℕ) (hB : 1 ≤ B)
    (h : 2*m*m ≤ B*(B+1)*e) :
    (1/(2*(B:ℝ)*(B+1))) * (2*m)^2 ≤ (e:ℝ) := by
  have hpos : 0 < 2*(B:ℝ)*(B+1) := by positivity
  have h' : 2*(m:ℝ)*m ≤ (B:ℝ)*(B+1)*e := by exact_mod_cast h
  rw [div_mul_eq_mul_div,div_le_iff₀ hpos]
  nlinarith

/-- Exact interface to a dense-bipartite surface obstruction.  If an
almost embedded bipartite graph with parts of size m, with m² ≤ L e,
cannot exist beyond the supplied genus dependent bound, the same
bound applies to the size of any Radon-free set of (B+1)m points.
The graph obstruction is a separate theorem, not assumed true here. -/
theorem radonFree_bound_of_dense_obstruction (P : Finset X) (B m g C : ℕ) (hB : 1 ≤ B)
    (hcard : P.card=(B+1)*m) (hRadon : RadonFreeOn cl (P : Set X))
    (hpair : ConnectedPairProperty cl (P : Set X) (B+1))
    (hDense : ∀ E : Finset (Fin m × Fin m), m*m ≤ B*(B+1)*E.card →
      ∀ f : C((graphCx E).Realization,X), IsAlmostEmbedding (graphCx E) f → m*m ≤ C*g) :
    m*m ≤ C*g := by
  obtain ⟨E,hE,f,hf⟩ := radonFree_dense_almostEmbedding cl P B m hB hcard hRadon hpair
  have hm : m*m ≤ 2*m*m := by rw [Nat.mul_assoc]; omega
  exact hDense E (hm.trans hE) f hf

/-- Paták's component bound implies the strictly weaker connected-pair
premise used in the bundle construction. Finite is explicit so that
Nat.card is never misread as a bound when the component type is infinite. -/
theorem connectedPair_of_componentBound (P : Set X) (B : ℕ)
    (hcomp : ∀ U : Finset X, U.card=B+1 → (U : Set X) ⊆ P →
      Finite (ZerothHomotopy ↥(cl (U : Set X))) ∧
      Nat.card (ZerothHomotopy ↥(cl (U : Set X))) ≤ B) :
    ConnectedPairProperty cl P (B+1) := by
  classical
  intro U hU hsub
  obtain ⟨hfin,hbound⟩ := hcomp U hU hsub
  let _ : Finite (ZerothHomotopy ↥(cl (U : Set X))) := hfin
  let _ := Fintype.ofFinite (ZerothHomotopy ↥(cl (U : Set X)))
  let lift (x : U) : ↥(cl (U : Set X)) := ⟨x.1,cl.le_closure _ x.2⟩
  let f (x : U) := ZerothHomotopy.mk (lift x)
  by_contra h
  have hinj : Function.Injective f := by
    intro x y he
    by_contra hne
    have hjoin : Joined (lift x) (lift y) := Quotient.exact he
    obtain ⟨γ,hγ⟩ := (joinedIn_iff_joined (lift x).2 (lift y).2).mpr hjoin
    exact h ⟨x.1,x.2,y.1,y.2,fun eq => hne (Subtype.ext eq),γ,by
      rintro _ ⟨t,rfl⟩
      exact hγ t⟩
  have hc := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_coe,hU,← Nat.card_eq_fintype_card] at hc
  omega

/-- A Radon-free set of at least (B+1)m elements contains the exact
subfamily used for the dense-graph construction. -/
theorem radonFree_dense_almostEmbedding_of_le (P : Finset X) (B m : ℕ) (hB : 1 ≤ B)
    (hcard : (B+1)*m ≤ P.card) (hRadon : RadonFreeOn cl (P : Set X))
    (hpair : ConnectedPairProperty cl (P : Set X) (B+1)) :
    ∃ E : Finset (Fin m × Fin m), 2*m*m ≤ B*(B+1)*E.card ∧
      ∃ f : C((graphCx E).Realization,X), IsAlmostEmbedding (graphCx E) f := by
  classical
  obtain ⟨Q,hQ,hQcard⟩ := Finset.exists_subset_card_eq hcard
  apply radonFree_dense_almostEmbedding cl Q B m hB hQcard
  · intro A D hA hD
    exact hRadon A D (hA.trans hQ) (hD.trans hQ)
  · intro U hU hsub
    exact hpair U hU (hsub.trans hQ)

end Radon
end TopComb.SurfaceRadon
