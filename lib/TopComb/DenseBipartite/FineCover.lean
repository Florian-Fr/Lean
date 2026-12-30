module

public import TopComb.DenseBipartite.SurfaceGram
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Restriction
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Realization

@[expose] public section

/-!
# Chain models from fine covers

Continuous almost embeddings of graphs give chain maps into the nerve of a fine open cover.

* `carrierWalk`, `carrierChain`: an open cover of a preconnected set has a connected restricted
  nerve, so a path through it gives a one-chain whose vertices meet the set.
* `SmallOpenCover`, `localFaceMap_of_smallCover`: covers whose sets are small compared with the
  separation of disjoint face images give face chain maps.
* `radonFree_sqrt_bound_of_fineOpenModels`: the square-root Radon bound for spaces with fine
  open-star models (`HasFineOpenModels`).
* `smallOpenCover_of_realization`, `HasFineTriangulations`: the open stars of fine
  triangulations are such covers.
-/

noncomputable section
open Finset Matrix
open scoped Classical BigOperators
namespace TopComb.DenseBipartite.FineCover
open TopComb.BorelDiagonal TopComb.BorelDiagonal.Gram TopComb.DenseBipartite.SurfaceGram

variable {X W : Type*} [TopologicalSpace X] [DecidableEq W]

/-- The nerve edges witnessed inside a connected carrier, not just somewhere
in the ambient space. -/
def carrierStep (U : W→Set X) (S : Set X) (i j : W) : Prop :=
  i≠j ∧ ∃ x∈S,x∈U i ∧ x∈U j

omit [DecidableEq W] in
/-- An open cover of a preconnected set has connected restricted nerve.
This proof applies to arbitrary topological spaces and any index type. -/
theorem carrierWalk (U : W→Set X) (S : Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x∈S,∃ i,x∈U i) (hS : IsPreconnected S)
    {i j : W} {x y : X} (hx : x∈S) (hy : y∈S) (hxi : x∈U i) (hyj : y∈U j) :
    Relation.ReflTransGen (carrierStep U S) i j := by
  classical
  let R (k : W) := Relation.ReflTransGen (carrierStep U S) i k
  let L : Set X := ⋃ k : {k : W // R k}, U k.val
  let M : Set X := ⋃ k : {k : W // ¬R k}, U k.val
  have hL : IsOpen L := isOpen_iUnion (fun k=>hU _)
  have hM : IsOpen M := isOpen_iUnion (fun k=>hU _)
  have hsub : S⊆L∪M := by
    intro z hz
    obtain ⟨k,hk⟩ := hcover z hz
    by_cases hR : R k
    · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨k,hR⟩,hk⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨k,hR⟩,hk⟩)
  have hdis : S∩(L∩M)=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hS,hL,hM⟩ := hz
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hL
    obtain ⟨l,hl⟩ := Set.mem_iUnion.mp hM
    have hne : k.val≠l.val := fun h=>l.property (h ▸ k.property)
    exact l.property (k.property.tail ⟨hne,z,hS,hk,hl⟩)
  have hxL : x∈L := Set.mem_iUnion.mpr ⟨⟨i,Relation.ReflTransGen.refl⟩,hxi⟩
  have hSleft : S⊆L := by
    rcases (isPreconnected_iff_subset_of_disjoint.mp hS) L M hL hM hsub hdis with h|h
    · exact h
    · exact False.elim (Set.notMem_empty x (hdis ▸ ⟨hx,hxL,h hx⟩))
  by_contra hn
  exact Set.notMem_empty y (hdis ▸ ⟨hy,hSleft hy,Set.mem_iUnion.mpr ⟨⟨j,hn⟩,hyj⟩⟩)

omit [TopologicalSpace X] in
/-- Walk through the restricted nerve gives an actual degree-one chain whose
every vertex is witnessed in a cover set meeting the carrier. -/
theorem carrierChain {T : Set (Finset W)} (U : W→Set X) (S : Set X)
    (hnerve : ∀ i j : W, i≠j → (∃ x : X,x∈U i ∧ x∈U j) → {i,j}∈T)
    {i j : W} (hwalk : Relation.ReflTransGen (carrierStep U S) i j) :
    ∃ c∈chainGrade T 2, chainBd c=e {i}+e {j} ∧
      ∀ t∈c.support, ∀ v∈t,∃ x∈S,x∈U v := by
  induction hwalk with
  | refl =>
    exact ⟨0,(chainGrade T 2).zero_mem,by rw [map_zero,zmod_add_self],by simp⟩
  | @tail j k hij hjk ih =>
    obtain ⟨c,hc,hbd,hsupp⟩ := ih
    obtain ⟨hne,x,hx,hxj,hxk⟩ := hjk
    have he : ({j,k} : Finset W)∈T := hnerve j k hne ⟨x,hxj,hxk⟩
    refine ⟨c+e {j,k},(chainGrade T 2).add_mem hc (chainGrade_e T 2 _ he (by simp [hne])),?_,?_⟩
    · rw [map_add,hbd,chainBd_e]
      simp [Finset.sum_insert,hne,Finset.erase_insert_of_ne]
      calc
        _ = (e {i}+e {k})+(e {j}+e {j}) := by abel
        _ = _ := by rw [zmod_add_self,add_zero]
    · intro t ht v hv
      have hh := Finsupp.support_add (g₁:=c) (g₂:=e {j,k}) ht
      rcases Finset.mem_union.mp hh with h|h
      · exact hsupp _ h _ hv
      · have ht' : t={j,k} := by simpa [e,Finsupp.support_single,one_ne_zero] using h
        subst t
        simp only [Finset.mem_insert,Finset.mem_singleton] at hv
        rcases hv with rfl|rfl
        · exact ⟨x,hx,hxj⟩
        · exact ⟨x,hx,hxk⟩

end TopComb.DenseBipartite.FineCover

namespace TopComb.DenseBipartite.FineCover
open AbstractSimplicialComplex
open TopComb.SurfaceRadon
variable {V X : Type*} [DecidableEq V] [MetricSpace X]

/-- The image under `f` of the points of the realization supported in `s`. -/
def faceCarrier (G : AbstractSimplicialComplex V) (f : C(G.Realization,X)) (s : Finset V) : Set X :=
  f '' {x : G.Realization | x.1.support⊆s}

omit [DecidableEq V] in
lemma faceCarrier_vertex (G : AbstractSimplicialComplex V) (f : C(G.Realization,X))
    (v : V) {s : Finset V} (hv : v∈s) : f (G.vertex v)∈faceCarrier G f s := by
  exact ⟨G.vertex v,by simp [support_vertex,hv],rfl⟩

omit [DecidableEq V] in
lemma faceCarrier_compact (G : AbstractSimplicialComplex V) (f : C(G.Realization,X)) (s : Finset V)
    :
    IsCompact (faceCarrier G f s) := by
  apply IsCompact.image _ f.continuous
  simpa only [Finset.coe_subset] using (isCompact_setOf_support_subset G (s:=↑s) s.finite_toSet)

omit [DecidableEq V] in
lemma faceCarrier_preconnected (G : AbstractSimplicialComplex V)
    (f : C(G.Realization,X)) {s : Finset V} (hs : s∈G) :
    IsPreconnected (faceCarrier G f s) := by
  classical
  let σ : TauCeti.SetLike.Face G := ⟨s,hs⟩
  have hne : s.Nonempty := G.isRelLowerSet_faces.prop_of_mem hs
  have : Nonempty ↥s := ⟨⟨hne.choose,hne.choose_spec⟩⟩
  have : PathConnectedSpace (StandardSimplex s) := (Finset.standardSimplexHomeomorph
      s).symm.pathConnectedSpace
  have hc : Continuous (fun x : StandardSimplex s => f (G.faceInclusion σ x)) :=
    f.continuous.comp (G.continuous_faceInclusion σ)
  have hr : Set.range (fun x : StandardSimplex s=>f (G.faceInclusion σ x))=faceCarrier G f s := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      refine ⟨G.faceInclusion σ x,?_,rfl⟩
      change (G.faceInclusion σ x).1.support⊆s
      rw [G.faceInclusion_val]
      exact x.support_subset
    · rintro ⟨x,hx,rfl⟩
      have hx' : x.1∈convexHull ℝ ((fun v=>Finsupp.single v (1:ℝ)) '' (s:Set V)) :=
        mem_standardSimplex_iff.mpr ⟨Realization.nonneg G x,Realization.sum_eq_one G x,hx⟩
      refine ⟨⟨x.1,by rw [Finset.coe_image]; exact hx'⟩,?_⟩
      exact congrArg f (Subtype.ext (G.faceInclusion_val σ _))
  rw [←hr]
  exact isPreconnected_range hc

lemma compact_separation {S T : Set X} (hS : IsCompact S) (hT : IsCompact T)
    (hD : Disjoint S T) :
    ∃ d : ℝ, 0<d ∧ ∀ x∈S,∀ y∈T,d≤dist x y := by
  by_cases hs : S.Nonempty
  · by_cases ht : T.Nonempty
    · obtain ⟨z,hz,hmin⟩ := (hS.prod hT).exists_isMinOn (hs.prod ht) continuous_dist.continuousOn
      refine ⟨dist z.1 z.2,dist_pos.mpr ?_,fun x hx y hy=>hmin (show (x,y)∈S×ˢT from ⟨hx,hy⟩)⟩
      intro h
      exact (Set.disjoint_left.mp hD hz.1) (h ▸ hz.2)
    · exact ⟨1,by norm_num,fun x hx y hy=>False.elim (ht ⟨y,hy⟩)⟩
  · exact ⟨1,by norm_num,fun x hx y hy=>False.elim (hs ⟨x,hx⟩)⟩

variable [Fintype V]
lemma uniform_separation (G : AbstractSimplicialComplex V) (f : C(G.Realization,X))
    (hf : IsAlmostEmbedding G f) :
    ∃ d : ℝ, 0<d ∧ ∀ s t : Finset V, Disjoint s t→
      ∀ x∈faceCarrier G f s, ∀ y∈faceCarrier G f t,d≤dist x y := by
  classical
  have hsep : ∀ q : Finset V×Finset V, ∃ d : ℝ,0<d ∧
      (Disjoint q.1 q.2→∀ x∈faceCarrier G f q.1,∀ y∈faceCarrier G f q.2,d≤dist x y) := by
    intro q
    by_cases hD : Disjoint q.1 q.2
    · obtain ⟨d,hd,hxy⟩ := compact_separation (faceCarrier_compact G f q.1)
        (faceCarrier_compact G f q.2) (almostEmbedding_face_separation G f hf hD)
      exact ⟨d,hd,fun _=>hxy⟩
    · exact ⟨1,by norm_num,fun h=>False.elim (hD h)⟩
  choose δ hδ hδsep using hsep
  let D : Finset ℝ := Finset.univ.image δ
  have hne : D.Nonempty := ⟨δ (∅,∅),Finset.mem_image.mpr ⟨(∅,∅),Finset.mem_univ _,rfl⟩⟩
  let d := D.min' hne
  have hpos : 0<d := by
    obtain ⟨q,_,hq⟩ := Finset.mem_image.mp (D.min'_mem hne)
    dsimp [d]
    rw [←hq]
    exact hδ q
  refine ⟨d,hpos,?_⟩
  intro s t hd x hx y hy
  exact (D.min'_le _ (Finset.mem_image.mpr ⟨(s,t),Finset.mem_univ _,rfl⟩)).trans
    (hδsep (s,t) hd x hx y hy)

end TopComb.DenseBipartite.FineCover

namespace TopComb.DenseBipartite.FineCover
open TopComb.BorelDiagonal TopComb.BorelDiagonal.Gram TopComb.DenseBipartite.SurfaceGram
    TopComb.DenseBipartite.Rank
variable {V W : Type*} [LinearOrder V] [DecidableEq W]
variable {A B : Finset V} {edge : V→V→Prop}

/-- A vertex cannot lie on both sides, so an unordered edge face determines
its ordered bipartite edge. -/
lemma edgeFace_injective (hAB : Disjoint A B) :
    Function.Injective (SurfaceGram.edgeFace (A:=A) (B:=B) (edge:=edge)) := by
  intro i j he
  have h1 : i.val.1∈SurfaceGram.edgeFace j := he ▸ (by simp [SurfaceGram.edgeFace])
  have h2 : i.val.2∈SurfaceGram.edgeFace j := he ▸ (by simp [SurfaceGram.edgeFace])
  simp only [SurfaceGram.edgeFace,mem_insert,mem_singleton] at h1 h2
  have hrow : i.val.1=j.val.1 := h1.resolve_right
    (fun hh=>(Finset.disjoint_left.mp hAB) i.property.1 (hh ▸ j.property.2.1))
  have hcol : i.val.2=j.val.2 := h2.resolve_left
    (fun hh=>(Finset.disjoint_left.mp hAB) j.property.1 (hh ▸ i.property.2.1))
  exact Subtype.ext (Prod.ext hrow hcol)

/-- The chains assigned to the faces of a graph: the empty face for `∅`, the vertex `label v` for
`{v}`, the chain `c i` for an edge `i`, and `0` otherwise. -/
def faceAssignment (label : V→W) (c : Edge A B edge→BorelDiagonal.Chains W)
    (s : Finset V) : BorelDiagonal.Chains W :=
  if s=∅ then e ∅
  else if h : ∃ v : V,s={v} then e {label h.choose}
  else if h : ∃ i : Edge A B edge,s=SurfaceGram.edgeFace i then c h.choose
  else 0

omit [DecidableEq W] in
@[simp] lemma faceAssignment_empty (label : V→W) (c : Edge A B edge→BorelDiagonal.Chains W) :
    faceAssignment label c ∅=e ∅ := by simp [faceAssignment]

omit [DecidableEq W] in
@[simp] lemma faceAssignment_vertex (label : V→W) (c : Edge A B edge→BorelDiagonal.Chains W) (v :
    V) :
    faceAssignment label c {v}=e {label v} := by
  unfold faceAssignment
  rw [ite_eq_right (by simp)]
  have h : ∃ w : V,({v}:Finset V)={w} := ⟨v,rfl⟩
  rw [dite_eq_left h]
  have he : v=h.choose := Finset.singleton_injective h.choose_spec
  rw [←he]

omit [DecidableEq W] in
lemma faceAssignment_edge (hAB : Disjoint A B) (label : V→W)
    (c : Edge A B edge→BorelDiagonal.Chains W) (i : Edge A B edge) :
    faceAssignment label c (SurfaceGram.edgeFace i)=c i := by
  have hne : i.val.1≠i.val.2 := fun he=>(Finset.disjoint_left.mp hAB) i.property.1 (he ▸
      i.property.2.1)
  have hcard : (SurfaceGram.edgeFace i).card=2 := by simp [SurfaceGram.edgeFace,hne]
  unfold faceAssignment
  have h0 : SurfaceGram.edgeFace i≠∅ := fun he=>by rw [he] at hcard; simp at hcard
  have h1 : ¬∃ v : V,SurfaceGram.edgeFace i={v} := by
    rintro ⟨v,hv⟩; rw [hv] at hcard; simp at hcard
  rw [ite_eq_right h0,dite_eq_right h1]
  have he : ∃ j : Edge A B edge,SurfaceGram.edgeFace i=SurfaceGram.edgeFace j := ⟨i,rfl⟩
  rw [dite_eq_left he]
  exact congrArg c ((edgeFace_injective hAB) he.choose_spec).symm

lemma graphFaces_cases {s : Finset V} (hs : s∈graphFaces A B edge) :
    s=∅ ∨ (∃ v,s={v}) ∨ ∃ i : Edge A B edge,s=SurfaceGram.edgeFace i := by
  rcases hs with hc|he
  · by_cases h0 : s.card=0
    · exact Or.inl (Finset.card_eq_zero.mp h0)
    · exact Or.inr (Or.inl (Finset.card_eq_one.mp (by omega)))
  · exact Or.inr (Or.inr he)

end TopComb.DenseBipartite.FineCover

namespace TopComb.DenseBipartite.FineCover
open TopComb.BorelDiagonal TopComb.BorelDiagonal.Gram TopComb.DenseBipartite.SurfaceGram
    TopComb.DenseBipartite.Rank
open AbstractSimplicialComplex
variable {V W X : Type*} [LinearOrder V] [Fintype V] [DecidableEq W] [MetricSpace X]
variable {A B : Finset V} {edge : V→V→Prop}
variable {T : Set (Finset W)}

/-- Fine open stars of a triangulation are one instance of this structure.
The only needed combinatorial condition is that intersecting stars are
adjacent in the target. -/
structure SmallOpenCover (T : Set (Finset W)) (U : W→Set X) (δ : ℝ) : Prop where
  isOpen : ∀ i, IsOpen (U i)
  covers : ∀ x : X, ∃ i,x∈U i
  emptyFace : (∅ : Finset W)∈T
  vertices : ∀ i,{i}∈T
  nerve : ∀ i j : W, i≠j→(∃ x : X,x∈U i ∧ x∈U j)→{i,j}∈T
  small : ∀ i : W, ∀ x∈U i,∀ y∈U i,dist x y<δ

omit [Fintype V] in
/-- Actual graph face chains come from the connected restricted nerve of
each face carrier. The uniform geometric separation prevents shared labels
between chains on disjoint source faces. -/
theorem localFaceMap_of_smallCover (G : AbstractSimplicialComplex V)
    (f : C(G.Realization,X)) (hAB : Disjoint A B)
    (hG : ∀ i : Edge A B edge,SurfaceGram.edgeFace i∈G)
    (U : W→Set X) (δ : ℝ) (hU : SmallOpenCover T U δ)
    (hsep : ∀ s t : Finset V, Disjoint s t→∀ x∈faceCarrier G f s,
      ∀ y∈faceCarrier G f t,δ≤dist x y) :
    ∃ a : Finset V→BorelDiagonal.Chains W, FaceMapData (graphFaces A B edge) T a ∧
      ∀ i : Edge A B edge,a (SurfaceGram.edgeFace i)∈chainGrade T 2 := by
  classical
  choose label hlabel using (fun v : V=>hU.covers (f (G.vertex v)))
  have hchains : ∀ i : Edge A B edge, ∃ c∈chainGrade T 2,
      chainBd c=e {label i.val.1}+e {label i.val.2} ∧
      ∀ t∈c.support,∀ v∈t,∃ x∈faceCarrier G f (SurfaceGram.edgeFace i),x∈U v := by
    intro i
    let S := faceCarrier G f (SurfaceGram.edgeFace i)
    have hS : IsPreconnected S := faceCarrier_preconnected G f (hG i)
    have hx : f (G.vertex i.val.1)∈S := faceCarrier_vertex G f _ (by simp [SurfaceGram.edgeFace])
    have hy : f (G.vertex i.val.2)∈S := faceCarrier_vertex G f _ (by simp [SurfaceGram.edgeFace])
    exact carrierChain U S hU.nerve (carrierWalk U S hU.isOpen (fun x _=>hU.covers x)
      hS hx hy (hlabel _) (hlabel _))
  choose c hc hbd hcarrier using hchains
  let a := faceAssignment label c
  have hsupp : ∀ s∈graphFaces A B edge,∀ t∈(a s).support,t∈T := by
    intro s hs t ht
    rcases graphFaces_cases hs with rfl|⟨v,rfl⟩|⟨i,rfl⟩
    · have ht' : t=∅ := by simpa [a,e,Finsupp.support_single,one_ne_zero] using ht
      exact ht' ▸ hU.emptyFace
    · have ht' : t={label v} := by simpa [a,e,Finsupp.support_single,one_ne_zero] using ht
      exact ht' ▸ hU.vertices _
    · rw [show a (SurfaceGram.edgeFace i)=c i from faceAssignment_edge hAB _ _ i] at ht
      exact ((chainGrade_iff T 2 (c i)).mp (hc i) _ ht).1
  have hcarried : ∀ s∈graphFaces A B edge,∀ t∈(a s).support,∀ v∈t,
      ∃ x∈faceCarrier G f s,x∈U v := by
    intro s hs t ht v hv
    rcases graphFaces_cases hs with rfl|⟨w,rfl⟩|⟨i,rfl⟩
    · have ht' : t=∅ := by simpa [a,e,Finsupp.support_single,one_ne_zero] using ht
      simp [ht'] at hv
    · have ht' : t={label w} := by simpa [a,e,Finsupp.support_single,one_ne_zero] using ht
      have he : v=label w := by simpa [ht'] using hv
      exact ⟨f (G.vertex w),faceCarrier_vertex G f w (by simp),he ▸ hlabel w⟩
    · rw [show a (SurfaceGram.edgeFace i)=c i from faceAssignment_edge hAB _ _ i] at ht
      exact hcarrier i t ht v hv
  refine ⟨a,⟨hsupp,?_,?_,?_⟩,?_⟩
  · intro s hs
    rcases graphFaces_cases hs with rfl|⟨v,rfl⟩|⟨i,rfl⟩
    · simp [a,chainBd_e]
    · simp [a,chainBd_e]
    · rw [show a (SurfaceGram.edgeFace i)=c i from faceAssignment_edge hAB _ _ i,hbd]
      have hne : i.val.1≠i.val.2 := fun he=>(Finset.disjoint_left.mp hAB) i.property.1 (he ▸
          i.property.2.1)
      simp [a,SurfaceGram.edgeFace,Finset.sum_insert,hne,Finset.erase_insert_of_ne,add_comm]
  · intro s hs t ht hd u hu v hv
    rw [Finset.disjoint_left]
    intro w hwu hwv
    obtain ⟨x,hx,hxU⟩ := hcarried s hs u hu w hwu
    obtain ⟨y,hy,hyU⟩ := hcarried t ht v hv w hwv
    exact (not_lt_of_ge (hsep s t hd x hx y hy)) (hU.small w x hxU y hyU)
  · intro v _
    exact ⟨label v,hU.vertices _,faceAssignment_vertex _ _ _⟩
  · intro i
    rw [show a (SurfaceGram.edgeFace i)=c i from faceAssignment_edge hAB _ _ i]
    exact hc i

end TopComb.DenseBipartite.FineCover

namespace TopComb.DenseBipartite.FineCover
open TopComb.BorelDiagonal TopComb.BorelDiagonal.Gram TopComb.DenseBipartite.SurfaceGram
    TopComb.DenseBipartite.Rank
open TopComb.SurfaceRadon
open AbstractSimplicialComplex
attribute [local instance] DenseBipartite.taggedOrder

lemma tagEdge_face_mem {m : ℕ} (E : Finset (Fin m×Fin m))
    (i : Edge (tagLeft m) (tagRight m) (tagEdge E)) :
    SurfaceGram.edgeFace i ∈ graphCx E := by
  have hl := i.property.1
  have hr := i.property.2.1
  obtain ⟨r,_,her⟩ := Finset.mem_map.mp hl
  obtain ⟨c,_,hec⟩ := Finset.mem_map.mp hr
  change Sum.inl r=i.val.1 at her
  change Sum.inr c=i.val.2 at hec
  have hE := i.property.2.2
  rw [←her,←hec] at hE
  exact Or.inr ⟨(r,c),hE,by ext x; simp only
      [SurfaceGram.edgeFace,TopComb.SurfaceRadon.edgeFace,mem_insert,mem_singleton,her,hec]⟩

/-- A purely geometric mesh assumption, independent of any test graph.
The target finite complex is allowed to vary with the mesh size. -/
def HasFineOpenModels (X : Type*) [MetricSpace X] (g : ℕ) : Prop :=
  ∀ δ : ℝ,0<δ→∃ n : ℕ,∃ T : Set (Finset (Fin n)),∃ U : Fin n→Set X,
    ClosedFaces T ∧ FaceBound T 2 ∧ LinkHomologySphere T 2 ∧ TargetConnected T ∧
    Module.finrank F (Homology T 1)≤g ∧ SmallOpenCover T U δ

theorem hasLinkModels_of_fineOpenModels {X : Type*} [MetricSpace X] (g : ℕ)
    (h : HasFineOpenModels X g) : HasFiniteLinkChainModels X g := by
  intro m E f hf
  obtain ⟨δ,hδ,hsep⟩ := uniform_separation (graphCx E) f hf
  obtain ⟨n,T,U,hT,hB,hL,hconn,hβ,hU⟩ := h δ hδ
  obtain ⟨a,ha,hgrade⟩ := localFaceMap_of_smallCover (graphCx E) f (tag_disjoint m)
    (tagEdge_face_mem E) U δ hU hsep
  exact ⟨n,T,hT,hB,hL,hconn,hβ,a,ha,hgrade⟩

/-- Square-root Radon bound under a fine open-star model, with the
continuous almost embedding-to-chain-map transfer proved. -/
theorem radonFree_sqrt_bound_of_fineOpenModels {X : Type*} [MetricSpace X]
    (cl : ClosureOperator (Set X)) (g B : ℕ) (P : Finset X) (hB : 1≤B)
    (hRadon : RadonFreeOn cl (P : Set X))
    (hpair : ConnectedPairProperty cl (P : Set X) (B+1))
    (hmodels : HasFineOpenModels X g) :
    P.card < (B+1)*radonThreshold B g :=
  radonFree_sqrt_bound_of_linkModels cl g B P hB hRadon hpair
    (hasLinkModels_of_fineOpenModels g hmodels)

end TopComb.DenseBipartite.FineCover

namespace TopComb.DenseBipartite.FineCover
open TopComb.BorelDiagonal TopComb.BorelDiagonal.Gram TopComb.DenseBipartite.SurfaceGram
open AbstractSimplicialComplex
variable {W X : Type*} [DecidableEq W] [MetricSpace X]

/-- The faces of `K` together with the empty face. -/
def augmentedFaces (K : AbstractSimplicialComplex W) : Set (Finset W) :=
  {s | s=∅ ∨ s∈K}

/-- The open star of a vertex `i` in a triangulation `h : |K| ≃ X`. -/
def openStar (K : AbstractSimplicialComplex W) (h : K.Realization ≃ₜ X) (i : W) : Set X :=
  {x | 0<(h.symm x).1 i}

/-- A fine realized triangulation gives the required open stars. Mesh δ/2 is used, so
that any two points in one star are within δ of each other. -/
theorem smallOpenCover_of_realization (K : AbstractSimplicialComplex W)
    (h : K.Realization ≃ₜ X) (δ : ℝ)
    (hmesh : ∀ s∈K,∀ x y : K.Realization,
      x.1.support⊆s→y.1.support⊆s→dist (h x) (h y)<δ/2) :
    SmallOpenCover (augmentedFaces K) (openStar K h) δ := by
  refine ⟨?_,?_,Or.inl rfl,fun i=>Or.inr (K.singleton_mem i),?_,?_⟩
  · intro i
    have hcontinuous : Continuous (fun x : X=>(h.symm x).1 i) :=
      (continuous_apply i).comp (K.continuous_realization_coe.comp h.symm.continuous)
    exact isOpen_lt continuous_const hcontinuous
  · intro x
    have hs := K.isRelLowerSet_faces.prop_of_mem (K.support_mem (h.symm x))
    obtain ⟨v,hv⟩ := hs
    exact ⟨v,Realization.pos_of_mem_support K (h.symm x) hv⟩
  · intro i j _ ⟨x,hi,hj⟩
    refine Or.inr (K.isRelLowerSet_faces.mem_of_le (K.support_mem (h.symm x)) ?_ ?_)
    · exact Finset.insert_subset (Finsupp.mem_support_iff.mpr (ne_of_gt hi))
        (Finset.singleton_subset_iff.mpr (Finsupp.mem_support_iff.mpr (ne_of_gt hj)))
    · simp
  · intro i x hx y hy
    have hx' : i∈(h.symm x).1.support := Finsupp.mem_support_iff.mpr (ne_of_gt hx)
    have hy' : i∈(h.symm y).1.support := Finsupp.mem_support_iff.mpr (ne_of_gt hy)
    have hdx := hmesh _ (K.support_mem (h.symm x)) (h.symm x) (K.vertex i)
      (Finset.Subset.refl _) (by simpa [support_vertex] using hx')
    have hdy := hmesh _ (K.support_mem (h.symm y)) (h.symm y) (K.vertex i)
      (Finset.Subset.refl _) (by simpa [support_vertex] using hy')
    rw [h.apply_symm_apply] at hdx hdy
    have ht := dist_triangle x (h (K.vertex i)) y
    rw [dist_comm (h (K.vertex i)) y] at ht
    linarith

/-- The remaining triangulation property is intrinsic to the target, not
dependent on the graph or closure operator. -/
def HasFineTriangulations (X : Type*) [MetricSpace X] (g : ℕ) : Prop :=
  ∀ ε : ℝ,0<ε→∃ n : ℕ,∃ K : AbstractSimplicialComplex (Fin n),
    ∃ h : K.Realization ≃ₜ X,
      ClosedFaces (augmentedFaces K) ∧ FaceBound (augmentedFaces K) 2 ∧
      LinkHomologySphere (augmentedFaces K) 2 ∧ TargetConnected (augmentedFaces K) ∧
      Module.finrank F (Homology (augmentedFaces K) 1)≤g ∧
      ∀ s∈K,∀ x y : K.Realization,
        x.1.support⊆s→y.1.support⊆s→dist (h x) (h y)<ε

theorem hasFineOpenModels_of_triangulations {X : Type*} [MetricSpace X] (g : ℕ)
    (h : HasFineTriangulations X g) : HasFineOpenModels X g := by
  intro δ hδ
  obtain ⟨n,K,φ,hT,hB,hL,hconn,hβ,hmesh⟩ := h (δ/2) (by positivity)
  exact ⟨n,augmentedFaces K,openStar K φ,hT,hB,hL,hconn,hβ,smallOpenCover_of_realization K φ δ
      hmesh⟩

theorem radonFree_sqrt_bound_of_fineTriangulations {X : Type*} [MetricSpace X]
    (cl : ClosureOperator (Set X)) (g B : ℕ) (P : Finset X) (hB : 1≤B)
    (hRadon : TopComb.SurfaceRadon.RadonFreeOn cl (P : Set X))
    (hpair : TopComb.SurfaceRadon.ConnectedPairProperty cl (P : Set X) (B+1))
    (htri : HasFineTriangulations X g) :
    P.card < (B+1)*radonThreshold B g :=
  radonFree_sqrt_bound_of_fineOpenModels cl g B P hB hRadon hpair
    (hasFineOpenModels_of_triangulations g htri)

end TopComb.DenseBipartite.FineCover
