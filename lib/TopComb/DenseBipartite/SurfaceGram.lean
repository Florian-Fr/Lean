module

public import TopComb.DenseBipartite.GramObstruction
public import TopComb.BorelDiagonal.Geometry.FacePullback
public import TopComb.BorelDiagonal.GradedDiagonal

@[expose] public section

/-!
# Gram matrices from chain maps into surfaces

The Gram condition of `TopComb.DenseBipartite.GramConditions` from chain maps of a bipartite
graph into a finite complex with a mod-`2` periodic diagonal.

* `GraphChainData`: chains in a finite complex for the edges of a bipartite graph, with disjoint
  supports for disjoint edges and reference paths to a basepoint.
* `gram_of_graphChainData`: such chains give a matrix satisfying the Gram conditions, of rank at
  most the dimension of the first mod-`2` homology of the complex.
* `dense_chain_obstruction`, `radonFree_sqrt_bound_of_finiteChainModels`: the dense-graph and
  Radon bounds for spaces with finite chain models (`HasFiniteChainModels`).
* `radonFree_sqrt_bound_of_linkModels`: the same with chain models into finite closed homology
  two-manifolds (`HasFiniteLinkChainModels`).
-/

noncomputable section
open Finset Matrix
open scoped Classical BigOperators
namespace TopComb.DenseBipartite.SurfaceGram
open TopComb.BorelDiagonal TopComb.BorelDiagonal.Gram TopComb.DenseBipartite.Rank

variable {V W : Type*} [LinearOrder V] [Fintype V] [DecidableEq W] [Fintype W]
variable {A B : Finset V} {edge : V→V→Prop}

/-- The two-element face of an edge. -/
def edgeFace (i : Edge A B edge) : Finset V := {i.val.1,i.val.2}

/-- The faces of a bipartite graph: the sets with at most one element and the edges. -/
def graphFaces (A B : Finset V) (edge : V→V→Prop) : Set (Finset V) :=
  {s | s.card≤1 ∨ ∃ i : Edge A B edge,s=edgeFace i }

omit [Fintype V] in
lemma graphFaces_edge (i : Edge A B edge) : edgeFace i∈graphFaces A B edge :=
  Or.inr ⟨i,rfl⟩

/-- Actual target chains for the graph, plus reference paths from each vertex
to a common basepoint. The reference paths need not have separated supports;
they cancel in every rectangle cycle. -/
structure GraphChainData (A B : Finset V) (edge : V→V→Prop)
    (T : Set (Finset W)) (a : Finset V→BorelDiagonal.Chains W) (p : V→BorelDiagonal.Chains W)
    (b : BorelDiagonal.Chains W) : Prop where
  disjointSides : Disjoint A B
  localMap : FaceMapData (graphFaces A B edge) T a
  edgeGrade : ∀ i : Edge A B edge,a (edgeFace i)∈chainGrade T 2
  pathGrade : ∀ v,p v∈chainGrade T 2
  pathBoundary : ∀ v,chainBd (p v)=a {v}+b

omit [DecidableEq W] [Fintype W] in
lemma zmod_add_self (x : BorelDiagonal.Chains W) : x+x=0 := by
  ext s
  exact BorelDiagonal.sum_self_zmod2 (x s)

omit [Fintype V] [Fintype W] in
lemma edge_vertices_ne {T : Set (Finset W)} {a : Finset V→BorelDiagonal.Chains W}
    {p : V→BorelDiagonal.Chains W} {b : BorelDiagonal.Chains W} (h : GraphChainData A B edge T a p
        b)
    (i : Edge A B edge) : i.val.1≠i.val.2 :=
  fun he=>Finset.disjoint_left.mp h.disjointSides i.property.1 (he ▸ i.property.2.1)

/-- The cycle `a(i) + p(i₁) + p(i₂)` of an edge `i`, closed with the reference paths. -/
def edgeCycle {T : Set (Finset W)} {a : Finset V→BorelDiagonal.Chains W}
    {p : V→BorelDiagonal.Chains W} {b : BorelDiagonal.Chains W} (h : GraphChainData A B edge T a p
        b)
    (i : Edge A B edge) : cycles T 1 := by
  refine ⟨a (edgeFace i)+p i.val.1+p i.val.2,?_,?_⟩
  · exact (chainGrade T 2).add_mem ((chainGrade T 2).add_mem (h.edgeGrade i) (h.pathGrade _))
      (h.pathGrade _)
  · change chainBd (a (edgeFace i)+p i.val.1+p i.val.2)=0
    rw [map_add,map_add,h.localMap.boundary _ (graphFaces_edge i),h.pathBoundary,h.pathBoundary]
    have hne := edge_vertices_ne h i
    simp [edgeFace,Finset.sum_insert,hne,Finset.erase_insert_of_ne]
    calc
      _ = (a {i.val.2}+a {i.val.2})+(a {i.val.1}+a {i.val.1})+(b+b) := by abel
      _ = 0 := by simp only [zmod_add_self,zero_add]

/-- The Gram matrix of the edge cycles under the diagonal cochain `u 0`. -/
def surfaceGram {T : Set (Finset W)} {a : Finset V→BorelDiagonal.Chains W}
    {p : V→BorelDiagonal.Chains W} {b : BorelDiagonal.Chains W} (h : GraphChainData A B edge T a p
        b)
    (u : ℕ→Cochain W) : Matrix (Edge A B edge) (Edge A B edge) F :=
  Matrix.of (fun i j=>linEval (u 0) (edgeCycle h i).val (edgeCycle h j).val)

omit [Fintype V] [Fintype W] in
lemma surfaceGram_symm {T : Set (Finset W)} {a : Finset V→BorelDiagonal.Chains W}
    {p : V→BorelDiagonal.Chains W} {b : BorelDiagonal.Chains W} (h : GraphChainData A B edge T a p
        b)
    (u : ℕ→Cochain W) (hu : DiagonalData T u 2) :
    (surfaceGram h u).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  exact BorelDiagonal.Gram.pairing_cycles_symm hu (by decide) (edgeCycle h j) (edgeCycle h i)

lemma surfaceGram_rank {T : Set (Finset W)} {a : Finset V→BorelDiagonal.Chains W}
    {p : V→BorelDiagonal.Chains W} {b : BorelDiagonal.Chains W} (h : GraphChainData A B edge T a p
        b)
    (u : ℕ→Cochain W) (hu : DiagonalData T u 2) :
    (surfaceGram h u).rank≤Module.finrank F (Homology T 1) :=
  gram_rank_le_homology T 1 (by decide) u hu (edgeCycle h)

end TopComb.DenseBipartite.SurfaceGram

namespace TopComb.DenseBipartite.SurfaceGram
open TopComb.BorelDiagonal TopComb.BorelDiagonal.Gram TopComb.DenseBipartite.Rank
variable {V W : Type*} [LinearOrder V] [Fintype V] [DecidableEq W] [Fintype W]
variable {A B : Finset V} {edge : V→V→Prop}
variable {T : Set (Finset W)} {a : Finset V→BorelDiagonal.Chains W}
variable {p : V→BorelDiagonal.Chains W} {b : BorelDiagonal.Chains W}

omit [Fintype V] [Fintype W] in
lemma quadCycle_cancel (h : GraphChainData A B edge T a p b)
    (q : Fin 4→Edge A B edge)
    (hr0 : (q 0).val.1=(q 1).val.1) (hr1 : (q 2).val.1=(q 3).val.1)
    (hc0 : (q 0).val.2=(q 2).val.2) (hc1 : (q 1).val.2=(q 3).val.2) :
    (∑ i : Fin 4,(edgeCycle h (q i)).val) = ∑ i : Fin 4,a (edgeFace (q i)) := by
  simp only [Fin.sum_univ_four,edgeCycle]
  rw [←hr0,←hr1,←hc0,←hc1]
  calc
    _ = (a (edgeFace (q 0))+a (edgeFace (q 1))+a (edgeFace (q 2))+a (edgeFace (q 3)))+
      (p (q 0).val.1+p (q 0).val.1)+(p (q 2).val.1+p (q 2).val.1)+
      (p (q 0).val.2+p (q 0).val.2)+(p (q 1).val.2+p (q 1).val.2) := by abel
    _ = _ := by simp only [zmod_add_self,add_zero]

omit [Fintype W] in
lemma quadGram_pair (h : GraphChainData A B edge T a p b) (u : ℕ→Cochain W)
    (q r : Fin 4→Edge A B edge) :
    dotProduct (quadVec (F:=F) q) (surfaceGram h u *ᵥ quadVec r)=
      linEval (u 0) (∑ i : Fin 4,(edgeCycle h (q i)).val)
        (∑ j : Fin 4,(edgeCycle h (r j)).val) := by
  rw [quadVec_eval]
  simp only [surfaceGram,Matrix.of_apply,map_sum,LinearMap.sum_apply]
  rw [Finset.sum_comm]

omit [Fintype V] [Fintype W] in
lemma rawEdgePair_zero (h : GraphChainData A B edge T a p b) (u : ℕ→Cochain W)
    (hu : DiagonalData T u 2) (i j : Edge A B edge)
    (hd : Disjoint (edgeFace i) (edgeFace j)) :
    linEval (u 0) (a (edgeFace i)) (a (edgeFace j))=0 :=
  linEval_zero_of _ _ _ (fun x hx y hy=>hu.1 0 (by decide)
    x (h.localMap.support _ (graphFaces_edge i) x hx)
    y (h.localMap.support _ (graphFaces_edge j) y hy)
    (h.localMap.separate _ (graphFaces_edge i) _ (graphFaces_edge j) hd x hx y hy))

end TopComb.DenseBipartite.SurfaceGram

namespace TopComb.DenseBipartite.SurfaceGram
open TopComb.BorelDiagonal TopComb.BorelDiagonal.Gram TopComb.DenseBipartite.Rank
variable {V W : Type*} [LinearOrder V] [Fintype V] [DecidableEq W] [Fintype W]
variable {A B : Finset V} {edge : V→V→Prop}
variable {T : Set (Finset W)} {a : Finset V→BorelDiagonal.Chains W}
variable {p : V→BorelDiagonal.Chains W} {b : BorelDiagonal.Chains W}

omit [Fintype V] in
lemma rectVec_quad (R : Rect A B edge) :
    ∃ q : Fin 4→Edge A B edge,
      (∀ i,(q i).val.1∈R.val.1 ∧ (q i).val.2∈R.val.2) ∧
      (q 0).val.1=(q 1).val.1 ∧ (q 2).val.1=(q 3).val.1 ∧
      (q 0).val.2=(q 2).val.2 ∧ (q 1).val.2=(q 3).val.2 ∧
      rectVec (F:=F) R=quadVec q := by
  obtain ⟨r0,r1,hr,hrR⟩ := Finset.card_eq_two.mp R.property.2.2.1
  obtain ⟨c0,c1,hc,hcR⟩ := Finset.card_eq_two.mp R.property.2.2.2.1
  let mk (r : V) (hr : r∈R.val.1) (c : V) (hc : c∈R.val.2) : Edge A B edge :=
    ⟨(r,c),R.property.1 hr,R.property.2.1 hc,R.property.2.2.2.2 r hr c hc⟩
  let q : Fin 4→Edge A B edge := ![
    mk r0 (by simp [hrR]) c0 (by simp [hcR]),
    mk r0 (by simp [hrR]) c1 (by simp [hcR]),
    mk r1 (by simp [hrR]) c0 (by simp [hcR]),
    mk r1 (by simp [hrR]) c1 (by simp [hcR])]
  refine ⟨q,?_,rfl,rfl,rfl,rfl,?_⟩
  · intro i
    fin_cases i <;> simp [q,mk,hrR,hcR]
  · funext x
    simp only [rectVec,quadVec,Fin.sum_univ_four,q,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,hrR,hcR]
    have he {r : V} {rr : r∈R.val.1} {c : V} {cc : c∈R.val.2} :
        x=mk r rr c cc ↔ x.val.1=r ∧ x.val.2=c := by
      constructor
      · intro h; subst x; exact ⟨rfl,rfl⟩
      · rintro ⟨h1,h2⟩; exact Subtype.ext (Prod.ext h1 h2)
    simp only [Finset.mem_insert,Finset.mem_singleton]
    by_cases h0 : x.val.1=r0 <;> by_cases h1 : x.val.1=r1 <;>
      by_cases k0 : x.val.2=c0 <;> by_cases k1 : x.val.2=c1 <;>
      simp_all
    all_goals
      first
      | have hx : x=mk r0 (by simp [hrR]) c0 (by simp [hcR]) := Subtype.ext (Prod.ext h0 k0)
        rw [hx,Pi.single_eq_same]
      | have hx : x=mk r0 (by simp [hrR]) c1 (by simp [hcR]) := Subtype.ext (Prod.ext h0 k1)
        rw [hx,Pi.single_eq_same]
      | have hx : x=mk r1 (by simp [hrR]) c0 (by simp [hcR]) := Subtype.ext (Prod.ext h1 k0)
        rw [hx,Pi.single_eq_same]
      | have hx : x=mk r1 (by simp [hrR]) c1 (by simp [hcR]) := Subtype.ext (Prod.ext h1 k1)
        rw [hx,Pi.single_eq_same]

end TopComb.DenseBipartite.SurfaceGram

namespace TopComb.DenseBipartite.SurfaceGram
open TopComb.BorelDiagonal TopComb.BorelDiagonal.Gram TopComb.DenseBipartite.Rank
variable {V W : Type*} [LinearOrder V] [Fintype V] [DecidableEq W] [Fintype W]
variable {A B : Finset V} {edge : V→V→Prop}
variable {T : Set (Finset W)} {a : Finset V→BorelDiagonal.Chains W}
variable {p : V→BorelDiagonal.Chains W} {b : BorelDiagonal.Chains W}

omit [Fintype W] in
theorem surfaceGram_C1 (h : GraphChainData A B edge T a p b)
    (u : ℕ→Cochain W) (hu : DiagonalData T u 2) : RectC1 (surfaceGram h u) := by
  intro R S hR hS
  obtain ⟨q,hq,hr0,hr1,hc0,hc1,hqeq⟩ := rectVec_quad R
  obtain ⟨r,hr,hs0,hs1,hd0,hd1,hreq⟩ := rectVec_quad S
  rw [hqeq,hreq,quadGram_pair,quadCycle_cancel h q hr0 hr1 hc0 hc1,
    quadCycle_cancel h r hs0 hs1 hd0 hd1]
  simp only [map_sum,LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  apply Finset.sum_eq_zero
  intro i _
  apply rawEdgePair_zero h u hu
  rw [Finset.disjoint_left]
  intro x hx hy
  simp only [edgeFace,mem_insert,mem_singleton] at hx hy
  have hAB := Finset.disjoint_left.mp h.disjointSides
  rcases hx with rfl | rfl <;> rcases hy with he | he
  · exact (Finset.disjoint_left.mp hR) (hq i).1 (he ▸ (hr j).1)
  · exact hAB (q i).property.1 (he ▸ (r j).property.2.1)
  · exact hAB (he ▸ (r j).property.1) (q i).property.2.1
  · exact (Finset.disjoint_left.mp hS) (hq i).2 (he ▸ (hr j).2)

end TopComb.DenseBipartite.SurfaceGram

namespace TopComb.DenseBipartite.SurfaceGram
open TopComb.BorelDiagonal TopComb.BorelDiagonal.Gram TopComb.DenseBipartite.Rank
variable {V W : Type*} [LinearOrder V] [Fintype V] [DecidableEq W] [Fintype W]
variable {A B : Finset V} {edge : V→V→Prop}
variable {T : Set (Finset W)} {a : Finset V→BorelDiagonal.Chains W}
variable {p : V→BorelDiagonal.Chains W} {b : BorelDiagonal.Chains W}

omit [Fintype W] in
theorem surfaceGram_C2 (h : GraphChainData A B edge T a p b)
    (u : ℕ→Cochain W) (hu : DiagonalData T u 2) : ParityCondition (surfaceGram h u) := by
  intro rows cols hrows hcols hr hc he
  let g := gridEdge rows cols hr hc he
  let v : Fin 6↪V :=
    ⟨Sum.elim rows cols ∘ (finSumFinEquiv (m:=3) (n:=3)).symm, by
      apply Function.Injective.comp _ (Equiv.injective _)
      intro x y hxy
      rcases x with i|i <;> rcases y with j|j
      · exact congrArg Sum.inl (hrows hxy)
      · exact False.elim ((Finset.disjoint_left.mp h.disjointSides) (hr i)
          (by change rows i=cols j at hxy; exact hxy.symm ▸ hc j))
      · exact False.elim ((Finset.disjoint_left.mp h.disjointSides) (hr j)
          (by change cols i=rows j at hxy; exact hxy ▸ hc i))
      · exact congrArg Sum.inr (hcols hxy)⟩
  have hv0 : v 0=rows 0 := rfl
  have hv1 : v 1=rows 1 := rfl
  have hv2 : v 2=rows 2 := rfl
  have hv3 : v 3=cols 0 := rfl
  have hv4 : v 4=cols 1 := rfl
  have hv5 : v 5=cols 2 := rfl
  have hface : ∀ s∈(↑BorelDiagonal.K33Faces : Set (Finset (Fin 6))),s.map v∈graphFaces A B edge
      := by
    intro s hs
    simp only [BorelDiagonal.K33Faces,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inr ⟨g 0 0,by simp [g,gridEdge,edgeFace,hv0,hv3]⟩
    · exact Or.inr ⟨g 0 1,by simp [g,gridEdge,edgeFace,hv0,hv4]⟩
    · exact Or.inr ⟨g 0 2,by simp [g,gridEdge,edgeFace,hv0,hv5]⟩
    · exact Or.inr ⟨g 1 0,by simp [g,gridEdge,edgeFace,hv1,hv3]⟩
    · exact Or.inr ⟨g 1 1,by simp [g,gridEdge,edgeFace,hv1,hv4]⟩
    · exact Or.inr ⟨g 1 2,by simp [g,gridEdge,edgeFace,hv1,hv5]⟩
    · exact Or.inr ⟨g 2 0,by simp [g,gridEdge,edgeFace,hv2,hv3]⟩
    · exact Or.inr ⟨g 2 1,by simp [g,gridEdge,edgeFace,hv2,hv4]⟩
    · exact Or.inr ⟨g 2 2,by simp [g,gridEdge,edgeFace,hv2,hv5]⟩
  have hsrc := facePullback_diagonal h.localMap hu
  have hrestrict := diagonalData_restrict v hface hsrc
  have hpar := BorelDiagonal.K33.periodic_parity _ hrestrict
  change gridParity (surfaceGram h u) g
  unfold gridParity gridRect
  rw [quadGram_pair,quadGram_pair]
  rw [quadCycle_cancel h (rectEdges g 1 1) rfl rfl rfl rfl,
      quadCycle_cancel h (rectEdges g 2 2) rfl rfl rfl rfl,
      quadCycle_cancel h (rectEdges g 1 2) rfl rfl rfl rfl,
      quadCycle_cancel h (rectEdges g 2 1) rfl rfl rfl rfl]
  simp only [facePullback,Finset.map_insert,Finset.map_singleton,hv0,hv1,hv2,hv3,hv4,hv5] at hpar
  simp [Fin.sum_univ_four,rectEdges,g,gridEdge,edgeFace,map_add,LinearMap.add_apply]
  linear_combination hpar

end TopComb.DenseBipartite.SurfaceGram

namespace TopComb.DenseBipartite.SurfaceGram
open TopComb.BorelDiagonal TopComb.BorelDiagonal.Gram TopComb.DenseBipartite.Rank
variable {V W : Type*} [LinearOrder V] [Fintype V] [DecidableEq W] [Fintype W]
variable {A B : Finset V} {edge : V→V→Prop}
variable {T : Set (Finset W)} {a : Finset V→BorelDiagonal.Chains W}
variable {p : V→BorelDiagonal.Chains W} {b : BorelDiagonal.Chains W}

omit [Fintype W] in
theorem surfaceGram_conditions (h : GraphChainData A B edge T a p b)
    (u : ℕ→Cochain W) (hu : DiagonalData T u 2) : GramConditions (surfaceGram h u) :=
  ⟨surfaceGram_symm h u hu,surfaceGram_C1 h u hu,surfaceGram_C2 h u hu⟩

/-- The Gram condition is now a consequence of actual separated chains in a
finite complex carrying its mod-two periodic diagonal. Its rank is bounded
by the actual first cycle/boundary quotient dimension. -/
theorem gram_of_graphChainData (h : GraphChainData A B edge T a p b)
    (u : ℕ→Cochain W) (hu : DiagonalData T u 2) :
    ∃ M : Matrix (Edge A B edge) (Edge A B edge) F,
      M.rank ≤ Module.finrank F (Homology T 1) ∧ GramConditions M :=
  ⟨surfaceGram h u,surfaceGram_rank h u hu,surfaceGram_conditions h u hu⟩

/-- The dense-graph obstruction for actual chain maps to finite complexes
with the normalized periodic diagonal. -/
theorem dense_chain_obstruction (h : GraphChainData A B edge T a p b)
    (u : ℕ→Cochain W) (hu : DiagonalData T u 2)
    (m L g : ℕ) (hL : 1≤L) (hm : drcThreshold L≤m)
    (hm' : 92*drcEdgeConstant L≤m) (hA : A.card≤m) (hB : B.card≤m)
    (hdense : m*m≤L*edgeCount A B edge)
    (hβ : Module.finrank F (Homology T 1)≤g) :
    m*m≤16*drcEdgeConstant L*g := by
  obtain ⟨M,hM,hcond⟩ := gram_of_graphChainData h u hu
  exact dense_bipartite_gram_obstruction A B edge m L g hL hm hm' hA hB hdense M
    (hM.trans hβ) hcond (by decide)

end TopComb.DenseBipartite.SurfaceGram

namespace TopComb.DenseBipartite.SurfaceGram
open TopComb.BorelDiagonal TopComb.BorelDiagonal.Gram TopComb.DenseBipartite.Rank
variable {V W : Type*} [LinearOrder V] [Fintype V] [DecidableEq W] [Fintype W]
variable {A B : Finset V} {edge : V→V→Prop}
variable {T : Set (Finset W)}

/-- The edge graph of `T` is connected. -/
def TargetConnected (T : Set (Finset W)) : Prop :=
  ∃ w0 : W, {w0}∈T ∧ ∀ w : W, {w}∈T→
    Relation.ReflTransGen (fun x y : W=>x≠y ∧ {x,y}∈T) w w0

omit [Fintype W] in
lemma chainPath_of_edgeWalk {x y : W}
    (he : Relation.ReflTransGen (fun x y : W=>x≠y ∧ {x,y}∈T) x y) :
    ∃ c ∈ chainGrade T 2, chainBd c=e {x}+e {y} := by
  induction he with
  | refl =>
    exact ⟨0,(chainGrade T 2).zero_mem,by rw [map_zero,zmod_add_self]⟩
  | @tail y z hxy hyz ih =>
    obtain ⟨c,hc,hbd⟩ := ih
    obtain ⟨hne,hedge⟩ := hyz
    refine ⟨c+e {y,z},(chainGrade T 2).add_mem hc (chainGrade_e T 2 _ hedge (by simp [hne])),?_⟩
    rw [map_add,hbd,chainBd_e]
    simp [Finset.sum_insert,hne,Finset.erase_insert_of_ne]
    calc
      _ = (e {x}+e {z})+(e {y}+e {y}) := by abel
      _ = _ := by rw [zmod_add_self,add_zero]

omit [Fintype V] [Fintype W] in
/-- Once the finite target's edge graph is connected, reference paths are
constructed rather than assumed. -/
theorem graphChainData_of_connected (hAB : Disjoint A B)
    (a : Finset V→BorelDiagonal.Chains W)
    (ha : FaceMapData (graphFaces A B edge) T a)
    (hgrade : ∀ i : Edge A B edge,a (edgeFace i)∈chainGrade T 2)
    (hconn : TargetConnected T) :
    ∃ p : V→BorelDiagonal.Chains W, ∃ b : BorelDiagonal.Chains W,
      GraphChainData A B edge T a p b := by
  obtain ⟨w0,_,hconn⟩ := hconn
  have hpaths : ∀ v : V, ∃ c∈chainGrade T 2,chainBd c=a {v}+e {w0} := by
    intro v
    obtain ⟨w,hw,hev⟩ := ha.vertex v (Or.inl (by simp))
    rw [hev]
    exact chainPath_of_edgeWalk (hconn w hw)
  choose p hp hpbd using hpaths
  exact ⟨p,e {w0},⟨hAB,ha,hgrade,hp,hpbd⟩⟩

end TopComb.DenseBipartite.SurfaceGram

namespace TopComb.DenseBipartite.SurfaceGram
open TopComb.BorelDiagonal TopComb.BorelDiagonal.Gram TopComb.DenseBipartite.Rank
    TopComb.SurfaceRadon
open scoped Classical
attribute [local instance] DenseBipartite.taggedOrder

/-- Geometric input reduced to a local chain map into some finite connected
complex with normalized periodic diagonal and bounded first homology rank.
There are no Gram conditions in this input, and common reference paths are
constructed from the edge-connected target. -/
def HasFiniteChainModels (X : Type*) [TopologicalSpace X] (g : ℕ) : Prop :=
  ∀ (m : ℕ) (E : Finset (Fin m×Fin m))
    (f : C((graphCx E).Realization,X)), IsAlmostEmbedding (graphCx E) f →
    ∃ n : ℕ, ∃ T : Set (Finset (Fin n)), ∃ u : ℕ→Cochain (Fin n),
      DiagonalData T u 2 ∧ TargetConnected T ∧
      Module.finrank F (Homology T 1)≤g ∧
      ∃ a : Finset (Fin m⊕Fin m)→BorelDiagonal.Chains (Fin n),
        @FaceMapData (Fin m⊕Fin m) (Fin n) (LinearOrder.toDecidableEq) inferInstance
          (graphFaces (tagLeft m) (tagRight m) (tagEdge E)) T a ∧
        ∀ i : Edge (tagLeft m) (tagRight m) (tagEdge E), a (edgeFace i)∈chainGrade T 2

theorem hasDenseGram_of_finiteChainModels {X : Type*} [TopologicalSpace X] (g : ℕ)
    (h : HasFiniteChainModels X g) : HasDenseGram X g := by
  intro m E f hf
  obtain ⟨n,T,u,hu,hconn,hβ,a,ha,hgrade⟩ := h m E f hf
  obtain ⟨p,b,hdata⟩ := graphChainData_of_connected (edge:=tagEdge E) (tag_disjoint m) a ha hgrade
      hconn
  obtain ⟨M,hM,hcond⟩ := gram_of_graphChainData hdata u hu
  exact ⟨M,hM.trans hβ,hcond⟩

/-- Full dense-graph/Radon bound, now with the explicit finite chain-model
input in place of the stronger geometric Gram postulate. -/
theorem radonFree_sqrt_bound_of_finiteChainModels {X : Type*} [TopologicalSpace X]
    (cl : ClosureOperator (Set X)) (g B : ℕ) (P : Finset X) (hB : 1≤B)
    (hRadon : RadonFreeOn cl (P : Set X))
    (hpair : ConnectedPairProperty cl (P : Set X) (B+1))
    (hmodel : HasFiniteChainModels X g) :
    P.card < (B+1)*radonThreshold B g :=
  radonFree_sqrt_bound_of_gram cl g B P hB hRadon hpair (hasDenseGram_of_finiteChainModels g hmodel)

end TopComb.DenseBipartite.SurfaceGram

namespace TopComb.DenseBipartite.SurfaceGram
open TopComb.BorelDiagonal TopComb.BorelDiagonal.Gram TopComb.DenseBipartite.Rank
    TopComb.SurfaceRadon
open scoped Classical
attribute [local instance] DenseBipartite.taggedOrder

/-- Exact remaining geometric transfer: actual separated graph-chain images
in finite connected closed homology two-manifolds. The normalized diagonal
and its K3,3 parity are now consequences, not supplied data. -/
def HasFiniteLinkChainModels (X : Type*) [TopologicalSpace X] (g : ℕ) : Prop :=
  ∀ (m : ℕ) (E : Finset (Fin m×Fin m))
    (f : C((graphCx E).Realization,X)), IsAlmostEmbedding (graphCx E) f →
    ∃ n : ℕ, ∃ T : Set (Finset (Fin n)),
      ClosedFaces T ∧ FaceBound T 2 ∧ LinkHomologySphere T 2 ∧ TargetConnected T ∧
      Module.finrank F (Homology T 1)≤g ∧
      ∃ a : Finset (Fin m⊕Fin m)→BorelDiagonal.Chains (Fin n),
        @FaceMapData (Fin m⊕Fin m) (Fin n) (LinearOrder.toDecidableEq) inferInstance
          (graphFaces (tagLeft m) (tagRight m) (tagEdge E)) T a ∧
        ∀ i : Edge (tagLeft m) (tagRight m) (tagEdge E), a (edgeFace i)∈chainGrade T 2

theorem hasFiniteChainModels_of_linkModels {X : Type*} [TopologicalSpace X] (g : ℕ)
    (h : HasFiniteLinkChainModels X g) : HasFiniteChainModels X g := by
  intro m E f hf
  obtain ⟨n,T,hT,hB,hL,hconn,hβ,a,ha,hd⟩ := h m E f hf
  obtain ⟨u,_,hu,_⟩ := diagonal_of_homologySphere_graded T 2 (by decide) hT hB hL
  exact ⟨n,T,u,hu,hconn,hβ,a,ha,hd⟩

theorem radonFree_sqrt_bound_of_linkModels {X : Type*} [TopologicalSpace X]
    (cl : ClosureOperator (Set X)) (g B : ℕ) (P : Finset X) (hB : 1≤B)
    (hRadon : RadonFreeOn cl (P : Set X))
    (hpair : ConnectedPairProperty cl (P : Set X) (B+1))
    (hmodels : HasFiniteLinkChainModels X g) :
    P.card < (B+1)*radonThreshold B g :=
  radonFree_sqrt_bound_of_finiteChainModels cl g B P hB hRadon hpair
    (hasFiniteChainModels_of_linkModels g hmodels)

end TopComb.DenseBipartite.SurfaceGram
