import RandomThresholds.ActualWitnessPaths

open Set Finset
noncomputable section

namespace RandomThresholds.WitnessTransport
open WitnessForest

variable {V W : Type*} [Finite V] [Finite W]
    {S : Set V} {S' : Set W}

omit [Finite V] [Finite W] in
theorem image_induce_connected (f : V ↪ W) (G : SimpleGraph V) (I : Set V)
    (h : (G.induce I).Connected) : ((G.map f).induce (f '' I)).Connected := by
  let g : G.induce I →g (G.map f).induce (f '' I) :=
    ⟨fun i => ⟨f i,⟨i,i.property,rfl⟩⟩,fun h => SimpleGraph.map_adj_apply.mpr h⟩
  apply h.map g
  intro y
  obtain ⟨x,hx,he⟩ := y.property
  exact ⟨⟨x,hx⟩,Subtype.ext he⟩

/-- An injective relabelling transports all actual witness structure,
    with state and interior types explicitly preserved. -/
def mapBlock (f : V ↪ W) (B : Block S) (hf : ∀ x, f x ∈ S' ↔ x ∈ S) : Block S' where
  roots := f '' B.roots
  interior := f '' B.interior
  graph := B.graph.map f
  root_card := (ncard_image_of_injective _ f.injective).trans B.root_card
  root_type := by
    rintro _ ⟨x,hx,rfl⟩
    exact (hf x).mpr (B.root_type hx)
  interior_type := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ hy
    exact Set.disjoint_left.mp B.interior_type hx ((hf x).mp hy)
  interior_connected := image_induce_connected f _ _ B.interior_connected
  edge_support := by
    intro u v h
    obtain ⟨x,y,hxy,rfl,rfl⟩ := (SimpleGraph.map_adj f _ _ _).mp h
    rw [← Set.image_union]
    exact ⟨⟨x,(B.edge_support hxy).1,rfl⟩,⟨y,(B.edge_support hxy).2,rfl⟩⟩
  no_root_edge := by
    intro u v h
    obtain ⟨x,y,hxy,rfl,rfl⟩ := (SimpleGraph.map_adj f _ _ _).mp h
    exact (B.no_root_edge hxy).imp (fun hx => ⟨x,hx,rfl⟩) (fun hy => ⟨y,hy,rfl⟩)
  root_neighbor := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,hxy⟩ := B.root_neighbor x hx
    exact ⟨f y,⟨y,hy,rfl⟩,SimpleGraph.map_adj_apply.mpr hxy⟩

omit [Finite V] [Finite W] in
theorem mapBlock_vertices (f : V ↪ W) (B : Block S) (hf : ∀ x, f x ∈ S' ↔ x ∈ S) :
    (mapBlock f B hf).vertices = f '' B.vertices := by
  simp only [mapBlock,Block.vertices,Set.image_union]

theorem image_mass (f : V ↪ W) (wt : V → ℕ) (wt' : W → ℕ)
    (hwt : ∀ x, wt' (f x) = wt x) (U : Set V) :
    vertexMass wt' (f '' U) = vertexMass wt U := by
  classical
  unfold vertexMass
  rw [Set.Finite.toFinset_image f (Set.toFinite U) (Set.toFinite (f '' U)),
    Finset.sum_image (fun _ _ _ _ h => f.injective h)]
  exact Finset.sum_congr rfl fun x _ => hwt x

theorem image_weight (f : V ↪ W) (wt : V → ℕ) (wt' : W → ℕ)
    (hwt : ∀ x, wt' (f x) = wt x) (r : V) (U : Set V) :
    weight wt' (f r) (f '' U) = weight wt r U := by
  change vertexMass wt' ((f '' U) \ {f r}) = vertexMass wt (U \ {r})
  rw [← Set.image_singleton,← Set.image_sdiff f.injective]
  exact image_mass f wt wt' hwt _

theorem mapBlock_balanced (f : V ↪ W) (B : Block S) (hf : ∀ x, f x ∈ S' ↔ x ∈ S)
    (wt : V → ℕ) (wt' : W → ℕ) (hwt : ∀ x, wt' (f x) = wt x)
    (h : Balanced wt B) : Balanced wt' (mapBlock f B hf) := by
  rintro _ ⟨r,hr,rfl⟩
  rw [mapBlock_vertices, image_weight f wt wt' hwt]
  change (B.graph.map f).edgeSet.ncard = _
  rw [SimpleGraph.edgeSet_map, ncard_image_of_injective _ f.sym2Map.injective]
  exact h r hr

/-- Strict rooted balance is invariant under an actual injective
    relabelling, including equality cases. The proof pulls back the
    selected old vertex and edge sets, not just their cardinalities. -/
theorem mapBlock_strict (f : V ↪ W) (B : Block S) (hf : ∀ x, f x ∈ S' ↔ x ∈ S)
    (wt : V → ℕ) (wt' : W → ℕ) (hwt : ∀ x, wt' (f x) = wt x)
    (h : StrictBalance wt B) : StrictBalance wt' (mapBlock f B hf) := by
  rintro _ ⟨r,hr,rfl⟩ U hUr hU E hE hends
  let U0 := f ⁻¹' U
  let E0 := f.sym2Map ⁻¹' E
  have hu : U = f '' U0 := by
    apply (image_preimage_eq_of_subset _).symm
    rw [mapBlock_vertices] at hU
    exact hU.trans (image_subset_range _ _)
  have he : E = f.sym2Map '' E0 := by
    apply (image_preimage_eq_of_subset _).symm
    change E ⊆ (B.graph.map f).edgeSet at hE
    rw [SimpleGraph.edgeSet_map] at hE
    exact hE.trans (image_subset_range _ _)
  have hU0 : U0 ⊆ B.vertices := by
    intro x hx
    rw [mapBlock_vertices] at hU
    obtain ⟨y,hy,heq⟩ := hU hx
    exact f.injective heq ▸ hy
  have hE0 : E0 ⊆ B.graph.edgeSet := by
    intro e he0
    change E ⊆ (B.graph.map f).edgeSet at hE
    rw [SimpleGraph.edgeSet_map] at hE
    obtain ⟨g,hg,heq⟩ := hE he0
    exact f.sym2Map.injective heq ▸ hg
  have hEnds0 : ∀ e ∈ E0, ∀ x ∈ e, x ∈ U0 := by
    intro e he0 x hx
    apply hends _ he0
    change f x ∈ Sym2.map f e
    exact Sym2.mem_map.mpr ⟨x,hx,rfl⟩
  have hh := h r hr U0 hUr hU0 E0 hE0 hEnds0
  rw [hu,he,ncard_image_of_injective _ f.sym2Map.injective,image_weight f wt wt' hwt]
  refine ⟨hh.1,?_⟩
  intro hEq
  rcases hh.2 hEq with ⟨hV,hE⟩|⟨hV,hE⟩
  · left
    rw [mapBlock_vertices, hV]
    constructor
    · rfl
    · rw [hE]
      exact (SimpleGraph.edgeSet_map f B.graph).symm
  · right
    rw [hV,hE,Set.image_singleton,Set.image_empty]
    exact ⟨rfl,rfl⟩


section Actual

open ActualWitnessPaths WitnessCounting

def roleWeight {D : DiskType} : Role D → ℕ
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl _) => 2
  | Sum.inr (Sum.inr (Sum.inl _)) => 2
  | Sum.inr (Sum.inr (Sum.inr _)) => 3

def poolWeight {N A B D : ℕ} : Pool N A B D → ℕ
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl _) => 2
  | Sum.inr (Sum.inr (Sum.inl _)) => 2
  | Sum.inr (Sum.inr (Sum.inr _)) => 3

def roleStates (D : DiskType) : Set (Role D) := Set.range Sum.inl

def poolStates (N A B D : ℕ) : Set (Pool N A B D) := Set.range Sum.inl

/-- The witness graph with its rooted strict-balance certificate,
    retaining exactly the same edge tests as the actual path template. -/
structure BalancedTemplate (D : DiskType) extends Template D where
  block : Block (roleStates D)
  roots_eq : block.roots = roleStates D
  interior_eq : block.interior = Set.range Sum.inr
  edges_eq : (↑edges : Set (Sym2 (Role D))) = block.graph.edgeSet
  strict : StrictBalance roleWeight block
  balanced : Balanced roleWeight block

variable {K : Type*} (typ : K → DiskType)

theorem blockMap_states {k N A B D : ℕ} (q : Fin k → K)
    (f : Labellings typ q N A B D 1) (i : Fin k) (x : Role (typ (q i))) :
    blockMap typ q f i x ∈ poolStates N A B D ↔ x ∈ roleStates (typ (q i)) := by
  cases x with
  | inl x => simp [poolStates,roleStates,blockMap,Function.Embedding.sumMap]
  | inr x => simp [poolStates,roleStates,blockMap,Function.Embedding.sumMap]

theorem blockMap_weight {k N A B D : ℕ} (q : Fin k → K)
    (f : Labellings typ q N A B D 1) (i : Fin k) (x : Role (typ (q i))) :
    poolWeight (blockMap typ q f i x) = roleWeight x := by
  rcases x with x|x
  · rfl
  · rcases x with x|x
    · rfl
    · rcases x with x|x <;> rfl

variable (T : ∀ h, BalancedTemplate (typ h))

def actualBlock {k N A B D : ℕ} (q : Fin k → K)
    (f : Labellings typ q N A B D 1) (i : Fin k) : Block (poolStates N A B D) :=
  mapBlock (blockMap typ q f i) (T (q i)).block (blockMap_states typ q f i)

theorem actualBlock_strict {k N A B D : ℕ} (q : Fin k → K)
    (f : Labellings typ q N A B D 1) (i : Fin k) :
    StrictBalance poolWeight (actualBlock typ T q f i) :=
  mapBlock_strict _ _ _ roleWeight poolWeight (blockMap_weight typ q f i) (T (q i)).strict

theorem actualBlock_balanced {k N A B D : ℕ} (q : Fin k → K)
    (f : Labellings typ q N A B D 1) (i : Fin k) :
    Balanced poolWeight (actualBlock typ T q f i) :=
  mapBlock_balanced _ _ _ roleWeight poolWeight (blockMap_weight typ q f i) (T (q i)).balanced

theorem actualBlock_edges {k N A B D : ℕ} (q : Fin k → K)
    (f : Labellings typ q N A B D 1) (i : Fin k) :
    (actualBlock typ T q f i).graph.edgeSet =
      ↑(blockTests typ (fun h => (T h).toTemplate) q f i) := by
  unfold actualBlock blockTests
  change ((T (q i)).block.graph.map (blockMap typ q f i)).edgeSet = _
  rw [SimpleGraph.edgeSet_map,← (T (q i)).edges_eq]
  rw [Finset.coe_image]
  rfl

def actualState {k N A B D : ℕ} (q : Fin k → K) (f : Labellings typ q N A B D 1) :
    Fin (k+1) ↪ Pool N A B D :=
  (stateMap f.1).trans ⟨Sum.inl,Sum.inl_injective⟩

theorem actualBlock_roots {k N A B D : ℕ} (q : Fin k → K)
    (f : Labellings typ q N A B D 1) (i : Fin k) :
    (actualBlock typ T q f i).roots =
      {actualState typ q f i.castSucc, actualState typ q f i.succ} := by
  unfold actualBlock
  change blockMap typ q f i '' (T (q i)).block.roots = _
  rw [(T (q i)).roots_eq,roleStates]
  ext x
  constructor
  · rintro ⟨_,⟨j,rfl⟩,rfl⟩
    fin_cases j
    · left; rfl
    · right; rfl
  · rintro (rfl|rfl)
    · exact ⟨Sum.inl 0,⟨0,rfl⟩,rfl⟩
    · exact ⟨Sum.inl 1,⟨1,rfl⟩,rfl⟩

def actualStep {k N A B D : ℕ} (q : Fin k → K)
    (f : Labellings typ q N A B D 1) (i : Fin k) :
    LeadingForest.Step poolWeight (poolStates N A B D) where
  block := actualBlock typ T q f i
  root := actualState typ q f i.castSucc
  root_mem := by rw [actualBlock_roots]; exact Or.inl rfl
  strict := actualBlock_strict typ T q f i
  balanced := actualBlock_balanced typ T q f i

end Actual

end RandomThresholds.WitnessTransport
