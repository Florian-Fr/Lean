module

public import TopComb.EquivariantComparison.FreePosetMap
public import TopComb.Hom.Universal
public import TopComb.Index.BoxComplexB
public import TopComb.Index.BoxCone
public import TopComb.Index.FreeComplexIndex
public import TopComb.Index.JoinBounds
public import TopComb.Nerve.NeighborhoodComplex

/-!
# Homotopy types of box complexes

For a finite graph `G`, with the exchange of the two shores as the action of `ℤ/2`:

* `TopComb.Lovasz.nonempty_equivariantHomotopyEquiv_boxComplexZero_suspension`: the box complex
  `B₀(G)` is `ℤ/2`-homotopy equivalent to the suspension of the box complex `B(G)`;
* `TopComb.Lovasz.nonempty_equivariantHomotopyEquiv_boxComplex_coneGraph`: if `G⁺` is obtained from
  `G` by adding a vertex adjacent to all others, `B(G⁺)` is `ℤ/2`-homotopy equivalent to the
  suspension of `B(G)`;
* `TopComb.Lovasz.exists_equivariantHomotopyEquiv_boxComplex`: every finite simplicial complex with
  a free simplicial involution is `ℤ/2`-homotopy equivalent to the box complex `B(G)` of a finite
  graph `G`;
* `TopComb.Lovasz.exists_homotopyEquiv_neighborhoodPre`: it is homotopy equivalent to the
  neighborhood complex `N(G)` of the same kind of graph;
* `TopComb.Lovasz.nonempty_equivariantHomotopyEquiv_bip_boxComplex`,
  `TopComb.Lovasz.nonempty_homotopyEquiv_boxComplex_neighborhoodPre`: `B(G)` is `ℤ/2`-homotopy
  equivalent to the order complex of the poset of complete bipartite subgraphs of `G`, that is to
  `Hom(K₂, G)`, and homotopy equivalent to `N(G)`;
* `TopComb.Lovasz.succ_ind_boxComplexZero_le`: `ind B₀(G) ≤ ind B(G) + 1`.

The complex `boxComplexZero G` is the realization of the flag complex `TopComb.BoxComplex.graph G`
(`pointsHomeomorph_symm_neg_one_smul`). The suspension of `K` is the join `ℤˣ * K` of the complex
with the two vertices `1`, `-1` and no edge with `K`; the involution also exchanges the two
suspension points. Isolated vertices of `G` are allowed.

Every equivalence is a chain of equivariant monotone maps of posets with contractible fibers
(`TopComb.EquivariantComparison.FreePosetMap`). For `B₀(G)`: a face with vertices on only one shore
goes to this shore, which gives a map to the poset of complete bipartite subgraphs `(A, B)` with
two elements added below. For `B(G⁺)`: a complete bipartite subgraph of `G⁺` with the apex in one
of its sets goes to this shore, which gives a map to the same poset with two elements added above.
For the universality theorem, the graph is that of
`TopComb.exists_equivariantHomotopyEquiv_homInv_edge`.

## References

* P. Csorba, *Homotopy types of box complexes*, Combinatorica 27 (2007), 669–682,
  arXiv:math/0406118.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open TauCeti.PreAbstractSimplicialComplex.SimplicialMap TauCeti.SetLike
open TopComb.HomComplex TopComb.ProductComplex
open scoped ContinuousMap

namespace TopComb.Lovasz

open Shores

attribute [local instance] AbstractSimplicialComplex.realizationMulAction
  AbstractSimplicialComplex.faceMulAction isSimplicialAction_orderComplex_of_covariant
  faceMulActionPre covariantClass_face isSimplicialAction_bot

variable {V : Type} (G : SimpleGraph V)

/-! ### The complex of complete bipartite subgraphs with its involution -/

/-- The action of `ℤ/2` on the complete bipartite subgraphs of `G` that exchanges the two sets. -/
instance : MulAction ℤˣ (bipCells G.Adj) := Z2.ofInvolution (bipFlip G.Adj) fun _ => rfl

variable {G}

theorem bip_neg_one_smul (p : bipCells G.Adj) : (-1 : ℤˣ) • p = bipFlip G.Adj p :=
  Z2.ofInvolution_neg_one_smul (τ := bipFlip G.Adj) (fun _ => rfl) p

instance : CovariantClass ℤˣ (bipCells G.Adj) (· • ·) (· ≤ ·) := by
  refine ⟨fun g p q h => ?_⟩
  rcases Int.units_eq_one_or g with rfl | rfl
  · simpa only [one_smul] using h
  · simpa only [bip_neg_one_smul] using (bipFlip G.Adj).monotone h

theorem eq_one_of_smul_bip_le (g : ℤˣ) (p : bipCells G.Adj) (h : g • p ≤ p) : g = 1 := by
  refine (Int.units_eq_one_or g).resolve_right ?_
  rintro rfl
  rw [bip_neg_one_smul] at h
  exact not_bipFlip_le p h

/-- Only the unit maps a face of the box complex to itself. -/
theorem eq_one_of_map_eq_boxComplex (g : ℤˣ) (σ : Finset (Shores (Vert G)))
    (hσ : σ ∈ boxComplex G) (h : σ.map ⟨(g • ·), MulAction.injective g⟩ = σ) : g = 1 := by
  classical
  refine (Int.units_eq_one_or g).resolve_right ?_
  rintro rfl
  rw [Finset.map_eq_image] at h
  have h' : σ.image swap = σ := (Finset.image_congr fun x _ => (Shores.neg_one_smul x).symm).trans h
  have hd := disjoint_left_right hσ
  have hl : left σ = right σ := by conv_lhs => rw [← h', left_image_swap]
  rw [hl, disjoint_self, Finset.bot_eq_empty] at hd
  obtain ⟨x, hx⟩ := hσ.1
  induction x using Shores.rec' with
  | hl v => exact Finset.notMem_empty v (hd ▸ hl ▸ mem_left.2 hx)
  | hr v => exact Finset.notMem_empty v (hd ▸ mem_right.2 hx)

/-! ### `Bip(G)` and the box complex `B(G)` -/

section BoxComplex

open scoped Classical in
/-- The map `(A, B) ↦ A ⊎ B` from the complete bipartite subgraphs of `G` to the faces of the box
complex `B(G)`. -/
def bipToBox : bipCells G.Adj →o Face (boxComplex G).toPreAbstractSimplicialComplex where
  toFun p := ⟨mk (p.1.1.1.subtype _) (p.1.2.1.subtype _), by
    obtain ⟨a, ha⟩ := p.1.1.2
    obtain ⟨b, hb⟩ := p.1.2.2
    refine ⟨mk_nonempty_of_right ⟨⟨b, a, (p.2 a ha b hb).symm⟩, Finset.mem_subtype.2 hb⟩, ?_,
      ⟨b, ?_⟩, ⟨a, ?_⟩⟩ <;> simp only [left_mk, right_mk, Finset.mem_subtype]
    · exact fun a ha b hb => p.2 a ha b hb
    · exact fun a ha => p.2 a ha b hb
    · exact fun b hb => (p.2 a ha b hb).symm⟩
  monotone' _ _ h := mk_subset_mk (fun _ hx => Finset.mem_subtype.2 (h.1 (Finset.mem_subtype.1 hx)))
    fun _ hx => Finset.mem_subtype.2 (h.2 (Finset.mem_subtype.1 hx))

theorem mem_left_bipToBox {p : bipCells G.Adj} {v : Vert G} :
    v ∈ left (bipToBox p).1 ↔ v.1 ∈ p.1.1.1 := by
  classical
  change v ∈ left (mk _ _) ↔ _
  rw [left_mk, Finset.mem_subtype]

theorem mem_right_bipToBox {p : bipCells G.Adj} {v : Vert G} :
    v ∈ right (bipToBox p).1 ↔ v.1 ∈ p.1.2.1 := by
  classical
  change v ∈ right (mk _ _) ↔ _
  rw [right_mk, Finset.mem_subtype]

theorem shores_subset_iff {W : Type*} {s t : Finset (Shores W)} :
    s ⊆ t ↔ (∀ v ∈ left s, v ∈ left t) ∧ ∀ v ∈ right s, v ∈ right t := by
  refine ⟨fun h => ⟨fun v hv => left_mono h hv, fun v hv => right_mono h hv⟩, fun h x hx => ?_⟩
  induction x using Shores.rec' with
  | hl v => exact mem_left.1 (h.1 v (mem_left.2 hx))
  | hr v => exact mem_right.1 (h.2 v (mem_right.2 hx))

theorem le_bipToBox {σ : Face (boxComplex G).toPreAbstractSimplicialComplex}
    {p : bipCells G.Adj} : σ ≤ bipToBox p ↔
      (∀ v ∈ left σ.1, v.1 ∈ p.1.1.1) ∧ ∀ v ∈ right σ.1, v.1 ∈ p.1.2.1 := by
  refine shores_subset_iff.trans ?_
  simp only [mem_left_bipToBox, mem_right_bipToBox]

theorem bipToBox_smul (g : ℤˣ) (p : bipCells G.Adj) : bipToBox (g • p) = g • bipToBox p := by
  classical
  rcases Int.units_eq_one_or g with rfl | rfl
  · rw [one_smul, one_smul]
  · rw [bip_neg_one_smul]
    refine Subtype.ext ?_
    change _ = (bipToBox p).1.map _
    rw [Finset.map_eq_image]
    exact ((Finset.image_congr fun x _ => Shores.neg_one_smul x).trans (image_swap_mk _ _)).symm

/-- The first set if it is nonempty, and the second otherwise. -/
def pick (X Y : Finset V) : Finset V := open Classical in if X.Nonempty then X else Y

theorem pick_of_nonempty {X : Finset V} (h : X.Nonempty) (Y : Finset V) : pick X Y = X :=
  ite_eq_left h

theorem pick_empty (Y : Finset V) : pick ∅ Y = Y := ite_eq_right Finset.not_nonempty_empty

theorem pick_nonempty {X Y : Finset V} (h : Y.Nonempty) : (pick X Y).Nonempty := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · rwa [pick_empty]
  · rwa [pick_of_nonempty hX]

theorem subset_pick (X Y : Finset V) : X ⊆ pick X Y := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · exact Finset.empty_subset _
  · rw [pick_of_nonempty hX]

theorem pick_subset {X Y : Finset V} (h : X ⊆ Y) : pick X Y ⊆ Y := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · rw [pick_empty]
  · rwa [pick_of_nonempty hX]

theorem pick_mono (X : Finset V) {Y Y' : Finset V} (h : Y ⊆ Y') : pick X Y ⊆ pick X Y' := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · rwa [pick_empty, pick_empty]
  · rw [pick_of_nonempty hX, pick_of_nonempty hX]

/-- The upper fibers of `bipToBox` have zigzags: above the face `A ⊎ B`, a cell `(A', B')` goes
down to the cell with the set `A` in place of `A'` if `A` is nonempty and `B` in place of `B'` if
`B` is nonempty. All these are contained in one cell. -/
theorem hasZigzag_bipToBox [Finite V] (σ : Face (boxComplex G).toPreAbstractSimplicialComplex) :
    HasZigzag {p : bipCells G.Adj // σ ≤ bipToBox p} := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨σ, hne, hadj, ⟨x, hx⟩, ⟨y, hy⟩⟩ := σ
  let L := (left σ).image Subtype.val
  let R := (right σ).image Subtype.val
  have hL {a : V} (ha : a ∈ L) : ∃ v ∈ left σ, v.1 = a := Finset.mem_image.1 ha
  have hR {a : V} (ha : a ∈ R) : ∃ v ∈ right σ, v.1 = a := Finset.mem_image.1 ha
  let CN (S : Finset V) : Finset V := Finset.univ.filter fun w => ∀ a ∈ S, G.Adj a w
  have hCN {S : Finset V} {w : V} : w ∈ CN S ↔ ∀ a ∈ S, G.Adj a w := by simp [CN]
  have hLR : ∀ a ∈ L, ∀ b ∈ R, G.Adj a b := fun a ha b hb => by
    obtain ⟨a, ha', rfl⟩ := hL ha
    obtain ⟨b, hb', rfl⟩ := hR hb
    exact hadj a ha' b hb'
  have hfib (p : {p : bipCells G.Adj // (⟨σ, hne, hadj, ⟨x, hx⟩, ⟨y, hy⟩⟩ :
      Face (boxComplex G).toPreAbstractSimplicialComplex) ≤ bipToBox p}) :
      L ⊆ p.1.1.1.1 ∧ R ⊆ p.1.1.2.1 := by
    have h := le_bipToBox.1 p.2
    exact ⟨fun a ha => by obtain ⟨a, ha', rfl⟩ := hL ha; exact h.1 a ha',
      fun a ha => by obtain ⟨a, ha', rfl⟩ := hR ha; exact h.2 a ha'⟩
  have hmem {p : bipCells G.Adj} (h₁ : L ⊆ p.1.1.1) (h₂ : R ⊆ p.1.2.1) :
      (⟨σ, hne, hadj, ⟨x, hx⟩, ⟨y, hy⟩⟩ :
        Face (boxComplex G).toPreAbstractSimplicialComplex) ≤ bipToBox p :=
    le_bipToBox.2 ⟨fun v hv => h₁ (Finset.mem_image_of_mem _ hv),
      fun v hv => h₂ (Finset.mem_image_of_mem _ hv)⟩
  let r : {p : bipCells G.Adj // (⟨σ, hne, hadj, ⟨x, hx⟩, ⟨y, hy⟩⟩ :
      Face (boxComplex G).toPreAbstractSimplicialComplex) ≤ bipToBox p} →o
      {p : bipCells G.Adj // (⟨σ, hne, hadj, ⟨x, hx⟩, ⟨y, hy⟩⟩ :
        Face (boxComplex G).toPreAbstractSimplicialComplex) ≤ bipToBox p} :=
    { toFun := fun p => ⟨⟨(⟨pick L p.1.1.1.1, pick_nonempty p.1.1.1.2⟩,
          ⟨pick R p.1.1.2.1, pick_nonempty p.1.1.2.2⟩), fun a ha b hb =>
          p.1.2 a (pick_subset (hfib p).1 ha) b (pick_subset (hfib p).2 hb)⟩,
          hmem (subset_pick _ _) (subset_pick _ _)⟩
      monotone' := fun p q h => ⟨pick_mono L h.1, pick_mono R h.2⟩ }
  have hx' : x ∈ CN L := hCN.2 fun a ha => by obtain ⟨a, ha', rfl⟩ := hL ha; exact hx a ha'
  have hy' : y ∈ CN R := hCN.2 fun a ha => by obtain ⟨a, ha', rfl⟩ := hR ha; exact hy a ha'
  have h₀ : ∀ a ∈ pick L (CN R), ∀ b ∈ pick R (CN L), G.Adj a b := by
    rcases L.eq_empty_or_nonempty with h | h <;> rcases R.eq_empty_or_nonempty with h' | h'
    · exfalso
      obtain ⟨z, hz⟩ := hne
      induction z using Shores.rec' with
      | hl v => exact Finset.notMem_empty v.1 (h ▸ Finset.mem_image_of_mem _ (mem_left.2 hz))
      | hr v => exact Finset.notMem_empty v.1 (h' ▸ Finset.mem_image_of_mem _ (mem_right.2 hz))
    · rw [h, pick_empty, pick_of_nonempty h']
      exact fun a ha b hb => (hCN.1 ha b hb).symm
    · rw [h', pick_empty, pick_of_nonempty h]
      exact fun a ha b hb => hCN.1 hb a ha
    · rw [pick_of_nonempty h, pick_of_nonempty h']
      exact hLR
  let p₀ : {p : bipCells G.Adj // (⟨σ, hne, hadj, ⟨x, hx⟩, ⟨y, hy⟩⟩ :
        Face (boxComplex G).toPreAbstractSimplicialComplex) ≤ bipToBox p} :=
    ⟨⟨(⟨pick L (CN R), pick_nonempty ⟨y, hy'⟩⟩, ⟨pick R (CN L), pick_nonempty ⟨x, hx'⟩⟩), h₀⟩,
      hmem (subset_pick _ _) (subset_pick _ _)⟩
  refine ⟨r, OrderHom.const _ p₀, p₀, fun p => ?_, fun p => ?_, le_rfl⟩
  · exact ⟨pick_subset (hfib p).1, pick_subset (hfib p).2⟩
  · exact ⟨pick_mono L fun a ha => hCN.2 fun b hb => (p.1.2 a ha b ((hfib p).2 hb)).symm,
      pick_mono R fun b hb => hCN.2 fun a ha => p.1.2 a ((hfib p).1 ha) b hb⟩

instance {W : Type*} [Finite W] : Finite (Shores W) := inferInstanceAs (Finite (W ⊕ W))

instance [Finite V] : Finite (Face (boxComplex G).toPreAbstractSimplicialComplex) :=
  Subtype.finite

variable (G) in
/-- The order complex of the poset of complete bipartite subgraphs of a finite graph `G` is
`ℤ/2`-homotopy equivalent to the box complex `B(G)`. -/
theorem nonempty_equivariantHomotopyEquiv_bip_boxComplex [Finite V] :
    Nonempty (EquivariantHomotopyEquiv ℤˣ (orderComplex (bipCells G.Adj)).Realization
      (boxComplex G).Realization) := by
  obtain ⟨e₁⟩ := nonempty_equivariantHomotopyEquiv_of_fiber_ge (G := ℤˣ)
    (eq_one_of_smul_face_le eq_one_of_map_eq_boxComplex) (bipToBox (G := G)) bipToBox_smul
    fun σ => (hasZigzag_bipToBox σ).contractibleSpace
  obtain ⟨e₂⟩ := nonempty_equivariantHomotopyEquiv_face (G := ℤˣ) (boxComplex G)
  exact ⟨e₁.trans e₂.symm⟩

end BoxComplex

/-! ### Every free complex is a box complex up to homotopy -/

section Universal

private theorem realizationMap_orderIso_symm_apply {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [DecidableEq P] [DecidableEq Q] (E : P ≃o Q) (x : (orderComplex P).Realization) :
    (orderComplexMap (E.symm : Q →o P)).realizationMap
      ((orderComplexMap (E : P →o Q)).realizationMap x) = x := by
  refine Subtype.ext ?_
  rw [SimplicialMap.realizationMap_val, SimplicialMap.realizationMap_val, ← Finsupp.mapDomain_comp,
    show ⇑(orderComplexMap (E.symm : Q →o P)) ∘ ⇑(orderComplexMap (E : P →o Q)) = id from
      funext fun p => by
        rw [Function.comp_apply, orderComplexMap_apply, orderComplexMap_apply]
        exact E.symm_apply_apply p,
    Finsupp.mapDomain_id]

private theorem realizationMap_orderComplexMap_smul {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [DecidableEq P] [DecidableEq Q] [MulAction ℤˣ Q] [CovariantClass ℤˣ Q (· • ·) (· ≤ ·)]
    (a : P →o P) (f : P →o Q) (hf : ∀ p, f (a p) = (-1 : ℤˣ) • f p)
    (x : (orderComplex P).Realization) :
    (orderComplexMap f).realizationMap ((orderComplexMap a).realizationMap x) =
      (-1 : ℤˣ) • (orderComplexMap f).realizationMap x := by
  refine Subtype.ext ?_
  rw [SimplicialMap.realizationMap_val, SimplicialMap.realizationMap_val,
    realizationMulAction_smul_val, SimplicialMap.realizationMap_val, ← Finsupp.mapDomain_comp,
    ← Finsupp.mapDomain_comp]
  congr 1
  funext p
  simp only [Function.comp_apply, orderComplexMap_apply, hf]

/-- `Hom(K₂, G)` with the exchange of the two vertices of `K₂` is the order complex of the poset of
complete bipartite subgraphs with the exchange of the two sets. -/
theorem nonempty_equivariantHomotopyEquiv_homInv_bip [Fintype V] :
    Nonempty (EquivariantHomotopyEquiv ℤˣ (HomInv (swapInvolution 0) G.Adj)
      (orderComplex (bipCells G.Adj)).Realization) := by
  classical
  let E := HomCell.edgeIso G.Adj
  let φ := orderComplexMap (E : HomCell (⊤ : SimpleGraph (Fin 2)).Adj G.Adj →o bipCells G.Adj)
  let ψ := orderComplexMap (E.symm : bipCells G.Adj →o HomCell (⊤ : SimpleGraph (Fin 2)).Adj G.Adj)
  let h : HomInvCells (swapInvolution 0) G.Adj ≃ₜ (orderComplex (bipCells G.Adj)).Realization :=
    { toFun := φ.realizationMap
      invFun := ψ.realizationMap
      left_inv := realizationMap_orderIso_symm_apply E
      right_inv := realizationMap_orderIso_symm_apply E.symm
      continuous_toFun := φ.realizationMap.continuous
      continuous_invFun := ψ.realizationMap.continuous }
  have hs (x) : h ((-1 : ℤˣ) • x) = (-1 : ℤˣ) • h x := by
    rw [HomInvCells.neg_one_smul]
    refine Eq.trans ?_ (realizationMap_orderComplexMap_smul
      (HomCell.comap (s := G.Adj) (swapInvolution 0).toRelHom)
      (E : HomCell (⊤ : SimpleGraph (Fin 2)).Adj G.Adj →o bipCells G.Adj)
      (fun p => (bip_neg_one_smul (E p)).symm) (HomInvCells.toRealization _ x))
    refine congrArg φ.realizationMap (Subtype.ext ?_)
    refine (@SimplicialMap.realizationMap_val _ _ (_) _ _ _ _).trans
      (Eq.trans ?_ (@SimplicialMap.realizationMap_val _ _ (_) _ _ _ _).symm)
    exact congrArg (Finsupp.mapDomain · x.1)
      ((@coe_orderComplexMap _ _ _ _ (_) _).trans (@coe_orderComplexMap _ _ _ _ (_) _).symm)
  refine ⟨(HomInvCells.homInvEquiv (swapInvolution 0) G.Adj).symm.trans
    (.ofEquivariantHomeomorph ⟨h, fun g x => ?_⟩)⟩
  rcases Int.units_eq_one_or g with rfl | rfl
  · simp only [one_smul]
  · exact hs x

/-- **The box complex and the neighborhood complex** (P. Csorba, *Homotopy types of box complexes*,
Remark after Lemma 2): `B(G)` is homotopy equivalent to `N(G)` for every finite graph `G`. -/
theorem nonempty_homotopyEquiv_boxComplex_neighborhoodPre [Finite V] :
    Nonempty ((boxComplex G).Realization ≃ₕ Nerve.Poly (neighborhoodPre G)) := by
  classical
  obtain ⟨e₁⟩ := nonempty_equivariantHomotopyEquiv_bip_boxComplex G
  obtain ⟨e₂, -⟩ := exists_homotopyEquiv_bipFst G.Adj
  exact ⟨e₁.toHomotopyEquiv.symm.trans
    (e₂.trans (Nerve.orderComplexFaceHomeomorph (neighborhoodPre G)).toHomotopyEquiv)⟩

/-- **Every free `ℤ/2`-complex is a box complex up to homotopy** (P. Csorba, *Homotopy types of box
complexes*). Let `ℤ/2` act on a finite simplicial complex `K` such that no face is mapped to itself
by the generator. Then there is a finite graph `G` whose box complex `B(G)` is `ℤ/2`-homotopy
equivalent to `K`. -/
theorem exists_equivariantHomotopyEquiv_boxComplex {α : Type*} (K : AbstractSimplicialComplex α)
    [MulAction ℤˣ α] [K.IsSimplicialAction ℤˣ] (hK : K.faces.Finite)
    (hfree : ∀ σ ∈ K, σ.map ⟨((-1 : ℤˣ) • ·), MulAction.injective _⟩ ≠ σ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      Nonempty (EquivariantHomotopyEquiv ℤˣ K.Realization (boxComplex G).Realization) := by
  obtain ⟨n, G, ⟨e⟩⟩ := exists_equivariantHomotopyEquiv_homInv_edge K hK hfree
  obtain ⟨e₁⟩ := nonempty_equivariantHomotopyEquiv_homInv_bip (G := G)
  obtain ⟨e₂⟩ := nonempty_equivariantHomotopyEquiv_bip_boxComplex G
  exact ⟨n, G, ⟨(e.trans e₁).trans e₂⟩⟩

/-- **Every free `ℤ/2`-complex is a neighborhood complex up to homotopy** (P. Csorba, *Homotopy
types of box complexes*): under the hypotheses of `exists_equivariantHomotopyEquiv_boxComplex` there
is a finite graph `G` whose neighborhood complex `N(G)` is homotopy equivalent to `K`. -/
theorem exists_homotopyEquiv_neighborhoodPre {α : Type*} (K : AbstractSimplicialComplex α)
    [MulAction ℤˣ α] [K.IsSimplicialAction ℤˣ] (hK : K.faces.Finite)
    (hfree : ∀ σ ∈ K, σ.map ⟨((-1 : ℤˣ) • ·), MulAction.injective _⟩ ≠ σ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      Nonempty (K.Realization ≃ₕ Nerve.Poly (neighborhoodPre G)) := by
  obtain ⟨n, G, ⟨e⟩⟩ := exists_equivariantHomotopyEquiv_boxComplex K hK hfree
  obtain ⟨e'⟩ := nonempty_homotopyEquiv_boxComplex_neighborhoodPre (G := G)
  exact ⟨n, G, ⟨e.toHomotopyEquiv.trans e'⟩⟩

end Universal

/-! ### The box complex `B₀(G)` is the suspension of `B(G)` -/

section Suspension

variable (G) in
/-- The **box complex** `B₀(G)`, in which each of the two sets may be empty: the nonempty sets
`A ⊎ B` such that every vertex of `A` is adjacent to every vertex of `B`. It is the flag complex of
`BoxComplex.graph G`. -/
def boxComplexZero : AbstractSimplicialComplex (Shores V) :=
  FlagComplex.complex (BoxComplex.graph G) (by rintro (v | v) <;> trivial)

theorem mem_boxComplexZero {s : Finset (Shores V)} :
    s ∈ boxComplexZero G ↔ s.Nonempty ∧ ∀ a ∈ left s, ∀ b ∈ right s, G.Adj a b := by
  refine and_congr_right fun _ => ⟨fun h a ha b hb => h _ (mem_left.1 ha) _ (mem_right.1 hb),
    fun h x hx y hy => ?_⟩
  rcases x with x | x <;> rcases y with y | y
  · trivial
  · exact h x (mem_left.2 hx) y (mem_right.2 hy)
  · exact (h y (mem_left.2 hy) x (mem_right.2 hx)).symm
  · trivial

/-- The exchange of the two copies is a simplicial action of `ℤˣ` on `B₀(G)`. -/
instance : (boxComplexZero G).IsSimplicialAction ℤˣ where
  smul_mem g s hs := by
    classical
    rcases map_smul_eq g s with h | h <;> rw [h]
    · exact hs
    · rw [mem_boxComplexZero] at hs ⊢
      refine ⟨hs.1.image _, ?_⟩
      rw [left_image_swap, right_image_swap]
      exact fun a ha b hb => (hs.2 b hb a ha).symm

/-- The shore of a vertex, as an element of `{1, -1}`. -/
def shoreSign : Shores V → ℤˣ := Sum.elim (fun _ => 1) (fun _ => -1)

theorem shoreSign_smul (g : ℤˣ) (x : Shores V) : shoreSign (g • x) = g * shoreSign x := by
  rcases Int.units_eq_one_or g with rfl | rfl
  · rw [one_smul, one_mul]
  · rw [Shores.neg_one_smul]
    rcases x with x | x
    · rfl
    · exact (by decide : (1 : ℤˣ) = -1 * -1)

/-- A face of `B₀(G)` has vertices on both shores or on only one. -/
theorem shoreSign_eq_of_not {s : Finset (Shores V)}
    (h : ¬ ((left s).Nonempty ∧ (right s).Nonempty)) {x y : Shores V} (hx : x ∈ s) (hy : y ∈ s) :
    shoreSign x = shoreSign y := by
  rcases x with x | x <;> rcases y with y | y
  · rfl
  · exact absurd ⟨⟨x, mem_left.2 hx⟩, ⟨y, mem_right.2 hy⟩⟩ h
  · exact absurd ⟨⟨y, mem_left.2 hy⟩, ⟨x, mem_right.2 hx⟩⟩ h
  · rfl

/-- A face of `B₀(G)` with vertices on both shores as a complete bipartite subgraph. -/
def toBip (σ : Face (boxComplexZero G).toPreAbstractSimplicialComplex)
    (h : (left σ.1).Nonempty ∧ (right σ.1).Nonempty) : bipCells G.Adj :=
  ⟨(⟨left σ.1, h.1⟩, ⟨right σ.1, h.2⟩), (mem_boxComplexZero.1 σ.2).2⟩

/-- A complete bipartite subgraph as a face of `B₀(G)`. -/
def ofBip (p : bipCells G.Adj) : Face (boxComplexZero G).toPreAbstractSimplicialComplex :=
  ⟨mk p.1.1.1 p.1.2.1, mem_boxComplexZero.2 ⟨mk_nonempty_of_right p.1.2.2, by
    rw [left_mk, right_mk]
    exact p.2⟩⟩

/-- The map from the face poset of `B₀(G)` that sends a face with vertices on only one shore to
this shore, and any other face to itself. -/
def zeroToLex : Face (boxComplexZero G).toPreAbstractSimplicialComplex →o
    DiscretePoset ℤˣ ⊕ₗ bipCells G.Adj where
  toFun σ := open Classical in
    if h : (left σ.1).Nonempty ∧ (right σ.1).Nonempty then toLex (Sum.inr (toBip σ h))
    else toLex (Sum.inl (.of (shoreSign (mem_boxComplexZero.1 σ.2).1.choose)))
  monotone' σ τ hστ := by
    have h' (hσ : (left σ.1).Nonempty ∧ (right σ.1).Nonempty) :
        (left τ.1).Nonempty ∧ (right τ.1).Nonempty :=
      ⟨hσ.1.mono (left_mono hστ), hσ.2.mono (right_mono hστ)⟩
    by_cases hσ : (left σ.1).Nonempty ∧ (right σ.1).Nonempty
    · simp only [dite_eq_left hσ, dite_eq_left (h' hσ)]
      exact Sum.Lex.inr_le_inr_iff.2 ⟨left_mono hστ, right_mono hστ⟩
    · by_cases hτ : (left τ.1).Nonempty ∧ (right τ.1).Nonempty
      · simp only [dite_eq_right hσ, dite_eq_left hτ]
        exact Sum.Lex.inl_le_inr _ _
      · simp only [dite_eq_right hσ, dite_eq_right hτ]
        exact Sum.Lex.inl_le_inl_iff.2 (shoreSign_eq_of_not hτ
          (hστ (mem_boxComplexZero.1 σ.2).1.choose_spec) (mem_boxComplexZero.1 τ.2).1.choose_spec)

theorem zeroToLex_of_both (σ : Face (boxComplexZero G).toPreAbstractSimplicialComplex)
    (h : (left σ.1).Nonempty ∧ (right σ.1).Nonempty) :
    zeroToLex σ = toLex (Sum.inr (toBip σ h)) := dite_eq_left h

theorem zeroToLex_of_mem (σ : Face (boxComplexZero G).toPreAbstractSimplicialComplex)
    (h : ¬ ((left σ.1).Nonempty ∧ (right σ.1).Nonempty)) {x : Shores V} (hx : x ∈ σ.1) :
    zeroToLex σ = toLex (Sum.inl (.of (shoreSign x))) :=
  (dite_eq_right h).trans (congrArg (fun a => toLex (Sum.inl (DiscretePoset.of a)))
    (shoreSign_eq_of_not h (mem_boxComplexZero.1 σ.2).1.choose_spec hx))

theorem inl_le_zeroToLex {ε : ℤˣ} {σ : Face (boxComplexZero G).toPreAbstractSimplicialComplex} :
    toLex (Sum.inl (.of ε)) ≤ zeroToLex σ ↔ ∃ x ∈ σ.1, shoreSign x = ε := by
  by_cases h : (left σ.1).Nonempty ∧ (right σ.1).Nonempty
  · rw [zeroToLex_of_both σ h]
    refine iff_of_true (Sum.Lex.inl_le_inr _ _) ?_
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact ⟨_, mem_left.1 h.1.choose_spec, rfl⟩
    · exact ⟨_, mem_right.1 h.2.choose_spec, rfl⟩
  · obtain ⟨x, hx⟩ := (mem_boxComplexZero.1 σ.2).1
    rw [zeroToLex_of_mem σ h hx, Sum.Lex.inl_le_inl_iff]
    exact ⟨fun h => ⟨x, hx, h.symm⟩,
      fun ⟨y, hy, he⟩ => (he.symm.trans (shoreSign_eq_of_not h hy hx) : ε = shoreSign x)⟩

theorem inr_le_zeroToLex {p : bipCells G.Adj}
    {σ : Face (boxComplexZero G).toPreAbstractSimplicialComplex} :
    toLex (Sum.inr p) ≤ zeroToLex σ ↔ ofBip p ≤ σ := by
  have hb : ofBip p ≤ σ ↔ p.1.1.1 ⊆ left σ.1 ∧ p.1.2.1 ⊆ right σ.1 := by
    refine shores_subset_iff.trans ?_
    simp [ofBip, Finset.subset_iff]
  rw [hb]
  by_cases h : (left σ.1).Nonempty ∧ (right σ.1).Nonempty
  · rw [zeroToLex_of_both σ h, Sum.Lex.inr_le_inr_iff]
    rfl
  · obtain ⟨x, hx⟩ := (mem_boxComplexZero.1 σ.2).1
    rw [zeroToLex_of_mem σ h hx]
    refine iff_of_false Sum.Lex.not_inr_le_inl fun h' => h ?_
    exact ⟨p.1.1.2.mono h'.1, p.1.2.2.mono h'.2⟩

theorem zeroToLex_smul (g : ℤˣ) (σ : Face (boxComplexZero G).toPreAbstractSimplicialComplex) :
    zeroToLex (g • σ) = g • zeroToLex σ := by
  classical
  have hmem {x : Shores V} (hx : x ∈ σ.1) : g • x ∈ (g • σ).1 := Finset.mem_map_of_mem _ hx
  by_cases h : (left σ.1).Nonempty ∧ (right σ.1).Nonempty
  · rw [zeroToLex_of_both σ h]
    rcases Int.units_eq_one_or g with rfl | rfl
    · rw [one_smul, one_smul, zeroToLex_of_both σ h]
    · have hσ : ((-1 : ℤˣ) • σ).1 = σ.1.image swap := by
        change σ.1.map _ = _
        rw [Finset.map_eq_image]
        exact Finset.image_congr fun x _ => Shores.neg_one_smul x
      have hl : left ((-1 : ℤˣ) • σ).1 = right σ.1 := by rw [hσ, left_image_swap]
      have hr : right ((-1 : ℤˣ) • σ).1 = left σ.1 := by rw [hσ, right_image_swap]
      rw [zeroToLex_of_both _ ⟨hl ▸ h.2, hr ▸ h.1⟩, smul_toLex_inr, bip_neg_one_smul]
      refine congrArg (fun p => toLex (Sum.inr p)) (Subtype.ext (Prod.ext ?_ ?_))
      · exact Subtype.ext hl
      · exact Subtype.ext hr
  · obtain ⟨x, hx⟩ := (mem_boxComplexZero.1 σ.2).1
    have h' : ¬ ((left (g • σ).1).Nonempty ∧ (right (g • σ).1).Nonempty) := by
      rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      obtain ⟨y, hy, hya⟩ := Finset.mem_map.1 (mem_left.1 ha)
      obtain ⟨z, hz, hzb⟩ := Finset.mem_map.1 (mem_right.1 hb)
      have h₁ := shoreSign_smul g y
      have h₂ := shoreSign_smul g z
      rw [shoreSign_eq_of_not h hy hz, ← h₂] at h₁
      have h₃ : shoreSign (inl a) = shoreSign (inr b) := by rw [← hya, ← hzb]; exact h₁
      exact absurd h₃ (by decide : (1 : ℤˣ) ≠ -1)
    rw [zeroToLex_of_mem σ h hx, zeroToLex_of_mem _ h' (hmem hx), smul_toLex_inl, shoreSign_smul]
    rfl

/-- The upper fibers of `zeroToLex` are contractible. -/
theorem contractibleSpace_zeroToLex [Finite V] [Nonempty V]
    (y : DiscretePoset ℤˣ ⊕ₗ bipCells G.Adj) :
    ContractibleSpace (orderComplex {σ : Face (boxComplexZero G).toPreAbstractSimplicialComplex //
      y ≤ zeroToLex σ}).Realization := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨y, rfl⟩ := toLex.surjective y
  rcases y with ε | p
  · have hface {s : Finset (Shores V)} (hs : s.Nonempty) (h : ∀ x ∈ s, shoreSign x = ε) :
        s ∈ boxComplexZero G := mem_boxComplexZero.2 ⟨hs, fun a ha b hb =>
      absurd ((h _ (mem_left.1 ha)).trans (h _ (mem_right.1 hb)).symm)
        (by decide : (1 : ℤˣ) ≠ -1)⟩
    let r : {σ : Face (boxComplexZero G).toPreAbstractSimplicialComplex //
        toLex (Sum.inl ε) ≤ zeroToLex σ} →o
        {σ : Face (boxComplexZero G).toPreAbstractSimplicialComplex //
          toLex (Sum.inl ε) ≤ zeroToLex σ} :=
      { toFun := fun σ => ⟨⟨σ.1.1.filter fun x => shoreSign x = ε, hface
            (Finset.filter_nonempty_iff.2 (inl_le_zeroToLex.1 σ.2))
            fun x hx => (Finset.mem_filter.1 hx).2⟩, inl_le_zeroToLex.2 (by
              obtain ⟨x, hx, he⟩ := inl_le_zeroToLex.1 σ.2
              exact ⟨x, Finset.mem_filter.2 ⟨hx, he⟩, he⟩)⟩
        monotone' := fun _ _ h => Finset.filter_subset_filter _ h }
    have hne : ∃ x : Shores V, shoreSign x = ε := by
      obtain ⟨v⟩ := ‹Nonempty V›
      rcases Int.units_eq_one_or ε with h | h
      · exact ⟨inl v, h.symm⟩
      · exact ⟨inr v, h.symm⟩
    let p₀ : {σ : Face (boxComplexZero G).toPreAbstractSimplicialComplex //
        toLex (Sum.inl ε) ≤ zeroToLex σ} :=
      ⟨⟨Finset.univ.filter fun x => shoreSign x = ε, hface (by
          obtain ⟨x, hx⟩ := hne
          exact ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩⟩)
          fun x hx => (Finset.mem_filter.1 hx).2⟩, inl_le_zeroToLex.2 (by
            obtain ⟨x, hx⟩ := hne
            exact ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩, hx⟩)⟩
    exact PaperLib.AbstractSimplicialComplex.contractibleSpace_realization_orderComplex_of_zigzag
      r (OrderHom.const _ p₀) p₀ (fun σ => Finset.filter_subset _ _)
      (fun σ => Finset.filter_subset_filter _ (Finset.subset_univ _)) le_rfl
  · exact contractibleSpace_fiber_of_least _ _ (ofBip p) (inr_le_zeroToLex.2 le_rfl)
      fun σ hσ => inr_le_zeroToLex.1 hσ

instance finite_lex {P Q : Type*} [Finite P] [Finite Q] : Finite (P ⊕ₗ Q) :=
  inferInstanceAs (Finite (P ⊕ Q))

variable (G) in
/-- **The box complex `B₀(G)` is the suspension of `B(G)`** (P. Csorba, *Homotopy types of box
complexes*, Section 3): for a finite graph `G` with a vertex, `B₀(G)` is `ℤ/2`-homotopy equivalent
to the join of the two-point complex `ℤˣ` with `B(G)`, which is the suspension of `B(G)`. -/
theorem nonempty_equivariantHomotopyEquiv_boxComplexZero_suspension [Finite V] [Nonempty V] :
    Nonempty (EquivariantHomotopyEquiv ℤˣ (boxComplexZero G).Realization
      ((⊥ : AbstractSimplicialComplex ℤˣ).join (boxComplex G)).Realization) := by
  obtain ⟨e₁⟩ := nonempty_equivariantHomotopyEquiv_face (G := ℤˣ) (boxComplexZero G)
  obtain ⟨e₂⟩ := nonempty_equivariantHomotopyEquiv_of_fiber_ge (G := ℤˣ)
    (eq_one_of_smul_le_lex eq_one_of_smul_le_discretePoset eq_one_of_smul_bip_le)
    (zeroToLex (G := G)) zeroToLex_smul contractibleSpace_zeroToLex
  obtain ⟨e₃⟩ := nonempty_equivariantHomotopyEquiv_of_fiber_ge (G := ℤˣ)
    (eq_one_of_smul_le_lex eq_one_of_smul_le_discretePoset
      (eq_one_of_smul_face_le eq_one_of_map_eq_boxComplex))
    (lexMapRight (DiscretePoset ℤˣ) (bipToBox (G := G))) (lexMapRight_smul _ bipToBox_smul)
    (contractibleSpace_lexMapRight _ fun σ => (hasZigzag_bipToBox σ).contractibleSpace)
  obtain ⟨e₄⟩ := nonempty_equivariantHomotopyEquiv_join_below (G := ℤˣ) (K := boxComplex G)
    eq_one_of_map_eq_boxComplex
  exact ⟨((e₁.trans e₂).trans e₃).trans e₄.symm⟩

/-- The coordinate model `BoxComplex.graph G` of the box complex `B₀(G)` and the realization of
`boxComplexZero G` are homeomorphic, and the homeomorphism commutes with the involutions. -/
theorem pointsHomeomorph_symm_neg_one_smul [Fintype V] (x : (boxComplexZero G).Realization) :
    (FlagComplex.pointsHomeomorph (BoxComplex.graph G) _).symm ((-1 : ℤˣ) • x) =
      FlagComplex.flip (BoxComplex.graph G)
        ((FlagComplex.pointsHomeomorph (BoxComplex.graph G) _).symm x) := by
  classical
  have hx (z : (boxComplexZero G).Realization) :
      ((FlagComplex.pointsHomeomorph (BoxComplex.graph G) _).symm z).1 = z.1 :=
    coe_realizationHomeomorphRange_apply _ _ z
  refine Subtype.ext (funext fun v => ?_)
  rw [hx]
  change _ = ((FlagComplex.pointsHomeomorph (BoxComplex.graph G) _).symm x).1 (swap v)
  rw [hx]
  exact (SimplicialJoin.realization_smul_apply (boxComplexZero G) (-1 : ℤˣ) x v).trans
    (congrArg x.1 (Shores.neg_one_smul (W := V) v))

end Suspension

/-! ### The box complex of a cone over a graph -/

section Cone

theorem none_notMem_right {p : bipCells (coneGraph G).Adj} (h : none ∈ p.1.1.1) :
    none ∉ p.1.2.1 := fun h' => not_coneGraph_adj_none_none G (p.2 _ h _ h')

/-- A complete bipartite subgraph of the cone over `G` without the apex, as a complete bipartite
subgraph of `G`. -/
def eraseApex (p : bipCells (coneGraph G).Adj) (h₁ : none ∉ p.1.1.1) (h₂ : none ∉ p.1.2.1) :
    bipCells G.Adj :=
  ⟨(⟨p.1.1.1.eraseNone, by
      obtain ⟨a | a, ha⟩ := p.1.1.2
      · exact absurd ha h₁
      · exact ⟨a, Finset.mem_eraseNone.2 ha⟩⟩,
    ⟨p.1.2.1.eraseNone, by
      obtain ⟨a | a, ha⟩ := p.1.2.2
      · exact absurd ha h₂
      · exact ⟨a, Finset.mem_eraseNone.2 ha⟩⟩), fun a ha b hb =>
    p.2 (some a) (Finset.mem_eraseNone.1 ha) (some b) (Finset.mem_eraseNone.1 hb)⟩

/-- A complete bipartite subgraph of `G` in the cone over `G`. -/
def inCone (p : bipCells G.Adj) : bipCells (coneGraph G).Adj :=
  ⟨(⟨p.1.1.1.map .some, p.1.1.2.map⟩, ⟨p.1.2.1.map .some, p.1.2.2.map⟩), fun a ha b hb => by
    obtain ⟨a, ha', rfl⟩ := Finset.mem_map.1 ha
    obtain ⟨b, hb', rfl⟩ := Finset.mem_map.1 hb
    exact p.2 a ha' b hb'⟩

/-- The map from the complete bipartite subgraphs of the cone over `G` that sends a subgraph with
the apex in its first set to `1`, one with the apex in its second set to `-1`, and any other one to
itself. -/
def coneToLex : bipCells (coneGraph G).Adj →o bipCells G.Adj ⊕ₗ DiscretePoset ℤˣ where
  toFun p := open Classical in
    if h₁ : none ∈ p.1.1.1 then toLex (Sum.inr (.of 1))
    else if h₂ : none ∈ p.1.2.1 then toLex (Sum.inr (.of (-1)))
    else toLex (Sum.inl (eraseApex p h₁ h₂))
  monotone' p q hpq := by
    by_cases h₁ : none ∈ p.1.1.1
    · simp only [dite_eq_left h₁, dite_eq_left (hpq.1 h₁)]
      exact le_rfl
    by_cases h₂ : none ∈ p.1.2.1
    · have h₃ : none ∉ q.1.1.1 := fun h => none_notMem_right h (hpq.2 h₂)
      simp only [dite_eq_right h₁, dite_eq_left h₂, dite_eq_right h₃, dite_eq_left (hpq.2 h₂)]
      exact le_rfl
    simp only [dite_eq_right h₁, dite_eq_right h₂]
    split_ifs with h₃ h₄
    · exact Sum.Lex.inl_le_inr _ _
    · exact Sum.Lex.inl_le_inr _ _
    · exact Sum.Lex.inl_le_inl_iff.2 ⟨Finset.eraseNone.monotone hpq.1,
        Finset.eraseNone.monotone hpq.2⟩

theorem coneToLex_of_left {p : bipCells (coneGraph G).Adj} (h : none ∈ p.1.1.1) :
    coneToLex p = toLex (Sum.inr (.of 1)) := dite_eq_left h

theorem coneToLex_of_right {p : bipCells (coneGraph G).Adj} (h : none ∈ p.1.2.1) :
    coneToLex p = toLex (Sum.inr (.of (-1))) :=
  (dite_eq_right fun h' => none_notMem_right h' h).trans (dite_eq_left h)

theorem coneToLex_of_not {p : bipCells (coneGraph G).Adj} (h₁ : none ∉ p.1.1.1)
    (h₂ : none ∉ p.1.2.1) : coneToLex p = toLex (Sum.inl (eraseApex p h₁ h₂)) :=
  (dite_eq_right h₁).trans (dite_eq_right h₂)

theorem coneToLex_smul (g : ℤˣ) (p : bipCells (coneGraph G).Adj) :
    coneToLex (g • p) = g • coneToLex p := by
  rcases Int.units_eq_one_or g with rfl | rfl
  · rw [one_smul, one_smul]
  rw [bip_neg_one_smul]
  by_cases h₁ : none ∈ p.1.1.1
  · rw [coneToLex_of_left h₁, coneToLex_of_right (p := bipFlip _ p) h₁]
    rfl
  by_cases h₂ : none ∈ p.1.2.1
  · rw [coneToLex_of_right h₂, coneToLex_of_left (p := bipFlip _ p) h₂]
    rfl
  rw [coneToLex_of_not h₁ h₂, coneToLex_of_not (p := bipFlip _ p) h₂ h₁, smul_toLex_inl,
    bip_neg_one_smul]
  rfl

theorem coneToLex_le_inr_one {p : bipCells (coneGraph G).Adj} :
    coneToLex p ≤ toLex (Sum.inr (.of 1)) ↔ none ∉ p.1.2.1 := by
  by_cases h₁ : none ∈ p.1.1.1
  · rw [coneToLex_of_left h₁]
    exact iff_of_true le_rfl (none_notMem_right h₁)
  by_cases h₂ : none ∈ p.1.2.1
  · rw [coneToLex_of_right h₂, Sum.Lex.inr_le_inr_iff]
    exact iff_of_false (by decide : (-1 : ℤˣ) ≠ 1) (not_not_intro h₂)
  · rw [coneToLex_of_not h₁ h₂]
    exact iff_of_true (Sum.Lex.inl_le_inr _ _) h₂

theorem coneToLex_le_inl {p : bipCells (coneGraph G).Adj} {q : bipCells G.Adj} :
    coneToLex p ≤ toLex (Sum.inl q) ↔ p ≤ inCone q := by
  have hn {S : Finset V} : none ∉ S.map .some := by simp
  by_cases h₁ : none ∈ p.1.1.1
  · rw [coneToLex_of_left h₁]
    exact iff_of_false Sum.Lex.not_inr_le_inl fun h => hn (h.1 h₁)
  by_cases h₂ : none ∈ p.1.2.1
  · rw [coneToLex_of_right h₂]
    exact iff_of_false Sum.Lex.not_inr_le_inl fun h => hn (h.2 h₂)
  rw [coneToLex_of_not h₁ h₂, Sum.Lex.inl_le_inl_iff]
  have key {S : Finset (Option V)} {T : Finset V} (h : none ∉ S) :
      S.eraseNone ⊆ T ↔ S ⊆ T.map .some := by
    refine ⟨fun h' x hx => ?_, fun h' x hx => ?_⟩
    · rcases x with _ | x
      · exact absurd hx h
      · exact Finset.mem_map_of_mem _ (h' (Finset.mem_eraseNone.2 hx))
    · simpa using h' (Finset.mem_eraseNone.1 hx)
  exact and_congr (key h₁) (key h₂)

/-- The subgraphs of the cone over `G` without the apex in the second set have a contractible order
complex. -/
theorem contractibleSpace_coneToLex_one [Finite V] [Nonempty V] :
    ContractibleSpace (orderComplex {p : bipCells (coneGraph G).Adj //
      coneToLex p ≤ toLex (Sum.inr (.of 1))}).Realization := by
  classical
  have := Fintype.ofFinite V
  have hadj {p : bipCells (coneGraph G).Adj} (h : none ∉ p.1.2.1) :
      ∀ b ∈ p.1.2.1, (coneGraph G).Adj none b := by
    rintro (_ | b) hb
    · exact absurd hb h
    · trivial
  have hp (p : {p : bipCells (coneGraph G).Adj // coneToLex p ≤ toLex (Sum.inr (.of 1))}) :
      none ∉ p.1.1.2.1 := coneToLex_le_inr_one.1 p.2
  let f₁ : {p : bipCells (coneGraph G).Adj // coneToLex p ≤ toLex (Sum.inr (.of 1))} →o
      {p : bipCells (coneGraph G).Adj // coneToLex p ≤ toLex (Sum.inr (.of 1))} :=
    { toFun := fun p => ⟨⟨(⟨insert none p.1.1.1.1, Finset.insert_nonempty _ _⟩, p.1.1.2),
          fun a ha b hb => by
            rcases Finset.mem_insert.1 ha with rfl | ha
            · exact hadj (hp p) b hb
            · exact p.1.2 a ha b hb⟩, coneToLex_le_inr_one.2 (hp p)⟩
      monotone' := fun p q h => ⟨Finset.insert_subset_insert _ h.1, h.2⟩ }
  let f₂ : {p : bipCells (coneGraph G).Adj // coneToLex p ≤ toLex (Sum.inr (.of 1))} →o
      {p : bipCells (coneGraph G).Adj // coneToLex p ≤ toLex (Sum.inr (.of 1))} :=
    { toFun := fun p => ⟨⟨(⟨{none}, Finset.singleton_nonempty _⟩, p.1.1.2),
          fun a ha b hb => by
            rw [Finset.mem_singleton.1 ha]
            exact hadj (hp p) b hb⟩,
          coneToLex_le_inr_one.2 (hp p)⟩
      monotone' := fun p q h => ⟨le_rfl, h.2⟩ }
  let p₀ : {p : bipCells (coneGraph G).Adj // coneToLex p ≤ toLex (Sum.inr (.of 1))} :=
    ⟨⟨(⟨{none}, Finset.singleton_nonempty _⟩,
        ⟨Finset.univ.map .some, Finset.univ_nonempty.map⟩), fun a ha b hb => by
          obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 hb
          rw [Finset.mem_singleton.1 ha]
          trivial⟩, coneToLex_le_inr_one.2 (by simp)⟩
  refine Nerve.contractibleSpace_realization_orderComplex_of_zigzag' f₁ f₂ p₀
    (fun p => ⟨Finset.subset_insert _ _, le_rfl⟩)
    (fun p => ⟨Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _), le_rfl⟩)
    (fun p => ⟨le_rfl, fun x hx => ?_⟩)
  rcases x with _ | x
  · exact absurd hx (hp p)
  · exact Finset.mem_map_of_mem _ (Finset.mem_univ x)

/-- The lower fibers of `coneToLex` are contractible. -/
theorem contractibleSpace_coneToLex [Finite V] [Nonempty V]
    (y : bipCells G.Adj ⊕ₗ DiscretePoset ℤˣ) :
    ContractibleSpace (orderComplex {p : bipCells (coneGraph G).Adj //
      coneToLex p ≤ y}).Realization := by
  classical
  obtain ⟨y, rfl⟩ := toLex.surjective y
  rcases y with q | ε
  · exact Nerve.contractibleSpace_realization_orderComplex_of_forall_le
      ⟨inCone q, coneToLex_le_inl.2 le_rfl⟩ fun p => coneToLex_le_inl.1 p.2
  rcases Int.units_eq_one_or ε with h | h
  · rw [show ε = DiscretePoset.of 1 from h]
    exact contractibleSpace_coneToLex_one
  · rw [show ε = DiscretePoset.of (-1) from h]
    have hflip {p : bipCells (coneGraph G).Adj} {δ : ℤˣ}
        (h : coneToLex p ≤ toLex (Sum.inr (.of δ))) :
        coneToLex (bipFlip _ p) ≤ toLex (Sum.inr (.of (-δ))) := by
      rw [← bip_neg_one_smul, coneToLex_smul]
      refine (smul_le_smul_of_covariant (-1 : ℤˣ) h).trans_eq ?_
      exact congrArg (fun a => toLex (Sum.inr (DiscretePoset.of a))) (neg_one_mul δ)
    let e : {p : bipCells (coneGraph G).Adj // coneToLex p ≤ toLex (Sum.inr (.of 1))} ≃o
        {p : bipCells (coneGraph G).Adj // coneToLex p ≤ toLex (Sum.inr (.of (-1)))} :=
      { toFun := fun p => ⟨bipFlip _ p.1, hflip p.2⟩
        invFun := fun p => ⟨bipFlip _ p.1, by simpa only [neg_neg] using hflip p.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := (bipFlip _).map_rel_iff }
    have := contractibleSpace_coneToLex_one (G := G)
    exact (Nerve.orderComplexHomeomorphOfOrderIso e).symm.contractibleSpace

variable (G) in
/-- **The box complex of a cone is a suspension** (P. Csorba, *Homotopy types of box complexes*,
Section 7): if `G⁺` is the graph obtained from a finite graph `G` with a vertex by adding a vertex
adjacent to all vertices of `G`, then `B(G⁺)` is `ℤ/2`-homotopy equivalent to the join of the
two-point complex `ℤˣ` with `B(G)`, which is the suspension of `B(G)`. -/
theorem nonempty_equivariantHomotopyEquiv_boxComplex_coneGraph [Finite V] [Nonempty V] :
    Nonempty (EquivariantHomotopyEquiv ℤˣ (boxComplex (coneGraph G)).Realization
      ((⊥ : AbstractSimplicialComplex ℤˣ).join (boxComplex G)).Realization) := by
  have : Finite (NonemptyFinset V) := Subtype.finite
  obtain ⟨e₁⟩ := nonempty_equivariantHomotopyEquiv_bip_boxComplex (coneGraph G)
  obtain ⟨e₂⟩ := nonempty_equivariantHomotopyEquiv_of_fiber_le (G := ℤˣ)
    (eq_one_of_smul_le_lex eq_one_of_smul_bip_le eq_one_of_smul_le_discretePoset)
    (coneToLex (G := G)) coneToLex_smul contractibleSpace_coneToLex
  obtain ⟨e₃⟩ := nonempty_equivariantHomotopyEquiv_of_fiber_ge (G := ℤˣ)
    (eq_one_of_smul_le_lex (eq_one_of_smul_face_le eq_one_of_map_eq_boxComplex)
      eq_one_of_smul_le_discretePoset)
    (lexMapLeft (DiscretePoset ℤˣ) (bipToBox (G := G))) (lexMapLeft_smul _ bipToBox_smul)
    (contractibleSpace_lexMapLeft _ hasZigzag_bipToBox)
  obtain ⟨e₄⟩ := nonempty_equivariantHomotopyEquiv_join_above (G := ℤˣ) (K := boxComplex G)
    eq_one_of_map_eq_boxComplex
  exact ⟨((e₁.symm.trans e₂).trans e₃).trans e₄.symm⟩

end Cone

/-! ### Indices -/

section Index

theorem ind_twoPoints_le : Z2.ind (⊥ : AbstractSimplicialComplex ℤˣ).Realization ≤ 0 := by
  refine Z2.ind_realization_le_of_isFreeAction (n := 0) _
    ((isFreeAction_realization_iff _ ℤˣ).2 fun g σ hσ h => ?_) ?_
  · obtain ⟨a, rfl⟩ := TauCeti.AbstractSimplicialComplex.mem_bot.mp hσ
    rw [Finset.map_singleton, Finset.singleton_inj] at h
    exact mul_eq_right.1 h
  · refine dimension_le_iff.2 fun σ hσ => ?_
    obtain ⟨a, rfl⟩ := TauCeti.AbstractSimplicialComplex.mem_bot.mp hσ
    simp

/-- The index of a suspension exceeds the index by at most 1, with `ind ∅ = -1`. -/
theorem succ_ind_suspension_le [Finite V] :
    WithBot.succ (Z2.ind ((⊥ : AbstractSimplicialComplex ℤˣ).join (boxComplex G)).Realization) ≤
      WithBot.succ (Z2.ind (boxComplex G).Realization) + 1 := by
  refine (Z2.ind_join_succ_le _ _).trans ?_
  rw [add_comm]
  gcongr
  exact WithBot.succ_mono ind_twoPoints_le

variable (G) in
/-- `ind B₀(G) ≤ ind B(G) + 1` for a finite graph `G` with a vertex, with `ind ∅ = -1`: the lower
bound `ind B₀(G) + 1` for the chromatic number is at most the bound `ind B(G) + 2`. -/
theorem succ_ind_boxComplexZero_le [Finite V] [Nonempty V] :
    WithBot.succ (Z2.ind (boxComplexZero G).Realization) ≤
      WithBot.succ (Z2.ind (boxComplex G).Realization) + 1 := by
  obtain ⟨e⟩ := nonempty_equivariantHomotopyEquiv_boxComplexZero_suspension G
  exact (WithBot.succ_mono (Z2.ind_le_of_equivariantMap e.toFun)).trans succ_ind_suspension_le

variable (G) in
/-- `ind B(G⁺) ≤ ind B(G) + 1` for the graph `G⁺` with a further vertex adjacent to all vertices of
a finite graph `G` with a vertex, with `ind ∅ = -1`. -/
theorem succ_ind_boxComplex_coneGraph_le [Finite V] [Nonempty V] :
    WithBot.succ (Z2.ind (boxComplex (coneGraph G)).Realization) ≤
      WithBot.succ (Z2.ind (boxComplex G).Realization) + 1 := by
  obtain ⟨e⟩ := nonempty_equivariantHomotopyEquiv_boxComplex_coneGraph G
  exact (WithBot.succ_mono (Z2.ind_le_of_equivariantMap e.toFun)).trans succ_ind_suspension_le

end Index

end TopComb.Lovasz

end
