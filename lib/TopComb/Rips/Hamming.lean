module

public import TopComb.Index.CubeCarrier
public import TopComb.Index.FlagComplex
public import TopComb.Index.Use
public import TopComb.Connectivity.CliqueDegree
public import Mathlib.InformationTheory.Hamming

@[expose] public section

/-!
# The Vietoris–Rips complexes of the Hamming cube

`VR(Q_n, k)` (Definition 19 of arXiv:2604.01510, F. Frick, K. Hosseini, A. Vasileuski) is the
clique complex of the graph on `Q_n = {0, 1}ⁿ` (here `Fin n → Bool`) joining two words at Hamming
distance at most `k`: `HammingVR.vr n k`, for all `n` and `k`. For `n ≤ k` it is a simplex
(`connGE_vr_of_le`). For `k < n` the complement `x ↦ x̄` is a free involution; then `vr n k` is
the flag complex `TopComb.FlagComplex.complex` of the data `HammingVR.data n k hk`
(`HammingVR.complex`, equal to `vr n k` by `complex_eq_vr`), with the induced involution
`HammingVR.action` of its realization (`action_apply`).

* `HammingVR.carrier hk F`: for a face `F` of the cube `[-1, 1]ⁿ` (`TopComb.Polytope.CubeFace`),
  the polyhedron in `|VR(Q_n, k)|` of the full subcomplex on the vertices of `F`
  (`HammingVR.vertices`, the words `x` with `x j = true` iff `F j = 1` on the fixed coordinates;
  `HammingVR.toCube_mem_toSet_iff`). The carriers are monotone (`carrier_mono`) and
  `action (carrier F) ⊆ carrier (-F)` (`image_action_carrier`).
* Every vertex of `F` has `∑_{k < i ≤ dim F} C(dim F, i)` vertices of `F` at distance more than
  `k` (`card_far_vertices`), and `F` has `2^{dim F}` vertices (`card_vertices`).
* `connGE_carrier`: for `k < dim F` the carrier of `F` is `(⌈2^{dim F} / (2Δ)⌉ - 2)`-connected,
  `Δ = ∑_{k < i ≤ dim F} C(dim F, i)`, by `TopComb.connGE_cliqueCx_of_nonAdj_card_le`; for
  `dim F ≤ k` it is contractible (`connGE_carrier_of_dim_le`).
* `connGE_realization`: **Theorem 21 of arXiv:2604.01510** (Bendersky–Grbić, arXiv:2311.06407):
  for `k < n`, `|VR(Q_n, k)|` is `(⌈α_{n,k}⌉ - 2)`-connected, where
  `α_{n,k} = 2^{n-1} / ∑_{k < i ≤ n} C(n, i)`; `connGE_realization_of_le`: the printed form, every
  integer `m ≤ α_{n,k} - 2` is a lower bound.
* `coindexGE_of_connGE_carrier`: if the carriers of the faces of dimension at most `t < n` are
  `(dim F - 1)`-connected, the involution has coindex at least `t`
  (`TopComb.Polytope.coindexGE_of_cubeCarrier`).
-/

noncomputable section

open Finset

namespace TopComb

/-! ### The involution of a flag complex -/

namespace FlagComplex

variable {V : Type*} {G : Data V}

/-- The induced involution moves supports by the involution of the vertices. -/
theorem support_action (h : Refl G) (y : (complex G h).Realization) :
    (action h y).1.support = y.1.support.map G.s.toEmbedding := by
  classical
  change ((deck h).realizationMap y).1.support = _
  rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val]
  change (Finsupp.mapDomain G.s y.1).support = _
  rw [Finsupp.mapDomain_support_of_injective G.s.injective, map_eq_image]
  rfl

end FlagComplex

namespace HammingVR

open Polytope Polytope.CubeFace

variable {n k : ℕ}

/-- The complement `x ↦ x̄` of words. -/
def compl (n : ℕ) : Equiv.Perm (Fin n → Bool) :=
  Function.Involutive.toPerm (fun x j => !x j) fun x => funext fun j => Bool.not_not (x j)

@[simp] theorem compl_apply (x : Fin n → Bool) (j : Fin n) : compl n x j = !x j := rfl

theorem hammingDist_compl_left (x y : Fin n → Bool) :
    hammingDist (compl n x) y = hammingDist x (compl n y) := by
  unfold hammingDist
  congr 1
  ext j
  cases x j <;> cases y j <;> simp

theorem hammingDist_compl (x y : Fin n → Bool) :
    hammingDist (compl n x) (compl n y) = hammingDist x y := by
  unfold hammingDist
  congr 1
  ext j
  cases x j <;> cases y j <;> simp

theorem hammingDist_self_compl (x : Fin n → Bool) : hammingDist x (compl n x) = n := by
  unfold hammingDist
  rw [filter_true_of_mem fun j _ => by rw [compl_apply]; exact Bool.ne_not.2 rfl,
    card_univ, Fintype.card_fin]

/-- `d(x̄, y) + d(x, y) = n`. -/
theorem hammingDist_compl_add (x y : Fin n → Bool) :
    hammingDist (compl n x) y + hammingDist x y = n := by
  unfold hammingDist
  have e : (univ.filter fun i => compl n x i ≠ y i) = univ.filter fun i => ¬ (x i ≠ y i) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, compl_apply]
    cases hx : x j <;> cases hy : y j <;> simp [hx, hy]
  rw [e, add_comm, card_filter_add_card_filter_not, card_univ, Fintype.card_fin]

/-- **The Vietoris–Rips complex `VR(Q_n, k)`** (Definition 19 of arXiv:2604.01510): the simplicial
complex on `{0, 1}ⁿ = Fin n → Bool` whose faces are the nonempty sets of words at pairwise Hamming
distance at most `k`. -/
def vr (n k : ℕ) : AbstractSimplicialComplex (Fin n → Bool) where
  faces := {s | s.Nonempty ∧ ∀ x ∈ s, ∀ y ∈ s, hammingDist x y ≤ k}
  isRelLowerSet_faces := fun _ ha => ⟨ha.1, fun _ hb hn =>
    ⟨hn, fun x hx y hy => ha.2 x (hb hx) y (hb hy)⟩⟩
  singleton_mem x := by simp

theorem mem_vr {s : Finset (Fin n → Bool)} :
    s ∈ vr n k ↔ s.Nonempty ∧ ∀ x ∈ s, ∀ y ∈ s, hammingDist x y ≤ k := Iff.rfl

/-- For `n ≤ k` every set of words has diameter at most `k`, so `VR(Q_n, k)` is a simplex and its
realization is `m`-connected for every `m`. -/
theorem connGE_vr_of_le (h : n ≤ k) (m : ℤ) : ConnGE (vr n k).Realization m := by
  classical
  have hc : PreAbstractSimplicialComplex.IsCone (vr n k).toPreAbstractSimplicialComplex
      (fun _ => false) :=
    ⟨(vr n k).singleton_mem _, fun σ _ => ⟨insert_nonempty _ _, fun x _ y _ =>
      (hammingDist_le_card_fintype.trans_eq (Fintype.card_fin n)).trans h⟩⟩
  have := AbstractSimplicialComplex.contractibleSpace_realization_of_isCone hc
  exact fun j _ => TopologicalSpace.IsConnBelow.of_contractibleSpace j

/-- The flag data of `VR(Q_n, k)`: words at Hamming distance at most `k`, with the complement
as involution (free for `k < n`). -/
def data (n k : ℕ) (hk : k < n) : FlagComplex.Data (Fin n → Bool) where
  R x y := hammingDist x y ≤ k
  s := compl n
  ss x := funext fun j => by simp
  symm x y h := by rwa [hammingDist_comm]
  swap x y := by rw [hammingDist_compl_left]
  noPair x h := by
    rw [hammingDist_self_compl] at h
    omega

theorem refl (hk : k < n) : FlagComplex.Refl (data n k hk) := fun x => by
  simp [data]

/-- The Vietoris–Rips complex `VR(Q_n, k)` for `k < n`, as the flag complex of `data n k hk`. -/
abbrev complex (n k : ℕ) (hk : k < n) : AbstractSimplicialComplex (Fin n → Bool) :=
  FlagComplex.complex (data n k hk) (refl hk)

theorem complex_eq_vr (hk : k < n) : complex n k hk = vr n k := rfl

/-- The involution of `|VR(Q_n, k)|` induced by the complement. -/
abbrev action (n k : ℕ) (hk : k < n) : C((complex n k hk).Realization,
    (complex n k hk).Realization) :=
  FlagComplex.action (refl hk)

theorem action_involutive (hk : k < n) : Function.Involutive (action n k hk) :=
  FlagComplex.action_involutive (refl hk)

/-- The barycentric coordinates of `ȳ` are those of `y` at the complements. -/
theorem action_apply (hk : k < n) (y : (complex n k hk).Realization) (v : Fin n → Bool) :
    (action n k hk y).1 v = y.1 (compl n v) := by
  let _ : DecidableEq (Fin n → Bool) := Classical.decEq _
  change ((FlagComplex.deck (refl hk)).realizationMap y).1 v = _
  rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val]
  have hv : v = compl n (compl n v) := funext fun j => by simp
  conv_lhs => rw [hv]
  exact Finsupp.mapDomain_apply_of_injective (compl n).injective y.1 _

/-- The graph of words at Hamming distance at most `k`. -/
def graph (n k : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj x y := x ≠ y ∧ hammingDist x y ≤ k
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [hammingDist_comm]; exact h.2⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

theorem isClique_graph_iff {s : Set (Fin n → Bool)} :
    (graph n k).IsClique s ↔ ∀ x ∈ s, ∀ y ∈ s, hammingDist x y ≤ k := by
  constructor
  · intro h x hx y hy
    by_cases hxy : x = y
    · simp [hxy]
    · exact (h hx hy hxy).2
  · intro h x hx y hy hxy
    exact ⟨hxy, h x hx y hy⟩

theorem cliqueCx_le_complex (hk : k < n) (A : Set (Fin n → Bool)) :
    CliqueConn.cliqueCx (graph n k) A ≤ (complex n k hk).toPreAbstractSimplicialComplex :=
  fun _ hσ => ⟨hσ.1, fun x hx y hy => isClique_graph_iff.1 hσ.2.2 x hx y hy⟩

theorem cliqueCx_univ (hk : k < n) :
    CliqueConn.cliqueCx (graph n k) Set.univ = (complex n k hk).toPreAbstractSimplicialComplex :=
  le_antisymm (cliqueCx_le_complex hk _) fun _ hσ =>
    ⟨hσ.1, Set.subset_univ _, isClique_graph_iff.2 fun x hx y hy => hσ.2 x hx y hy⟩

/-! ### Vertices of the faces of the cube -/

/-- The vertex of the cube `[-1, 1]ⁿ` of a word: `true ↦ 1`, `false ↦ -1`. -/
def toCube (x : Fin n → Bool) : Fin n → ℝ := fun j => if x j then 1 else -1

/-- The words that are vertices of a face. -/
def vertices (F : CubeFace n) : Finset (Fin n → Bool) :=
  univ.filter fun x => ∀ j, F j ≠ 0 → (x j = true ↔ F j = 1)

theorem mem_vertices {F : CubeFace n} {x : Fin n → Bool} :
    x ∈ vertices F ↔ ∀ j, F j ≠ 0 → (x j = true ↔ F j = 1) := by
  simp [vertices]

theorem toCube_mem_toSet_iff {F : CubeFace n} {x : Fin n → Bool} :
    toCube x ∈ F.toSet ↔ x ∈ vertices F := by
  rw [mem_vertices, mem_toSet]
  have hc : toCube x ∈ cube n := mem_cube.2 fun j => by unfold toCube; split_ifs <;> simp
  simp only [hc, true_and]
  refine forall_congr' fun j => imp_congr_right fun hj => ?_
  unfold toCube
  revert hj
  cases h : F j <;> cases x j <;> norm_num

theorem vertices_mono {F G : CubeFace n} (h : F ≤ G) : vertices F ⊆ vertices G := fun x hx => by
  rw [mem_vertices] at hx ⊢
  intro j hj
  rw [← h j hj]
  exact hx j (by rwa [h j hj])

theorem compl_mem_vertices_neg {F : CubeFace n} {x : Fin n → Bool} (hx : x ∈ vertices F) :
    compl n x ∈ vertices (-F) := by
  rw [mem_vertices] at hx ⊢
  intro j hj
  have hF0 : F j ≠ 0 := neg_apply_ne_zero.1 hj
  have := hx j hF0
  rw [compl_apply, neg_apply]
  revert this hF0
  generalize F j = a
  generalize x j = b
  cases a <;> cases b <;> decide

/-- A vertex of a face: the fixed coordinates as prescribed, the free ones `false`. -/
def baseVertex (F : CubeFace n) : Fin n → Bool := fun j => decide (F j = 1)

theorem baseVertex_mem (F : CubeFace n) : baseVertex F ∈ vertices F :=
  mem_vertices.2 fun j _ => by simp [baseVertex]

/-- The vertex `x` of the cube as a `0`-dimensional face. -/
def pointFace (x : Fin n → Bool) : CubeFace n := fun j => if x j then 1 else -1

theorem dim_pointFace (x : Fin n → Bool) : (pointFace x).dim = 0 := by
  rw [dim, Finset.card_eq_zero]
  refine Finset.eq_empty_of_forall_notMem fun j hj => ?_
  rw [mem_free] at hj
  unfold pointFace at hj
  split_ifs at hj

theorem mem_vertices_pointFace (x : Fin n → Bool) : x ∈ vertices (pointFace x) :=
  HammingVR.mem_vertices.2 fun j _ => by unfold pointFace; cases x j <;> decide

/-- The intersection of the faces `F i`, `i ∈ τ`, through a common vertex `x`: its free
coordinates are those free in every `F i`, and its other coordinates are those of `x`. -/
def meetFace {ι : Type*} (τ : Finset ι) (F : ι → CubeFace n) (x : Fin n → Bool) : CubeFace n :=
  open scoped Classical in fun j => if ∀ i ∈ τ, F i j = 0 then 0 else if x j then 1 else -1

/-- The vertices of `meetFace τ F x` are the common vertices of the faces `F i`, `i ∈ τ`, if `x` is
one of them. -/
theorem mem_vertices_meetFace {ι : Type*} {τ : Finset ι} {F : ι → CubeFace n}
    {x : Fin n → Bool} (hx : ∀ i ∈ τ, x ∈ vertices (F i)) {y : Fin n → Bool} :
    y ∈ vertices (meetFace τ F x) ↔ ∀ i ∈ τ, y ∈ vertices (F i) := by
  classical
  have hval : ∀ j, ¬ (∀ i ∈ τ, F i j = 0) → meetFace τ F x j = if x j then 1 else -1 :=
    fun j hj => by simp only [meetFace, hj, ite_false]
  have hone : ∀ b : Bool, ((if b then 1 else -1 : SignType) = 1 ↔ b = true) := by decide
  constructor
  · intro hy i hi
    rw [HammingVR.mem_vertices] at hy ⊢
    intro j hj
    have hnot : ¬ (∀ i ∈ τ, F i j = 0) := fun h => hj (h i hi)
    have h1 := hy j (by rw [hval j hnot]; split <;> decide)
    rw [hval j hnot, hone] at h1
    rw [h1]
    exact (HammingVR.mem_vertices.1 (hx i hi)) j hj
  · intro hy
    rw [HammingVR.mem_vertices]
    intro j hj
    have hnot : ¬ (∀ i ∈ τ, F i j = 0) := fun h => hj (by
      simp only [meetFace]
      split_ifs
      rfl)
    push Not at hnot
    obtain ⟨i, hi, hij⟩ := hnot
    rw [hval j (fun h => hij (h i hi)), hone]
    rw [(HammingVR.mem_vertices.1 (hy i hi)) j hij, (HammingVR.mem_vertices.1 (hx i hi)) j hij]

theorem dim_meetFace_le {ι : Type*} {τ : Finset ι} {F : ι → CubeFace n} (x : Fin n → Bool)
    {i : ι} (hi : i ∈ τ) : (meetFace τ F x).dim ≤ (F i).dim := by
  classical
  refine Finset.card_le_card fun j hj => ?_
  rw [mem_free] at hj ⊢
  by_contra hne
  have hnot : ¬ (∀ i ∈ τ, F i j = 0) := fun h => hne (h i hi)
  simp only [meetFace, hnot, ite_false] at hj
  revert hj
  split <;> decide

/-- The coordinates where two words differ. -/
def diffSet (v w : Fin n → Bool) : Finset (Fin n) := univ.filter fun j => v j ≠ w j

theorem card_diffSet (v w : Fin n → Bool) : (diffSet v w).card = hammingDist v w := rfl

theorem mem_diffSet {v w : Fin n → Bool} {j : Fin n} : j ∈ diffSet v w ↔ v j ≠ w j := by
  simp [diffSet]

/-- Flip the coordinates of `D`. -/
def flipOn (v : Fin n → Bool) (D : Finset (Fin n)) : Fin n → Bool :=
  fun j => if j ∈ D then !v j else v j

theorem diffSet_flipOn (v : Fin n → Bool) (D : Finset (Fin n)) : diffSet v (flipOn v D) = D := by
  ext j
  rw [mem_diffSet]
  unfold flipOn
  split_ifs with h <;> simp [h]

theorem flipOn_diffSet (v w : Fin n → Bool) : flipOn v (diffSet v w) = w := by
  funext j
  unfold flipOn
  split_ifs with h
  · rw [mem_diffSet] at h
    revert h
    generalize v j = a
    generalize w j = b
    cases a <;> cases b <;> decide
  · rw [mem_diffSet, not_not] at h
    exact h

/-- For a vertex `v` of `F`, the vertices of `F` are the words differing from `v` only in free
coordinates. -/
theorem mem_vertices_iff_diffSet_subset {F : CubeFace n} {v w : Fin n → Bool}
    (hv : v ∈ vertices F) : w ∈ vertices F ↔ diffSet v w ⊆ F.free := by
  rw [mem_vertices] at hv ⊢
  constructor
  · intro hw j hj
    rw [mem_free]
    by_contra hF
    have h1 := hv j hF
    have h2 := hw j hF
    rw [mem_diffSet] at hj
    revert h1 h2 hj
    generalize v j = a
    generalize w j = b
    generalize F j = c
    cases a <;> cases b <;> cases c <;> decide
  · intro h j hj
    have : j ∉ diffSet v w := fun h' => hj (mem_free.1 (h h'))
    rw [mem_diffSet, not_not] at this
    rw [← this]
    exact hv j hj

/-- The bijection of the vertices of `F` at distance more than `k` from `v` with the subsets of the
free coordinates of size more than `k`. -/
theorem card_vertices_filter {F : CubeFace n} {v : Fin n → Bool} (hv : v ∈ vertices F)
    (p : ℕ → Prop) [DecidablePred p] :
    ((vertices F).filter fun w => p (hammingDist v w)).card =
      (F.free.powerset.filter fun D => p D.card).card := by
  refine card_nbij' (diffSet v) (flipOn v) (fun w hw => ?_) (fun D hD => ?_)
    (fun w _ => flipOn_diffSet v w) (fun D _ => diffSet_flipOn v D)
  · rw [mem_coe, mem_filter] at hw ⊢
    exact ⟨mem_powerset.2 ((mem_vertices_iff_diffSet_subset hv).1 hw.1), hw.2⟩
  · rw [mem_coe, mem_filter, mem_powerset] at hD
    rw [mem_coe, mem_filter]
    refine ⟨(mem_vertices_iff_diffSet_subset hv).2 (by rw [diffSet_flipOn]; exact hD.1), ?_⟩
    rw [← card_diffSet, diffSet_flipOn]
    exact hD.2

/-- A face of the cube has `2^{dim F}` vertices. -/
theorem card_vertices (F : CubeFace n) : (vertices F).card = 2 ^ F.dim := by
  have h := card_vertices_filter (baseVertex_mem F) (fun _ => True)
  rw [filter_true_of_mem fun _ _ => trivial, filter_true_of_mem fun _ _ => trivial] at h
  rw [h, card_powerset, dim]

/-- The subsets of `S` of size more than `k`. -/
theorem card_powerset_filter_lt (S : Finset (Fin n)) (k : ℕ) :
    (S.powerset.filter fun D => k < D.card).card = ∑ i ∈ Ioc k S.card, S.card.choose i := by
  classical
  have : (S.powerset.filter fun D => k < D.card) = (Ioc k S.card).biUnion fun i =>
      S.powersetCard i := by
    ext D
    simp only [mem_filter, mem_powerset, mem_biUnion, mem_Ioc, mem_powersetCard]
    constructor
    · rintro ⟨hD, hk⟩
      exact ⟨D.card, ⟨hk, card_le_card hD⟩, hD, rfl⟩
    · rintro ⟨i, ⟨hk, -⟩, hD, rfl⟩
      exact ⟨hD, hk⟩
  rw [this, card_biUnion fun i _ j _ hij => disjoint_powersetCard_of_ne hij S S]
  exact sum_congr rfl fun i _ => card_powersetCard i S

/-- Every vertex of a face `F` has `∑_{k < i ≤ dim F} C(dim F, i)` vertices of `F` at Hamming
distance more than `k`. -/
theorem card_far_vertices {F : CubeFace n} {v : Fin n → Bool} (hv : v ∈ vertices F) (k : ℕ) :
    ((vertices F).filter fun w => k < hammingDist v w).card =
      ∑ i ∈ Ioc k F.dim, F.dim.choose i := by
  rw [card_vertices_filter hv (fun d => k < d), card_powerset_filter_lt, dim]

theorem nonAdjIn_graph {F : CubeFace n} {v : Fin n → Bool} :
    nonAdjIn (graph n k) (vertices F) v = (vertices F).filter fun w => k < hammingDist v w := by
  ext w
  rw [mem_nonAdjIn, mem_filter]
  simp only [graph, ne_eq, not_and, not_le]
  constructor
  · rintro ⟨hwv, hw, h⟩
    exact ⟨hw, h (Ne.symm hwv)⟩
  · rintro ⟨hw, h⟩
    refine ⟨fun hwv => ?_, hw, fun _ => h⟩
    rw [hwv, hammingDist_self] at h
    exact Nat.not_lt_zero _ h

/-! ### The carriers -/

/-- The carrier of a face `F` of the cube: the polyhedron in `|VR(Q_n, k)|` of the full
subcomplex on the vertices of `F`. -/
def carrier (hk : k < n) (F : CubeFace n) : Set (complex n k hk).Realization :=
  poly (complex n k hk) (CliqueConn.cliqueCx (graph n k) ↑(vertices F))

theorem carrier_mono (hk : k < n) {F G : CubeFace n} (h : F ≤ G) :
    carrier hk F ⊆ carrier hk G :=
  poly_mono _ fun σ hσ => ⟨hσ.1, hσ.2.1.trans (by exact_mod_cast vertices_mono h), hσ.2.2⟩

theorem image_action_carrier (hk : k < n) (F : CubeFace n) :
    action n k hk '' carrier hk F ⊆ carrier hk (-F) := by
  rintro _ ⟨y, hy, rfl⟩
  change (action n k hk y).1.support ∈ CliqueConn.cliqueCx (graph n k) ↑(vertices (-F))
  rw [FlagComplex.support_action]
  obtain ⟨hne, hsub, hc⟩ := hy
  refine ⟨hne.map, fun x hx => ?_, isClique_graph_iff.2 fun x hx y hy => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := mem_map.1 hx
    exact compl_mem_vertices_neg (hsub ha)
  · obtain ⟨a, ha, rfl⟩ := mem_map.1 hx
    obtain ⟨b, hb, rfl⟩ := mem_map.1 hy
    change hammingDist (compl n a) (compl n b) ≤ k
    rw [hammingDist_compl]
    exact isClique_graph_iff.1 hc a ha b hb

/-- **Connectivity of the carriers** (Theorem 21 of arXiv:2604.01510 for the face `F`): for
`k < dim F` the carrier of `F` is `(⌈2^{dim F} / (2Δ)⌉ - 2)`-connected, where
`Δ = ∑_{k < i ≤ dim F} C(dim F, i)`. -/
theorem connGE_carrier (hk : k < n) {F : CubeFace n} (hkF : k < F.dim) :
    ConnGE (carrier hk F)
      (⌈(2 ^ F.dim : ℝ) / (2 * ∑ i ∈ Ioc k F.dim, (F.dim.choose i : ℝ))⌉ - 2) := by
  have hpos : 0 < ∑ i ∈ Ioc k F.dim, F.dim.choose i :=
    lt_of_lt_of_le (by simp) (single_le_sum (fun i _ => Nat.zero_le _)
      (mem_Ioc.2 ⟨hkF, le_rfl⟩) : F.dim.choose F.dim ≤ _)
  have h := connGE_cliqueCx_of_nonAdj_card_le (Γ := graph n k) hpos (vertices F)
    fun v hv => by rw [nonAdjIn_graph, card_far_vertices hv]
  rw [card_vertices] at h
  push_cast at h
  exact h.of_homeomorph (Nerve.polyHomeomorph _ (cliqueCx_le_complex hk _)).symm

/-- For `dim F ≤ k` the carrier of `F` is a cone, hence `m`-connected for every `m`. -/
theorem connGE_carrier_of_dim_le (hk : k < n) {F : CubeFace n} (hF : F.dim ≤ k) (m : ℤ) :
    ConnGE (carrier hk F) m := by
  classical
  intro j _
  refine isConnBelow_poly_of_isCone _ (cliqueCx_le_complex hk _)
    (CliqueConn.isCone_cliqueCx (mem_coe.2 (baseVertex_mem F)) fun x hx hxv => ?_) j
  refine ⟨hxv, le_trans ?_ hF⟩
  rw [← card_diffSet, dim]
  exact card_le_card ((mem_vertices_iff_diffSet_subset (mem_coe.1 hx)).1 (baseVertex_mem F))

/-- The carrier of the cube itself is the whole realization. -/
theorem carrier_top (hk : k < n) : carrier hk ⊤ = Set.univ := by
  have : vertices (⊤ : CubeFace n) = univ := eq_univ_of_forall fun x =>
    mem_vertices.2 fun j hj => absurd (top_apply j) hj
  unfold carrier
  rw [this, coe_univ, cliqueCx_univ hk, poly_self]

/-- **Theorem 21 of arXiv:2604.01510** (Bendersky–Grbić, arXiv:2311.06407): for `k < n`, the
realization of `VR(Q_n, k)` is `(⌈α_{n,k}⌉ - 2)`-connected, where
`α_{n,k} = 2^{n-1} / ∑_{k < i ≤ n} C(n, i)`. -/
theorem connGE_realization (hk : k < n) :
    ConnGE (complex n k hk).Realization
      (⌈(2 ^ (n - 1) : ℝ) / ∑ i ∈ Ioc k n, (n.choose i : ℝ)⌉ - 2) := by
  have h := connGE_carrier hk (F := ⊤) (by rw [dim_top]; exact hk)
  rw [carrier_top, dim_top] at h
  have hα : (2 ^ n : ℝ) / (2 * ∑ i ∈ Ioc k n, (n.choose i : ℝ)) =
      (2 ^ (n - 1) : ℝ) / ∑ i ∈ Ioc k n, (n.choose i : ℝ) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ, mul_comm (2 : ℝ) _, mul_div_mul_right _ _ two_ne_zero]
  rw [hα] at h
  exact h.of_homeomorph (Homeomorph.Set.univ _).symm

/-- **Theorem 21 of arXiv:2604.01510**, as printed: `|VR(Q_n, k)|` is `m`-connected for every
integer `m ≤ α_{n,k} - 2`. -/
theorem connGE_realization_of_le (hk : k < n) {m : ℤ}
    (hm : (m : ℝ) ≤ (2 ^ (n - 1) : ℝ) / ∑ i ∈ Ioc k n, (n.choose i : ℝ) - 2) :
    ConnGE (complex n k hk).Realization m :=
  (connGE_realization hk).mono (by
    have := Int.le_ceil ((2 ^ (n - 1) : ℝ) / ∑ i ∈ Ioc k n, (n.choose i : ℝ))
    have h2 : (m : ℝ) + 2 ≤ ((⌈(2 ^ (n - 1) : ℝ) / ∑ i ∈ Ioc k n, (n.choose i : ℝ)⌉ : ℤ) : ℝ) := by
      linarith
    have h3 : m + 2 ≤ ⌈(2 ^ (n - 1) : ℝ) / ∑ i ∈ Ioc k n, (n.choose i : ℝ)⌉ := by
      exact_mod_cast h2
    omega)

/-- **Coindex from the carriers.** If the carriers of the faces of dimension at most `t < n` are
`(dim F - 1)`-connected, the involution of `|VR(Q_n, k)|` has coindex at least `t`. -/
theorem coindexGE_of_connGE_carrier (hk : k < n) {t : ℕ} (ht : t < n)
    (h : ∀ F : CubeFace n, F.dim ≤ t → ConnGE (carrier hk F) ((F.dim : ℤ) - 1)) :
    CoindexGE (action n k hk) t :=
  coindexGE_of_cubeCarrier (action n k hk).continuous (action_involutive hk) ht (carrier hk)
    (fun _ _ => carrier_mono hk) (image_action_carrier hk) h

end HammingVR

end TopComb
