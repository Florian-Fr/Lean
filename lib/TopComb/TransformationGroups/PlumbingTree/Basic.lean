module

public import TopComb.TransformationGroups.PlumbingTree.Charts
public import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# The equivariant plumbing according to a graph

Section V.8 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), pp. 267–269. Let `T` be a graph with the vertices `0, …, k - 1`. The plumbing `P^{2n}(T)` is
obtained from `k` copies of the tangent disk bundle `E(τ_n)` of `Sⁿ`, one for every vertex: for
every edge `(v, w)` the point `(x, y)` of `Dⁿ × Dⁿ ⊆ E(τ_n)` in the copy `v` is identified with the
point `μ(x, y) = (y, x)` of `Dⁿ × Dⁿ ⊆ E(τ_n)` in the copy `w`. The disks used for different edges
at the same vertex are disjoint, and all are centred on the circle of `Sⁿ` that is fixed by
`O(n - 1)`. The order of the plumbings around this circle has to be specified (Bredon, p. 269); here
it is that of the numbering of the vertices: the copy `v` is plumbed with the copy `w` at the `w`-th
of `k` centres.

Here `n = m + 1`.

* `TopComb.GraphPlumbing m T`: the plumbing `P^{2(m+1)}(T)`, a compact Hausdorff space with a
  continuous action of `O(m)`.
* `TopComb.GraphPlumbing.mk_nodeChart`: the identification along an edge.
* `TopComb.graphPlumbingBoundary m T`: the boundary `∂P^{2(m+1)}(T)`, the set of the points all of
  whose representatives lie in the sphere bundles `∂E(τ_n)`, and `TopComb.GraphPlumbingBoundary m T`
  as an `O(m)`-space.
* `TopComb.GraphPlumbing.piece_mem_boundary_iff`: a point of the copy `v` belongs to the boundary if
  and only if it is a unit vector that does not lie over the interior of a plumbing disk.
-/

@[expose] public section

noncomputable section

open Set Metric MulAction Matrix

namespace TopComb

/-- **A quotient of a compact Hausdorff space by a closed equivalence relation is Hausdorff.** -/
theorem t2Space_quotient_of_isClosed_rel {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (s : Setoid X) (h : IsClosed {p : X × X | s p.1 p.2}) : T2Space (Quotient s) := by
  have hq : Topology.IsQuotientMap (Quotient.mk s) := isQuotientMap_quotient_mk'
  refine t2Space_of_isClosedMap hq.continuous (fun C hC => ?_) hq.surjective
  rw [← hq.isClosed_preimage]
  have h₂ : Quotient.mk s ⁻¹' (Quotient.mk s '' C) =
      Prod.snd '' ({p : X × X | s p.1 p.2} ∩ Prod.fst ⁻¹' C) := by
    ext q
    constructor
    · rintro ⟨p, hp, hpq⟩
      exact ⟨(p, q), ⟨Quotient.exact hpq, hp⟩, rfl⟩
    · rintro ⟨⟨p, q'⟩, ⟨hpq, hp⟩, rfl⟩
      exact ⟨p, hp, Quotient.sound hpq⟩
  rw [h₂]
  exact ((h.inter (hC.preimage continuous_fst)).isCompact.image continuous_snd).isClosed

open TangentDisk (nodeChart ballSmul)

variable {m k : ℕ} {T : SimpleGraph (Fin k)}

/-- The unit ball `Dⁿ` of `ℝⁿ`, `n = m + 1`. -/
abbrev PlumbingDisk (m : ℕ) : Type := closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1

theorem PlumbingDisk.norm_le (x : PlumbingDisk m) : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2

theorem PlumbingDisk.norm_le_two (x : PlumbingDisk m) : ‖x.1‖ ≤ 2 := x.norm_le.trans one_le_two

/-- **The plumbing disks are disjoint**: a point of `E(τ_n)` lies over at most one of them, and has
unique coordinates there. -/
theorem nodeChart_eq_nodeChart {i j : Fin k} {x y x' y' : PlumbingDisk m}
    (h : nodeChart k i (x.1, y) = nodeChart k j (x'.1, y')) : i = j ∧ x = x' ∧ y = y' := by
  obtain rfl := TangentDisk.nodeChart_disjoint x.norm_le_two x'.norm_le_two h
  have h₁ := TangentDisk.nodeChart_injective i h
  exact ⟨rfl, Subtype.ext (congrArg Prod.fst h₁), congrArg Prod.snd h₁⟩

variable (T) in
/-- **The identification along the edges of `T`** (Bredon, p. 267): `p = φ_w(x, y)` in the copy `v`
and `q = φ_v(y, x)` in the copy `w` for an edge `(v, w)`, where `φ_w` is the chart of `E(τ_n)` at
the `w`-th of `k` centres on the circle of fixed points of `O(n - 1)`. -/
def GraphGlue (p q : Fin k × TangentDisk (m + 1)) : Prop :=
  T.Adj p.1 q.1 ∧ ∃ x y : PlumbingDisk m,
    p.2 = nodeChart k q.1 (x.1, y) ∧ q.2 = nodeChart k p.1 (y.1, x)

namespace GraphGlue

variable {p q r : Fin k × TangentDisk (m + 1)}

theorem symm (h : GraphGlue T p q) : GraphGlue T q p := by
  obtain ⟨ha, x, y, hp, hq⟩ := h
  exact ⟨ha.symm, y, x, hq, hp⟩

theorem ne (h : GraphGlue T p q) : p ≠ q := fun h' => h.1.ne (congrArg Prod.fst h')

/-- A point is identified with at most one other point. -/
theorem right_unique (h : GraphGlue T p q) (h' : GraphGlue T p r) : q = r := by
  obtain ⟨-, x, y, hp, hq⟩ := h
  obtain ⟨-, x', y', hp', hr⟩ := h'
  obtain ⟨h₁, rfl, rfl⟩ := nodeChart_eq_nodeChart (hp.symm.trans hp')
  exact Prod.ext h₁ (hq.trans hr.symm)

theorem smul (B : orthogonalGroup (Fin m) ℝ) (h : GraphGlue T p q) :
    GraphGlue T (p.1, orthogonalSucc m B • p.2) (q.1, orthogonalSucc m B • q.2) := by
  obtain ⟨ha, x, y, hp, hq⟩ := h
  refine ⟨ha, ballSmul (orthogonalSucc m B) x, ballSmul (orthogonalSucc m B) y, ?_, ?_⟩
  · rw [hp, ← TangentDisk.nodeChart_smul]
    rfl
  · rw [hq, ← TangentDisk.nodeChart_smul]
    rfl

theorem isClosed : IsClosed {p : (Fin k × TangentDisk (m + 1)) × (Fin k × TangentDisk (m + 1)) |
    GraphGlue T p.1 p.2} := by
  have h : {p : (Fin k × TangentDisk (m + 1)) × (Fin k × TangentDisk (m + 1)) |
      GraphGlue T p.1 p.2} = ⋃ e ∈ {e : Fin k × Fin k | T.Adj e.1 e.2},
        range fun t : PlumbingDisk m × PlumbingDisk m =>
          ((e.1, nodeChart k e.2 (t.1.1, t.2)), (e.2, nodeChart k e.1 (t.2.1, t.1))) := by
    ext ⟨p, q⟩
    simp only [mem_iUnion, mem_range]
    constructor
    · rintro ⟨ha, x, y, hp, hq⟩
      exact ⟨(p.1, q.1), ha, (x, y), Prod.ext (Prod.ext rfl hp.symm) (Prod.ext rfl hq.symm)⟩
    · rintro ⟨⟨v, w⟩, ha, ⟨x, y⟩, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      exact ⟨ha, x, y, rfl, rfl⟩
  rw [h]
  refine (toFinite _).isClosed_biUnion fun e _ => (isCompact_range ?_).isClosed
  have h₁ := (TangentDisk.continuous_nodeChart (m := m) e.2).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_snd (X := PlumbingDisk m)))
  have h₂ := (TangentDisk.continuous_nodeChart (m := m) e.1).comp
    ((continuous_subtype_val.comp continuous_snd).prodMk (continuous_fst (Y := PlumbingDisk m)))
  exact (continuous_const.prodMk h₁).prodMk (continuous_const.prodMk h₂)

end GraphGlue

variable (m T) in
/-- **The equivalence relation of the plumbing**: at most two points are identified. -/
def graphPlumbingSetoid : Setoid (Fin k × TangentDisk (m + 1)) where
  r p q := p = q ∨ GraphGlue T p q
  iseqv :=
    { refl := fun _ => .inl rfl
      symm := fun h => h.imp Eq.symm GraphGlue.symm
      trans := by
        rintro p q r (rfl | h) (rfl | h')
        · exact .inl rfl
        · exact .inr h'
        · exact .inr h
        · exact .inl (h.symm.right_unique h') }

variable (m T) in
/-- **The plumbing `P^{2n}(T)`** according to the graph `T`, `n = m + 1` (Bredon, p. 267): a copy of
the tangent disk bundle `E(τ_n)` of `Sⁿ` for each vertex, the copies of adjacent vertices plumbed
together at points of the circle of `Sⁿ` that is fixed by `O(n - 1)`.

The construction depends on the numbering `0, …, k - 1` of the vertices: the centres in the copy `v`
follow each other along the circle in the order of the numbers of the vertices adjacent to `v`.
Bredon remarks on p. 269 that this order has to be specified. -/
def GraphPlumbing : Type := Quotient (graphPlumbingSetoid m T)

namespace GraphPlumbing

instance : TopologicalSpace (GraphPlumbing m T) :=
  inferInstanceAs (TopologicalSpace (Quotient (graphPlumbingSetoid m T)))

/-- The point of the plumbing of a point of the copy `v` of `E(τ_n)`. -/
def mk (p : Fin k × TangentDisk (m + 1)) : GraphPlumbing m T :=
  Quotient.mk (graphPlumbingSetoid m T) p

theorem isQuotientMap_mk : Topology.IsQuotientMap (mk (m := m) (T := T)) :=
  isQuotientMap_quotient_mk'

theorem continuous_mk : Continuous (mk (m := m) (T := T)) := isQuotientMap_mk.continuous

theorem surjective_mk : Function.Surjective (mk (m := m) (T := T)) := isQuotientMap_mk.surjective

theorem mk_eq_iff {p q : Fin k × TangentDisk (m + 1)} :
    mk (T := T) p = mk q ↔ p = q ∨ GraphGlue T p q :=
  Quotient.eq

/-- **The identification of the plumbing**: for an edge `(v, w)`, the point `(x, y)` of `Dⁿ × Dⁿ` in
the copy `v` is the point `(y, x)` in the copy `w`. -/
theorem mk_nodeChart {v w : Fin k} (h : T.Adj v w) (x y : PlumbingDisk m) :
    mk (T := T) (v, nodeChart k w (x.1, y)) = mk (w, nodeChart k v (y.1, x)) :=
  mk_eq_iff.2 (.inr ⟨h, x, y, rfl, rfl⟩)

instance : CompactSpace (GraphPlumbing m T) :=
  inferInstanceAs (CompactSpace (Quotient (graphPlumbingSetoid m T)))

instance : T2Space (GraphPlumbing m T) :=
  t2Space_quotient_of_isClosed_rel (graphPlumbingSetoid m T)
    (isClosed_diagonal.union GraphGlue.isClosed)

/-- The copy `v` of `E(τ_n)` in the plumbing. -/
def piece (v : Fin k) (p : TangentDisk (m + 1)) : GraphPlumbing m T := mk (v, p)

theorem piece_injective (v : Fin k) : Function.Injective (piece (m := m) (T := T) v) :=
  fun p q h => by
    rcases mk_eq_iff.1 h with h | h
    · exact congrArg Prod.snd h
    · exact absurd h.1 (T.irrefl (v := v))

theorem continuous_piece (v : Fin k) : Continuous (piece (m := m) (T := T) v) :=
  continuous_mk.comp (continuous_const.prodMk continuous_id)

/-- **Each copy of `E(τ_n)` is embedded in the plumbing.** -/
theorem isClosedEmbedding_piece (v : Fin k) :
    Topology.IsClosedEmbedding (piece (m := m) (T := T) v) :=
  (continuous_piece v).isClosedEmbedding (piece_injective v)

theorem exists_piece (z : GraphPlumbing m T) : ∃ v p, piece v p = z := by
  obtain ⟨⟨v, p⟩, h⟩ := surjective_mk z
  exact ⟨v, p, h⟩

theorem piece_nodeChart {v w : Fin k} (h : T.Adj v w) (x y : PlumbingDisk m) :
    piece (T := T) v (nodeChart k w (x.1, y)) = piece w (nodeChart k v (y.1, x)) :=
  mk_nodeChart h x y

theorem piece_eq_piece_iff {v w : Fin k} (h : v ≠ w) {p q : TangentDisk (m + 1)} :
    piece (T := T) v p = piece w q ↔ T.Adj v w ∧ ∃ x y : PlumbingDisk m,
      p = nodeChart k w (x.1, y) ∧ q = nodeChart k v (y.1, x) :=
  mk_eq_iff.trans (or_iff_right fun h' => h (congrArg Prod.fst h'))

/-- **The action of `O(n - 1)` on the plumbing** (Bredon, p. 269). -/
instance : MulAction (orthogonalGroup (Fin m) ℝ) (GraphPlumbing m T) where
  smul B := Quotient.map (fun p => (p.1, orthogonalSucc m B • p.2)) fun _ _ h =>
    h.imp (fun h => by rw [h]) (.smul B)
  one_smul z := by
    obtain ⟨p, rfl⟩ := surjective_mk z
    change mk (p.1, orthogonalSucc m 1 • p.2) = mk p
    rw [map_one, one_smul]
  mul_smul A B z := by
    obtain ⟨p, rfl⟩ := surjective_mk z
    change mk (p.1, orthogonalSucc m (A * B) • p.2) =
      mk (p.1, orthogonalSucc m A • orthogonalSucc m B • p.2)
    rw [map_mul, mul_smul]

theorem smul_mk (B : orthogonalGroup (Fin m) ℝ) (p : Fin k × TangentDisk (m + 1)) :
    B • mk (T := T) p = mk (p.1, orthogonalSucc m B • p.2) :=
  rfl

theorem smul_piece (B : orthogonalGroup (Fin m) ℝ) (v : Fin k) (p : TangentDisk (m + 1)) :
    B • piece (T := T) v p = piece v (orthogonalSucc m B • p) :=
  rfl

instance : ContinuousSMul (orthogonalGroup (Fin m) ℝ) (GraphPlumbing m T) := by
  have h : Topology.IsQuotientMap (Prod.map id mk : orthogonalGroup (Fin m) ℝ ×
      (Fin k × TangentDisk (m + 1)) → orthogonalGroup (Fin m) ℝ × GraphPlumbing m T) :=
    (continuous_id.prodMap continuous_mk).isClosedMap.isQuotientMap
      (continuous_id.prodMap continuous_mk) (Function.surjective_id.prodMap surjective_mk)
  refine ⟨h.continuous_iff.2 ?_⟩
  exact continuous_mk.comp (continuous_snd.fst.prodMk
    ((continuous_orthogonalSucc.comp continuous_fst).smul continuous_snd.snd))

end GraphPlumbing

/-! ### The boundary -/

variable (m T) in
/-- **The boundary `∂P^{2n}(T)` of the plumbing** (Bredon, p. 269): the set of the points of
`P^{2n}(T)` all of whose representatives in the copies of `E(τ_n)` are unit tangent vectors, that
is, lie in the boundary of `E(τ_n)`. -/
def graphPlumbingBoundary : Set (GraphPlumbing m T) :=
  {z | ∀ v p, GraphPlumbing.piece v p = z → p.IsUnit}

namespace GraphPlumbing

variable (m) in
/-- The part of `E(τ_n)` over the open plumbing disk `|x| < 1` about the `w`-th centre. -/
def openNode (w : Fin k) : Set (TangentDisk (m + 1)) :=
  nodeChart k w '' {p | ‖p.1‖ < 1}

theorem isOpen_openNode (w : Fin k) : IsOpen (openNode m w) :=
  (TangentDisk.isOpenEmbedding_nodeChart w).isOpenMap _
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const)

theorem nodeChart_mem_openNode_iff {w : Fin k} {x y : PlumbingDisk m} :
    nodeChart k w (x.1, y) ∈ openNode m w ↔ ‖x.1‖ < 1 :=
  (TangentDisk.nodeChart_injective w).mem_set_image

/-- **The boundary of the plumbing in the copies of `E(τ_n)`**: a point of the copy `v` lies in the
boundary of the plumbing if and only if it is a unit vector and does not lie over the interior
`|x| < 1` of a disk used for the plumbing with an adjacent copy. -/
theorem piece_mem_boundary_iff {v : Fin k} {p : TangentDisk (m + 1)} :
    piece v p ∈ graphPlumbingBoundary m T ↔ p.IsUnit ∧ ∀ w, T.Adj v w → p ∉ openNode m w := by
  constructor
  · refine fun h => ⟨h v p rfl, fun w hw => ?_⟩
    rintro ⟨⟨x, y⟩, hx : ‖x‖ < 1, rfl⟩
    let x' : PlumbingDisk m := ⟨x, mem_closedBall_zero_iff.2 hx.le⟩
    have h₀ : piece (T := T) w (nodeChart k v (y.1, x')) = piece v (nodeChart k w (x, y)) :=
      (piece_nodeChart hw x' y).symm
    exact hx.ne ((TangentDisk.isUnit_nodeChart_iff v (y.1, x')).1 (h w _ h₀))
  · rintro ⟨h, h'⟩ w q hq
    by_cases hvw : v = w
    · subst hvw
      rwa [piece_injective v hq]
    · obtain ⟨ha, x, y, rfl, rfl⟩ := (piece_eq_piece_iff hvw).1 hq.symm
      have h₁ := fun hx => h' w ha (nodeChart_mem_openNode_iff.2 hx)
      exact (TangentDisk.isUnit_nodeChart_iff v (y.1, x)).2 (le_antisymm x.norm_le (not_lt.1 h₁))

/-- The boundary of the plumbing is closed. -/
theorem isClosed_boundary : IsClosed (graphPlumbingBoundary m T) := by
  rw [← isQuotientMap_mk.isClosed_preimage]
  have h : mk ⁻¹' graphPlumbingBoundary m T = {p | p.2.IsUnit} ∩
      ⋂ w, ({v | ¬ T.Adj v w} ×ˢ univ ∪ univ ×ˢ (openNode m w)ᶜ) := by
    ext ⟨v, p⟩
    change piece v p ∈ graphPlumbingBoundary m T ↔ _
    rw [piece_mem_boundary_iff]
    simp [imp_iff_not_or]
  rw [h]
  exact (TangentDisk.isClosed_isUnit.preimage continuous_snd).inter (isClosed_iInter fun w =>
    ((isClosed_discrete _).prod isClosed_univ).union
      (isClosed_univ.prod (isOpen_openNode w).isClosed_compl))

theorem smul_mem_boundary (B : orthogonalGroup (Fin m) ℝ) {z : GraphPlumbing m T}
    (hz : z ∈ graphPlumbingBoundary m T) : B • z ∈ graphPlumbingBoundary m T := by
  intro v p hp
  have h := hz v (orthogonalSucc m B⁻¹ • p) (by rw [← smul_piece, hp, inv_smul_smul])
  exact (TangentDisk.isUnit_smul_iff _ p).1 h

end GraphPlumbing

variable (m T) in
/-- **The `O(n - 1)`-space `∂P^{2n}(T)`** (Bredon, p. 269), `n = m + 1`. -/
def GraphPlumbingBoundary : Type := ↥(graphPlumbingBoundary m T)

namespace GraphPlumbingBoundary

instance : TopologicalSpace (GraphPlumbingBoundary m T) :=
  inferInstanceAs (TopologicalSpace (graphPlumbingBoundary m T))

instance : T2Space (GraphPlumbingBoundary m T) :=
  inferInstanceAs (T2Space (graphPlumbingBoundary m T))

instance : CompactSpace (GraphPlumbingBoundary m T) :=
  isCompact_iff_compactSpace.1 GraphPlumbing.isClosed_boundary.isCompact

/-- The point of the plumbing underlying a point of its boundary. -/
def val (z : GraphPlumbingBoundary m T) : GraphPlumbing m T :=
  Subtype.val (z : graphPlumbingBoundary m T)

theorem val_injective : Function.Injective (val : GraphPlumbingBoundary m T → _) :=
  Subtype.val_injective

theorem continuous_val : Continuous (val : GraphPlumbingBoundary m T → _) := continuous_subtype_val

theorem val_mem (z : GraphPlumbingBoundary m T) : z.val ∈ graphPlumbingBoundary m T :=
  Subtype.prop (z : graphPlumbingBoundary m T)

instance : MulAction (orthogonalGroup (Fin m) ℝ) (GraphPlumbingBoundary m T) where
  smul B z := (⟨B • z.val, GraphPlumbing.smul_mem_boundary B z.val_mem⟩ :
    graphPlumbingBoundary m T)
  one_smul z := val_injective (one_smul _ z.val)
  mul_smul A B z := val_injective (mul_smul A B z.val)

@[simp] theorem val_smul (B : orthogonalGroup (Fin m) ℝ) (z : GraphPlumbingBoundary m T) :
    (B • z).val = B • z.val :=
  rfl

instance : ContinuousSMul (orthogonalGroup (Fin m) ℝ) (GraphPlumbingBoundary m T) :=
  ⟨(continuous_fst.smul (continuous_val.comp continuous_snd)).subtype_mk _⟩

end GraphPlumbingBoundary

end TopComb
