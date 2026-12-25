module

public import TopComb.TransformationGroups.PlumbingTree.Basic
public import TopComb.TransformationGroups.PlumbingTree.Bordered

/-!
# The plumbing according to a graph is a manifold with boundary

Section V.8 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), p. 267: `P^{2n}(T)` is a `2n`-manifold with boundary. It is a topological manifold here; the
corners along `S^{n-1} × S^{n-1}` at every edge are straightened by the homeomorphism of
`TopComb.isBordered_cornerSet`.

Here `n = m + 1`, so that `2n = m + (m + 1) + 1`.

* `TopComb.isBordered_tangentDisk`: `E(τ_n)` is a manifold with the boundary `∂E(τ_n)`.
* `TopComb.GraphPlumbing.edgeMap v w`: the two copies of `E(τ_n)` near an edge `(v, w)`, as an open
  embedding of the part `|x|, |y| < 2` of `{|x| ≤ 1 or |y| ≤ 1} ⊆ ℝⁿ × ℝⁿ`.
* `TopComb.GraphPlumbing.isBordered`: `P^{2n}(T)` is a manifold with boundary, of dimension `2n`,
  with the boundary `∂P^{2n}(T)`.
* `TopComb.GraphPlumbingBoundary.isLocallyEuclidean`: `∂P^{2n}(T)` is a closed
  `(2n - 1)`-manifold.
-/

@[expose] public section

noncomputable section

open Set Metric Topology

namespace TopComb

open TangentDisk (nodeChart)

variable {m k : ℕ} {T : SimpleGraph (Fin k)}

/-- **The tangent disk bundle `E(τ_n)` is a manifold with the boundary `∂E(τ_n)`**, the bundle of
the unit tangent vectors. -/
theorem isBordered_tangentDisk (m : ℕ) :
    IsBordered (TangentDisk (m + 1)) {p | p.IsUnit} (m + (m + 1)) := by
  have h₀ : IsBordered (EuclideanSpace ℝ (Fin (m + 1)) × PlumbingDisk m) {p | ‖p.2.1‖ = 1}
      (m + (m + 1)) := by
    have h := ((IsBordered.closedBall m).prod_euclideanSpace (m + 1)).of_isOpenEmbedding
      (Homeomorph.prodComm (EuclideanSpace ℝ (Fin (m + 1))) (PlumbingDisk m)).isOpenEmbedding
    exact h.congr (Set.ext fun p => Iff.rfl)
  refine .of_forall_exists fun p => ?_
  by_cases hp : p.height = -1
  · have hr : IsOpenEmbedding (TangentDisk.reflect (n := m + 1)) :=
      (Homeomorph.mk (Equiv.mk TangentDisk.reflect TangentDisk.reflect
        TangentDisk.reflect_reflect TangentDisk.reflect_reflect) TangentDisk.continuous_reflect
          TangentDisk.continuous_reflect).isOpenEmbedding
    refine ⟨_, inferInstance, _, hr.comp TangentDisk.isOpenEmbedding_poleChart, ?_, h₀.congr ?_⟩
    · have h : p.reflect ∈ range (TangentDisk.poleChart (n := m + 1)) := by
        rw [TangentDisk.range_poleChart]
        change p.reflect.height ≠ -1
        rw [TangentDisk.height_reflect, hp]
        norm_num
      obtain ⟨q, hq⟩ := h
      exact ⟨q, by rw [Function.comp_apply, hq, TangentDisk.reflect_reflect]⟩
    · ext q
      exact (TangentDisk.isUnit_reflect_iff.trans (TangentDisk.isUnit_poleChart_iff q)).symm
  · refine ⟨_, inferInstance, _, TangentDisk.isOpenEmbedding_poleChart, ?_, h₀.congr ?_⟩
    · rw [TangentDisk.range_poleChart]
      exact hp
    · ext q
      exact (TangentDisk.isUnit_poleChart_iff q).symm

namespace GraphPlumbing

variable {v w : Fin k}

/-! ### The two copies near an edge -/

variable (T) in
/-- **The two copies near an edge** `(v, w)`: the point `(x, y)` of `{|x| ≤ 1 or |y| ≤ 1}` goes to
`φ_w(x, y)` in the copy `v` if `|y| ≤ 1` and to `φ_v(y, x)` in the copy `w` if `|x| ≤ 1`. -/
def edgeMap (v w : Fin k) (p : cornerSet m) : GraphPlumbing m T :=
  if h : ‖p.1.2‖ ≤ 1 then piece v (nodeChart k w (p.1.1, ⟨p.1.2, mem_closedBall_zero_iff.2 h⟩))
  else piece w (nodeChart k v
    (p.1.2, ⟨p.1.1, mem_closedBall_zero_iff.2 (p.2.resolve_right h)⟩))

theorem edgeMap_of_snd (p : cornerSet m) (h : ‖p.1.2‖ ≤ 1) :
    edgeMap T v w p = piece v (nodeChart k w (p.1.1, ⟨p.1.2, mem_closedBall_zero_iff.2 h⟩)) :=
  dite_eq_left h

theorem edgeMap_of_fst (ha : T.Adj v w) (p : cornerSet m) (h : ‖p.1.1‖ ≤ 1) :
    edgeMap T v w p = piece w (nodeChart k v (p.1.2, ⟨p.1.1, mem_closedBall_zero_iff.2 h⟩)) := by
  by_cases h' : ‖p.1.2‖ ≤ 1
  · rw [edgeMap_of_snd p h']
    exact piece_nodeChart ha ⟨p.1.1, mem_closedBall_zero_iff.2 h⟩
      ⟨p.1.2, mem_closedBall_zero_iff.2 h'⟩
  · exact dite_eq_right h'

attribute [irreducible] edgeMap

theorem continuous_edgeMap (ha : T.Adj v w) : Continuous (edgeMap (m := m) T v w) := by
  have hc₁ : Continuous fun p : cornerSet m => p.1.1 := continuous_fst.comp continuous_subtype_val
  have hc₂ : Continuous fun p : cornerSet m => p.1.2 := continuous_snd.comp continuous_subtype_val
  rw [← continuousOn_univ]
  have hu : (univ : Set (cornerSet m)) = {p | ‖p.1.2‖ ≤ 1} ∪ {p | ‖p.1.1‖ ≤ 1} :=
    (eq_univ_of_forall fun p => p.2.symm).symm
  rw [hu]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_le hc₂.norm continuous_const)
    (isClosed_le hc₁.norm continuous_const)
  · rw [continuousOn_iff_continuous_domRestrict]
    refine ((continuous_piece v).comp ((TangentDisk.continuous_nodeChart w).comp
      ((hc₁.comp continuous_subtype_val).prodMk ((hc₂.comp continuous_subtype_val).subtype_mk
        fun p => mem_closedBall_zero_iff.2 p.2)))).congr fun p => ?_
    exact (edgeMap_of_snd p.1 p.2).symm
  · rw [continuousOn_iff_continuous_domRestrict]
    refine ((continuous_piece w).comp ((TangentDisk.continuous_nodeChart v).comp
      ((hc₂.comp continuous_subtype_val).prodMk ((hc₁.comp continuous_subtype_val).subtype_mk
        fun p => mem_closedBall_zero_iff.2 p.2)))).congr fun p => ?_
    exact (edgeMap_of_fst ha p.1 p.2).symm

/-- Coordinates of a point near an edge in the copies: if a point `a` of the copy `v` is the image
of `(x, y)`, then `|y| ≤ 1` and `a = φ_w(x, y)`. -/
theorem eq_of_edgeMap_eq (ha : T.Adj v w) {p : cornerSet m} {a : TangentDisk (m + 1)}
    (h : edgeMap T v w p = piece v a) :
    ∃ y : PlumbingDisk m, y.1 = p.1.2 ∧ a = nodeChart k w (p.1.1, y) := by
  by_cases h₂ : ‖p.1.2‖ ≤ 1
  · rw [edgeMap_of_snd p h₂] at h
    exact ⟨_, rfl, (piece_injective v h).symm⟩
  · have h₁ := p.2.resolve_right h₂
    rw [edgeMap_of_fst ha p h₁] at h
    obtain ⟨-, x, y, h₃, h₄⟩ := (piece_eq_piece_iff ha.ne').1 h
    have h₅ := Prod.mk.inj (TangentDisk.nodeChart_injective v h₃)
    exact absurd (h₅.1 ▸ x.norm_le) h₂

theorem injective_edgeMap (ha : T.Adj v w) : Function.Injective (edgeMap (m := m) T v w) := by
  intro p q h
  by_cases h₂ : ‖q.1.2‖ ≤ 1
  · rw [edgeMap_of_snd q h₂] at h
    obtain ⟨y, hy, h₃⟩ := eq_of_edgeMap_eq ha h
    have h₄ := Prod.mk.inj (TangentDisk.nodeChart_injective w h₃)
    refine Subtype.ext (Prod.ext h₄.1.symm ?_)
    rw [← hy, ← h₄.2]
  · by_cases h₂' : ‖p.1.2‖ ≤ 1
    · rw [edgeMap_of_snd p h₂'] at h
      obtain ⟨y, hy, h₃⟩ := eq_of_edgeMap_eq ha h.symm
      exact absurd (hy ▸ y.norm_le) h₂
    · rw [edgeMap_of_fst ha p (p.2.resolve_right h₂'),
        edgeMap_of_fst ha q (q.2.resolve_right h₂)] at h
      have h₄ := Prod.mk.inj (TangentDisk.nodeChart_injective v (piece_injective w h))
      exact Subtype.ext (Prod.ext (congrArg Subtype.val h₄.2) h₄.1)

/-- The part `|x|, |y| < 2` of the corner. -/
def cornerBall (m : ℕ) : Set (cornerSet m) := {p | ‖p.1.1‖ < 2 ∧ ‖p.1.2‖ < 2}

theorem isOpen_cornerBall : IsOpen (cornerBall m) :=
  (isOpen_lt (continuous_fst.comp continuous_subtype_val).norm continuous_const).inter
    (isOpen_lt (continuous_snd.comp continuous_subtype_val).norm continuous_const)

/-- The points of the copies that lie in the image of `edgeMap v w`. -/
theorem piece_mem_image_edgeMap_iff (ha : T.Adj v w) {u : Fin k} {a : TangentDisk (m + 1)} :
    piece u a ∈ edgeMap T v w '' cornerBall m ↔
      (u = v ∧ a ∈ nodeChart k w '' {p | ‖p.1‖ < 2}) ∨
        (u = w ∧ a ∈ nodeChart k v '' {p | ‖p.1‖ < 2}) := by
  constructor
  · rintro ⟨p, hp, h⟩
    by_cases hv : u = v
    · subst hv
      obtain ⟨y, -, rfl⟩ := eq_of_edgeMap_eq ha h
      exact .inl ⟨rfl, (p.1.1, y), hp.1, rfl⟩
    · by_cases hw : u = w
      · subst hw
        rcases p.2 with h₁ | h₂
        · rw [edgeMap_of_fst ha p h₁] at h
          exact .inr ⟨rfl, (p.1.2, ⟨p.1.1, mem_closedBall_zero_iff.2 h₁⟩), hp.2,
            piece_injective u h⟩
        · rw [edgeMap_of_snd p h₂] at h
          obtain ⟨-, x, y, h₃, rfl⟩ := (piece_eq_piece_iff ha.ne).1 h
          exact .inr ⟨rfl, (y.1, x), y.norm_le.trans_lt one_lt_two, rfl⟩
      · exfalso
        rcases p.2 with h₁ | h₂
        · rw [edgeMap_of_fst ha p h₁] at h
          obtain ⟨-, x, y, h₃, -⟩ := (piece_eq_piece_iff (Ne.symm hw)).1 h
          exact hv (TangentDisk.nodeChart_disjoint hp.2.le x.norm_le_two h₃).symm
        · rw [edgeMap_of_snd p h₂] at h
          obtain ⟨-, x, y, h₃, -⟩ := (piece_eq_piece_iff (Ne.symm hv)).1 h
          exact hw (TangentDisk.nodeChart_disjoint hp.1.le x.norm_le_two h₃).symm
  · rintro (⟨rfl, ⟨⟨x, y⟩, hx, rfl⟩⟩ | ⟨rfl, ⟨⟨y, x⟩, hy, rfl⟩⟩)
    · have h := PlumbingDisk.norm_le y
      exact ⟨⟨(x, y.1), .inr h⟩, ⟨hx, h.trans_lt one_lt_two⟩, edgeMap_of_snd ⟨(x, y.1), .inr h⟩ h⟩
    · have h := PlumbingDisk.norm_le x
      exact ⟨⟨(x.1, y), .inl h⟩, ⟨h.trans_lt one_lt_two, hy⟩,
        edgeMap_of_fst ha ⟨(x.1, y), .inl h⟩ h⟩

theorem isOpen_image_edgeMap (ha : T.Adj v w) : IsOpen (edgeMap T v w '' cornerBall m) := by
  rw [← isQuotientMap_mk.isOpen_preimage]
  have h : mk ⁻¹' (edgeMap T v w '' cornerBall m) =
      ({v} ×ˢ (nodeChart k w '' {p | ‖p.1‖ < 2})) ∪
        ({w} ×ˢ (nodeChart k v '' {p | ‖p.1‖ < 2})) := by
    ext ⟨u, a⟩
    exact piece_mem_image_edgeMap_iff ha
  have hO (u : Fin k) : IsOpen (nodeChart (m := m) k u '' {p | ‖p.1‖ < 2}) :=
    (TangentDisk.isOpenEmbedding_nodeChart u).isOpenMap _
      (isOpen_lt continuous_fst.norm continuous_const)
  rw [h]
  exact ((isOpen_discrete _).prod (hO w)).union ((isOpen_discrete _).prod (hO v))

/-- The part `|x|, |y| ≤ 2` of the corner. -/
def cornerClosedBall (m : ℕ) : Set (cornerSet m) := {p | ‖p.1.1‖ ≤ 2 ∧ ‖p.1.2‖ ≤ 2}

theorem isCompact_cornerClosedBall : IsCompact (cornerClosedBall m) := by
  have h₁ : IsClosed (cornerSet m) :=
    (isClosed_le continuous_fst.norm continuous_const).union
      (isClosed_le continuous_snd.norm continuous_const)
  have h₂ : cornerClosedBall m = Subtype.val ⁻¹' (closedBall 0 2 ×ˢ closedBall 0 2) := by
    ext p
    simp [cornerClosedBall]
  rw [h₂]
  exact h₁.isClosedEmbedding_subtypeVal.isCompact_preimage
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))

theorem isEmbedding_edgeMap (ha : T.Adj v w) :
    IsEmbedding fun p : cornerClosedBall m => edgeMap T v w p.1 := by
  have : CompactSpace (cornerClosedBall m) :=
    isCompact_iff_compactSpace.1 isCompact_cornerClosedBall
  have h₁ : Continuous fun p : cornerClosedBall m => edgeMap T v w p.1 :=
    (continuous_edgeMap ha).comp continuous_subtype_val
  exact (h₁.isClosedEmbedding
    ((injective_edgeMap ha).comp Subtype.val_injective)).isEmbedding

theorem cornerBall_subset : cornerBall m ⊆ cornerClosedBall m :=
  fun _ hp => And.imp le_of_lt le_of_lt hp

theorem range_edgeMap_cornerBall :
    range (fun p : cornerBall m => edgeMap T v w p.1) = edgeMap T v w '' cornerBall m :=
  (image_eq_range _ _).symm

theorem isEmbedding_edgeMap_cornerBall (ha : T.Adj v w) :
    IsEmbedding fun p : cornerBall m => edgeMap T v w p.1 := by
  have h := (isEmbedding_edgeMap (m := m) ha).comp (IsEmbedding.inclusion cornerBall_subset)
  exact h

/-- **The two copies near an edge form an open subset** of the plumbing, with the coordinates
`(x, y)`, `|x|, |y| < 2`, `|x| ≤ 1` or `|y| ≤ 1`. -/
theorem isOpenEmbedding_edgeMap (ha : T.Adj v w) :
    IsOpenEmbedding fun p : cornerBall m => edgeMap T v w p.1 := by
  refine ⟨isEmbedding_edgeMap_cornerBall ha, ?_⟩
  rw [range_edgeMap_cornerBall]
  exact isOpen_image_edgeMap ha

/-- **The boundary near an edge** is the set `min(|x|, |y|) = 1`. -/
theorem edgeMap_mem_boundary_iff (ha : T.Adj v w) {p : cornerSet m} (hp : p ∈ cornerBall m) :
    edgeMap T v w p ∈ graphPlumbingBoundary m T ↔ 1 ≤ ‖p.1.1‖ ∧ 1 ≤ ‖p.1.2‖ := by
  have key {u u' : Fin k} (hu : T.Adj u u') {x : EuclideanSpace ℝ (Fin (m + 1))}
      (y : PlumbingDisk m) (hx : ‖x‖ ≤ 2) :
      piece u (nodeChart k u' (x, y)) ∈ graphPlumbingBoundary m T ↔ 1 ≤ ‖x‖ ∧ 1 ≤ ‖y.1‖ := by
    rw [piece_mem_boundary_iff, TangentDisk.isUnit_nodeChart_iff]
    constructor
    · refine fun h => ⟨?_, h.1.ge⟩
      by_contra! h'
      exact h.2 u' hu ⟨(x, y), h', rfl⟩
    · refine fun h => ⟨le_antisymm y.norm_le h.2, fun t _ => ?_⟩
      rintro ⟨⟨x', y'⟩, hx' : ‖x'‖ < 1, h'⟩
      obtain rfl := TangentDisk.nodeChart_disjoint (hx'.le.trans one_le_two) hx h'
      have h₁ : x' = x := congrArg Prod.fst (TangentDisk.nodeChart_injective t h')
      exact absurd h.1 (not_le.2 (h₁ ▸ hx'))
  rcases p.2 with h₁ | h₂
  · rw [edgeMap_of_fst ha p h₁, key ha.symm _ hp.2.le, and_comm]
  · rw [edgeMap_of_snd p h₂, key ha _ hp.1.le]

/-! ### The manifold structure -/

variable (T) in
/-- The part of the copy `v` outside the closed plumbing disks. -/
def freePart (v : Fin k) : Set (TangentDisk (m + 1)) :=
  {p | ∀ w, T.Adj v w → p ∉ range fun t : PlumbingDisk m × PlumbingDisk m =>
    nodeChart k w (t.1.1, t.2)}

theorem isOpen_freePart (v : Fin k) : IsOpen (freePart (m := m) T v) := by
  have h : freePart (m := m) T v = ⋂ w ∈ {w | T.Adj v w},
      (range fun t : PlumbingDisk m × PlumbingDisk m => nodeChart k w (t.1.1, t.2))ᶜ := by
    ext p
    simp [freePart]
  rw [h]
  refine (toFinite _).isOpen_biInter fun w _ => (isCompact_range ?_).isClosed.isOpen_compl
  exact (TangentDisk.continuous_nodeChart w).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

theorem isOpenEmbedding_freePart (v : Fin k) :
    IsOpenEmbedding fun p : freePart (m := m) T v => piece (T := T) v p.1 := by
  refine ⟨(isClosedEmbedding_piece v).isEmbedding.comp .subtypeVal, ?_⟩
  have hr : range (fun p : freePart (m := m) T v => piece (T := T) v p.1) =
      piece v '' freePart T v := by rw [image_eq_range]
  rw [hr, ← isQuotientMap_mk.isOpen_preimage]
  have h : mk (T := T) ⁻¹' (piece v '' freePart T v) = {v} ×ˢ freePart (m := m) T v := by
    ext ⟨u, a⟩
    constructor
    · rintro ⟨p, hp, h⟩
      by_cases hu : u = v
      · subst hu
        exact ⟨rfl, piece_injective u h ▸ hp⟩
      · obtain ⟨ha, x, y, rfl, -⟩ := (piece_eq_piece_iff (Ne.symm hu)).1 h
        exact absurd ⟨(x, y), rfl⟩ (hp u ha)
    · rintro ⟨rfl, ha⟩
      exact ⟨a, ha, rfl⟩
  rw [h]
  exact (isOpen_discrete _).prod (isOpen_freePart v)

variable (m T) in
/-- **The plumbing `P^{2n}(T)` is a manifold with boundary** of dimension `2n`, `n = m + 1`, and its
boundary is `∂P^{2n}(T)` (Bredon, *Introduction to Compact Transformation Groups*, p. 267). -/
theorem isBordered : IsBordered (GraphPlumbing m T) (graphPlumbingBoundary m T) (m + (m + 1)) := by
  refine .of_forall_exists fun z => ?_
  obtain ⟨v, p, rfl⟩ := exists_piece z
  by_cases hp : p ∈ freePart T v
  · refine ⟨_, inferInstance, _, isOpenEmbedding_freePart v, ⟨⟨p, hp⟩, rfl⟩,
      ((isBordered_tangentDisk m).of_isOpenEmbedding
        (isOpen_freePart v).isOpenEmbedding_subtypeVal).congr ?_⟩
    ext ⟨q, hq⟩
    change q.IsUnit ↔ piece v q ∈ graphPlumbingBoundary m T
    rw [piece_mem_boundary_iff]
    refine (and_iff_left fun w hw => ?_).symm
    rintro ⟨⟨x, y⟩, hx : ‖x‖ < 1, rfl⟩
    exact hq w hw ⟨(⟨x, mem_closedBall_zero_iff.2 hx.le⟩, y), rfl⟩
  · simp only [freePart, mem_ofPred_eq, not_forall, not_not] at hp
    obtain ⟨w, ha, ⟨x, y⟩, rfl⟩ := hp
    refine ⟨_, inferInstance, _, isOpenEmbedding_edgeMap ha, ?_,
      ((isBordered_cornerSet m).of_isOpenEmbedding
        isOpen_cornerBall.isOpenEmbedding_subtypeVal).congr ?_⟩
    · exact ⟨⟨⟨(x.1, y.1), .inr y.norm_le⟩, x.norm_le.trans_lt one_lt_two,
        y.norm_le.trans_lt one_lt_two⟩, edgeMap_of_snd ⟨(x.1, y.1), .inr y.norm_le⟩ y.norm_le⟩
    · ext q
      exact (edgeMap_mem_boundary_iff ha q.2).symm

end GraphPlumbing

variable (m T) in
/-- **The boundary `∂P^{2n}(T)` is a closed `(2n - 1)`-manifold**: it is locally Euclidean of
dimension `m + (m + 1) = 2n - 1`, `n = m + 1`. -/
theorem GraphPlumbingBoundary.isLocallyEuclidean :
    Cech.IsLocallyEuclidean (m + (m + 1)) (GraphPlumbingBoundary m T) := by
  have h := GraphPlumbing.isBordered m T
  refine Cech.isLocallyEuclidean_iff.2 fun z => ?_
  have h₁ := isLocallyEuclideanAt_manifoldBoundary h.1 ⟨z.val, h.2 ▸ z.val_mem⟩
  exact h₁.map (Homeomorph.setCongr h.2).isOpenEmbedding

end TopComb
