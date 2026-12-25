module

public import TopComb.TransformationGroups.PlumbingTree.BundleClasses
public import TopComb.TransformationGroups.PlumbingTree.TreeInduction

/-!
# The cohomology of a plumbing along a tree and of the pair with its boundary

Let `P = P^{2n}(T)` be the plumbing of copies `E_v` of the tangent disk bundle `E` of `Sⁿ` along a
finite tree `T`, `n = m + 1 ≥ 2`, and `S = ∂E` (G. E. Bredon, *Introduction to Compact
Transformation Groups* (Academic Press, 1972), Section V.8, pp. 269–271). In integral Čech
cohomology:

* `TopComb.GraphPlumbing.bijective_restrict`, `TopComb.GraphPlumbing.subsingleton_coh`,
  `TopComb.GraphPlumbing.exists_isGen_coh_zero`: the restrictions to the copies give an isomorphism
  `Ȟⁿ(P) ≅ ∏_v Ȟⁿ(E_v) = ∏_v ℤ`, and `Ȟ⁰(P) = ℤ`, `Ȟⁱ(P) = 0` for `i ≠ 0, n`.
* `TopComb.GraphPlumbing.thomClass`: the class `u_v` of `Ȟⁿ(P, ∂P)` that extends the Thom class `U`
  of `(E_v, S)` by zero.
* `TopComb.GraphPlumbing.relative_classes`: the classes `u_v` are a basis of `Ȟⁿ(P, ∂P)`,
  `Ȟ²ⁿ(P, ∂P) = ℤ`, and `Ȟⁱ(P, ∂P) = 0` for `i ≠ n, 2n`.
-/

@[expose] public section

noncomputable section

open Set Metric Topology

namespace TopComb

open TangentDisk

variable {m k : ℕ} {T : SimpleGraph (Fin k)}

namespace GraphPlumbing

/-! ### Points that are unit vectors in some of the copies -/

variable (m T) in
/-- The points of the plumbing whose representatives in the copies `v ∈ W` are unit vectors. -/
def unitPart (W : Set (Fin k)) : Set (GraphPlumbing m T) :=
  {z | ∀ v ∈ W, ∀ p, piece v p = z → p.IsUnit}

theorem unitPart_univ : unitPart m T univ = graphPlumbingBoundary m T :=
  Set.ext fun _ => ⟨fun h v p hp => h v (mem_univ v) p hp, fun h v _ p hp => h v p hp⟩

theorem unitPart_anti {W W' : Set (Fin k)} (h : W ⊆ W') : unitPart m T W' ⊆ unitPart m T W :=
  fun _ hz v hv p hp => hz v (h hv) p hp

theorem unitPart_insert (v : Fin k) (W : Set (Fin k)) :
    unitPart m T (insert v W) = unitPart m T {v} ∩ unitPart m T W := by
  ext z
  constructor
  · exact fun h => ⟨fun w hw => h w (.inl hw), fun w hw => h w (.inr hw)⟩
  · rintro ⟨h, h'⟩ w (hw | hw)
    exacts [h w hw, h' w hw]

theorem piece_mem_unitPart_singleton_self {v : Fin k} {p : TangentDisk (m + 1)} :
    piece v p ∈ unitPart m T {v} ↔ p.IsUnit := by
  constructor
  · exact fun h => h v rfl p rfl
  · rintro h w rfl q hq
    rwa [piece_injective _ hq]

/-- In a copy `w ≠ v` the points with a representative in the interior of the copy `v` are those
over the open plumbing disk. -/
theorem piece_mem_unitPart_singleton {v w : Fin k} (hvw : v ≠ w) {p : TangentDisk (m + 1)} :
    piece w p ∈ unitPart m T {v} ↔ (T.Adj v w → p ∉ openNode m v) := by
  constructor
  · rintro h ha ⟨⟨x, y⟩, hx : ‖x‖ < 1, rfl⟩
    let x' : PlumbingDisk m := ⟨x, mem_closedBall_zero_iff.2 hx.le⟩
    have h₀ : piece (T := T) v (nodeChart k w (y.1, x')) = piece w (nodeChart k v (x, y)) :=
      (piece_nodeChart ha.symm x' y).symm
    exact hx.ne ((TangentDisk.isUnit_nodeChart_iff w (y.1, x')).1 (h v rfl _ h₀))
  · rintro h _ rfl q hq
    obtain ⟨ha, x, y, rfl, rfl⟩ := (piece_eq_piece_iff hvw).1 hq
    have h₁ := fun hx => h ha (nodeChart_mem_openNode_iff.2 hx)
    exact (TangentDisk.isUnit_nodeChart_iff w (x.1, y)).2 (le_antisymm y.norm_le (not_lt.1 h₁))

theorem isClosed_unitPart_singleton (v : Fin k) : IsClosed (unitPart m T {v}) := by
  classical
  rw [← isQuotientMap_mk.isClosed_preimage]
  have h : mk ⁻¹' unitPart m T {v} = ({w | w = v}ᶜ ×ˢ univ ∪ univ ×ˢ {p | p.IsUnit}) ∩
      ({w | w ≠ v ∧ T.Adj v w}ᶜ ×ˢ univ ∪ univ ×ˢ (openNode m v)ᶜ) := by
    ext ⟨w, p⟩
    change piece w p ∈ unitPart m T {v} ↔ _
    by_cases hw : w = v
    · subst hw
      rw [piece_mem_unitPart_singleton_self]
      simp
    · rw [piece_mem_unitPart_singleton (Ne.symm hw)]
      simp [hw, imp_iff_not_or]
  rw [h]
  exact (((isClosed_discrete _).prod isClosed_univ).union
    (isClosed_univ.prod TangentDisk.isClosed_isUnit)).inter
      (((isClosed_discrete _).prod isClosed_univ).union
        (isClosed_univ.prod (isOpen_openNode v).isClosed_compl))

theorem isClosed_unitPart (W : Set (Fin k)) : IsClosed (unitPart m T W) := by
  have h : unitPart m T W = ⋂ v ∈ W, unitPart m T {v} := by
    ext z
    simp only [mem_iInter]
    exact ⟨fun h v hv w hw => h w (hw ▸ hv), fun h v hv => h v hv v rfl⟩
  rw [h]
  exact isClosed_biInter fun v _ => isClosed_unitPart_singleton v

theorem piece_preimage_unitPart (v : Fin k) : piece v ⁻¹' unitPart m T {v} = unitSet m :=
  Set.ext fun _ => piece_mem_unitPart_singleton_self

theorem unitPart_union_range (v : Fin k) : unitPart m T {v} ∪ range (piece v) = univ := by
  refine eq_univ_of_forall fun z => ?_
  by_cases hz : z ∈ range (piece (m := m) (T := T) v)
  · exact .inr hz
  · refine .inl ?_
    rintro w rfl p hp
    exact absurd ⟨p, hp⟩ hz

/-- **`Ȟⁱ(P, C(v)) ≅ Ȟⁱ(E, S)`**, where `C(v)` is the complement of the interior of the copy
`v`. -/
theorem bijective_pull_piece_unit (v : Fin k) (i : ℕ) : Function.Bijective
    (pull (continuous_piece (T := T) v) (piece_preimage_unitPart (m := m) v).ge i) :=
  bijective_pull_of_union (isClosedEmbedding_piece v) (isClosed_unitPart {v})
    (piece_preimage_unitPart v) i (unitPart_union_range v)

/-! ### The step along an edge -/

section Step

variable {W : Set (Fin k)} {v p : Fin k} (hv : v ∉ W) (hpv : T.Adj p v)
  (hW : ∀ w ∈ W, T.Adj w v → w = p)

/-- The copy `v` over the complement of the open plumbing disk at the centre `p`. -/
def outerPiece (v p : Fin k) (q : PlumbingDisk m × PlumbingDisk m) : GraphPlumbing m T :=
  piece v (outerDisk p q)

theorem isClosedEmbedding_outerPiece (v p : Fin k) :
    IsClosedEmbedding (outerPiece (m := m) (T := T) v p) :=
  (isClosedEmbedding_piece v).comp (isClosedEmbedding_outerDisk p)

include hv hW in
theorem outerPiece_mem (q : PlumbingDisk m × PlumbingDisk m) :
    outerPiece v p q ∈ unitPart m T W := by
  intro w hw q' hq'
  have hwv : w ≠ v := fun h => hv (h ▸ hw)
  obtain ⟨ha, x, y, rfl, h⟩ := (piece_eq_piece_iff hwv).1 hq'
  obtain rfl := hW w hw ha
  have h₁ : outerDisk w q ∉ openNode m w := by
    have := mem_range_self (f := outerDisk (m := m) w) q
    rwa [range_outerDisk] at this
  rw [h, nodeChart_mem_openNode_iff, not_lt] at h₁
  exact (TangentDisk.isUnit_nodeChart_iff v (x.1, y)).2 (le_antisymm y.norm_le h₁)

include hv hW in
theorem outerPiece_preimage :
    outerPiece v p ⁻¹' unitPart m T (insert v W) = squareSide m := by
  ext q
  rw [unitPart_insert]
  refine (and_iff_left (outerPiece_mem hv hW q)).trans ?_
  exact piece_mem_unitPart_singleton_self.trans (isUnit_outerDisk_iff p q)

include hv hW hpv in
theorem unitPart_union_outerPiece (hp : p ∈ W) :
    unitPart m T (insert v W) ∪ range (outerPiece v p) = unitPart m T W := by
  refine Subset.antisymm (union_subset (unitPart_anti (subset_insert v W)) ?_) fun z hz => ?_
  · rintro _ ⟨q, rfl⟩
    exact outerPiece_mem hv hW q
  · by_cases hz' : z ∈ unitPart m T {v}
    · exact .inl (by rw [unitPart_insert]; exact ⟨hz', hz⟩)
    · refine .inr ?_
      have h : ∃ q, piece v q = z ∧ ¬ q.IsUnit := by
        by_contra! h
        refine hz' ?_
        rintro w rfl q hq
        exact h q hq
      obtain ⟨q, rfl, hq⟩ := h
      have h₁ : q ∉ openNode m p :=
        (piece_mem_unitPart_singleton hpv.ne).1 (unitPart_anti (singleton_subset_iff.2 hp) hz) hpv
      have h₂ : q ∈ range (outerDisk (m := m) p) := by
        rw [range_outerDisk]
        exact h₁
      obtain ⟨t, rfl⟩ := h₂
      exact ⟨t, rfl⟩

end Step

/-! ### The classes of the copies -/

/-- **The class `u_v`** of `Ȟⁿ(P, C(v))` that restricts to the class `U` of `(E_v, S)`, extended to
the classes of `Ȟⁱ(P, C(v))` of every degree. -/
def extendClass (v : Fin k) {i : ℕ} (U : Coh (TangentDisk (m + 1)) (unitSet m) i) :
    Coh (GraphPlumbing m T) (unitPart m T {v}) i :=
  (LinearEquiv.ofBijective _ (bijective_pull_piece_unit (T := T) v i)).symm U

theorem pull_extendClass (v : Fin k) {i : ℕ} (U : Coh (TangentDisk (m + 1)) (unitSet m) i) :
    pull (continuous_piece (T := T) v) (piece_preimage_unitPart (m := m) v).ge i
      (extendClass v U) = U :=
  (LinearEquiv.ofBijective _ (bijective_pull_piece_unit (T := T) v i)).apply_symm_apply U

theorem unitPart_subset_singleton {W : Set (Fin k)} {v : Fin k} (hv : v ∈ W) :
    unitPart m T W ⊆ id ⁻¹' unitPart m T {v} := unitPart_anti (singleton_subset_iff.2 hv)

open Classical in
/-- The image of `u_v` in `Ȟⁿ(P, C(W))` for `v ∈ W`; it is `0` for `v ∉ W`. -/
def classIn (W : Set (Fin k)) {i : ℕ} (U : Coh (TangentDisk (m + 1)) (unitSet m) i) (v : Fin k) :
    Coh (GraphPlumbing m T) (unitPart m T W) i :=
  if hv : v ∈ W then pull continuous_id (unitPart_subset_singleton hv) i (extendClass v U) else 0

theorem classIn_of_mem {W : Set (Fin k)} {i : ℕ} (U : Coh (TangentDisk (m + 1)) (unitSet m) i)
    {v : Fin k} (hv : v ∈ W) : classIn (T := T) W U v =
      pull continuous_id (unitPart_subset_singleton hv) i (extendClass v U) :=
  dite_eq_left_of_eq_true (eq_true hv)

theorem classIn_of_notMem {W : Set (Fin k)} {i : ℕ} (U : Coh (TangentDisk (m + 1)) (unitSet m) i)
    {v : Fin k} (hv : v ∉ W) : classIn (T := T) W U v = 0 := dite_eq_right_of_eq_false (eq_false hv)

theorem pull_classIn {W : Set (Fin k)} {i : ℕ} (U : Coh (TangentDisk (m + 1)) (unitSet m) i)
    {v w : Fin k} (hw : w ≠ v) (h : unitPart m T (insert v W) ⊆ id ⁻¹' unitPart m T W) :
    pull continuous_id h i (classIn W U w) = classIn (insert v W) U w := by
  by_cases hwW : w ∈ W
  · rw [classIn_of_mem U hwW, classIn_of_mem U (mem_insert_of_mem v hwW)]
    exact pull_pull continuous_id continuous_id continuous_id (fun _ => rfl) _ _ _ _
  · rw [classIn_of_notMem U hwW, map_zero, classIn_of_notMem]
    rintro (h | h)
    exacts [hw h, hwW h]

/-! ### The cohomology of `(P, ∂P)` -/

section Relative

variable (U : Coh (TangentDisk (m + 1)) (unitSet m) (m + 1))

/-- The statement proved by induction along the tree. -/
structure RelativeClasses (W : Set (Fin k)) : Prop where
  subsingleton (i : ℕ) (hi : i ≠ m + 1) (hi' : i ≠ m + 1 + (m + 1)) :
    Subsingleton (Coh (GraphPlumbing m T) (unitPart m T W) i)
  top : ∃ x : Coh (GraphPlumbing m T) (unitPart m T W) (m + 1 + (m + 1)), IsGen x
  span (x : Coh (GraphPlumbing m T) (unitPart m T W) (m + 1)) :
    ∃ a : Fin k → ℤ, x = ∑ v, a v • classIn W U v
  indep (a : Fin k → ℤ) (h : ∑ v, a v • classIn (T := T) W U v = 0) : ∀ v ∈ W, a v = 0

variable {U}

theorem relativeClasses_singleton (hm : 1 ≤ m) (hU : IsGen U) (r : Fin k) :
    RelativeClasses (T := T) U {r} := by
  have hsum (a : Fin k → ℤ) : ∑ v, a v • classIn (T := T) {r} U v = a r • extendClass r U := by
    rw [Finset.sum_eq_single r (fun v _ hv => by rw [classIn_of_notMem U hv, zsmul_zero])
      (fun h => absurd (Finset.mem_univ r) h), classIn_of_mem U rfl, pull_id]
  have hU' : IsGen (extendClass (T := T) r U) := by
    refine IsGen.of_map (bijective_pull_piece_unit (T := T) r (m + 1)) ?_
    rwa [pull_extendClass]
  refine ⟨fun i hi hi' => ?_, ?_, fun x => ?_, fun a h => ?_⟩
  · have := subsingleton_coh_unit hi hi'
    exact (bijective_pull_piece_unit (T := T) r i).1.subsingleton
  · obtain ⟨x, hx⟩ := exists_isGen_unit_top hm
    obtain ⟨y, rfl⟩ := (bijective_pull_piece_unit (T := T) r _).2 x
    exact ⟨y, hx.of_map (bijective_pull_piece_unit (T := T) r _)⟩
  · obtain ⟨c, rfl⟩ := hU'.2 x
    exact ⟨fun _ => c, (hsum fun _ => c).symm⟩
  · rw [hsum] at h
    rintro _ rfl
    exact hU'.smul_eq_zero h

theorem relativeClasses_insert (hm : 1 ≤ m) (hU : IsGen U) {W : Set (Fin k)} {v p : Fin k}
    (hv : v ∉ W) (hp : p ∈ W) (hpv : T.Adj p v) (hW : ∀ w ∈ W, T.Adj w v → w = p)
    (h : RelativeClasses (T := T) U W) : RelativeClasses (T := T) U (insert v W) := by
  have hj := isClosedEmbedding_outerPiece (m := m) (T := T) v p
  have hA := isClosed_unitPart (m := m) (T := T) (insert v W)
  have hB := unitPart_union_outerPiece (m := m) hv hpv hW hp
  have hD := outerPiece_preimage (m := m) hv hW
  have hBA : unitPart m T (insert v W) ⊆ id ⁻¹' unitPart m T W :=
    unitPart_anti (subset_insert v W)
  -- the restriction of `u_v` generates the group of the attached piece
  have hgen : IsGen (pull hj.continuous hD.ge (m + 1) (classIn (insert v W) U v)) := by
    rw [classIn_of_mem U (mem_insert v W), pull_pull hj.continuous continuous_id hj.continuous
      (fun _ => rfl) _ _ (hD.ge.trans (preimage_mono (unitPart_subset_singleton
        (mem_insert v W))))]
    have h₁ := hU.map (bijective_pull_outerDisk (m := m) p hm)
    rw [← pull_extendClass (T := T) v U, pull_pull _ (continuous_piece v) hj.continuous
      (fun _ => rfl)] at h₁
    exact h₁
  have hzero (w : Fin k) (hw : w ≠ v) :
      pull hj.continuous hD.ge (m + 1) (classIn (insert v W) U w) = 0 := by
    rw [← pull_classIn U hw hBA]
    exact (exact_pull hj hA hB hD (m + 1) _).2 ⟨_, rfl⟩
  have hsum (a : Fin k → ℤ) : ∑ w, a w • classIn (T := T) (insert v W) U w =
      pull continuous_id hBA (m + 1) (∑ w, a w • classIn W U w) +
        a v • classIn (insert v W) U v := by
    rw [map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ v),
      ← Finset.add_sum_erase _ (fun w => pull continuous_id hBA (m + 1) (a w • classIn W U w))
        (Finset.mem_univ v), classIn_of_notMem U hv, zsmul_zero, map_zero, zero_add]
    refine (add_comm _ _).trans (congrArg (· + _) ?_)
    refine (Finset.sum_congr rfl fun w hw => ?_)
    rw [map_zsmul, pull_classIn U (Finset.ne_of_mem_erase hw)]
  have hr (a : Fin k → ℤ) : pull hj.continuous hD.ge (m + 1)
      (∑ w, a w • classIn (insert v W) U w) =
        a v • pull hj.continuous hD.ge (m + 1) (classIn (insert v W) U v) := by
    rw [map_sum, Finset.sum_eq_single v (fun w _ hw => by
      rw [map_zsmul, hzero w hw, zsmul_zero]) (fun h => absurd (Finset.mem_univ v) h), map_zsmul]
  refine ⟨fun i hi hi' => ?_, ?_, fun x => ?_, fun a ha => ?_⟩
  · have h₁ := h.subsingleton i hi hi'
    have h₂ := subsingleton_coh_squareSide (m := m) hi
    refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨z, rfl⟩ := (exact_pull hj hA hB hD i x).1 (Subsingleton.elim _ _)
    rw [Subsingleton.elim z 0, map_zero]
  · obtain ⟨x, hx⟩ := h.top
    have h₁ := subsingleton_coh_squareSide (m := m) (i := m + 1 + (m + 1)) (by omega)
    have h₂ := subsingleton_coh_squareSide (m := m) (i := m + 1 + m) (by omega)
    obtain ⟨δ, -, hδ⟩ := exists_connecting hj hA hB hD (m + 1 + m)
    refine ⟨pull continuous_id hBA (m + 1 + (m + 1)) x, hx.map
      ⟨(injective_iff_map_eq_zero _).2 fun y hy => ?_, fun y => ?_⟩⟩
    · obtain ⟨z, rfl⟩ := (hδ y).1 hy
      rw [Subsingleton.elim z 0, map_zero]
    · exact (exact_pull hj hA hB hD _ y).1 (Subsingleton.elim _ _)
  · obtain ⟨c, hc⟩ := hgen.2 (pull hj.continuous hD.ge (m + 1) x)
    have h₁ : pull hj.continuous hD.ge (m + 1) (x - c • classIn (insert v W) U v) = 0 := by
      rw [map_sub, map_zsmul, sub_eq_zero]
      exact hc.symm
    obtain ⟨y, hy⟩ := (exact_pull hj hA hB hD (m + 1) _).1 h₁
    obtain ⟨a, rfl⟩ := h.span y
    refine ⟨Function.update a v c, ?_⟩
    have h₂ : ∑ w, Function.update a v c w • classIn (T := T) W U w = ∑ w, a w • classIn W U w := by
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hw : w = v
      · rw [hw, classIn_of_notMem U hv, zsmul_zero, zsmul_zero]
      · rw [Function.update_of_ne hw]
    rw [hsum, h₂, Function.update_self]
    exact sub_eq_iff_eq_add.1 hy.symm
  · have h₁ := (hr a).symm.trans ((congrArg _ ha).trans (map_zero _))
    have h₂ : a v = 0 := hgen.smul_eq_zero h₁
    have h₃ : Function.Injective (pull continuous_id hBA (m + 1)) := by
      have := subsingleton_coh_squareSide (m := m) (i := m) (by omega)
      obtain ⟨δ, -, hδ⟩ := exists_connecting hj hA hB hD m
      refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
      obtain ⟨z, rfl⟩ := (hδ y).1 hy
      rw [Subsingleton.elim z 0, map_zero]
    rw [hsum, h₂, zero_smul, add_zero] at ha
    have h₄ := h.indep a (h₃ (ha.trans (map_zero _).symm))
    rintro w (rfl | hw)
    exacts [h₂, h₄ w hw]

/-- **The cohomology of `(P, ∂P)`** for the plumbing along a tree, `n ≥ 2`: the classes `u_v` that
extend a Thom class `U` of the copies are a basis of `Ȟⁿ(P, ∂P)`, `Ȟ²ⁿ(P, ∂P) = ℤ`, and the other
groups vanish. -/
theorem relative_classes (hT : T.IsTree) (hm : 1 ≤ m) (hU : IsGen U) :
    RelativeClasses (T := T) U univ :=
  have ⟨r⟩ := hT.connected.nonempty
  isTree_induction hT r (relativeClasses_singleton hm hU r)
    fun _ _ _ hv hp hpv hW h => relativeClasses_insert hm hU hv hp hpv hW h

end Relative

/-! ### The cohomology of `P` -/

section Absolute

variable (m T) in
/-- The union of the copies `v ∈ W`. -/
def copies (W : Set (Fin k)) : Set (GraphPlumbing m T) := ⋃ v ∈ W, range (piece v)

theorem isClosed_copies (W : Set (Fin k)) : IsClosed (copies m T W) :=
  (toFinite W).isClosed_biUnion fun v _ => (isClosedEmbedding_piece v).isClosed_range

theorem copies_univ : copies m T univ = univ :=
  eq_univ_of_forall fun z => by
    obtain ⟨v, p, rfl⟩ := exists_piece z
    exact mem_biUnion (mem_univ v) (mem_range_self p)

theorem copies_insert (v : Fin k) (W : Set (Fin k)) :
    copies m T W ∪ range (piece v) = copies m T (insert v W) := by
  rw [copies, copies, biUnion_insert, union_comm]

theorem copies_singleton (r : Fin k) : ∅ ∪ range (piece r) = copies m T {r} := by
  rw [copies, biUnion_singleton, empty_union]

theorem copies_mono {W W' : Set (Fin k)} (h : W ⊆ W') : copies m T W ⊆ copies m T W' :=
  biUnion_subset_biUnion_left h

/-- The intersection of the copy `v` with the union of the copies in `W`, if only `p ∈ W` is
adjacent to `v`. -/
theorem piece_preimage_copies {W : Set (Fin k)} {v p : Fin k} (hv : v ∉ W) (hp : p ∈ W)
    (hpv : T.Adj p v) (hW : ∀ w ∈ W, T.Adj w v → w = p) :
    piece v ⁻¹' copies m T W = range (nodeDisk p) := by
  ext q
  constructor
  · intro h
    obtain ⟨w, hw, q', hq'⟩ := mem_iUnion₂.1 h
    have hwv : w ≠ v := fun h => hv (h ▸ hw)
    obtain ⟨ha, x, y, rfl, rfl⟩ := (piece_eq_piece_iff hwv).1 hq'
    obtain rfl := hW w hw ha
    exact ⟨(y, x), rfl⟩
  · rintro ⟨t, rfl⟩
    exact mem_iUnion₂.2 ⟨p, hp, nodeChart k v (t.2.1, t.1), piece_nodeChart hpv t.2 t.1⟩

/-- **The plumbing along a tree is path connected.** -/
theorem pathConnectedSpace (hT : T.IsTree) : PathConnectedSpace (GraphPlumbing m T) := by
  obtain ⟨r⟩ := hT.connected.nonempty
  rw [pathConnectedSpace_iff_univ, ← copies_univ]
  refine isTree_induction hT r (P := fun W => IsPathConnected (copies m T W)) ?_ ?_
  · have h : copies m T {r} = range (piece r) := biUnion_singleton r _
    rw [h]
    exact isPathConnected_range (continuous_piece r)
  · intro W v p hv hp hpv hW h
    rw [← copies_insert]
    refine h.union (isPathConnected_range (continuous_piece v)) ?_
    have h₁ : nodeDisk p (diskCentre m, diskCentre m) ∈ piece v ⁻¹' copies m T W := by
      rw [piece_preimage_copies hv hp hpv hW]
      exact mem_range_self _
    exact ⟨_, h₁, mem_range_self _⟩

/-- **`Ȟ⁰(P) = ℤ`**. -/
theorem exists_isGen_coh_zero (hT : T.IsTree) : ∃ x : Coh (GraphPlumbing m T) ∅ 0, IsGen x :=
  have := pathConnectedSpace (m := m) hT
  exists_isGen_zero

/-- The statement proved by induction along the tree, for the pair of `P` and the union of the
copies in `W`. -/
structure AbsoluteClasses (W : Set (Fin k)) : Prop where
  subsingleton (i : ℕ) (hi : i ≠ m + 1) :
    Subsingleton (Coh (GraphPlumbing m T) (copies m T W) i)
  eq_zero (x : Coh (GraphPlumbing m T) (copies m T W) (m + 1))
    (h : ∀ v, pull (A := ∅) (continuous_piece v) (empty_subset _) (m + 1) x = 0) : x = 0
  exists_eq (f : Fin k → Coh (TangentDisk (m + 1)) ∅ (m + 1)) (h : ∀ v ∈ W, f v = 0) :
    ∃ x : Coh (GraphPlumbing m T) (copies m T W) (m + 1),
      ∀ v, pull (A := ∅) (continuous_piece v) (empty_subset _) (m + 1) x = f v

theorem absoluteClasses_univ : AbsoluteClasses (m := m) (T := T) univ := by
  have h (i : ℕ) : Subsingleton (Coh (GraphPlumbing m T) (copies m T univ) i) := by
    rw [copies_univ]
    exact subsingleton_coh_univ
  exact ⟨fun i _ => h i, fun x _ => (h _).elim _ _, fun f hf => ⟨0, fun v => by
    rw [map_zero, hf v (mem_univ v)]⟩⟩

theorem subsingleton_coh_nodeDisk (p : Fin k) {i : ℕ} (hi : i ≠ m + 1) :
    Subsingleton (Coh (TangentDisk (m + 1)) (range (nodeDisk p)) i) := by
  have h : outerDisk p ⁻¹' range (nodeDisk p) = squareFront m :=
    Set.ext (outerDisk_mem_range_nodeDisk_iff p)
  have := subsingleton_coh_squareFront (m := m) hi
  exact (bijective_pull_of_union (isClosedEmbedding_outerDisk p)
    (isClosedEmbedding_nodeDisk p).isClosed_range h i (range_nodeDisk_union p)).1.subsingleton

theorem absoluteClasses_of_insert {W : Set (Fin k)} {v p : Fin k}
    (hv : v ∉ W) (hp : p ∈ W) (hpv : T.Adj p v) (hW : ∀ w ∈ W, T.Adj w v → w = p)
    (h : AbsoluteClasses (m := m) (T := T) (insert v W)) :
    AbsoluteClasses (m := m) (T := T) W := by
  have hj := isClosedEmbedding_piece (m := m) (T := T) v
  have hA := isClosed_copies (m := m) (T := T) W
  have hB := copies_insert (m := m) (T := T) v W
  have hD := piece_preimage_copies (m := m) hv hp hpv hW
  have hAB : copies m T W ⊆ id ⁻¹' copies m T (insert v W) := copies_mono (subset_insert v W)
  have hf := bijective_pull_forget (isClosedEmbedding_nodeDisk (m := m) p) (Nat.succ_ne_zero m)
    (empty_subset _)
  refine ⟨fun i hi => ?_, fun x hx => ?_, fun f hf' => ?_⟩
  · have h₁ := h.subsingleton i hi
    have h₂ := subsingleton_coh_nodeDisk (m := m) p hi
    refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨z, rfl⟩ := (exact_pull hj hA hB hD i x).1 (Subsingleton.elim _ _)
    rw [Subsingleton.elim z 0, map_zero]
  · have h₁ : pull hj.continuous hD.ge (m + 1) x = 0 := by
      refine hf.1 (Eq.trans ?_ (map_zero _).symm)
      rw [pull_pull continuous_id hj.continuous (continuous_piece v) (fun _ => rfl) _ _
        (empty_subset _)]
      exact hx v
    obtain ⟨z, rfl⟩ := (exact_pull hj hA hB hD (m + 1) x).1 h₁
    rw [h.eq_zero z fun w => ?_, map_zero]
    rw [← hx w, pull_pull (continuous_piece w) continuous_id (continuous_piece w) (fun _ => rfl)]
  · obtain ⟨y, hy⟩ := hf.2 (f v)
    have h₀ := h.subsingleton (m + 1 + 1) (by omega)
    obtain ⟨δ, hδ, -⟩ := exists_connecting hj hA hB hD (m + 1)
    obtain ⟨x, rfl⟩ := (hδ y).1 (Subsingleton.elim _ _)
    rw [pull_pull continuous_id hj.continuous (continuous_piece v) (fun _ => rfl) _ _
      (empty_subset _)] at hy
    obtain ⟨z, hz⟩ := h.exists_eq
      (fun w => f w - pull (A := ∅) (continuous_piece w) (empty_subset _) (m + 1) x) (by
        rintro w (rfl | hw)
        · rw [hy, sub_self]
        · rw [hf' w hw, zero_sub, neg_eq_zero]
          have h₂ : range (piece w) ⊆ copies m T W := subset_biUnion_of_mem (u := fun v =>
            range (piece (m := m) (T := T) v)) hw
          have h₃ : univ ⊆ piece (m := m) (T := T) w ⁻¹' copies m T W :=
            fun q _ => h₂ (mem_range_self q)
          exact pull_eq_zero (continuous_piece w) (empty_subset univ) rfl h₃ x)
    refine ⟨x + pull continuous_id hAB (m + 1) z, fun w => ?_⟩
    rw [map_add, pull_pull (continuous_piece w) continuous_id (continuous_piece w) (fun _ => rfl)
      _ _ (empty_subset _), hz w, add_sub_cancel]

theorem absoluteClasses_singleton (hT : T.IsTree) (r : Fin k) :
    AbsoluteClasses (m := m) (T := T) {r} :=
  isTree_induction hT r (P := fun W => AbsoluteClasses (m := m) (T := T) W →
    AbsoluteClasses (m := m) (T := T) {r}) id (fun _ _ _ hv hp hpv hW h h' =>
      h (absoluteClasses_of_insert hv hp hpv hW h')) absoluteClasses_univ

/-- **`Ȟⁱ(P) = 0`** for `i ≠ 0, n`, for the plumbing along a tree. -/
theorem subsingleton_coh (hT : T.IsTree) {i : ℕ} (hi : i ≠ 0) (hi' : i ≠ m + 1) :
    Subsingleton (Coh (GraphPlumbing m T) ∅ i) := by
  obtain ⟨r⟩ := hT.connected.nonempty
  have h₁ := (absoluteClasses_singleton (m := m) hT r).subsingleton i hi'
  have h₂ : Subsingleton (Coh (TangentDisk (m + 1)) (piece (m := m) (T := T) r ⁻¹' ∅) i) :=
    subsingleton_coh_bundle (m := m) hi hi'
  have hB := copies_singleton (m := m) (T := T) r
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨z, rfl⟩ := (exact_pull (isClosedEmbedding_piece (T := T) r) isClosed_empty hB rfl i x).1
    (Subsingleton.elim _ _)
  rw [Subsingleton.elim z 0, map_zero]

variable (m T) in
/-- The restrictions `Ȟⁿ(P) → ∏_v Ȟⁿ(E_v)` to the copies. -/
def restrict : Coh (GraphPlumbing m T) ∅ (m + 1) →+
    (Fin k → Coh (TangentDisk (m + 1)) ∅ (m + 1)) :=
  AddMonoidHom.mk'
    (fun x v => pull (A := ∅) (continuous_piece v) (empty_subset _) (m + 1) x)
    fun _ _ => funext fun _ => map_add _ _ _

theorem restrict_apply (x : Coh (GraphPlumbing m T) ∅ (m + 1)) (v : Fin k) : restrict m T x v =
    pull (A := ∅) (continuous_piece v) (empty_subset _) (m + 1) x := rfl

/-- **`Ȟⁿ(P) ≅ ∏_v Ȟⁿ(E_v)`** by the restrictions to the copies, for the plumbing along a tree. As
`Ȟⁿ(E_v) = ℤ`, the group `Ȟⁿ(P)` is free with one generator for each vertex. -/
theorem bijective_restrict (hT : T.IsTree) : Function.Bijective (restrict m T) := by
  obtain ⟨r⟩ := hT.connected.nonempty
  have h := absoluteClasses_singleton (m := m) hT r
  have hj := isClosedEmbedding_piece (m := m) (T := T) r
  have hB := copies_singleton (m := m) (T := T) r
  have h₀ : ∅ ⊆ id ⁻¹' copies m T {r} := empty_subset _
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨z, rfl⟩ := (exact_pull hj isClosed_empty hB rfl (m + 1) x).1 (congrFun hx r)
    rw [h.eq_zero z fun w => ?_, map_zero]
    refine Eq.trans ?_ (congrFun hx w)
    rw [restrict_apply, pull_pull (continuous_piece w) continuous_id
      (continuous_piece w) (fun _ => rfl)]
  · intro f
    have h₁ := h.subsingleton (m + 1 + 1) (by omega)
    obtain ⟨δ, hδ, -⟩ := exists_connecting hj isClosed_empty hB rfl (m + 1)
    obtain ⟨x, hx⟩ := (hδ (f r)).1 (Subsingleton.elim _ _)
    obtain ⟨z, hz⟩ := h.exists_eq
      (fun w => f w - pull (A := ∅) (continuous_piece w) (empty_subset _) (m + 1) x) (by
        rintro _ rfl
        exact sub_eq_zero.2 hx.symm)
    refine ⟨x + pull continuous_id h₀ (m + 1) z, funext fun w => ?_⟩
    rw [restrict_apply, map_add, pull_pull (continuous_piece w) continuous_id (continuous_piece w)
      (fun _ => rfl) _ _ (empty_subset _), hz w, add_sub_cancel]

end Absolute

end GraphPlumbing

end TopComb
