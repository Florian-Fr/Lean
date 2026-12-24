module

public import TopComb.EquivariantHomotopy.StableStem.FixedDegree
public import TopComb.EquivariantHomotopy.StableTheory.OrbitCollapse
public import TopComb.BurnsideRing.Basic

/-!
# The index map of a finite `G`-set in a representation

Let `S` be a finite `G`-set which is embedded in a representation `V` with invariant norm by a
`G`-map `a : S → V`, and let `ε` be so small that the balls of radius `ε` about the points `a(s)`
are disjoint. The union `U` of these balls is an equivariant neighbourhood of `S` with the
retraction `r : U → S` to the centres. The construction of the Lefschetz–Dold index (T. tom Dieck,
*Transformation Groups*, de Gruyter, 1987, pp. 156–157) gives the pointed `G`-map
`S^V → V / (V ∖ U) → S^V`, `v ↦ v - r(v)`, which we write with the homeomorphism
`v ↦ v / (ε - ‖v‖)` of the ball of radius `ε` with `V`.

* `TopComb.SeparatedPoints`: the data `a`, `ε`.
* `TopComb.SeparatedPoints.indexMap`: the map `S^V → S^V` which is
  `v ↦ (v - a(s)) / (ε - ‖v - a(s)‖)`
  in the ball about `a(s)` and `∞` outside the balls.
* `TopComb.SeparatedPoints.sphereFixedDegree_indexMap`: its degree on the fixed points of `H` is the
  number `|S^H|` of fixed points of `H` in `S`.
* `TopComb.selfMapDegree_eq_sum`: the degree of a map which is glued from finitely many maps with
  disjoint supports.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint unitInterval Metric TauCeti

namespace TopComb

/-! ### The degree of a finite sum of maps with disjoint supports -/

/-- **The degree of a finite sum.** Let `E_i` be disjoint closed subsets of `U`, let `c_i : U → U`
be maps with the value `y` outside `E_i`, and let `F` agree with `c_i` on `E_i` for `i ∈ T` and have
the value `y` outside the union of these sets. Then `deg F` is the sum of the degrees of the
`c_i`. -/
theorem selfMapDegree_eq_sum {U : Type} [TopologicalSpace U] [T2Space U] {n : ℕ} (hn : 0 < n)
    {ι : Type*} {E : ι → Set U} (hE : ∀ i, IsClosed (E i))
    (hd : ∀ i j, i ≠ j → Disjoint (E i) (E j)) {c : ι → C(U, U)} {y : U}
    (hc : ∀ i, ∀ x ∉ E i, c i x = y) (T : Finset ι) :
    ∀ F : C(U, U), (∀ i ∈ T, ∀ x ∈ E i, F x = c i x) → (∀ x, (∀ i ∈ T, x ∉ E i) → F x = y) →
      selfMapDegree n F = ∑ i ∈ T, selfMapDegree n (c i) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro F _ h
    have h1 : F = ContinuousMap.const U y := ContinuousMap.ext fun x ↦ h x fun i hi ↦
      absurd hi (Finset.notMem_empty i)
    rw [h1, selfMapDegree_const hn, Finset.sum_empty]
  | insert i T hi ih =>
    intro F h1 h2
    have hfr : ∀ x ∈ frontier (E i), y = F x := fun x hx ↦ by
      have h3 : x ∈ closure (E i)ᶜ := by
        rw [closure_compl]
        exact hx.2
      have h4 : closure (E i)ᶜ ⊆ {x | c i x = y} :=
        closure_minimal (hc i) (isClosed_eq (c i).continuous continuous_const)
      exact ((h1 i (Finset.mem_insert_self i T) x ((hE i).frontier_subset hx)).trans (h4 h3)).symm
    let F' : C(U, U) := ⟨(E i).piecewise (fun _ ↦ y) F,
      continuous_const.piecewise hfr F.continuous⟩
    have hF1 : ∀ x ∈ E i, F' x = y := fun x hx ↦ piecewise_eq_of_mem (E i) (fun _ ↦ y) F hx
    have hF2 : ∀ x ∉ E i, F' x = F x := fun x hx ↦ piecewise_eq_of_notMem (E i) (fun _ ↦ y) F hx
    have hT : ∀ j ∈ T, ∀ x ∈ E j, x ∉ E i := fun j hj x hx hx' ↦
      disjoint_left.1 (hd j i (ne_of_mem_of_not_mem hj hi)) hx hx'
    have h3 := ih F' (fun j hj x hx ↦ (hF2 x (hT j hj x hx)).trans
      (h1 j (Finset.mem_insert_of_mem hj) x hx)) fun x hx ↦ by
        by_cases hx' : x ∈ E i
        · exact hF1 x hx'
        · refine (hF2 x hx').trans (h2 x fun j hj ↦ ?_)
          rcases Finset.mem_insert.1 hj with rfl | hj
          · exact hx'
          · exact hx j hj
    rw [Finset.sum_insert hi, ← h3]
    refine selfMapDegree_eq_add hn (E₁ := E i) (E₂ := ⋃ j ∈ T, E j) (y := y) (hE i)
      (T.finite_toSet.isClosed_biUnion fun j _ ↦ hE j)
      (disjoint_left.2 fun x hx hx' ↦ ?_) (fun x hx ↦ ?_) fun x hx ↦ ⟨(hF2 x hx).symm, hc i x hx⟩
    · obtain ⟨j, hj, h4⟩ := mem_iUnion₂.1 hx'
      exact hT j hj x h4 hx
    · have hx' : ∀ j ∈ T, x ∉ E j := fun j hj h ↦ hx (mem_iUnion₂.2 ⟨j, hj, h⟩)
      by_cases h4 : x ∈ E i
      · exact ⟨h1 i (Finset.mem_insert_self i T) x h4, hF1 x h4⟩
      · have h5 : F x = y := h2 x fun j hj ↦ by
          rcases Finset.mem_insert.1 hj with rfl | hj
          · exact h4
          · exact hx' j hj
        exact ⟨h5.trans (hc i x h4).symm, (hF2 x h4).trans h5⟩

/-! ### The collapse onto one ball -/

section Ball

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {v₀ : V} {ε : ℝ}

/-- The collapse onto the ball about `v₀` has a finite value exactly inside the open ball. -/
theorem sphereBallMap_zero_eq_infty_iff {v : V} :
    sphereBallMap v₀ ε 0 (v : OnePoint V) = ∞ ↔ ε ≤ ‖v - v₀‖ := by
  have h1 : ballScale v₀ ε 0 v = ε - ‖v - v₀‖ := by simp [ballScale]
  by_cases h : 0 < ballScale v₀ ε 0 v
  · rw [sphereBallMap_of_pos v₀ ε h]
    exact iff_of_false (OnePoint.coe_ne_infty _) (by linarith)
  · rw [sphereBallMap_of_not_pos v₀ ε h]
    exact iff_of_true rfl (by linarith)

/-- Translation by `g` maps the collapse for `v₀` to the collapse for `g v₀`. -/
theorem sphereBallMap_smul_smul {G : Type*} [Group G] [DistribMulAction G V] [SMulCommClass G ℝ V]
    (hnorm : ∀ (g : G) (v : V), ‖g • v‖ = ‖v‖) (g : G) (s : I) (x : OnePoint V) :
    sphereBallMap (g • v₀) ε s (g • x) = g • sphereBallMap v₀ ε s x := by
  cases x with
  | infty => rfl
  | coe v =>
    have h1 : ballScale (g • v₀) ε s (g • v) = ballScale v₀ ε s v := by
      rw [ballScale, ← smul_sub, hnorm]
      rfl
    have h2 : ballShift (g • v₀) s (g • v) = g • ballShift v₀ s v := by
      rw [ballShift, ballShift, smul_sub, smul_comm g (1 - (s : ℝ)) v₀]
    change sphereBallMap (g • v₀) ε s ((g • v : V) : OnePoint V) = _
    by_cases hv : 0 < ballScale v₀ ε s v
    · rw [sphereBallMap_of_pos _ ε (h1 ▸ hv), sphereBallMap_of_pos v₀ ε hv, h1, h2, ← smul_comm]
      rfl
    · rw [sphereBallMap_of_not_pos _ ε (h1 ▸ hv), sphereBallMap_of_not_pos v₀ ε hv]
      rfl

end Ball

/-! ### Embedded finite `G`-sets -/

variable {G : Type*} [Group G]

variable (G) in
/-- **An embedding of a `G`-set `S` in a representation `V`** with invariant norm: a `G`-map
`a : S → V` to the unit ball of `V`, together with a radius `ε ≤ 1` such that the closed balls of
radius `ε` about the points `a(s)` are disjoint. -/
structure SeparatedPoints (S V : Type*) [MulAction G S] [NormedAddCommGroup V]
    [DistribMulAction G V] where
  /-- The points `a(s)`. -/
  point : S → V
  /-- The radius `ε` of the balls. -/
  radius : ℝ
  point_smul : ∀ (g : G) (s : S), point (g • s) = g • point s
  norm_point_le : ∀ s, ‖point s‖ ≤ 1
  radius_pos : 0 < radius
  radius_le : radius ≤ 1
  separated : ∀ s t, s ≠ t → 2 * radius < ‖point s - point t‖
  norm_smul : ∀ (g : G) (v : V), ‖g • v‖ = ‖v‖

namespace SeparatedPoints

section Map

variable {S V : Type*} [MulAction G S] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [DistribMulAction G V] (a : SeparatedPoints G S V)

/-- The closed ball of radius `ε` about `a(s)`, as a subset of `S^V`. -/
def ball (s : S) : Set (OnePoint V) := (↑) '' closedBall (a.point s) a.radius

omit [NormedSpace ℝ V] in
theorem coe_mem_ball {s : S} {v : V} :
    (v : OnePoint V) ∈ a.ball s ↔ ‖v - a.point s‖ ≤ a.radius := by
  rw [ball, OnePoint.coe_injective.mem_set_image, mem_closedBall_iff_norm]

theorem isClosed_ball [FiniteDimensional ℝ V] (s : S) : IsClosed (a.ball s) :=
  have : ProperSpace V := FiniteDimensional.proper_real V
  OnePoint.isClosed_image_coe.2 ⟨isClosed_closedBall, isCompact_closedBall _ _⟩

omit [NormedSpace ℝ V] in
theorem disjoint_ball {s t : S} (h : s ≠ t) : Disjoint (a.ball s) (a.ball t) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨v, hv, rfl⟩ hv'
  have h1 := a.coe_mem_ball.1 hv'
  have h2 := mem_closedBall_iff_norm.1 hv
  have h3 := a.separated s t h
  have h4 := norm_sub_le (v - a.point t) (v - a.point s)
  rw [show v - a.point t - (v - a.point s) = a.point s - a.point t by abel] at h4
  linarith

/-- The collapse `S^V → S^V` onto the ball about `a(s)`. -/
def collapse (s : S) (x : OnePoint V) : OnePoint V := sphereBallMap (a.point s) a.radius 0 x

theorem collapse_eq_infty {s : S} {x : OnePoint V} (h : x ∉ a.ball s) : a.collapse s x = ∞ := by
  cases x with
  | infty => rfl
  | coe v =>
    exact sphereBallMap_zero_eq_infty_iff.2 (not_le.1 fun h1 ↦ h (a.coe_mem_ball.2 h1)).le

open Classical in
/-- The underlying function of the index map. -/
def indexFun (x : OnePoint V) : OnePoint V :=
  if h : ∃ s, x ∈ a.ball s then a.collapse h.choose x else ∞

theorem indexFun_of_mem {s : S} {x : OnePoint V} (h : x ∈ a.ball s) :
    a.indexFun x = a.collapse s x := by
  have h1 : ∃ s, x ∈ a.ball s := ⟨s, h⟩
  have h2 : h1.choose = s := by
    by_contra h3
    exact disjoint_left.1 (a.disjoint_ball h3) h1.choose_spec h
  rw [indexFun, dite_eq_left h1, h2]

theorem indexFun_of_notMem {x : OnePoint V} (h : ∀ s, x ∉ a.ball s) : a.indexFun x = ∞ :=
  dite_eq_right fun ⟨s, hs⟩ ↦ h s hs

theorem continuous_collapse [FiniteDimensional ℝ V] (s : S) : Continuous (a.collapse s) :=
  (continuous_sphereBallMap (a.norm_point_le s) a.radius_pos a.radius_le).comp
    (continuous_const.prodMk continuous_id)

theorem continuous_indexFun [Finite S] [FiniteDimensional ℝ V] : Continuous a.indexFun := by
  let C : Option S → Set (OnePoint V) := fun o ↦ o.elim {x | ∀ s, a.collapse s x = ∞} a.ball
  have hC : ∀ x, ∃ o, x ∈ C o := fun x ↦ by
    by_cases h : ∃ s, x ∈ a.ball s
    · obtain ⟨s, hs⟩ := h
      exact ⟨Option.some s, hs⟩
    · exact ⟨none, fun s ↦ a.collapse_eq_infty fun hs ↦ h ⟨s, hs⟩⟩
  refine (locallyFinite_of_finite C).continuous (eq_univ_of_forall fun x ↦ mem_iUnion.2 (hC x))
    (fun o ↦ ?_) fun o ↦ ?_
  · cases o with
    | none =>
      change IsClosed {x | ∀ s, a.collapse s x = ∞}
      rw [ofPred_forall]
      exact isClosed_iInter fun s ↦ isClosed_eq (a.continuous_collapse s) continuous_const
    | some s => exact a.isClosed_ball s
  · cases o with
    | none =>
      refine (continuousOn_const (c := ∞)).congr fun x hx ↦ ?_
      by_cases h : ∃ s, x ∈ a.ball s
      · obtain ⟨s, hs⟩ := h
        exact (a.indexFun_of_mem hs).trans (hx s)
      · exact a.indexFun_of_notMem fun s hs ↦ h ⟨s, hs⟩
    | some s => exact (a.continuous_collapse s).continuousOn.congr fun x hx ↦ a.indexFun_of_mem hx

omit [NormedSpace ℝ V] in
theorem smul_mem_ball (g : G) {s : S} {x : OnePoint V} (h : x ∈ a.ball s) :
    g • x ∈ a.ball (g • s) := by
  obtain ⟨v, hv, rfl⟩ := h
  refine (a.coe_mem_ball (v := g • v)).2 ?_
  rw [a.point_smul, ← smul_sub, a.norm_smul]
  exact mem_closedBall_iff_norm.1 hv

theorem indexFun_smul [SMulCommClass G ℝ V] (g : G) (x : OnePoint V) :
    a.indexFun (g • x) = g • a.indexFun x := by
  by_cases h : ∃ s, x ∈ a.ball s
  · obtain ⟨s, hs⟩ := h
    rw [a.indexFun_of_mem hs, a.indexFun_of_mem (a.smul_mem_ball g hs), collapse, a.point_smul]
    exact sphereBallMap_smul_smul a.norm_smul g 0 x
  · rw [a.indexFun_of_notMem fun s hs ↦ h ⟨s, hs⟩, a.indexFun_of_notMem fun s hs ↦ ?_]
    · rfl
    · have h1 := a.smul_mem_ball g⁻¹ hs
      rw [inv_smul_smul] at h1
      exact h ⟨_, h1⟩

/-- **The index map** of an embedded finite `G`-set `S` (T. tom Dieck, *Transformation Groups*,
pp. 156–157): the pointed `G`-map `S^V → S^V` which is `v ↦ (v - a(s)) / (ε - ‖v - a(s)‖)` in the
ball of radius `ε` about `a(s)`, for all `s ∈ S`, and `∞` outside the balls. -/
def indexMap [Finite S] [FiniteDimensional ℝ V] [SMulCommClass G ℝ V] : SphereSelfMap G V :=
  ⟨⟨⟨a.indexFun, a.continuous_indexFun⟩, a.indexFun_smul⟩, a.indexFun_of_notMem fun _ h ↦ by
    obtain ⟨v, -, hv⟩ := h
    exact OnePoint.coe_ne_infty v hv⟩

end Map

/-! ### The degrees of the index map -/

section Degree

variable {G S V : Type} [Group G] [MulAction G S] [Finite S] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V]
  (a : SeparatedPoints G S V)

/-- **The degrees of the index map** (tom Dieck, p. 157) are the numbers of fixed points:
`deg f^H = |S^H|`. -/
theorem sphereFixedDegree_indexMap {H : Subgroup G} (hH : 2 ≤ finrank ℝ (repFixed V H)) :
    sphereFixedDegree a.indexMap H = Nat.card (MulAction.fixedPointsSet H S) := by
  classical
  have := Fintype.ofFinite (MulAction.fixedPointsSet H S)
  let F := MulAction.fixedPoints H (OnePoint V)
  have hfix (s : MulAction.fixedPointsSet H S) : ∀ h ∈ H, h • a.point s.1 = a.point s.1 :=
    fun h hh ↦ (a.point_smul h s.1).symm.trans (congrArg a.point (s.2 h hh))
  let K (s : MulAction.fixedPointsSet H S) : C(I × F, F) :=
    ⟨fun p ↦ ⟨sphereBallMap (a.point s.1) a.radius p.1 p.2.1, fun h ↦
      (sphereBallMap_smul a.norm_smul (hfix s) h p.1 p.2.1).symm.trans
        (congrArg (sphereBallMap (a.point s.1) a.radius p.1) (p.2.2 h))⟩,
      ((continuous_sphereBallMap (a.norm_point_le s.1) a.radius_pos a.radius_le).comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  let c (s : MulAction.fixedPointsSet H S) : C(F, F) :=
    (K s).comp ⟨fun x ↦ (0, x), by fun_prop⟩
  have hc (s : MulAction.fixedPointsSet H S) :
      selfMapDegree (finrank ℝ (repFixed V H)) (c s) = 1 := by
    rw [← selfMapDegree_id (nonempty_orientation_fixedPoints hH)]
    exact selfMapDegree_eq_of_homotopic ⟨{
      toFun := K s
      continuous_toFun := (K s).continuous
      map_zero_left := fun _ ↦ rfl
      map_one_left := fun x ↦ Subtype.ext (sphereBallMap_one x.1) }⟩
  have h1 := selfMapDegree_eq_sum (U := F) (zero_lt_two.trans_le hH)
    (E := fun s : MulAction.fixedPointsSet H S ↦ {x : F | x.1 ∈ a.ball s.1}) (c := c)
    (y := ⟨∞, fun _ ↦ rfl⟩)
    (fun s ↦ (a.isClosed_ball s.1).preimage continuous_subtype_val)
    (fun s t hst ↦ disjoint_left.2 fun x hx hx' ↦
      disjoint_left.1 (a.disjoint_ball fun h ↦ hst (Subtype.ext h)) hx hx')
    (fun s x hx ↦ Subtype.ext (a.collapse_eq_infty hx)) Finset.univ (a.indexMap.gMap.fixed H)
    (fun s _ x hx ↦ Subtype.ext (a.indexFun_of_mem hx)) fun x hx ↦
      Subtype.ext (a.indexFun_of_notMem fun s hs ↦ hx ⟨s, fun h hh ↦ by
        have h2 := a.smul_mem_ball h hs
        rw [show h • x.1 = x.1 from x.2 ⟨h, hh⟩] at h2
        by_contra h3
        exact disjoint_left.1 (a.disjoint_ball h3) h2 hs⟩ (Finset.mem_univ _) hs)
  rw [sphereFixedDegree, h1, Finset.sum_congr rfl fun s _ ↦ hc s, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, Nat.card_eq_fintype_card]

end Degree

end SeparatedPoints

end TopComb
