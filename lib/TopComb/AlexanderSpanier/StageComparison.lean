module

public import TopComb.AlexanderSpanier.Homotopy
public import TopComb.AlexanderSpanier.JoinStages
public import TopComb.AlexanderSpanier.MayerVietoris

/-!
# The Alexander–Spanier cohomology of the stages of a Borel construction

Let `G` be a topological group, `X` a `G`-space and `EG` Milnor's countable join. Write
`E_M ⊆ EG` for the join of the first `M + 1` copies of `G`.

* `JoinStages.surjective_map_snd`: for every space `Z` the projection induces a surjection
  `H̄^q(Z; M) → H̄^q(E_M × Z; M)` for `q < M`;
* `JoinStages.bijective_stage_succ`: the restriction
  `H̄^q((E_{M+1} × X)/G) → H̄^q((E_M × X)/G)` is bijective for `q < M`;
* `JoinStages.bijective_stage`: **the restriction `H̄^q((EG × X)/G) → H̄^q((E_M × X)/G)` is
  bijective for `q < M`.**

There are no conditions on `G` and `X`. For the first two statements let `P` and `Q` be the open
subsets of `E_{M+1}` where the last coordinate is `< 1` or `> 0`. Then `P` is deformed into `E_M`,
and the label of the last coordinate gives homotopy equivalences `(Q × X)/G ≃ X` and
`((P ∩ Q) × X)/G ≃ E_M × X`. The statements follow by induction from the Mayer–Vietoris arguments
for `P` and `Q`. For the last statement `EG` is exhausted by the open sets where the sum of the
first `M + 1` coordinates is larger than `1/(M + 2)`; they are deformed into `E_M`.
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction
open scoped unitInterval

namespace TopComb.JoinStages

open AlexanderSpanier

universe u

variable {G : Type u} [Group G]

/-! ### The two open subsets of a stage -/

variable (G) in
/-- The points of `E_{M+1}` with last coordinate `< 1`. -/
def lowPart (M : ℕ) : SubMulAction G (MilnorJoin G) where
  carrier := {x | x ∈ stage G (M + 1) ∧ x.weight (M + 1) < 1}
  smul_mem' _ _ hx := hx

variable (G) in
/-- The points of `E_{M+1}` with last coordinate `> 0`. -/
def highPart (M : ℕ) : SubMulAction G (MilnorJoin G) where
  carrier := {x | x ∈ stage G (M + 1) ∧ 0 < x.weight (M + 1)}
  smul_mem' _ _ hx := hx

variable (G) in
/-- The points of `E_{M+1}` with last coordinate in the open interval `(0, 1)`. -/
def midPart (M : ℕ) : SubMulAction G (MilnorJoin G) where
  carrier := {x | x ∈ stage G (M + 1) ∧ 0 < x.weight (M + 1) ∧ x.weight (M + 1) < 1}
  smul_mem' _ _ hx := hx

theorem lowPart_le (M : ℕ) : lowPart G M ≤ stage G (M + 1) := fun _ hx => hx.1

theorem highPart_le (M : ℕ) : highPart G M ≤ stage G (M + 1) := fun _ hx => hx.1

theorem midPart_le_low (M : ℕ) : midPart G M ≤ lowPart G M := fun _ hx => ⟨hx.1, hx.2.2⟩

theorem midPart_le_high (M : ℕ) : midPart G M ≤ highPart G M := fun _ hx => ⟨hx.1, hx.2.1⟩

theorem stage_le_lowPart (M : ℕ) : stage G M ≤ lowPart G M := fun x hx =>
  ⟨stage_mono (Nat.le_succ M) hx, by rw [hx (M + 1) (Nat.lt_succ_self M)]; exact zero_lt_one⟩

theorem partialSum_add_last {M : ℕ} {x : MilnorJoin G} (hx : x ∈ stage G (M + 1)) :
    partialSum M x + x.weight (M + 1) = 1 := by
  rw [← partialSum_eq_one hx, partialSum, partialSum, Finset.sum_range_succ _ (M + 1)]

theorem partialSum_pos_of_mem_lowPart {M : ℕ} (x : MilnorJoin G) (hx : x ∈ lowPart G M) :
    0 < partialSum M x := by
  have := partialSum_add_last hx.1
  linarith [hx.2]

variable [TopologicalSpace G]

/-! ### Interpolation towards the last vertex -/

/-- The function with value `1` at `k` and `0` elsewhere. -/
def vertexWeight (k n : ℕ) : ℝ := if n = k then 1 else 0

theorem hasSum_vertexWeight (k : ℕ) : HasSum (vertexWeight k) 1 := hasSum_ite_eq k 1

theorem vertexWeight_nonneg (k n : ℕ) : 0 ≤ vertexWeight k n := by
  unfold vertexWeight
  split_ifs <;> norm_num

variable (G) in
/-- The reweighting of the set with positive last coordinate that moves every point to the last
vertex. -/
def toVertex (M : ℕ) : Reweighting (highPart G M) where
  weight _ := vertexWeight (M + 1)
  continuous_weight _ := continuous_const
  nonneg _ := vertexWeight_nonneg _
  pos x n h := by
    unfold vertexWeight at h
    split_ifs at h with hn
    · exact hn ▸ x.2.2
    · exact absurd h (lt_irrefl _)
  sum _ := hasSum_vertexWeight _
  smul _ _ _ := rfl

/-- The vertex with number `k` and label `g`. -/
def vertexPoint (k : ℕ) (g : G) : MilnorJoin G where
  weight := vertexWeight k
  nonneg := vertexWeight_nonneg k
  finite := (finite_singleton k).subset fun _ hn => by_contra fun h => hn (ite_eq_right h)
  sum := hasSum_vertexWeight k
  label _ _ := g

omit [Group G] in
theorem continuous_vertexPoint (k : ℕ) : Continuous (vertexPoint (G := G) k) :=
  MilnorJoin.continuous (fun _ => continuous_const) fun _ => continuous_subtype_val

omit [Group G] [TopologicalSpace G] in
theorem weight_vertexPoint_self (k : ℕ) (g : G) : (vertexPoint k g).weight k = 1 := ite_eq_left rfl

omit [TopologicalSpace G] in
theorem vertexPoint_mem_highPart (M : ℕ) (g : G) : vertexPoint (M + 1) g ∈ highPart G M :=
  ⟨fun _ hn => ite_eq_right hn.ne', by rw [weight_vertexPoint_self]; exact zero_lt_one⟩

omit [TopologicalSpace G] in
theorem vertexPoint_mem_stage {k M : ℕ} (h : k ≤ M) (g : G) : vertexPoint k g ∈ stage G M :=
  fun _ hn => ite_eq_right (h.trans_lt hn).ne'

/-- The point `y/2 + v/2` for a point `y` of `E_M` and the vertex `v` with number `M + 1` and
label `1`. -/
def halfPoint {M : ℕ} (y : stage G M) : MilnorJoin G where
  weight n := y.1.weight n / 2 + vertexWeight (M + 1) n / 2
  nonneg n := add_nonneg (div_nonneg (y.1.nonneg n) two_pos.le)
    (div_nonneg (vertexWeight_nonneg _ n) two_pos.le)
  finite := (y.1.finite.union (finite_singleton (M + 1))).subset fun n hn => by
    by_contra h
    simp only [mem_union, mem_support, not_or, not_not, mem_singleton_iff] at h
    exact hn (by simp [h.1, vertexWeight, h.2])
  sum := by
    have := (y.1.sum.div_const 2).add ((hasSum_vertexWeight (M + 1)).div_const 2)
    rwa [show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num] at this
  label n h := if hn : n = M + 1 then 1 else y.1.label n (by
    simpa [vertexWeight, hn] using h)

omit [TopologicalSpace G] in
theorem halfPoint_weight_last {M : ℕ} (y : stage G M) : (halfPoint y).weight (M + 1) = 1 / 2 := by
  change y.1.weight (M + 1) / 2 + vertexWeight (M + 1) (M + 1) / 2 = 1 / 2
  rw [y.2 _ (Nat.lt_succ_self M)]
  simp [vertexWeight]

omit [TopologicalSpace G] in
theorem halfPoint_weight {M : ℕ} (y : stage G M) {n : ℕ} (hn : n ≠ M + 1) :
    (halfPoint y).weight n = y.1.weight n / 2 := by
  change y.1.weight n / 2 + vertexWeight (M + 1) n / 2 = _
  simp [vertexWeight, hn]

omit [TopologicalSpace G] in
theorem halfPoint_mem {M : ℕ} (y : stage G M) : halfPoint y ∈ midPart G M := by
  refine ⟨fun n hn => ?_, ?_, ?_⟩
  · rw [halfPoint_weight y hn.ne', y.2 n (by omega), zero_div]
  · rw [halfPoint_weight_last]
    norm_num
  · rw [halfPoint_weight_last]
    norm_num

omit [TopologicalSpace G] in
theorem partialSum_halfPoint {M : ℕ} (y : stage G M) : partialSum M (halfPoint y) = 1 / 2 := by
  have := partialSum_add_last (halfPoint_mem y).1
  rw [halfPoint_weight_last] at this
  linarith

omit [TopologicalSpace G] in
theorem halfPoint_label_last {M : ℕ} (y : stage G M) (h) :
    (halfPoint y).label (M + 1) h = 1 := dite_eq_left rfl

omit [TopologicalSpace G] in
theorem halfPoint_label {M : ℕ} (y : stage G M) {n : ℕ} (hn : n ≠ M + 1) (h) (h') :
    (halfPoint y).label n h = y.1.label n h' := dite_eq_right hn

theorem continuous_halfPoint (M : ℕ) : Continuous (halfPoint (G := G) (M := M)) := by
  refine MilnorJoin.continuous (fun n => ?_) fun n => ?_
  · exact (((MilnorJoin.continuous_weight n).comp continuous_subtype_val).div_const 2).add
      continuous_const
  · by_cases hn : n = M + 1
    · have : (fun x : {y : stage G M // 0 < (halfPoint y).weight n} =>
          (halfPoint x.1).label n x.2) = fun _ => 1 := funext fun x => dite_eq_left hn
      rw [this]
      exact continuous_const
    · have hp (x : {y : stage G M // 0 < (halfPoint y).weight n}) : 0 < x.1.1.weight n := by
        have := x.2
        rw [halfPoint_weight _ hn] at this
        linarith
      have : (fun x : {y : stage G M // 0 < (halfPoint y).weight n} =>
          (halfPoint x.1).label n x.2) = fun x => x.1.1.label n (hp x) :=
        funext fun x => dite_eq_right hn
      rw [this]
      exact (MilnorJoin.continuous_label n).comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk hp)

variable (G) in
/-- The reweighting of `P ∩ Q` that sends `(1 - s) y + s v` to `y/2 + v/2`. -/
def toHalf (M : ℕ) : Reweighting (midPart G M) :=
  let r := normal M (midPart G M) fun x hx => partialSum_pos_of_mem_lowPart x (midPart_le_low M hx)
  { weight := fun x n => r.weight x n / 2 + vertexWeight (M + 1) n / 2
    continuous_weight := fun n => ((r.continuous_weight n).div_const 2).add continuous_const
    nonneg := fun x n => add_nonneg (div_nonneg (r.nonneg x n) two_pos.le)
      (div_nonneg (vertexWeight_nonneg _ n) two_pos.le)
    pos := fun x n h => by
      by_cases hn : n = M + 1
      · exact hn ▸ x.2.2.1
      · refine r.pos x n ?_
        simp only [vertexWeight, hn, ite_false, zero_div, add_zero] at h
        linarith
    sum := fun x => by
      have := ((r.sum x).div_const 2).add ((hasSum_vertexWeight (M + 1)).div_const 2)
      rwa [show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num] at this
    smul := fun g x n => by rw [r.smul] }

/-! ### The orbit spaces of the two open subsets -/

section Label

variable {S : SubMulAction G (MilnorJoin G)} (k : ℕ) (hS : ∀ x ∈ S, 0 < x.weight k)
  (X : Type*) [TopologicalSpace X] [MulAction G X]

include hS in
theorem continuous_labelOf : Continuous fun x : S => x.1.label k (hS x.1 x.2) :=
  (MilnorJoin.continuous_label k).comp (continuous_subtype_val.subtype_mk fun x => hS x.1 x.2)

/-- The map `(S × X)/G → X`, `[e, x] ↦ g⁻¹ x`, where `g` is the `k`-th label of `e`. -/
def byLabel [IsTopologicalGroup G] [ContinuousSMul G X] : C(Orbits S X, X) where
  toFun := Quotient.lift (fun p : S × X => (p.1.1.label k (hS p.1.1 p.1.2))⁻¹ • p.2) (by
    rintro _ p ⟨g, rfl⟩
    change (g * p.1.1.label k _)⁻¹ • g • p.2 = _
    rw [mul_inv_rev, mul_smul, inv_smul_smul])
  continuous_toFun := by
    refine Continuous.quotient_lift ?_ _
    exact ((continuous_labelOf k hS).comp continuous_fst).inv.smul continuous_snd

@[simp] theorem byLabel_mk [IsTopologicalGroup G] [ContinuousSMul G X] (p : S × X) :
    byLabel k hS X (Quotient.mk _ p) = (p.1.1.label k (hS p.1.1 p.1.2))⁻¹ • p.2 := rfl

end Label

variable [IsTopologicalGroup G] (X : Type u) [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] {A : Type*} [AddCommGroup A] (R : Type*) [CommRing R] [Module R A]

/-- The map `(Q × X)/G → X` given by the label of the last coordinate. -/
abbrev highProj (M : ℕ) : C(Orbits (highPart G M) X, X) :=
  byLabel (S := highPart G M) (M + 1) (fun _ hx => And.right hx) X

/-- The map `X → (Q × X)/G`, `x ↦ [v, x]` with the last vertex `v`. -/
def highSection (M : ℕ) : C(X, Orbits (highPart G M) X) where
  toFun x := Quotient.mk _ (⟨vertexPoint (M + 1) 1, vertexPoint_mem_highPart M 1⟩, x)
  continuous_toFun := continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)

theorem highProj_comp_highSection (M : ℕ) :
    (highProj X M).comp (highSection (G := G) X M) = .id X :=
  ContinuousMap.ext fun x => by
    change (1 : G)⁻¹ • x = x
    rw [inv_one, one_smul]

theorem highSection_comp_highProj (M : ℕ) :
    ((highSection X M).comp (highProj (G := G) X M)).Homotopic (.id _) := by
  have h (t : I) (x : highPart G M) : (toVertex G M).point t x ∈ highPart G M := by
    refine ⟨fun n hn => ?_, ?_⟩
    · have : (toVertex G M).weight x n = 0 := ite_eq_right hn.ne'
      rw [Reweighting.weight_point, x.2.1 n hn, this]
      ring
    · have : (toVertex G M).weight x (M + 1) = 1 := ite_eq_left rfl
      rw [Reweighting.weight_point, this]
      rcases eq_or_lt_of_le t.2.1 with ht | ht
      · rw [← ht]
        simpa using x.2.2
      · have := mul_nonneg (sub_nonneg.2 t.2.2) x.2.2.le
        linarith
  let F₁ : C(highPart G M × X, highPart G M × X) :=
    ⟨fun p => (⟨(toVertex G M).point 1 p.1, h 1 p.1⟩, p.2),
      (((toVertex G M).continuous_point.comp (continuous_const.prodMk
        continuous_fst)).subtype_mk _).prodMk continuous_snd⟩
  refine ContinuousMap.Homotopic.symm (MilnorJoin.homotopy_onOrbits (F₀ := .id _) (F₁ := F₁)
    (fun _ => rfl) (fun p => ?_) ⟨⟨⟨⟨fun p : I × (highPart G M × X) =>
      (⟨(toVertex G M).point p.1 p.2.1, h p.1 p.2.1⟩, p.2.2), ?_⟩, fun p => ?_, fun p => rfl⟩, ?_⟩⟩)
  · refine Quotient.sound ⟨(p.1.1.label (M + 1) p.1.2.2)⁻¹, Prod.ext (Subtype.ext ?_) rfl⟩
    refine MilnorJoin.ext (fun n => Reweighting.weight_point_one _ _ _) fun n h₁ h₂ => ?_
    have hn : n = M + 1 := by
      by_contra hn
      have : (vertexPoint (M + 1) (1 : G)).weight n = 0 := ite_eq_right hn
      exact absurd h₂ this.not_gt
    subst hn
    exact inv_mul_cancel _
  · exact (((toVertex G M).continuous_point.comp (continuous_fst.prodMk
      (continuous_fst.comp continuous_snd))).subtype_mk _).prodMk
        (continuous_snd.comp continuous_snd)
  · exact Prod.ext (Subtype.ext ((toVertex G M).point_zero p.1)) rfl
  · exact fun t g p => Prod.ext (Subtype.ext ((toVertex G M).point_smul t g p.1)) rfl

/-- `H̄^q(X) → H̄^q((Q × X)/G)` is bijective. -/
theorem bijective_highProj (M q : ℕ) :
    Bijective (map (M := A) (n := q) R (highProj (G := G) X M)) :=
  bijective_map R (g := highSection X M) (highSection_comp_highProj X M)
    (by rw [highProj_comp_highSection])

/-- The reweighting of `P ∩ Q` that divides the first `M + 1` coordinates by their sum. -/
abbrev midNormal (M : ℕ) : Reweighting (midPart G M) :=
  normal M (midPart G M) fun x hx => partialSum_pos_of_mem_lowPart x (midPart_le_low M hx)

/-- The map `((P ∩ Q) × X)/G → E_M × X`, `[(1 - s) y + s g v, x] ↦ (g⁻¹ y, g⁻¹ x)`. -/
def midProj (M : ℕ) : C(Orbits (midPart G M) X, stage G M × X) :=
  ContinuousMap.comp ⟨fun p => p, continuous_id⟩
    ((byLabel (S := midPart G M) (M + 1) (fun _ hx => (And.right hx).1) (stage G M × X)).comp
      (MilnorJoin.onOrbits (G := G) (X := midPart G M × X)
        (Y := midPart G M × (stage G M × X))
        ⟨fun p => (p.1, (⟨(midNormal M).point 1 p.1, normal_point_one_mem M _ _ p.1⟩, p.2)),
          continuous_fst.prodMk ((((midNormal M).continuous_point.comp (continuous_const.prodMk
            continuous_fst)).subtype_mk _).prodMk continuous_snd)⟩
        fun g p => Prod.ext rfl (Prod.ext (Subtype.ext ((midNormal M).point_smul 1 g p.1)) rfl)))

theorem midProj_mk (M : ℕ) (p : midPart G M × X) : midProj X M (Quotient.mk _ p) =
    (p.1.1.label (M + 1) p.1.2.2.1)⁻¹ •
      ((⟨(midNormal M).point 1 p.1, normal_point_one_mem M _ _ p.1⟩ : stage G M), p.2) := rfl

/-- The map `E_M × X → ((P ∩ Q) × X)/G`, `(y, x) ↦ [y/2 + v/2, x]`. -/
def midSection (M : ℕ) : C(stage G M × X, Orbits (midPart G M) X) where
  toFun p := Quotient.mk _ (⟨halfPoint p.1, halfPoint_mem p.1⟩, p.2)
  continuous_toFun := continuous_quotient_mk'.comp
    ((((continuous_halfPoint M).comp continuous_fst).subtype_mk _).prodMk continuous_snd)

omit [IsTopologicalGroup G] in
theorem normal_halfPoint {M : ℕ} (S : SubMulAction G (MilnorJoin G))
    (hS : ∀ x ∈ S, 0 < partialSum M x) (y : stage G M) (hy : halfPoint y ∈ S) :
    (normal M S hS).point 1 ⟨halfPoint y, hy⟩ = y.1 := by
  refine MilnorJoin.ext (fun n => ?_) fun n h₁ h₂ => ?_
  · rw [Reweighting.weight_point_one]
    change (if n ≤ M then (halfPoint y).weight n / partialSum M (halfPoint y) else 0) = _
    split_ifs with hn
    · rw [partialSum_halfPoint, halfPoint_weight y (by omega)]
      ring
    · exact (y.2 n (not_le.1 hn)).symm
  · have hn : n ≠ M + 1 := by
      rintro rfl
      exact absurd h₂ (y.2 _ (Nat.lt_succ_self M)).not_gt
    exact dite_eq_right hn

theorem midProj_comp_midSection (M : ℕ) :
    (midProj X M).comp (midSection (G := G) X M) = .id _ := by
  refine ContinuousMap.ext fun p => ?_
  rw [ContinuousMap.comp_apply]
  change midProj X M (Quotient.mk _ _) = p
  rw [midProj_mk]
  have h : (halfPoint p.1).label (M + 1) (halfPoint_mem p.1).2.1 = 1 := dite_eq_left rfl
  change ((halfPoint p.1).label (M + 1) _)⁻¹ • _ = p
  rw [h, inv_one, one_smul]
  exact Prod.ext (Subtype.ext (normal_halfPoint _ _ p.1 _)) rfl

theorem midSection_comp_midProj (M : ℕ) :
    ((midSection X M).comp (midProj (G := G) X M)).Homotopic (.id _) := by
  have hw (x : midPart G M) : (toHalf G M).weight x (M + 1) = 1 / 2 := by
    change (if M + 1 ≤ M then _ else (0 : ℝ)) / 2 + vertexWeight (M + 1) (M + 1) / 2 = 1 / 2
    simp [vertexWeight]
  have h (t : I) (x : midPart G M) : (toHalf G M).point t x ∈ midPart G M := by
    refine ⟨fun n hn => ?_, ?_, ?_⟩
    · have : (toHalf G M).weight x n = 0 := by
        change (if n ≤ M then _ else (0 : ℝ)) / 2 + vertexWeight (M + 1) n / 2 = 0
        rw [ite_eq_right (by omega), vertexWeight, ite_eq_right hn.ne']
        norm_num
      rw [Reweighting.weight_point, x.2.1 n hn, this]
      ring
    · rw [Reweighting.weight_point, hw]
      rcases eq_or_lt_of_le t.2.1 with ht | ht
      · rw [← ht]
        simpa using x.2.2.1
      · have := mul_nonneg (sub_nonneg.2 t.2.2) x.2.2.1.le
        linarith
    · rw [Reweighting.weight_point, hw]
      rcases eq_or_lt_of_le t.2.1 with ht | ht
      · rw [← ht]
        simpa using x.2.2.2
      · have := mul_le_mul_of_nonneg_left x.2.2.2.le (sub_nonneg.2 t.2.2)
        linarith
  let F₁ : C(midPart G M × X, midPart G M × X) :=
    ⟨fun p => (⟨(toHalf G M).point 1 p.1, h 1 p.1⟩, p.2),
      (((toHalf G M).continuous_point.comp (continuous_const.prodMk
        continuous_fst)).subtype_mk _).prodMk continuous_snd⟩
  refine ContinuousMap.Homotopic.symm (MilnorJoin.homotopy_onOrbits (F₀ := .id _) (F₁ := F₁)
    (fun _ => rfl) (fun p => ?_) ⟨⟨⟨⟨fun p : I × (midPart G M × X) =>
      (⟨(toHalf G M).point p.1 p.2.1, h p.1 p.2.1⟩, p.2.2), ?_⟩, fun p => ?_, fun p => rfl⟩, ?_⟩⟩)
  · refine Quotient.sound ⟨(p.1.1.label (M + 1) p.1.2.2.1)⁻¹, Prod.ext (Subtype.ext ?_) rfl⟩
    refine MilnorJoin.ext (fun n => ?_) fun n h₁ h₂ => ?_
    · change ((toHalf G M).point 1 p.1).weight n = _
      rw [Reweighting.weight_point_one]
      change _ = ((midNormal M).point 1 p.1).weight n / 2 + _
      rw [Reweighting.weight_point_one]
      rfl
    · by_cases hn : n = M + 1
      · subst hn
        exact (inv_mul_cancel _).trans (halfPoint_label_last _ _).symm
      · have h₃ : 0 < ((midNormal M).point 1 p.1).weight n := by
          have := h₂
          change 0 < (halfPoint (midProj X M (Quotient.mk _ p)).1).weight n at this
          rw [halfPoint_weight _ hn] at this
          exact (div_pos_iff_of_pos_right two_pos).1 this
        exact (halfPoint_label (midProj X M (Quotient.mk _ p)).1 hn h₂ h₃).symm
  · exact (((toHalf G M).continuous_point.comp (continuous_fst.prodMk
      (continuous_fst.comp continuous_snd))).subtype_mk _).prodMk
        (continuous_snd.comp continuous_snd)
  · exact Prod.ext (Subtype.ext ((toHalf G M).point_zero p.1)) rfl
  · exact fun t g p => Prod.ext (Subtype.ext ((toHalf G M).point_smul t g p.1)) rfl

/-- `H̄^q(E_M × X) → H̄^q(((P ∩ Q) × X)/G)` is bijective. -/
theorem bijective_midProj (M q : ℕ) :
    Bijective (map (M := A) (n := q) R (midProj (G := G) X M)) :=
  bijective_map R (g := midSection X M) (midSection_comp_midProj X M)
    (by rw [midProj_comp_midSection])

/-- The label maps of `Q` and of `P ∩ Q` are compatible. -/
theorem highProj_comp_inclOrbits (M : ℕ) :
    (highProj X M).comp (inclOrbits X (midPart_le_high (G := G) M)) =
      (ContinuousMap.snd : C(stage G M × X, X)).comp (midProj X M) :=
  ContinuousMap.ext fun z => Quotient.inductionOn z fun _ => rfl

/-! ### The Mayer–Vietoris covering of a stage -/

section Weight

variable {S : SubMulAction G (MilnorJoin G)}

omit [IsTopologicalGroup G] [ContinuousSMul G X] in
/-- The function on `(S × X)/G` given by an invariant function on `EG`. -/
def orbitWeight (f : C(MilnorJoin G, ℝ)) (hf : ∀ (g : G) x, f (g • x) = f x) :
    C(Orbits S X, ℝ) where
  toFun := Quotient.lift (fun p : S × X => f p.1.1) (by
    rintro _ p ⟨g, rfl⟩
    exact hf g p.1.1)
  continuous_toFun := Continuous.quotient_lift
    (f.continuous.comp (continuous_subtype_val.comp continuous_fst)) _

/-- The coordinate with number `n` as an invariant function. -/
def coordinate (n : ℕ) : C(MilnorJoin G, ℝ) := ⟨fun x => x.weight n, MilnorJoin.continuous_weight n⟩

end Weight

/-- The covering of `(E_{M+1} × X)/G` by the open subsets where the last coordinate is `< 1` or
`> 0`. -/
def stageSplitting (M : ℕ) : Splitting (Orbits (stage G (M + 1)) X) (Orbits (lowPart G M) X)
    (Orbits (highPart G M) X) (Orbits (midPart G M) X) where
  weight := orbitWeight X (coordinate (M + 1)) fun _ _ => rfl
  inl := inclOrbits X (lowPart_le M)
  inr := inclOrbits X (highPart_le M)
  left := inclOrbits X (midPart_le_low M)
  right := inclOrbits X (midPart_le_high M)
  comm z := Quotient.inductionOn z fun _ => rfl
  isOpenEmbedding_inl := isOpenEmbedding_inclOrbits X _ (by
    have : {x : stage G (M + 1) | x.1 ∈ lowPart G M} = {x | x.1.weight (M + 1) < 1} :=
      Set.ext fun x => and_iff_right x.2
    rw [this]
    exact isOpen_lt ((MilnorJoin.continuous_weight _).comp continuous_subtype_val) continuous_const)
  isOpenEmbedding_inr := isOpenEmbedding_inclOrbits X _ (by
    have : {x : stage G (M + 1) | x.1 ∈ highPart G M} = {x | 0 < x.1.weight (M + 1)} :=
      Set.ext fun x => and_iff_right x.2
    rw [this]
    exact isOpen_lt continuous_const ((MilnorJoin.continuous_weight _).comp continuous_subtype_val))
  isOpenEmbedding_left := isOpenEmbedding_inclOrbits X _ (by
    have : {x : lowPart G M | x.1 ∈ midPart G M} = {x | 0 < x.1.weight (M + 1)} :=
      Set.ext fun x => ⟨fun h => h.2.1, fun h => ⟨x.2.1, h, x.2.2⟩⟩
    rw [this]
    exact isOpen_lt continuous_const ((MilnorJoin.continuous_weight _).comp continuous_subtype_val))
  range_inl z := Quotient.inductionOn z fun p =>
    (mk_mem_range_inclOrbits X _ p).trans (and_iff_right p.1.2)
  range_inr z := Quotient.inductionOn z fun p =>
    (mk_mem_range_inclOrbits X _ p).trans (and_iff_right p.1.2)
  exists_left z := Quotient.inductionOn z fun p h₀ h₁ =>
    ⟨Quotient.mk _ (⟨p.1.1, p.1.2, h₀, h₁⟩, p.2), rfl⟩

/-- `E_M` is an equivariant deformation retract of the set of the points of `E_{M+1}` with last
coordinate `< 1`. -/
theorem bijective_stage_low (M q : ℕ) :
    Bijective (map (M := A) (n := q) R (inclOrbits X (stage_le_lowPart (G := G) M))) := by
  have hS := partialSum_pos_of_mem_lowPart (G := G) (M := M)
  have h₁ := normal_point_one_mem M (lowPart G M) hS
  refine bijective_map R (g := deform X (normal M (lowPart G M) hS) h₁) ?_ ?_
  · rw [deform_comp_inclOrbits]
    exact fun x => normal_weight_of_mem M _ hS _ x.2
  · refine inclOrbits_comp_deform X _ _ h₁ fun t x => ⟨fun n hn => ?_, ?_⟩
    · refine le_antisymm ?_ ((normal M _ hS).interp_nonneg t x n)
      exact (normal_point_weight_le M _ hS t x (by omega)).trans (x.2.1 n hn).le
    · exact (normal_point_weight_le M _ hS t x (Nat.lt_succ_self M)).trans_lt x.2.2

omit [IsTopologicalGroup G] [ContinuousSMul G X] in
theorem inclOrbits_low_comp (M : ℕ) :
    (inclOrbits X (lowPart_le M)).comp (inclOrbits X (stage_le_lowPart (G := G) M)) =
      inclOrbits X (stage_mono (Nat.le_succ M)) := inclOrbits_comp X _ _

omit [IsTopologicalGroup G] in
variable (G) in
/-- The projections `E_M × Z → Z` have sections. -/
theorem injective_map_snd (M q : ℕ) (Z : Type*) [TopologicalSpace Z] :
    Injective (map (M := A) (n := q) R (ContinuousMap.snd : C(stage G M × Z, Z))) := by
  let s : C(Z, stage G M × Z) :=
    ⟨fun z => (⟨vertexPoint 0 1, vertexPoint_mem_stage M.zero_le 1⟩, z),
    continuous_const.prodMk continuous_id⟩
  refine LeftInverse.injective (g := map R s) fun c => ?_
  rw [map_map]
  exact LinearMap.congr_fun (map_id R) c

/-- The restriction from `(E_{M+1} × X)/G` to `(E_M × X)/G` is injective in degree `q` if the
projection `E_M × X → X` is surjective in cohomology in degree `q - 1`. -/
theorem injective_stage_succ (M q : ℕ) (h : ∀ k, k + 1 = q → Surjective
      (map (M := A) (n := k) R (ContinuousMap.snd : C(stage G M × X, X)))) :
    Injective (map (M := A) (n := q) R (inclOrbits X (stage_mono (G := G) (Nat.le_succ M)))) := by
  let T := stageSplitting (G := G) X M
  have hcomm (k : ℕ) : (map (M := A) (n := k) R T.right).comp (map R (highProj X M)) =
      (map R (midProj X M)).comp (map R ContinuousMap.snd) := by
    rw [← map_comp, ← map_comp, ← highProj_comp_inclOrbits]
    rfl
  refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
  have h₀ : map R T.inl c = 0 := by
    refine (bijective_stage_low X R M q).1 ?_
    rw [map_zero, map_map]
    exact (congrArg (fun f => map R f c) (inclOrbits_low_comp X M)).trans hc
  have h₁ : map R T.inr c = 0 := by
    obtain ⟨d, hd⟩ := (bijective_highProj X R M q).2 (map R T.inr c)
    have h₂ : map R T.right (map R T.inr c) = 0 := by
      have : T.inr.comp T.right = T.inl.comp T.left := ContinuousMap.ext fun z => (T.comm z).symm
      rw [map_map, this, ← map_map, h₀, map_zero]
    have h₃ : map R (midProj X M) (map R (ContinuousMap.snd : C(stage G M × X, X)) d) = 0 := by
      rw [← h₂, ← hd]
      exact (LinearMap.congr_fun (hcomm q) d).symm
    have h₄ := (bijective_midProj X R M q).1 (h₃.trans (map_zero _).symm)
    have h₅ := injective_map_snd G R M q X (h₄.trans (map_zero _).symm)
    rw [← hd, h₅, map_zero]
  cases q with
  | zero => exact T.eq_zero_of_degree_zero R c h₀ h₁
  | succ k =>
    refine T.eq_zero R ?_ c h₀ h₁
    have hs : Surjective ((map (M := A) (n := k) R T.right).comp (map R (highProj X M))) := by
      rw [hcomm]
      exact (bijective_midProj X R M k).2.comp (h k rfl)
    exact Surjective.of_comp hs

/-- The restriction from `(E_{M+1} × X)/G` to `(E_M × X)/G` is surjective in degree `q` if the
projection `E_M × X → X` is surjective in cohomology in degree `q`. -/
theorem surjective_stage_succ (M q : ℕ) (h : Surjective
      (map (M := A) (n := q) R (ContinuousMap.snd : C(stage G M × X, X)))) :
    Surjective (map (M := A) (n := q) R (inclOrbits X (stage_mono (G := G) (Nat.le_succ M)))) := by
  let T := stageSplitting (G := G) X M
  intro c
  obtain ⟨c', hc'⟩ := (bijective_stage_low X R M q).2 c
  obtain ⟨d, hd⟩ := (bijective_midProj X R M q).2 (map R T.left c')
  obtain ⟨e, rfl⟩ := h d
  have hg : map R T.left c' = map R T.right (map R (highProj X M) e) := by
    rw [← hd, map_map, map_map, ← highProj_comp_inclOrbits]
    rfl
  obtain ⟨z, hz, -⟩ := T.exists_glue R c' _ hg
  refine ⟨z, ?_⟩
  rw [← hc', ← hz, map_map]
  exact congrArg (fun f => map R f z) (inclOrbits_low_comp X M).symm

/-! ### Products with a free orbit -/

variable (G) in
/-- The `G`-space `G × Z` with the action on the first factor. -/
def FreeProduct (Z : Type*) : Type _ := G × Z

section FreeProduct

variable (Z : Type u) [TopologicalSpace Z]

instance : TopologicalSpace (FreeProduct G Z) := inferInstanceAs (TopologicalSpace (G × Z))

instance : MulAction G (FreeProduct G Z) where
  smul g p := (g * p.1, p.2)
  one_smul p := Prod.ext (one_mul p.1) rfl
  mul_smul g h p := Prod.ext (mul_assoc g h p.1) rfl

instance : ContinuousSMul G (FreeProduct G Z) where
  continuous_smul := (continuous_fst.mul (continuous_fst.comp continuous_snd)).prodMk
    (continuous_snd.comp continuous_snd)

/-- The map `E_M × Z → (E_M × (G × Z))/G`, `(y, z) ↦ [y, (1, z)]`. -/
def freeIncl (M : ℕ) : C(stage G M × Z, Orbits (stage G M) (FreeProduct G Z)) where
  toFun p := Quotient.mk _ (p.1, ((1, p.2) : G × Z))
  continuous_toFun := continuous_quotient_mk'.comp
    (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))

/-- The map `(E_M × (G × Z))/G → E_M × Z`, `[y, (g, z)] ↦ (g⁻¹ y, z)`. -/
def freeProj (M : ℕ) : C(Orbits (stage G M) (FreeProduct G Z), stage G M × Z) where
  toFun := Quotient.lift (fun p : stage G M × (G × Z) => (p.2.1⁻¹ • p.1, p.2.2)) (by
    rintro _ p ⟨g, rfl⟩
    refine Prod.ext ?_ rfl
    change (g * p.2.1)⁻¹ • g • p.1 = p.2.1⁻¹ • p.1
    rw [mul_inv_rev, mul_smul, inv_smul_smul])
  continuous_toFun := by
    refine Continuous.quotient_lift ?_ _
    exact ((continuous_fst.comp continuous_snd).inv.smul continuous_fst).prodMk
      (continuous_snd.comp continuous_snd)

theorem freeIncl_comp_freeProj (M : ℕ) : (freeIncl Z M).comp (freeProj (G := G) Z M) = .id _ := by
  refine ContinuousMap.ext fun z => Quotient.inductionOn z fun p => ?_
  exact Quotient.sound ⟨p.2.1⁻¹, Prod.ext rfl (Prod.ext (inv_mul_cancel p.2.1) rfl)⟩

theorem injective_map_freeIncl (M q : ℕ) :
    Injective (map (M := A) (n := q) R (freeIncl (G := G) Z M)) := by
  refine LeftInverse.injective (g := map R (freeProj Z M)) fun c => ?_
  rw [map_map, freeIncl_comp_freeProj, map_id]
  rfl

/-- The projection `(E_M × (G × Z))/G → Z`. -/
def freeSnd (M : ℕ) : C(Orbits (stage G M) (FreeProduct G Z), Z) :=
  ContinuousMap.snd.comp (freeProj Z M)

/-- The map `E_M × Z → ((P ∩ Q) × (G × Z))/G`, `(y, z) ↦ [y/2 + v/2, (1, z)]`. -/
def freeHalf (M : ℕ) : C(stage G M × Z, Orbits (midPart G M) (FreeProduct G Z)) :=
  (midSection (FreeProduct G Z) M).comp
    ⟨fun p => (p.1, ((1, p.2) : G × Z)),
      continuous_fst.prodMk (continuous_const.prodMk continuous_snd)⟩

end FreeProduct

variable (G) in
/-- **Products with the stages**: for every space `Z` the projection `E_M × Z → Z` induces a
surjection, hence an isomorphism, in Alexander–Spanier cohomology in degrees `q < M`. -/
theorem surjective_map_snd (M : ℕ) (Z : Type u) [TopologicalSpace Z] {q : ℕ} (hq : q < M) :
    Surjective (map (M := A) (n := q) R (ContinuousMap.snd : C(stage G M × Z, Z))) := by
  induction M generalizing Z q with
  | zero => exact absurd hq (Nat.not_lt_zero q)
  | succ M ih =>
    let Y := FreeProduct G Z
    -- restriction to `(E_M × Y)/G` is injective in degree `q ≤ M`
    have hinj := injective_stage_succ (G := G) Y (A := A) R M q
      fun k hk => ih Y (by omega)
    -- every class of `(E_{M+1} × Y)/G` comes from `Z`
    have key (c : Cohomology (Orbits (stage G (M + 1)) Y) A R q) :
        ∃ z, map R (freeSnd Z (M + 1)) z = c := by
      let T := stageSplitting (G := G) Y M
      obtain ⟨e, he⟩ := (bijective_highProj Y R M q).2 (map R T.inr c)
      let s : C(Z, Y) := ⟨fun z => ((1, z) : G × Z), continuous_const.prodMk continuous_id⟩
      refine ⟨map R s e, hinj (injective_map_freeIncl R Z M q ?_)⟩
      -- the restriction of `c` to `E_M × Z`
      let hS := partialSum_pos_of_mem_lowPart (G := G) (M := M)
      let ρ := deform Y (normal M (lowPart G M) hS) (normal_point_one_mem M (lowPart G M) hS)
      have h₁ : map R ρ (map R (inclOrbits Y (stage_mono (Nat.le_succ M))) c) = map R T.inl c := by
        refine (bijective_stage_low Y R M q).1 ?_
        have : ρ.comp (inclOrbits Y (stage_le_lowPart M)) = .id _ :=
          deform_comp_inclOrbits Y _ _ _ fun x => normal_weight_of_mem M _ hS _ x.2
        rw [map_map, this, map_id, LinearMap.id_apply, map_map]
        exact (congrArg (fun f => map R f c) (inclOrbits_low_comp Y M)).symm
      have h₂ : ρ.comp ((T.left).comp (freeHalf Z M)) = freeIncl Z M := by
        refine ContinuousMap.ext fun p => ?_
        exact congrArg (Quotient.mk _) (Prod.ext (Subtype.ext (normal_halfPoint _ _ p.1 _)) rfl)
      have h₃ : (highProj Y M).comp ((T.right).comp (freeHalf Z M)) =
          s.comp ContinuousMap.snd := by
        refine ContinuousMap.ext fun p => ?_
        change ((halfPoint p.1).label (M + 1) _)⁻¹ • s p.2 = s p.2
        rw [halfPoint_label_last, inv_one, one_smul]
      have h₄ : T.inl.comp T.left = T.inr.comp T.right := ContinuousMap.ext T.comm
      have h₅ : map R (freeIncl Z M) (map R (inclOrbits Y (stage_mono (Nat.le_succ M))) c) =
          map R ContinuousMap.snd (map R s e) := by
        rw [← h₂, ← map_map, h₁, map_map, ← ContinuousMap.comp_assoc, h₄, ContinuousMap.comp_assoc,
          ← map_map, ← he, map_map, h₃, map_map]
      rw [h₅, map_map, map_map]
      refine congrArg (fun f => map R f (map R s e)) (ContinuousMap.ext fun p => ?_)
      rfl
    intro c
    obtain ⟨z, hz⟩ := key (map R (freeProj Z (M + 1)) c)
    refine ⟨z, ?_⟩
    have h₁ : (freeProj Z (M + 1)).comp (freeIncl (G := G) Z (M + 1)) = .id _ :=
      ContinuousMap.ext fun p => Prod.ext
        ((congrArg (· • p.1) (inv_one (G := G))).trans (one_smul G p.1)) rfl
    have h₂ := congrArg (map R (freeIncl Z (M + 1))) hz
    rw [map_map, map_map, h₁, map_id, freeSnd, ContinuousMap.comp_assoc, h₁] at h₂
    exact h₂

/-- **Stability**: the restriction `H̄^q((E_{M+1} × X)/G) → H̄^q((E_M × X)/G)` is bijective for
`q < M`. -/
theorem bijective_stage_succ {M q : ℕ} (hq : q < M) :
    Bijective (map (M := A) (n := q) R (inclOrbits X (stage_mono (G := G) (Nat.le_succ M)))) :=
  ⟨injective_stage_succ X R M q fun _ hk => surjective_map_snd G R M X (by omega),
    surjective_stage_succ X R M q (surjective_map_snd G R M X hq)⟩

/-! ### Exhaustion of the Borel construction -/

variable (G) in
/-- The open neighbourhood of `E_M` in `EG` where the sum of the first `M + 1` coordinates is larger
than `1/(M + 2)`. -/
def openStage (M : ℕ) : SubMulAction G (MilnorJoin G) where
  carrier := {x | 1 / ((M : ℝ) + 2) < partialSum M x}
  smul_mem' _ _ hx := hx

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem partialSum_pos_of_mem_openStage {M : ℕ} (x : MilnorJoin G) (hx : x ∈ openStage G M) :
    0 < partialSum M x := lt_trans (by positivity) (show 1 / ((M : ℝ) + 2) < partialSum M x from hx)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem stage_le_openStage (M : ℕ) : stage G M ≤ openStage G M := fun x hx => by
  change 1 / ((M : ℝ) + 2) < partialSum M x
  rw [partialSum_eq_one hx, div_lt_one (by positivity)]
  linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem lt_partialSum_succ {M : ℕ} {x : MilnorJoin G} (hx : 1 / ((M : ℝ) + 2) ≤ partialSum M x) :
    x ∈ openStage G (M + 1) := by
  change 1 / (((M + 1 : ℕ) : ℝ) + 2) < partialSum (M + 1) x
  refine lt_of_lt_of_le ?_ (hx.trans (partialSum_mono (Nat.le_succ M) x))
  push_cast
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem openStage_mono (M : ℕ) : openStage G M ≤ openStage G (M + 1) :=
  fun _ hx => lt_partialSum_succ (le_of_lt hx)

/-- `E_M` is an equivariant deformation retract of its open neighbourhood. -/
theorem bijective_stage_open (M q : ℕ) :
    Bijective (map (M := A) (n := q) R (inclOrbits X (stage_le_openStage (G := G) M))) := by
  have hS := partialSum_pos_of_mem_openStage (G := G) (M := M)
  have h₁ := normal_point_one_mem M (openStage G M) hS
  refine bijective_map R (g := deform X (normal M (openStage G M) hS) h₁) ?_ ?_
  · rw [deform_comp_inclOrbits]
    exact fun x => normal_weight_of_mem M _ hS _ x.2
  · exact inclOrbits_comp_deform X _ _ h₁ fun t x =>
      lt_of_lt_of_le x.2 (le_partialSum_normal M _ hS t x)

theorem bijective_openStage_succ {M q : ℕ} (hq : q < M) :
    Bijective (map (M := A) (n := q) R (inclOrbits X (openStage_mono (G := G) M))) := by
  have h₁ : (map (M := A) (n := q) R (inclOrbits X (stage_le_openStage (G := G) M))).comp
      (map R (inclOrbits X (openStage_mono M))) =
      (map R (inclOrbits X (stage_mono (Nat.le_succ M)))).comp
        (map R (inclOrbits X (stage_le_openStage (M + 1)))) := by
    rw [← map_comp, ← map_comp, inclOrbits_comp, inclOrbits_comp]
  have h₂ : Bijective ((map (M := A) (n := q) R (inclOrbits X (stage_le_openStage (G := G) M))).comp
      (map R (inclOrbits X (openStage_mono M)))) := by
    rw [h₁]
    exact (bijective_stage_succ X R hq).comp (bijective_stage_open X R (M + 1) q)
  exact (Bijective.of_comp_iff' (bijective_stage_open X R M q) _).1 h₂

variable (G) in
/-- The exhaustion of the Borel construction by the open neighbourhoods of the stages with number
at least `N`. -/
def borelExhaustion (N : ℕ) :
    Exhaustion (orbitRel.Quotient G (MilnorJoin G × X)) fun m =>
      Orbits (openStage G (N + m)) X where
  incl m := MilnorJoin.onOrbits
    ⟨fun p : openStage G (N + m) × X => (p.1.1, p.2),
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd⟩ fun _ _ => rfl
  step m := inclOrbits X (openStage_mono (N + m))
  comm m z := Quotient.inductionOn z fun _ => rfl
  isOpenEmbedding m := by
    refine isOpenEmbedding_onOrbits _ _ ?_
    have ho : IsOpen (openStage G (N + m) : Set (MilnorJoin G)) :=
      isOpen_lt continuous_const (continuous_partialSum _)
    exact ho.isOpenEmbedding_subtypeVal.prodMap .id
  closure_subset m := by
    let f : C(orbitRel.Quotient G (MilnorJoin G × X), ℝ) :=
      ⟨Quotient.lift (fun p : MilnorJoin G × X => partialSum (N + m) p.1) (by
        rintro _ p ⟨g, rfl⟩
        rfl), Continuous.quotient_lift ((continuous_partialSum _).comp continuous_fst) _⟩
    have hc : IsClosed {z | 1 / (((N + m : ℕ) : ℝ) + 2) ≤ f z} :=
      isClosed_le continuous_const f.continuous
    refine (closure_minimal ?_ hc).trans fun z => ?_
    · rintro _ ⟨z, rfl⟩
      induction z using Quotient.inductionOn with | _ p
      have h : 1 / (((N + m : ℕ) : ℝ) + 2) < partialSum (N + m) p.1.1 := p.1.2
      exact h.le
    · induction z using Quotient.inductionOn with | _ p
      intro hp
      exact ⟨Quotient.mk _ (⟨p.1, lt_partialSum_succ hp⟩, p.2), rfl⟩
  exists_mem z := by
    induction z using Quotient.inductionOn with | _ p
    obtain ⟨M, hM⟩ := exists_partialSum_eq_one p.1
    refine ⟨M, Quotient.mk _ (⟨p.1, ?_⟩, p.2), rfl⟩
    change 1 / (((N + M : ℕ) : ℝ) + 2) < partialSum (N + M) p.1
    refine lt_of_lt_of_le ?_ (hM.symm.le.trans (partialSum_mono (Nat.le_add_left M N) p.1))
    rw [div_lt_one (by positivity)]
    linarith [(Nat.cast_nonneg (N + M) : (0 : ℝ) ≤ ((N + M : ℕ) : ℝ))]

variable (G) in
/-- The inclusion `(E_M × X)/G → (EG × X)/G`. -/
def stageIncl (M : ℕ) : C(Orbits (stage G M) X, orbitRel.Quotient G (MilnorJoin G × X)) :=
  MilnorJoin.onOrbits
    ⟨fun p : stage G M × X => (p.1.1, p.2),
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd⟩ fun _ _ => rfl

/-- **Finite stages compute the cohomology of the Borel construction**: for every topological group
`G`, every `G`-space `X` and `q < M` the restriction `H̄^q((EG × X)/G) → H̄^q((E_M × X)/G)` in
Alexander–Spanier cohomology is bijective. -/
theorem bijective_stage {M q : ℕ} (hq : q < M) :
    Bijective (map (M := A) (n := q) R (stageIncl G X M)) := by
  let T := borelExhaustion G X M
  have h₁ : Bijective (map (M := A) (n := q) R (T.incl 0)) :=
    T.bijective_map R (fun m => bijective_openStage_succ X R (by omega))
      fun k hk m => (bijective_openStage_succ X R (by omega)).2
  have h₂ : stageIncl G X M = (T.incl 0).comp (inclOrbits X (stage_le_openStage M)) :=
    ContinuousMap.ext fun z => Quotient.inductionOn z fun _ => rfl
  rw [h₂, map_comp]
  exact (bijective_stage_open X R M q).comp h₁

end TopComb.JoinStages
