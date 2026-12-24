module

public import TopComb.TransformationGroups.FamilyJoin.Absorption

/-!
# The join with the Milnor topology is associative

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Section I.6, (6.18), Exercise 1, p. 50:
"Prove or disprove: The join with Milnor's topology is associative." It is associative, also for
infinitely many factors.

* `continuous_tsum_of_hasSum_one`: if continuous functions `w_j ≥ 0` have the sum `1` at every
  point, then the sum of a subfamily is continuous;
* `IndexedMilnorJoin.sigmaEquiv`: for spaces `X_{ij}` there is a homeomorphism
  `*_i (*_j X_{ij}) ≅ *_{(i, j)} X_{ij}`; a point with the weights `s_i` and `t_{ij}` goes to the
  point with the weights `s_i t_{ij}` and the same coordinates in the spaces `X_{ij}`;
* `MilnorJoinPair.assocEquiv`: the homeomorphism `(X * Y) * Z ≅ X * (Y * Z)`, with the formula
  `MilnorJoinPair.assocEquiv_pair`; `MilnorJoinPair.commEquiv`: `X * Y ≅ Y * X`.

If a group acts on the factors, the homeomorphisms are equivariant.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Function

namespace TopComb

/-! ### Sums of subfamilies -/

/-- Let `w_j ≥ 0` be continuous functions with `Σ_j w_j = 1` at every point. Then the sum of the
functions with indices in the image of an injection `e` is continuous. -/
theorem continuous_tsum_of_hasSum_one {J K Z : Type*} [TopologicalSpace Z] {w : J → Z → ℝ}
    (hw : ∀ j, Continuous (w j)) (h0 : ∀ j z, 0 ≤ w j z) (h1 : ∀ z, HasSum (fun j => w j z) 1)
    {e : K → J} (he : Injective e) : Continuous fun z => ∑' k, w (e k) z := by
  classical
  let v (j : J) (z : Z) : ℝ := if j ∈ range e then w j z else 0
  have hv : ∀ j, Continuous (v j) := fun j => by
    by_cases h : j ∈ range e
    · exact (hw j).congr fun z => (ite_eq_left h).symm
    · exact continuous_const.congr fun z => (ite_eq_right h).symm
  have hsum (z : Z) : HasSum (fun j => v j z) (∑' k, w (e k) z) := by
    refine (hasSum_iff_hasSum_of_ne_zero_bij (fun k => e k) (fun a b h => Subtype.ext (he h)) ?_
      ?_).mpr ((h1 z).summable.comp_injective he).hasSum
    · intro j hj
      by_cases h : j ∈ range e
      · obtain ⟨k, rfl⟩ := h
        exact ⟨⟨k, fun h => hj ((ite_eq_left ⟨k, rfl⟩).trans h)⟩, rfl⟩
      · exact absurd (ite_eq_right h) hj
    · exact fun k => ite_eq_left ⟨k.1, rfl⟩
  refine continuous_iff_continuousAt.mpr fun z₀ =>
    continuousAt_of_locally_uniform_approx_of_continuousAt fun u hu => ?_
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.mp hu
  obtain ⟨F, hF⟩ := ((h1 z₀).eventually (lt_mem_nhds (show 1 - ε < 1 by linarith))).exists
  have hc : Continuous fun z => ∑ j ∈ F, w j z := by fun_prop
  refine ⟨_, hc.continuousAt.eventually (lt_mem_nhds hF), fun z => ∑ j ∈ F, v j z,
    (continuous_finsetSum F fun j _ => hv j).continuousAt, fun z hz => hεu ?_⟩
  have hz' : 1 - ε < ∑ j ∈ F, w j z := hz
  have h2 : ∑ j ∈ F, v j z ≤ ∑' k, w (e k) z := sum_le_hasSum F (fun j _ => by
    dsimp only [v]
    split_ifs
    exacts [h0 j z, le_rfl]) (hsum z)
  have h3 := sum_le_hasSum F (fun j _ => by
    dsimp only [v]
    split_ifs
    exacts [(sub_self _).ge, by simpa using h0 j z]) ((h1 z).sub (hsum z))
  rw [Finset.sum_sub_distrib] at h3
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ### Iterated joins of families -/

namespace IndexedMilnorJoin

section Sigma

variable {I : Type*} {J : I → Type*} {X : ∀ i, J i → Type*}

/-- The weight `s_i t_{ij}` of an iterated join. -/
def sigmaWeight (x : IndexedMilnorJoin fun i => IndexedMilnorJoin (X i)) (p : Σ i, J i) : ℝ :=
  open scoped Classical in
  if h : 0 < x.weight p.1 then x.weight p.1 * (x.label p.1 h).weight p.2 else 0

theorem sigmaWeight_of_pos {x : IndexedMilnorJoin fun i => IndexedMilnorJoin (X i)} {i : I}
    (h : 0 < x.weight i) (j : J i) :
    sigmaWeight x ⟨i, j⟩ = x.weight i * (x.label i h).weight j :=
  dite_eq_left h

theorem sigmaWeight_of_not_pos {x : IndexedMilnorJoin fun i => IndexedMilnorJoin (X i)} {i : I}
    (h : ¬ 0 < x.weight i) (j : J i) : sigmaWeight x ⟨i, j⟩ = 0 :=
  dite_eq_right h

theorem sigmaWeight_nonneg (x : IndexedMilnorJoin fun i => IndexedMilnorJoin (X i))
    (p : Σ i, J i) : 0 ≤ sigmaWeight x p := by
  obtain ⟨i, j⟩ := p
  by_cases h : 0 < x.weight i
  · rw [sigmaWeight_of_pos h]
    exact mul_nonneg h.le ((x.label i h).nonneg j)
  · rw [sigmaWeight_of_not_pos h]

theorem sigmaWeight_pos_iff {x : IndexedMilnorJoin fun i => IndexedMilnorJoin (X i)} {i : I}
    {j : J i} : 0 < sigmaWeight x ⟨i, j⟩ ↔ ∃ h : 0 < x.weight i, 0 < (x.label i h).weight j := by
  by_cases h : 0 < x.weight i
  · rw [sigmaWeight_of_pos h, mul_pos_iff_of_pos_left h]
    exact ⟨fun h' => ⟨h, h'⟩, fun ⟨_, h'⟩ => h'⟩
  · rw [sigmaWeight_of_not_pos h]
    exact ⟨fun h' => absurd h' (lt_irrefl _), fun ⟨h', _⟩ => absurd h' h⟩

theorem hasSum_sigmaWeight_fiber (x : IndexedMilnorJoin fun i => IndexedMilnorJoin (X i)) (i : I) :
    HasSum (fun j => sigmaWeight x ⟨i, j⟩) (x.weight i) := by
  by_cases h : 0 < x.weight i
  · have hs := (x.label i h).sum.mul_left (x.weight i)
    rw [mul_one] at hs
    exact hs.congr_fun fun j => sigmaWeight_of_pos h j
  · rw [le_antisymm (not_lt.mp h) (x.nonneg i)]
    exact hasSum_zero.congr_fun fun j => sigmaWeight_of_not_pos h j

theorem finite_support_sigmaWeight (x : IndexedMilnorJoin fun i => IndexedMilnorJoin (X i)) :
    (support (sigmaWeight x)).Finite := by
  classical
  let T (i : I) : Set (J i) := {j | 0 < sigmaWeight x ⟨i, j⟩}
  have hT (i : I) : (T i).Finite := by
    by_cases h : 0 < x.weight i
    · refine (x.label i h).finite.subset fun j hj => ?_
      obtain ⟨_, h'⟩ := sigmaWeight_pos_iff.mp hj
      exact ne_of_gt h'
    · refine finite_empty.subset fun j hj => ?_
      exact h (sigmaWeight_pos_iff.mp hj).1
  refine (x.finite.biUnion fun i _ => (hT i).image (Sigma.mk i)).subset ?_
  rintro ⟨i, j⟩ hp
  have hp' := (sigmaWeight_nonneg x ⟨i, j⟩).lt_of_ne' hp
  exact mem_iUnion₂.mpr ⟨i, ne_of_gt (sigmaWeight_pos_iff.mp hp').1, j, hp', rfl⟩

/-- The point of `*_{(i, j)} X_{ij}` given by a point of the iterated join `*_i (*_j X_{ij})`. -/
def toSigma (x : IndexedMilnorJoin fun i => IndexedMilnorJoin (X i)) :
    IndexedMilnorJoin fun p : Σ i, J i => X p.1 p.2 where
  weight := sigmaWeight x
  nonneg := sigmaWeight_nonneg x
  finite := finite_support_sigmaWeight x
  sum := by
    have h : Summable (sigmaWeight x) :=
      summable_of_hasFiniteSupport (finite_support_sigmaWeight x)
    have h' := h.hasSum.sigma fun i => hasSum_sigmaWeight_fiber x i
    exact h'.unique x.sum ▸ h.hasSum
  label p hp :=
    (x.label p.1 (sigmaWeight_pos_iff.mp hp).1).label p.2 (sigmaWeight_pos_iff.mp hp).2

/-- The sum of the weights with first index `i` of a point of `*_{(i, j)} X_{ij}`. -/
def blockWeight (y : IndexedMilnorJoin fun p : Σ i, J i => X p.1 p.2) (i : I) : ℝ :=
  ∑' j, y.weight ⟨i, j⟩

theorem hasSum_blockWeight (y : IndexedMilnorJoin fun p : Σ i, J i => X p.1 p.2) (i : I) :
    HasSum (fun j => y.weight ⟨i, j⟩) (blockWeight y i) :=
  (y.sum.summable.comp_injective sigma_mk_injective).hasSum

theorem blockWeight_nonneg (y : IndexedMilnorJoin fun p : Σ i, J i => X p.1 p.2) (i : I) :
    0 ≤ blockWeight y i :=
  tsum_nonneg fun _ => y.nonneg _

theorem weight_le_blockWeight (y : IndexedMilnorJoin fun p : Σ i, J i => X p.1 p.2) (i : I)
    (j : J i) : y.weight ⟨i, j⟩ ≤ blockWeight y i :=
  le_hasSum (hasSum_blockWeight y i) j fun _ _ => y.nonneg _

/-- The point of the iterated join `*_i (*_j X_{ij})` given by a point of `*_{(i, j)} X_{ij}`. -/
def ofSigma (y : IndexedMilnorJoin fun p : Σ i, J i => X p.1 p.2) :
    IndexedMilnorJoin fun i => IndexedMilnorJoin (X i) where
  weight := blockWeight y
  nonneg := blockWeight_nonneg y
  finite := by
    refine (y.finite.image Sigma.fst).subset fun i hi => ?_
    by_contra h
    refine hi ((tsum_congr fun j => ?_).trans tsum_zero)
    by_contra hj
    exact h ⟨⟨i, j⟩, hj, rfl⟩
  sum := y.sum.sigma (hasSum_blockWeight y)
  label i hi :=
    { weight := fun j => y.weight ⟨i, j⟩ / blockWeight y i
      nonneg := fun j => div_nonneg (y.nonneg _) hi.le
      finite := (y.finite.preimage sigma_mk_injective.injOn).subset fun j hj h => hj (by
        change y.weight ⟨i, j⟩ / _ = 0
        rw [h, zero_div])
      sum := by
        have h := (hasSum_blockWeight y i).div_const (blockWeight y i)
        rwa [div_self hi.ne'] at h
      label := fun j hj => y.label ⟨i, j⟩ ((div_pos_iff_of_pos_right hi).mp hj) }

theorem ofSigma_toSigma (x : IndexedMilnorJoin fun i => IndexedMilnorJoin (X i)) :
    ofSigma (toSigma x) = x := by
  have hw (i : I) : blockWeight (toSigma x) i = x.weight i :=
    (hasSum_sigmaWeight_fiber x i).tsum_eq
  refine ext hw fun i _ hi => ext (fun j => ?_) fun j _ _ => rfl
  change sigmaWeight x ⟨i, j⟩ / blockWeight (toSigma x) i = _
  rw [hw, sigmaWeight_of_pos hi, mul_div_cancel_left₀ _ hi.ne']

theorem toSigma_ofSigma (y : IndexedMilnorJoin fun p : Σ i, J i => X p.1 p.2) :
    toSigma (ofSigma y) = y := by
  refine ext (fun p => ?_) fun _ _ _ => rfl
  obtain ⟨i, j⟩ := p
  change sigmaWeight (ofSigma y) ⟨i, j⟩ = _
  by_cases h : 0 < blockWeight y i
  · rw [sigmaWeight_of_pos (x := ofSigma y) h]
    exact mul_div_cancel₀ _ h.ne'
  · rw [sigmaWeight_of_not_pos (x := ofSigma y) h]
    exact le_antisymm (y.nonneg _) ((weight_le_blockWeight y i j).trans (not_lt.mp h))

variable [∀ i j, TopologicalSpace (X i j)]

theorem continuous_toSigma : Continuous (toSigma (X := X)) := by
  let w (i : I) : C(IndexedMilnorJoin fun i => IndexedMilnorJoin (X i), ℝ) :=
    ⟨fun x => x.weight i, continuous_weight i⟩
  let s (i : I) (j : J i) : C({x // 0 < w i x}, ℝ) :=
    ⟨fun x => (x.1.label i x.2).weight j, (continuous_weight j).comp (continuous_label i)⟩
  refine continuous (fun p => ?_) fun p => ?_
  · exact (composedFun w (fun i x => x.nonneg i) s (fun i j x => (x.1.label i x.2).nonneg j)
      (fun i x => (x.1.label i x.2).sum) p).continuous
  · obtain ⟨i, j⟩ := p
    let r : {x : IndexedMilnorJoin fun i => IndexedMilnorJoin (X i) //
        0 < (toSigma x).weight ⟨i, j⟩} → {x : IndexedMilnorJoin fun i => IndexedMilnorJoin (X i) //
          0 < x.weight i} := fun x => ⟨x.1, (sigmaWeight_pos_iff.mp x.2).1⟩
    have hr : Continuous r := continuous_subtype_val.subtype_mk _
    exact (continuous_label j).comp (f := fun x => (⟨(r x).1.label i (r x).2,
      (sigmaWeight_pos_iff.mp x.2).2⟩ : {y : IndexedMilnorJoin (X i) // 0 < y.weight j}))
      (((continuous_label i).comp hr).subtype_mk _)

theorem continuous_blockWeight (i : I) :
    Continuous fun y : IndexedMilnorJoin (fun p : Σ i, J i => X p.1 p.2) => blockWeight y i :=
  continuous_tsum_of_hasSum_one
    (w := fun p (y : IndexedMilnorJoin fun p : Σ i, J i => X p.1 p.2) => y.weight p)
    (fun p => continuous_weight p) (fun p y => y.nonneg p) (fun y => y.sum) sigma_mk_injective

theorem continuous_ofSigma : Continuous (ofSigma (X := X)) := by
  refine continuous continuous_blockWeight fun i => continuous (fun j => ?_) fun j => ?_
  · exact ((continuous_weight _).comp continuous_subtype_val).div
      ((continuous_blockWeight i).comp continuous_subtype_val) fun y => ne_of_gt y.2
  · let r : {y : {y : IndexedMilnorJoin (fun p : Σ i, J i => X p.1 p.2) // 0 < blockWeight y i} //
        0 < y.1.weight ⟨i, j⟩ / blockWeight y.1 i} →
          {y : IndexedMilnorJoin (fun p : Σ i, J i => X p.1 p.2) // 0 < y.weight ⟨i, j⟩} :=
      fun y => ⟨y.1.1, (div_pos_iff_of_pos_right y.1.2).mp y.2⟩
    exact (continuous_label (X := fun p : Σ i, J i => X p.1 p.2) ⟨i, j⟩).comp
      (f := r) ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)

variable {G : Type*} [Group G] [∀ i j, MulAction G (X i j)]

variable (G X) in
/-- **The join with the Milnor topology is associative**, for families of arbitrary size: the
homeomorphism `*_i (*_j X_{ij}) ≅ *_{(i, j)} X_{ij}`, which is equivariant if a group acts on the
factors (tom Dieck, *Transformation Groups*, (6.18), Exercise 1). -/
def sigmaEquiv : EquivariantHomeomorph G (IndexedMilnorJoin fun i => IndexedMilnorJoin (X i))
    (IndexedMilnorJoin fun p : Σ i, J i => X p.1 p.2) where
  toFun := toSigma
  invFun := ofSigma
  left_inv := ofSigma_toSigma
  right_inv := toSigma_ofSigma
  continuous_toFun := continuous_toSigma
  continuous_invFun := continuous_ofSigma
  map_smul' _ _ := rfl

/-- The weights of a point of an iterated join are multiplied. -/
theorem sigmaEquiv_weight (x : IndexedMilnorJoin fun i => IndexedMilnorJoin (X i)) (i : I)
    (h : 0 < x.weight i) (j : J i) :
    (sigmaEquiv X G x).weight ⟨i, j⟩ = x.weight i * (x.label i h).weight j :=
  sigmaWeight_of_pos h j

/-- The coordinates in the spaces `X_{ij}` do not change. -/
theorem sigmaEquiv_label (x : IndexedMilnorJoin fun i => IndexedMilnorJoin (X i)) (i : I)
    (j : J i) (h : 0 < (sigmaEquiv X G x).weight ⟨i, j⟩) :
    ∃ (hi : 0 < x.weight i) (hj : 0 < (x.label i hi).weight j),
      (sigmaEquiv X G x).label ⟨i, j⟩ h = (x.label i hi).label j hj :=
  ⟨(sigmaWeight_pos_iff.mp h).1, (sigmaWeight_pos_iff.mp h).2, rfl⟩

end Sigma

end IndexedMilnorJoin

/-! ### Joins of two and three spaces -/

namespace MilnorJoinPair

section Assoc

variable {X Y Z : Type*}

/-- The weight of `X` in a point of `(X * Y) * Z`. -/
def outerWeight (p : MilnorJoinPair (MilnorJoinPair X Y) Z) : ℝ :=
  open scoped Classical in
  if h : 0 < 1 - p.weight true then (1 - p.weight true) * (1 - (p.fst h).weight true) else 0

theorem outerWeight_of_pos {p : MilnorJoinPair (MilnorJoinPair X Y) Z}
    (h : 0 < 1 - p.weight true) :
    outerWeight p = (1 - p.weight true) * (1 - (p.fst h).weight true) :=
  dite_eq_left h

theorem outerWeight_of_not_pos {p : MilnorJoinPair (MilnorJoinPair X Y) Z}
    (h : ¬ 0 < 1 - p.weight true) : outerWeight p = 0 :=
  dite_eq_right h

theorem outerWeight_nonneg (p : MilnorJoinPair (MilnorJoinPair X Y) Z) : 0 ≤ outerWeight p := by
  by_cases h : 0 < 1 - p.weight true
  · rw [outerWeight_of_pos h]
    exact mul_nonneg h.le (sub_nonneg.mpr ((p.fst h).weight_le_one _))
  · rw [outerWeight_of_not_pos h]

theorem outerWeight_le (p : MilnorJoinPair (MilnorJoinPair X Y) Z) :
    outerWeight p ≤ 1 - p.weight true := by
  by_cases h : 0 < 1 - p.weight true
  · rw [outerWeight_of_pos h]
    exact mul_le_of_le_one_right h.le (sub_le_self _ ((p.fst h).nonneg _))
  · rw [outerWeight_of_not_pos h]
    exact sub_nonneg.mpr (p.weight_le_one _)

theorem of_outerWeight_pos {p : MilnorJoinPair (MilnorJoinPair X Y) Z}
    (h : 0 < 1 - (1 - outerWeight p)) :
    ∃ h' : 0 < 1 - p.weight true, 0 < 1 - (p.fst h').weight true := by
  rw [sub_sub_cancel] at h
  by_cases h' : 0 < 1 - p.weight true
  · rw [outerWeight_of_pos h'] at h
    exact ⟨h', (mul_pos_iff_of_pos_left h').mp h⟩
  · rw [outerWeight_of_not_pos h'] at h
    exact absurd h (lt_irrefl _)

theorem of_innerWeight_lt {p : MilnorJoinPair (MilnorJoinPair X Y) Z} (hp : 0 < 1 - outerWeight p)
    (h : 0 < 1 - p.weight true / (1 - outerWeight p)) :
    ∃ h' : 0 < 1 - p.weight true, 0 < (p.fst h').weight true := by
  rw [sub_pos, div_lt_one hp] at h
  have h0 := outerWeight_nonneg p
  have h' : 0 < 1 - p.weight true := by linarith
  refine ⟨h', ?_⟩
  rw [outerWeight_of_pos h'] at h
  exact pos_of_mul_pos_right (a := 1 - p.weight true) (by linarith) h'.le

/-- The map `(X * Y) * Z → X * (Y * Z)`. -/
def assocFun (p : MilnorJoinPair (MilnorJoinPair X Y) Z) :
    MilnorJoinPair X (MilnorJoinPair Y Z) :=
  pair (1 - outerWeight p)
    (sub_nonneg.mpr ((outerWeight_le p).trans (sub_le_self _ (p.nonneg _))))
    (sub_le_self _ (outerWeight_nonneg p))
    (fun h => (p.fst (of_outerWeight_pos h).1).fst (of_outerWeight_pos h).2) fun h =>
      pair (p.weight true / (1 - outerWeight p)) (div_nonneg (p.nonneg _) h.le)
        ((div_le_one h).mpr (by linarith [outerWeight_le p]))
        (fun h' => (p.fst (of_innerWeight_lt h h').1).snd (of_innerWeight_lt h h').2)
        fun h' => p.snd ((div_pos_iff_of_pos_right h).mp h')

/-- The weight of `Z` in a point of `X * (Y * Z)`. -/
def innerWeight (q : MilnorJoinPair X (MilnorJoinPair Y Z)) : ℝ :=
  open scoped Classical in
  if h : 0 < q.weight true then q.weight true * (q.snd h).weight true else 0

theorem innerWeight_of_pos {q : MilnorJoinPair X (MilnorJoinPair Y Z)} (h : 0 < q.weight true) :
    innerWeight q = q.weight true * (q.snd h).weight true :=
  dite_eq_left h

theorem innerWeight_of_not_pos {q : MilnorJoinPair X (MilnorJoinPair Y Z)}
    (h : ¬ 0 < q.weight true) : innerWeight q = 0 :=
  dite_eq_right h

theorem innerWeight_nonneg (q : MilnorJoinPair X (MilnorJoinPair Y Z)) : 0 ≤ innerWeight q := by
  by_cases h : 0 < q.weight true
  · rw [innerWeight_of_pos h]
    exact mul_nonneg h.le ((q.snd h).nonneg _)
  · rw [innerWeight_of_not_pos h]

theorem innerWeight_le (q : MilnorJoinPair X (MilnorJoinPair Y Z)) :
    innerWeight q ≤ q.weight true := by
  by_cases h : 0 < q.weight true
  · rw [innerWeight_of_pos h]
    exact mul_le_of_le_one_right h.le ((q.snd h).weight_le_one _)
  · rw [innerWeight_of_not_pos h]
    exact q.nonneg _

theorem of_innerWeight_pos {q : MilnorJoinPair X (MilnorJoinPair Y Z)} (h : 0 < innerWeight q) :
    ∃ h' : 0 < q.weight true, 0 < (q.snd h').weight true := by
  by_cases h' : 0 < q.weight true
  · rw [innerWeight_of_pos h'] at h
    exact ⟨h', (mul_pos_iff_of_pos_left h').mp h⟩
  · rw [innerWeight_of_not_pos h'] at h
    exact absurd h (lt_irrefl _)

theorem of_quotient_lt {q : MilnorJoinPair X (MilnorJoinPair Y Z)} (hq : 0 < 1 - innerWeight q)
    (h : 0 < 1 - (q.weight true - innerWeight q) / (1 - innerWeight q)) :
    0 < 1 - q.weight true := by
  rw [sub_pos, div_lt_one hq] at h
  linarith

theorem of_quotient_pos {q : MilnorJoinPair X (MilnorJoinPair Y Z)} (hq : 0 < 1 - innerWeight q)
    (h : 0 < (q.weight true - innerWeight q) / (1 - innerWeight q)) :
    ∃ h' : 0 < q.weight true, 0 < 1 - (q.snd h').weight true := by
  rw [div_pos_iff_of_pos_right hq, sub_pos] at h
  have h' : 0 < q.weight true := (innerWeight_nonneg q).trans_lt h
  refine ⟨h', ?_⟩
  rw [innerWeight_of_pos h'] at h
  refine pos_of_mul_pos_right (a := q.weight true) ?_ h'.le
  linarith

/-- The map `X * (Y * Z) → (X * Y) * Z`. -/
def assocInv (q : MilnorJoinPair X (MilnorJoinPair Y Z)) :
    MilnorJoinPair (MilnorJoinPair X Y) Z :=
  pair (innerWeight q) (innerWeight_nonneg q) ((innerWeight_le q).trans (q.weight_le_one _))
    (fun h => pair ((q.weight true - innerWeight q) / (1 - innerWeight q))
      (div_nonneg (sub_nonneg.mpr (innerWeight_le q)) h.le)
      ((div_le_one h).mpr (by linarith [q.weight_le_one true]))
      (fun h' => q.fst (of_quotient_lt h h'))
      fun h' => (q.snd (of_quotient_pos h h').1).fst (of_quotient_pos h h').2)
    fun h => (q.snd (of_innerWeight_pos h).1).snd (of_innerWeight_pos h).2

theorem assocInv_assocFun (p : MilnorJoinPair (MilnorJoinPair X Y) Z) :
    assocInv (assocFun p) = p := by
  have hw : innerWeight (assocFun p) = p.weight true := by
    by_cases h : 0 < 1 - outerWeight p
    · exact (innerWeight_of_pos (q := assocFun p) h).trans (mul_div_cancel₀ _ h.ne')
    · refine (innerWeight_of_not_pos (q := assocFun p) h).trans ?_
      linarith [outerWeight_le p, p.nonneg true]
  refine ext' hw (fun h h' => ext' ?_ (fun _ _ => rfl) fun _ _ => rfl) fun _ _ => rfl
  change (1 - outerWeight p - innerWeight (assocFun p)) / (1 - innerWeight (assocFun p)) = _
  rw [hw, outerWeight_of_pos h', div_eq_iff h'.ne']
  ring

theorem assocFun_assocInv (q : MilnorJoinPair X (MilnorJoinPair Y Z)) :
    assocFun (assocInv q) = q := by
  have hw : 1 - outerWeight (assocInv q) = q.weight true := by
    by_cases h : 0 < 1 - innerWeight q
    · rw [outerWeight_of_pos (p := assocInv q) h]
      change 1 - (1 - innerWeight q) *
        (1 - (q.weight true - innerWeight q) / (1 - innerWeight q)) = _
      field_simp
      ring
    · rw [outerWeight_of_not_pos (p := assocInv q) h]
      linarith [innerWeight_le q, q.weight_le_one true]
  refine ext' hw (fun _ _ => rfl) fun h h' => ext' ?_ (fun _ _ => rfl) fun _ _ => rfl
  change innerWeight q / (1 - outerWeight (assocInv q)) = _
  rw [hw, innerWeight_of_pos h', mul_div_cancel_left₀ _ h'.ne']

variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem continuous_outerWeight :
    Continuous (outerWeight : MilnorJoinPair (MilnorJoinPair X Y) Z → ℝ) := by
  let w : C(MilnorJoinPair (MilnorJoinPair X Y) Z, ℝ) :=
    ⟨fun p => 1 - p.weight true, continuous_const.sub (IndexedMilnorJoin.continuous_weight true)⟩
  exact (extendMul w (fun p => sub_nonneg.mpr (p.weight_le_one _))
    ⟨fun p => 1 - (p.1.fst p.2).weight true,
      continuous_const.sub ((IndexedMilnorJoin.continuous_weight true).comp continuous_fst)⟩
    fun p => ⟨sub_nonneg.mpr ((p.1.fst p.2).weight_le_one _),
      sub_le_self _ ((p.1.fst p.2).nonneg _)⟩).continuous

theorem continuous_innerWeight :
    Continuous (innerWeight : MilnorJoinPair X (MilnorJoinPair Y Z) → ℝ) := by
  let w : C(MilnorJoinPair X (MilnorJoinPair Y Z), ℝ) :=
    ⟨fun p => p.weight true, IndexedMilnorJoin.continuous_weight true⟩
  exact (extendMul w (fun p => p.nonneg _) ⟨fun p => (p.1.snd p.2).weight true,
    (IndexedMilnorJoin.continuous_weight true).comp continuous_snd⟩
    fun p => ⟨(p.1.snd p.2).nonneg _, (p.1.snd p.2).weight_le_one _⟩).continuous

theorem continuous_assocFun : Continuous (assocFun (X := X) (Y := Y) (Z := Z)) := by
  refine continuous_pair (continuous_const.sub continuous_outerWeight) ?_
    (continuous_pair ?_ ?_ ?_)
  · exact continuous_fst.comp
      (f := fun z : {z : MilnorJoinPair (MilnorJoinPair X Y) Z // 0 < 1 - (1 - outerWeight z)} =>
        (⟨z.1.fst (of_outerWeight_pos z.2).1, (of_outerWeight_pos z.2).2⟩ :
          {y : MilnorJoinPair X Y // 0 < 1 - y.weight true}))
      ((continuous_fst.comp (f := fun z : {z : MilnorJoinPair (MilnorJoinPair X Y) Z //
          0 < 1 - (1 - outerWeight z)} => (⟨z.1, (of_outerWeight_pos z.2).1⟩ :
            {y : MilnorJoinPair (MilnorJoinPair X Y) Z // 0 < 1 - y.weight true}))
        (continuous_subtype_val.subtype_mk _)).subtype_mk _)
  · exact ((IndexedMilnorJoin.continuous_weight true).comp continuous_subtype_val).div
      ((continuous_const.sub continuous_outerWeight).comp continuous_subtype_val)
      fun z => ne_of_gt z.2
  · let D := {z : {z : MilnorJoinPair (MilnorJoinPair X Y) Z // 0 < 1 - outerWeight z} //
      0 < 1 - z.1.weight true / (1 - outerWeight z.1)}
    exact continuous_snd.comp
      (f := fun z : D => (⟨z.1.1.fst (of_innerWeight_lt z.1.2 z.2).1,
        (of_innerWeight_lt z.1.2 z.2).2⟩ : {y : MilnorJoinPair X Y // 0 < y.weight true}))
      ((continuous_fst.comp (f := fun z : D => (⟨z.1.1, (of_innerWeight_lt z.1.2 z.2).1⟩ :
            {y : MilnorJoinPair (MilnorJoinPair X Y) Z // 0 < 1 - y.weight true}))
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)).subtype_mk _)
  · let D := {z : {z : MilnorJoinPair (MilnorJoinPair X Y) Z // 0 < 1 - outerWeight z} //
      0 < z.1.weight true / (1 - outerWeight z.1)}
    exact continuous_snd.comp (f := fun z : D =>
      (⟨z.1.1, (div_pos_iff_of_pos_right z.1.2).mp z.2⟩ :
        {y : MilnorJoinPair (MilnorJoinPair X Y) Z // 0 < y.weight true}))
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)

theorem continuous_assocInv : Continuous (assocInv (X := X) (Y := Y) (Z := Z)) := by
  refine continuous_pair continuous_innerWeight (continuous_pair ?_ ?_ ?_) ?_
  · exact (((IndexedMilnorJoin.continuous_weight true).sub continuous_innerWeight).comp
      continuous_subtype_val).div
        ((continuous_const.sub continuous_innerWeight).comp continuous_subtype_val)
          fun z => ne_of_gt z.2
  · let D := {z : {z : MilnorJoinPair X (MilnorJoinPair Y Z) // 0 < 1 - innerWeight z} //
      0 < 1 - (z.1.weight true - innerWeight z.1) / (1 - innerWeight z.1)}
    exact continuous_fst.comp (f := fun z : D => (⟨z.1.1, of_quotient_lt z.1.2 z.2⟩ :
        {y : MilnorJoinPair X (MilnorJoinPair Y Z) // 0 < 1 - y.weight true}))
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
  · let D := {z : {z : MilnorJoinPair X (MilnorJoinPair Y Z) // 0 < 1 - innerWeight z} //
      0 < (z.1.weight true - innerWeight z.1) / (1 - innerWeight z.1)}
    exact continuous_fst.comp
      (f := fun z : D => (⟨z.1.1.snd (of_quotient_pos z.1.2 z.2).1,
        (of_quotient_pos z.1.2 z.2).2⟩ : {y : MilnorJoinPair Y Z // 0 < 1 - y.weight true}))
      ((continuous_snd.comp (f := fun z : D => (⟨z.1.1, (of_quotient_pos z.1.2 z.2).1⟩ :
            {y : MilnorJoinPair X (MilnorJoinPair Y Z) // 0 < y.weight true}))
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)).subtype_mk _)
  · exact continuous_snd.comp
      (f := fun z : {z : MilnorJoinPair X (MilnorJoinPair Y Z) // 0 < innerWeight z} =>
        (⟨z.1.snd (of_innerWeight_pos z.2).1, (of_innerWeight_pos z.2).2⟩ :
          {y : MilnorJoinPair Y Z // 0 < y.weight true}))
      ((continuous_snd.comp (f := fun z : {z : MilnorJoinPair X (MilnorJoinPair Y Z) //
          0 < innerWeight z} => (⟨z.1, (of_innerWeight_pos z.2).1⟩ :
            {y : MilnorJoinPair X (MilnorJoinPair Y Z) // 0 < y.weight true}))
        (continuous_subtype_val.subtype_mk _)).subtype_mk _)

variable (G : Type*) [Group G] [MulAction G X] [MulAction G Y] [MulAction G Z]

variable (X Y Z) in
/-- **The join of three spaces with the Milnor topology is associative**: the homeomorphism
`(X * Y) * Z ≅ X * (Y * Z)`, equivariant for the actions of a group on the three spaces (tom
Dieck, *Transformation Groups*, (6.18), Exercise 1). -/
def assocEquiv : EquivariantHomeomorph G (MilnorJoinPair (MilnorJoinPair X Y) Z)
    (MilnorJoinPair X (MilnorJoinPair Y Z)) where
  toFun := assocFun
  invFun := assocInv
  left_inv := assocInv_assocFun
  right_inv := assocFun_assocInv
  continuous_toFun := continuous_assocFun
  continuous_invFun := continuous_assocInv
  map_smul' _ _ := ext' rfl (fun _ _ => rfl) fun _ _ => ext' rfl (fun _ _ => rfl) fun _ _ => rfl

/-- The homeomorphism `(X * Y) * Z ≅ X * (Y * Z)` in coordinates: the point with the coordinates
`((1 - s)((1 - t) x, t y), s z)` goes to `((1 - u) x, u ((1 - v) y, v z))` with
`1 - u = (1 - s)(1 - t)` and `u v = s`. -/
theorem assocEquiv_pair {s t u v : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hu : 1 - u = (1 - s) * (1 - t))
    (hv : u * v = s) (x : X) (y : Y) (z : Z) :
    assocEquiv X Y Z G (pair s hs0 hs1 (fun _ => pair t ht0 ht1 (fun _ => x) fun _ => y)
      fun _ => z) =
        pair u hu0 hu1 (fun _ => x) fun _ => pair v hv0 hv1 (fun _ => y) fun _ => z := by
  let p : MilnorJoinPair (MilnorJoinPair X Y) Z :=
    pair s hs0 hs1 (fun _ => pair t ht0 ht1 (fun _ => x) fun _ => y) fun _ => z
  have hw : 1 - outerWeight p = u := by
    by_cases h : 0 < 1 - s
    · rw [outerWeight_of_pos (p := p) h]
      change 1 - (1 - s) * (1 - t) = u
      linarith
    · rw [outerWeight_of_not_pos (p := p) h]
      have h1 : s = 1 := le_antisymm hs1 (by linarith)
      rw [h1, sub_self, zero_mul] at hu
      linarith
  refine ext' hw (fun _ _ => rfl) fun h h' => ext' ?_ (fun _ _ => rfl) fun _ _ => rfl
  change s / (1 - outerWeight p) = v
  rw [hw, ← hv]
  exact mul_div_cancel_left₀ _ (ne_of_gt h')

end Assoc

section Comm

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The map `X * Y → Y * X` which exchanges the coordinates. -/
def swapFun (p : MilnorJoinPair X Y) : MilnorJoinPair Y X :=
  pair (1 - p.weight true) (sub_nonneg.mpr (p.weight_le_one _)) (sub_le_self _ (p.nonneg _))
    (fun h => p.snd (by rwa [sub_sub_cancel] at h)) p.fst

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem swapFun_swapFun (p : MilnorJoinPair X Y) : swapFun (swapFun p) = p :=
  ext' (sub_sub_cancel _ _) (fun _ _ => rfl) fun _ _ => rfl

theorem continuous_swapFun : Continuous (swapFun : MilnorJoinPair X Y → MilnorJoinPair Y X) := by
  refine continuous_pair (continuous_const.sub (IndexedMilnorJoin.continuous_weight true)) ?_
    continuous_fst
  let r : {z : MilnorJoinPair X Y // 0 < 1 - (1 - z.weight true)} →
      {z : MilnorJoinPair X Y // 0 < z.weight true} :=
    fun z => ⟨z.1, (sub_sub_cancel 1 (z.1.weight true)).subst (motive := (0 < ·)) z.2⟩
  have hr : Continuous r := continuous_subtype_val.subtype_mk _
  exact continuous_snd.comp hr

variable (X Y) in
/-- The join of two spaces is commutative: `X * Y ≅ Y * X`. -/
def commEquiv (G : Type*) [Group G] [MulAction G X] [MulAction G Y] :
    EquivariantHomeomorph G (MilnorJoinPair X Y) (MilnorJoinPair Y X) where
  toFun := swapFun
  invFun := swapFun
  left_inv := swapFun_swapFun
  right_inv := swapFun_swapFun
  continuous_toFun := continuous_swapFun
  continuous_invFun := continuous_swapFun
  map_smul' _ _ := ext' rfl (fun _ _ => rfl) fun _ _ => rfl

end Comm

end MilnorJoinPair

end TopComb
