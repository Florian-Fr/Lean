module

public import TopComb.TransformationGroups.UniversalTwisted
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.Topology.Homotopy.Equiv

/-!
# Finite stages of Borel constructions formed with Milnor's join

Let `EG` be Milnor's countable join of copies of a topological group `G`. For an invariant subset
`S` of `EG` and a `G`-space `X` we consider the orbit space `(S × X)/G`
(`JoinStages.Orbits S X`); for `S = EG` this is the Borel construction.

* `JoinStages.Reweighting S`: a rule that changes the coordinates of the points of `S` continuously
  and invariantly, without new nonzero coordinates; the labels are kept, and the linear
  interpolation of the coordinates is an equivariant homotopy (`JoinStages.Reweighting.line`);
* `JoinStages.stage G M`: the join of the first `M + 1` copies of `G`, a closed invariant subset of
  `EG`, which is compact if `G` is compact (`JoinStages.isCompact_stage`);
* `JoinStages.normal M`: the reweighting that divides the first `M + 1` coordinates by their sum;
* `JoinStages.inclOrbits`: the inclusions `(S × X)/G → (S' × X)/G`;
* `JoinStages.isEmbedding_onOrbits`: equivariant embeddings induce embeddings of orbit spaces.
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction
open scoped unitInterval

namespace TopComb.JoinStages

universe u

variable {G : Type u} [Group G] [TopologicalSpace G]

section Embedding

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] [MulAction G Y] [MulAction G Z]

omit [TopologicalSpace G] in
/-- An equivariant embedding induces an embedding of orbit spaces. -/
theorem isEmbedding_onOrbits [ContinuousConstSMul G Z] (i : C(Y, Z))
    (hi : ∀ (g : G) y, i (g • y) = g • i y) (he : IsEmbedding i) :
    IsEmbedding (MilnorJoin.onOrbits i hi) := by
  let q := Quotient.mk (orbitRel G Z)
  let q' := Quotient.mk (orbitRel G Y)
  have hq : IsOpenQuotientMap q := isOpenQuotientMap_quotientMk
  have hq' : Continuous q' := continuous_quotient_mk'
  refine ⟨⟨le_antisymm (continuous_iff_le_induced.mp (MilnorJoin.onOrbits i hi).continuous) ?_⟩, ?_⟩
  · intro U hU
    obtain ⟨O, hO, hOU⟩ := he.isOpen_iff.mp (hU.preimage hq')
    refine isOpen_induced_iff.mpr ⟨q '' O, hq.isOpenMap O hO, ?_⟩
    ext z
    induction z using Quotient.inductionOn with | _ y
    change q (i y) ∈ q '' O ↔ q' y ∈ U
    constructor
    · rintro ⟨x, hx, h⟩
      obtain ⟨g, hg⟩ := orbitRel_apply.mp (Quotient.exact h)
      have hm : g • y ∈ q' ⁻¹' U := by
        rw [← hOU]
        change i (g • y) ∈ O
        rw [hi]
        exact (show g • i y = x from hg) ▸ hx
      exact (show q' y = q' (g • y) from Quotient.sound ⟨g⁻¹, inv_smul_smul g y⟩) ▸ hm
    · intro hy
      have hm : y ∈ i ⁻¹' O := by
        rw [hOU]
        exact hy
      exact ⟨i y, hm, rfl⟩
  · intro x y h
    induction x using Quotient.inductionOn with | _ x
    induction y using Quotient.inductionOn with | _ y
    obtain ⟨g, hg⟩ := orbitRel_apply.mp (Quotient.exact h)
    exact Quotient.sound ⟨g, he.injective ((hi g y).trans hg)⟩

omit [TopologicalSpace G] in
theorem range_onOrbits (i : C(Y, Z)) (hi : ∀ (g : G) y, i (g • y) = g • i y) (z : Z) :
    Quotient.mk (orbitRel G Z) z ∈ range (MilnorJoin.onOrbits i hi) ↔ z ∈ range i := by
  constructor
  · rintro ⟨y, hy⟩
    induction y using Quotient.inductionOn with | _ y
    obtain ⟨g, hg⟩ := orbitRel_apply.mp (Quotient.exact hy)
    refine ⟨g⁻¹ • y, ?_⟩
    rw [hi, ← show g • z = i y from hg, inv_smul_smul]
  · rintro ⟨y, rfl⟩
    exact ⟨Quotient.mk _ y, rfl⟩

omit [TopologicalSpace G] in
/-- An equivariant open embedding induces an open embedding of orbit spaces. -/
theorem isOpenEmbedding_onOrbits [ContinuousConstSMul G Z] (i : C(Y, Z))
    (hi : ∀ (g : G) y, i (g • y) = g • i y) (he : IsOpenEmbedding i) :
    IsOpenEmbedding (MilnorJoin.onOrbits i hi) := by
  refine ⟨isEmbedding_onOrbits i hi he.isEmbedding, ?_⟩
  have hq : IsOpenQuotientMap (Quotient.mk (orbitRel G Z)) := isOpenQuotientMap_quotientMk
  rw [← hq.isQuotientMap.isOpen_preimage]
  have : Quotient.mk (orbitRel G Z) ⁻¹' range (MilnorJoin.onOrbits i hi) = range i :=
    Set.ext fun z => range_onOrbits i hi z
  rw [this]
  exact he.isOpen_range

end Embedding

/-! ### Reweightings -/

/-- **A reweighting** of an invariant subset `S` of `EG`: new coordinates for the points of `S`
that depend continuously and invariantly on the point and vanish where the old ones vanish. -/
structure Reweighting (S : SubMulAction G (MilnorJoin G)) where
  /-- The new coordinates. -/
  weight : S → ℕ → ℝ
  continuous_weight : ∀ n, Continuous fun x => weight x n
  nonneg : ∀ x n, 0 ≤ weight x n
  pos : ∀ x n, 0 < weight x n → 0 < x.1.weight n
  sum : ∀ x, HasSum (weight x) 1
  smul : ∀ (g : G) x n, weight (g • x) n = weight x n

namespace Reweighting

variable {S : SubMulAction G (MilnorJoin G)} (r : Reweighting S)

/-- The interpolated coordinates. -/
def interp (t : I) (x : S) (n : ℕ) : ℝ := (1 - t) * x.1.weight n + t * r.weight x n

theorem interp_nonneg (t : I) (x : S) (n : ℕ) : 0 ≤ r.interp t x n :=
  add_nonneg (mul_nonneg (sub_nonneg.2 t.2.2) (x.1.nonneg n)) (mul_nonneg t.2.1 (r.nonneg x n))

theorem pos_of_interp_pos {t : I} {x : S} {n : ℕ} (h : 0 < r.interp t x n) :
    0 < x.1.weight n := by
  by_contra h'
  have h₀ : x.1.weight n = 0 := le_antisymm (not_lt.1 h') (x.1.nonneg n)
  have h₁ : r.weight x n = 0 :=
    le_antisymm (not_lt.1 fun h => h' (r.pos x n h)) (r.nonneg x n)
  simp [interp, h₀, h₁] at h

/-- The point with the interpolated coordinates and the old labels. -/
def point (t : I) (x : S) : MilnorJoin G where
  weight := r.interp t x
  nonneg := r.interp_nonneg t x
  finite := x.1.finite.subset fun n hn =>
    (r.pos_of_interp_pos (lt_of_le_of_ne (r.interp_nonneg t x n) (Ne.symm hn))).ne'
  sum := by
    have := (x.1.sum.mul_left (1 - (t : ℝ))).add ((r.sum x).mul_left (t : ℝ))
    rw [show (1 - (t : ℝ)) * 1 + t * 1 = 1 by ring] at this
    exact this
  label n h := x.1.label n (r.pos_of_interp_pos h)

@[simp] theorem weight_point (t : I) (x : S) (n : ℕ) :
    (r.point t x).weight n = (1 - t) * x.1.weight n + t * r.weight x n := rfl

theorem label_point (t : I) (x : S) (n : ℕ) (h) :
    (r.point t x).label n h = x.1.label n (r.pos_of_interp_pos h) := rfl

theorem continuous_point : Continuous fun p : I × S => r.point p.1 p.2 := by
  refine MilnorJoin.continuous (fun n => ?_) fun n => ?_
  · have h₁ : Continuous fun p : I × S => p.2.1.weight n :=
      (MilnorJoin.continuous_weight n).comp (continuous_subtype_val.comp continuous_snd)
    have h₂ : Continuous fun p : I × S => r.weight p.2 n :=
      (r.continuous_weight n).comp continuous_snd
    have h₃ : Continuous fun p : I × S => (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub h₃).mul h₁).add (h₃.mul h₂)
  · exact (MilnorJoin.continuous_label n).comp (Continuous.subtype_mk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
      fun p => r.pos_of_interp_pos p.2)

theorem point_smul (t : I) (g : G) (x : S) : r.point t (g • x) = g • r.point t x :=
  MilnorJoin.ext (fun n => by simp [r.smul]) fun _ _ _ => rfl

@[simp] theorem point_zero (x : S) : r.point 0 x = x :=
  MilnorJoin.ext (fun n => by simp) fun _ _ _ => rfl

theorem weight_point_one (x : S) (n : ℕ) : (r.point 1 x).weight n = r.weight x n := by simp

theorem point_eq_self (t : I) {x : S} (h : ∀ n, r.weight x n = x.1.weight n) :
    r.point t x = x :=
  MilnorJoin.ext (fun n => by rw [weight_point, h]; ring) fun _ _ _ => rfl

end Reweighting

/-! ### Orbit spaces -/

/-- The orbit space `(S × X)/G` for an invariant subset `S` of `EG`. -/
abbrev Orbits (S : SubMulAction G (MilnorJoin G)) (X : Type*) [MulAction G X] : Type _ :=
  orbitRel.Quotient G (S × X)

section Orbits

variable {S S' S'' : SubMulAction G (MilnorJoin G)} (X : Type*) [TopologicalSpace X] [MulAction G X]

/-- The inclusion `(S × X)/G → (S' × X)/G` for `S ⊆ S'`. -/
def inclOrbits (h : S ≤ S') : C(Orbits S X, Orbits S' X) :=
  MilnorJoin.onOrbits
    ⟨fun p : S × X => ((⟨p.1.1, h p.1.2⟩ : S'), p.2),
      ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd⟩
    fun _ _ => rfl

@[simp] theorem inclOrbits_mk (h : S ≤ S') (p : S × X) :
    inclOrbits X h (Quotient.mk _ p) = Quotient.mk _ (⟨p.1.1, h p.1.2⟩, p.2) := rfl

theorem inclOrbits_comp (h : S ≤ S') (h' : S' ≤ S'') :
    (inclOrbits X h').comp (inclOrbits X h) = inclOrbits X (h.trans h') :=
  ContinuousMap.ext fun z => Quotient.inductionOn z fun _ => rfl

theorem mk_mem_range_inclOrbits (h : S ≤ S') (p : S' × X) :
    Quotient.mk _ p ∈ range (inclOrbits X h) ↔ p.1.1 ∈ S := by
  rw [inclOrbits, range_onOrbits]
  constructor
  · rintro ⟨q, rfl⟩
    exact q.1.2
  · exact fun hp => ⟨(⟨p.1.1, hp⟩, p.2), rfl⟩

variable [IsTopologicalGroup G] [ContinuousConstSMul G X]

theorem isOpenEmbedding_inclOrbits (h : S ≤ S')
    (ho : IsOpen {x : S' | x.1 ∈ S}) : IsOpenEmbedding (inclOrbits X h) := by
  refine isOpenEmbedding_onOrbits _ _ ?_
  have h₁ : IsOpenEmbedding fun x : S => (⟨x.1, h x.2⟩ : S') := by
    refine ⟨IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val
      IsEmbedding.subtypeVal, ?_⟩
    have hr : range (fun x : S => (⟨x.1, h x.2⟩ : S')) = {x : S' | x.1 ∈ S} := Set.ext fun x =>
      ⟨by rintro ⟨y, rfl⟩; exact y.2, fun hx => ⟨⟨x.1, hx⟩, rfl⟩⟩
    rwa [hr]
  exact h₁.prodMap .id

/-- The map of orbit spaces that is induced by a reweighting. -/
def deform (r : Reweighting S') (h : ∀ x, r.point 1 x ∈ S) : C(Orbits S' X, Orbits S X) :=
  MilnorJoin.onOrbits
    ⟨fun p : S' × X => ((⟨r.point 1 p.1, h p.1⟩ : S), p.2),
      ((r.continuous_point.comp (continuous_const.prodMk continuous_fst)).subtype_mk _).prodMk
        continuous_snd⟩
    fun g p => Prod.ext (Subtype.ext (r.point_smul 1 g p.1)) rfl

/-- A reweighting of `S'` that keeps `S'` during the interpolation, ends in `S` and is the identity
on `S` gives a deformation retraction of `(S' × X)/G` onto `(S × X)/G`. -/
theorem inclOrbits_comp_deform (h : S ≤ S') (r : Reweighting S') (h₁ : ∀ x, r.point 1 x ∈ S)
    (hS' : ∀ t x, r.point t x ∈ S') :
    ((inclOrbits X h).comp (deform X r h₁)).Homotopic (.id _) := by
  let F₁ : C(S' × X, S' × X) := ⟨fun p => ((⟨r.point 1 p.1, hS' 1 p.1⟩ : S'), p.2),
    ((r.continuous_point.comp (continuous_const.prodMk continuous_fst)).subtype_mk _).prodMk
      continuous_snd⟩
  refine ContinuousMap.Homotopic.symm (MilnorJoin.homotopy_onOrbits (F₀ := .id _) (F₁ := F₁)
    (fun _ => rfl) (fun _ => rfl) ⟨⟨⟨⟨fun p : I × (S' × X) =>
      ((⟨r.point p.1 p.2.1, hS' p.1 p.2.1⟩ : S'), p.2.2), ?_⟩, fun p => ?_, fun p => rfl⟩, ?_⟩⟩)
  · exact ((r.continuous_point.comp (continuous_fst.prodMk
      (continuous_fst.comp continuous_snd))).subtype_mk _).prodMk
        (continuous_snd.comp continuous_snd)
  · exact Prod.ext (Subtype.ext (r.point_zero p.1)) rfl
  · exact fun t g p => Prod.ext (Subtype.ext (r.point_smul t g p.1)) rfl

omit [IsTopologicalGroup G] [ContinuousConstSMul G X] in
theorem deform_comp_inclOrbits (h : S ≤ S') (r : Reweighting S') (h₁ : ∀ x, r.point 1 x ∈ S)
    (hS : ∀ x : S, ∀ n, r.weight ⟨x.1, h x.2⟩ n = x.1.weight n) :
    (deform X r h₁).comp (inclOrbits X h) = .id _ := by
  refine ContinuousMap.ext fun z => Quotient.inductionOn z fun p => ?_
  exact congrArg (Quotient.mk _) (Prod.ext (Subtype.ext (r.point_eq_self 1 (hS p.1))) rfl)

end Orbits

/-! ### The stages -/

/-- The sum of the coordinates with the numbers `0, …, M`. -/
def partialSum (M : ℕ) (x : MilnorJoin G) : ℝ := ∑ n ∈ Finset.range (M + 1), x.weight n

omit [Group G] in
theorem continuous_partialSum (M : ℕ) : Continuous (partialSum (G := G) M) :=
  continuous_finsetSum _ fun n _ => MilnorJoin.continuous_weight n

omit [TopologicalSpace G] in
@[simp] theorem partialSum_smul (M : ℕ) (g : G) (x : MilnorJoin G) :
    partialSum M (g • x) = partialSum M x := rfl

omit [Group G] [TopologicalSpace G] in
theorem partialSum_mono {M M' : ℕ} (h : M ≤ M') (x : MilnorJoin G) :
    partialSum M x ≤ partialSum M' x :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ h))
    fun n _ _ => x.nonneg n

omit [Group G] [TopologicalSpace G] in
theorem exists_partialSum_eq_one (x : MilnorJoin G) : ∃ M, partialSum M x = 1 := by
  obtain ⟨M, hM⟩ := x.finite.bddAbove
  refine ⟨M, (hasSum_sum_of_ne_finset_zero fun n hn => ?_).unique x.sum⟩
  by_contra h
  exact hn (Finset.mem_range.2 (Nat.lt_succ_of_le (hM h)))

variable (G) in
/-- **The `M`-th stage** of `EG`: the points whose coordinates with number `n > M` vanish, i.e. the
join of `M + 1` copies of `G`. -/
def stage (M : ℕ) : SubMulAction G (MilnorJoin G) where
  carrier := {x | ∀ n, M < n → x.weight n = 0}
  smul_mem' _ _ hx := hx

omit [TopologicalSpace G] in
theorem mem_stage {M : ℕ} {x : MilnorJoin G} : x ∈ stage G M ↔ ∀ n, M < n → x.weight n = 0 :=
  Iff.rfl

omit [TopologicalSpace G] in
theorem stage_mono {M M' : ℕ} (h : M ≤ M') : stage G M ≤ stage G M' :=
  fun _ hx n hn => hx n (h.trans_lt hn)

omit [TopologicalSpace G] in
theorem partialSum_eq_one {M : ℕ} {x : MilnorJoin G} (hx : x ∈ stage G M) : partialSum M x = 1 :=
  (hasSum_sum_of_ne_finset_zero fun n hn =>
    hx n (not_le.1 fun h => hn (Finset.mem_range.2 (Nat.lt_succ_of_le h)))).unique x.sum

/-- The reweighting of a set on which the first `M + 1` coordinates do not all vanish: these
coordinates are divided by their sum, the other ones become zero. -/
def normal (M : ℕ) (S : SubMulAction G (MilnorJoin G)) (hS : ∀ x ∈ S, 0 < partialSum M x) :
    Reweighting S where
  weight x n := if n ≤ M then x.1.weight n / partialSum M x.1 else 0
  continuous_weight n := by
    split_ifs
    · exact ((MilnorJoin.continuous_weight n).comp continuous_subtype_val).div
        ((continuous_partialSum M).comp continuous_subtype_val) fun x => (hS x x.2).ne'
    · exact continuous_const
  nonneg x n := by
    split_ifs
    · exact div_nonneg (x.1.nonneg n) (hS x x.2).le
    · exact le_rfl
  pos x n h := by
    split_ifs at h
    · exact (div_pos_iff_of_pos_right (hS x x.2)).1 h
    · exact absurd h (lt_irrefl _)
  sum x := by
    have h : HasSum (fun n => if n ≤ M then x.1.weight n / partialSum M x.1 else 0)
        (∑ n ∈ Finset.range (M + 1),
          if n ≤ M then x.1.weight n / partialSum M x.1 else 0) :=
      hasSum_sum_of_ne_finset_zero fun n hn =>
        ite_eq_right fun h => hn (Finset.mem_range.2 (Nat.lt_succ_of_le h))
    convert h
    rw [Finset.sum_congr rfl fun n hn => ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.1 hn)),
      ← Finset.sum_div]
    exact (div_self (hS x x.2).ne').symm
  smul _ _ _ := rfl

theorem normal_point_one_mem (M : ℕ) (S : SubMulAction G (MilnorJoin G))
    (hS : ∀ x ∈ S, 0 < partialSum M x) (x : S) : (normal M S hS).point 1 x ∈ stage G M :=
  fun n hn => by
    rw [Reweighting.weight_point_one]
    exact ite_eq_right hn.not_ge

theorem normal_weight_of_mem (M : ℕ) (S : SubMulAction G (MilnorJoin G))
    (hS : ∀ x ∈ S, 0 < partialSum M x) (x : S) (hx : x.1 ∈ stage G M) (n : ℕ) :
    (normal M S hS).weight x n = x.1.weight n := by
  change (if n ≤ M then x.1.weight n / partialSum M x.1 else 0) = _
  split_ifs with h
  · rw [partialSum_eq_one hx, div_one]
  · exact (hx n (not_le.1 h)).symm

/-- The coordinates with number `n > M` do not increase under the normalisation. -/
theorem normal_point_weight_le (M : ℕ) (S : SubMulAction G (MilnorJoin G))
    (hS : ∀ x ∈ S, 0 < partialSum M x) (t : I) (x : S) {n : ℕ} (hn : M < n) :
    ((normal M S hS).point t x).weight n ≤ x.1.weight n := by
  have h : (normal M S hS).weight x n = 0 := ite_eq_right hn.not_ge
  rw [Reweighting.weight_point, h, mul_zero, add_zero]
  exact mul_le_of_le_one_left (x.1.nonneg n) (by linarith [t.2.1])

/-- The sum of the first coordinates does not decrease under the normalisation. -/
theorem le_partialSum_normal (M : ℕ) (S : SubMulAction G (MilnorJoin G))
    (hS : ∀ x ∈ S, 0 < partialSum M x) (t : I) (x : S) :
    partialSum M x.1 ≤ partialSum M ((normal M S hS).point t x) := by
  have h₁ : ∑ n ∈ Finset.range (M + 1), (normal M S hS).weight x n = 1 :=
    (hasSum_sum_of_ne_finset_zero fun n hn =>
      ite_eq_right fun h => hn (Finset.mem_range.2 (Nat.lt_succ_of_le h))).unique
      ((normal M S hS).sum x)
  have h₂ : partialSum M ((normal M S hS).point t x) = (1 - t) * partialSum M x.1 + t := by
    simp only [partialSum, Reweighting.weight_point, Finset.sum_add_distrib, ← Finset.mul_sum, h₁,
      mul_one]
  have h₃ : partialSum M x.1 ≤ 1 := by
    obtain ⟨N, hN⟩ := exists_partialSum_eq_one x.1
    rcases le_total M N with h | h
    · exact (partialSum_mono h _).trans hN.le
    · refine le_of_le_of_eq (sum_le_hasSum _ (fun n _ => x.1.nonneg n) x.1.sum) rfl
  rw [h₂]
  nlinarith [t.2.1, t.2.2]

/-- **The stages are compact** if `G` is compact. -/
theorem isCompact_stage [CompactSpace G] (M : ℕ) :
    IsCompact (stage G M : Set (MilnorJoin G)) := by
  classical
  let Δ : Set (Fin (M + 1) → ℝ) := (univ.pi fun _ => Icc 0 1) ∩ {t | ∑ i, t i = 1}
  have hΔ : IsCompact Δ := (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
    (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  let w (p : Δ × (Fin (M + 1) → G)) (n : ℕ) : ℝ :=
    if h : n < M + 1 then p.1.1 ⟨n, h⟩ else 0
  have hw (p) : HasSum (w p) 1 := by
    have h : HasSum (w p) (∑ n ∈ Finset.range (M + 1), w p n) :=
      hasSum_sum_of_ne_finset_zero fun n hn => dite_eq_right fun h => hn (Finset.mem_range.2 h)
    convert h
    rw [Finset.sum_range, ← p.1.2.2]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (dite_eq_left (c := (i : ℕ) < M + 1) (t := fun h => p.1.1 ⟨i, h⟩) i.2).symm
  have hlt {p} {n : ℕ} (h : 0 < w p n) : n < M + 1 := by
    by_contra hn
    have h₀ : w p n = 0 := dite_eq_right hn
    exact absurd h h₀.not_gt
  let f (p : Δ × (Fin (M + 1) → G)) : MilnorJoin G :=
    { weight := w p
      nonneg := fun n => by
        dsimp only [w]
        split_ifs with h
        exacts [(p.1.2.1 _ (mem_univ _)).1, le_rfl]
      finite := (Finset.range (M + 1)).finite_toSet.subset fun n hn => by
        by_contra h
        exact hn (dite_eq_right fun h' => h (by simpa using h'))
      sum := hw p
      label := fun n h => p.2 ⟨n, hlt h⟩ }
  have hf : Continuous f := by
    refine MilnorJoin.continuous (fun n => ?_) fun n => ?_
    · change Continuous fun p => w p n
      by_cases h : n < M + 1
      · simp only [w, h, dite_true]
        exact (continuous_apply _).comp (continuous_subtype_val.comp continuous_fst)
      · simp only [w, h, dite_false]
        exact continuous_const
    · by_cases h : n < M + 1
      · exact (continuous_apply (⟨n, h⟩ : Fin (M + 1))).comp
          (continuous_snd.comp continuous_subtype_val)
      · have : IsEmpty {p // 0 < (f p).weight n} := ⟨fun p => h (hlt p.2)⟩
        exact continuous_of_const fun p => isEmptyElim p
  have hr : (stage G M : Set (MilnorJoin G)) = range f := by
    ext x
    constructor
    · intro hx
      refine ⟨(⟨fun i => x.weight i,
        fun i _ => ⟨x.nonneg i, le_hasSum x.sum i fun _ _ => x.nonneg _⟩, ?_⟩,
        fun i => if h : 0 < x.weight i then x.label i h else 1), ?_⟩
      · change ∑ i : Fin (M + 1), x.weight i = 1
        rw [← partialSum_eq_one hx, partialSum, Finset.sum_range]
      · refine MilnorJoin.ext (fun n => ?_) fun n h h' => dite_eq_left h'
        change (if _ : n < M + 1 then x.weight n else 0) = x.weight n
        split_ifs with h
        · rfl
        · exact (hx n (by omega)).symm
    · rintro ⟨p, rfl⟩ n hn
      exact dite_eq_right (by omega)
  have : CompactSpace Δ := isCompact_iff_compactSpace.1 hΔ
  rw [hr]
  exact isCompact_range hf

end TopComb.JoinStages
