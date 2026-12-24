module

public import TopComb.Mackey.OrdinaryTheory.ExcisiveClass
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Representation spheres in excisive classes

Let `𝒬` be a class of pairs of `G`-spaces closed under homotopy equivalence, excision and exact
sequences (`TopComb.ExcisiveClass`) and under retracts, which contains the discrete `G`-spaces, for
a finite group `G`. Then `V ∖ 0` belongs to `𝒬` for every finite-dimensional real representation
`V` of `G` (`ExcisiveClass.punctured`). No equivariant triangulation of `V` is used: the unit
sphere of an invariant norm is a retract of a finite union of invariant open sets, each of which is
a disjoint union of convex open sets permuted by `G`; such sets are closed under finite
intersections, and each is equivariantly homotopy equivalent to the discrete `G`-set of its pieces.

* `IsConvexSlice U`: the invariant sets `U` which are disjoint unions of convex open sets permuted
  by the group, `IsConvexSlice.inter`, `ExcisiveClass.convexSlice`;
* `averageNorm`: the invariant norm `Σ_g ‖g v‖`, `exists_convexSlice`;
* `ExcisiveClass.biUnion_convexSlice`, `ExcisiveClass.punctured`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set MulAction

open scoped Pointwise

namespace TopComb

universe u

variable {G : Type u} [Group G] {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V]

variable (G) in
/-- A subset of a representation is a **convex slice** if it is a union of pairwise disjoint
nonempty convex open sets which are permuted by the group. -/
def IsConvexSlice (U : Set V) : Prop :=
  ∃ (I : Type u) (_ : MulAction G I) (W : I → Set V), (∀ i, IsOpen (W i)) ∧ (∀ i, Convex ℝ (W i)) ∧
    (∀ i, (W i).Nonempty) ∧ (∀ i j x, x ∈ W i → x ∈ W j → i = j) ∧
    (∀ (g : G) i x, x ∈ W i → g • x ∈ W (g • i)) ∧ U = ⋃ i, W i

namespace IsConvexSlice

variable {U U' : Set V}

omit [SMulCommClass G ℝ V] in
theorem isOpen (h : IsConvexSlice G U) : IsOpen U := by
  obtain ⟨I, _, W, ho, -, -, -, -, rfl⟩ := h
  exact isOpen_iUnion ho

omit [SMulCommClass G ℝ V] in
theorem smul_mem (h : IsConvexSlice G U) (g : G) (x : V) (hx : x ∈ U) : g • x ∈ U := by
  obtain ⟨I, _, W, -, -, -, -, hg, rfl⟩ := h
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  exact mem_iUnion.2 ⟨g • i, hg g i x hi⟩

omit [SMulCommClass G ℝ V] in
/-- Convex slices are closed under intersections. -/
theorem inter (h : IsConvexSlice G U) (h' : IsConvexSlice G U') : IsConvexSlice G (U ∩ U') := by
  obtain ⟨I, _, W, ho, hc, -, hd, hg, rfl⟩ := h
  obtain ⟨J, _, W', ho', hc', -, hd', hg', rfl⟩ := h'
  let K : Type u := {p : I × J // (W p.1 ∩ W' p.2).Nonempty}
  let act : MulAction G K :=
    { smul := fun g p => ⟨(g • p.1.1, g • p.1.2), by
        obtain ⟨x, h1, h2⟩ := p.2
        exact ⟨g • x, hg g _ x h1, hg' g _ x h2⟩⟩
      one_smul := fun p => Subtype.ext (Prod.ext (one_smul G p.1.1) (one_smul G p.1.2))
      mul_smul := fun g k p => Subtype.ext (Prod.ext (mul_smul g k p.1.1) (mul_smul g k p.1.2)) }
  refine ⟨K, act, fun p => W p.1.1 ∩ W' p.1.2, fun p => (ho _).inter (ho' _),
    fun p => (hc _).inter (hc' _), fun p => p.2, fun p q x hp hq => ?_, fun g p x hx => ?_, ?_⟩
  · exact Subtype.ext (Prod.ext (hd _ _ x hp.1 hq.1) (hd' _ _ x hp.2 hq.2))
  · exact ⟨hg g _ x hx.1, hg' g _ x hx.2⟩
  · ext x
    simp only [mem_inter_iff, mem_iUnion]
    constructor
    · rintro ⟨⟨i, hi⟩, j, hj⟩
      exact ⟨⟨(i, j), x, hi, hj⟩, hi, hj⟩
    · rintro ⟨p, h1, h2⟩
      exact ⟨⟨_, h1⟩, _, h2⟩

end IsConvexSlice

/-- For a finite group, convex sets permuted by the group contain points permuted by the group. -/
theorem exists_equivariant_points [Finite G] {I : Type u} [MulAction G I] {W : I → Set V}
    (hc : ∀ i, Convex ℝ (W i)) (hne : ∀ i, (W i).Nonempty)
    (hg : ∀ (g : G) i x, x ∈ W i → g • x ∈ W (g • i)) :
    ∃ a : I → V, (∀ i, a i ∈ W i) ∧ ∀ (g : G) i, a (g • i) = g • a i := by
  have := Fintype.ofFinite G
  choose b hb using hne
  have hG : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  refine ⟨fun i => ∑ g : G, (Fintype.card G : ℝ)⁻¹ • g⁻¹ • b (g • i), fun i => ?_, fun h i => ?_⟩
  · refine (hc i).sum_mem (fun _ _ => (inv_pos.2 hG).le) ?_ fun g _ => ?_
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hG.ne']
    · have := hg g⁻¹ (g • i) _ (hb (g • i))
      rwa [inv_smul_smul] at this
  · rw [Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => ?_
    rw [Equiv.coe_mulRight, smul_comm h, smul_smul h, mul_inv_rev, mul_inv_cancel_left, smul_smul]

section Norm

variable [Fintype G]

variable (G) in
/-- The invariant norm `v ↦ Σ_g ‖g v‖` of a representation of a finite group. -/
def averageNorm (v : V) : ℝ :=
  ∑ g : G, ‖g • v‖

omit [NormedSpace ℝ V] [SMulCommClass G ℝ V] in
theorem averageNorm_smul (g : G) (v : V) : averageNorm G (g • v) = averageNorm G v :=
  Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h => by rw [Equiv.coe_mulRight, mul_smul]

omit [NormedSpace ℝ V] [SMulCommClass G ℝ V] in
theorem norm_le_averageNorm (v : V) : ‖v‖ ≤ averageNorm G v := by
  refine le_trans (le_of_eq (congrArg norm (one_smul G v).symm)) ?_
  exact Finset.single_le_sum (f := fun g : G => ‖g • v‖) (fun g _ => norm_nonneg _)
    (Finset.mem_univ 1)

omit [NormedSpace ℝ V] [SMulCommClass G ℝ V] in
theorem averageNorm_add_le (v w : V) :
    averageNorm G (v + w) ≤ averageNorm G v + averageNorm G w := by
  rw [averageNorm, averageNorm, averageNorm, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun g _ => by rw [smul_add]; exact norm_add_le _ _

theorem averageNorm_real_smul (r : ℝ) (v : V) :
    averageNorm G (r • v) = |r| * averageNorm G v := by
  rw [averageNorm, averageNorm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun g _ => by rw [smul_comm g r, norm_smul, Real.norm_eq_abs]

omit [NormedSpace ℝ V] [SMulCommClass G ℝ V] in
theorem averageNorm_pos {v : V} (hv : v ≠ 0) : 0 < averageNorm G v :=
  (norm_pos_iff.2 hv).trans_le (norm_le_averageNorm v)

omit [NormedSpace ℝ V] [SMulCommClass G ℝ V] in
theorem continuous_averageNorm [ContinuousConstSMul G V] :
    Continuous (averageNorm G : V → ℝ) :=
  continuous_finsetSum _ fun g _ => (continuous_const_smul g).norm

/-- The open balls of the invariant norm are convex. -/
theorem convex_averageNorm_ball (x : V) (ε : ℝ) :
    Convex ℝ {v : V | averageNorm G (v - x) < ε} := by
  intro v hv w hw a b ha hb hab
  change averageNorm G _ < ε
  have h1 : a • v + b • w - x = a • (v - x) + b • (w - x) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
  rw [h1]
  refine (averageNorm_add_le _ _).trans_lt ?_
  rw [averageNorm_real_smul, averageNorm_real_smul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hv : averageNorm G (v - x) < ε := hv
  have hw : averageNorm G (w - x) < ε := hw
  rcases ha.eq_or_lt with rfl | ha'
  · rw [zero_add] at hab
    subst hab
    simpa using hw
  · calc a * averageNorm G (v - x) + b * averageNorm G (w - x)
        < a * ε + b * ε := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hv ha')
          (mul_le_mul_of_nonneg_left hw.le hb)
      _ = ε := by rw [← add_mul, hab, one_mul]

/-- **Every point of an invariant open set of a representation has a convex slice as neighbourhood
in this set.** -/
theorem exists_convexSlice [ContinuousConstSMul G V] {O : Set V} (hO : IsOpen O)
    (hOG : ∀ (g : G), ∀ x ∈ O, g • x ∈ O) {v : V} (hv : v ∈ O) :
    ∃ U, IsConvexSlice G U ∧ v ∈ U ∧ U ⊆ O := by
  classical
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO v hv
  -- a radius for which the balls about the points of the orbit are disjoint
  obtain ⟨δ, hδ, hδv⟩ : ∃ δ > 0, ∀ g : G, g • v ≠ v → δ ≤ averageNorm G (g • v - v) := by
    let s : Finset ℝ := insert 1 ((Finset.univ.filter fun g : G => g • v ≠ v).image
      fun g => averageNorm G (g • v - v))
    have hs : s.Nonempty := Finset.insert_nonempty _ _
    refine ⟨s.min' hs, (Finset.lt_min'_iff _ _).2 fun y hy => ?_, fun g hg => ?_⟩
    · rcases Finset.mem_insert.1 hy with rfl | hy
      · exact one_pos
      · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hy
        exact averageNorm_pos (sub_ne_zero.2 (Finset.mem_filter.1 hg).2)
    · exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.2
        ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ _, hg⟩, rfl⟩))
  let r := min ε (δ / 2)
  have hr : 0 < r := lt_min hε (half_pos hδ)
  let W (x : orbit G v) : Set V := {w | averageNorm G (w - x.1) < r}
  have hsub (g : G) (x y : V) : averageNorm G (g • x - g • y) = averageNorm G (x - y) := by
    rw [← smul_sub, averageNorm_smul]
  have hneg (x y : V) : averageNorm G (x - y) = averageNorm G (y - x) := by
    simp only [averageNorm, smul_sub, norm_sub_rev]
  have hself (x : V) : averageNorm G (x - x) = 0 := by simp [averageNorm]
  refine ⟨⋃ x, W x, ⟨orbit G v, inferInstance, W, fun x => ?_, fun x => ?_, fun x => ?_,
    ?_, ?_, rfl⟩,
    ?_, ?_⟩
  · exact isOpen_lt (continuous_averageNorm.comp (continuous_id.sub continuous_const))
      continuous_const
  · exact convex_averageNorm_ball x.1 r
  · exact ⟨x.1, (hself x.1).trans_lt hr⟩
  · rintro ⟨_, g, rfl⟩ ⟨_, h, rfl⟩ x hx hy
    refine Subtype.ext ?_
    by_contra hne
    have hx : averageNorm G (x - g • v) < r := hx
    have hy : averageNorm G (x - h • v) < r := hy
    have h1 : (h⁻¹ * g) • v ≠ v := fun e => hne (by
      change g • v = h • v
      rw [mul_smul, inv_smul_eq_iff] at e
      exact e)
    have h2 := hδv _ h1
    have h3 : averageNorm G ((h⁻¹ * g) • v - v) = averageNorm G (g • v - h • v) := by
      rw [← hsub h, mul_smul, smul_inv_smul]
    have h4 : g • v - h • v = (g • v - x) + (x - h • v) := by abel
    have h5 := averageNorm_add_le (G := G) (g • v - x) (x - h • v)
    rw [← h4, hneg (g • v) x] at h5
    have h6 : r ≤ δ / 2 := min_le_right _ _
    linarith
  · intro g x w hw
    exact (hsub g w x.1).trans_lt hw
  · exact mem_iUnion.2 ⟨⟨v, mem_orbit_self v⟩, (hself v).trans_lt hr⟩
  · rintro w hw
    obtain ⟨⟨_, g, rfl⟩, hw⟩ := mem_iUnion.1 hw
    have hw : averageNorm G (w - g • v) < r := hw
    have h1 : g⁻¹ • w ∈ O := hεO (by
      rw [Metric.mem_ball, dist_eq_norm]
      refine (norm_le_averageNorm (G := G) _).trans_lt ?_
      rw [← hsub g, smul_inv_smul]
      exact hw.trans_le (min_le_left _ _))
    simpa using hOG g _ h1

end Norm

namespace ExcisiveClass

open GSpacePair

variable [Finite G] [ContinuousConstSMul G V] {𝒬 : GSpacePair G → Prop} (h𝒬 : ExcisiveClass 𝒬)
  (hd : ∀ P : GSpacePair G, DiscreteTopology P.carrier → P.sub = ∅ → 𝒬 P)

include h𝒬 hd

/-- Convex slices belong to excisive classes which contain the discrete `G`-spaces: a convex slice
is equivariantly homotopy equivalent to the set of its pieces. -/
theorem convexSlice {U : Set V} (hU : IsConvexSlice G U) :
    𝒬 (ofSets U ∅ hU.smul_mem fun _ _ hx => hx.elim) := by
  obtain ⟨I, _, W, ho, hc, hne, hdis, hg, rfl⟩ := id hU
  obtain ⟨a, ha, hag⟩ := exists_equivariant_points hc hne hg
  let _ : TopologicalSpace I := ⊥
  have hdI : DiscreteTopology I := ⟨rfl⟩
  have _ : ContinuousConstSMul G I := ⟨fun _ => continuous_of_discreteTopology⟩
  let P : GSpacePair G := { carrier := I, sub := ∅, smul_mem := fun _ _ hx => hx.elim }
  let Q := ofSets (⋃ i, W i) ∅ hU.smul_mem fun _ _ hx => hx.elim
  choose i hi using fun x : ↥(⋃ i, W i) => mem_iUnion.1 x.2
  have hic : Continuous i := by
    refine continuous_discrete_rng.2 fun j => ?_
    convert (ho j).preimage (continuous_subtype_val (p := (· ∈ ⋃ i, W i)))
    ext x
    exact ⟨fun h => h ▸ hi x, fun h => hdis _ _ _ (hi x) h⟩
  let h : P ⟶ Q := ⟨⟨fun j => ⟨a j, mem_iUnion.2 ⟨j, ha j⟩⟩, continuous_of_discreteTopology⟩,
    fun g j => Subtype.ext (hag g j), fun hx => hx.elim⟩
  have hig (g : G) (x : Q.carrier) : i (g • x) = g • i x :=
    hdis _ _ _ (hi (g • x)) (hg g _ _ (hi x))
  let f : Q ⟶ P := ⟨⟨i, hic⟩, hig, fun hx => hx.elim⟩
  refine h𝒬.homotopy h f (.of_eq (hom_ext fun j => hdis _ _ _ (hi _) (ha j)))
    (GHomotopic.symm ?_) (hd P hdI rfl)
  have hmem (t : unitInterval) (x : Q.carrier) :
      (1 - (t : ℝ)) • x.1 + (t : ℝ) • a (i x) ∈ W (i x) :=
    hc _ (hi x) (ha _) (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _)
  refine ⟨⟨⟨fun p => ⟨(1 - (p.2 : ℝ)) • p.1.1 + (p.2 : ℝ) • a (i p.1),
      mem_iUnion.2 ⟨_, hmem p.2 p.1⟩⟩, ?_⟩, fun g p => ?_, fun hx => hx.elim⟩, ?_, ?_⟩
  · refine continuous_induced_rng.2 ?_
    have h1 : Continuous fun p : Q.carrier × unitInterval => (p.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    have h2 : Continuous fun p : Q.carrier × unitInterval => (p.1.1 : V) :=
      continuous_subtype_val.comp continuous_fst
    have h3 : Continuous fun p : Q.carrier × unitInterval => a (i p.1) :=
      (continuous_of_discreteTopology (f := a)).comp (hic.comp continuous_fst)
    exact ((continuous_const.sub h1).smul h2).add (h1.smul h3)
  · refine Subtype.ext ?_
    change (1 - (p.2 : ℝ)) • g • p.1.1 + (p.2 : ℝ) • a (i (g • p.1)) =
      g • ((1 - (p.2 : ℝ)) • p.1.1 + (p.2 : ℝ) • a (i p.1))
    rw [hig, hag, smul_add, smul_comm g, smul_comm g]
  · refine hom_ext fun x => Subtype.ext ?_
    change (1 - (0 : ℝ)) • x.1 + (0 : ℝ) • a (i x) = x.1
    rw [sub_zero, one_smul, zero_smul, add_zero]
  · refine hom_ext fun x => Subtype.ext ?_
    change (1 - (1 : ℝ)) • x.1 + (1 : ℝ) • a (i x) = a (i x)
    rw [sub_self, one_smul, zero_smul, zero_add]

/-- Finite unions of convex slices belong to excisive classes which contain the discrete
`G`-spaces. -/
theorem biUnion_convexSlice {ι : Type*} (s : Finset ι) (U : ι → Set V)
    (hU : ∀ i, IsConvexSlice G (U i)) (hs : ∀ (g : G), ∀ x ∈ ⋃ i ∈ s, U i, g • x ∈ ⋃ i ∈ s, U i) :
    𝒬 (ofSets (⋃ i ∈ s, U i) ∅ hs fun _ _ hx => hx.elim) := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty => exact h𝒬.of_subset fun x hx => by simp at hx
  | insert j s _ ih =>
    have hinv (U' : ι → Set V) (hU' : ∀ i, IsConvexSlice G (U' i)) (g : G) (x : V)
        (hx : x ∈ ⋃ i ∈ s, U' i) : g • x ∈ ⋃ i ∈ s, U' i := by
      obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 hx
      exact mem_iUnion₂.2 ⟨i, hi, (hU' i).smul_mem g x hx⟩
    have h1 : ⋃ i ∈ insert j s, U i = U j ∪ ⋃ i ∈ s, U i := Finset.set_biUnion_insert _ _ _
    have h2 : U j ∩ ⋃ i ∈ s, U i = ⋃ i ∈ s, U j ∩ U i := inter_iUnion₂ _ _
    have h3 := ih (fun i => U j ∩ U i) (fun i => (hU j).inter (hU i))
      (hinv _ fun i => (hU j).inter (hU i))
    have key := h𝒬.union (U := U j) (V := ⋃ i ∈ s, U i) (hU := (hU j).smul_mem) (hV := hinv U hU)
      (hUV := by rwa [h1] at hs) (hI := by rw [h2]; exact hinv _ fun i => (hU j).inter (hU i))
      (hU j).isOpen (isOpen_biUnion fun i _ => (hU i).isOpen) (h𝒬.convexSlice hd (hU j))
      (ih U hU (hinv U hU)) (by simpa only [h2] using h3)
    simpa only [h1] using key

/-- **Representation spheres in excisive classes**: `V ∖ 0` belongs to every excisive class which
contains the discrete `G`-spaces and is closed under retracts. -/
theorem punctured [FiniteDimensional ℝ V]
    (hr : ∀ {P Q : GSpacePair G} (i : P ⟶ Q) (r : Q ⟶ P), i ≫ r = 𝟙 P → 𝒬 Q → 𝒬 P)
    (h0 : ∀ (g : G), ∀ x ∈ ({0}ᶜ : Set V), g • x ∈ ({0}ᶜ : Set V)) :
    𝒬 (ofSets ({0}ᶜ : Set V) ∅ h0 fun _ _ hx => hx.elim) := by
  have := Fintype.ofFinite G
  -- the unit sphere of the invariant norm
  let S : Set V := {v | averageNorm G v = 1}
  have hSG (g : G) (x : V) (hx : x ∈ S) : g • x ∈ S := (averageNorm_smul g x).trans hx
  have hS0 : S ⊆ {0}ᶜ := fun x hx h => by
    have hx : averageNorm G x = 1 := hx
    rw [mem_singleton_iff.1 h] at hx
    simp [averageNorm] at hx
  have hScpt : IsCompact S := by
    refine (isCompact_closedBall (0 : V) 1).of_isClosed_subset
      (isClosed_eq continuous_averageNorm continuous_const) fun x hx => ?_
    rw [mem_closedBall_zero_iff]
    exact (norm_le_averageNorm x).trans (le_of_eq hx)
  have hpos (x : V) (hx : x ∈ ({0}ᶜ : Set V)) : 0 < averageNorm G x := averageNorm_pos hx
  -- a finite cover of the sphere by convex slices
  choose U hU hvU hUO using fun v : ({0}ᶜ : Set V) =>
    exists_convexSlice (G := G) isOpen_compl_singleton h0 v.2
  obtain ⟨s, hs⟩ := hScpt.elim_finite_subcover U (fun v => (hU v).isOpen) fun x hx =>
    mem_iUnion.2 ⟨⟨x, hS0 hx⟩, hvU _⟩
  have hO0 : ⋃ v ∈ s, U v ⊆ {0}ᶜ := iUnion₂_subset fun v _ => hUO v
  have hOG (g : G) (x : V) (hx : x ∈ ⋃ v ∈ s, U v) : g • x ∈ ⋃ v ∈ s, U v := by
    obtain ⟨v, hv, hx⟩ := mem_iUnion₂.1 hx
    exact mem_iUnion₂.2 ⟨v, hv, (hU v).smul_mem g x hx⟩
  have h1 := h𝒬.biUnion_convexSlice hd s U hU hOG
  -- the sphere is a retract
  have hcont : ContinuousOn (fun x : V => (averageNorm G x)⁻¹) {0}ᶜ :=
    continuous_averageNorm.continuousOn.inv₀ fun x hx => (hpos x hx).ne'
  have hnorm (x : V) (hx : x ∈ ({0}ᶜ : Set V)) : (averageNorm G x)⁻¹ • x ∈ S := by
    change averageNorm G _ = 1
    rw [averageNorm_real_smul, abs_of_pos (inv_pos.2 (hpos x hx)), inv_mul_cancel₀ (hpos x hx).ne']
  have h2 : 𝒬 (ofSets S ∅ hSG fun _ _ hx => hx.elim) := by
    refine hr (ofSetsMap (Set.inclusion hs) (continuous_inclusion hs) (fun _ _ => rfl)
      fun _ hx => False.elim hx) (ofSetsMap (fun x => ⟨(averageNorm G x.1)⁻¹ • x.1,
        hnorm _ (hO0 x.2)⟩) ?_ (fun g x => ?_) fun _ hx => False.elim hx) ?_ h1
    · exact ((hcont.mono hO0).smul continuousOn_id).domRestrict.subtype_mk _
    · change (averageNorm G (g • x.1))⁻¹ • g • x.1 = g • (averageNorm G x.1)⁻¹ • x.1
      rw [averageNorm_smul, smul_comm g]
    · refine hom_ext fun x => Subtype.ext ?_
      change (averageNorm G x.1)⁻¹ • x.1 = x.1
      rw [show averageNorm G x.1 = 1 from x.2, inv_one, one_smul]
  -- `V ∖ 0` deforms to the sphere
  refine (h𝒬.iff_of_deform (V := S) hS0
    (fun p => ((1 - (p.1 : ℝ)) + (p.1 : ℝ) * (averageNorm G p.2.1)⁻¹) • p.2.1) ?_ (fun x => ?_)
    (fun t g x => ?_) (fun t x => ?_) (fun _ _ hx => False.elim hx) (fun t x hx => ?_)
      fun x => ?_).1 h2
  · have h3 : Continuous fun p : unitInterval × ↥({0}ᶜ : Set V) => (averageNorm G p.2.1)⁻¹ :=
      hcont.domRestrict.comp continuous_snd
    fun_prop
  · simp
  · change (_ + _ * (averageNorm G (g • x.1))⁻¹) • g • x.1 = _
    rw [averageNorm_smul, smul_comm g]
  · have h3 := inv_pos.2 (hpos x.1 x.2)
    have h4 : 0 < (1 - (t : ℝ)) + (t : ℝ) * (averageNorm G x.1)⁻¹ := by
      rcases t.2.1.eq_or_lt with h | h
      · rw [← h]; simp
      · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 t.2.2) (mul_pos h h3)
    exact smul_ne_zero h4.ne' x.2
  · rw [show averageNorm G x.1 = 1 from hx, inv_one, mul_one, sub_add_cancel, one_smul]
    exact hx
  · change (1 - (1 : ℝ) + (1 : ℝ) * (averageNorm G x.1)⁻¹) • x.1 ∈ S
    rw [sub_self, one_mul, zero_add]
    exact hnorm x.1 x.2

end ExcisiveClass

end TopComb
