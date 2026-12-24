module

public import TopComb.EquivariantHomotopy.FamilyHomology.Contraction
public import TopComb.TransformationGroups.FamilyJoin.Absorption

/-!
# Extension and uniqueness of maps by contractions with parameters

Let `B` and `Y` be `G`-spaces. A *contraction of `Y` with parameters in `B`*
(`ParametricContraction G B Y`) is a `G`-homotopy `Φ : I × B × Y → Y` from the projection to a
map which does not depend on `Y`. For `B = E(𝔉)` it exists if `Y` is `H`-contractible for every
`H ∈ 𝔉` (`exists_classifying_contraction`). In this file:

* `ParametricContraction.homotopic`: two `G`-maps `Z → Y` are `G`-homotopic if `Z` has a `G`-map
  to `B`;
* `ParametricContraction.exists_joinRetraction`: there is a `G`-map `B * Y → Y` which is the
  identity on `Y`;
* `ParametricContraction.exists_extension`: a `G`-map defined near a subspace of `Z` extends to `Z`
  if the complement of the subspace has a `G`-map to `B`;
* `ParametricContraction.homotopic_of_homotopic_on_left`: two `G`-maps `T * B → Y` with
  `G`-homotopic restrictions to `T` are `G`-homotopic.

Compare T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Section II.7, Lemma (7.5).
-/

@[expose] public section

noncomputable section

open Set Function unitInterval Topology

namespace TopComb

universe u v w

section Glue

variable {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y]

/-- Two continuous functions on open sets which cover `Z`, agreeing on the intersection, define a
continuous function on `Z`. -/
theorem exists_continuousMap_glue {p q : Z → Prop} (hp : IsOpen {z | p z}) (hq : IsOpen {z | q z})
    (hpq : ∀ z, p z ∨ q z) (f : ∀ z, p z → Y) (g : ∀ z, q z → Y)
    (hf : Continuous fun z : {z // p z} => f z.1 z.2)
    (hg : Continuous fun z : {z // q z} => g z.1 z.2) (hfg : ∀ z h h', f z h = g z h') :
    ∃ F : C(Z, Y), (∀ z h, F z = f z h) ∧ ∀ z h, F z = g z h := by
  classical
  let F : Z → Y := fun z => if h : p z then f z h else g z ((hpq z).resolve_left h)
  have h1 : ∀ z h, F z = f z h := fun z h => dite_eq_left h
  have h2 : ∀ z h, F z = g z h := fun z h => by
    by_cases h' : p z
    · rw [h1 z h', hfg]
    · exact dite_eq_right h'
  refine ⟨⟨F, continuous_iff_continuousAt.2 fun z => ?_⟩, h1, h2⟩
  rcases hpq z with h | h
  · refine (hp.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨z, h⟩)).1 ?_
    exact hf.continuousAt.congr (Filter.Eventually.of_forall fun z => (h1 z.1 z.2).symm)
  · refine (hq.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨z, h⟩)).1 ?_
    exact hg.continuousAt.congr (Filter.Eventually.of_forall fun z => (h2 z.1 z.2).symm)

/-- Three continuous functions on open sets which cover `Z`, agreeing on the intersections, define a
continuous function on `Z`. -/
theorem exists_continuousMap_glue₃ {p q r : Z → Prop} (hp : IsOpen {z | p z})
    (hq : IsOpen {z | q z}) (hr : IsOpen {z | r z}) (hpqr : ∀ z, p z ∨ q z ∨ r z)
    (f : ∀ z, p z → Y) (g : ∀ z, q z → Y) (k : ∀ z, r z → Y)
    (hf : Continuous fun z : {z // p z} => f z.1 z.2)
    (hg : Continuous fun z : {z // q z} => g z.1 z.2)
    (hk : Continuous fun z : {z // r z} => k z.1 z.2) (hfg : ∀ z h h', f z h = g z h')
    (hfk : ∀ z h h', f z h = k z h') (hgk : ∀ z h h', g z h = k z h') :
    ∃ F : C(Z, Y), (∀ z h, F z = f z h) ∧ (∀ z h, F z = g z h) ∧ ∀ z h, F z = k z h := by
  obtain ⟨F₁, h1, h2⟩ := exists_continuousMap_glue (Z := {z // p z ∨ q z})
    (p := fun z => p z.1) (q := fun z => q z.1) (hp.preimage continuous_subtype_val)
    (hq.preimage continuous_subtype_val) (fun z => z.2) (fun z h => f z.1 h) (fun z h => g z.1 h)
    (hf.comp (f := fun z : {z : {z // p z ∨ q z} // p z.1} => (⟨z.1.1, z.2⟩ : {z // p z}))
      (by fun_prop))
    (hg.comp (f := fun z : {z : {z // p z ∨ q z} // q z.1} => (⟨z.1.1, z.2⟩ : {z // q z}))
      (by fun_prop)) fun z h h' => hfg z.1 h h'
  obtain ⟨F, h3, h4⟩ := exists_continuousMap_glue (p := fun z => p z ∨ q z) (q := r) (hp.union hq)
    hr (fun z => or_assoc.2 (hpqr z)) (fun z h => F₁ ⟨z, h⟩) k F₁.continuous hk fun z h h' => by
      rcases h with h | h
      · exact (h1 ⟨z, .inl h⟩ h).trans (hfk z h h')
      · exact (h2 ⟨z, .inr h⟩ h).trans (hgk z h h')
  exact ⟨F, fun z h => (h3 z (.inl h)).trans (h1 ⟨z, .inl h⟩ h),
    fun z h => (h3 z (.inr h)).trans (h2 ⟨z, .inr h⟩ h), h4⟩

end Glue

section Ramp

/-- The function `ℝ → I` which is `0` for `s ≤ 1/4`, `1` for `s ≥ 1/2` and affine in between. -/
def unitRamp (s : ℝ) : I :=
  projIcc 0 1 zero_le_one (4 * s - 1)

theorem continuous_unitRamp : Continuous unitRamp :=
  continuous_projIcc.comp (by fun_prop)

theorem unitRamp_eq_zero {s : ℝ} (h : s ≤ 1 / 4) : unitRamp s = 0 :=
  projIcc_of_le_left _ (by linarith)

theorem unitRamp_eq_one {s : ℝ} (h : 1 / 2 ≤ s) : unitRamp s = 1 :=
  projIcc_of_right_le _ (by linarith)

end Ramp

variable {G : Type*} [Group G]

/-- A `G`-homotopy given as a continuous map on `I × X` shows that two `G`-maps are
`G`-homotopic. -/
theorem _root_.EquivariantHomotopic.of_continuousMap {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [MulAction G X] [MulAction G Y] {f g : EquivariantMap G X Y}
    (H : C(I × X, Y)) (hG : ∀ (a : G) t x, H (t, a • x) = a • H (t, x))
    (h0 : ∀ x, H (0, x) = f x) (h1 : ∀ x, H (1, x) = g x) : EquivariantHomotopic f g :=
  ⟨⟨⟨H, h0, h1⟩, fun t a x => hG a t x⟩⟩

variable (G) in
/-- A contraction of the `G`-space `Y` with parameters in the `G`-space `B`: a `G`-homotopy
`Φ : I × B × Y → Y` from the projection onto `Y` to a map which does not depend on `Y`. -/
structure ParametricContraction (B Y : Type*) [TopologicalSpace B] [TopologicalSpace Y]
    [MulAction G B] [MulAction G Y] where
  /-- The homotopy. -/
  toMap : C(I × B × Y, Y)
  map_smul : ∀ (g : G) t b y, toMap (t, g • b, g • y) = g • toMap (t, b, y)
  zero : ∀ b y, toMap (0, b, y) = y
  one : ∀ b y y', toMap (1, b, y) = toMap (1, b, y')

namespace ParametricContraction

variable {B : Type u} {Y : Type w} [TopologicalSpace B] [TopologicalSpace Y] [MulAction G B]
  [MulAction G Y] (Φ : ParametricContraction G B Y)

include Φ in
/-- Two `G`-maps from `Z` to `Y` are `G`-homotopic if `Y` has a contraction with parameters in `B`
and `Z` has a `G`-map to `B`. -/
theorem homotopic {Z : Type*} [TopologicalSpace Z] [MulAction G Z] (p : EquivariantMap G Z B)
    (f g : EquivariantMap G Z Y) : EquivariantHomotopic f g := by
  have h (f : EquivariantMap G Z Y) : EquivariantHomotopic f ⟨⟨fun z => Φ.toMap (1, p z, f z),
      Φ.toMap.continuous.comp (continuous_const.prodMk (p.continuous.prodMk f.continuous))⟩,
        fun g z => by
          change Φ.toMap (1, p (g • z), f (g • z)) = _
          rw [p.map_smul, f.map_smul, Φ.map_smul]
          rfl⟩ := by
    refine .of_continuousMap ⟨fun q => Φ.toMap (q.1, p q.2, f q.2), Φ.toMap.continuous.comp
      (continuous_fst.prodMk ((p.continuous.comp continuous_snd).prodMk
        (f.continuous.comp continuous_snd)))⟩ (fun a t z => ?_) (fun z => Φ.zero _ _) fun z => rfl
    change Φ.toMap (t, p (a • z), f (a • z)) = _
    rw [p.map_smul, f.map_smul, Φ.map_smul]
    rfl
  refine (h f).trans (.trans ?_ (h g).symm)
  exact .of_continuousMap ⟨fun q => Φ.toMap (1, p q.2, f q.2), Φ.toMap.continuous.comp
      (continuous_const.prodMk ((p.continuous.comp continuous_snd).prodMk
        (f.continuous.comp continuous_snd)))⟩ (fun a t z => by
          change Φ.toMap (1, p (a • z), f (a • z)) = _
          rw [p.map_smul, f.map_smul, Φ.map_smul]
          rfl) (fun z => rfl) fun z => Φ.one _ _ _

section Join

variable [Nonempty Y]

/-- The final map `B → Y` of the contraction. -/
def endMap : EquivariantMap G B Y where
  toFun b := Φ.toMap (1, b, Classical.arbitrary Y)
  continuous_toFun := Φ.toMap.continuous.comp (by fun_prop)
  map_smul' g b := (Φ.one _ _ (g • Classical.arbitrary Y)).trans (Φ.map_smul g 1 b _)

theorem one_eq (b : B) (y : Y) : Φ.toMap (1, b, y) = Φ.endMap b :=
  Φ.one _ _ _

include Φ in
/-- **Extension of maps.** Let `Y` have a contraction with parameters in `B`. Let `u : Z → [0, 1]`
be an invariant function, `p` a `G`-map to `B` defined where `u < 1`, and `r` a `G`-map to `Y`
defined where `u > 0`. There is a `G`-map `Z → Y` which agrees with `r` on `u⁻¹(1)`. -/
theorem exists_extension {Z : Type*} [TopologicalSpace Z] [MulAction G Z] (u : C(Z, ℝ))
    (hu : ∀ (g : G) z, u (g • z) = u z) (p : ∀ z, u z < 1 → B)
    (hp : Continuous fun z : {z // u z < 1} => p z.1 z.2)
    (hpG : ∀ (g : G) z h h', p (g • z) h = g • p z h') (r : ∀ z, 0 < u z → Y)
    (hr : Continuous fun z : {z // 0 < u z} => r z.1 z.2)
    (hrG : ∀ (g : G) z h h', r (g • z) h = g • r z h') :
    ∃ F : EquivariantMap G Z Y, ∀ z (h : u z = 1), F z = r z (h ▸ one_pos) := by
  obtain ⟨F, h1, h2, h3⟩ := exists_continuousMap_glue₃ (Z := Z) (p := fun z => u z < 1 / 4)
    (q := fun z => 0 < u z ∧ u z < 1) (r := fun z => 1 / 2 < u z)
    (isOpen_lt u.continuous continuous_const)
    ((isOpen_lt continuous_const u.continuous).inter (isOpen_lt u.continuous continuous_const))
    (isOpen_lt continuous_const u.continuous)
    (fun z => by
      by_cases ha : u z < 1 / 4
      · exact .inl ha
      by_cases hb : 1 / 2 < u z
      · exact .inr (.inr hb)
      · exact .inr (.inl ⟨by linarith, by linarith⟩))
    (fun z h => Φ.endMap (p z (by linarith)))
    (fun z h => Φ.toMap (σ (unitRamp (u z)), p z h.2, r z h.1)) (fun z h => r z (by linarith))
    (Φ.endMap.continuous.comp (hp.comp (f := fun z : {z // u z < 1 / 4} =>
      (⟨z.1, by linarith [z.2]⟩ : {z // u z < 1})) (by fun_prop)))
    (Φ.toMap.continuous.comp (((continuous_symm.comp continuous_unitRamp).comp
      (u.continuous.comp continuous_subtype_val)).prodMk
      ((hp.comp (f := fun z : {z // 0 < u z ∧ u z < 1} => (⟨z.1, z.2.2⟩ : {z // u z < 1}))
        (by fun_prop)).prodMk
      (hr.comp (f := fun z : {z // 0 < u z ∧ u z < 1} => (⟨z.1, z.2.1⟩ : {z // 0 < u z}))
        (by fun_prop)))))
    (hr.comp (f := fun z : {z // 1 / 2 < u z} => (⟨z.1, by linarith [z.2]⟩ : {z // 0 < u z}))
      (by fun_prop))
    (fun z h h' => by
      rw [unitRamp_eq_zero h.le, symm_zero, one_eq])
    (fun z h h' => absurd h (by linarith))
    (fun z h h' => by
      rw [unitRamp_eq_one h'.le, symm_one, Φ.zero])
  refine ⟨⟨F, fun g z => ?_⟩, fun z h => h3 z (by linarith)⟩
  by_cases ha : u z < 1 / 4
  · rw [h1 z ha, h1 (g • z) (by rwa [hu]), hpG g z _ (by linarith), Φ.endMap.map_smul]
  by_cases hb : 1 / 2 < u z
  · rw [h3 z hb, h3 (g • z) (by rwa [hu]), hrG]
  · have h0 : 0 < u z ∧ u z < 1 := ⟨by linarith, by linarith⟩
    rw [h2 z h0, h2 (g • z) (by rwa [hu]), hpG g z _ h0.2, hrG g z _ h0.1, hu, Φ.map_smul]

include Φ in
/-- **Retraction of a join.** If `Y` has a contraction with parameters in `B`, there is a `G`-map
`B * Y → Y` which is the identity on `Y`. -/
theorem exists_joinRetraction :
    ∃ F : EquivariantMap G (MilnorJoinPair B Y) Y,
      F.comp (joinInr G B Y) = EquivariantMap.id G Y := by
  obtain ⟨F, hF⟩ := Φ.exists_extension (Z := MilnorJoinPair B Y)
    ⟨fun z => z.weight true, IndexedMilnorJoin.continuous_weight true⟩ (fun _ _ => rfl)
    (fun z h => z.fst (sub_pos.2 h))
    (MilnorJoinPair.continuous_fst.comp (f := fun z :
      {z : MilnorJoinPair B Y // z.weight true < 1} =>
      (⟨z.1, sub_pos.2 z.2⟩ : {z : MilnorJoinPair B Y // 0 < 1 - z.weight true})) (by fun_prop))
    (fun g z _ h' => MilnorJoinPair.fst_smul g z (sub_pos.2 h')) (fun z h => z.snd h)
    MilnorJoinPair.continuous_snd (fun g z _ h' => MilnorJoinPair.snd_smul g z h')
  exact ⟨F, EquivariantMap.ext fun y => hF (joinInr G B Y y) rfl⟩

/-! ### Maps out of a join -/

variable {T : Type v} [TopologicalSpace T] [MulAction G T]

/-- The point `((1 - τ s) a, τ s b)` for a point `((1 - s) a, s b)` with `s < 1`. -/
def shrink (τ : I) (z : MilnorJoinPair T B) (h : 0 < 1 - z.weight true) : MilnorJoinPair T B :=
  MilnorJoinPair.pair (τ * z.weight true) (mul_nonneg τ.2.1 (z.nonneg true))
    ((mul_le_of_le_one_left (z.nonneg true) τ.2.2).trans (z.weight_le_one true)) (fun _ => z.fst h)
    fun h' => z.snd (pos_of_mul_pos_right h' τ.2.1)

theorem continuous_shrink {Z : Type*} [TopologicalSpace Z] {τ : Z → I} (hτ : Continuous τ)
    {f : Z → MilnorJoinPair T B} (hf : Continuous f) (h : ∀ z, 0 < 1 - (f z).weight true) :
    Continuous fun z => shrink (τ z) (f z) (h z) := by
  refine MilnorJoinPair.continuous_pair
    ((continuous_subtype_val.comp hτ : Continuous fun z => (τ z : ℝ)).mul
      ((IndexedMilnorJoin.continuous_weight true).comp hf)) ?_ ?_
  · exact MilnorJoinPair.continuous_fst.comp ((hf.comp continuous_subtype_val).subtype_mk
      fun z => h z.1)
  · have h2 (z : {z // 0 < (τ z : ℝ) * (f z).weight true}) : 0 < (f z.1).weight true :=
      pos_of_mul_pos_right z.2 (τ z.1).2.1
    exact MilnorJoinPair.continuous_snd.comp ((hf.comp continuous_subtype_val).subtype_mk h2)

omit [TopologicalSpace B] [TopologicalSpace T] in
theorem shrink_one (z : MilnorJoinPair T B) (h) : shrink 1 z h = z :=
  MilnorJoinPair.ext' (one_mul _) (fun _ _ => rfl) fun _ _ => rfl

omit [TopologicalSpace B] [TopologicalSpace T] in
theorem shrink_smul (τ : I) (g : G) (z : MilnorJoinPair T B) (h) (h') :
    shrink τ (g • z) h = g • shrink τ z h' :=
  MilnorJoinPair.ext' rfl (fun _ _ => rfl) fun _ _ => rfl

omit [TopologicalSpace B] [TopologicalSpace T] [MulAction G B] [MulAction G T] in
theorem weight_shrink_zero (z : MilnorJoinPair T B) (h) : (shrink 0 z h).weight true = 0 := by
  change ((0 : I) : ℝ) * z.weight true = 0
  rw [Icc.coe_zero, zero_mul]

include Φ in
/-- Up to a `G`-homotopy a `G`-map `f : T * B → Y` depends only on its restriction to `T`. -/
theorem exists_homotopic_formula (f : EquivariantMap G (MilnorJoinPair T B) Y) :
    ∃ k : EquivariantMap G (MilnorJoinPair T B) Y, EquivariantHomotopic f k ∧
      (∀ z (h : z.weight true < 1 / 4), k z = f (shrink 0 z (by linarith))) ∧
      (∀ z (h : 0 < z.weight true ∧ z.weight true < 1), k z = Φ.toMap (unitRamp (z.weight true),
        z.snd h.1, f (shrink 0 z (sub_pos.2 h.2)))) ∧
      ∀ z (h : 1 / 2 < z.weight true), k z = Φ.endMap (z.snd (by linarith)) := by
  have hw : Continuous fun z : MilnorJoinPair T B => z.weight true :=
    IndexedMilnorJoin.continuous_weight true
  have hw2 : Continuous fun q : I × MilnorJoinPair T B => q.2.weight true :=
    hw.comp continuous_snd
  -- the homotopy with values `Φ(t λ(s), b, f(z))`
  obtain ⟨H, hH1, hH2⟩ := exists_continuousMap_glue (Z := I × MilnorJoinPair T B)
    (p := fun q => q.2.weight true < 1 / 4) (q := fun q => 0 < q.2.weight true)
    (isOpen_lt hw2 continuous_const) (isOpen_lt continuous_const hw2)
    (fun q => (lt_or_ge (q.2.weight true) (1 / 4)).imp_right fun h => by linarith)
    (fun q _ => f q.2) (fun q h => Φ.toMap (q.1 * unitRamp (q.2.weight true), q.2.snd h, f q.2))
    (f.continuous.comp (continuous_snd.comp continuous_subtype_val))
    (Φ.toMap.continuous.comp (((continuous_fst.comp continuous_subtype_val).mul
      (continuous_unitRamp.comp (hw2.comp continuous_subtype_val))).prodMk
        ((MilnorJoinPair.continuous_snd.comp (f := fun q : {q : I × MilnorJoinPair T B //
          0 < q.2.weight true} => (⟨q.1.2, q.2⟩ : {z : MilnorJoinPair T B // 0 < z.weight true}))
          (by fun_prop)).prodMk (f.continuous.comp (continuous_snd.comp continuous_subtype_val)))))
    fun q h h' => by rw [unitRamp_eq_zero (le_of_lt h), mul_zero, Φ.zero]
  -- the homotopy which moves `s` to zero in the last variable
  obtain ⟨K, hK1, hK2, hK3⟩ := exists_continuousMap_glue₃ (Z := I × MilnorJoinPair T B)
    (p := fun q => q.2.weight true < 1 / 4)
    (q := fun q => 0 < q.2.weight true ∧ q.2.weight true < 1)
    (r := fun q => 1 / 2 < q.2.weight true) (isOpen_lt hw2 continuous_const)
    ((isOpen_lt continuous_const hw2).inter (isOpen_lt hw2 continuous_const))
    (isOpen_lt continuous_const hw2)
    (fun q => by
      by_cases ha : q.2.weight true < 1 / 4
      · exact .inl ha
      by_cases hb : 1 / 2 < q.2.weight true
      · exact .inr (.inr hb)
      · exact .inr (.inl ⟨by linarith, by linarith⟩))
    (fun q h => f (shrink (σ q.1) q.2 (by linarith)))
    (fun q h => Φ.toMap (unitRamp (q.2.weight true), q.2.snd h.1,
      f (shrink (σ q.1) q.2 (sub_pos.2 h.2))))
    (fun q h => Φ.endMap (q.2.snd (by linarith)))
    (f.continuous.comp (continuous_shrink
      (continuous_symm.comp (continuous_fst.comp continuous_subtype_val))
      (continuous_snd.comp continuous_subtype_val) _))
    (Φ.toMap.continuous.comp ((continuous_unitRamp.comp (hw2.comp continuous_subtype_val)).prodMk
      ((MilnorJoinPair.continuous_snd.comp (f := fun q : {q : I × MilnorJoinPair T B //
          0 < q.2.weight true ∧ q.2.weight true < 1} =>
            (⟨q.1.2, q.2.1⟩ : {z : MilnorJoinPair T B // 0 < z.weight true}))
          (by fun_prop)).prodMk (f.continuous.comp (continuous_shrink
      (continuous_symm.comp (continuous_fst.comp continuous_subtype_val))
      (continuous_snd.comp continuous_subtype_val) _)))))
    (Φ.endMap.continuous.comp (MilnorJoinPair.continuous_snd.comp
      (f := fun q : {q : I × MilnorJoinPair T B // 1 / 2 < q.2.weight true} =>
        (⟨q.1.2, by linarith [q.2]⟩ : {z : MilnorJoinPair T B // 0 < z.weight true}))
      (by fun_prop)))
    (fun q h h' => by rw [unitRamp_eq_zero h.le, Φ.zero])
    (fun q h h' => absurd h (by linarith))
    (fun q h h' => by rw [unitRamp_eq_one (le_of_lt h'), one_eq])
  have cover (z : MilnorJoinPair T B) : z.weight true < 1 / 4 ∨
      (0 < z.weight true ∧ z.weight true < 1) ∨ 1 / 2 < z.weight true := by
    by_cases ha : z.weight true < 1 / 4
    · exact .inl ha
    by_cases hb : 1 / 2 < z.weight true
    · exact .inr (.inr hb)
    · exact .inr (.inl ⟨by linarith, by linarith⟩)
  have hHG : ∀ (a : G) t z, H (t, a • z) = a • H (t, z) := fun a t z => by
    by_cases h : z.weight true < 1 / 4
    · rw [hH1 (t, z) h, hH1 (t, a • z) h, f.map_smul]
    · have h' : 0 < z.weight true := by linarith
      rw [hH2 (t, z) h', hH2 (t, a • z) h', ← Φ.map_smul, ← f.map_smul]
      rfl
  have hKG : ∀ (a : G) t z, K (t, a • z) = a • K (t, z) := fun a t z => by
    rcases cover z with h | h | h
    · rw [hK1 (t, z) h, hK1 (t, a • z) h, ← f.map_smul]
      exact congrArg f (shrink_smul _ a z _ _)
    · rw [hK2 (t, z) h, hK2 (t, a • z) h, ← Φ.map_smul, ← f.map_smul]
      exact congrArg (fun w => Φ.toMap (unitRamp (z.weight true), a • z.snd h.1, f w))
        (shrink_smul _ a z _ _)
    · rw [hK3 (t, z) h, hK3 (t, a • z) h, ← Φ.endMap.map_smul]
      rfl
  have hHK : ∀ z, H (1, z) = K (0, z) := fun z => by
    rcases cover z with h | h | h
    · rw [hH1 (1, z) h, hK1 (0, z) h]
      simp only [symm_zero, shrink_one]
    · rw [hH2 (1, z) h.1, hK2 (0, z) h]
      simp only [symm_zero, shrink_one, one_mul]
    · rw [hH2 (1, z) (by change 0 < z.weight true; linarith), hK3 (0, z) h]
      simp only [one_mul]
      rw [unitRamp_eq_one h.le, one_eq]
  let m : EquivariantMap G (MilnorJoinPair T B) Y :=
    ⟨⟨fun z => K (0, z), by fun_prop⟩, fun a z => hKG a 0 z⟩
  let k : EquivariantMap G (MilnorJoinPair T B) Y :=
    ⟨⟨fun z => K (1, z), by fun_prop⟩, fun a z => hKG a 1 z⟩
  have h1 : EquivariantHomotopic f m := .of_continuousMap H hHG (fun z => by
    by_cases h : z.weight true < 1 / 4
    · rw [hH1 (0, z) h]
    · rw [hH2 (0, z) (by change 0 < z.weight true; linarith), zero_mul, Φ.zero]) hHK
  have h2 : EquivariantHomotopic m k := .of_continuousMap K hKG (fun _ => rfl) fun _ => rfl
  refine ⟨k, h1.trans h2, fun z h => ?_, fun z h => ?_, fun z h => hK3 (1, z) h⟩
  · exact (hK1 (1, z) h).trans (by simp only [symm_one])
  · exact (hK2 (1, z) h).trans (by simp only [symm_one])

include Φ in
/-- If `Y` has a contraction with parameters in `B`, two `G`-maps `f, g : T * B → Y` whose
restrictions to `T` are `G`-homotopic are `G`-homotopic. -/
theorem homotopic_of_homotopic_on_left (f g : EquivariantMap G (MilnorJoinPair T B) Y)
    (κ : C(I × T, Y)) (hκ : ∀ (a : G) t x, κ (t, a • x) = a • κ (t, x))
    (h0 : ∀ z (h : z.weight true = 0), f z = κ (0, z.fst (by rw [h]; norm_num)))
    (h1 : ∀ z (h : z.weight true = 0), g z = κ (1, z.fst (by rw [h]; norm_num))) :
    EquivariantHomotopic f g := by
  have hw : Continuous fun z : MilnorJoinPair T B => z.weight true :=
    IndexedMilnorJoin.continuous_weight true
  have hw2 : Continuous fun q : I × MilnorJoinPair T B => q.2.weight true :=
    hw.comp continuous_snd
  have cover (z : MilnorJoinPair T B) : z.weight true < 1 / 4 ∨
      (0 < z.weight true ∧ z.weight true < 1) ∨ 1 / 2 < z.weight true := by
    by_cases ha : z.weight true < 1 / 4
    · exact .inl ha
    by_cases hb : 1 / 2 < z.weight true
    · exact .inr (.inr hb)
    · exact .inr (.inl ⟨by linarith, by linarith⟩)
  obtain ⟨K, hK1, hK2, hK3⟩ := exists_continuousMap_glue₃ (Z := I × MilnorJoinPair T B)
    (p := fun q => q.2.weight true < 1 / 4)
    (q := fun q => 0 < q.2.weight true ∧ q.2.weight true < 1)
    (r := fun q => 1 / 2 < q.2.weight true) (isOpen_lt hw2 continuous_const)
    ((isOpen_lt continuous_const hw2).inter (isOpen_lt hw2 continuous_const))
    (isOpen_lt continuous_const hw2) (fun q => cover q.2)
    (fun q h => κ (q.1, q.2.fst (by linarith)))
    (fun q h => Φ.toMap (unitRamp (q.2.weight true), q.2.snd h.1,
      κ (q.1, q.2.fst (sub_pos.2 h.2))))
    (fun q h => Φ.endMap (q.2.snd (by linarith)))
    (κ.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      (MilnorJoinPair.continuous_fst.comp
        (f := fun q : {q : I × MilnorJoinPair T B // q.2.weight true < 1 / 4} =>
          (⟨q.1.2, by linarith [q.2]⟩ : {z : MilnorJoinPair T B // 0 < 1 - z.weight true}))
        (by fun_prop))))
    (Φ.toMap.continuous.comp ((continuous_unitRamp.comp (hw2.comp continuous_subtype_val)).prodMk
      ((MilnorJoinPair.continuous_snd.comp (f := fun q : {q : I × MilnorJoinPair T B //
          0 < q.2.weight true ∧ q.2.weight true < 1} =>
            (⟨q.1.2, q.2.1⟩ : {z : MilnorJoinPair T B // 0 < z.weight true}))
          (by fun_prop)).prodMk (κ.continuous.comp ((continuous_fst.comp
            continuous_subtype_val).prodMk (MilnorJoinPair.continuous_fst.comp
        (f := fun q : {q : I × MilnorJoinPair T B // 0 < q.2.weight true ∧ q.2.weight true < 1} =>
          (⟨q.1.2, sub_pos.2 q.2.2⟩ : {z : MilnorJoinPair T B // 0 < 1 - z.weight true}))
        (by fun_prop)))))))
    (Φ.endMap.continuous.comp (MilnorJoinPair.continuous_snd.comp
      (f := fun q : {q : I × MilnorJoinPair T B // 1 / 2 < q.2.weight true} =>
        (⟨q.1.2, by linarith [q.2]⟩ : {z : MilnorJoinPair T B // 0 < z.weight true}))
      (by fun_prop)))
    (fun q h h' => by rw [unitRamp_eq_zero h.le, Φ.zero])
    (fun q h h' => absurd h (by linarith))
    (fun q h h' => by rw [unitRamp_eq_one (le_of_lt h'), one_eq])
  have hKG : ∀ (a : G) t z, K (t, a • z) = a • K (t, z) := fun a t z => by
    rcases cover z with h | h | h
    · rw [hK1 (t, z) h, hK1 (t, a • z) h, ← hκ]
      rfl
    · rw [hK2 (t, z) h, hK2 (t, a • z) h, ← Φ.map_smul, ← hκ]
      rfl
    · rw [hK3 (t, z) h, hK3 (t, a • z) h, ← Φ.endMap.map_smul]
      rfl
  -- the two ends of the homotopy
  have key : ∀ (f : EquivariantMap G (MilnorJoinPair T B) Y) (t : I),
      (∀ z (h : z.weight true = 0), f z = κ (t, z.fst (by rw [h]; norm_num))) →
        EquivariantHomotopic f ⟨⟨fun z => K (t, z), by fun_prop⟩, fun a z => hKG a t z⟩ := by
    intro f t hf
    obtain ⟨k, hk, h1, h2, h3⟩ := Φ.exists_homotopic_formula f
    refine hk.trans (Eq.rec (motive := fun l _ => EquivariantHomotopic k l) (.refl k) ?_)
    refine EquivariantMap.ext fun z => ?_
    change k z = K (t, z)
    rcases cover z with h | h | h
    · rw [h1 z h, hK1 (t, z) h, hf _ (weight_shrink_zero z _)]
      rfl
    · rw [h2 z h, hK2 (t, z) h, hf _ (weight_shrink_zero z _)]
      rfl
    · rw [h3 z h, hK3 (t, z) h]
  refine (key f 0 h0).trans (.trans ?_ (key g 1 h1).symm)
  exact .of_continuousMap K hKG (fun _ => rfl) fun _ => rfl

end Join

end ParametricContraction

end TopComb
