module

public import TopComb.TransformationGroups.FamilyJoin.Classifying
public import Mathlib.Algebra.Module.ULift

/-!
# The join `X * E(𝔉)`

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), I.(6.17), p. 50. For an `𝔉`-numerable
`G`-space `X` the join `X * E(𝔉)` is `G`-homotopy equivalent to `E(𝔉)`.

* `MilnorJoinPair X Y`: the join `X * Y` of two spaces with the Milnor topology, the join of the
  two-member family `X, Y`; its points are `((1 - t) x, t y)`, and a map into it is continuous if
  `t` is, `x` is where `t < 1`, and `y` is where `t > 0` (`continuous_pair`);
* `joinInr`: the inclusion `Y → X * Y`;
* `joinInr_comp_homotopic_id`: if any two `G`-maps to `Y` from the open `G`-subspace `t > 0` of
  `X * Y` are `G`-homotopic, then for every `G`-map `r : X * Y → Y` the composite
  `X * Y → Y → X * Y` is `G`-homotopic to the identity;
* `joinClassifyingEquiv`: `X * E(𝔉) ≃_G E(𝔉)`.

The homotopy has two stages: first the coordinate in `Y` is moved, over the open set `t > 0`, to the
one given by `r`; as `r` is defined everywhere, the weight `t` can then be moved to `1`.
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction unitInterval

namespace TopComb

universe u v w

/-! ### The join of two spaces -/

section Pair

/-- The two-member family `X, Y`. -/
def pairFamily (X : Type u) (Y : Type w) : Bool → Type (max u w)
  | false => ULift.{w} X
  | true => ULift.{u} Y

variable {X : Type u} {Y : Type w} {Z : Type*}

instance [TopologicalSpace X] [TopologicalSpace Y] : ∀ b, TopologicalSpace (pairFamily X Y b)
  | false => inferInstanceAs (TopologicalSpace (ULift X))
  | true => inferInstanceAs (TopologicalSpace (ULift Y))

instance {G : Type*} [Group G] [MulAction G X] [MulAction G Y] :
    ∀ b, MulAction G (pairFamily X Y b)
  | false => inferInstanceAs (MulAction G (ULift X))
  | true => inferInstanceAs (MulAction G (ULift Y))

instance {G : Type*} [Group G] [TopologicalSpace G] [MulAction G X] [MulAction G Y]
    [TopologicalSpace X] [TopologicalSpace Y] [ContinuousSMul G X] [ContinuousSMul G Y] :
    ∀ b, ContinuousSMul G (pairFamily X Y b)
  | false => ⟨continuous_uliftUp.comp
      (_root_.continuous_fst.smul (continuous_uliftDown.comp _root_.continuous_snd))⟩
  | true => ⟨continuous_uliftUp.comp
      (_root_.continuous_fst.smul (continuous_uliftDown.comp _root_.continuous_snd))⟩

instance [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y] :
    ∀ b, T2Space (pairFamily X Y b)
  | false => inferInstanceAs (T2Space (ULift X))
  | true => inferInstanceAs (T2Space (ULift Y))

variable (X Y) in
/-- The join `X * Y` of two spaces, with the Milnor topology: the join of the family `X, Y`. -/
abbrev MilnorJoinPair : Type (max u w) := IndexedMilnorJoin (pairFamily X Y)

namespace MilnorJoinPair

/-- The point `((1 - t) x, t y)` of `X * Y`; `x` is needed only for `t < 1`, `y` only for
`t > 0`. -/
def pair (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (x : 0 < 1 - t → X) (y : 0 < t → Y) :
    MilnorJoinPair X Y where
  weight b := cond b t (1 - t)
  nonneg b := by cases b; exacts [sub_nonneg.mpr h1, h0]
  finite := toFinite _
  sum := by
    have := hasSum_fintype (fun b => cond b t (1 - t))
    simpa using this
  label b := match b with
    | false => fun h => ULift.up (x h)
    | true => fun h => ULift.up (y h)

theorem weight_false (z : MilnorJoinPair X Y) : z.weight false = 1 - z.weight true := by
  have h := (hasSum_fintype z.weight).unique z.sum
  rw [Fintype.sum_bool] at h
  linarith

/-- The coordinate in `X` of a point `((1 - t) x, t y)` with `t < 1`. -/
def fst (z : MilnorJoinPair X Y) (h : 0 < 1 - z.weight true) : X :=
  (z.label false (z.weight_false ▸ h) : ULift X).down

/-- The coordinate in `Y` of a point `((1 - t) x, t y)` with `t > 0`. -/
def snd (z : MilnorJoinPair X Y) (h : 0 < z.weight true) : Y :=
  (z.label true h : ULift Y).down

theorem ext' {z z' : MilnorJoinPair X Y} (hw : z.weight true = z'.weight true)
    (hx : ∀ h h', z.fst h = z'.fst h') (hy : ∀ h h', z.snd h = z'.snd h') : z = z' := by
  refine IndexedMilnorJoin.ext (fun b => ?_) fun b h h' => ?_
  · cases b
    · rw [weight_false, weight_false, hw]
    · exact hw
  · cases b
    · exact congrArg ULift.up (hx (z.weight_false ▸ h) (z'.weight_false ▸ h'))
    · exact congrArg ULift.up (hy h h')

section Continuity

variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Continuity of `z ↦ ((1 - t z) x z, (t z) y z)`: it is enough that `t` is continuous, `x` is
continuous where `t < 1`, and `y` is continuous where `t > 0`. -/
theorem continuous_pair {t : Z → ℝ} {h0 : ∀ z, 0 ≤ t z} {h1 : ∀ z, t z ≤ 1}
    {x : ∀ z, 0 < 1 - t z → X} {y : ∀ z, 0 < t z → Y} (ht : Continuous t)
    (hx : Continuous fun z : {z // 0 < 1 - t z} => x z.1 z.2)
    (hy : Continuous fun z : {z // 0 < t z} => y z.1 z.2) :
    Continuous fun z => pair (t z) (h0 z) (h1 z) (x z) (y z) := by
  refine IndexedMilnorJoin.continuous (fun b => ?_) fun b => ?_
  · cases b
    · exact continuous_const.sub ht
    · exact ht
  · cases b
    · exact continuous_uliftUp.comp hx
    · exact continuous_uliftUp.comp hy

theorem continuous_fst : Continuous fun z : {z : MilnorJoinPair X Y // 0 < 1 - z.weight true} =>
    z.1.fst z.2 := by
  let r : {z : MilnorJoinPair X Y // 0 < 1 - z.weight true} →
      {z : MilnorJoinPair X Y // 0 < z.weight false} := fun z => ⟨z.1, z.1.weight_false ▸ z.2⟩
  exact continuous_uliftDown.comp ((IndexedMilnorJoin.continuous_label false).comp (f := r)
    (continuous_subtype_val.subtype_mk _))

theorem continuous_snd : Continuous fun z : {z : MilnorJoinPair X Y // 0 < z.weight true} =>
    z.1.snd z.2 :=
  continuous_uliftDown.comp (IndexedMilnorJoin.continuous_label true)

end Continuity

end MilnorJoinPair

end Pair

/-! ### Absorption -/

section Absorption

open MilnorJoinPair

variable {G : Type v} [Group G] {X : Type u} {Y : Type w} [TopologicalSpace X]
  [TopologicalSpace Y] [MulAction G X] [MulAction G Y]

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem MilnorJoinPair.fst_smul (g : G) (z : MilnorJoinPair X Y) (h) :
    (g • z).fst h = g • z.fst h := rfl

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem MilnorJoinPair.snd_smul (g : G) (z : MilnorJoinPair X Y) (h) :
    (g • z).snd h = g • z.snd h := rfl

variable (G X Y) in
/-- The inclusion `Y → X * Y`, `y ↦ (0, 1 · y)`. -/
def joinInr : EquivariantMap G Y (MilnorJoinPair X Y) where
  toFun y := pair 1 zero_le_one le_rfl (fun h => absurd h (by norm_num)) fun _ => y
  continuous_toFun := by
    refine continuous_pair continuous_const ?_ continuous_subtype_val
    have : IsEmpty {y : Y // 0 < 1 - (1 : ℝ)} := ⟨fun y => absurd y.2 (by norm_num)⟩
    exact continuous_of_const fun z => isEmptyElim z
  map_smul' g y := ext' rfl (fun h => absurd h (by change ¬ (0 : ℝ) < 1 - 1; norm_num))
    fun _ _ => rfl

/-- The open `G`-subspace of the points of `X * Y` with a coordinate in `Y`. -/
def sndSet : SubMulAction G (MilnorJoinPair X Y) :=
  posSet ⟨fun z => z.weight true, IndexedMilnorJoin.continuous_weight true⟩ fun _ _ => rfl

/-- Let `r : X * Y → Y` be a `G`-map, and suppose that any two `G`-maps to `Y` from the `G`-space of
the points `((1 - t) x, t y)` with `t > 0` are `G`-homotopic (only the restriction of `r` and the
projection onto `y` matter). Then `X * Y → Y → X * Y` is `G`-homotopic to the identity. -/
theorem joinInr_comp_homotopic_id (r : EquivariantMap G (MilnorJoinPair X Y) Y)
    (h : ∀ f g : EquivariantMap G (sndSet (G := G) (X := X) (Y := Y)) Y,
      EquivariantHomotopic f g) :
    EquivariantHomotopic ((joinInr G X Y).comp r) (EquivariantMap.id G _) := by
  let S : SubMulAction G (MilnorJoinPair X Y) := sndSet
  let p₀ : EquivariantMap G S Y := ⟨⟨fun z => z.1.snd z.2, continuous_snd⟩, fun _ _ => rfl⟩
  let p₁ : EquivariantMap G S Y :=
    ⟨⟨fun z => r z.1, r.toContinuousMap.continuous.comp continuous_subtype_val⟩,
      fun g z => r.map_smul g z.1⟩
  obtain ⟨H⟩ := h p₀ p₁
  have hw : Continuous fun z : MilnorJoinPair X Y => z.weight true :=
    IndexedMilnorJoin.continuous_weight true
  -- the middle map `((1 - t) x, t r(z))`
  let m : EquivariantMap G (MilnorJoinPair X Y) (MilnorJoinPair X Y) :=
    { toFun := fun z => pair (z.weight true) (z.nonneg _) (z.weight_le_one _) z.fst fun _ => r z
      continuous_toFun := continuous_pair hw continuous_fst
        (r.toContinuousMap.continuous.comp continuous_subtype_val)
      map_smul' := fun g z => ext' rfl (fun _ _ => rfl) fun _ _ => r.map_smul g z }
  have h₁ : EquivariantHomotopic (EquivariantMap.id G _) m := by
    refine ⟨⟨⟨⟨fun q => pair (q.2.weight true) (q.2.nonneg _) (q.2.weight_le_one _) q.2.fst
      fun hq => H (q.1, ⟨q.2, hq⟩), ?_⟩, fun z => ?_, fun z => ?_⟩, fun t g z => ?_⟩⟩
    · refine continuous_pair (hw.comp _root_.continuous_snd) ?_ ?_
      · let ρ : {q : I × MilnorJoinPair X Y // 0 < 1 - q.2.weight true} →
          {z : MilnorJoinPair X Y // 0 < 1 - z.weight true} := fun q => ⟨q.1.2, q.2⟩
        exact continuous_fst.comp (f := ρ)
          ((_root_.continuous_snd.comp continuous_subtype_val).subtype_mk _)
      · let ρ : {q : I × MilnorJoinPair X Y // 0 < q.2.weight true} → I × S :=
          fun q => (q.1.1, ⟨q.1.2, q.2⟩)
        exact H.continuous.comp (f := ρ)
          ((_root_.continuous_fst.comp continuous_subtype_val).prodMk
            ((_root_.continuous_snd.comp continuous_subtype_val).subtype_mk _))
    · exact ext' rfl (fun _ _ => rfl) fun hz _ => H.apply_zero ⟨z, hz⟩
    · exact ext' rfl (fun _ _ => rfl) fun hz _ => H.apply_one ⟨z, hz⟩
    · exact ext' rfl (fun _ _ => rfl) fun _ hz => H.map_smul t g ⟨z, hz⟩
  have h₂ : EquivariantHomotopic m ((joinInr G X Y).comp r) := by
    let τ (q : I × MilnorJoinPair X Y) : ℝ := 1 - (1 - q.1.1) * (1 - q.2.weight true)
    have hτ0 (q) : 0 ≤ τ q := by
      have he : τ q = q.1.1 + q.2.weight true * (1 - q.1.1) := by
        change 1 - (1 - q.1.1) * (1 - q.2.weight true) = _
        ring
      rw [he]
      exact add_nonneg q.1.2.1 (mul_nonneg (q.2.nonneg _) (sub_nonneg.mpr q.1.2.2))
    have hτ1 (q) : τ q ≤ 1 := sub_le_self _ (mul_nonneg (sub_nonneg.mpr q.1.2.2)
      (sub_nonneg.mpr (q.2.weight_le_one _)))
    have hτ (q) (hq : 0 < 1 - τ q) : 0 < 1 - q.2.weight true := by
      refine pos_of_mul_pos_right (a := 1 - q.1.1) ?_ (sub_nonneg.mpr q.1.2.2)
      simpa [τ] using hq
    refine ⟨⟨⟨⟨fun q => pair (τ q) (hτ0 q) (hτ1 q) (fun hq => q.2.fst (hτ q hq)) fun _ => r q.2,
      ?_⟩, fun z => ?_, fun z => ?_⟩, fun t g z => ?_⟩⟩
    · refine continuous_pair ?_ ?_ ?_
      · exact continuous_const.sub ((continuous_const.sub
          (continuous_subtype_val.comp _root_.continuous_fst)).mul
            (continuous_const.sub (hw.comp _root_.continuous_snd)))
      · let ρ : {q : I × MilnorJoinPair X Y // 0 < 1 - τ q} →
          {z : MilnorJoinPair X Y // 0 < 1 - z.weight true} := fun q => ⟨q.1.2, hτ q.1 q.2⟩
        exact continuous_fst.comp (f := ρ)
          ((_root_.continuous_snd.comp continuous_subtype_val).subtype_mk _)
      · exact r.toContinuousMap.continuous.comp
          (_root_.continuous_snd.comp continuous_subtype_val)
    · refine ext' ?_ (fun _ _ => rfl) fun _ _ => rfl
      change 1 - (1 - (0 : ℝ)) * (1 - z.weight true) = z.weight true
      ring
    · refine ext' ?_ (fun _ hz => absurd hz ?_) fun _ _ => rfl
      · change 1 - (1 - (1 : ℝ)) * (1 - z.weight true) = 1
        ring
      · change ¬ (0 : ℝ) < 1 - 1
        norm_num
    · exact ext' rfl (fun _ _ => rfl) fun _ _ => r.map_smul g z
  exact (h₁.trans h₂).symm

/-- `X * E ≃_G E` for `E = L * L * ⋯` as soon as there is a `G`-map `X * E → E`. -/
def joinMilnorJoinEquiv {L : Type w} [TopologicalSpace L] [MulAction G L]
    (r : EquivariantMap G (MilnorJoinPair X (MilnorJoin L)) (MilnorJoin L)) :
    EquivariantHomotopyEquiv G (MilnorJoinPair X (MilnorJoin L)) (MilnorJoin L) where
  toFun := r
  invFun := joinInr G X (MilnorJoin L)
  left_inv := joinInr_comp_homotopic_id r equivariantHomotopic_of_milnorJoin
  right_inv := equivariantHomotopic_of_milnorJoin _ _

variable [TopologicalSpace G] {𝔉 : Set (Subgroup G)}

/-- The join of two `𝔉`-numerable `G`-spaces is `𝔉`-numerable. -/
theorem IsFamilyNumerable.joinPair (hX : IsFamilyNumerable 𝔉 X) (hY : IsFamilyNumerable 𝔉 Y) :
    IsFamilyNumerable 𝔉 (MilnorJoinPair X Y) := by
  refine isFamilyNumerable_join fun b => ?_
  cases b
  · exact hX.comap (X := ULift.{w} X) ⟨⟨ULift.down, continuous_uliftDown⟩, fun _ _ => rfl⟩
  · exact hY.comap (X := ULift.{u} Y) ⟨⟨ULift.down, continuous_uliftDown⟩, fun _ _ => rfl⟩

/-- **`X * E(𝔉)` is `G`-homotopy equivalent to `E(𝔉)`** for every `𝔉`-numerable `G`-space `X`
(tom Dieck, *Transformation Groups*, (6.17)); the inclusion of `E(𝔉)` is an inverse. -/
def joinClassifyingEquiv (hX : IsFamilyNumerable 𝔉 X) :
    EquivariantHomotopyEquiv G (MilnorJoinPair X (FamilyClassifyingSpace 𝔉))
      (FamilyClassifyingSpace 𝔉) :=
  joinMilnorJoinEquiv
    (hX.joinPair (isFamilyNumerable_familyClassifyingSpace 𝔉)).classifyingMap

end Absorption

end TopComb
