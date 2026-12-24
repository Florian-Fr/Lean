module

public import TopComb.TransformationGroups.FamilyJoin.Absorption
public import TopComb.TransformationGroups.TwistedJoinMetric
public import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.MetricSpace.Gluing

/-!
# The join of two spaces: neighborhoods, metrizability, contractibility

`TopComb.MilnorJoinPair X Y` is the join `X * Y` of two spaces with the Milnor topology: its
points are `((1 - t) x, t y)`, and the topology is the coarsest one for which `t`, `x` (where
`t < 1`) and `y` (where `t > 0`) are continuous. For compact Hausdorff `X` and `Y` this is the
quotient topology of `X × Y × [0, 1]`.

* `MilnorJoinPair.exists_of_mem_nhds`, `MilnorJoinPair.basic_mem_nhds`: a neighborhood basis of a
  point, given by conditions on `t`, on `x` if `t < 1`, and on `y` if `t > 0`;
* `MilnorJoinPair.map f g`, the join of two maps, with `MilnorJoinPair.continuous_map` and
  `MilnorJoinPair.isOpenMap_map` (for open surjections);
* `MilnorJoinPair.metrizableSpace`: the join of metrizable spaces is metrizable;
* `MilnorJoinPair.contractibleSpace`: the join with a contractible space is contractible. The
  homotopies are `((1 - t) x, t y) ↦ ((1 - t) H_s(x), t y)`, for a contraction `H` of `X` to `x₀`,
  and `((1 - t) x₀, t y) ↦ ((1 - (1 - s) t) x₀, (1 - s) t y)`.
-/

@[expose] public section

noncomputable section

open Set Topology Function Filter unitInterval

namespace TopComb.MilnorJoinPair

universe u w

variable {X X' : Type u} {Y Y' : Type w}

@[simp] theorem weight_pair (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (x : 0 < 1 - t → X)
    (y : 0 < t → Y) : (pair t h0 h1 x y).weight true = t := rfl

@[simp] theorem fst_pair (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (x : 0 < 1 - t → X) (y : 0 < t → Y)
    (h : 0 < 1 - (pair t h0 h1 x y).weight true) : (pair t h0 h1 x y).fst h = x h := rfl

@[simp] theorem snd_pair (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (x : 0 < 1 - t → X) (y : 0 < t → Y)
    (h : 0 < (pair t h0 h1 x y).weight true) : (pair t h0 h1 x y).snd h = y h := rfl

/-- **The join of two maps** `f * g : X * Y → X' * Y'`,
`((1 - t) x, t y) ↦ ((1 - t) f(x), t g(y))`. -/
def map (f : X → X') (g : Y → Y') (z : MilnorJoinPair X Y) : MilnorJoinPair X' Y' :=
  pair (z.weight true) (z.nonneg true) (z.weight_le_one true) (fun h => f (z.fst h))
    fun h => g (z.snd h)

@[simp] theorem weight_map (f : X → X') (g : Y → Y') (z : MilnorJoinPair X Y) :
    (map f g z).weight true = z.weight true := rfl

@[simp] theorem fst_map (f : X → X') (g : Y → Y') (z : MilnorJoinPair X Y)
    (h : 0 < 1 - (map f g z).weight true) : (map f g z).fst h = f (z.fst h) := rfl

@[simp] theorem snd_map (f : X → X') (g : Y → Y') (z : MilnorJoinPair X Y)
    (h : 0 < (map f g z).weight true) : (map f g z).snd h = g (z.snd h) := rfl

section Topology

variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']

theorem isOpen_fst {V : Set X} (hV : IsOpen V) :
    IsOpen {z : MilnorJoinPair X Y | ∃ h, z.fst h ∈ V} := by
  have h := IndexedMilnorJoin.isOpen_label (X := pairFamily X Y) false
    (V := (ULift.down : ULift.{w} X → X) ⁻¹' V) (hV.preimage continuous_uliftDown)
  convert h using 1
  ext z
  exact ⟨fun ⟨h, hz⟩ => ⟨z.weight_false ▸ h, hz⟩, fun ⟨h, hz⟩ => ⟨z.weight_false ▸ h, hz⟩⟩

theorem isOpen_snd {W : Set Y} (hW : IsOpen W) :
    IsOpen {z : MilnorJoinPair X Y | ∃ h, z.snd h ∈ W} :=
  IndexedMilnorJoin.isOpen_label (X := pairFamily X Y) true
    (V := (ULift.down : ULift.{u} Y → Y) ⁻¹' W) (hW.preimage continuous_uliftDown)

/-- **Neighborhoods in the join.** Every neighborhood of `z₀ = ((1 - t₀) x₀, t₀ y₀)` contains all
points `((1 - t) x, t y)` with `|t - t₀| < ε`, `x ∈ V` if `t₀ < 1`, and `y ∈ W` if `t₀ > 0`, for
some `ε > 0` and open sets `V` around `x₀` and `W` around `y₀`. -/
theorem exists_of_mem_nhds {z₀ : MilnorJoinPair X Y} {S : Set (MilnorJoinPair X Y)}
    (hS : S ∈ 𝓝 z₀) :
    ∃ ε > 0, ∃ (V : Set X) (W : Set Y), IsOpen V ∧ IsOpen W ∧ (∀ h, z₀.fst h ∈ V) ∧
      (∀ h, z₀.snd h ∈ W) ∧ ∀ z : MilnorJoinPair X Y, |z.weight true - z₀.weight true| < ε →
        (0 < 1 - z₀.weight true → ∀ h, z.fst h ∈ V) →
        (0 < z₀.weight true → ∀ h, z.snd h ∈ W) → z ∈ S := by
  let F : Filter (MilnorJoinPair X Y) :=
    { sets := {S | ∃ ε > 0, ∃ (V : Set X) (W : Set Y), IsOpen V ∧ IsOpen W ∧ (∀ h, z₀.fst h ∈ V) ∧
        (∀ h, z₀.snd h ∈ W) ∧ ∀ z : MilnorJoinPair X Y, |z.weight true - z₀.weight true| < ε →
          (0 < 1 - z₀.weight true → ∀ h, z.fst h ∈ V) →
          (0 < z₀.weight true → ∀ h, z.snd h ∈ W) → z ∈ S}
      univ_sets := ⟨1, one_pos, univ, univ, isOpen_univ, isOpen_univ, fun _ => trivial,
        fun _ => trivial, fun _ _ _ _ => trivial⟩
      sets_of_superset := by
        rintro S T ⟨ε, hε, V, W, hV, hW, h1, h2, h⟩ hST
        exact ⟨ε, hε, V, W, hV, hW, h1, h2, fun z a b c => hST (h z a b c)⟩
      inter_sets := by
        rintro S T ⟨ε, hε, V, W, hV, hW, h1, h2, h⟩ ⟨ε', hε', V', W', hV', hW', h1', h2', h'⟩
        exact ⟨min ε ε', lt_min hε hε', V ∩ V', W ∩ W', hV.inter hV', hW.inter hW',
          fun a => ⟨h1 a, h1' a⟩, fun a => ⟨h2 a, h2' a⟩, fun z a b c =>
          ⟨h z (a.trans_le (min_le_left _ _)) (fun p q => (b p q).1) fun p q => (c p q).1,
            h' z (a.trans_le (min_le_right _ _)) (fun p q => (b p q).2) fun p q => (c p q).2⟩⟩ }
  suffices hF : F ≤ 𝓝 z₀ from hF hS
  rw [TopologicalSpace.nhds_generateFrom]
  refine le_iInf₂ fun s hs => le_principal_iff.2 ?_
  obtain ⟨hz, j, (⟨U, hU, rfl⟩ | ⟨V, hV, rfl⟩)⟩ := hs
  · -- a condition on a weight
    have key : ∃ ε > 0, ∀ z : MilnorJoinPair X Y, |z.weight true - z₀.weight true| < ε →
        z.weight j ∈ U := by
      obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU _ hz
      refine ⟨ε, hε, fun z h => hεU ?_⟩
      rw [Metric.mem_ball, Real.dist_eq]
      cases j
      · rw [weight_false, weight_false, sub_sub_sub_cancel_left, abs_sub_comm]
        exact h
      · exact h
    obtain ⟨ε, hε, h⟩ := key
    exact ⟨ε, hε, univ, univ, isOpen_univ, isOpen_univ, fun _ => trivial, fun _ => trivial,
      fun z a _ _ => h z a⟩
  · obtain ⟨hz0, hzV⟩ := hz
    cases j
    · -- a condition on the coordinate in `X`
      have hz1 : 0 < 1 - z₀.weight true := z₀.weight_false ▸ hz0
      refine ⟨1 - z₀.weight true, hz1, ULift.up ⁻¹' V, univ, hV.preimage continuous_uliftUp,
        isOpen_univ, fun _ => hzV, fun _ => trivial, fun z a b _ => ?_⟩
      have hz2 : 0 < 1 - z.weight true := by
        have := (abs_lt.1 a).2
        linarith
      exact ⟨z.weight_false ▸ hz2, b hz1 hz2⟩
    · -- a condition on the coordinate in `Y`
      refine ⟨z₀.weight true, hz0, univ, ULift.up ⁻¹' V, isOpen_univ,
        hV.preimage continuous_uliftUp, fun _ => trivial, fun _ => hzV, fun z a _ c => ?_⟩
      have hz2 : 0 < z.weight true := by
        have := (abs_lt.1 a).1
        linarith
      exact ⟨hz2, c hz0 hz2⟩

/-- **Basic neighborhoods in the join**, conversely to `exists_of_mem_nhds`. -/
theorem basic_mem_nhds (z₀ : MilnorJoinPair X Y) {ε : ℝ} (hε : 0 < ε) {V : Set X} {W : Set Y}
    (hV : IsOpen V) (hW : IsOpen W) (h1 : ∀ h, z₀.fst h ∈ V) (h2 : ∀ h, z₀.snd h ∈ W) :
    {z : MilnorJoinPair X Y | |z.weight true - z₀.weight true| < ε ∧
      (0 < 1 - z₀.weight true → ∃ h, z.fst h ∈ V) ∧ (0 < z₀.weight true → ∃ h, z.snd h ∈ W)} ∈
        𝓝 z₀ := by
  have hw : Continuous fun z : MilnorJoinPair X Y => |z.weight true - z₀.weight true| :=
    ((IndexedMilnorJoin.continuous_weight true).sub continuous_const).abs
  have h0 : |z₀.weight true - z₀.weight true| < ε := by rwa [sub_self, abs_zero]
  rw [ofPred_and, ofPred_and]
  refine inter_mem ((isOpen_lt hw continuous_const).mem_nhds h0) (inter_mem ?_ ?_)
  · by_cases h : 0 < 1 - z₀.weight true
    · exact mem_of_superset ((isOpen_fst hV).mem_nhds ⟨h, h1 h⟩) fun z hz _ => hz
    · exact univ_mem' fun z h' => absurd h' h
  · by_cases h : 0 < z₀.weight true
    · exact mem_of_superset ((isOpen_snd hW).mem_nhds ⟨h, h2 h⟩) fun z hz _ => hz
    · exact univ_mem' fun z h' => absurd h' h

/-- The join of two continuous maps is continuous. -/
theorem continuous_map {f : X → X'} {g : Y → Y'} (hf : Continuous f) (hg : Continuous g) :
    Continuous (map f g) :=
  continuous_pair (IndexedMilnorJoin.continuous_weight true) (hf.comp continuous_fst)
    (hg.comp continuous_snd)

omit [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y'] in
theorem map_surjective {f : X → X'} {g : Y → Y'} (hf : Surjective f) (hg : Surjective g) :
    Surjective (map f g) := fun z =>
  ⟨pair (z.weight true) (z.nonneg true) (z.weight_le_one true)
    (fun h => surjInv hf (z.fst h)) fun h => surjInv hg (z.snd h),
    ext' rfl (fun _ _ => surjInv_eq hf _) fun _ _ => surjInv_eq hg _⟩

/-- **The join of two open surjections is open.** -/
theorem isOpenMap_map {f : X → X'} {g : Y → Y'} (hf : IsOpenMap f) (hg : IsOpenMap g)
    (hf' : Surjective f) (hg' : Surjective g) : IsOpenMap (map f g) := by
  classical
  refine IsOpenMap.of_nhds_le fun z₀ S hS => ?_
  obtain ⟨ε, hε, V, W, hV, hW, h1, h2, h⟩ := exists_of_mem_nhds (mem_map.1 hS)
  refine mem_of_superset (basic_mem_nhds (map f g z₀) hε (hf V hV) (hg W hW)
    (fun a => ⟨_, h1 a, rfl⟩) fun a => ⟨_, h2 a, rfl⟩) ?_
  rintro z ⟨hz, hzV, hzW⟩
  -- lift the coordinates of `z` into `V` and `W`
  have hx : ∀ a : 0 < 1 - z.weight true, ∃ x, f x = z.fst a ∧ (0 < 1 - z₀.weight true → x ∈ V) :=
    fun a => by
      by_cases b : 0 < 1 - z₀.weight true
      · obtain ⟨_, x, hxV, hx⟩ := hzV b
        exact ⟨x, hx, fun _ => hxV⟩
      · obtain ⟨x, hx⟩ := hf' (z.fst a)
        exact ⟨x, hx, fun b' => absurd b' b⟩
  have hy : ∀ a : 0 < z.weight true, ∃ y, g y = z.snd a ∧ (0 < z₀.weight true → y ∈ W) :=
    fun a => by
      by_cases b : 0 < z₀.weight true
      · obtain ⟨_, y, hyW, hy⟩ := hzW b
        exact ⟨y, hy, fun _ => hyW⟩
      · obtain ⟨y, hy⟩ := hg' (z.snd a)
        exact ⟨y, hy, fun b' => absurd b' b⟩
  choose x hx hxV using hx
  choose y hy hyW using hy
  have hS' := h (pair (z.weight true) (z.nonneg true) (z.weight_le_one true) x y) hz
    (fun b a => hxV a b) fun b a => hyW a b
  have : map f g (pair (z.weight true) (z.nonneg true) (z.weight_le_one true) x y) = z :=
    ext' rfl (fun a _ => hx a) fun a _ => hy a
  exact this ▸ hS'

end Topology

/-! ### Metrizability -/

section Metrizable

/-- The weights `1 - t, t, 0, 0, …`. -/
def natWeight (t : ℝ) : ℕ → ℝ
  | 0 => 1 - t
  | 1 => t
  | _ + 2 => 0

theorem support_natWeight_subset (t : ℝ) : support (natWeight t) ⊆ ({0, 1} : Finset ℕ) := by
  intro n hn
  match n with
  | 0 => simp
  | 1 => simp
  | n + 2 => exact absurd rfl hn

/-- **The join in a countable join**: `X * Y → *_{n ∈ ℕ} (X ⊔ Y)`,
`((1 - t) x, t y) ↦ ((1 - t) x, t y, 0, 0, …)`. -/
def toMilnorJoin (z : MilnorJoinPair X Y) : MilnorJoin (X ⊕ Y) where
  weight := natWeight (z.weight true)
  nonneg n := by
    match n with
    | 0 => exact sub_nonneg.2 (z.weight_le_one true)
    | 1 => exact z.nonneg true
    | n + 2 => exact le_rfl
  finite := (Finset.finite_toSet _).subset (support_natWeight_subset _)
  sum := by
    have h : HasSum (natWeight (z.weight true))
        (∑ n ∈ ({0, 1} : Finset ℕ), natWeight (z.weight true) n) :=
      hasSum_sum_of_ne_finset_zero fun n hn =>
        by_contra fun h => hn (support_natWeight_subset _ h)
    have h1 : ∑ n ∈ ({0, 1} : Finset ℕ), natWeight (z.weight true) n = 1 := by
      rw [Finset.sum_pair zero_ne_one]
      exact sub_add_cancel _ _
    rwa [h1] at h
  label n := match n with
    | 0 => fun h => .inl (z.fst h)
    | 1 => fun h => .inr (z.snd h)
    | _ + 2 => fun h => absurd h (lt_irrefl _)

theorem toMilnorJoin_injective : Injective (toMilnorJoin (X := X) (Y := Y)) := by
  intro z z' h
  have hw : z.weight true = z'.weight true := congrArg (fun x => MilnorJoin.weight x 1) h
  have hl : ∀ (n : ℕ) (x x' : MilnorJoin (X ⊕ Y)) (_ : x = x') (a : 0 < x.weight n)
      (a' : 0 < x'.weight n), x.label n a = x'.label n a' := by
    rintro n x _ rfl a a'
    rfl
  exact ext' hw (fun a a' => Sum.inl_injective (hl 0 _ _ h a a'))
    fun a a' => Sum.inr_injective (hl 1 _ _ h a a')

variable [TopologicalSpace X] [TopologicalSpace Y]

theorem continuous_toMilnorJoin : Continuous (toMilnorJoin (X := X) (Y := Y)) := by
  have hw := IndexedMilnorJoin.continuous_weight (X := pairFamily X Y) true
  refine MilnorJoin.continuous (fun n => ?_) fun n => ?_
  · match n with
    | 0 => exact continuous_const.sub hw
    | 1 => exact hw
    | n + 2 => exact continuous_const
  · match n with
    | 0 => exact continuous_inl.comp continuous_fst
    | 1 => exact continuous_inr.comp continuous_snd
    | n + 2 =>
      have : IsEmpty {z : MilnorJoinPair X Y // 0 < (toMilnorJoin z).weight (n + 2)} :=
        ⟨fun z => lt_irrefl _ z.2⟩
      exact continuous_of_const fun z => isEmptyElim z

theorem isEmbedding_toMilnorJoin : IsEmbedding (toMilnorJoin (X := X) (Y := Y)) := by
  refine ⟨isInducing_iff_nhds.2 fun z₀ => le_antisymm
    (continuous_toMilnorJoin.tendsto z₀).le_comap fun S hS => ?_, toMilnorJoin_injective⟩
  obtain ⟨ε, hε, V, W, hV, hW, h1, h2, h⟩ := exists_of_mem_nhds hS
  have hlab : ∀ (n : ℕ) {U : Set (X ⊕ Y)}, IsOpen U →
      IsOpen {x : MilnorJoin (X ⊕ Y) | ∃ h : 0 < x.weight n, x.label n h ∈ U} := fun n U hU =>
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨n, .inr ⟨U, hU, rfl⟩⟩
  have hA : {x : MilnorJoin (X ⊕ Y) | |x.weight 1 - z₀.weight true| < ε} ∈
      𝓝 (toMilnorJoin z₀) := by
    refine (isOpen_lt ((MilnorJoin.continuous_weight 1).sub continuous_const).abs
      continuous_const).mem_nhds ?_
    change |z₀.weight true - z₀.weight true| < ε
    rwa [sub_self, abs_zero]
  have hB : {x : MilnorJoin (X ⊕ Y) | 0 < 1 - z₀.weight true →
      ∃ h : 0 < x.weight 0, x.label 0 h ∈ Sum.inl '' V} ∈ 𝓝 (toMilnorJoin z₀) := by
    by_cases a : 0 < 1 - z₀.weight true
    · exact mem_of_superset ((hlab 0 (isOpenMap_inl V hV)).mem_nhds
        ⟨a, _, h1 a, rfl⟩) fun x hx _ => hx
    · exact univ_mem' fun x a' => absurd a' a
  have hC : {x : MilnorJoin (X ⊕ Y) | 0 < z₀.weight true →
      ∃ h : 0 < x.weight 1, x.label 1 h ∈ Sum.inr '' W} ∈ 𝓝 (toMilnorJoin z₀) := by
    by_cases a : 0 < z₀.weight true
    · exact mem_of_superset ((hlab 1 (isOpenMap_inr W hW)).mem_nhds
        ⟨a, _, h2 a, rfl⟩) fun x hx _ => hx
    · exact univ_mem' fun x a' => absurd a' a
  refine mem_comap.2 ⟨_, inter_mem hA (inter_mem hB hC), ?_⟩
  rintro z ⟨hzA, hzB, hzC⟩
  refine h z hzA (fun a b => ?_) fun a b => ?_
  · obtain ⟨_, x, hx, he⟩ := hzB a
    exact Sum.inl_injective he ▸ hx
  · obtain ⟨_, y, hy, he⟩ := hzC a
    exact Sum.inr_injective he ▸ hy

/-- **The join of two metrizable spaces is metrizable.** -/
instance metrizableSpace [TopologicalSpace.MetrizableSpace X]
    [TopologicalSpace.MetrizableSpace Y] :
    TopologicalSpace.MetrizableSpace (MilnorJoinPair X Y) := by
  have : TopologicalSpace.MetrizableSpace (X ⊕ Y) := by
    let _ := TopologicalSpace.metrizableSpaceMetric X
    let _ := TopologicalSpace.metrizableSpaceMetric Y
    let _ : MetricSpace (X ⊕ Y) := Metric.metricSpaceSum
    infer_instance
  have := MilnorJoin.metrizableSpace (X ⊕ Y)
  exact isEmbedding_toMilnorJoin.metrizableSpace

end Metrizable

/-! ### Contractibility -/

section Contractible

variable [TopologicalSpace X] [TopologicalSpace Y]

/-- The homotopy `((1 - t) x, t y) ↦ ((1 - t) H_s(x), t y)`. -/
def moveFst (H : C(I × X, X)) (p : I × MilnorJoinPair X Y) : MilnorJoinPair X Y :=
  pair (p.2.weight true) (p.2.nonneg true) (p.2.weight_le_one true)
    (fun h => H (p.1, p.2.fst h)) p.2.snd

theorem continuous_moveFst (H : C(I × X, X)) : Continuous (moveFst (Y := Y) H) := by
  refine continuous_pair ((IndexedMilnorJoin.continuous_weight true).comp _root_.continuous_snd)
    ?_ ?_
  · have h : Continuous fun p : {p : I × MilnorJoinPair X Y // 0 < 1 - p.2.weight true} =>
        p.1.2.fst p.2 :=
      continuous_fst.comp (f := fun p : {p : I × MilnorJoinPair X Y // 0 < 1 - p.2.weight true} =>
        (⟨p.1.2, p.2⟩ : {z : MilnorJoinPair X Y // 0 < 1 - z.weight true}))
      ((_root_.continuous_snd.comp continuous_subtype_val).subtype_mk _)
    exact H.continuous.comp
      ((_root_.continuous_fst.comp continuous_subtype_val).prodMk h)
  · exact continuous_snd.comp (f := fun p : {p : I × MilnorJoinPair X Y // 0 < p.2.weight true} =>
      (⟨p.1.2, p.2⟩ : {z : MilnorJoinPair X Y // 0 < z.weight true}))
      ((_root_.continuous_snd.comp continuous_subtype_val).subtype_mk _)

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem one_sub_mul_mem (s : I) (z : MilnorJoinPair X Y) :
    0 ≤ (1 - (s : ℝ)) * z.weight true ∧ (1 - (s : ℝ)) * z.weight true ≤ 1 :=
  ⟨mul_nonneg (sub_nonneg.2 s.2.2) (z.nonneg true),
    (mul_le_of_le_one_left (z.nonneg true) (by linarith [s.2.1])).trans (z.weight_le_one true)⟩

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem pos_of_one_sub_mul_pos {s : I} {z : MilnorJoinPair X Y}
    (h : 0 < (1 - (s : ℝ)) * z.weight true) : 0 < z.weight true :=
  (z.nonneg true).lt_of_ne fun h0 => by
    rw [← h0, mul_zero] at h
    exact lt_irrefl _ h

/-- The homotopy `((1 - t) x₀, t y) ↦ ((1 - (1 - s) t) x₀, (1 - s) t y)` of the cone on `Y` with
vertex `x₀`. -/
def shrinkSnd (x₀ : X) (p : I × MilnorJoinPair X Y) : MilnorJoinPair X Y :=
  pair ((1 - (p.1 : ℝ)) * p.2.weight true) (one_sub_mul_mem p.1 p.2).1 (one_sub_mul_mem p.1 p.2).2
    (fun _ => x₀) fun h => p.2.snd (pos_of_one_sub_mul_pos h)

theorem continuous_shrinkSnd (x₀ : X) : Continuous (shrinkSnd (Y := Y) x₀) := by
  refine continuous_pair ((continuous_const.sub
    (continuous_subtype_val.comp _root_.continuous_fst)).mul
      ((IndexedMilnorJoin.continuous_weight true).comp _root_.continuous_snd)) continuous_const ?_
  exact continuous_snd.comp
    (f := fun p : {p : I × MilnorJoinPair X Y // 0 < (1 - (p.1 : ℝ)) * p.2.weight true} =>
      (⟨p.1.2, pos_of_one_sub_mul_pos p.2⟩ : {z : MilnorJoinPair X Y // 0 < z.weight true}))
      ((_root_.continuous_snd.comp continuous_subtype_val).subtype_mk _)

/-- **The join with a contractible space is contractible.** -/
theorem contractibleSpace [ContractibleSpace X] : ContractibleSpace (MilnorJoinPair X Y) := by
  obtain ⟨x₀, ⟨H⟩⟩ := (contractible_iff_id_nullhomotopic X).1 inferInstance
  let mid : C(MilnorJoinPair X Y, MilnorJoinPair X Y) :=
    ⟨fun z => moveFst H.toContinuousMap (1, z),
      (continuous_moveFst _).comp (continuous_const.prodMk continuous_id)⟩
  let c : MilnorJoinPair X Y := pair 0 le_rfl zero_le_one (fun _ => x₀) fun h => absurd h
    (lt_irrefl _)
  let F₁ : (ContinuousMap.id (MilnorJoinPair X Y)).Homotopy mid :=
    { toFun := moveFst H.toContinuousMap
      continuous_toFun := continuous_moveFst _
      map_zero_left := fun z => ext' rfl (fun h _ => H.apply_zero (z.fst h)) fun _ _ => rfl
      map_one_left := fun _ => rfl }
  let F₂ : mid.Homotopy (ContinuousMap.const _ c) :=
    { toFun := shrinkSnd x₀
      continuous_toFun := continuous_shrinkSnd x₀
      map_zero_left := fun z => by
        refine ext' ?_ (fun h h' => (H.apply_one (z.fst h')).symm) fun _ _ => rfl
        change (1 - ((0 : I) : ℝ)) * z.weight true = z.weight true
        rw [Set.Icc.coe_zero, sub_zero, one_mul]
      map_one_left := fun z => by
        have h0 : (1 - ((1 : I) : ℝ)) * z.weight true = 0 := by
          rw [Set.Icc.coe_one, sub_self, zero_mul]
        exact ext' h0 (fun _ _ => rfl) fun _ h' => absurd h' (lt_irrefl _) }
  exact (contractible_iff_id_nullhomotopic _).2 ⟨c, ⟨F₁.trans F₂⟩⟩

end Contractible

end TopComb.MilnorJoinPair
