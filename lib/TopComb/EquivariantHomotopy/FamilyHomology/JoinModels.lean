module

public import TopComb.EquivariantHomotopy.FamilyHomology.JoinRetraction
public import TopComb.EquivariantHomotopy.FamilyHomology.Models

/-!
# Contractibility of joins with respect to subgroups

Let `K` be a subgroup of `G`. A `G`-space `Y` is *`K`-contractible* (`SubgroupContractible K Y`) if
the identity of `Y` is `K`-homotopic to a constant map.

* `subgroupContractible_of_homotopic`: `Y` is `K`-contractible if there is a `G`-map `G/K → Y` and
  all `G`-maps `G/K × Y → Y` are `G`-homotopic; so `E(𝔉)` is `K`-contractible for `K ∈ 𝔉`, and
  Milnor's join of copies of `G/H` is `K`-contractible for the conjugates `K` of `H`;
* `SubgroupContractible.join_right`, `SubgroupContractible.join_left`: the join `A * B` is
  `K`-contractible if `A` or `B` is;
* `isFamilyClassifying_iff_contractible`: **characterization of `E(𝔉)`**: an `𝔉`-numerable
  `G`-space is a classifying space for `𝔉` if and only if it is `K`-contractible for all `K ∈ 𝔉`.
-/

@[expose] public section

noncomputable section

open Set Function unitInterval Topology

namespace TopComb

universe u v w

variable {G : Type v} [Group G]

/-- The `G`-space `Y` is `K`-contractible for the subgroup `K` if its identity is `K`-homotopic to a
constant map. -/
def SubgroupContractible (K : Subgroup G) (Y : Type*) [TopologicalSpace Y] [MulAction G Y] : Prop :=
  ∃ (y₀ : Y) (k : C(I × Y, Y)), (∀ t, ∀ a ∈ K, ∀ y, k (t, a • y) = a • k (t, y)) ∧
    (∀ y, k (0, y) = y) ∧ ∀ y, k (1, y) = y₀

namespace SubgroupContractible

variable {K : Subgroup G} {Y : Type*} [TopologicalSpace Y] [MulAction G Y]

theorem smul_eq {y₀ : Y} {k : C(I × Y, Y)} (hk : ∀ t, ∀ a ∈ K, ∀ y, k (t, a • y) = a • k (t, y))
    (h1 : ∀ y, k (1, y) = y₀) {a : G} (ha : a ∈ K) : a • y₀ = y₀ := by
  have h := hk 1 a ha y₀
  rw [h1, h1] at h
  exact h.symm

/-- Two homotopies through `K`-maps, from the identity to `m` and from `m` to a constant map, show
that `Y` is `K`-contractible. -/
theorem trans {m : Y → Y} {y₀ : Y} (k l : C(I × Y, Y))
    (hk : ∀ t, ∀ a ∈ K, ∀ y, k (t, a • y) = a • k (t, y))
    (hl : ∀ t, ∀ a ∈ K, ∀ y, l (t, a • y) = a • l (t, y)) (hk0 : ∀ y, k (0, y) = y)
    (hk1 : ∀ y, k (1, y) = m y) (hl0 : ∀ y, l (0, y) = m y) (hl1 : ∀ y, l (1, y) = y₀) :
    SubgroupContractible K Y := by
  let f : C(Y, Y) := ⟨fun y => k (1, y), by fun_prop⟩
  let P : ContinuousMap.Homotopy (ContinuousMap.id Y) f := ⟨k, hk0, fun _ => rfl⟩
  let Q : ContinuousMap.Homotopy f (ContinuousMap.const Y y₀) :=
    ⟨l, fun y => (hl0 y).trans (hk1 y).symm, hl1⟩
  refine ⟨y₀, (P.trans Q).toContinuousMap, fun t a ha y => ?_, (P.trans Q).apply_zero,
    (P.trans Q).apply_one⟩
  change (P.trans Q) (t, a • y) = a • (P.trans Q) (t, y)
  rw [ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · exact hk _ a ha y
  · exact hl _ a ha y

variable {A : Type u} {B : Type w} [TopologicalSpace A] [TopologicalSpace B] [MulAction G A]
  [MulAction G B]

/-- The join `A * B` is `K`-contractible if `B` is. -/
theorem join_right (h : SubgroupContractible K B) :
    SubgroupContractible K (MilnorJoinPair A B) := by
  obtain ⟨b₀, k, hk, hk0, hk1⟩ := h
  have hb₀ : ∀ a ∈ K, a • b₀ = b₀ := fun a ha => smul_eq hk hk1 ha
  have hw : Continuous fun q : I × MilnorJoinPair A B => q.2.weight true :=
    (IndexedMilnorJoin.continuous_weight true).comp continuous_snd
  -- the weight `s + (1 - s) t`
  have hs0 (t : I) (z : MilnorJoinPair A B) :
      0 ≤ z.weight true + (1 - z.weight true) * t :=
    add_nonneg (z.nonneg true) (mul_nonneg (sub_nonneg.2 (z.weight_le_one true)) t.2.1)
  have hs1 (t : I) (z : MilnorJoinPair A B) : z.weight true + (1 - z.weight true) * t ≤ 1 := by
    nlinarith [z.weight_le_one true, t.2.2, sub_nonneg.2 (z.weight_le_one true)]
  have hs2 (t : I) (z : MilnorJoinPair A B)
      (h : 0 < 1 - (z.weight true + (1 - z.weight true) * t)) : 0 < 1 - z.weight true := by
    refine (sub_nonneg.2 (z.weight_le_one true)).lt_of_ne fun h' => h.ne' ?_
    rw [← h', zero_mul, add_zero]
    exact h'.symm
  refine trans (m := fun z => MilnorJoinPair.pair (z.weight true) (z.nonneg true)
      (z.weight_le_one true) z.fst fun _ => b₀)
    (y₀ := MilnorJoinPair.pair 1 zero_le_one le_rfl (fun h => absurd h (by norm_num)) fun _ => b₀)
    ⟨fun q => MilnorJoinPair.pair (q.2.weight true) (q.2.nonneg true) (q.2.weight_le_one true)
      q.2.fst fun h => k (q.1, q.2.snd h), MilnorJoinPair.continuous_pair hw
        (MilnorJoinPair.continuous_fst.comp (f := fun q : {q : I × MilnorJoinPair A B //
          0 < 1 - q.2.weight true} => (⟨q.1.2, q.2⟩ : {z : MilnorJoinPair A B //
            0 < 1 - z.weight true})) (by fun_prop))
        (k.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
          (MilnorJoinPair.continuous_snd.comp (f := fun q : {q : I × MilnorJoinPair A B //
            0 < q.2.weight true} => (⟨q.1.2, q.2⟩ : {z : MilnorJoinPair A B //
              0 < z.weight true})) (by fun_prop))))⟩
    ⟨fun q => MilnorJoinPair.pair _ (hs0 q.1 q.2) (hs1 q.1 q.2)
      (fun h => q.2.fst (hs2 _ _ h)) fun _ => b₀, MilnorJoinPair.continuous_pair
        (hw.add ((continuous_const.sub hw).mul (continuous_subtype_val.comp continuous_fst)))
        (MilnorJoinPair.continuous_fst.comp (f := fun q : {q : I × MilnorJoinPair A B //
          0 < 1 - (q.2.weight true + (1 - q.2.weight true) * q.1)} =>
            (⟨q.1.2, hs2 _ _ q.2⟩ : {z : MilnorJoinPair A B // 0 < 1 - z.weight true}))
          (by fun_prop)) continuous_const⟩
    (fun t a ha z => ?_) (fun t a ha z => ?_) (fun z => ?_) (fun z => ?_) (fun z => ?_) fun z => ?_
  · exact MilnorJoinPair.ext' rfl (fun _ _ => rfl) fun h _ => hk t a ha (z.snd h)
  · exact MilnorJoinPair.ext' rfl (fun _ _ => rfl) fun h _ => (hb₀ a ha).symm
  · exact MilnorJoinPair.ext' rfl (fun _ _ => rfl) fun h _ => hk0 _
  · exact MilnorJoinPair.ext' rfl (fun _ _ => rfl) fun h _ => hk1 _
  · refine MilnorJoinPair.ext' ?_ (fun _ _ => rfl) fun h _ => rfl
    change z.weight true + (1 - z.weight true) * ((0 : I) : ℝ) = z.weight true
    simp
  · refine MilnorJoinPair.ext' ?_ (fun _ h => absurd h ?_) fun h _ => rfl
    · change z.weight true + (1 - z.weight true) * ((1 : I) : ℝ) = 1
      simp
    · change ¬ (0 : ℝ) < 1 - 1
      norm_num

/-- The join `A * B` is `K`-contractible if `A` is. -/
theorem join_left (h : SubgroupContractible K A) :
    SubgroupContractible K (MilnorJoinPair A B) := by
  obtain ⟨a₀, k, hk, hk0, hk1⟩ := h
  have ha₀ : ∀ a ∈ K, a • a₀ = a₀ := fun a ha => smul_eq hk hk1 ha
  have hw : Continuous fun q : I × MilnorJoinPair A B => q.2.weight true :=
    (IndexedMilnorJoin.continuous_weight true).comp continuous_snd
  -- the weight `s (1 - t)`
  have hs0 (t : I) (z : MilnorJoinPair A B) : 0 ≤ z.weight true * (1 - t) :=
    mul_nonneg (z.nonneg true) (sub_nonneg.2 t.2.2)
  have hs1 (t : I) (z : MilnorJoinPair A B) : z.weight true * (1 - t) ≤ 1 :=
    (mul_le_of_le_one_right (z.nonneg true) (by linarith [t.2.1])).trans (z.weight_le_one true)
  have hs2 (t : I) (z : MilnorJoinPair A B) (h : 0 < z.weight true * (1 - t)) :
      0 < z.weight true := pos_of_mul_pos_left h (sub_nonneg.2 t.2.2)
  refine trans (m := fun z => MilnorJoinPair.pair (z.weight true) (z.nonneg true)
      (z.weight_le_one true) (fun _ => a₀) z.snd)
    (y₀ := MilnorJoinPair.pair 0 le_rfl zero_le_one (fun _ => a₀) fun h => absurd h (lt_irrefl _))
    ⟨fun q => MilnorJoinPair.pair (q.2.weight true) (q.2.nonneg true) (q.2.weight_le_one true)
      (fun h => k (q.1, q.2.fst h)) q.2.snd, MilnorJoinPair.continuous_pair hw
        (k.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
          (MilnorJoinPair.continuous_fst.comp (f := fun q : {q : I × MilnorJoinPair A B //
            0 < 1 - q.2.weight true} => (⟨q.1.2, q.2⟩ : {z : MilnorJoinPair A B //
              0 < 1 - z.weight true})) (by fun_prop))))
        (MilnorJoinPair.continuous_snd.comp (f := fun q : {q : I × MilnorJoinPair A B //
          0 < q.2.weight true} => (⟨q.1.2, q.2⟩ : {z : MilnorJoinPair A B //
            0 < z.weight true})) (by fun_prop))⟩
    ⟨fun q => MilnorJoinPair.pair _ (hs0 q.1 q.2) (hs1 q.1 q.2) (fun _ => a₀)
      fun h => q.2.snd (hs2 _ _ h), MilnorJoinPair.continuous_pair
        (hw.mul (continuous_const.sub (continuous_subtype_val.comp continuous_fst)))
        continuous_const
        (MilnorJoinPair.continuous_snd.comp (f := fun q : {q : I × MilnorJoinPair A B //
          0 < q.2.weight true * (1 - q.1)} =>
            (⟨q.1.2, hs2 _ _ q.2⟩ : {z : MilnorJoinPair A B // 0 < z.weight true}))
          (by fun_prop))⟩
    (fun t a ha z => ?_) (fun t a ha z => ?_) (fun z => ?_) (fun z => ?_) (fun z => ?_) fun z => ?_
  · exact MilnorJoinPair.ext' rfl (fun h _ => hk t a ha (z.fst h)) fun _ _ => rfl
  · exact MilnorJoinPair.ext' rfl (fun _ _ => (ha₀ a ha).symm) fun _ _ => rfl
  · exact MilnorJoinPair.ext' rfl (fun h _ => hk0 _) fun _ _ => rfl
  · exact MilnorJoinPair.ext' rfl (fun h _ => hk1 _) fun _ _ => rfl
  · refine MilnorJoinPair.ext' ?_ (fun _ _ => rfl) fun h _ => rfl
    change z.weight true * (1 - ((0 : I) : ℝ)) = z.weight true
    simp
  · refine MilnorJoinPair.ext' ?_ (fun _ _ => rfl) fun _ h => absurd h (lt_irrefl _)
    change z.weight true * (1 - ((1 : I) : ℝ)) = 0
    simp

end SubgroupContractible

variable [TopologicalSpace G]

/-- `Y` is `K`-contractible if there is a `G`-map `G/K → Y` and all `G`-maps `G/K × Y → Y` are
`G`-homotopic. -/
theorem subgroupContractible_of_homotopic {K : Subgroup G} {Y : Type*} [TopologicalSpace Y]
    [MulAction G Y] (i : EquivariantMap G (G ⧸ K) Y)
    (h : ∀ f g : EquivariantMap G ((G ⧸ K) × Y) Y, EquivariantHomotopic f g) :
    SubgroupContractible K Y := by
  obtain ⟨F⟩ := h ⟨⟨fun p => p.2, continuous_snd⟩, fun _ _ => rfl⟩
    ⟨⟨fun p => i p.1, i.continuous.comp continuous_fst⟩, fun g p => i.map_smul g p.1⟩
  refine ⟨i ((1 : G) : G ⧸ K), ⟨fun p => F (p.1, (((1 : G) : G ⧸ K), p.2)),
    F.continuous.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))⟩,
    fun t a ha y => ?_, fun y => F.apply_zero _, fun y => F.apply_one _⟩
  have h1 : a • ((1 : G) : G ⧸ K) = ((1 : G) : G ⧸ K) :=
    QuotientGroup.eq.2 (by simpa using K.inv_mem ha)
  refine Eq.trans ?_ (F.map_smul t a (((1 : G) : G ⧸ K), y))
  exact congrArg (fun z => F (t, (z, a • y))) h1.symm

/-- Milnor's join `L * L * ⋯` is `K`-contractible if there is a `G`-map `G/K → L`. -/
theorem subgroupContractible_milnorJoin {K : Subgroup G} {L : Type*} [TopologicalSpace L]
    [MulAction G L] (i : EquivariantMap G (G ⧸ K) (MilnorJoin L)) :
    SubgroupContractible K (MilnorJoin L) :=
  subgroupContractible_of_homotopic i equivariantHomotopic_of_milnorJoin

variable [IsTopologicalGroup G]

omit [IsTopologicalGroup G] in
/-- A classifying space for `𝔉` is `K`-contractible for every `K ∈ 𝔉`. -/
theorem IsFamilyClassifying.subgroupContractible {𝔉 : Set (Subgroup G)} {Y : Type v}
    [TopologicalSpace Y] [MulAction G Y] (hY : IsFamilyClassifying 𝔉 Y) {K : Subgroup G}
    (hK : K ∈ 𝔉) : SubgroupContractible K Y :=
  let ⟨i⟩ := hY.nonempty_map (isFamilyNumerable_quotient (G := G) hK)
  subgroupContractible_of_homotopic i hY.equivariantHomotopic

/-- **Characterization of classifying spaces.** An `𝔉`-numerable `G`-space `Y` is a classifying
space for the family `𝔉` if and only if it is `K`-contractible for every `K ∈ 𝔉`. -/
theorem isFamilyClassifying_iff_contractible {𝔉 : Set (Subgroup G)} {Y : Type v}
    [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] (hY : IsFamilyNumerable 𝔉 Y) :
    IsFamilyClassifying 𝔉 Y ↔ ∀ K ∈ 𝔉, SubgroupContractible K Y :=
  ⟨fun h _ hK => h.subgroupContractible hK, isClassifying_of_contraction hY⟩

/-- If `Y` is `K`-contractible for every `K ∈ 𝔉`, it has a contraction with parameters in every
`𝔉`-numerable `G`-space `B`. -/
theorem exists_parametricContraction {𝔉 : Set (Subgroup G)} {Y : Type u} [TopologicalSpace Y]
    [MulAction G Y] [ContinuousSMul G Y] (hY : ∀ K ∈ 𝔉, SubgroupContractible K Y) {B : Type w}
    [TopologicalSpace B] [MulAction G B] (hB : IsFamilyNumerable 𝔉 B) :
    Nonempty (ParametricContraction G B Y) := by
  obtain ⟨F, hFG, hF0, hF1, -⟩ := exists_classifying_contraction (𝔉 := 𝔉) (Y := Y) ⊤ fun K hK => by
    obtain ⟨y₀, k, h1, h2, h3⟩ := hY K hK
    exact ⟨y₀, k, h1, h2, h3, fun _ _ _ => trivial⟩
  let p := hB.classifyingMap
  refine ⟨⟨⟨fun q => F (q.1, p q.2.1, q.2.2), F.continuous.comp (continuous_fst.prodMk
    ((p.continuous.comp (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd)))⟩, fun g t b y => ?_, fun b y => hF0 _ _,
        fun b y y' => hF1 _ _ _⟩⟩
  exact (congrArg (fun z => F (t, z, g • y)) (p.map_smul g b)).trans (hFG g t _ y)

end TopComb
