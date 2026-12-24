module

public import TopComb.EquivariantHomotopy.FamilyHomology.FixedPointBijection
public import TopComb.EquivariantHomotopy.FamilyHomology.JoinModels
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Classifying spaces of unions of two families

Let `G` be a compact Lie group and let `𝔉₁`, `𝔉` be families of closed subgroups, closed under
conjugation and passage to closed subgroups. Let the `G`-space `P` be the union of closed
`G`-subspaces `A₁` and `A₂` which are classifying spaces for `𝔉₁` and `𝔉`, such that `A₁ ∩ A₂` is a
classifying space for `𝔉₁ ∩ 𝔉` and its inclusions in `A₁` and `A₂` are closed `G`-cofibrations. Then
`P` is a classifying space for `𝔉₁ ∪ 𝔉` (`isFamilyClassifying_union`); compare T. tom Dieck,
*Transformation Groups* (de Gruyter, 1987), (II.7.8), Exercise 1.

* `IsGCofibration.exists_strong_halo`: a closed `G`-cofibration `A ⊆ X` is a strong neighbourhood
  deformation retract;
* `IsFamilyNumerable.restrict`: an `𝔉`-numerable `G`-space is numerable as an `H`-space for the
  subgroups of `H` which belong to `𝔉`;
* `isFamilyNumerable_of_countable_cover`: numerability is detected by a countable cover by the
  positive sets of invariant functions;
* `exists_strong_deformation`: strong deformation retracts of `H`-contractible spaces;
* `subgroupContractible_union`: the `H`-contractibility of a union.
-/

@[expose] public section

noncomputable section

open Set Function unitInterval Topology MulAction

namespace TopComb

universe u v

section Halo

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- A closed `G`-cofibration `A ⊆ X` is a strong neighbourhood deformation retract: there are an
invariant function `u ≥ 0` with `u = 0` on `A` and a `G`-homotopy of `X` relative to `A` which
starts with the identity and moves the points with `u < 1` into `A`. -/
theorem IsGCofibration.exists_strong_halo {X : Type u} [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] {A : SubMulAction G X} (hA : IsGCofibration G (A : Set X)) :
    ∃ (w : C(X, ℝ)) (R : C(I × X, X)), (∀ (g : G) x, w (g • x) = w x) ∧ (∀ x, 0 ≤ w x) ∧
      (∀ x ∈ A, w x = 0) ∧ (∀ t (g : G) x, R (t, g • x) = g • R (t, x)) ∧ (∀ x, R (0, x) = x) ∧
        (∀ t, ∀ x ∈ A, R (t, x) = x) ∧ ∀ x, w x < 1 → R (1, x) ∈ A := by
  obtain ⟨-, -, hext⟩ := hA
  let act : MulAction G I := trivialIntervalAction G
  have : ContinuousSMul G I := ⟨continuous_snd⟩
  let Z : SubMulAction G (I × X) :=
    { carrier := {p | p.1 = 0 ∨ p.2 ∈ A}
      smul_mem' := fun g p hp => hp.imp id fun h => A.smul_mem g h }
  classical
  let φ : I × X → Z := fun p => if h : p.2 ∈ A then ⟨p, Or.inr h⟩ else ⟨(0, p.2), Or.inl rfl⟩
  have hφ : ∀ t x, x ∈ A → (φ (t, x)).1 = (t, x) := fun t x h => by
    change (dite _ _ _ : Z).1 = _
    rw [dite_eq_left h]
  have hφc : ContinuousOn φ (univ ×ˢ (A : Set X)) := by
    have : ContinuousOn (fun p : I × X => p) (univ ×ˢ (A : Set X)) := continuousOn_id
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact this.congr fun p hp => hφ p.1 p.2 hp.2
  have hφG : ∀ (g : G) t, ∀ a ∈ A, φ (t, g • a) = g • φ (t, a) := fun g t a ha => by
    refine Subtype.ext ?_
    rw [hφ t _ (A.smul_mem g ha), show (g • φ (t, a)).1 = g • (φ (t, a)).1 from rfl, hφ t a ha]
    rfl
  obtain ⟨Φ, hΦG, hΦ0, hΦA⟩ := hext Z ⟨fun x => ⟨(0, x), Or.inl rfl⟩, by fun_prop⟩ φ
    (fun g x => rfl) hφc hφG fun a ha => Subtype.ext (hφ 0 a ha)
  refine ⟨⟨fun x => 1 - ((Φ (1, x)).1.1 : ℝ), by fun_prop⟩, ⟨fun p => (Φ p).1.2, by fun_prop⟩,
    fun g x => ?_, fun x => sub_nonneg.2 (Φ (1, x)).1.1.2.2, fun x hx => ?_, fun t g x => ?_,
    fun x => ?_, fun t x hx => ?_, fun x hx => ?_⟩
  · change 1 - ((Φ (1, g • x)).1.1 : ℝ) = _
    rw [hΦG]
    rfl
  · change 1 - ((Φ (1, x)).1.1 : ℝ) = 0
    rw [hΦA 1 x hx, hφ 1 x hx]
    simp
  · change (Φ (t, g • x)).1.2 = _
    rw [hΦG]
    rfl
  · change (Φ (0, x)).1.2 = _
    rw [hΦ0]
    rfl
  · change (Φ (t, x)).1.2 = x
    rw [hΦA t x hx, hφ t x hx]
  · refine (Φ (1, x)).2.resolve_left fun h => ?_
    have hx : 1 - ((Φ (1, x)).1.1 : ℝ) < 1 := hx
    rw [h] at hx
    simp at hx

end Halo

section Numerable

variable {G : Type v} [Group G] [TopologicalSpace G]

/-- **Countable covers.** Let `φ_n : X → [0, 1]` be invariant functions such that at each point some
`φ_n` is positive. If the `G`-spaces `φ_n⁻¹ ]0, 1]` are `𝔉`-numerable, then `X` is `𝔉`-numerable. -/
theorem isFamilyNumerable_of_countable_cover {𝔉 : Set (Subgroup G)} {X : Type u}
    [TopologicalSpace X] [MulAction G X] (φ : ℕ → C(X, ℝ)) (h0 : ∀ n x, 0 ≤ φ n x)
    (h1 : ∀ n x, φ n x ≤ 1) (hφ : ∀ n (g : G) x, φ n (g • x) = φ n x)
    (hpos : ∀ x, ∃ n, 0 < φ n x) (h : ∀ n, IsFamilyNumerable 𝔉 (posSet (φ n) (hφ n))) :
    IsFamilyNumerable 𝔉 X := by
  have hle : ∀ n x, ‖(1 / 2 : ℝ) ^ n * φ n x‖ ≤ (1 / 2 : ℝ) ^ n := fun n x => by
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (h0 n x))]
    exact mul_le_of_le_one_right (by positivity) (h1 n x)
  have hsum : ∀ x, Summable fun n => (1 / 2 : ℝ) ^ n * φ n x := fun x =>
    .of_norm_bounded summable_geometric_two fun n => hle n x
  let S : X → ℝ := fun x => ∑' n, (1 / 2 : ℝ) ^ n * φ n x
  have hS : Continuous S :=
    continuous_tsum (fun n => continuous_const.mul (φ n).continuous) summable_geometric_two hle
  have hSpos : ∀ x, 0 < S x := fun x => by
    obtain ⟨n, hn⟩ := hpos x
    exact (hsum x).tsum_pos (fun n => mul_nonneg (by positivity) (h0 n x)) n
      (mul_pos (by positivity) hn)
  have hSG : ∀ (g : G) x, S (g • x) = S x := fun g x => tsum_congr fun n => by rw [hφ]
  refine IsFamilyNumerable.of_posSet
    (fun n => ⟨fun x => (1 / 2 : ℝ) ^ n * φ n x / S x,
      (continuous_const.mul (φ n).continuous).div hS fun x => (hSpos x).ne'⟩)
    (fun n x => div_nonneg (mul_nonneg (by positivity) (h0 n x)) (hSpos x).le) (fun x => ?_)
    (fun n g x => ?_) fun n => ?_
  · have := (hsum x).hasSum.div_const (S x)
    rwa [div_self (hSpos x).ne'] at this
  · change (1 / 2 : ℝ) ^ n * φ n (g • x) / S (g • x) = _
    rw [hφ, hSG]
    rfl
  · have hp (x : X) (hx : 0 < (1 / 2 : ℝ) ^ n * φ n x / S x) : 0 < φ n x := by
      by_contra h'
      have h2 : φ n x = 0 := le_antisymm (not_lt.1 h') (h0 n x)
      rw [h2, mul_zero, zero_div] at hx
      exact lt_irrefl _ hx
    exact (h n).comap ⟨⟨fun x => ⟨x.1, hp x.1 x.2⟩, continuous_subtype_val.subtype_mk _⟩,
      fun _ _ => rfl⟩

/-- The subgroups of `H` which belong to the family `𝔉` of subgroups of `G`. -/
def restrictSubgroupFamily (𝔉 : Set (Subgroup G)) (H : Subgroup G) : Set (Subgroup H) :=
  {K | K.map H.subtype ∈ 𝔉}

/-- A family of closed subgroups of `G`, closed under conjugation and under passage to closed
subgroups. -/
structure IsOpenSubgroupFamily (𝔉 : Set (Subgroup G)) : Prop where
  isClosed : ∀ L ∈ 𝔉, IsClosed (L : Set G)
  conj : ∀ L ∈ 𝔉, ∀ g : G, conjPreimage g L ∈ 𝔉
  of_le : ∀ L ∈ 𝔉, ∀ K : Subgroup G, K ≤ L → IsClosed (K : Set G) → K ∈ 𝔉

/-- **Restriction to a subgroup.** Let `H` be a closed subgroup of the compact Lie group `G`. An
`𝔉`-numerable `G`-space is numerable as an `H`-space for the family of the subgroups of `H` which
belong to `𝔉`. -/
theorem IsFamilyNumerable.restrict [IsTopologicalGroup G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {𝔉 : Set (Subgroup G)}
    (h𝔉 : IsOpenSubgroupFamily 𝔉) {H : Subgroup G} (hH : IsClosed (H : Set G)) {X : Type u}
    [TopologicalSpace X] [MulAction G X] (hX : IsFamilyNumerable 𝔉 X) :
    IsFamilyNumerable (G := H) (restrictSubgroupFamily 𝔉 H) X := by
  obtain ⟨J, U, L, f, t, -, hL, hfc, hfe, htU, hti⟩ := hX
  have : CompactSpace H := isCompact_iff_compactSpace.1 hH.isCompact
  have hHL := isFiniteDimRealLieGroup_subgroup_of_isClosed hG H hH
  refine IsFamilyNumerable.of_posSet (G := H) (fun j => t j) (fun j x => t.nonneg j x)
    (fun x => hasSum_partitionOfUnity t x) (fun j a x => hti j a x) fun j => ?_
  -- the homogeneous space `G/L_j` as an `H`-space
  have : IsClosed (L j : Set G) := h𝔉.isClosed _ (hL j)
  have hq : IsFamilyNumerable (G := H) (restrictSubgroupFamily 𝔉 H) (G ⧸ L j) := by
    refine isFamilyNumerable_of_paracompactSpace hHL fun q => ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hcl : IsClosed ((stabilizer H (g : G ⧸ L j) : Subgroup H) : Set H) :=
      isClosed_stabilizer_of_continuousSMul _
    refine h𝔉.of_le _ (h𝔉.conj _ (hL j) g⁻¹) _ ?_ ?_
    · rintro _ ⟨a, ha, rfl⟩
      have h1 : ((a * g : G) : G ⧸ L j) = (g : G ⧸ L j) := ha
      have h2 := QuotientGroup.eq.1 h1.symm
      simpa [mem_conjPreimage, mul_assoc] using h2
    · rw [Subgroup.coe_map]
      exact hH.isClosedEmbedding_subtypeVal.isClosedMap _ hcl
  have hU (x : X) (hx : 0 < t j x) : x ∈ U j := htU j hx.ne'
  exact hq.comap ⟨⟨fun x => f j ⟨x.1, hU x.1 x.2⟩,
    (hfc j).comp (continuous_subtype_val.subtype_mk _)⟩, fun a x => hfe j a ⟨x.1, hU x.1 x.2⟩⟩

omit [TopologicalSpace G] in
/-- Contractibility for a subgroup `K` of `H` does not depend on the ambient group. -/
theorem SubgroupContractible.restrict {H : Subgroup G} {K : Subgroup H} {Y : Type*}
    [TopologicalSpace Y] [MulAction G Y] (h : SubgroupContractible (K.map H.subtype) Y) :
    SubgroupContractible (G := H) K Y := by
  obtain ⟨y₀, k, hk, hk0, hk1⟩ := h
  exact ⟨y₀, k, fun t a ha y => hk t a ⟨a, ha, rfl⟩ y, hk0, hk1⟩

end Numerable

section Union

variable {G : Type u} [Group G] {P : Type u} [TopologicalSpace P] [MulAction G P]

/-- The points of the `G`-subspace `B` which belong to `A`. -/
def traceSub (A B : SubMulAction G P) : SubMulAction G B where
  carrier := {x | (x : P) ∈ A}
  smul_mem' g _ hx := A.smul_mem g hx

omit [TopologicalSpace P] in
theorem mem_traceSub {A B : SubMulAction G P} {x : B} : x ∈ traceSub A B ↔ (x : P) ∈ A :=
  Iff.rfl

/-- Concatenation of homotopies: every stage of the new homotopy is a stage of one of the two. -/
theorem exists_concat {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (F F' : C(I × X, Y))
    (h : ∀ x, F (1, x) = F' (0, x)) :
    ∃ K : C(I × X, Y), (∀ x, K (0, x) = F (0, x)) ∧ (∀ x, K (1, x) = F' (1, x)) ∧
      ∀ t, (∃ s, ∀ x, K (t, x) = F (s, x)) ∨ ∃ s, ∀ x, K (t, x) = F' (s, x) := by
  let L : ContinuousMap.Homotopy (⟨fun x => F (0, x), by fun_prop⟩ : C(X, Y))
    ⟨fun x => F (1, x), by fun_prop⟩ := ⟨F, fun _ => rfl, fun _ => rfl⟩
  let L' : ContinuousMap.Homotopy (⟨fun x => F (1, x), by fun_prop⟩ : C(X, Y))
    ⟨fun x => F' (1, x), by fun_prop⟩ := ⟨F', fun x => (h x).symm, fun _ => rfl⟩
  refine ⟨(L.trans L').toContinuousMap, (L.trans L').apply_zero, (L.trans L').apply_one,
    fun t => ?_⟩
  by_cases ht : (t : ℝ) ≤ 1 / 2
  · refine .inl ⟨⟨2 * t, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, ht⟩⟩, fun x => ?_⟩
    refine (ContinuousMap.Homotopy.trans_apply L L' (t, x)).trans ?_
    rw [dite_eq_left ht]
    rfl
  · refine .inr ⟨⟨2 * t - 1, unitInterval.two_mul_sub_one_mem_iff.2
      ⟨(not_le.1 ht).le, t.2.2⟩⟩, fun x => ?_⟩
    refine (ContinuousMap.Homotopy.trans_apply L L' (t, x)).trans ?_
    rw [dite_eq_right ht]
    rfl

/-- **Strong deformation retracts.** Let `A` be a strong neighbourhood deformation retract of `X`,
and let the `H`-spaces `X` and `A` have contractions with parameters in `X`. Then there is an
`H`-homotopy of `X` relative to `A` from the identity to a map with values in `A`. -/
theorem exists_strong_deformation {X : Type*} [TopologicalSpace X] [MulAction G X]
    {A : SubMulAction G X} {H : Subgroup G} [Nonempty A] (Φ : ParametricContraction H X X)
    (Ψ : ParametricContraction H X A) (w : C(X, ℝ)) (R : C(I × X, X))
    (hw : ∀ (g : G) x, w (g • x) = w x) (hwA : ∀ x ∈ A, w x = 0)
    (hR : ∀ t (g : G) x, R (t, g • x) = g • R (t, x)) (hR0 : ∀ x, R (0, x) = x)
    (hRA : ∀ t, ∀ x ∈ A, R (t, x) = x) (hR1 : ∀ x, w x < 1 → R (1, x) ∈ A) :
    ∃ D : C(I × X, X), (∀ t (a : H) x, D (t, a • x) = a • D (t, x)) ∧ (∀ x, D (0, x) = x) ∧
      (∀ t, ∀ x ∈ A, D (t, x) = x) ∧ ∀ x, D (1, x) ∈ A := by
  -- an `H`-retraction `X → A`
  have hu (x : X) (h : 0 < 1 - min (w x) 1) : w x < 1 := by
    by_contra h'
    rw [min_eq_right (not_lt.1 h')] at h
    exact absurd h (by norm_num)
  obtain ⟨ρ, hρ⟩ := Ψ.exists_extension (Z := X) ⟨fun x => 1 - min (w x) 1, by fun_prop⟩
    (fun a x => congrArg (fun s => 1 - min s 1) (hw a x)) (fun x _ => x) continuous_subtype_val
    (fun _ _ _ _ => rfl) (fun x h => ⟨R (1, x), hR1 x (hu x h)⟩)
    ((R.continuous.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _)
    fun a x _ _ => Subtype.ext (hR 1 a x)
  have hρA : ∀ x ∈ A, ((ρ x : A) : X) = x := fun x hx => by
    have h1 : 1 - min (w x) 1 = 1 := by rw [hwA x hx, min_eq_left zero_le_one, sub_zero]
    exact (congrArg Subtype.val (hρ x h1)).trans (hRA 1 x hx)
  -- the homotopies `Φ(t λ(w), x, f(x))` for `f = R₁` and `f = ρ R₁`
  have hR1c : Continuous fun x : X => R (1, x) := by fun_prop
  let K (f : C(X, X)) : C(I × X, X) :=
    ⟨fun q => Φ.toMap (q.1 * unitRamp (w q.2), q.2, f q.2), Φ.toMap.continuous.comp
      ((continuous_fst.mul (continuous_unitRamp.comp (w.continuous.comp continuous_snd))).prodMk
        (continuous_snd.prodMk (f.continuous.comp continuous_snd)))⟩
  have hK : ∀ f : C(X, X), (∀ (a : H) x, f (a • x) = a • f x) →
      ∀ t (a : H) x, K f (t, a • x) = a • K f (t, x) := fun f hf t a x => by
    change Φ.toMap (t * unitRamp (w (a • x)), a • x, f (a • x)) = _
    rw [hf, show w (a • x) = w x from hw a x, Φ.map_smul]
    rfl
  have hKA : ∀ f : C(X, X), (∀ x ∈ A, f x = x) → ∀ t, ∀ x ∈ A, K f (t, x) = x :=
    fun f hf t x hx => by
      change Φ.toMap (t * unitRamp (w x), x, f x) = x
      rw [hwA x hx, unitRamp_eq_zero (by norm_num), mul_zero, Φ.zero, hf x hx]
  have hK0 : ∀ f x, K f (0, x) = f x := fun f x => by
    change Φ.toMap (0 * unitRamp (w x), x, f x) = f x
    rw [zero_mul, Φ.zero]
  let f₁ : C(X, X) := ⟨fun x => R (1, x), hR1c⟩
  let f₂ : C(X, X) := ⟨fun x => ρ (R (1, x)),
    continuous_subtype_val.comp (ρ.continuous.comp hR1c)⟩
  have hf₂A : ∀ x, w x < 1 → f₂ x = f₁ x := fun x hx => hρA _ (hR1 x hx)
  have hf₂A' : ∀ x ∈ A, f₂ x = x := fun x hx =>
    (hf₂A x (by rw [hwA x hx]; exact one_pos)).trans (hRA 1 x hx)
  have hf₂G : ∀ (a : H) x, f₂ (a • x) = a • f₂ x := fun a x => by
    change ((ρ (R (1, a • x)) : A) : X) = a • ((ρ (R (1, x)) : A) : X)
    rw [show R (1, a • x) = a • R (1, x) from hR 1 a x, ρ.map_smul]
    rfl
  have hK1 : ∀ x, K f₁ (1, x) = K f₂ (1, x) := fun x => by
    change Φ.toMap (1 * unitRamp (w x), x, f₁ x) = Φ.toMap (1 * unitRamp (w x), x, f₂ x)
    rcases lt_or_ge (w x) 1 with h | h
    · rw [hf₂A x h]
    · rw [unitRamp_eq_one (by linarith), one_mul]
      exact Φ.one _ _ _
  -- concatenation
  let K' : C(I × X, X) := ⟨fun q => K f₂ (σ q.1, q.2), by fun_prop⟩
  obtain ⟨L, hL0, hL1, hL⟩ := exists_concat R (K f₁) fun x => (hK0 f₁ x).symm
  obtain ⟨D, hD0, hD1, hD⟩ := exists_concat L K' fun x => by
    rw [hL1, hK1]
    exact congrArg (fun t => K f₂ (t, x)) symm_zero.symm
  have hLG : ∀ t (a : H) x, L (t, a • x) = a • L (t, x) := fun t a x => by
    rcases hL t with ⟨s, hs⟩ | ⟨s, hs⟩
    · rw [hs, hs]
      exact hR s a x
    · rw [hs, hs, hK f₁ (fun a x => hR 1 a x)]
  have hLA : ∀ t, ∀ x ∈ A, L (t, x) = x := fun t x hx => by
    rcases hL t with ⟨s, hs⟩ | ⟨s, hs⟩
    · rw [hs, hRA s x hx]
    · rw [hs, hKA f₁ (hRA 1) s x hx]
  refine ⟨D, fun t a x => ?_, fun x => by rw [hD0, hL0, hR0], fun t x hx => ?_, fun x => ?_⟩
  · rcases hD t with ⟨s, hs⟩ | ⟨s, hs⟩
    · rw [hs, hs, hLG]
    · rw [hs, hs]
      exact hK f₂ hf₂G _ a x
  · rcases hD t with ⟨s, hs⟩ | ⟨s, hs⟩
    · rw [hs, hLA s x hx]
    · rw [hs]
      exact hKA f₂ hf₂A' _ x hx
  · have h1 : D (1, x) = f₂ x := (hD1 x).trans
      ((congrArg (fun t => K f₂ (t, x)) symm_one).trans (hK0 f₂ x))
    rw [h1]
    exact (ρ (R (1, x))).2

/-- **Contractibility of a union.** Let `P = A₁ ∪ A₂` with closed `A₁`, `A₂`, and let `D` be an
`H`-homotopy of `A₂` relative to `A₁ ∩ A₂` from the identity to a map with values in `A₁ ∩ A₂`. If
`A₁` is `H`-contractible, then `P` is `H`-contractible. -/
theorem subgroupContractible_union {A₁ A₂ : SubMulAction G P} (hA₁ : IsClosed (A₁ : Set P))
    (hA₂ : IsClosed (A₂ : Set P)) (hcov : ∀ x, x ∈ A₁ ∨ x ∈ A₂) {H : Subgroup G}
    (h₁ : SubgroupContractible H A₁) (D : C(I × A₂, A₂))
    (hD : ∀ t (a : H) x, D (t, a • x) = a • D (t, x)) (hD0 : ∀ x, D (0, x) = x)
    (hDA : ∀ t, ∀ x ∈ traceSub A₁ A₂, D (t, x) = x) (hD1 : ∀ x, D (1, x) ∈ traceSub A₁ A₂) :
    SubgroupContractible H P := by
  obtain ⟨y₀, k, hk, hk0, hk1⟩ := h₁
  obtain ⟨F, hF1, hF2⟩ := exists_continuousMap_glue_closed (Z := I × P) (Y := P)
    (p := fun q => q.2 ∈ A₁) (q := fun q => q.2 ∈ A₂) (hA₁.preimage continuous_snd)
    (hA₂.preimage continuous_snd) (fun q => hcov q.2) (fun q _ => q.2)
    (fun q hq => (D (q.1, ⟨q.2, hq⟩) : P)) (continuous_snd.comp continuous_subtype_val)
    (continuous_subtype_val.comp (D.continuous.comp ((continuous_fst.comp
      continuous_subtype_val).prodMk ((continuous_snd.comp
        continuous_subtype_val).subtype_mk _))))
    fun q h1 h2 => (congrArg Subtype.val (hDA q.1 ⟨q.2, h2⟩ h1)).symm
  obtain ⟨F', hF'1, hF'2⟩ := exists_continuousMap_glue_closed (Z := I × P) (Y := P)
    (p := fun q => q.2 ∈ A₁) (q := fun q => q.2 ∈ A₂) (hA₁.preimage continuous_snd)
    (hA₂.preimage continuous_snd) (fun q => hcov q.2) (fun q hq => (k (q.1, ⟨q.2, hq⟩) : P))
    (fun q hq => (k (q.1, ⟨(D (1, ⟨q.2, hq⟩) : A₂), hD1 ⟨q.2, hq⟩⟩) : P))
    (continuous_subtype_val.comp (k.continuous.comp ((continuous_fst.comp
      continuous_subtype_val).prodMk ((continuous_snd.comp continuous_subtype_val).subtype_mk _))))
    (continuous_subtype_val.comp (k.continuous.comp ((continuous_fst.comp
      continuous_subtype_val).prodMk (Continuous.subtype_mk (continuous_subtype_val.comp
        (D.continuous.comp (continuous_const.prodMk ((continuous_snd.comp
          continuous_subtype_val).subtype_mk _)))) _))))
    fun q h1 h2 => congrArg (fun y : A₁ => (k (q.1, y) : P))
      (Subtype.ext (congrArg Subtype.val (hDA 1 ⟨q.2, h2⟩ h1) :).symm)
  have hFG : ∀ t (a : H) x, F (t, a • x) = a • F (t, x) := fun t a x => by
    rcases hcov x with hx | hx
    · rw [hF1 (t, x) hx]
      exact hF1 (t, a • x) (A₁.smul_mem (a : G) hx)
    · rw [hF2 (t, x) hx]
      exact (hF2 (t, a • x) (A₂.smul_mem (a : G) hx)).trans
        (congrArg Subtype.val (hD t a ⟨x, hx⟩))
  have hF'G : ∀ t (a : H) x, F' (t, a • x) = a • F' (t, x) := fun t a x => by
    rcases hcov x with hx | hx
    · rw [hF'1 (t, x) hx]
      exact (hF'1 (t, a • x) (A₁.smul_mem (a : G) hx)).trans
        (congrArg Subtype.val (hk t a a.2 ⟨x, hx⟩))
    · rw [hF'2 (t, x) hx]
      refine (hF'2 (t, a • x) (A₂.smul_mem (a : G) hx)).trans ?_
      refine Eq.trans ?_ (congrArg Subtype.val (hk t a a.2 _))
      exact congrArg (fun y : A₁ => (k (t, y) : P))
        (Subtype.ext (congrArg Subtype.val (hD 1 a ⟨x, hx⟩) :))
  obtain ⟨L, hL0, hL1, hL⟩ := exists_concat F F' fun x => by
    rcases hcov x with hx | hx
    · rw [hF1 (1, x) hx, hF'1 (0, x) hx, hk0]
    · rw [hF2 (1, x) hx, hF'2 (0, x) hx, hk0]
  refine ⟨y₀, L, fun t a ha x => ?_, fun x => ?_, fun x => ?_⟩
  · rcases hL t with ⟨s, hs⟩ | ⟨s, hs⟩
    · rw [hs, hs]
      exact hFG s ⟨a, ha⟩ x
    · rw [hs, hs]
      exact hF'G s ⟨a, ha⟩ x
  · rw [hL0]
    rcases hcov x with hx | hx
    · rw [hF1 (0, x) hx]
    · rw [hF2 (0, x) hx, hD0]
  · rw [hL1]
    rcases hcov x with hx | hx
    · rw [hF'1 (1, x) hx, hk1]
    · rw [hF'2 (1, x) hx, hk1]

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G P]

/-- One half of the contractibility statement: `P = A₁ ∪ A₂` is `H`-contractible for `H ∈ 𝔉₁`. -/
theorem subgroupContractible_union_of_mem (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {𝔉₁ 𝔉 : Set (Subgroup G)} (h𝔉₁ : IsOpenSubgroupFamily 𝔉₁) (h𝔉 : IsOpenSubgroupFamily 𝔉)
    {A₁ A₂ : SubMulAction G P} (hA₁ : IsClosed (A₁ : Set P)) (hA₂ : IsClosed (A₂ : Set P))
    (hcov : ∀ x, x ∈ A₁ ∨ x ∈ A₂) (h₁ : IsFamilyClassifying 𝔉₁ A₁) (h₂ : IsFamilyClassifying 𝔉 A₂)
    (h₀ : IsFamilyClassifying (𝔉₁ ∩ 𝔉) (traceSub A₁ A₂))
    (hc : IsGCofibration G (traceSub A₁ A₂ : Set A₂)) {H : Subgroup G} (hH : H ∈ 𝔉₁) :
    SubgroupContractible H P := by
  have hHc := h𝔉₁.isClosed H hH
  rcases 𝔉.eq_empty_or_nonempty with rfl | ⟨L, hL⟩
  · -- `A₂` is empty
    have hx (x : P) : x ∈ A₁ := (hcov x).resolve_right fun hx => by
      obtain ⟨_, h, -⟩ := h₂.isFamilyNumerable.exists_stabilizer_le (⟨x, hx⟩ : A₂)
      exact h
    obtain ⟨y₀, k, hk, hk0, hk1⟩ := h₁.subgroupContractible hH
    exact ⟨y₀, ⟨fun q => k (q.1, ⟨q.2, hx q.2⟩), by fun_prop⟩,
      fun t a ha y => congrArg Subtype.val (hk t a ha ⟨y, hx y⟩),
      fun y => congrArg Subtype.val (hk0 _), fun y => congrArg Subtype.val (hk1 _)⟩
  have : T2Space G := hG.t2Space
  have hbot : (⊥ : Subgroup G) ∈ 𝔉₁ ∩ 𝔉 :=
    ⟨h𝔉₁.of_le H hH ⊥ bot_le (by simp), h𝔉.of_le L hL ⊥ bot_le (by simp)⟩
  obtain ⟨y, -⟩ := h₀.subgroupContractible hbot
  have hnum : IsFamilyNumerable (G := H) (restrictSubgroupFamily 𝔉 H) A₂ :=
    h₂.isFamilyNumerable.restrict hG h𝔉 hHc
  have hmem : ∀ K ∈ restrictSubgroupFamily 𝔉 H, K.map H.subtype ∈ 𝔉₁ := fun K hK =>
    h𝔉₁.of_le H hH _ (by
      rintro _ ⟨a, -, rfl⟩
      exact a.2) (h𝔉.isClosed _ hK)
  obtain ⟨Φ⟩ := exists_parametricContraction (G := H) (𝔉 := restrictSubgroupFamily 𝔉 H)
    (Y := A₂) (B := A₂)
    (fun K hK => (h₂.subgroupContractible hK).restrict) hnum
  obtain ⟨Ψ⟩ := exists_parametricContraction (G := H) (𝔉 := restrictSubgroupFamily 𝔉 H)
    (Y := traceSub A₁ A₂) (B := A₂)
    (fun K hK => (h₀.subgroupContractible ⟨hmem K hK, hK⟩).restrict) hnum
  obtain ⟨w, R, hw, -, hwA, hR, hR0, hRA, hR1⟩ := hc.exists_strong_halo
  have : Nonempty (traceSub A₁ A₂) := ⟨y⟩
  obtain ⟨D, hD, hD0, hDA, hD1⟩ := exists_strong_deformation Φ Ψ w R hw hwA hR hR0 hRA hR1
  exact subgroupContractible_union hA₁ hA₂ hcov (h₁.subgroupContractible hH) D hD hD0 hDA hD1

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- A halo of `A₁ ∩ A₂` in `A₂` gives an invariant function on `P = A₁ ∪ A₂` which is `1` on `A₁`
and whose positive set has a `G`-map to `A₁`. -/
theorem exists_function_of_strong_halo {A₁ A₂ : SubMulAction G P} (hA₁ : IsClosed (A₁ : Set P))
    (hA₂ : IsClosed (A₂ : Set P)) (hcov : ∀ x, x ∈ A₁ ∨ x ∈ A₂)
    (hc : IsGCofibration G (traceSub A₁ A₂ : Set A₂)) :
    ∃ (φ : C(P, ℝ)) (hφ : ∀ (g : G) x, φ (g • x) = φ x), (∀ x, φ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ A₁, φ x = 1) ∧ Nonempty (EquivariantMap G (posSet φ hφ) A₁) := by
  obtain ⟨w, R, hw, hw0, hwA, hR, hR0, hRA, hR1⟩ := hc.exists_strong_halo
  obtain ⟨φ, h1, h2⟩ := exists_continuousMap_glue_closed (Z := P) (Y := ℝ) (p := fun x => x ∈ A₁)
    (q := fun x => x ∈ A₂) hA₁ hA₂ hcov (fun _ _ => 1) (fun x hx => 1 - min (w ⟨x, hx⟩) 1)
    continuous_const (continuous_const.sub ((w.continuous.comp
      (continuous_subtype_val.subtype_mk _)).min continuous_const)) fun x hx hx' => by
      rw [hwA ⟨x, hx'⟩ hx, min_eq_left zero_le_one, sub_zero]
  have hφ : ∀ (g : G) x, φ (g • x) = φ x := fun g x => by
    rcases hcov x with hx | hx
    · rw [h1 x hx, h1 _ (A₁.smul_mem g hx)]
    · rw [h2 x hx, h2 _ (A₂.smul_mem g hx)]
      exact congrArg (fun s => 1 - min s 1) (hw g ⟨x, hx⟩)
  have hw1 (x : P) (hx : x ∈ A₂) (h : 0 < φ x) : w ⟨x, hx⟩ < 1 := by
    by_contra h'
    rw [h2 x hx, min_eq_right (not_lt.1 h')] at h
    exact absurd h (by norm_num)
  refine ⟨φ, hφ, fun x => ?_, h1, ?_⟩
  · rcases hcov x with hx | hx
    · rw [h1 x hx]
      exact ⟨zero_le_one, le_rfl⟩
    · rw [h2 x hx]
      exact ⟨sub_nonneg.2 (min_le_right _ _), sub_le_self _ (le_min (hw0 _) zero_le_one)⟩
  obtain ⟨F, hF1, hF2⟩ := exists_continuousMap_glue_closed (Z := posSet φ hφ) (Y := A₁)
    (p := fun x => (x : P) ∈ A₁) (q := fun x => (x : P) ∈ A₂) (hA₁.preimage continuous_subtype_val)
    (hA₂.preimage continuous_subtype_val) (fun x => hcov x) (fun x hx => ⟨x, hx⟩)
    (fun x hx => ⟨R (1, ⟨x, hx⟩), hR1 _ (hw1 x hx x.2)⟩)
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    (Continuous.subtype_mk (continuous_subtype_val.comp (R.continuous.comp
      (continuous_const.prodMk ((continuous_subtype_val.comp
        continuous_subtype_val).subtype_mk _)))) _)
    fun x hx hx' => Subtype.ext (congrArg Subtype.val (hRA 1 ⟨x, hx'⟩ hx)).symm
  refine ⟨⟨F, fun g x => ?_⟩⟩
  rcases hcov x with hx | hx
  · exact (hF1 (g • x) (A₁.smul_mem g hx)).trans (congrArg (g • ·) (hF1 x hx).symm)
  · refine (hF2 (g • x) (A₂.smul_mem g hx)).trans (Eq.trans ?_ (congrArg (g • ·) (hF2 x hx).symm))
    exact Subtype.ext (congrArg Subtype.val (hR 1 g ⟨x, hx⟩) :)

/-- The two descriptions of `A₁ ∩ A₂`, as a subspace of `A₁` and of `A₂`, are `G`-homotopy
equivalent; the maps are inverse homeomorphisms. -/
def traceSwap (A₁ A₂ : SubMulAction G P) :
    EquivariantHomotopyEquiv G (traceSub A₂ A₁) (traceSub A₁ A₂) where
  toFun := ⟨⟨fun x => ⟨⟨x.1.1, x.2⟩, x.1.2⟩, by fun_prop⟩, fun _ _ => rfl⟩
  invFun := ⟨⟨fun x => ⟨⟨x.1.1, x.2⟩, x.1.2⟩, by fun_prop⟩, fun _ _ => rfl⟩
  left_inv := .refl _
  right_inv := .refl _

/-- **Classifying spaces of unions of families.** Let `𝔉₁` and `𝔉` be families of closed subgroups
of the compact Lie group `G`, closed under conjugation and passage to closed subgroups. Let `P` be
the union of the closed `G`-subspaces `A₁` and `A₂`, which are classifying spaces for `𝔉₁` and `𝔉`,
let `A₁ ∩ A₂` be a classifying space for `𝔉₁ ∩ 𝔉`, and let its inclusions in `A₁` and `A₂` be closed
`G`-cofibrations. Then `P` is a classifying space for `𝔉₁ ∪ 𝔉`. -/
theorem isFamilyClassifying_union (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {𝔉₁ 𝔉 : Set (Subgroup G)} (h𝔉₁ : IsOpenSubgroupFamily 𝔉₁) (h𝔉 : IsOpenSubgroupFamily 𝔉)
    {A₁ A₂ : SubMulAction G P} (hA₁ : IsClosed (A₁ : Set P)) (hA₂ : IsClosed (A₂ : Set P))
    (hcov : ∀ x, x ∈ A₁ ∨ x ∈ A₂) (h₁ : IsFamilyClassifying 𝔉₁ A₁) (h₂ : IsFamilyClassifying 𝔉 A₂)
    (h₀ : IsFamilyClassifying (𝔉₁ ∩ 𝔉) (traceSub A₁ A₂))
    (hc₂ : IsGCofibration G (traceSub A₁ A₂ : Set A₂))
    (hc₁ : IsGCofibration G (traceSub A₂ A₁ : Set A₁)) : IsFamilyClassifying (𝔉₁ ∪ 𝔉) P := by
  have h₀' : IsFamilyClassifying (𝔉 ∩ 𝔉₁) (traceSub A₂ A₁) := by
    rw [inter_comm]
    exact h₀.of_equiv (traceSwap A₁ A₂)
  have hcov' : ∀ x, x ∈ A₂ ∨ x ∈ A₁ := fun x => (hcov x).symm
  obtain ⟨φ, hφ, hφ01, hφ1, ⟨f⟩⟩ := exists_function_of_strong_halo hA₁ hA₂ hcov hc₂
  obtain ⟨ψ, hψ, hψ01, hψ1, ⟨f'⟩⟩ := exists_function_of_strong_halo hA₂ hA₁ hcov' hc₁
  have hnum : IsFamilyNumerable (𝔉₁ ∪ 𝔉) P := by
    refine isFamilyNumerable_of_countable_cover (fun n => Nat.casesOn n φ fun _ => ψ)
      (fun n x => ?_) (fun n x => ?_) (fun n g x => ?_) (fun x => ?_) fun n => ?_
    · cases n
      exacts [(hφ01 x).1, (hψ01 x).1]
    · cases n
      exacts [(hφ01 x).2, (hψ01 x).2]
    · cases n
      exacts [hφ g x, hψ g x]
    · rcases hcov x with hx | hx
      · exact ⟨0, (hφ1 x hx).symm ▸ one_pos⟩
      · exact ⟨1, (hψ1 x hx).symm ▸ one_pos⟩
    · cases n
      · exact (h₁.isFamilyNumerable.comap f).mono subset_union_left
      · exact (h₂.isFamilyNumerable.comap f').mono subset_union_right
  refine (isFamilyClassifying_iff_contractible hnum).2 fun H hH => ?_
  rcases hH with hH | hH
  · exact subgroupContractible_union_of_mem hG h𝔉₁ h𝔉 hA₁ hA₂ hcov h₁ h₂ h₀ hc₂ hH
  · exact subgroupContractible_union_of_mem hG h𝔉 h𝔉₁ hA₂ hA₁ hcov' h₂ h₁ h₀' hc₁ hH

end Union

end TopComb
