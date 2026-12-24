module

public import TopComb.EquivariantHomotopy.LocalizationFamilies.EulerFamily
public import TopComb.EquivariantHomotopy.LocalizationLie.EulerTorsion

/-!
# Vanishing of the localization by exhaustion, for compact groups

Let `G` be a compact group and `S` a countable class of continuous complex representations of `G`,
closed under direct sums. The family `𝔉_S` (`TopComb.eulerFamily S`) consists of the isotropy groups
on the unit spheres `S(V)` of the representations `V` of `S` (T. tom Dieck, *Transformation Groups*,
de Gruyter, 1987, III.(3.11), p. 194).

* `IsFamilyNumerable.exists_exhaustion_of_countable`: on an `𝔉_S`-numerable `G`-space `E` there is
  an invariant continuous function `v : E → [0, ∞[` such that for each `n` there is a `G`-map from
  `E` to a representation of `S` without zeros in `{v ≤ n}`;
* `StableHomologyTheoryOver.IsEulerAcyclic.of_exhaustion`: for an additive theory `h` and a
  `G`-space `E` with such a function the localization `S⁻¹h_*(E⁺ ∧ X)` is zero for all `X`;
* `StableHomologyTheoryOver.IsEulerAcyclic.of_isFamilyNumerable`: hence `S⁻¹h_*(E⁺ ∧ X) = 0` for
  each `𝔉_S`-numerable `G`-space `E`.

If `G` is finite, one representation of `S` contains fixed vectors for all groups of the family
(`TopComb.exists_rep_fixed_ne_zero`), and the first statement holds for every class `S`
(`TopComb.IsFamilyNumerable.exists_exhaustion`). For a compact group the groups of the family belong
to infinitely many representations; the partition of unity on `E` is divided accordingly.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory unitInterval TauCeti

universe u v w

namespace TopComb

open PointedGSpace AdmissibleReps IsConeExact IsFamilyStable
open StableHomologyTheory (coneInclHom coneToLineHom sigmaPieceHom halfHom SlabSum slabProj slabMap
  slabSum_ext)

/-! ### Exhaustions of numerable spaces -/

section Family

/-- A function with values in a normed space which is bounded by a continuous function `w ≥ 0` and
continuous on the open set `{w > 0}` is continuous. -/
theorem continuous_of_norm_le_of_continuousOn {E F : Type*} [TopologicalSpace E]
    [SeminormedAddCommGroup F] {w : E → ℝ} (hw : Continuous w) {f : E → F}
    (hf : ∀ e, ‖f e‖ ≤ w e) (hfc : Continuous fun e : {e | 0 < w e} ↦ f e) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun e ↦ ?_
  by_cases h : 0 < w e
  · exact ((isOpen_lt continuous_const hw).isOpenEmbedding_subtypeVal.continuousAt_iff
      (x := ⟨e, h⟩)).1 hfc.continuousAt
  · have h1 : w e = 0 := le_antisymm (not_lt.1 h) ((norm_nonneg _).trans (hf e))
    have h2 : ContinuousAt (fun e' ↦ ‖f e'‖) e := by
      have h3 : ‖f e‖ = 0 := le_antisymm ((hf e).trans h1.le) (norm_nonneg _)
      rw [ContinuousAt, h3]
      have h4 := hw.tendsto e
      rw [h1] at h4
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hf h4
    have h3 : ‖f e‖ = 0 := le_antisymm ((hf e).trans h1.le) (norm_nonneg _)
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun e' ↦ (norm_sub_le _ _).trans
      (by rw [h3, add_zero])) ?_
    exact h3 ▸ h2.tendsto

/-- **The function `v = ∑ n t_n`** of a partition of unity `(t_n)`, `n ∈ ℕ`: if `v ≤ N` at a point,
then `t_n ≠ 0` there for some `n ≤ N`. -/
theorem exists_le_ne_zero_of_finsum_le {E : Type*} [TopologicalSpace E]
    (t : PartitionOfUnity ℕ E univ) {e : E} {N : ℕ} (he : ∑ᶠ n : ℕ, (n : ℝ) * t n e ≤ N) :
    ∃ n ≤ N, t n e ≠ 0 := by
  by_contra! h
  have hs : (Function.support fun n : ℕ ↦ (n : ℝ) * t n e) ⊆ t.finsupport e := fun n hn ↦
    (t.mem_finsupport e).2 (right_ne_zero_of_mul hn)
  rw [finsum_eq_sum_of_support_subset _ hs] at he
  have h1 : ((N : ℝ) + 1) * ∑ n ∈ t.finsupport e, t n e ≤
      ∑ n ∈ t.finsupport e, (n : ℝ) * t n e := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_right ?_ (t.nonneg n e)
    have h2 : N + 1 ≤ n := by
      by_contra h3
      exact (t.mem_finsupport e).1 hn (h n (by omega))
    exact_mod_cast h2
  rw [t.sum_finsupport (mem_univ e), mul_one] at h1
  linarith

variable {G : Type u} [Group G] {S : AddSubmonoid (ComplexRepClass G)}

/-- Finitely many `G`-maps to representations `V_0, …, V_n` of `S` give a `G`-map to a
representation of `S` whose zeros are common zeros. -/
theorem exists_equivariantMap_common_zeros_of_forall {E : Type*} [TopologicalSpace E]
    [MulAction G E] {V : ℕ → ComplexRep G} (hV : ∀ k, ComplexRepClass.mk (V k) ∈ S)
    (q : ∀ k, EquivariantMap G E (V k)) (n : ℕ) :
    ∃ W : ComplexRep G, ComplexRepClass.mk W ∈ S ∧
      ∃ f : EquivariantMap G E W, ∀ e, ∀ k ≤ n, q k e ≠ 0 → f e ≠ 0 := by
  induction n with
  | zero =>
    refine ⟨V 0, hV 0, q 0, fun e k hk h ↦ ?_⟩
    obtain rfl := Nat.le_zero.1 hk
    exact h
  | succ n ih =>
    obtain ⟨W, hW, f, hf⟩ := ih
    refine ⟨W.prod (V (n + 1)), S.add_mem hW (hV _), ⟨⟨fun e ↦
      ((f e, q (n + 1) e) : W × V (n + 1)), f.continuous.prodMk (q (n + 1)).continuous⟩,
        fun g e ↦ Prod.ext (f.map_smul g e) ((q (n + 1)).map_smul g e)⟩, fun e k hk h h0 ↦ ?_⟩
    rcases Nat.le_succ_iff.1 hk with hk | rfl
    · exact hf e k hk h (congrArg Prod.fst h0)
    · exact h (congrArg Prod.snd h0)

variable [TopologicalSpace G] [CompactSpace G]

/-- In a continuous representation of a compact group each vector has a positive multiple whose
orbit lies in the unit ball. -/
theorem ComplexRep.exists_smul_norm_le_one (V : ComplexRep G) [ContinuousSMul G V] (v : V) :
    ∃ r : ℝ, 0 < r ∧ ∀ g : G, ‖g • r • v‖ ≤ 1 := by
  obtain ⟨M, hM⟩ := (isCompact_range (f := fun g : G ↦ ‖g • v‖) (by fun_prop)).bddAbove
  have hM' : ∀ g : G, ‖g • v‖ ≤ M := fun g ↦ hM ⟨g, rfl⟩
  have h0 : 0 ≤ M := (norm_nonneg _).trans (hM' 1)
  refine ⟨(M + 1)⁻¹, by positivity, fun g ↦ ?_⟩
  rw [smul_comm, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_one₀ (by positivity)]
  linarith [hM' g]

variable {E : Type u} [TopologicalSpace E] [MulAction G E]

/-- **Exhaustion of `𝔉_S`-numerable spaces.** Let `S` be a countable class of continuous complex
representations of the compact group `G`, closed under direct sums. On an `𝔉_S`-numerable
`G`-space `E` there is an invariant continuous function `v ≥ 0` such that for each `n` there are a
representation `W` of the class `S` and a `G`-map `E → W` without zeros in `{v ≤ n}`. -/
theorem IsFamilyNumerable.exists_exhaustion_of_countable
    (hSc : S ≤ (AdmissibleReps.continuous G).toAddSubmonoid)
    (hSn : (S : Set (ComplexRepClass G)).Countable) (hE : IsFamilyNumerable (eulerFamily S) E) :
    ∃ v : E → ℝ, Continuous v ∧ (∀ e, 0 ≤ v e) ∧ (∀ (g : G) e, v (g • e) = v e) ∧
      ∀ n : ℕ, ∃ W : ComplexRep G, ComplexRepClass.mk W ∈ S ∧ ∃ f : EquivariantMap G E W,
        ∀ e, v e ≤ n → f e ≠ 0 := by
  classical
  -- representatives of the elements of `S`
  obtain ⟨R, hR, hRS⟩ : ∃ R : ℕ → ComplexRep G, (∀ i, ComplexRepClass.mk (R i) ∈ S) ∧
      ∀ s ∈ S, ∃ i, ComplexRepClass.mk (R i) = s := by
    obtain ⟨r, hr⟩ := hSn.exists_eq_range ⟨0, S.zero_mem⟩
    have h1 : ∀ s : ComplexRepClass G, ∃ V : ComplexRep G, ComplexRepClass.mk V = s := fun s ↦ by
      induction s using ComplexRepClass.induction with
      | _ V => exact ⟨V, rfl⟩
    choose V hV using h1
    refine ⟨fun i ↦ V (r i), fun i ↦ ?_, fun s hs ↦ ?_⟩
    · rw [hV]
      exact hr.symm.subset ⟨i, rfl⟩
    · obtain ⟨i, rfl⟩ := hr.subset hs
      exact ⟨i, hV _⟩
  have hRc : ∀ i, ContinuousSMul G (R i) := fun i ↦
    AdmissibleReps.mem_continuous_iff.1 (hSc (hR i))
  -- fixed vectors of the groups of the family
  have hfix : ∀ H ∈ eulerFamily S, ∃ (j : ℕ) (a : ∀ i, R i), a j ≠ 0 ∧
      (∀ i, H ≤ MulAction.stabilizer G (a i)) ∧ ∀ i (g : G), ‖g • a i‖ ≤ 1 := by
    rintro _ ⟨V, hV, v, hv, rfl⟩
    obtain ⟨j, hj⟩ := hRS _ hV
    obtain ⟨e, he⟩ := ComplexRepClass.mk_eq_mk_iff.1 hj.symm
    obtain ⟨r, hr0, hr⟩ := (R j).exists_smul_norm_le_one (e v)
    refine ⟨j, Pi.single j (r • e v), ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [Pi.single_eq_same]
      exact smul_ne_zero hr0.ne' (e.map_ne_zero_iff.2 hv)
    all_goals
      obtain rfl | hij := eq_or_ne i j
      · rw [Pi.single_eq_same]
        first
        | exact hr
        | exact fun g hg ↦ by
            rw [MulAction.mem_stabilizer_iff, smul_comm, ← he, MulAction.mem_stabilizer_iff.1 hg]
      · rw [Pi.single_eq_of_ne hij]
        first
        | exact fun g _ ↦ smul_zero g
        | exact fun g ↦ by rw [smul_zero, norm_zero]; exact zero_le_one
  choose! idx a ha haH ha1 using hfix
  -- the `G`-maps from the sum of the orbits `G/H` to the representations
  let c : ∀ i, (Σ H : eulerFamily S, G ⧸ (H : Subgroup G)) → R i := fun i p ↦
    Quotient.liftOn' p.2 (fun g ↦ g • a p.1 i) fun g g' h ↦ by
      have h1 := haH _ p.1.2 i (QuotientGroup.leftRel_apply.1 h)
      rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff] at h1
      exact h1.symm
  have hc0 : ∀ p, c (idx p.1) p ≠ 0 := by
    rintro ⟨H, x⟩ h
    induction x using QuotientGroup.induction_on with
    | H g => exact ha _ H.2 ((smul_eq_zero_iff_eq g).1 h)
  have hcG : ∀ i (g : G) p, c i (g • p) = g • c i p := by
    rintro i g ⟨H, x⟩
    induction x using QuotientGroup.induction_on with
    | H g' => exact mul_smul g g' _
  have hc1 : ∀ i p, ‖c i p‖ ≤ 1 := by
    rintro i ⟨H, x⟩
    induction x using QuotientGroup.induction_on with
    | H g => exact ha1 _ H.2 i g
  have hcc : ∀ i, Continuous (c i) := fun i ↦ continuous_sigma fun H ↦
    isQuotientMap_quot_mk.continuous_iff.2
      (continuous_id.smul continuous_const : Continuous fun g : G ↦ g • a H i)
  -- the partition of unity given by a classifying map, divided according to the representations
  let φ := hE.classifyingMap
  let w : ℕ → E → ℝ := fun n e ↦ (φ e).weight n
  have hwc : ∀ n, Continuous (w n) := fun n ↦ (MilnorJoin.continuous_weight n).comp φ.continuous
  have hw0 : ∀ n e, 0 ≤ w n e := fun n e ↦ (φ e).nonneg n
  let ix : ∀ (n : ℕ) (x : FamilyClassifyingSpace (eulerFamily S)), ℕ := fun n x ↦
    if h : 0 < x.weight n then idx (x.label n h).1 else 0
  have hlab : ∀ n, Continuous fun e : {e | 0 < w n e} ↦ (φ e).label n e.2 := fun n ↦
    (MilnorJoin.continuous_label n).comp ((φ.continuous.comp
      continuous_subtype_val).subtype_mk fun e' ↦ e'.2)
  let π₀ : ℕ → E → ℝ := fun k e ↦
    if ix k.unpair.1 (φ e) = k.unpair.2 then w k.unpair.1 e else 0
  have hπ0 : ∀ k e, 0 ≤ π₀ k e := fun k e ↦ by
    dsimp only [π₀]
    split_ifs
    exacts [hw0 _ _, le_rfl]
  have hπc : ∀ k, Continuous (π₀ k) := fun k ↦ by
    refine continuous_of_norm_le_of_continuousOn (hwc k.unpair.1) (fun e ↦ ?_) ?_
    · rw [Real.norm_of_nonneg (hπ0 k e)]
      dsimp only [π₀]
      split_ifs
      exacts [le_rfl, hw0 _ _]
    · have h1 : Continuous fun e : {e | 0 < w k.unpair.1 e} ↦
          idx ((φ e).label k.unpair.1 e.2).1 :=
        (continuous_sigma fun H ↦ (continuous_const : Continuous fun _ ↦ idx H) :
          Continuous fun p : (Σ H : eulerFamily S, G ⧸ (H : Subgroup G)) ↦ idx p.1).comp (hlab _)
      have h2 : Continuous fun i : ℕ ↦ if i = k.unpair.2 then (1 : ℝ) else 0 :=
        continuous_of_discreteTopology
      refine ((h2.comp h1).mul ((hwc k.unpair.1).comp continuous_subtype_val)).congr fun e ↦ ?_
      have h3 : ix k.unpair.1 (φ e) = idx ((φ e).label k.unpair.1 e.2).1 := dite_eq_left e.2
      change (if _ then (1 : ℝ) else 0) * w k.unpair.1 e = if _ then _ else _
      rw [h3, ite_mul, one_mul, zero_mul]
  let π : ℕ → C(E, ℝ) := fun k ↦ ⟨π₀ k, hπc k⟩
  have hπ1 : ∀ e, HasSum (fun k ↦ π k e) 1 := fun e ↦ by
    have hinj : Function.Injective fun n : ℕ ↦ Nat.pair n (ix n (φ e)) := fun n n' h ↦
      (Nat.pair_eq_pair.1 h).1
    refine (hinj.hasSum_iff fun k hk ↦ ?_).1 ?_
    · refine ite_eq_right fun h ↦ hk ⟨k.unpair.1, ?_⟩
      change Nat.pair k.unpair.1 (ix k.unpair.1 (φ e)) = k
      rw [h, Nat.pair_unpair]
    · refine Eq.subst (motive := fun f : ℕ → ℝ ↦ HasSum f 1)
        (funext fun n ↦ Eq.symm ?_) (φ e).sum
      change (if ix (Nat.unpair (Nat.pair n _)).1 (φ e) = (Nat.unpair (Nat.pair n _)).2 then
        w (Nat.unpair (Nat.pair n _)).1 e else 0) = _
      rw [Nat.unpair_pair]
      exact ite_eq_left rfl
  have hφG : ∀ (g : G) e, φ (g • e) = g • φ e := fun g e ↦ φ.map_smul g e
  have hπG : ∀ k (g : G) e, π k (g • e) = π k e := fun k g e ↦ by
    have h1 : ∀ x y : FamilyClassifyingSpace (eulerFamily S), x = g • y →
        (if ix k.unpair.1 x = k.unpair.2 then x.weight k.unpair.1 else 0) =
          if ix k.unpair.1 y = k.unpair.2 then y.weight k.unpair.1 else 0 := by
      rintro _ y rfl
      rfl
    exact h1 _ _ (hφG g e)
  let t := doldPartition hπ0 hπ1
  have htG : ∀ k (g : G) e, t k (g • e) = t k e := fun k g e ↦ doldPartition_smul hπ0 hπ1 hπG k g e
  have htπ : ∀ {k e}, t k e ≠ 0 → ix k.unpair.1 (φ e) = k.unpair.2 ∧ 0 < w k.unpair.1 e := by
    intro k e h
    have h1 : π₀ k e ≠ 0 := doldPartition_ne_zero hπ0 hπ1 h
    by_cases h2 : ix k.unpair.1 (φ e) = k.unpair.2
    · exact ⟨h2, (hw0 _ _).lt_of_ne' ((ite_eq_left h2 : π₀ k e = _) ▸ h1)⟩
    · exact absurd (ite_eq_right h2) h1
  let q₀ : ∀ k : ℕ, E → R k.unpair.2 := fun k e ↦
    if h : 0 < (φ e).weight k.unpair.1 then
      (t k e : ℝ) • c k.unpair.2 ((φ e).label k.unpair.1 h) else 0
  have hq₀ : ∀ k e, ‖q₀ k e‖ ≤ t k e := fun k e ↦ by
    by_cases h : 0 < (φ e).weight k.unpair.1
    · rw [show q₀ k e = _ from dite_eq_left h, norm_smul, Real.norm_of_nonneg (t.nonneg k e)]
      exact mul_le_of_le_one_right (t.nonneg k e) (hc1 _ _)
    · rw [show q₀ k e = _ from dite_eq_right h, norm_zero]
      exact t.nonneg k e
  have hqc : ∀ k, Continuous (q₀ k) := fun k ↦ by
    refine continuous_of_norm_le_of_continuousOn (t k).continuous (hq₀ k) ?_
    have h0 : ∀ e : {e | 0 < t k e}, 0 < w k.unpair.1 e := fun e ↦ (htπ e.2.ne').2
    have h1 : Continuous fun e : {e | 0 < t k e} ↦
        (t k e : ℝ) • c k.unpair.2 ((φ e).label k.unpair.1 (h0 e)) :=
      ((t k).continuous.comp continuous_subtype_val).smul ((hcc _).comp
        ((hlab k.unpair.1).comp (continuous_subtype_val.subtype_mk h0)))
    exact h1.congr fun e ↦ (show q₀ k e = _ from dite_eq_left (h0 e)).symm
  have hqG : ∀ k (g : G) e, q₀ k (g • e) = g • q₀ k e := fun k g e ↦ by
    have h2 : ∀ x y : FamilyClassifyingSpace (eulerFamily S), x = g • y → ∀ r : ℝ,
        (if h : 0 < x.weight k.unpair.1 then r • c k.unpair.2 (x.label k.unpair.1 h) else 0) =
          g • if h : 0 < y.weight k.unpair.1 then
            r • c k.unpair.2 (y.label k.unpair.1 h) else 0 := by
      rintro _ y rfl r
      by_cases h : 0 < y.weight k.unpair.1
      · have h' : 0 < (g • y).weight k.unpair.1 := h
        rw [dite_eq_left h, dite_eq_left h', smul_comm g r]
        exact congrArg (r • ·) (hcG _ g _)
      · have h' : ¬ 0 < (g • y).weight k.unpair.1 := h
        rw [dite_eq_right h, dite_eq_right h', smul_zero]
    refine Eq.trans ?_ (h2 _ _ (hφG g e) (t k e))
    change (if h : 0 < (φ (g • e)).weight k.unpair.1 then
      t k (g • e) • c k.unpair.2 ((φ (g • e)).label k.unpair.1 h) else 0) = _
    rw [htG]
  let q : ∀ k : ℕ, EquivariantMap G E (R k.unpair.2) := fun k ↦ ⟨⟨q₀ k, hqc k⟩, hqG k⟩
  have hq : ∀ k e, t k e ≠ 0 → q k e ≠ 0 := fun k e h ↦ by
    obtain ⟨h1, h2⟩ := htπ h
    change q₀ k e ≠ 0
    rw [show q₀ k e = _ from dite_eq_left h2]
    refine smul_ne_zero h ?_
    rw [← h1, show ix k.unpair.1 (φ e) = _ from dite_eq_left h2]
    exact hc0 _
  -- the function `v = ∑ k t_k`
  refine ⟨fun e ↦ ∑ᶠ k : ℕ, (k : ℝ) * t k e, continuous_finsum (fun k ↦ continuous_const.mul
    (t k).continuous) (t.locallyFinite.subset fun k e h ↦ right_ne_zero_of_mul h),
      fun e ↦ finsum_nonneg fun k ↦ mul_nonneg k.cast_nonneg (t.nonneg k e), fun g e ↦ by
        simp only [htG], fun N ↦ ?_⟩
  obtain ⟨W, hW, f, hf⟩ := exists_equivariantMap_common_zeros_of_forall (fun k ↦ hR _) q N
  refine ⟨W, hW, f, fun e he ↦ ?_⟩
  obtain ⟨k, hk, h⟩ := exists_le_ne_zero_of_finsum_le t he
  exact hf e k hk (hq k e h)

end Family

namespace StableHomologyTheoryOver

variable {G : Type u} [Group G] [TopologicalSpace G]
  {𝒜 : AdmissibleReps G} {C : ObjectProperty (PointedGSpace.{u} G)} {A : Type*} [AddCommGroup A]
  [DecidableEq A] {T : StableHomologyTheoryOver.{u, u, w} 𝒜 C A} (hC : IsFamilyStable C)
  {S : AddSubmonoid (ComplexRepClass G)}

section Exhaustion

variable {E : Type u} [TopologicalSpace E] [MulAction G E] [ContinuousSMul G E] {v : E → ℝ}
  {hv : ∀ (g : G) e, v (g • e) = v e}

/-- The localization vanishes on the disjoint unions of bounded slabs. -/
theorem IsEulerAcyclic.slabSum (hT : T.IsAdditive) (X : C.FullSubcategory)
    (hS : ∀ n : ℕ, ∃ V : ComplexRep G, V ∈ 𝒜 ∧ ComplexRepClass.mk V ∈ S ∧
      ∃ f : EquivariantMap G E V, ∀ e, v e ≤ n → f e ≠ 0) (l r : ℕ → ℝ) :
    T.IsEulerAcyclic hC.suspension S (hC.halfObj (SlabSum v hv l r) X) := by
  refine .of_fibres hC hT _ X Sigma.fst ((IsLocallyConstant.iff_continuous _).2
    (continuous_sigma fun _ ↦ continuous_const)) (fun _ _ ↦ rfl) fun k ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_ge (r k)
  obtain ⟨V, hV, hVS, f, hf⟩ := hS n
  refine ⟨V, hV, hVS, fun p ↦ f p.2,
    (f.continuous.comp (slabProj v hv l r).continuous).continuousOn,
    fun g p ↦ f.map_smul g p.2, ?_⟩
  rintro ⟨k', e⟩ rfl
  exact hf _ (e.2.2.trans hn)

/-- **Vanishing by exhaustion.** Let `h` be an additive stable homology theory and `v : E → [0, ∞[`
an invariant continuous function on a `G`-space `E`, such that for each `n` there are a
representation `V` of the class `S` and a `G`-map `E → V` without zeros in `{v ≤ n}`. Then
`S⁻¹h_*(E⁺ ∧ X) = 0`. -/
theorem IsEulerAcyclic.of_exhaustion (hT : T.IsAdditive) (X : C.FullSubcategory)
    (hvc : Continuous v) (hv0 : ∀ e, 0 ≤ v e) (hv : ∀ (g : G) e, v (g • e) = v e)
    (hS : ∀ n : ℕ, ∃ V : ComplexRep G, V ∈ 𝒜 ∧ ComplexRepClass.mk V ∈ S ∧
      ∃ f : EquivariantMap G E V, ∀ e, v e ≤ n → f e ≠ 0) :
    T.IsEulerAcyclic hC.suspension S (hC.halfObj E X) := by
  -- the slabs `C_m`, `{2k ≤ v ≤ 2k + 2}` and `{2k - 1 ≤ v ≤ 2k + 1}`
  let B := SlabSum v hv (fun m ↦ m) fun m ↦ m + 1
  let F := SlabSum v hv (fun k ↦ 2 * k) fun k ↦ 2 * k + 2
  let D := SlabSum v hv (fun k ↦ 2 * k - 1) fun k ↦ 2 * k + 1
  have hdiv : ∀ m : ℕ, (2 * (m / 2 : ℕ) : ℝ) ≤ m ∧ (m : ℝ) + 1 ≤ 2 * (m / 2 : ℕ) + 2 := fun m ↦
    ⟨by exact_mod_cast Nat.mul_div_le m 2, by exact_mod_cast (by omega : m + 1 ≤ 2 * (m / 2) + 2)⟩
  have hdiv' : ∀ m : ℕ, (2 * ((m + 1) / 2 : ℕ) : ℝ) - 1 ≤ m ∧
      (m : ℝ) + 1 ≤ 2 * ((m + 1) / 2 : ℕ) + 1 := fun m ↦ by
    have h1 := hdiv (m + 1)
    push_cast at h1
    constructor <;> linarith [h1.1, h1.2]
  let bF : EquivariantMap G B F := slabMap v hv (fun m ↦ m / 2) (fun m ↦ (hdiv m).1)
    fun m ↦ (hdiv m).2
  let bD : EquivariantMap G B D := slabMap v hv (fun m ↦ (m + 1) / 2) (fun m ↦ (hdiv' m).1)
    fun m ↦ (hdiv' m).2
  have hbF : ∀ (m : ℕ) (e : E) (h : e ∈ slab v hv m (m + 1))
      (h' : e ∈ slab v hv (m + 1 : ℕ) ((m + 1 : ℕ) + 1)), Even m →
        bF ⟨m, ⟨e, h⟩⟩ = bF ⟨m + 1, ⟨e, h'⟩⟩ := fun m e h h' h2 ↦
    slabSum_ext v hv (l := fun k ↦ 2 * k) (r := fun k ↦ 2 * k + 2) (by
      obtain ⟨k, rfl⟩ := h2
      change (k + k) / 2 = (k + k + 1) / 2
      omega) _ _
  have hbD : ∀ (m : ℕ) (e : E) (h : e ∈ slab v hv m (m + 1))
      (h' : e ∈ slab v hv (m + 1 : ℕ) ((m + 1 : ℕ) + 1)), ¬ Even m →
        bD ⟨m, ⟨e, h⟩⟩ = bD ⟨m + 1, ⟨e, h'⟩⟩ := fun m e h h' h2 ↦
    slabSum_ext v hv (l := fun k ↦ 2 * k - 1) (r := fun k ↦ 2 * k + 1) (by
      obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.1 h2
      change (2 * k + 1 + 1) / 2 = (2 * k + 1 + 1 + 1) / 2
      omega) _ _
  let f₀ := halfHom hC bF X
  let f₁ := halfHom hC (slabProj v hv (fun k ↦ 2 * k - 1) fun k ↦ 2 * k + 1) X
  have hW : T.IsEulerAcyclic hC.suspension S (hC.coneObj f₀) :=
    .cone hC f₀ (.slabSum hC hT X hS _ _) (.slabSum hC hT X hS _ _)
  let Q : hC.coneObj f₀ ⟶ hC.coneObj f₁ := ObjectProperty.homMk (coneMap f₀.hom f₁.hom
    (halfHom hC bD X).hom (halfHom hC (slabProj v hv (fun k ↦ 2 * k) fun k ↦ 2 * k + 2) X).hom
    (RelSmash.hom_ext fun p x ↦ (rfl : _ = RelSmash.mk (GTopPair.ofSpace E) X.obj p.2 x).trans
      (rfl : RelSmash.mk (GTopPair.ofSpace E) X.obj p.2 x = _)))
  -- the map to the first mapping cone
  let φ : ∀ m : ℕ, slab v hv m (m + 1) → X.obj → PointedGSpace.cone f₀.hom := fun m e x ↦
    conePoint f₀.hom (RelSmash.mk (GTopPair.ofSpace B) X.obj ⟨m, e⟩ x) (zigzag m (v e))
  have hmk : ∀ m : ℕ, Continuous fun p : slab v hv m (m + 1) × X.obj ↦
      RelSmash.mk (GTopPair.ofSpace B) X.obj ⟨m, p.1⟩ p.2 := fun m ↦
    ((@continuous_sigmaMk _ (fun m : ℕ ↦ slab v hv m (m + 1)) _ m).comp
      continuous_fst).relSmash_mk (E := GTopPair.ofSpace B) continuous_snd
  have hz : ∀ m : ℕ, Continuous fun p : slab v hv m (m + 1) × X.obj ↦ zigzag m (v p.1) := fun m ↦
    (continuous_zigzag m).comp (hvc.comp (continuous_subtype_val.comp continuous_fst))
  have hve : ∀ {m : ℕ} {e : E}, e ∈ slab v hv m (m + 1) →
      e ∈ slab v hv (m + 1 : ℕ) ((m + 1 : ℕ) + 1) →
      v e = m + 1 := fun h h' ↦ le_antisymm h.2 (by simpa using h'.1)
  have hz1 : ∀ {m : ℕ} {e : E}, v e = m + 1 → zigzag m (v e) = if Even m then 1 else 0 :=
    fun h ↦ by rw [h, zigzag_right]
  have hz2 : ∀ {m : ℕ} {e : E}, v e = m + 1 →
      zigzag (m + 1) (v e) = if Even m then 1 else 0 := fun {m _} h ↦ by
      have h1 := zigzag_left (m + 1)
      push_cast at h1
      rw [h, h1]
      by_cases h2 : Even m
      · rw [ite_eq_left h2, ite_eq_right (by rw [Nat.even_add_one]; exact not_not.2 h2)]
      · rw [ite_eq_right h2, ite_eq_left (Nat.even_add_one.2 h2)]
  obtain ⟨g, hgc, hg⟩ := exists_glue_slabs hvc hv0 φ
    (fun m ↦ (continuous_conePoint f₀.hom).comp ((hmk m).prodMk (hz m))) (by
      intro m e h h' x
      change conePoint f₀.hom _ (zigzag m (v e)) = conePoint f₀.hom _ (zigzag (m + 1) (v e))
      rw [hz1 (hve h h'), hz2 (hve h h')]
      by_cases h2 : Even m
      · rw [ite_eq_left h2, conePoint_one, conePoint_one]
        exact congrArg (fun p ↦ (map (coneIncl f₀.hom)).1
          (RelSmash.mk (GTopPair.ofSpace F) X.obj p x)) (hbF m e h h' h2)
      · rw [ite_eq_right h2, conePoint_zero, conePoint_zero])
  have hex : ∀ e, ∃ m : ℕ, e ∈ slab v hv m (m + 1) := fun e ↦
    ⟨⌊v e⌋₊, Nat.floor_le (hv0 _), (Nat.lt_floor_add_one _).le⟩
  let Φ₀ : relSmash (GTopPair.ofSpace E) X.obj ⟶ PointedGSpace.cone f₀.hom :=
    RelSmash.desc (E := GTopPair.ofSpace E) (fun e x ↦ g (e, x)) hgc (fun a e x ↦ by
        obtain ⟨m, he⟩ := hex e
        have h1 := hg m (a • ⟨e, he⟩) (a • x)
        refine h1.trans ((congrArg (a • ·) (hg m ⟨e, he⟩ x)).trans ?_).symm
        change _ = conePoint f₀.hom _ (zigzag m (v (a • e)))
        rw [hv]
        rfl) (fun _ h ↦ h.elim) fun e ↦ by
        obtain ⟨m, he⟩ := hex e
        refine (hg m ⟨e, he⟩ X.obj.pt).trans ((congrArg (conePoint f₀.hom · _)
          (RelSmash.mk_pt _)).trans (conePoint_pt _ _))
  let Φ : hC.halfObj E X ⟶ hC.coneObj f₀ := ObjectProperty.homMk Φ₀
  -- the homotopy from the composite with `Q` to the inclusion
  let ψ : ∀ m : ℕ, slab v hv m (m + 1) → I × X.obj → PointedGSpace.cone f₁.hom := fun m e p ↦
    conePoint f₁.hom ((map (halfHom hC bD X).hom).1
      (RelSmash.mk (GTopPair.ofSpace B) X.obj ⟨m, e⟩ p.2)) (zigzag m (v e) ⊔ p.1)
  obtain ⟨k, hkc, hk⟩ := exists_glue_slabs hvc hv0 ψ
    (fun m ↦ (continuous_conePoint f₁.hom).comp (((map (halfHom hC bD X).hom).1.continuous.comp
      ((hmk m).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).prodMk
        (((hz m).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).sup
          (continuous_fst.comp continuous_snd)))) (by
      rintro m e h h' ⟨s, x⟩
      change conePoint f₁.hom _ (zigzag m (v e) ⊔ s) =
        conePoint f₁.hom _ (zigzag (m + 1) (v e) ⊔ s)
      rw [hz1 (hve h h'), hz2 (hve h h')]
      by_cases h2 : Even m
      · rw [ite_eq_left h2, sup_eq_left.2 (show s ≤ 1 from s.2.2), conePoint_one, conePoint_one]
        rfl
      · exact congrArg (fun p ↦ conePoint f₁.hom (RelSmash.mk (GTopPair.ofSpace D) X.obj p x) _)
          (hbD m e h h' h2))
  have hh : Homotopic (Φ₀ ≫ Q.hom) (coneIncl f₁.hom) := by
    refine RelSmash.homotopic_of (E := GTopPair.ofSpace E) (fun s e x ↦ k (e, (s, x)))
      (hkc.comp (by fun_prop)) (fun a s e x ↦ ?_) (fun _ _ h ↦ h.elim) (fun s e ↦ ?_)
      (fun e x ↦ ?_) fun e x ↦ ?_
    all_goals obtain ⟨m, he⟩ := hex e
    · have h1 := hk m (a • ⟨e, he⟩) (s, a • x)
      refine h1.trans ((congrArg (a • ·) (hk m ⟨e, he⟩ (s, x))).trans ?_).symm
      change _ = conePoint f₁.hom _ (zigzag m (v (a • e)) ⊔ s)
      rw [hv]
      rfl
    · refine (hk m ⟨e, he⟩ (s, X.obj.pt)).trans ((congrArg (conePoint f₁.hom · _)
        (RelSmash.mk_pt _)).trans (conePoint_pt _ _))
    · refine (hk m ⟨e, he⟩ (0, x)).trans ?_
      change conePoint f₁.hom _ (zigzag m (v e) ⊔ 0) = (map Q.hom).1 (g (e, x))
      rw [hg m ⟨e, he⟩ x, sup_eq_left.2 (show (0 : I) ≤ _ from (zigzag m (v e)).2.1)]
      rfl
    · refine (hk m ⟨e, he⟩ (1, x)).trans ?_
      change conePoint f₁.hom _ (zigzag m (v e) ⊔ 1) = _
      rw [sup_eq_right.2 (show _ ≤ (1 : I) from (zigzag m (v e)).2.2), conePoint_one]
      rfl
  intro a y
  refine mem_eulerTorsion_of_exact hC.suspension f₁ (coneInclHom hC f₁)
    (fun a ↦ (T.isConeExact a).exact_map_coneIncl hC f₁) (.slabSum hC hT X hS _ _) ?_
  have h1 : (T.h a).map (coneInclHom hC f₁) y = (T.h a).map Q ((T.h a).map Φ y) := by
    rw [← map_apply_comp]
    exact ((T.isConeExact a).map_apply_congr (f := Φ ≫ Q) (g := coneInclHom hC f₁) hh y).symm
  exact h1 ▸ map_mem_eulerTorsion hC.suspension Q (hW a _)

end Exhaustion

/-- **The localization vanishes on `𝔉_S`-numerable spaces.** Let `S` be a countable class of
continuous complex representations of the compact group `G` which belong to `𝒜`, closed under direct
sums. For each additive stable homology theory `h` over `𝒜`, each `𝔉_S`-numerable `G`-space `E`
and each `X` the localization `S⁻¹h_*(E⁺ ∧ X)` is zero. -/
theorem IsEulerAcyclic.of_isFamilyNumerable [CompactSpace G] (hT : T.IsAdditive)
    (hSA : S ≤ 𝒜.toAddSubmonoid) (hSc : S ≤ (AdmissibleReps.continuous G).toAddSubmonoid)
    (hSn : (S : Set (ComplexRepClass G)).Countable) {E : Type u} [TopologicalSpace E]
    [MulAction G E] [ContinuousSMul G E] (hE : IsFamilyNumerable (eulerFamily S) E)
    (X : C.FullSubcategory) : T.IsEulerAcyclic hC.suspension S (hC.halfObj E X) := by
  obtain ⟨v, hvc, hv0, hvG, h⟩ := hE.exists_exhaustion_of_countable hSc hSn
  exact .of_exhaustion hC hT X hvc hv0 hvG fun n ↦ by
    obtain ⟨W, hW, f, hf⟩ := h n
    exact ⟨W, hSA hW, hW, f, hf⟩

end StableHomologyTheoryOver

end TopComb


