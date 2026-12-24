module

public import TopComb.EquivariantHomotopy.LocalizationFamilies.Exhaustion
public import TopComb.TransformationGroups.FamilyJoin.Classifying

/-!
# The family of isotropy groups on the unit spheres of a class of representations

Let `S` be a class of complex representations of the finite group `G`, closed under direct sums. The
family `𝔉_S` (`TopComb.eulerFamily S`) consists of the isotropy groups of the points `v ≠ 0` of the
representations `V` of `S`, that is, of the isotropy groups on the unit spheres `S(V)` (T. tom
Dieck, *Transformation Groups*, de Gruyter, 1987, III.(3.11), p. 194).

* `IsFamilyNumerable.exists_exhaustion`: on an `𝔉_S`-numerable `G`-space `E` there is an invariant
  continuous function `v : E → [0, ∞[` such that for each `n` there is a `G`-map from `E` to a
  representation of `S` without zeros in `{v ≤ n}`;
* `StableHomologyTheory.IsEulerAcyclic.of_isFamilyNumerable`: for each additive stable homology
  theory `h`, each `𝔉_S`-numerable `G`-space `E` and each `X` the localization `S⁻¹h_*(E⁺ ∧ X)` is
  zero.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory unitInterval TauCeti

universe u v w

namespace TopComb

section Family

variable {G : Type u} [Group G] (S : AddSubmonoid (ComplexRepClass G))

/-- **The family `𝔉_S`** of the isotropy groups on the unit spheres `S(V)` of the representations
`V` of the class `S` (T. tom Dieck, *Transformation Groups*, III.(3.11), p. 194), described as the
set of the isotropy groups of the points `v ≠ 0` of `V`. -/
def eulerFamily : Set (Subgroup G) :=
  {H | ∃ V : ComplexRep G, ComplexRepClass.mk V ∈ S ∧ ∃ v : V, v ≠ 0 ∧ MulAction.stabilizer G v = H}

variable {S}

/-- There is one representation `V` of `S` in which all groups of the family have fixed points
`v ≠ 0`. -/
theorem exists_rep_fixed_ne_zero [Finite G] : ∃ V : ComplexRep G, ComplexRepClass.mk V ∈ S ∧
    ∀ H ∈ eulerFamily S, ∃ v : V, v ≠ 0 ∧ H ≤ MulAction.stabilizer G v := by
  have key : ∀ 𝔄 : Set (Subgroup G), 𝔄.Finite → 𝔄 ⊆ eulerFamily S →
      ∃ V : ComplexRep G, ComplexRepClass.mk V ∈ S ∧
        ∀ H ∈ 𝔄, ∃ v : V, v ≠ 0 ∧ H ≤ MulAction.stabilizer G v := fun 𝔄 h𝔄 ↦ by
    induction 𝔄, h𝔄 using Set.Finite.induction_on with
    | empty => exact fun _ ↦ ⟨.zero G, S.zero_mem, fun _ h ↦ h.elim⟩
    | @insert K 𝔄 _ _ ih =>
      intro h
      obtain ⟨V, hV, hV'⟩ := ih ((subset_insert _ _).trans h)
      obtain ⟨W, hW, w, hw, hwK⟩ := h (mem_insert _ _)
      refine ⟨V.prod W, S.add_mem hV hW, fun H hH ↦ ?_⟩
      rcases hH with rfl | hH
      · refine ⟨((0, w) : V × W), fun h0 ↦ hw (congrArg Prod.snd h0), fun g hg ↦ ?_⟩
        rw [← hwK] at hg
        exact Prod.ext (smul_zero g) hg
      · obtain ⟨v, hv, hvH⟩ := hV' H hH
        exact ⟨((v, 0) : V × W), fun h0 ↦ hv (congrArg Prod.fst h0), fun g hg ↦
          Prod.ext (hvH hg) (smul_zero g)⟩
  exact key _ (toFinite _) subset_rfl

variable [Finite G] [TopologicalSpace G] [DiscreteTopology G] {E : Type u} [TopologicalSpace E]
  [MulAction G E]

omit [Finite G] [TopologicalSpace G] [DiscreteTopology G] in
/-- Finitely many `G`-maps to representations of `S` give a `G`-map whose zeros are common zeros. -/
theorem exists_equivariantMap_common_zeros {V : ComplexRep G} (hV : ComplexRepClass.mk V ∈ S)
    (q : ℕ → EquivariantMap G E V) (n : ℕ) : ∃ W : ComplexRep G, ComplexRepClass.mk W ∈ S ∧
      ∃ f : EquivariantMap G E W, ∀ e, ∀ k ≤ n, q k e ≠ 0 → f e ≠ 0 := by
  induction n with
  | zero =>
    refine ⟨V, hV, q 0, fun e k hk h ↦ ?_⟩
    obtain rfl := Nat.le_zero.1 hk
    exact h
  | succ n ih =>
    obtain ⟨W, hW, f, hf⟩ := ih
    refine ⟨W.prod V, S.add_mem hW hV, ⟨⟨fun e ↦ ((f e, q (n + 1) e) : W × V),
      f.continuous.prodMk (q (n + 1)).continuous⟩, fun g e ↦
        Prod.ext (f.map_smul g e) ((q (n + 1)).map_smul g e)⟩, fun e k hk h h0 ↦ ?_⟩
    rcases Nat.le_succ_iff.1 hk with hk | rfl
    · exact hf e k hk h (congrArg Prod.fst h0)
    · exact h (congrArg Prod.snd h0)

/-- **Exhaustion of `𝔉_S`-numerable spaces.** On an `𝔉_S`-numerable `G`-space `E` there is an
invariant continuous function `v ≥ 0` such that for each `n` there are a representation `W` of the
class `S` and a `G`-map `E → W` without zeros in `{v ≤ n}`. -/
theorem IsFamilyNumerable.exists_exhaustion (hE : IsFamilyNumerable (eulerFamily S) E) :
    ∃ v : E → ℝ, Continuous v ∧ (∀ e, 0 ≤ v e) ∧ (∀ (g : G) e, v (g • e) = v e) ∧
      ∀ n : ℕ, ∃ W : ComplexRep G, ComplexRepClass.mk W ∈ S ∧ ∃ f : EquivariantMap G E W,
        ∀ e, v e ≤ n → f e ≠ 0 := by
  classical
  obtain ⟨V, hV, hfix⟩ := exists_rep_fixed_ne_zero (S := S)
  choose! a ha haH using hfix
  -- the `G`-map from the sum of the orbits `G/H` to `V ∖ {0}`
  let c : (Σ H : eulerFamily S, G ⧸ (H : Subgroup G)) → V := fun p ↦
    Quotient.liftOn' p.2 (fun g ↦ g • a p.1) fun g g' h ↦ by
      have h1 := haH _ p.1.2 (QuotientGroup.leftRel_apply.1 h)
      rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff] at h1
      exact h1.symm
  have hc0 : ∀ p, c p ≠ 0 := by
    rintro ⟨H, x⟩ h
    induction x using QuotientGroup.induction_on with
    | H g => exact ha _ H.2 ((smul_eq_zero_iff_eq g).1 h)
  have hcG : ∀ (g : G) p, c (g • p) = g • c p := by
    rintro g ⟨H, x⟩
    induction x using QuotientGroup.induction_on with
    | H g' => exact mul_smul g g' _
  have hcc : Continuous c := continuous_sigma fun H ↦
    isQuotientMap_quot_mk.continuous_iff.2
      (continuous_of_discreteTopology (f := fun g : G ↦ g • a H))
  obtain ⟨M, hM⟩ := (finite_range fun p ↦ ‖c p‖).bddAbove
  have hM' : ∀ p, ‖c p‖ ≤ M := fun p ↦ hM ⟨p, rfl⟩
  -- the locally finite partition of unity given by a classifying map
  let φ := hE.classifyingMap
  let π : ℕ → C(E, ℝ) := fun n ↦
    ⟨fun e ↦ (φ e).weight n, (MilnorJoin.continuous_weight n).comp φ.continuous⟩
  have hπ0 : ∀ n e, 0 ≤ π n e := fun n e ↦ (φ e).nonneg n
  have hπ1 : ∀ e, HasSum (fun n ↦ π n e) 1 := fun e ↦ (φ e).sum
  have hπG : ∀ n (g : G) e, π n (g • e) = π n e := fun n g e ↦
    (congrArg (fun x ↦ MilnorJoin.weight x n) (φ.map_smul g e) :
      (φ (g • e)).weight n = (g • φ e).weight n)
  let t := doldPartition hπ0 hπ1
  have htG : ∀ n (g : G) e, t n (g • e) = t n e := fun n g e ↦ doldPartition_smul hπ0 hπ1 hπG n g e
  have htπ : ∀ {n e}, t n e ≠ 0 → 0 < (φ e).weight n := fun h ↦
    (hπ0 _ _).lt_of_ne' (doldPartition_ne_zero hπ0 hπ1 h)
  let q₀ : ℕ → E → V := fun n e ↦
    if h : 0 < (φ e).weight n then (t n e : ℝ) • c ((φ e).label n h) else 0
  have hq₀ : ∀ n e, ‖q₀ n e‖ ≤ t n e * M := fun n e ↦ by
    by_cases h : 0 < (φ e).weight n
    · rw [show q₀ n e = _ from dite_eq_left h, norm_smul, Real.norm_of_nonneg (t.nonneg n e)]
      exact mul_le_mul_of_nonneg_left (hM' _) (t.nonneg n e)
    · have h1 : t n e = 0 := by
        by_contra h1
        exact h (htπ h1)
      rw [show q₀ n e = _ from dite_eq_right h, norm_zero, h1, zero_mul]
  have hqc : ∀ n, Continuous (q₀ n) := fun n ↦ continuous_iff_continuousAt.2 fun e ↦ by
    by_cases h : 0 < (φ e).weight n
    · have hO : IsOpen {e | 0 < (φ e).weight n} := isOpen_lt continuous_const (π n).continuous
      refine (hO.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨e, h⟩)).1 ?_
      have h1 : Continuous fun e' : {e | 0 < (φ e).weight n} ↦
          (t n e' : ℝ) • c ((φ e').label n e'.2) :=
        ((t n).continuous.comp continuous_subtype_val).smul (hcc.comp
          ((MilnorJoin.continuous_label n).comp ((φ.continuous.comp
            continuous_subtype_val).subtype_mk fun e' ↦ e'.2)))
      exact (h1.congr fun e' ↦ (show q₀ n e' = _ from dite_eq_left e'.2).symm).continuousAt
    · have h1 : t n e = 0 := by
        by_contra h1
        exact h (htπ h1)
      have h2 : q₀ n e = 0 := dite_eq_right h
      rw [ContinuousAt, h2]
      refine squeeze_zero_norm (hq₀ n) ?_
      have h3 := ((t n).continuous.mul_const M).tendsto e
      rwa [h1, zero_mul] at h3
  have hqG : ∀ n (g : G) e, q₀ n (g • e) = g • q₀ n e := fun n g e ↦ by
    have h1 : φ (g • e) = g • φ e := φ.map_smul g e
    have h2 : ∀ x y : FamilyClassifyingSpace (eulerFamily S), x = g • y → ∀ r : ℝ,
        (if h : 0 < x.weight n then r • c (x.label n h) else 0) =
          g • if h : 0 < y.weight n then r • c (y.label n h) else 0 := by
      rintro _ y rfl r
      by_cases h : 0 < y.weight n
      · have h' : 0 < (g • y).weight n := h
        rw [dite_eq_left h, dite_eq_left h', smul_comm g r]
        exact congrArg (r • ·) (hcG g _)
      · have h' : ¬ 0 < (g • y).weight n := h
        rw [dite_eq_right h, dite_eq_right h', smul_zero]
    refine Eq.trans ?_ (h2 _ _ h1 (t n e))
    change (if h : 0 < (φ (g • e)).weight n then t n (g • e) • c ((φ (g • e)).label n h) else 0) = _
    rw [htG]
  let q : ℕ → EquivariantMap G E V := fun n ↦ ⟨⟨q₀ n, hqc n⟩, hqG n⟩
  have hq : ∀ n e, t n e ≠ 0 → q n e ≠ 0 := fun n e h ↦ by
    change q₀ n e ≠ 0
    rw [show q₀ n e = _ from dite_eq_left (htπ h)]
    exact smul_ne_zero h (hc0 _)
  -- the function `v = ∑ n t_n`
  refine ⟨fun e ↦ ∑ᶠ n : ℕ, (n : ℝ) * t n e, continuous_finsum (fun n ↦ continuous_const.mul
    (t n).continuous) (t.locallyFinite.subset fun n e h ↦ right_ne_zero_of_mul h),
      fun e ↦ finsum_nonneg fun n ↦ mul_nonneg n.cast_nonneg (t.nonneg n e), fun g e ↦ by
        simp only [htG], fun N ↦ ?_⟩
  obtain ⟨W, hW, f, hf⟩ := exists_equivariantMap_common_zeros hV q N
  refine ⟨W, hW, f, fun e he ↦ ?_⟩
  obtain ⟨n, hn, h⟩ : ∃ n ≤ N, t n e ≠ 0 := by
    by_contra! h
    have hs : (Function.support fun n : ℕ ↦ (n : ℝ) * t n e) ⊆ t.finsupport e := fun n hn ↦
      (t.mem_finsupport e).2 (right_ne_zero_of_mul hn)
    change ∑ᶠ n : ℕ, (n : ℝ) * t n e ≤ N at he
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
  exact hf e n hn (hq n e h)

end Family

namespace StableHomologyTheory

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {C : ObjectProperty (PointedGSpace.{u} G)} {A : Type*} [AddCommGroup A] [DecidableEq A]
  {T : StableHomologyTheory.{u, u, w} C A} (hC : IsFamilyStable C)
  {S : AddSubmonoid (ComplexRepClass G)}

/-- **The localization vanishes on `𝔉_S`-numerable spaces**: for each additive stable homology
theory `h`, each `𝔉_S`-numerable `G`-space `E` and each `X` the localization `S⁻¹h_*(E⁺ ∧ X)` is
zero. -/
theorem IsEulerAcyclic.of_isFamilyNumerable (hT : T.IsAdditive) {E : Type u} [TopologicalSpace E]
    [MulAction G E] [ContinuousSMul G E] (hE : IsFamilyNumerable (eulerFamily S) E)
    (X : C.FullSubcategory) : T.IsEulerAcyclic hC.suspension S (hC.halfObj E X) := by
  obtain ⟨v, hvc, hv0, hvG, h⟩ := hE.exists_exhaustion
  exact .of_exhaustion hC hT X hvc hv0 hvG h

end StableHomologyTheory

end TopComb
