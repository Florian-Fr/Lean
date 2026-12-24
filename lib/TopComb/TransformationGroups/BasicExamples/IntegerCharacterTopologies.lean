module

public import TauCeti.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Topologies on the integers defined by characters

For `z` in the circle group, `TopComb.zpowTopology z` is the coarsest topology on `ℤ` for which
`n ↦ zⁿ` is continuous. It is a group topology, `n ↦ wⁿ` is continuous for it if and only if `w`
is a power of `z` (`TopComb.continuous_zpowTopology_iff`), and the topologies for `z` and `w` agree
if and only if `z` and `w` generate the same subgroup (`TopComb.zpowTopology_eq_iff`).

`TopComb.integerCharacterTopology c` is the coarsest topology for which `n ↦ exp(2 π i c n)` is
continuous, and `TopComb.integerBohrTopology` is the coarsest topology for which all these
functions, `c ∈ ℝ`, are continuous. The latter is a group topology without a countable base
(`TopComb.not_firstCountableTopology_integerBohrTopology`): a sequence which converges to `0` is
eventually `0`, but `0` is not isolated.

T. tom Dieck, *Transformation Groups*, Exercise 13 of I.(1.25); see also E. Hewitt and K. A. Ross,
*Abstract Harmonic Analysis I*, (4.22).
-/

@[expose] public section

open Set Topology Filter Function

namespace TopComb

/-! ### The topology defined by one element of the circle -/

/-- The coarsest topology on `ℤ` for which `n ↦ zⁿ` is continuous. -/
@[instance_reducible]
noncomputable def zpowTopology (z : Circle) : TopologicalSpace ℤ :=
  .induced (fun n : ℤ => z ^ n) inferInstance

theorem isTopologicalAddGroup_zpowTopology (z : Circle) :
    @IsTopologicalAddGroup ℤ (zpowTopology z) _ := by
  let f : ℤ →+ Additive Circle := (zmultiplesHom (Additive Circle)) (Additive.ofMul z)
  exact isTopologicalAddGroup_induced f

/-- The powers of an element of infinite order are dense in the circle. -/
theorem denseRange_zpow_circle {z : Circle} (hz : orderOf z = 0) :
    DenseRange fun n : ℤ => z ^ n := by
  obtain ⟨x, rfl⟩ := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).surjective z
  have hx : addOrderOf x = 0 := by
    rw [addOrderOf_eq_zero_iff']
    intro n hn hx
    rw [orderOf_eq_zero_iff'] at hz
    refine hz n hn ?_
    rw [AddCircle.homeomorphCircle_apply, ← AddCircle.toCircle_nsmul, hx, AddCircle.toCircle_zero]
  have h := (AddCircle.denseRange_zsmul_iff.2 hx)
  convert (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).surjective.denseRange.comp h
    (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).continuous using 1
  ext n
  simp [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_zsmul]

/-- If `n ↦ wⁿ` is continuous for the topology defined by an element `z` of infinite order, then
the closure of `{(zⁿ, wⁿ)}` is the graph of a continuous character, so `w` is a power of `z`. -/
theorem exists_eq_zpow_of_continuous_of_orderOf_eq_zero {z w : Circle} (hz : orderOf z = 0)
    (h : Continuous[zpowTopology z, _] fun n : ℤ => w ^ n) : ∃ a : ℤ, w = z ^ a := by
  let f : Multiplicative ℤ →* Circle × Circle := zpowersHom _ (z, w)
  let C : Subgroup (Circle × Circle) := f.range.topologicalClosure
  have hf (n : ℤ) : f (Multiplicative.ofAdd n) = (z ^ n, w ^ n) := by simp [f]
  have hC : IsClosed (C : Set (Circle × Circle)) := f.range.isClosed_topologicalClosure
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC.isCompact
  let p : C →* Circle := (MonoidHom.fst _ _).comp C.subtype
  have hp : Continuous p := continuous_fst.comp continuous_subtype_val
  have hmem (n : ℤ) : (z ^ n, w ^ n) ∈ C :=
    Subgroup.le_topologicalClosure _ ⟨Multiplicative.ofAdd n, hf n⟩
  have hs : Surjective p := by
    rw [← range_eq_univ, ← (isCompact_range hp).isClosed.closure_eq]
    refine eq_univ_of_univ_subset ?_
    rw [← (denseRange_zpow_circle hz).closure_range]
    exact closure_mono (range_subset_iff.2 fun n => ⟨⟨_, hmem n⟩, rfl⟩)
  have hinj : Injective p := by
    rw [injective_iff_map_eq_one]
    rintro ⟨⟨a, b⟩, hab⟩ (rfl : a = 1)
    refine Subtype.ext (Prod.ext rfl ?_)
    by_contra hb
    obtain ⟨W, hW, hWc, hWb⟩ : ∃ W ∈ 𝓝 (1 : Circle), IsClosed W ∧ b ∉ W := by
      obtain ⟨W, hW, hWc, hWb⟩ := exists_mem_nhds_isClosed_subset
        (isOpen_compl_singleton.mem_nhds (Ne.symm hb) : {b}ᶜ ∈ 𝓝 (1 : Circle))
      exact ⟨W, hW, hWc, fun h => hWb h rfl⟩
    have ht := @Continuous.tendsto ℤ _ (zpowTopology z) _ _ h 0
    have h0 : (fun n : ℤ => w ^ n) ⁻¹' W ∈ @nhds ℤ (zpowTopology z) 0 :=
      ht (by simpa using hW)
    rw [zpowTopology, nhds_induced, zpow_zero] at h0
    obtain ⟨U, hU, hUW⟩ := h0
    have hab' : ((1, b) : Circle × Circle) ∈ closure (f.range : Set (Circle × Circle)) := hab
    have hN : U ×ˢ Wᶜ ∈ 𝓝 ((1, b) : Circle × Circle) :=
      prod_mem_nhds hU (hWc.isOpen_compl.mem_nhds hWb)
    obtain ⟨-, ⟨hu, hv⟩, ⟨n, rfl⟩⟩ := mem_closure_iff_nhds.1 hab' _ hN
    induction n using Multiplicative.rec with | ofAdd n =>
    rw [hf] at hu hv
    exact hv (hUW hu)
  let e : C ≃* Circle := MulEquiv.ofBijective p ⟨hinj, hs⟩
  have he : Continuous e.symm :=
    (hp.homeoOfEquivCompactToT2 (f := e.toEquiv)).symm.continuous
  let χ : Circle →ₜ* Circle :=
    ⟨(MonoidHom.snd _ _).comp (C.subtype.comp e.symm.toMonoidHom),
      continuous_snd.comp (continuous_subtype_val.comp he)⟩
  obtain ⟨a, ha, -⟩ := χ.existsUnique_circle_eq_zpow
  refine ⟨a, ?_⟩
  rw [← ha z]
  have h1 : e.symm z = ⟨(z, w), by simpa using hmem 1⟩ := by
    rw [MulEquiv.symm_apply_eq]; rfl
  change w = (e.symm z).1.2
  rw [h1]

/-- The function `n ↦ wⁿ` is continuous for the topology defined by `z` if and only if `w` is a
power of `z`. -/
theorem continuous_zpowTopology_iff {z w : Circle} :
    Continuous[zpowTopology z, _] (fun n : ℤ => w ^ n) ↔ w ∈ Subgroup.zpowers z := by
  constructor
  · intro h
    rcases eq_or_ne (orderOf z) 0 with hz | hz
    · obtain ⟨a, rfl⟩ := exists_eq_zpow_of_continuous_of_orderOf_eq_zero hz h
      exact ⟨a, rfl⟩
    · -- `z` is a primitive root of unity of order `q`, and `w ^ q = 1`
      have hq : w ^ orderOf z = 1 := by
        let := zpowTopology z
        have h1 : Inseparable (orderOf z : ℤ) (0 : ℤ) := by
          refine (IsInducing.induced (fun n : ℤ => z ^ n)).inseparable_iff.1 ?_
          rw [zpow_natCast, pow_orderOf_eq_one, zpow_zero]
        simpa using (h1.map h).eq
      have hz' : IsPrimitiveRoot (z : ℂ) (orderOf z) :=
        (IsPrimitiveRoot.orderOf z).map_of_injective (f := Circle.coeHom) Subtype.val_injective
      have : NeZero (orderOf z) := ⟨hz⟩
      obtain ⟨i, -, hi⟩ := hz'.eq_pow_of_pow_eq_one (ξ := (w : ℂ)) (by
        rw [← Circle.coe_pow, hq, Circle.coe_one])
      exact ⟨i, Circle.ext (by simpa using hi)⟩
  · rintro ⟨a, rfl⟩
    have h : Continuous[zpowTopology z, _] fun n : ℤ => (z ^ n) ^ a :=
      @Continuous.comp ℤ Circle Circle (zpowTopology z) _ _ _ _ (continuous_zpow a)
        continuous_induced_dom
    simpa only [← zpow_mul, mul_comm] using h

theorem zpowTopology_le_iff {z w : Circle} :
    zpowTopology z ≤ zpowTopology w ↔ w ∈ Subgroup.zpowers z := by
  rw [← continuous_zpowTopology_iff, continuous_iff_le_induced, zpowTopology, zpowTopology]

/-- The topologies on `ℤ` defined by `z` and `w` agree if and only if `z` and `w` generate the same
subgroup of the circle. -/
theorem zpowTopology_eq_iff {z w : Circle} :
    zpowTopology z = zpowTopology w ↔ Subgroup.zpowers z = Subgroup.zpowers w := by
  rw [le_antisymm_iff, zpowTopology_le_iff, zpowTopology_le_iff,
    le_antisymm_iff (a := Subgroup.zpowers z),
    Subgroup.zpowers_le, Subgroup.zpowers_le, and_comm]

/-! ### The topologies defined by real numbers -/

/-- The coarsest topology on `ℤ` for which `n ↦ exp(2 π i c n) ∈ ℂ` is continuous. -/
@[instance_reducible]
noncomputable def integerCharacterTopology (c : ℝ) : TopologicalSpace ℤ :=
  .induced (fun n : ℤ => Complex.exp (2 * Real.pi * Complex.I * c * n)) inferInstance

theorem coe_exp_zpow (c : ℝ) (n : ℤ) :
    ((Circle.exp (2 * Real.pi * c) ^ n : Circle) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * c * n) := by
  rw [Circle.coe_zpow, Circle.coe_exp, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

theorem integerCharacterTopology_eq (c : ℝ) :
    integerCharacterTopology c = zpowTopology (Circle.exp (2 * Real.pi * c)) := by
  have h : (fun n : ℤ => Complex.exp (2 * Real.pi * Complex.I * c * n)) =
      ((↑) : Circle → ℂ) ∘ fun n : ℤ => Circle.exp (2 * Real.pi * c) ^ n :=
    funext fun n => (coe_exp_zpow c n).symm
  rw [integerCharacterTopology, h]
  exact induced_compose.symm

theorem exp_mem_zpowers_iff {c d : ℝ} :
    Circle.exp (2 * Real.pi * d) ∈ Subgroup.zpowers (Circle.exp (2 * Real.pi * c)) ↔
      ∃ a b : ℤ, d = a * c + b := by
  rw [Subgroup.mem_zpowers_iff]
  refine exists_congr fun a => ?_
  rw [← Circle.exp_zsmul, eq_comm, Circle.exp_eq_exp]
  refine exists_congr fun b => ?_
  have := Real.pi_pos
  rw [zsmul_eq_mul]
  constructor
  · intro h
    have : 2 * Real.pi * d = 2 * Real.pi * (a * c + b) := by linarith
    exact mul_left_cancel₀ (by positivity) this
  · rintro rfl
    ring

/-- The topologies defined by `c` and `d` agree if and only if `ℤ c + ℤ = ℤ d + ℤ`. -/
theorem integerCharacterTopology_eq_iff {c d : ℝ} :
    integerCharacterTopology c = integerCharacterTopology d ↔
      (∃ a b : ℤ, d = a * c + b) ∧ ∃ a b : ℤ, c = a * d + b := by
  rw [integerCharacterTopology_eq, integerCharacterTopology_eq, le_antisymm_iff,
    zpowTopology_le_iff, zpowTopology_le_iff, exp_mem_zpowers_iff, exp_mem_zpowers_iff]

/-- For irrational `c`, the topologies defined by `c` and `d` agree if and only if `d - c` or
`d + c` is an integer. -/
theorem integerCharacterTopology_eq_iff_of_irrational {c d : ℝ} (hc : Irrational c) :
    integerCharacterTopology c = integerCharacterTopology d ↔
      ∃ b : ℤ, d = c + b ∨ d = -c + b := by
  rw [integerCharacterTopology_eq_iff]
  constructor
  · rintro ⟨⟨a, b, rfl⟩, a', b', h⟩
    have h1 : ((a' * a - 1 : ℤ) : ℝ) * c = ((-(a' * b + b') : ℤ) : ℝ) := by
      push_cast; linarith
    have h2 : a' * a - 1 = 0 := by
      by_contra h2
      exact ((hc.intCast_mul h2).ne_int _) h1
    refine ⟨b, ?_⟩
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' (sub_eq_zero.1 h2) with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · left; simp
    · right; simp
  · rintro ⟨b, rfl | rfl⟩
    · exact ⟨⟨1, b, by simp⟩, 1, -b, by simp⟩
    · exact ⟨⟨-1, b, by simp⟩, -1, b, by simp⟩

/-- For rational numbers `c` and `d`, the topologies agree if and only if `c` and `d` have the same
denominator. -/
theorem integerCharacterTopology_eq_iff_of_rat {c d : ℚ} :
    integerCharacterTopology c = integerCharacterTopology d ↔ c.den = d.den := by
  have key : ∀ {c d : ℚ}, (∃ a b : ℤ, (d : ℝ) = a * c + b) ↔ d.den ∣ c.den := by
    intro c d
    constructor
    · rintro ⟨a, b, h⟩
      have h' : d = a * c + b := by exact_mod_cast h
      have h1 : d * c.den = ((a * c.num + b * c.den : ℤ) : ℚ) := by
        rw [h', add_mul, mul_assoc, Rat.mul_den_eq_num]; push_cast; ring
      have h2 : ((d.den : ℕ) : ℤ) ∣ d.num * c.den := by
        refine ⟨a * c.num + b * c.den, ?_⟩
        have h3 : (d.num : ℚ) = d * d.den := (Rat.mul_den_eq_num d).symm
        have : (d.num : ℚ) * c.den = d.den * ((a * c.num + b * c.den : ℤ) : ℚ) := by
          rw [← h1, h3]; ring
        exact_mod_cast this
      have hcop : IsCoprime ((d.den : ℕ) : ℤ) d.num := by
        rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
        exact d.reduced
      exact_mod_cast hcop.dvd_of_dvd_mul_left h2
    · rintro ⟨k, hk⟩
      obtain ⟨u, v, huv⟩ : IsCoprime c.num ((c.den : ℕ) : ℤ) := by
        rw [Int.isCoprime_iff_gcd_eq_one]; exact c.reduced
      refine ⟨d.num * k * u, d.num * k * v, ?_⟩
      have h1 : (d : ℚ) = ((d.num * k * u : ℤ) : ℚ) * c + ((d.num * k * v : ℤ) : ℚ) := by
        have hc : (c.den : ℚ) ≠ 0 := by exact_mod_cast c.den_ne_zero
        have hd : (d.den : ℚ) ≠ 0 := by exact_mod_cast d.den_ne_zero
        have h2 : (u : ℚ) * c.num + v * c.den = 1 := by exact_mod_cast huv
        have h3 : (c.num : ℚ) = c * c.den := (Rat.mul_den_eq_num c).symm
        have h4 : (d.num : ℚ) = d * d.den := (Rat.mul_den_eq_num d).symm
        have h5 : (c.den : ℚ) = d.den * k := by exact_mod_cast hk
        have h6 : (c.den : ℚ) * (u * c + v) = 1 := by rw [← h2, h3]; ring
        push_cast
        calc d = d * (c.den * (u * c + v)) := by rw [h6, mul_one]
          _ = _ := by rw [h5, h4]; ring
      exact_mod_cast congrArg (Rat.cast : ℚ → ℝ) h1
  rw [integerCharacterTopology_eq_iff, key, key]
  exact ⟨fun h => Nat.dvd_antisymm h.2 h.1, fun h => ⟨h ▸ dvd_rfl, h ▸ dvd_rfl⟩⟩

/-! ### A group topology without a countable base -/

/-- The coarsest topology on `ℤ` for which all functions `n ↦ exp(2 π i c n)`, `c ∈ ℝ`, are
continuous (the Bohr topology of `ℤ`). -/
@[instance_reducible]
noncomputable def integerBohrTopology : TopologicalSpace ℤ :=
  ⨅ c : ℝ, integerCharacterTopology c

/-- The homomorphism `n ↦ (exp(2 π i c n))_c` into the product of circles indexed by `ℝ`. -/
noncomputable def integerBohrHom : ℤ →+ (ℝ → Additive Circle) :=
  zmultiplesHom _ fun c => Additive.ofMul (Circle.exp (2 * Real.pi * c))

theorem integerBohrHom_apply (n : ℤ) (c : ℝ) :
    integerBohrHom n c = Additive.ofMul (Circle.exp (2 * Real.pi * c) ^ n) :=
  rfl

theorem integerBohrTopology_eq_induced :
    integerBohrTopology = .induced integerBohrHom inferInstance := by
  rw [Pi.topologicalSpace, induced_iInf]
  refine iInf_congr fun c => ?_
  rw [integerCharacterTopology_eq, induced_compose]
  rfl

theorem isTopologicalAddGroup_integerBohrTopology :
    @IsTopologicalAddGroup ℤ integerBohrTopology _ := by
  rw [integerBohrTopology_eq_induced]
  exact isTopologicalAddGroup_induced integerBohrHom

/-- A sequence of integers which converges to `0` in the Bohr topology has a zero term: otherwise
`∫₀¹ exp(2 π i c uₖ) dc = 0` would converge to `1`. -/
theorem exists_eq_zero_of_tendsto_integerBohrTopology {u : ℕ → ℤ}
    (hu : Tendsto u atTop (@nhds ℤ integerBohrTopology 0)) : ∃ k, u k = 0 := by
  by_contra! hne
  have h1 (c : ℝ) : Tendsto (fun k => Complex.exp (2 * Real.pi * Complex.I * c * u k)) atTop
      (𝓝 1) := by
    have h : Tendsto (fun n : ℤ => Complex.exp (2 * Real.pi * Complex.I * c * n))
        (@nhds ℤ integerBohrTopology 0) (𝓝 1) := by
      have h2 : Continuous[integerBohrTopology, _]
          (fun n : ℤ => Complex.exp (2 * Real.pi * Complex.I * c * n)) :=
        continuous_iInf_dom (i := c) continuous_induced_dom
      simpa using @Continuous.tendsto ℤ _ integerBohrTopology _ _ h2 0
    exact h.comp hu
  have h2 := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (a := 0) (b := 1)
    (μ := MeasureTheory.volume)
    (F := fun k (c : ℝ) => Complex.exp (2 * Real.pi * Complex.I * c * u k))
    (f := fun _ => 1) (l := atTop) (fun _ => 1)
    (.of_forall fun k => (by fun_prop : Continuous fun c : ℝ =>
      Complex.exp (2 * Real.pi * Complex.I * c * u k)).aestronglyMeasurable)
    (.of_forall fun k => .of_forall fun c _ => by
      rw [← coe_exp_zpow, Circle.norm_coe])
    (by simp) (.of_forall fun c _ => h1 c)
  have h3 (k : ℕ) : ∫ c : ℝ in 0..1, Complex.exp (2 * Real.pi * Complex.I * c * u k) = 0 := by
    have hk : (2 * Real.pi * Complex.I * u k : ℂ) ≠ 0 :=
      mul_ne_zero Complex.two_pi_I_ne_zero (by exact_mod_cast hne k)
    have := integral_exp_mul_complex (a := 0) (b := 1) hk
    simp only [mul_right_comm (2 * Real.pi * Complex.I) (_ : ℂ) (u k : ℂ)]
    rw [this, Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      mul_comm (2 * Real.pi * Complex.I), Complex.exp_int_mul_two_pi_mul_I, sub_self, zero_div]
  simp only [h3] at h2
  have := tendsto_nhds_unique h2 tendsto_const_nhds
  simp at this

/-- Every neighbourhood of `0` in the Bohr topology of `ℤ` contains an integer `≠ 0`. -/
theorem zero_mem_closure_integerBohrTopology :
    (0 : ℤ) ∈ @closure ℤ integerBohrTopology {0}ᶜ := by
  rw [@mem_closure_iff_nhds _ integerBohrTopology]
  intro U hU
  rw [integerBohrTopology_eq_induced, nhds_induced, map_zero] at hU
  obtain ⟨W, hW, hWU⟩ := hU
  obtain ⟨V, hV, hVW⟩ : ∃ V ∈ 𝓝 (0 : ℝ → Additive Circle), ∀ v ∈ V, ∀ w ∈ V, v - w ∈ W := by
    have h : Tendsto (fun p : (ℝ → Additive Circle) × (ℝ → Additive Circle) => p.1 - p.2)
        (𝓝 (0, 0)) (𝓝 0) := by
      have := (continuous_sub (G := ℝ → Additive Circle)).tendsto (0, 0)
      simpa using this
    have h' := h hW
    rw [nhds_prod_eq, Filter.mem_map, mem_prod_same_iff] at h'
    obtain ⟨V, hV, h⟩ := h'
    exact ⟨V, hV, fun v hv w hw => h (mk_mem_prod hv hw)⟩
  obtain ⟨x, hx⟩ := exists_clusterPt_of_compactSpace
    (map (fun n : ℕ => integerBohrHom n) atTop)
  have hxV : (fun y => y - x) ⁻¹' V ∈ 𝓝 x :=
    (continuous_id.sub continuous_const).continuousAt (by simpa using hV)
  have hf := (mapClusterPt_iff_frequently.1 hx) _ hxV
  obtain ⟨m, hm⟩ := hf.exists
  obtain ⟨n, hn, hmn⟩ := (hf.and_eventually (eventually_gt_atTop m)).exists
  refine ⟨(n : ℤ) - m, hWU ?_, ?_⟩
  · have := hVW _ hn _ hm
    rwa [mem_preimage, map_sub, ← sub_sub_sub_cancel_right _ _ x]
  · simp only [mem_compl_iff, mem_singleton_iff]
    omega

/-- The Bohr topology of `ℤ` has no countable neighbourhood base at `0`. -/
theorem not_firstCountableTopology_integerBohrTopology :
    ¬ @FirstCountableTopology ℤ integerBohrTopology := by
  intro h
  let := integerBohrTopology
  obtain ⟨u, hu, hu'⟩ := mem_closure_iff_seq_limit.1 zero_mem_closure_integerBohrTopology
  obtain ⟨k, hk⟩ := exists_eq_zero_of_tendsto_integerBohrTopology hu'
  exact hu k hk

end TopComb
