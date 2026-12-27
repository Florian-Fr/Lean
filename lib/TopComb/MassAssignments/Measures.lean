module

public import TopComb.Cohomology.FieldDirectedUnion
public import TopComb.MassAssignments.BundleIota
public import TopComb.MassAssignments.Hyperplanes

/-!
# Partitions of measures by the zero sets of functions

Let `h r`, `r ∈ κ`, be functions on a space `Ω` that depend on parameters, each of them up to sign.
For functions with densities on spheres, `TopComb.MassAssignments.exists_regionIntegral_eq` gives
parameters such that all `2 ^ |κ|` regions `{x | ∀ r, 0 < ε r * h r x}` have the same integral. For
arbitrary finite measures the zero sets of the functions can have positive measure. The conclusion
is then that every one of the `2 ^ |κ|` open regions has at most the part `2 ^ (-|κ|)` of the total
measure.

* `TopComb.MassAssignments.IsContinuousFamily`: families of measures on `Ω` with parameters in a
  space `Y`, for which the integrals of bounded continuous functions depend continuously on the
  parameters, also if the functions change. Examples are weakly continuous families on a compact
  space (`TopComb.MassAssignments.isContinuousFamily_of_compactSpace`) and constant families
  (`TopComb.MassAssignments.isContinuousFamily_const`);
* `TopComb.MassAssignments.exists_isCompact_pullRing_ne_zero`: a class in `H*(Y; 𝔽₂)` that is not
  zero is not zero on some compact subset of `Y`;
* `TopComb.MassAssignments.exists_measure_orthant_le`: the theorem for principal double covers of
  parameters;
* `TopComb.MassAssignments.exists_measure_region_le`,
  `TopComb.MassAssignments.exists_measure_region_le_of_notMem`: the theorem for functions that are
  given by the vectors of vector bundles over a space `X`;
* `TopComb.MassAssignments.measure_orthant_eq_of_le`: if the zero sets are null sets, then all the
  regions have the same measure.

In place of sections of vector bundles over a compact base, the proof uses continuous weights that
increase to the characteristic functions of the regions. For each of the weights the scheme for
integrals gives parameters with equal integrals, and these sets of parameters are closed and
decrease. No hypothesis on the spaces `X` and `Y` is needed.

## References

* P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass assignments*, Doc. Math. 30 (2025),
  no. 1, 41–104, arXiv:2303.01085, Section 9.1.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Function CategoryTheory
open TopComb.Height TopComb.Height.DoubleCover
open TopComb.Postnikov (pull)
open scoped ENNReal

namespace TopComb.MassAssignments

/-! ### Classes on compact subsets -/

section Compact

variable {Y : Type} [TopologicalSpace Y]

/-- The diagram of the compact subsets of a space. -/
private def compactDiagram (Y : Type) [TopologicalSpace Y] :
    TopologicalSpace.Compacts Y ⥤ TopCat.{0} where
  obj K := TopCat.of (K : Set Y)
  map f := TopCat.ofHom (ContinuousMap.inclusion f.le)

private def compactCocone (Y : Type) [TopologicalSpace Y] : Limits.Cocone (compactDiagram Y) where
  pt := TopCat.of Y
  ι := { app K := TopCat.ofHom (ContinuousMap.subtypeVal (K : Set Y)) }

/-- **Classes on compact subsets.** A class in the cohomology ring `H*(Y; 𝔽₂)` that is not zero is
not zero on some compact subset of `Y`, because singular homology has compact supports. -/
theorem exists_isCompact_pullRing_ne_zero {x : HRing Y} (hx : x ≠ 0) :
    ∃ K : Set Y, IsCompact K ∧ pullRing (ContinuousMap.subtypeVal K) x ≠ 0 := by
  by_contra! h
  refine hx (DFinsupp.ext fun n => ?_)
  obtain ⟨z, -, hz⟩ := existsUnique_singularCohomology_of_directedUnion_field'
    (k := F) R (compactCocone Y) (fun _ => IsEmbedding.subtypeVal)
    (fun K hK => ⟨⟨K, hK⟩, (Subtype.range_coe (s := K)).ge⟩) n (fun _ => 0) fun f => map_zero _
  refine (hz (x n) fun K => ?_).trans (hz 0 fun K => map_zero _).symm
  have h1 := congrArg (fun w : HRing (K : Set Y) => w n) (h K K.isCompact)
  rwa [pullRing_apply] at h1

end Compact

/-! ### Continuous families of measures -/

section Families

variable {Y Y' Ω : Type*} [TopologicalSpace Y] [TopologicalSpace Y'] [TopologicalSpace Ω]
  [MeasurableSpace Ω]

/-- A family of measures `μ y` on a space `Ω`, with `y` in a space `Y`, is continuous if for all
spaces `T` with a map `a : T → Y` and all bounded continuous functions `Ψ` on `T × Ω` the integral
of `Ψ (t, ·)` with respect to `μ (a t)` is a continuous function of `t`. If `Ω` is compact, then it
is enough that the integrals of the continuous functions on `Ω` are continuous functions of `y`
(`isContinuousFamily_of_compactSpace`). -/
def IsContinuousFamily (μ : Y → Measure Ω) : Prop :=
  ∀ (T : Type) [TopologicalSpace T] (a : C(T, Y)) (Ψ : C(T × Ω, ℝ)), (∃ C, ∀ z, |Ψ z| ≤ C) →
    Continuous fun t => ∫ x, Ψ (t, x) ∂μ (a t)

theorem IsContinuousFamily.comp {μ : Y → Measure Ω} (hμ : IsContinuousFamily μ) (a : C(Y', Y)) :
    IsContinuousFamily fun y => μ (a y) :=
  fun T _ b Ψ hΨ => hμ T (a.comp b) Ψ hΨ

/-- **Weakly continuous families.** A family of finite measures on a compact space is continuous if
the integrals of all continuous functions are continuous. -/
theorem isContinuousFamily_of_compactSpace [CompactSpace Ω] [OpensMeasurableSpace Ω]
    {μ : Y → Measure Ω} [∀ y, IsFiniteMeasure (μ y)]
    (h : ∀ φ : C(Ω, ℝ), Continuous fun y => ∫ x, φ x ∂μ y) : IsContinuousFamily μ := by
  intro T _ a Ψ _
  refine continuous_iff_continuousAt.2 fun t₀ => ?_
  let G : C(T, C(Ω, ℝ)) := Ψ.curry
  have hint (φ : C(Ω, ℝ)) (y : Y) : Integrable φ (μ y) :=
    .of_bound φ.continuous.measurable.aestronglyMeasurable ‖φ‖ (.of_forall φ.norm_coe_le_norm)
  have h1 : (fun t => ∫ x, Ψ (t, x) ∂μ (a t)) =
      fun t => ∫ x, (G t - G t₀) x ∂μ (a t) + ∫ x, G t₀ x ∂μ (a t) := by
    funext t
    rw [← integral_add (hint _ _) (hint _ _)]
    exact integral_congr_ae (.of_forall fun x => by simp [G])
  have hmass : Continuous fun y => (μ y).real univ := (h 1).congr fun y => by simp
  have h2 : Tendsto (fun t => ∫ x, (G t - G t₀) x ∂μ (a t)) (𝓝 t₀) (𝓝 0) := by
    refine squeeze_zero_norm (a := fun t => ‖G t - G t₀‖ * (μ (a t)).real univ) (fun t => ?_) ?_
    · exact norm_integral_le_of_norm_le_const (.of_forall (G t - G t₀).norm_coe_le_norm)
    · have h3 : Continuous fun t => ‖G t - G t₀‖ * (μ (a t)).real univ :=
        (G.continuous.sub continuous_const).norm.mul (hmass.comp a.continuous)
      simpa using h3.tendsto t₀
  rw [h1]
  simpa [ContinuousAt] using h2.add ((h (G t₀)).comp a.continuous).continuousAt

/-- **Constant families.** A finite measure that is inner regular for compact sets, for instance a
finite Borel measure on `ℝ^d`, is a continuous constant family. -/
theorem isContinuousFamily_const [T2Space Ω] [OpensMeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] [μ.InnerRegularCompactLTTop] : IsContinuousFamily fun _ : Y => μ := by
  rintro T _ - Ψ ⟨C, hC⟩
  refine continuous_iff_continuousAt.2 fun t₀ => ?_
  exact continuousAt_integral_of_ae_continuousAt (F := fun t x => Ψ (t, x)) (bound := fun _ => C)
    (.of_forall fun t => (Ψ.continuous.comp (by fun_prop)).measurable.aestronglyMeasurable)
    (.of_forall fun t => .of_forall fun x => hC _) (integrable_const C)
    (.of_forall fun x => Ψ.continuous.continuousAt)

end Families

/-! ### Weights -/

section Weights

variable {κ : Type*} [Fintype κ]

/-- The nearest point of the interval `[-1, 1]`. -/
def cut (t : ℝ) : ℝ := max (-1) (min t 1)

theorem continuous_cut : Continuous cut := by unfold cut; fun_prop

theorem abs_cut_le (t : ℝ) : |cut t| ≤ 1 :=
  abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

theorem cut_unit_mul (γ : ℤˣ) (t : ℝ) : cut ((γ : ℤ) * t) = (γ : ℤ) * cut t := by
  rcases Int.units_eq_one_or γ with rfl | rfl
  · simp
  · have : cut (-t) = -cut t := by
      unfold cut
      rcases le_total t 1 with h1 | h1 <;> rcases le_total (-1) t with h2 | h2 <;>
        simp only [min_def, max_def] <;> split_ifs <;> linarith
    simpa using this

/-- A continuous weight for the region of the signs `ε`: the product of the numbers
`|c (t r)| + ε r * c (t r)`, where `c` is the projection to the interval `[-1, 1]`. -/
def orthantWeight (ε : κ → ℤˣ) (t : κ → ℝ) : ℝ :=
  ∏ r, (((ε r : ℤ) : ℝ) * cut (t r) + |cut (t r)|)

theorem abs_unit_mul (γ : ℤˣ) (t : ℝ) : |((γ : ℤ) : ℝ) * t| = |t| := by
  rcases Int.units_eq_one_or γ with rfl | rfl <;> simp

theorem weight_factor_nonneg (γ : ℤˣ) (t : ℝ) : 0 ≤ ((γ : ℤ) : ℝ) * t + |t| := by
  rw [← abs_unit_mul γ t]
  linarith [neg_abs_le (((γ : ℤ) : ℝ) * t)]

theorem orthantWeight_nonneg (ε : κ → ℤˣ) (t : κ → ℝ) : 0 ≤ orthantWeight ε t :=
  Finset.prod_nonneg fun r _ => weight_factor_nonneg (ε r) _

theorem orthantWeight_le (ε : κ → ℤˣ) (t : κ → ℝ) : orthantWeight ε t ≤ 2 ^ Fintype.card κ := by
  rw [← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun r _ => weight_factor_nonneg (ε r) _) fun r _ => ?_
  have h1 := abs_cut_le (t r)
  have h2 := (le_abs_self (((ε r : ℤ) : ℝ) * cut (t r))).trans_eq (abs_unit_mul _ _)
  linarith

theorem abs_orthantWeight_le (ε : κ → ℤˣ) (t : κ → ℝ) :
    |orthantWeight ε t| ≤ 2 ^ Fintype.card κ := by
  rw [abs_of_nonneg (orthantWeight_nonneg ε t)]
  exact orthantWeight_le ε t

theorem continuous_orthantWeight (ε : κ → ℤˣ) : Continuous (orthantWeight ε) := by
  have := continuous_cut
  unfold orthantWeight
  fun_prop

theorem orthantWeight_unit_mul (ε γ : κ → ℤˣ) (t : κ → ℝ) :
    orthantWeight ε (fun r => ((γ r : ℤ) : ℝ) * t r) = orthantWeight (ε * γ) t := by
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [cut_unit_mul, abs_unit_mul, Pi.mul_apply, Units.val_mul, Int.cast_mul, mul_assoc]

/-- The weight has its largest value if all numbers `ε r * t r` are at least one. -/
theorem orthantWeight_eq {ε : κ → ℤˣ} {t : κ → ℝ} (h : ∀ r, 1 ≤ ((ε r : ℤ) : ℝ) * t r) :
    orthantWeight ε t = 2 ^ Fintype.card κ := by
  rw [← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun r _ => ?_
  have h1 : cut (((ε r : ℤ) : ℝ) * t r) = 1 := by
    rw [cut, min_eq_right (h r)]
    norm_num
  rw [← abs_unit_mul (ε r), ← cut_unit_mul, h1]
  norm_num

/-- The weight increases if the numbers `t r` are multiplied by larger positive numbers. -/
theorem orthantWeight_mono (ε : κ → ℤˣ) (t : κ → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    orthantWeight ε (fun r => a * t r) ≤ orthantWeight ε fun r => b * t r := by
  refine Finset.prod_le_prod₀ (fun r _ => weight_factor_nonneg (ε r) _) fun r _ => ?_
  rw [← abs_unit_mul (ε r), ← abs_unit_mul (ε r) (cut (b * t r)), ← cut_unit_mul, ← cut_unit_mul,
    mul_left_comm, mul_left_comm _ b]
  generalize ((ε r : ℤ) : ℝ) * t r = s
  have hmono : Monotone cut := fun x y h => max_le_max_left _ (min_le_min_right _ h)
  have h0 : cut 0 = 0 := by simp [cut]
  rcases le_total s 0 with hs | hs
  · have h1 : cut (a * s) ≤ 0 := h0 ▸ hmono (mul_nonpos_of_nonneg_of_nonpos ha hs)
    rw [abs_of_nonpos h1, add_neg_cancel, ← sub_neg_eq_add, sub_nonneg]
    exact neg_abs_le _
  · have h1 : 0 ≤ cut (a * s) := h0 ▸ hmono (mul_nonneg ha hs)
    have h2 := hmono (mul_le_mul_of_nonneg_right hab hs)
    rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]
    linarith

/-- The component of the weights for the character `S`. -/
def weightComponent [DecidableEq κ] (S : Finset κ) (t : κ → ℝ) : ℝ :=
  (∏ r ∈ S, cut (t r)) * ∏ r ∈ Finset.univ \ S, |cut (t r)|

variable [DecidableEq κ]

theorem orthantWeight_eq_sum (ε : κ → ℤˣ) (t : κ → ℝ) :
    orthantWeight ε t = ∑ S : Finset κ, charSign S ε * weightComponent S t := by
  rw [orthantWeight, Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.prod_mul_distrib, weightComponent, charSign, mul_assoc]

theorem weightComponent_unit_mul (S : Finset κ) (γ : κ → ℤˣ) (t : κ → ℝ) :
    weightComponent S (fun r => ((γ r : ℤ) : ℝ) * t r) = charSign S γ * weightComponent S t := by
  simp only [weightComponent, cut_unit_mul, abs_unit_mul, Finset.prod_mul_distrib]
  rw [charSign, mul_assoc]

theorem continuous_weightComponent (S : Finset κ) : Continuous (weightComponent S) := by
  have := continuous_cut
  unfold weightComponent
  fun_prop

theorem abs_weightComponent_le (S : Finset κ) (t : κ → ℝ) : |weightComponent S t| ≤ 1 := by
  rw [weightComponent, abs_mul, Finset.abs_prod, Finset.abs_prod]
  refine (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => abs_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => abs_cut_le _)).trans
    (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => ?_)
  rw [abs_abs]
  exact abs_cut_le _

end Weights

/-! ### The theorem for double covers of parameters -/

section Covers

variable {κ Y : Type} [Fintype κ] [DecidableEq κ] [TopologicalSpace Y] {A B : κ → Type}
  [∀ r, TopologicalSpace (A r)] [∀ r, TopologicalSpace (B r)] [∀ r, MulAction ℤˣ (A r)]
  {p : ∀ r, C(A r, B r)} {g : ∀ r, C(Y, B r)} {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω]

omit [Fintype κ] [DecidableEq κ] [∀ r, MulAction ℤˣ (A r)] in
private theorem integrable_weight {W : (κ → ℝ) → ℝ} (hW : Continuous W) {C : ℝ}
    (hC : ∀ t, |W t| ≤ C) {h : κ → Ω → ℝ} (hh : ∀ r, Continuous (h r)) (a : ℝ) (μ : Measure Ω)
    [IsFiniteMeasure μ] : Integrable (fun x => W fun r => a * h r x) μ :=
  .of_bound (hW.comp (by fun_prop)).measurable.aestronglyMeasurable C (.of_forall fun _ => hC _)

/-- The statement for a continuous weight in place of the characteristic functions. -/
private theorem exists_integral_weight_le (hp : ∀ r, IsQuotientCoveringMap (p r) ℤˣ)
    {h : κ → LiftSpace p g → Ω → ℝ} (hh : ∀ r, Continuous (uncurry (h r)))
    (hodd : ∀ r γ z x, h r (LiftSpace.act hp γ z) x = ((γ r : ℤ) : ℝ) * h r z x)
    {ι : Type*} [Fintype ι] (μ : ι → Y → Measure Ω) [∀ i y, IsFiniteMeasure (μ i y)]
    (hμ : ∀ i, IsContinuousFamily (μ i))
    (hne : (∏ S ∈ (Finset.univ : Finset (Finset κ)).erase ∅,
      ∑ r ∈ S, pullRing (g r) (cls 1 (w₁ (hp r)))) ^ Fintype.card ι ≠ 0) (a : ℝ) :
    ∃ z : LiftSpace p g, ∀ i (ε : κ → ℤˣ),
      ∫ x, orthantWeight ε (fun r => a * h r z x) ∂μ i z.base ≤ (μ i z.base).real univ := by
  let J := ι × {S // S ∈ (Finset.univ : Finset (Finset κ)).erase ∅}
  let φ (j : J) (z : LiftSpace p g) : ℝ :=
    ∫ x, weightComponent j.2.1 (fun r => a * h r z x) ∂μ j.1 z.base
  have hh' (r : κ) (z : LiftSpace p g) : Continuous (h r z) :=
    (hh r).comp (continuous_const.prodMk continuous_id)
  have hcont (j : J) : Continuous (φ j) := by
    refine hμ j.1 (LiftSpace p g) LiftSpace.base ⟨fun z => weightComponent j.2.1
      fun r => a * h r z.1 z.2, (continuous_weightComponent _).comp
        (continuous_pi fun r => continuous_const.mul (hh r))⟩ ⟨1, fun z => ?_⟩
    exact abs_weightComponent_le _ _
  have hφodd (j : J) (γ : κ → ℤˣ) (z : LiftSpace p g) :
      φ j (LiftSpace.act hp γ z) = charSign j.2.1 γ * φ j z := by
    simp only [φ, LiftSpace.base_act]
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    refine Eq.trans ?_ (weightComponent_unit_mul _ γ _)
    exact congrArg _ (funext fun r => by rw [hodd]; ring)
  have hprod : ∏ j : J, ∑ r ∈ j.2.1, pullRing (g r) (cls 1 (w₁ (hp r))) ≠ 0 := by
    rw [Fintype.prod_prod_type]
    simp only [Finset.prod_const, Finset.card_univ]
    rwa [Finset.prod_coe_sort ((Finset.univ : Finset (Finset κ)).erase ∅)
      fun S => ∑ r ∈ S, pullRing (g r) (cls 1 (w₁ (hp r)))]
  obtain ⟨z, hz⟩ := exists_forall_eq_zero (g := g) hp (fun j : J => j.2.1) hcont hφodd hprod
  refine ⟨z, fun i ε => ?_⟩
  have hint (S : Finset κ) : Integrable (fun x => weightComponent S fun r => a * h r z x)
      (μ i z.base) :=
    integrable_weight (continuous_weightComponent S) (abs_weightComponent_le S)
      (fun r => hh' r z) a _
  simp_rw [orthantWeight_eq_sum]
  rw [integral_finsetSum _ fun S _ => (hint S).const_mul _]
  simp_rw [integral_const_mul]
  rw [Finset.sum_eq_single ∅ (fun S _ hS => by
    rw [show ∫ x, weightComponent S (fun r => a * h r z x) ∂μ i z.base = 0 from
      hz (i, ⟨S, Finset.mem_erase.2 ⟨hS, Finset.mem_univ _⟩⟩), mul_zero])
    fun h' => (h' (Finset.mem_univ _)).elim, charSign, Finset.prod_empty, one_mul]
  refine (integral_mono (hint ∅) (integrable_const 1) fun x =>
    (le_abs_self _).trans (abs_weightComponent_le _ _)).trans ?_
  simp

omit [DecidableEq κ] [∀ r, MulAction ℤˣ (A r)] in
/-- The measure of a region from the integrals of the weights. -/
private theorem measure_le_of_integral_weight_le {h : κ → Ω → ℝ} (hh : ∀ r, Continuous (h r))
    (μ : Measure Ω) [IsFiniteMeasure μ] (ε : κ → ℤˣ)
    (hle : ∀ N : ℕ, ∫ x, orthantWeight ε (fun r => (N : ℝ) * h r x) ∂μ ≤ μ.real univ) :
    μ {x | ∀ r, 0 < ((ε r : ℤ) : ℝ) * h r x} ≤ μ univ / 2 ^ Fintype.card κ := by
  let A (N : ℕ) : Set Ω := {x | ∀ r, 1 ≤ ((ε r : ℤ) : ℝ) * (N * h r x)}
  have hU : {x | ∀ r, 0 < ((ε r : ℤ) : ℝ) * h r x} ⊆ ⋃ N, A N := fun x hx => by
    choose N hN using fun r => exists_nat_ge (((ε r : ℤ) : ℝ) * h r x)⁻¹
    refine mem_iUnion.2 ⟨Finset.univ.sup N, fun r => ?_⟩
    have h1 : (((ε r : ℤ) : ℝ) * h r x)⁻¹ ≤ (Finset.univ.sup N : ℕ) :=
      (hN r).trans (Nat.cast_le.2 (Finset.le_sup (Finset.mem_univ r)))
    rw [mul_left_comm]
    calc (1 : ℝ) = (((ε r : ℤ) : ℝ) * h r x)⁻¹ * (((ε r : ℤ) : ℝ) * h r x) :=
          (inv_mul_cancel₀ (hx r).ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (hx r).le
  have hA : Monotone A := fun M N hMN x hx r => by
    have h1 := hx r
    rw [mul_left_comm] at h1 ⊢
    have h2 : 0 ≤ ((ε r : ℤ) : ℝ) * h r x := by
      by_contra! h3
      exact absurd h1 (not_le.2 ((mul_nonpos_of_nonneg_of_nonpos M.cast_nonneg h3.le).trans_lt
        one_pos))
    exact h1.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hMN) h2)
  refine (measure_mono hU).trans ?_
  rw [hA.measure_iUnion]
  refine iSup_le fun N => ?_
  have hm : MeasurableSet (A N) := by
    rw [show A N = _ from ofPred_forall _]
    refine MeasurableSet.iInter fun r => (isClosed_le continuous_const ?_).measurableSet
    exact continuous_const.mul (continuous_const.mul (hh r))
  have hkey : 2 ^ Fintype.card κ * μ.real (A N) ≤ μ.real univ := by
    refine le_trans ?_ (hle N)
    have h1 : 2 ^ Fintype.card κ * μ.real (A N) =
        ∫ x, (A N).indicator (fun _ => (2 : ℝ) ^ Fintype.card κ) x ∂μ := by
      rw [integral_indicator hm, setIntegral_const, smul_eq_mul, mul_comm]
    rw [h1]
    refine integral_mono ((integrable_const _).indicator hm)
      (integrable_weight (continuous_orthantWeight ε) (abs_orthantWeight_le ε) hh _ _) fun x => ?_
    by_cases hx : x ∈ A N
    · rw [indicator_of_mem hx]
      exact (orthantWeight_eq hx).ge
    · rw [indicator_of_notMem hx]
      exact orthantWeight_nonneg _ _
  rw [ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (by simp)), mul_comm]
  rw [measureReal_def, measureReal_def] at hkey
  rw [← ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _))
    (measure_ne_top _ _), ENNReal.toReal_mul]
  simpa using hkey

/-- The theorem for a compact space of parameters. -/
private theorem exists_measure_orthant_le_of_compactSpace [CompactSpace Y]
    (hp : ∀ r, IsQuotientCoveringMap (p r) ℤˣ)
    {h : κ → LiftSpace p g → Ω → ℝ} (hh : ∀ r, Continuous (uncurry (h r)))
    (hodd : ∀ r γ z x, h r (LiftSpace.act hp γ z) x = ((γ r : ℤ) : ℝ) * h r z x)
    {ι : Type*} [Fintype ι] (μ : ι → Y → Measure Ω) [∀ i y, IsFiniteMeasure (μ i y)]
    (hμ : ∀ i, IsContinuousFamily (μ i))
    (hne : (∏ S ∈ (Finset.univ : Finset (Finset κ)).erase ∅,
      ∑ r ∈ S, pullRing (g r) (cls 1 (w₁ (hp r)))) ^ Fintype.card ι ≠ 0) :
    ∃ z : LiftSpace p g, ∀ i (ε : κ → ℤˣ),
      μ i z.base {x | ∀ r, 0 < ((ε r : ℤ) : ℝ) * h r z x} ≤
        μ i z.base univ / 2 ^ Fintype.card κ := by
  have hh' (r : κ) (z : LiftSpace p g) : Continuous (h r z) :=
    (hh r).comp (continuous_const.prodMk continuous_id)
  -- The set of the bad parameters for a weight is open.
  let U (N : ℕ) : Set (LiftSpace p g) := {z | ∃ i, ∃ ε : κ → ℤˣ,
    (μ i z.base).real univ < ∫ x, orthantWeight ε (fun r => (N : ℝ) * h r z x) ∂μ i z.base}
  have hU (N : ℕ) : IsOpen (U N) := by
    simp only [U, ofPred_exists]
    refine isOpen_iUnion fun i => isOpen_iUnion fun ε => isOpen_lt ?_ ?_
    · refine (hμ i (LiftSpace p g) LiftSpace.base (.const _ 1) ⟨1, fun _ => by simp⟩).congr
        fun z => ?_
      simp
    · refine hμ i (LiftSpace p g) LiftSpace.base ⟨fun z => orthantWeight ε
        fun r => N * h r z.1 z.2, (continuous_orthantWeight _).comp
          (continuous_pi fun r => continuous_const.mul (hh r))⟩
        ⟨2 ^ Fintype.card κ, fun z => abs_orthantWeight_le ε _⟩
  have hUmono : Monotone U := by
    rintro M N hMN z ⟨i, ε, hz⟩
    refine ⟨i, ε, hz.trans_le (integral_mono ?_ ?_ fun x =>
      orthantWeight_mono ε _ M.cast_nonneg (Nat.cast_le.2 hMN))⟩ <;>
      exact integrable_weight (continuous_orthantWeight ε) (abs_orthantWeight_le ε)
        (fun r => hh' r z) _ _
  have hUact (N : ℕ) (γ : κ → ℤˣ) (z : LiftSpace p g) (hz : z ∈ U N) :
      LiftSpace.act hp γ z ∈ U N := by
    obtain ⟨i, ε, hz⟩ := hz
    refine ⟨i, ε * γ, hz.trans_eq ?_⟩
    simp only [LiftSpace.base_act]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    have h1 : (fun r => (N : ℝ) * h r (LiftSpace.act hp γ z) x) =
        fun r => ((γ r : ℤ) : ℝ) * (N * h r z x) := funext fun r => by rw [hodd]; ring
    rw [h1, orthantWeight_unit_mul, mul_assoc, show γ * γ = 1 from funext fun r =>
      Int.units_mul_self (γ r), mul_one]
  -- The sets of the good points of `Y` are closed, decreasing and not empty.
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (fun N : ℕ => (LiftSpace.base '' U N)ᶜ)
    (directed_of_isDirected_le fun M N hMN => compl_subset_compl.2 (image_mono (hUmono hMN)))
    (fun N => by
      obtain ⟨z, hz⟩ := exists_integral_weight_le hp hh hodd μ hμ hne (N : ℝ)
      refine ⟨z.base, ?_⟩
      rintro ⟨z', hz', h1⟩
      obtain ⟨γ, rfl⟩ := LiftSpace.exists_act_eq hp h1
      obtain ⟨i, ε, h2⟩ := hUact N γ z' hz'
      exact absurd (hz i ε) (not_le.2 h2))
    (fun N => ((LiftSpace.isOpenMap_base hp _ (hU N)).isClosed_compl).isCompact)
    fun N => (LiftSpace.isOpenMap_base hp _ (hU N)).isClosed_compl
  obtain ⟨z, rfl⟩ := LiftSpace.surjective_base (g := g) hp y
  refine ⟨z, fun i ε => measure_le_of_integral_weight_le (fun r => hh' r z) _ ε fun N => ?_⟩
  by_contra! h1
  exact mem_iInter.1 hy N ⟨z, ⟨i, ε, h1⟩, rfl⟩

/-- **Partitions of measures.** Let `p r : A r → B r` be finitely many principal double covers and
`g r : Y → B r` continuous maps. Let `h r z`, for `z` in the space of lifts of points of `Y`, be a
continuous family of functions on a space `Ω` such that `h r` changes its sign with the point of
`A r`, and let `μ i`, `i ∈ ι`, be continuous families of finite measures on `Ω` with parameters in
`Y`. If the power `|ι|` of the product over the nonempty sets `S` of the classes
`∑_{r ∈ S} (g r)^* w₁(p r)` is not zero in `H*(Y; 𝔽₂)`, then there is a point `z`, over `y ∈ Y`,
such that for every `i` each of the `2 ^ |κ|` sets `{x | ∀ r, 0 < ε r * h r z x}` has at most the
part `2 ^ (-|κ|)` of the measure `μ i y` of `Ω`.

See P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass assignments*, Doc. Math. 30 (2025),
41–104, arXiv:2303.01085, Proposition 9.2 and Theorem 9.3. The space `Y` need not be compact. -/
theorem exists_measure_orthant_le (hp : ∀ r, IsQuotientCoveringMap (p r) ℤˣ)
    {h : κ → LiftSpace p g → Ω → ℝ} (hh : ∀ r, Continuous (uncurry (h r)))
    (hodd : ∀ r γ z x, h r (LiftSpace.act hp γ z) x = ((γ r : ℤ) : ℝ) * h r z x)
    {ι : Type*} [Fintype ι] (μ : ι → Y → Measure Ω) [∀ i y, IsFiniteMeasure (μ i y)]
    (hμ : ∀ i, IsContinuousFamily (μ i))
    (hne : (∏ S ∈ (Finset.univ : Finset (Finset κ)).erase ∅,
      ∑ r ∈ S, pullRing (g r) (cls 1 (w₁ (hp r)))) ^ Fintype.card ι ≠ 0) :
    ∃ z : LiftSpace p g, ∀ i (ε : κ → ℤˣ),
      μ i z.base {x | ∀ r, 0 < ((ε r : ℤ) : ℝ) * h r z x} ≤
        μ i z.base univ / 2 ^ Fintype.card κ := by
  obtain ⟨K, hK, hne'⟩ := exists_isCompact_pullRing_ne_zero hne
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let g' (r : κ) : C(K, B r) := (g r).comp (ContinuousMap.subtypeVal K)
  let j : LiftSpace p g' → LiftSpace p g := fun z => ⟨(z.base.1, z.1.2), z.2⟩
  have hj : Continuous j := Continuous.subtype_mk
    ((continuous_subtype_val.comp LiftSpace.base.continuous).prodMk
      (continuous_snd.comp continuous_subtype_val)) _
  obtain ⟨z, hz⟩ := exists_measure_orthant_le_of_compactSpace (g := g') hp
    (h := fun r z => h r (j z))
    (fun r => (hh r).comp ((hj.comp continuous_fst).prodMk continuous_snd))
    (fun r γ z x => hodd r γ (j z) x) (fun i y => μ i y.1)
    (fun i => (hμ i).comp (ContinuousMap.subtypeVal K)) (by
      rw [map_pow, map_prod] at hne'
      simp only [map_sum] at hne'
      simp only [g', pullRing_comp]
      exact hne')
  exact ⟨j z, hz⟩

end Covers

/-! ### Functions given by the vectors of vector bundles -/

section Bundles

variable {X : Type} [TopologicalSpace X] {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω]

/-- **Partitions of measures by functions from vector bundles.** Let `E r`, `r ∈ κ`, be finitely
many bundles over `X` in Euclidean spaces `W r`, and let `h r w b`, for `w ∈ W r` and `b ∈ X`, be
functions on a space `Ω`, continuous in all variables, with `h r (-w) b = -h r w b`. Let `μ i`,
`i ∈ ι`, be finitely many continuous families of finite measures on `Ω` with parameters in `X`, and
let `Y` be a space with maps `f : Y → X` and `g r : Y → P(E r)` over `X`.

If the power `|ι|` of `∏_{S ≠ ∅} ∑_{r ∈ S} x r` is not zero in `H*(Y; 𝔽₂)`, where `x r` is the
pullback of the class of `S(E r) → P(E r)`, then there are a point `y ∈ Y` and unit vectors `u r`
that span the lines `g r y` such that for every `i` and all signs `ε` the set of all `x ∈ Ω` with
`ε r * h r (u r) (f y) x > 0` for every `r` has at most the part `2 ^ (-|κ|)` of the measure
`μ i (f y)` of `Ω`.

See P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass assignments*, Doc. Math. 30 (2025),
41–104, arXiv:2303.01085, Theorem 9.3. -/
theorem exists_measure_region_le {κ : Type} [Fintype κ] [DecidableEq κ] {W : κ → Type}
    [∀ r, NormedAddCommGroup (W r)] [∀ r, InnerProductSpace ℝ (W r)]
    (E : ∀ r, ProjectionBundle X (W r)) (h : ∀ r, W r → X → Ω → ℝ)
    (hh : ∀ r, Continuous fun z : W r × X × Ω => h r z.1 z.2.1 z.2.2)
    (hneg : ∀ r w b x, h r (-w) b x = -h r w b x)
    {ι : Type*} [Fintype ι] (μ : ι → X → Measure Ω) [∀ i b, IsFiniteMeasure (μ i b)]
    (hμ : ∀ i, IsContinuousFamily (μ i)) {Y : Type} [TopologicalSpace Y] (f : C(Y, X))
    (g : ∀ r, C(Y, (E r).Projective)) (hg : ∀ r y, (E r).toBase (g r y) = f y)
    (hne : (∏ S ∈ (Finset.univ : Finset (Finset κ)).erase ∅,
      ∑ r ∈ S, pullRing (g r) (E r).tautRing) ^ Fintype.card ι ≠ 0) :
    ∃ y, ∃ u : ∀ r, (E r).Sph, (∀ r, (E r).line (u r) = g r y) ∧ (∀ r, (u r).pt = f y) ∧
      ∀ i (ε : κ → ℤˣ),
        μ i (f y) {x | ∀ r, 0 < ((ε r : ℤ) : ℝ) * h r (u r).vec (f y) x} ≤
          μ i (f y) univ / 2 ^ Fintype.card κ := by
  let p (r : κ) : C((E r).Sph, (E r).Projective) := (E r).line
  have hp (r : κ) : IsQuotientCoveringMap (p r) ℤˣ := (E r).isCover
  have h1 (r : κ) : Continuous (uncurry fun (z : LiftSpace p g) (x : Ω) =>
      h r (z.lift r).vec (f z.base) x) :=
    (hh r).comp (((ProjectionBundle.Sph.continuous_vec.comp
      (LiftSpace.lift r).continuous).comp continuous_fst).prodMk
        ((f.continuous.comp (LiftSpace.base.continuous.comp continuous_fst)).prodMk continuous_snd))
  have h2 (r : κ) (γ : κ → ℤˣ) (z : LiftSpace p g) (x : Ω) :
      h r ((LiftSpace.act hp γ z).lift r).vec (f (LiftSpace.act hp γ z).base) x =
        ((γ r : ℤ) : ℝ) * h r (z.lift r).vec (f z.base) x := by
    rw [LiftSpace.base_act, LiftSpace.lift_act, ProjectionBundle.Sph.vec_smul]
    rcases Int.units_eq_one_or (γ r) with h1 | h1 <;> simp [h1, Units.smul_def, hneg]
  obtain ⟨z, hz⟩ := exists_measure_orthant_le hp h1 h2 (fun i y => μ i (f y))
    (fun i => (hμ i).comp f) hne
  refine ⟨z.base, fun r => z.lift r, fun r => LiftSpace.apply_lift r z, fun r => ?_, hz⟩
  rw [← hg r, ← LiftSpace.apply_lift, ← ProjectionBundle.toBase_line]

/-- **Partitions of measures, algebraic form.** Let `E(1), …, E(k)` be bundles over `X`, of ranks
`n₁, …, n_k`, in a Euclidean space `W`, and let `h r w b`, for `w ∈ W` and `b ∈ X`, be functions on
a space `Ω`, continuous in all variables, with `h r (-w) b = -h r w b`. If the power `e_k^j` of the
product of the nonzero linear forms in `x₁, …, x_k` is not in the ideal
`(∑_s w_{n_r - s}(E(r)) x_r^s : 1 ≤ r ≤ k)` of `H*(X; 𝔽₂)[x₁, …, x_k]`, then for `j` continuous
families of finite measures on `Ω` with parameters in `X` there are a point `b` and unit vectors
`u_r ∈ E(r)_b` such that for each of the measures each of the `2^k` regions
`{x | ε_r h r (u_r) b x > 0 for all r}` has at most the part `2^(-k)` of the total measure. -/
theorem exists_measure_region_le_of_notMem {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {k j : ℕ} {E : Fin k → ProjectionBundle X W}
    {n : Fin k → ℕ} (hE : ∀ r, (E r).HasRank (n r))
    (hne : eulerForm k (HRing X) ^ j ∉ swIdeal hE) (h : Fin k → W → X → Ω → ℝ)
    (hh : ∀ r, Continuous fun z : W × X × Ω => h r z.1 z.2.1 z.2.2)
    (hneg : ∀ r w b x, h r (-w) b x = -h r w b x)
    (μ : Fin j → X → Measure Ω) [∀ i b, IsFiniteMeasure (μ i b)]
    (hμ : ∀ i, IsContinuousFamily (μ i)) :
    ∃ b, ∃ u : Fin k → W, (∀ r, u r ∈ (E r).fiber b ∧ ‖u r‖ = 1) ∧ ∀ i (ε : Fin k → ℤˣ),
      μ i b {x | ∀ r, 0 < ((ε r : ℤ) : ℝ) * h r (u r) b x} ≤ μ i b univ / 2 ^ k := by
  rw [← nzProd_cl_pow_eq_zero_iff, Dickson.nzProd, filter_nonempty_eq_erase] at hne
  obtain ⟨y, u, -, hpt, hy⟩ := exists_measure_region_le E h hh hneg μ hμ (FibProj.base E)
    FibProj.proj FibProj.toBase_proj (by rw [Fintype.card_fin]; exact hne)
  refine ⟨FibProj.base E y, fun r => (u r).vec, fun r => ⟨hpt r ▸ (u r).vec_mem, (u r).norm_vec⟩,
    fun i ε => ?_⟩
  simpa only [Fintype.card_fin] using hy i ε

end Bundles

/-! ### Null zero sets -/

section Null

variable {κ Ω : Type*} [Fintype κ] [MeasurableSpace Ω]

/-- **Equal parts.** Let `h r`, `r ∈ κ`, be functions on `Ω` whose zero sets are null sets for a
finite measure. If each of the `2 ^ |κ|` regions `{x | ∀ r, 0 < ε r * h r x}` has at most the part
`2 ^ (-|κ|)` of the total measure, then each of them has exactly this part. -/
theorem measure_orthant_eq_of_le [DecidableEq κ] {μ : Measure Ω} [IsFiniteMeasure μ]
    {h : κ → Ω → ℝ} (hh : ∀ r, Measurable (h r)) (h0 : ∀ r, ∀ᵐ x ∂μ, h r x ≠ 0)
    (hle : ∀ ε : κ → ℤˣ,
      μ {x | ∀ r, 0 < ((ε r : ℤ) : ℝ) * h r x} ≤ μ univ / 2 ^ Fintype.card κ) (ε : κ → ℤˣ) :
    μ {x | ∀ r, 0 < ((ε r : ℤ) : ℝ) * h r x} = μ univ / 2 ^ Fintype.card κ := by
  let R (ε : κ → ℤˣ) : Set Ω := {x | ∀ r, 0 < ((ε r : ℤ) : ℝ) * h r x}
  have hR (ε) : MeasurableSet (R ε) := by
    rw [show R ε = _ from ofPred_forall _]
    exact MeasurableSet.iInter fun r => measurableSet_lt measurable_const ((hh r).const_mul _)
  have hdisj : Pairwise (Disjoint on R) := fun ε ε' hne => by
    obtain ⟨r, hr⟩ := Function.ne_iff.1 hne
    refine disjoint_left.2 fun x hx hx' => ?_
    have h1 := hx r
    have h2 := hx' r
    rcases Int.units_eq_one_or (ε r) with h3 | h3 <;>
      rcases Int.units_eq_one_or (ε' r) with h4 | h4 <;> simp [h3, h4] at hr h1 h2 <;> linarith
  have hsum : ∑ ε, μ (R ε) = μ univ := by
    rw [← tsum_fintype (L := .unconditional _), ← measure_iUnion hdisj hR]
    refine measure_congr (Filter.eventuallyEqSet_univ.2 ?_)
    filter_upwards [ae_all_iff.2 h0] with x hx
    refine mem_iUnion.2 ⟨fun r => if 0 < h r x then 1 else -1, fun r => ?_⟩
    dsimp only
    split_ifs with h1
    · simpa using h1
    · simpa using lt_of_le_of_ne (not_lt.1 h1) (hx r)
  have hcard : ∑ _ε : κ → ℤˣ, μ univ / 2 ^ Fintype.card κ = μ univ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_units_int, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, ENNReal.mul_div_cancel (by simp) (by simp)]
  refine le_antisymm (hle ε) (not_lt.1 fun hlt => ?_)
  refine absurd (hsum.trans hcard.symm) (ne_of_lt ?_)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ε), ← Finset.add_sum_erase _ (fun _ => _)
    (Finset.mem_univ ε)]
  exact ENNReal.add_lt_add_of_lt_of_le
    (ENNReal.sum_ne_top.2 fun ε _ => measure_ne_top μ _) hlt (Finset.sum_le_sum fun ε _ => hle ε)

end Null

end TopComb.MassAssignments
