module

public import TopComb.Basic.Defs
public import TopComb.PowerDiagrams.PrescribedMeasures
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# The space of convex partitions with parts of equal measure

Let `μ` be a finite measure on a finite-dimensional Euclidean space `E`, and `ι` a finite index set.

* `TopComb.EqualMeasurePartition μ ι`: **the convex partitions of `E` with parts of equal
  measure**, that is, the families of closed convex sets `P i` that cover `E`, have disjoint
  interiors and satisfy `μ (P i) = μ E / n`, where `n` is the number of indices. The distance of
  two partitions is `∑ i, μ (P i ∆ Q i)`. It is a pseudometric: two partitions have the distance
  `0` if and only if the parts agree up to null sets (`EqualMeasurePartition.dist_eq_zero_iff`).
  The permutations of `ι` act by isometries.

If `μ` has a density, there are two continuous equivariant maps:

* `EqualMeasurePartition.ofSites`: **from the configurations of `n` different points to the
  partitions**, by the power diagrams with cells of equal measure
  (`EqualMeasurePartition.continuous_ofSites`, `EqualMeasurePartition.ofSites_permuteSites`). The
  weights are chosen by `PowerDiagrams.equalWeights`, equivariantly; continuity does not depend on
  the choice;
* `EqualMeasurePartition.toSites`: **from the partitions to the configurations**, for `μ ≠ 0`, by
  the barycenters of the parts for the measure with the density `exp (-‖y‖ ^ 2)` with respect to
  `μ` (`EqualMeasurePartition.continuous_toSites`, `EqualMeasurePartition.toSites_smul`). The
  weight makes a finite first moment of `μ` unnecessary. The barycenters are different since two
  parts are separated by a hyperplane.

So a space with an action of the symmetric group receives a continuous equivariant map from the
configuration space if and only if it receives one from the space of partitions
(`EqualMeasurePartition.exists_equivariant_iff`).

## References

* P. V. M. Blagojević, G. M. Ziegler, *Convex equipartitions via equivariant obstruction theory*,
  Israel J. Math. 200 (2014), 49–77, Section 2 (arXiv:1202.5504).
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology symmDiff ENNReal RealInnerProductSpace

namespace TopComb

/-! ### Configurations of different points -/

/-- The configuration of `n` different points with permuted indices. For `ι = Fin n` the tuple is
`tupAct σ x`. -/
def permuteSites {ι E : Type*} (σ : Equiv.Perm ι) (x : {x : ι → E // Function.Injective x}) :
    {x : ι → E // Function.Injective x} :=
  ⟨fun i => x.1 (σ⁻¹ i), x.2.comp (σ⁻¹).injective⟩

@[simp]
theorem permuteSites_apply {ι E : Type*} (σ : Equiv.Perm ι)
    (x : {x : ι → E // Function.Injective x}) (i : ι) : (permuteSites σ x).1 i = x.1 (σ⁻¹ i) := rfl

theorem coe_permuteSites {E : Type*} {n : ℕ} (σ : Equiv.Perm (Fin n))
    (x : {x : Fin n → E // Function.Injective x}) : (permuteSites σ x).1 = tupAct σ x.1 := rfl

namespace PowerDiagrams

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

/-- **Weights with cells of equal measure, chosen equivariantly**: the permutation of the sites
permutes the weights. The symmetric group acts freely on the tuples of different points, so one can
choose the weights for one tuple in every orbit. -/
theorem exists_equivariant_weights [IsFiniteMeasure μ] (hμ : μ ≪ volume) :
    ∃ W : (ι → E) → ι → ℝ,
      (∀ x, Function.Injective x → ∀ i, μ (powerCell x (W x) i) = μ univ / Fintype.card ι) ∧
      ∀ (σ : Equiv.Perm ι) (x : ι → E), W (x ∘ σ) = W x ∘ σ := by
  classical
  choose w hw using fun x : {x : ι → E // Function.Injective x} =>
    exists_measure_powerCell_eq_div hμ x.2
  let s : Setoid (ι → E) :=
    { r := fun x y => ∃ σ : Equiv.Perm ι, y ∘ σ = x
      iseqv :=
        { refl := fun x => ⟨1, rfl⟩
          symm := by
            rintro x y ⟨σ, rfl⟩
            exact ⟨σ⁻¹, by ext i; simp⟩
          trans := by
            rintro x y z ⟨σ, rfl⟩ ⟨τ, rfl⟩
            exact ⟨τ * σ, by ext i; simp⟩ } }
  let rep (x : ι → E) : ι → E := (Quotient.mk s x).out
  have hrep (x : ι → E) : ∃ σ : Equiv.Perm ι, rep x ∘ σ = x := s.symm (Quotient.mk_out x)
  choose g hg using hrep
  have hrepσ (σ : Equiv.Perm ι) (x : ι → E) : rep (x ∘ σ) = rep x :=
    congrArg Quotient.out (Quotient.sound (s := s) ⟨σ, rfl⟩)
  have hinj {x : ι → E} (hx : Function.Injective x) : Function.Injective (rep x) := by
    have h : rep x = x ∘ (g x).symm := by
      ext i
      have := congrFun (hg x) ((g x).symm i)
      simpa using this
    rw [h]
    exact hx.comp (Equiv.injective _)
  refine ⟨fun x => if hx : Function.Injective x then w ⟨rep x, hinj hx⟩ ∘ g x else 0,
    fun x hx i => ?_, fun σ x => ?_⟩
  · simp only [dite_eq_left hx]
    have h := powerCell_comp_equiv (x := rep x) (w := w ⟨rep x, hinj hx⟩) (g x) i
    rw [hg x] at h
    rw [h]
    exact hw ⟨rep x, hinj hx⟩ _
  · by_cases hx : Function.Injective x
    · have hx' : Function.Injective (x ∘ σ) := hx.comp σ.injective
      simp only [dite_eq_left hx, dite_eq_left hx']
      have hgσ : (g (x ∘ σ) : ι → ι) = g x ∘ σ := by
        refine (hinj hx).comp_left ?_
        change rep x ∘ g (x ∘ σ) = rep x ∘ (g x ∘ σ)
        rw [← hrepσ σ x, hg (x ∘ σ), hrepσ σ x, ← Function.comp_assoc, hg x]
      rw [hgσ, ← Function.comp_assoc]
      congr 3
      exact Subtype.ext (hrepσ σ x)
    · have hx' : ¬ Function.Injective (x ∘ σ) := fun h => hx (by
        have := h.comp (σ⁻¹).injective
        rwa [Function.comp_assoc, show (σ : ι → ι) ∘ (σ⁻¹ : Equiv.Perm ι) = id by
          ext i; simp, Function.comp_id] at this)
      simp only [dite_eq_right hx, dite_eq_right hx']
      rfl

open Classical in
/-- **Weights for which the cells of the power diagram have equal measure**, chosen equivariantly.
The value is `0` if there is no such choice; this does not happen for finite measures with a
density. -/
noncomputable def equalWeights (μ : Measure E) : (ι → E) → ι → ℝ :=
  if h : ∃ W : (ι → E) → ι → ℝ,
      (∀ x, Function.Injective x → ∀ i, μ (powerCell x (W x) i) = μ univ / Fintype.card ι) ∧
      ∀ (σ : Equiv.Perm ι) (x : ι → E), W (x ∘ σ) = W x ∘ σ then h.choose else 0

/-- The cells for the weights `equalWeights μ x` have the measure `μ E / n`. -/
theorem measure_powerCell_equalWeights [IsFiniteMeasure μ] (hμ : μ ≪ volume) {x : ι → E}
    (hx : Function.Injective x) (i : ι) :
    μ (powerCell x (equalWeights μ x) i) = μ univ / Fintype.card ι := by
  rw [equalWeights, dite_eq_left (exists_equivariant_weights hμ)]
  exact (exists_equivariant_weights hμ).choose_spec.1 x hx i

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The weights are equivariant. -/
theorem equalWeights_comp (μ : Measure E) (σ : Equiv.Perm ι) (x : ι → E) :
    equalWeights μ (x ∘ σ) = equalWeights μ x ∘ σ := by
  rw [equalWeights]
  split_ifs with h
  · exact h.choose_spec.2 σ x
  · rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The cells of the permuted sites are the permuted cells. -/
theorem powerCell_equalWeights_comp (μ : Measure E) (σ : Equiv.Perm ι) (x : ι → E) (i : ι) :
    powerCell (x ∘ σ) (equalWeights μ (x ∘ σ)) i = powerCell x (equalWeights μ x) (σ i) := by
  rw [equalWeights_comp, powerCell_comp_equiv]

end PowerDiagrams

/-! ### The space of partitions -/

/-- **The convex partitions of `E` into parts of equal measure**: families of closed convex sets
that cover `E`, have disjoint interiors, and have the measure `μ E / n`. This is the space
`EMP(μ, n)` of P. V. M. Blagojević and G. M. Ziegler, *Convex equipartitions via equivariant
obstruction theory*, Israel J. Math. 200 (2014). -/
@[ext]
structure EqualMeasurePartition {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (ι : Type*) [Fintype ι] where
  /-- The parts. -/
  cell : ι → Set E
  convex_cell : ∀ i, Convex ℝ (cell i)
  isClosed_cell : ∀ i, IsClosed (cell i)
  iUnion_cell : ⋃ i, cell i = univ
  disjoint_interior : Pairwise fun i j => Disjoint (interior (cell i)) (interior (cell j))
  measure_cell : ∀ i, μ (cell i) = μ univ / Fintype.card ι

namespace EqualMeasurePartition

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] {μ : Measure E}

/-- The permutations of the index set act on the partitions. -/
instance : MulAction (Equiv.Perm ι) (EqualMeasurePartition μ ι) where
  smul σ P :=
    { cell := fun i => P.cell (σ⁻¹ i)
      convex_cell := fun _ => P.convex_cell _
      isClosed_cell := fun _ => P.isClosed_cell _
      iUnion_cell := ((σ⁻¹).surjective.iUnion_comp P.cell).trans P.iUnion_cell
      disjoint_interior := fun _ _ h => P.disjoint_interior ((σ⁻¹).injective.ne h)
      measure_cell := fun _ => P.measure_cell _ }
  one_smul _ := rfl
  mul_smul σ τ P := by
    ext i : 2
    change P.cell ((σ * τ)⁻¹ i) = P.cell (τ⁻¹ (σ⁻¹ i))
    rw [mul_inv_rev, Equiv.Perm.mul_apply]

@[simp]
theorem smul_cell (σ : Equiv.Perm ι) (P : EqualMeasurePartition μ ι) (i : ι) :
    (σ • P).cell i = P.cell (σ⁻¹ i) := rfl

section Finite

variable [IsFiniteMeasure μ]

/-- **The distance of two partitions is `∑ i, μ (P i ∆ Q i)`.** -/
noncomputable instance : PseudoMetricSpace (EqualMeasurePartition μ ι) where
  dist P Q := ∑ i, μ.real (P.cell i ∆ Q.cell i)
  dist_self P := by simp
  dist_comm P Q := by simp only [symmDiff_comm]
  dist_triangle P Q R := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => measureReal_symmDiff_le _

theorem dist_def (P Q : EqualMeasurePartition μ ι) :
    dist P Q = ∑ i, μ.real (P.cell i ∆ Q.cell i) := rfl

/-- Two partitions have the distance `0` if and only if the parts agree up to null sets. -/
theorem dist_eq_zero_iff {P Q : EqualMeasurePartition μ ι} :
    dist P Q = 0 ↔ ∀ i, P.cell i =ᵐ[μ] Q.cell i := by
  rw [dist_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => measureReal_nonneg]
  simp [measureReal_eq_zero_iff, measure_symmDiff_eq_zero_iff]

/-- The permutations act by isometries. -/
theorem dist_smul (σ : Equiv.Perm ι) (P Q : EqualMeasurePartition μ ι) :
    dist (σ • P) (σ • Q) = dist P Q :=
  Equiv.sum_comp σ⁻¹ fun i => μ.real (P.cell i ∆ Q.cell i)

theorem measureReal_symmDiff_le_dist (P Q : EqualMeasurePartition μ ι) (i : ι) :
    μ.real (P.cell i ∆ Q.cell i) ≤ dist P Q :=
  Finset.single_le_sum (f := fun i => μ.real (P.cell i ∆ Q.cell i))
    (fun _ _ => measureReal_nonneg) (Finset.mem_univ i)

/-- Partitions converge if and only if every part converges in measure. -/
theorem tendsto_iff {κ : Type*} {l : Filter κ} {P : κ → EqualMeasurePartition μ ι}
    {Q : EqualMeasurePartition μ ι} :
    Tendsto P l (𝓝 Q) ↔ ∀ i, Tendsto (fun k => μ ((P k).cell i ∆ Q.cell i)) l (𝓝 0) := by
  have h (i : ι) : Tendsto (fun k => μ ((P k).cell i ∆ Q.cell i)) l (𝓝 0) ↔
      Tendsto (fun k => μ.real ((P k).cell i ∆ Q.cell i)) l (𝓝 0) :=
    (ENNReal.tendsto_toReal_iff (fun _ => measure_ne_top _ _) ENNReal.zero_ne_top).symm
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [h]
  constructor
  · exact fun h i => squeeze_zero (fun _ => measureReal_nonneg)
      (fun k => measureReal_symmDiff_le_dist (P k) Q i) h
  · intro h
    simpa [dist_def] using tendsto_finsetSum Finset.univ fun i _ => h i

end Finite

/-! ### Parts of a partition -/

theorem measure_cell_ne_zero (hμ₀ : μ ≠ 0) (P : EqualMeasurePartition μ ι) (i : ι) :
    μ (P.cell i) ≠ 0 := by
  rw [P.measure_cell]
  exact ENNReal.div_ne_zero.2 ⟨by simpa using hμ₀, ENNReal.natCast_ne_top _⟩

variable [FiniteDimensional ℝ E] [BorelSpace E]

/-- Different parts overlap in a null set. -/
theorem measure_cell_inter (hμ : μ ≪ volume) (P : EqualMeasurePartition μ ι) {i j : ι}
    (hij : i ≠ j) : μ (P.cell i ∩ P.cell j) = 0 := by
  refine measure_mono_null (t := frontier (P.cell i) ∪ frontier (P.cell j)) ?_
    (measure_union_null (hμ ((P.convex_cell i).addHaar_frontier volume))
      (hμ ((P.convex_cell j).addHaar_frontier volume)))
  rintro y ⟨hi, hj⟩
  by_cases h : y ∈ interior (P.cell i)
  · exact .inr ⟨subset_closure hj, disjoint_left.1 (P.disjoint_interior hij) h⟩
  · exact .inl ⟨subset_closure hi, h⟩

theorem interior_cell_nonempty (hμ : μ ≪ volume) (hμ₀ : μ ≠ 0) (P : EqualMeasurePartition μ ι)
    (i : ι) : (interior (P.cell i)).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  refine P.measure_cell_ne_zero hμ₀ i (measure_mono_null (t := frontier (P.cell i)) ?_
    (hμ ((P.convex_cell i).addHaar_frontier volume)))
  rw [frontier, h, sdiff_empty]
  exact subset_closure

/-- **Two parts are separated by a hyperplane.** -/
theorem exists_separation (hμ : μ ≪ volume) (hμ₀ : μ ≠ 0) (P : EqualMeasurePartition μ ι) {i j : ι}
    (hij : i ≠ j) : ∃ a : E, a ≠ 0 ∧ ∃ t : ℝ,
      (∀ y ∈ P.cell i, ⟪a, y⟫ ≤ t) ∧ ∀ y ∈ P.cell j, t ≤ ⟪a, y⟫ := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨f, t, h₁, h₂⟩ := geometric_hahn_banach_open_open (P.convex_cell i).interior
    isOpen_interior (P.convex_cell j).interior isOpen_interior (P.disjoint_interior hij)
  obtain ⟨y, hy⟩ := P.interior_cell_nonempty hμ hμ₀ i
  obtain ⟨z, hz⟩ := P.interior_cell_nonempty hμ hμ₀ j
  have hf (y : E) : ⟪(InnerProductSpace.toDual ℝ E).symm f, y⟫ = f y := by simp
  have hcl (k : ι) : P.cell k ⊆ closure (interior (P.cell k)) := by
    rw [(P.convex_cell k).closure_interior_eq_closure_of_nonempty_interior
      (P.interior_cell_nonempty hμ hμ₀ k)]
    exact subset_closure
  refine ⟨(InnerProductSpace.toDual ℝ E).symm f, fun h => ?_, t, fun y hy => ?_, fun y hy => ?_⟩
  · have hy' := h₁ y hy
    have hz' := h₂ z hz
    rw [← hf, h, inner_zero_left] at hy' hz'
    exact lt_asymm hy' hz'
  · rw [hf]
    exact closure_minimal (fun p hp => (h₁ p hp).le)
      (isClosed_le f.continuous continuous_const) (hcl i hy)
  · rw [hf]
    exact closure_minimal (fun p hp => (h₂ p hp).le)
      (isClosed_le continuous_const f.continuous) (hcl j hy)

/-! ### From configurations to partitions -/

section OfSites

open PowerDiagrams

variable [IsFiniteMeasure μ] [Nonempty ι]

/-- **The partition of a configuration**: the power diagram for the given different sites with cells
of equal measure. -/
noncomputable def ofSites (hμ : μ ≪ volume) (x : {x : ι → E // Function.Injective x}) :
    EqualMeasurePartition μ ι where
  cell := powerCell x.1 (equalWeights μ x.1)
  convex_cell := convex_powerCell
  isClosed_cell := isClosed_powerCell
  iUnion_cell := iUnion_powerCell
  disjoint_interior _ _ h := disjoint_interior_powerCell x.2 h
  measure_cell := measure_powerCell_equalWeights hμ x.2

theorem ofSites_cell (hμ : μ ≪ volume) (x : {x : ι → E // Function.Injective x}) (i : ι) :
    (ofSites hμ x).cell i = powerCell x.1 (equalWeights μ x.1) i := rfl

/-- The map from configurations to partitions is equivariant. -/
theorem ofSites_permuteSites (hμ : μ ≪ volume) (σ : Equiv.Perm ι)
    (x : {x : ι → E // Function.Injective x}) :
    ofSites hμ (permuteSites σ x) = σ • ofSites hμ x := by
  ext i : 2
  exact powerCell_equalWeights_comp μ σ⁻¹ x.1 i

/-- **The partition into cells of equal measure depends continuously on the sites**, for every
finite measure with a density. -/
theorem continuous_ofSites (hμ : μ ≪ volume) :
    Continuous (ofSites hμ : {x : ι → E // Function.Injective x} → EqualMeasurePartition μ ι) := by
  refine continuous_iff_continuousAt.2 fun x => tendsto_iff.2 fun i => ?_
  rcases eq_or_ne μ 0 with rfl | hμ₀
  · simp
  refine tendsto_measure_symmDiff_powerCell_of_tendsto hμ x.2 continuous_subtype_val.continuousAt
    (fun i => (ofSites hμ x).measure_cell_ne_zero hμ₀ i) (fun i => ?_) i
  simp only [fun y : {x : ι → E // Function.Injective x} =>
    measure_powerCell_equalWeights hμ y.2 i]
  exact tendsto_const_nhds

end OfSites

/-! ### From partitions to configurations -/

section ToSites

/-- The weight `exp (-‖y‖ ^ 2)`. -/
noncomputable def gaussWeight (y : E) : ℝ := Real.exp (-‖y‖ ^ 2)

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem continuous_gaussWeight : Continuous (gaussWeight (E := E)) := by
  unfold gaussWeight
  fun_prop

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem gaussWeight_pos (y : E) : 0 < gaussWeight y := Real.exp_pos _

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem norm_gaussWeight_le (y : E) : ‖gaussWeight y‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (gaussWeight_pos y).le]
  exact Real.exp_le_one_iff.2 (neg_nonpos.2 (sq_nonneg _))

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem norm_gaussWeight_smul_le (y : E) : ‖gaussWeight y • y‖ ≤ 1 := by
  rw [norm_smul, Real.norm_of_nonneg (gaussWeight_pos y).le, gaussWeight, Real.exp_neg,
    inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
  nlinarith [Real.add_one_le_exp (‖y‖ ^ 2), sq_nonneg (‖y‖ - 1)]

variable [IsFiniteMeasure μ]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem integrable_gaussWeight : Integrable (gaussWeight (E := E)) μ :=
  .of_bound continuous_gaussWeight.aestronglyMeasurable 1 (.of_forall norm_gaussWeight_le)

theorem integrable_gaussWeight_smul : Integrable (fun y : E => gaussWeight y • y) μ :=
  .of_bound (continuous_gaussWeight.smul continuous_id).aestronglyMeasurable 1
    (.of_forall norm_gaussWeight_smul_le)

omit [FiniteDimensional ℝ E] in
/-- The integral of a bounded function over the parts depends continuously on the partition. -/
theorem continuous_setIntegral_cell {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → G} (hf : Integrable f μ) {c : ℝ} (hc : ∀ y, ‖f y‖ ≤ c) (i : ι) :
    Continuous fun P : EqualMeasurePartition μ ι => ∫ y in P.cell i, f y ∂μ := by
  have hc₀ : 0 ≤ c := (norm_nonneg _).trans (hc 0)
  refine continuous_iff_continuousAt.2 fun Q => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have hd : Tendsto (fun P : EqualMeasurePartition μ ι => c * dist P Q + c * dist P Q) (𝓝 Q)
      (𝓝 0) := by
    have : Continuous fun P : EqualMeasurePartition μ ι => c * dist P Q + c * dist P Q := by
      fun_prop
    simpa using this.tendsto Q
  refine squeeze_zero (fun _ => norm_nonneg _) (fun P => ?_) hd
  dsimp only
  rw [← integral_inter_add_sdiff (s := P.cell i) (Q.isClosed_cell i).measurableSet hf.integrableOn,
    ← integral_inter_add_sdiff (s := Q.cell i) (P.isClosed_cell i).measurableSet hf.integrableOn,
    inter_comm (Q.cell i), add_sub_add_left_eq_sub]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;>
    refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun y _ => hc y).trans
      (mul_le_mul_of_nonneg_left
        ((measureReal_mono ?_).trans (measureReal_symmDiff_le_dist P Q i)) hc₀)
  · exact subset_union_left
  · exact subset_union_right

/-- **The barycenter of a part** for the measure with the density `exp (-‖y‖ ^ 2)` with respect to
`μ`. -/
noncomputable def barycenter (P : EqualMeasurePartition μ ι) (i : ι) : E :=
  (∫ y in P.cell i, gaussWeight y ∂μ)⁻¹ • ∫ y in P.cell i, gaussWeight y • y ∂μ

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsFiniteMeasure μ] in
theorem barycenter_smul (σ : Equiv.Perm ι) (P : EqualMeasurePartition μ ι) (i : ι) :
    (σ • P).barycenter i = P.barycenter (σ⁻¹ i) := rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem setIntegral_gaussWeight_pos {A : Set E} (hA : μ A ≠ 0) :
    0 < ∫ y in A, gaussWeight y ∂μ := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun y => (gaussWeight_pos y).le)
    integrable_gaussWeight.integrableOn]
  have : Function.support (gaussWeight (E := E)) = univ :=
    eq_univ_of_forall fun y => (gaussWeight_pos y).ne'
  rwa [this, univ_inter, pos_iff_ne_zero]

/-- The barycenter depends continuously on the partition. -/
theorem continuous_barycenter (hμ₀ : μ ≠ 0) (i : ι) :
    Continuous fun P : EqualMeasurePartition μ ι => P.barycenter i :=
  ((continuous_setIntegral_cell integrable_gaussWeight norm_gaussWeight_le i).inv₀ fun P =>
    (setIntegral_gaussWeight_pos (P.measure_cell_ne_zero hμ₀ i)).ne').smul
      (continuous_setIntegral_cell integrable_gaussWeight_smul norm_gaussWeight_smul_le i)

/-- The barycenter of a part in a closed half space lies in the open half space. -/
theorem inner_barycenter_lt (hμ : μ ≪ volume) (hμ₀ : μ ≠ 0) (P : EqualMeasurePartition μ ι) {i : ι}
    {a : E} (ha : a ≠ 0) {t : ℝ} (h : ∀ y ∈ P.cell i, ⟪a, y⟫ ≤ t) : ⟪a, P.barycenter i⟫ < t := by
  have hA := P.measure_cell_ne_zero hμ₀ i
  have hm := (P.isClosed_cell i).measurableSet
  have hpos := setIntegral_gaussWeight_pos hA
  have hint : Integrable (fun y => gaussWeight y * (t - ⟪a, y⟫)) μ := by
    have h₁ := (integrable_gaussWeight (μ := μ)).mul_const t
    have h₂ := (innerSL ℝ a).integrable_comp (integrable_gaussWeight_smul (μ := μ))
    refine (h₁.sub h₂).congr (.of_forall fun y => ?_)
    simp only [Pi.sub_apply, innerSL_apply_apply, real_inner_smul_right]
    ring
  have h₁ : 0 < ∫ y in P.cell i, gaussWeight y * (t - ⟪a, y⟫) ∂μ := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_iff' hm).2 (.of_forall fun y hy =>
      mul_nonneg (gaussWeight_pos y).le (sub_nonneg.2 (h y hy)))) hint.integrableOn]
    refine pos_iff_ne_zero.2 fun h₀ => hA ?_
    refine measure_mono_null (fun y hy => ?_)
      (measure_union_null h₀ (PowerDiagrams.measure_setOf_inner_eq hμ ha t))
    by_cases hy' : ⟪a, y⟫ = t
    · exact .inr hy'
    · exact .inl ⟨mul_ne_zero (gaussWeight_pos y).ne' (sub_ne_zero.2 (Ne.symm hy')), hy⟩
  have h₂ : ∫ y in P.cell i, gaussWeight y * (t - ⟪a, y⟫) ∂μ =
      t * (∫ y in P.cell i, gaussWeight y ∂μ) - ⟪a, ∫ y in P.cell i, gaussWeight y • y ∂μ⟫ := by
    have h₃ : ⟪a, ∫ y in P.cell i, gaussWeight y • y ∂μ⟫ =
        ∫ y in P.cell i, ⟪a, gaussWeight y • y⟫ ∂μ :=
      ((innerSL ℝ a).integral_comp_comm integrable_gaussWeight_smul.integrableOn).symm
    have h₄ : IntegrableOn (fun y : E => ⟪a, gaussWeight y • y⟫) (P.cell i) μ :=
      (innerSL ℝ a).integrable_comp integrable_gaussWeight_smul.integrableOn
    rw [h₃, ← integral_const_mul, ← integral_sub
      (integrable_gaussWeight.integrableOn.const_mul t) h₄]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [real_inner_smul_right]
    ring
  rw [barycenter, real_inner_smul_right, inv_mul_lt_iff₀ hpos]
  linarith

/-- **The barycenters of different parts are different.** -/
theorem barycenter_injective (hμ : μ ≪ volume) (hμ₀ : μ ≠ 0) (P : EqualMeasurePartition μ ι) :
    Function.Injective P.barycenter := by
  intro i j h
  by_contra hij
  obtain ⟨a, ha, t, h₁, h₂⟩ := P.exists_separation hμ hμ₀ hij
  have h₃ := P.inner_barycenter_lt hμ hμ₀ ha h₁
  have h₄ := P.inner_barycenter_lt hμ hμ₀ (neg_ne_zero.2 ha) (t := -t) fun y hy => by
    rw [inner_neg_left]
    exact neg_le_neg (h₂ y hy)
  rw [inner_neg_left, ← h] at h₄
  linarith

/-- **The configuration of a partition**: the barycenters of the parts, with respect to a weight for
which all integrals exist. -/
noncomputable def toSites (hμ : μ ≪ volume) (hμ₀ : μ ≠ 0) (P : EqualMeasurePartition μ ι) :
    {x : ι → E // Function.Injective x} :=
  ⟨P.barycenter, P.barycenter_injective hμ hμ₀⟩

/-- The map from partitions to configurations is equivariant. -/
theorem toSites_smul (hμ : μ ≪ volume) (hμ₀ : μ ≠ 0) (σ : Equiv.Perm ι)
    (P : EqualMeasurePartition μ ι) :
    toSites hμ hμ₀ (σ • P) = permuteSites σ (toSites hμ hμ₀ P) := rfl

/-- **The barycenters give a continuous map from the partitions to the configurations of different
points**, for every finite measure `μ ≠ 0` with a density. -/
theorem continuous_toSites (hμ : μ ≪ volume) (hμ₀ : μ ≠ 0) :
    Continuous (toSites (ι := ι) hμ hμ₀) :=
  (continuous_pi fun i => continuous_barycenter hμ₀ i).subtype_mk _

/-- **The configurations of different points and the partitions into parts of equal measure have
continuous equivariant maps to the same spaces.** Here `Y` is any space with an action of the
permutations. This is the reduction of Theorem 1.4 to Theorem 1.2 in Section 2 of
P. V. M. Blagojević and G. M. Ziegler, *Convex equipartitions via equivariant obstruction theory*,
Israel J. Math. 200 (2014). -/
theorem exists_equivariant_iff [Nonempty ι] (hμ : μ ≪ volume) (hμ₀ : μ ≠ 0) {Y : Type*}
    [TopologicalSpace Y] (act : Equiv.Perm ι → Y → Y) :
    (∃ f : {x : ι → E // Function.Injective x} → Y, Continuous f ∧
      ∀ σ x, f (permuteSites σ x) = act σ (f x)) ↔
    ∃ F : EqualMeasurePartition μ ι → Y, Continuous F ∧ ∀ σ P, F (σ • P) = act σ (F P) := by
  constructor
  · rintro ⟨f, hf, h⟩
    exact ⟨f ∘ toSites hμ hμ₀, hf.comp (continuous_toSites hμ hμ₀), fun σ P =>
      (congrArg f (toSites_smul hμ hμ₀ σ P)).trans (h σ _)⟩
  · rintro ⟨F, hF, h⟩
    exact ⟨F ∘ ofSites hμ, hF.comp (continuous_ofSites hμ), fun σ x =>
      (congrArg F (ofSites_permuteSites hμ σ x)).trans (h σ _)⟩

end ToSites

end EqualMeasurePartition

end TopComb
