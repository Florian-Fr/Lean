module

public import TopComb.ShortIE.Coefficients
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-! # The Venn diagram equations and finite measures

For Lemma 2.1 of arXiv:1207.2591, the row equations give the identity
of indicator functions, hence the formula for every finite measure.
Conversely, Dirac measures recover each row.
-/

@[expose] public section
noncomputable section
namespace TopComb.ShortIE

open Finset MeasureTheory
open scoped Classical

variable {X ι : Type*} [Fintype ι]

/-- The pattern of memberships of one point of the ground set. -/
def pattern (F : ι → Set X) (x : X) : Finset ι :=
  univ.filter fun i => x ∈ F i

/-- Nonempty membership patterns realized on the ground set. -/
def venn (F : ι → Set X) : Finset (Finset ι) :=
  univ.filter fun A => A.Nonempty ∧ ∃ x, pattern F x = A

/-- Intersection indexed by `T`. -/
def overlap (F : ι → Set X) (T : Finset ι) : Set X := {x | ∀ i ∈ T, x ∈ F i}

variable {F : ι → Set X} {A : Finset ι}

theorem mem_venn : A ∈ venn F ↔ A.Nonempty ∧ ∃ x, pattern F x = A := by simp [venn]

theorem mem_overlap {x : X} : x ∈ overlap F A ↔ A ⊆ pattern F x := by
  simp [overlap,pattern,Finset.subset_iff]

theorem pattern_nonempty (x : X) : (pattern F x).Nonempty ↔ x ∈ ⋃ i, F i := by
  simp [pattern,Finset.Nonempty]

variable [DecidableEq ι]

theorem sum_patterns (F : ι → Set X) (x : X) (w : Finset ι → ℝ) :
    ∑ T ∈ (pattern F x).powerset, w T =
      ∑ T : Finset ι, if x ∈ overlap F T then w T else 0 := by
  have he : (pattern F x).powerset = univ.filter (fun T => x ∈ overlap F T) := by
    ext T
    simp [mem_overlap]
  rw [he,sum_filter]

variable [MeasurableSpace X]

/-- An inclusion-exclusion formula valid for all finite measures.
Coordinates outside the nerve contribute zero. -/
def Formula (F : ι → Set X) (w : Finset ι → ℝ) : Prop :=
  w ∅ = 0 ∧ ∀ (μ : Measure X) [IsFiniteMeasure μ],
    μ.real (⋃ i, F i) = ∑ T : Finset ι, w T * μ.real (overlap F T)

omit [Fintype ι] [DecidableEq ι] in
theorem measurable_overlap (hF : ∀ i, MeasurableSet (F i)) (T : Finset ι) :
    MeasurableSet (overlap F T) := by
  have he : overlap F T = ⋂ i ∈ T, F i := by ext; simp [overlap]
  rw [he]
  exact MeasurableSet.biInter T.countable_toSet (fun i _ => hF i)

/-- Lemma 2.1 of arXiv:1207.2591. The IE-vector equations are exactly
the finite family of equalities indexed by the Venn diagram. -/
theorem formula_iff (hF : ∀ i, MeasurableSet (F i)) (w : Finset ι → ℝ) :
    Formula F w ↔ Valid (venn F) w := by
  have hu := MeasurableSet.iUnion hF
  have ho := measurable_overlap hF
  constructor
  · rintro ⟨hz,h⟩
    refine ⟨hz,fun A ha => ?_⟩
    obtain ⟨hn,x,rfl⟩ := mem_venn.mp ha
    rw [sum_patterns]
    have he := (h (Measure.dirac x)).symm
    rw [measureReal_def,Measure.dirac_apply_of_mem ((pattern_nonempty x).mp hn),
      ENNReal.toReal_one] at he
    refine Eq.trans ?_ he
    apply sum_congr rfl
    intro T _
    rw [measureReal_def,Measure.dirac_apply' x (ho T)]
    by_cases hx : x ∈ overlap F T <;> simp [hx]
  rintro ⟨hz,h⟩
  refine ⟨hz,fun μ _ => ?_⟩
  have he (x : X) :
      (⋃ i, F i).indicator 1 x =
        ∑ T : Finset ι, (overlap F T).indicator (fun _ => w T) x := by
    simp only [Set.indicator,Pi.one_apply,← sum_patterns]
    by_cases hx : x ∈ ⋃ i, F i
    · rw [ite_eq_left hx]
      exact (h _ (mem_venn.mpr ⟨(pattern_nonempty x).mpr hx,x,rfl⟩)).symm
    have hem := not_nonempty_iff_eq_empty.mp (mt (pattern_nonempty x).mp hx)
    simp [hem,hz,hx]
  rw [← integral_indicator_one hu]
  simp_rw [he]
  rw [integral_finsetSum]
  · refine sum_congr rfl fun T _ => ?_
    rw [integral_indicator_const _ (ho T),smul_eq_mul,mul_comm]
  exact fun T _ => (integrable_const _).indicator (ho T)

end TopComb.ShortIE
