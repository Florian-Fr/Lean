module

public import NonlinearLL.Main
public import NonlinearLL.Forcing
public import TopComb.Index.Sphere

@[expose] public section

/-!
# The coindex bounds

Theorem 6.2 is stated by explicit sphere maps: the norm sublevel admits an
equivariant map from `Sⁿ` and admits no equivariant map from `S²ⁿ`. For a
positive integer `n` these are the bounds `n ≤ coind ≤ 2*n-1`. The coindex is the library's
`TopComb.CoindexGE` (`lib/TopComb/Index/Sphere.lean`), which also bounds the `ℤ/2`-index from
below (`TopComb.CoindexGE.le_index`).
-/

noncomputable section

open Set MeasureTheory TopComb.MotionPlanning
open scoped ContDiff
open TopComb.Examples (Sphere)
open TopComb (CoindexGE)

namespace NonlinearLL

/-- The sublevel `Y_n` in Section 6, with the induced L¹ topology. -/
def Yn (n : ℕ) : Set SmoothCircleMap := {h | w11 h ≤ 1 + Real.pi * n}

/-- The antipodal action preserves the norm sublevel. -/
def negYn (n : ℕ) (h : Yn n) : Yn n := ⟨-h.1, by
  change w11 (-((h.1) : ℝ → ℂ)) ≤ 1 + Real.pi * n
  rw [w11_neg]
  exact h.2⟩

theorem continuous_negYn (n : ℕ) : Continuous (negYn n) :=
  (SmoothCircleMap.continuous_neg.comp continuous_subtype_val).subtype_mk _

theorem involutive_negYn (n : ℕ) : Function.Involutive (negYn n) :=
  fun h => Subtype.ext (neg_neg h.1)

/-- The lower bound holds also when `n=0`. -/
theorem coindex_Yn_lower (n : ℕ) : CoindexGE (negYn n) n := by
  obtain ⟨β, ho, hb⟩ := exists_bounded_sphere_map n
  refine ⟨⟨fun x => ⟨β x, hb x⟩, β.continuous.subtype_mk _⟩, fun x => ?_⟩
  exact Subtype.ext (ho x)

/-- The upper bound uses the real forcing family as a complex test map. -/
theorem coindex_Yn_upper (n : ℕ) (hn : 1 ≤ n) : ¬ CoindexGE (negYn n) (2 * n) := by
  obtain ⟨f, hf, hforce⟩ := exists_forcing_family n hn
  let F : Fin n → ℝ → ℂ := fun j x => (f j x : ℂ)
  have hF : ∀ j, IntervalIntegrable (F j) volume 0 1 :=
    fun j => ⟨(hf j).1.ofReal, (hf j).2.ofReal⟩
  rintro ⟨β, ho⟩
  let ψ : C(Sphere (2 * n), Fin n → ℂ) :=
    ⟨fun x => testMap F (β x).1,
      (continuous_testMap hF).comp (continuous_subtype_val.comp β.continuous)⟩
  have hdim : Module.finrank ℝ (Fin n → ℂ) ≤ 2 * n := by
    rw [finrank_real_of_complex]
    simp
  obtain ⟨x, hx⟩ := exists_zero_of_continuous_odd_sphere_finrank hdim ψ (by
    intro x
    change testMap F (β (-x)).1 = -testMap F (β x).1
    rw [ho]
    exact testMap_neg F (β x).1)
  have hzero : ∀ j, (∫ t in (0 : ℝ)..1, (f j t : ℂ) * (β x).1 t) = 0 :=
    fun j => congrFun hx j
  have hgt := hforce (β x).1 ((β x).1.smooth.of_le (by simp))
    (fun t ht => (β x).1.norm_eq_one ht) hzero
  exact (not_lt_of_ge (β x).2) hgt

/-- Theorem 6.2: `n ≤ coind Y_n ≤ 2*n-1`, for `n ≥ 1`. -/
theorem coindex_Yn (n : ℕ) (hn : 1 ≤ n) :
    CoindexGE (negYn n) n ∧ ¬ CoindexGE (negYn n) (2 * n) :=
  ⟨coindex_Yn_lower n, coindex_Yn_upper n hn⟩

end NonlinearLL
