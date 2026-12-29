module

public import TopComb.DissectedWheel.Partition

/-!
# Six prescribed masses in a diagonally dissected wheel
-/

@[expose] public section
noncomputable section

open MeasureTheory Set TopComb.NestedPartitions

namespace TopComb.DissectedWheel

variable {t d w a h s : ℝ}

/-- A diagonally dissected 4-wheel in the orientation of Figure 2b.
The vertices are strictly exposed by the right, up, left and down
coordinate functionals in that cyclic order. The hub is interior. -/
structure IsDissected (E₁ E₂ E₃ E₄ T₁ T₂ : Set Plane) : Prop where
  partition : ManyMeasures.IsConvexPartition
    (Sum.elim (![T₁,E₁,E₂] : Fin 3 → Set Plane) (![T₂,E₄,E₃] : Fin 3 → Set Plane))
  geometry : ∃ v₀ v₁ v₂ v₃ z : Plane,
    v₂ 0 < v₁ 0 ∧ v₁ 0 < v₀ 0 ∧ v₂ 0 < v₃ 0 ∧ v₃ 0 < v₀ 0 ∧
    v₃ 1 < v₀ 1 ∧ v₀ 1 = v₂ 1 ∧ v₀ 1 < v₁ 1 ∧
    T₁ = convexHull ℝ {v₀,v₂,v₁} ∧ T₂ = convexHull ℝ {v₀,v₂,v₃} ∧
    T₁ ∪ T₂ = convexHull ℝ {v₀,v₁,v₂,v₃} ∧ z ∈ interior (T₁ ∪ T₂) ∧
    E₁ = WheelPartitions.exterior z v₀ v₁ ∧ E₂ = WheelPartitions.exterior z v₂ v₁ ∧
    E₃ = WheelPartitions.exterior z v₂ v₃ ∧ E₄ = WheelPartitions.exterior z v₀ v₃

/-- **Theorem 1.3 of arXiv:2612.18899.** The four exterior masses are
in cyclic order, with the first two adjacent to the first triangle. -/
theorem prescribe {μ : Measure Plane} [IsProbabilityMeasure μ] (hμ : μ ≪ volume)
    (hb : Bornology.IsBounded μ.support) {a₁ a₂ a₃ a₄ b₁ b₂ : ℝ}
    (p₁ : 0 < a₁) (p₂ : 0 < a₂) (p₃ : 0 < a₃) (p₄ : 0 < a₄)
    (q₁ : 0 < b₁) (q₂ : 0 < b₂) (hs : a₁ + a₂ + a₃ + a₄ + b₁ + b₂ = 1) :
    ∃ E₁ E₂ E₃ E₄ T₁ T₂, IsDissected E₁ E₂ E₃ E₄ T₁ T₂ ∧
      μ.real E₁ = a₁ ∧ μ.real E₂ = a₂ ∧ μ.real E₃ = a₃ ∧ μ.real E₄ = a₄ ∧
      μ.real T₁ = b₁ ∧ μ.real T₂ = b₂ := by
  obtain ⟨t,w,hw,⟨a,h,hh,ha,et,er,el⟩,⟨b,k,hk,hb',ef,eg,ej⟩⟩ :=
    dissected_wheel hμ hb p₁ p₂ p₃ p₄ q₁ q₂ hs
  refine ⟨_,_,_,_,_,_,⟨?_,?_⟩,er,el,ej,eg,et,ef⟩
  · apply partition hμ hw hh hk
    rintro (i|i) <;> fin_cases i <;>
      simp [cells, fan, er, el, ej, eg, et, ef, p₁, p₂, p₃, p₄, q₁, q₂]
  · have hd : (-1:ℝ)*(-1) = 1 := by norm_num
    obtain ⟨he,hi⟩ := quadrilateral (t := t) hw hh ha hk hb'
    refine ⟨base t w 1, tip t 1 a h, base t w (-1), tip t (-1) b k, hub t,
      ?_,?_,?_,?_,?_,rfl,?_, core_hull (one_mul _) hw hh,core_hull hd hw hk,
      he.trans (congrArg (convexHull ℝ) ?_),hi,outer_exterior (one_mul _) hw hh (one_mul _),
      outer_exterior (one_mul _) hw hh hd,outer_exterior hd hw hk hd,
      outer_exterior hd hw hk (one_mul _)⟩
    · simpa [base,tip] using (abs_lt.mp ha).1
    · simpa [base,tip] using (abs_lt.mp ha).2
    · simpa [base,tip] using (abs_lt.mp hb').1
    · simpa [base,tip] using (abs_lt.mp hb').2
    · simp [base,tip,hk]
    · simp [base,tip,hh]
    · ext p
      simp only [vertices, mem_union, mem_insert_iff, mem_singleton_iff]
      tauto

end TopComb.DissectedWheel
