module

public import TopComb.MassPartition.Bisector
public import TopComb.MassPartition.Ellipsoid
public import TopComb.MassPartition.Reductions

/-!
# Dividing bodies in space into four and eight parts of equal volume

H. Hadwiger, *Simultane Vierteilung zweier Körper*, Arch. Math. 17 (1966), 274–278.

* `TopComb.MassPartition.exists_common_quartering`: for two compact sets in `ℝ³` there are two
  planes such that each of the four closed wedges contains a quarter of the volume of each set.
* `TopComb.MassPartition.exists_orthogonal_quartering`: a compact set in `ℝ³` is divided into four
  parts of equal volume by two orthogonal planes through a given point.
* `TopComb.MassPartition.exists_division_into_eight`: a compact set in `ℝ³` is divided into eight
  parts of equal volume by three planes, one of them with a given normal direction.

For the second statement one of the two bodies is a ball: a plane that halves the volume of a ball
contains its center, and two planes that divide a ball into quarters are orthogonal. For the third
one the body is halved by a plane with the given direction, and then the two halves are divided into
quarters by two common planes. Both arguments work for all finite measures for which hyperplanes
have measure zero, and in any dimension in which `j` such measures have a common equipartition by
two hyperplanes (`exists_orthogonal_equipartition`, `exists_equipartition_prescribed_normal`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TopComb.MassPartition

open TopComb.Products

variable {d k j : ℕ}

/-- In an equipartition of a mass by `k` hyperplanes also the `2 ^ k` closed parts have equal mass,
the fraction `1 / 2 ^ k` of the total mass. -/
theorem IsEquipartitionK.measure_closed {μ : Measure (E d)} (hμ : IsMass μ) {u : Fin k → E d}
    {a : Fin k → ℝ} (h : IsEquipartitionK μ u a) {s : Fin k → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1) :
    μ {x | ∀ i, 0 ≤ s i * (inner ℝ (u i) x - a i)} = μ univ / 2 ^ k := by
  let β : Fin k → ZMod 2 := fun i => if s i = 1 then 0 else 1
  have hβ (i) : walshSign (β i) = s i := by
    rcases hs i with h | h
    · simp [β, h, walshSign_zero]
    · rw [h, show β i = 1 from ite_eq_right (by rw [h]; norm_num), walshSign_one]
  have h1 : μ {x | ∀ i, 0 ≤ s i * (inner ℝ (u i) x - a i)} = μ (affineOrthant u a β) := by
    refine le_antisymm ?_ (measure_mono fun x hx i => ?_)
    · calc _ ≤ μ (affineOrthant u a β ∪ ⋃ i, {x | inner ℝ (u i) x = a i}) := measure_mono ?_
        _ ≤ μ (affineOrthant u a β) + μ (⋃ i, {x | inner ℝ (u i) x = a i}) := measure_union_le _ _
        _ = _ := by rw [measure_iUnion_null fun i => hμ.2 _ (h.1 i) _, add_zero]
      intro x hx
      by_cases h0 : ∃ i, inner ℝ (u i) x = a i
      · exact Or.inr (mem_iUnion.2 h0)
      · push Not at h0
        refine Or.inl fun i => lt_of_le_of_ne (hβ i ▸ hx i) (Ne.symm ?_)
        refine mul_ne_zero ?_ (sub_ne_zero.2 (h0 i))
        rw [hβ]
        rcases hs i with h | h <;> rw [h] <;> norm_num
    · exact hβ i ▸ (hx i).le
  rw [h1, ENNReal.eq_div_iff (by simp) (by finiteness)]
  exact h.two_pow_mul hμ β

/-- The restriction of the volume to a compact set is a mass. -/
theorem isMass_volume_restrict {A : Set (E d)} (hA : IsCompact A) :
    IsMass (volume.restrict A) := by
  have : IsFiniteMeasure (volume.restrict A) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hA.measure_lt_top⟩
  exact isMass_of_absolutelyContinuous
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)

/-- Any two masses on `ℝ³` have a common equipartition by two planes. -/
theorem massEquipartPropK_two_two_three : MassEquipartPropK 2 2 3 := by
  have h := massEquipartPropK_massDelta (j := 2) (k := 2) (by norm_num)
  have h2 := massDelta_two_pow 1
  rw [ramosBound_two] at h2
  rwa [show massDelta 2 2 = 3 by simpa using h2] at h

/-! ### Orthogonal hyperplanes through a point -/

/-- If any `j + 1` masses on `ℝᵈ` have a common equipartition by two hyperplanes, then any `j`
masses have a common equipartition by two orthogonal hyperplanes through a given point `p`. The
additional mass is the volume in a ball with center `p`. -/
theorem exists_orthogonal_equipartition (h : MassEquipartPropK (j + 1) 2 d)
    {μ : Fin j → Measure (E d)} (hμ : ∀ l, IsMass (μ l)) (p : E d) :
    ∃ u : Fin 2 → E d, inner ℝ (u 0) (u 1) = 0 ∧
      ∀ l, IsEquipartitionK (μ l) u fun i => inner ℝ (u i) p := by
  let ν := uniformEllipsoid p (1 : Matrix (Fin d) (Fin d) ℝ)
  have hprob : IsProbabilityMeasure ν := isProbabilityMeasure_uniformEllipsoid Matrix.PosDef.one p
  have hν : IsMass ν := isMass_of_absolutelyContinuous (uniformEllipsoid_absolutelyContinuous _ _)
  obtain ⟨u, a, hua⟩ := h (Fin.cons ν μ : Fin (j + 1) → Measure (E d))
    (Fin.cases (by simpa using hν) (by simpa using hμ))
  have h0 : IsEquipartitionK ν u a := by simpa using hua 0
  have h1 : IsEquipartition ν (u 0) (a 0) (u 1) (a 1) := by
    intro s t hs ht
    let β : Fin 2 → ZMod 2 := ![if s = 1 then 0 else 1, if t = 1 then 0 else 1]
    have hsgn (s : SignType) (hs : s ≠ 0) :
        walshSign (if s = 1 then 0 else 1) = (s : ℝ) := by
      cases s
      · exact absurd rfl hs
      · simp [walshSign_one]
      · simp [walshSign_zero]
    have hset : {x | 0 < (s : ℝ) * (inner ℝ (u 0) x - a 0) ∧
        0 < (t : ℝ) * (inner ℝ (u 1) x - a 1)} = affineOrthant u a β := by
      ext x
      simp only [affineOrthant, mem_ofPred_eq, Fin.forall_fin_two, β, Matrix.cons_val_zero,
        Matrix.cons_val_one, hsgn s hs, hsgn t ht]
    have h2 := h0.two_pow_mul hν β
    rw [measure_univ] at h2
    rw [hset, ENNReal.eq_div_iff (by simp) (by simp)]
    convert h2 using 2
    norm_num
  obtain ⟨ha0, ha1, horth⟩ :=
    (isEquipartition_uniformEllipsoid_iff Matrix.PosDef.one (h0.1 0) (h0.1 1)).1 h1
  have ha : a = fun i => inner ℝ (u i) p := funext (Fin.forall_fin_two.2 ⟨ha0, ha1⟩)
  refine ⟨u, ?_, fun l => ha ▸ by simpa using hua l.succ⟩
  rw [Matrix.one_mulVec] at horth
  simpa [PiLp.inner_apply, dotProduct, mul_comm] using horth

/-- **Quartering by orthogonal planes through a given point** (H. Hadwiger, *Simultane Vierteilung
zweier Körper*, 1966, first corollary; the statement was conjectured by J. W. Jaworowski). For a
compact set `A ⊆ ℝ³` and a point `p` there are two orthogonal planes through `p` such that each of
the four closed parts of space contains a quarter of the volume of `A`. -/
theorem exists_orthogonal_quartering {A : Set (E 3)} (hA : IsCompact A) (p : E 3) :
    ∃ u v : E 3, u ≠ 0 ∧ v ≠ 0 ∧ inner ℝ u v = 0 ∧
      ∀ s ∈ ({1, -1} : Set ℝ), ∀ t ∈ ({1, -1} : Set ℝ),
        volume (A ∩ {x | 0 ≤ s * inner ℝ u (x - p) ∧ 0 ≤ t * inner ℝ v (x - p)}) =
          volume A / 4 := by
  have hm := isMass_volume_restrict hA
  obtain ⟨u, horth, hu⟩ := exists_orthogonal_equipartition massEquipartPropK_two_two_three
    (μ := fun _ : Fin 1 => volume.restrict A) (fun _ => hm) p
  refine ⟨u 0, u 1, (hu 0).1 0, (hu 0).1 1, horth, fun s hs t ht => ?_⟩
  have h := (hu 0).measure_closed hm (s := ![s, t]) (Fin.forall_fin_two.2 ⟨hs, ht⟩)
  simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    ← inner_sub_right] at h
  rw [Measure.restrict_apply_univ, Measure.restrict_apply' hA.measurableSet] at h
  rw [inter_comm, h]
  norm_num

/-! ### Two bodies -/

/-- **Hadwiger's theorem on the common quartering of two bodies** (H. Hadwiger, *Simultane
Vierteilung zweier Körper*, 1966). For compact sets `A, B ⊆ ℝ³` there are two planes such that each
of the four closed wedges contains a quarter of the volume of `A` and a quarter of the volume of
`B`. -/
theorem exists_common_quartering {A B : Set (E 3)} (hA : IsCompact A) (hB : IsCompact B) :
    ∃ (u v : E 3) (a b : ℝ), u ≠ 0 ∧ v ≠ 0 ∧
      ∀ s ∈ ({1, -1} : Set ℝ), ∀ t ∈ ({1, -1} : Set ℝ),
        volume (A ∩ {x | 0 ≤ s * (inner ℝ u x - a) ∧ 0 ≤ t * (inner ℝ v x - b)}) =
            volume A / 4 ∧
          volume (B ∩ {x | 0 ≤ s * (inner ℝ u x - a) ∧ 0 ≤ t * (inner ℝ v x - b)}) =
            volume B / 4 := by
  obtain ⟨u, a, hu⟩ := massEquipartPropK_two_two_three
    ![volume.restrict A, volume.restrict B]
    (Fin.forall_fin_two.2 ⟨isMass_volume_restrict hA, isMass_volume_restrict hB⟩)
  have key {C : Set (E 3)} (hC : IsCompact C) (h : IsEquipartitionK (volume.restrict C) u a) {s t}
      (hs : s ∈ ({1, -1} : Set ℝ)) (ht : t ∈ ({1, -1} : Set ℝ)) :
      volume (C ∩ {x | 0 ≤ s * (inner ℝ (u 0) x - a 0) ∧ 0 ≤ t * (inner ℝ (u 1) x - a 1)}) =
        volume C / 4 := by
    have h := h.measure_closed (isMass_volume_restrict hC) (s := ![s, t])
      (Fin.forall_fin_two.2 ⟨hs, ht⟩)
    simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    rw [Measure.restrict_apply_univ, Measure.restrict_apply' hC.measurableSet] at h
    rw [inter_comm, h]
    norm_num
  exact ⟨u 0, u 1, a 0, a 1, (hu 0).1 0, (hu 0).1 1,
    fun s hs t ht => ⟨key hA (hu 0) hs ht, key hB (hu 1) hs ht⟩⟩

/-! ### One hyperplane with a given normal -/

/-- If any two masses on `ℝᵈ` have a common equipartition by `k` hyperplanes, then for every mass
and every `w ≠ 0` there are a hyperplane with normal `w` and `k` further hyperplanes that divide the
mass into `2 ^ (k + 1)` equal parts. -/
theorem exists_equipartition_prescribed_normal (h : MassEquipartPropK 2 k d) {μ : Measure (E d)}
    (hμ : IsMass μ) {w : E d} (hw : w ≠ 0) :
    ∃ (c : ℝ) (u : Fin k → E d) (a : Fin k → ℝ), (∀ i, u i ≠ 0) ∧
      ∀ r ∈ ({1, -1} : Set ℝ), ∀ s : Fin k → ℝ, (∀ i, s i ∈ ({1, -1} : Set ℝ)) →
        μ {x | 0 ≤ r * (inner ℝ w x - c) ∧ ∀ i, 0 ≤ s i * (inner ℝ (u i) x - a i)} =
          μ univ / 2 ^ (k + 1) := by
  have := hμ.1
  have hnull := ((isMass_iff_nullHyperplanes μ).1 hμ).2
  obtain ⟨c, hc⟩ := hμ.exists_isBisector hw
  let H : ℝ → Set (E d) := fun r => {x | 0 ≤ r * (inner ℝ w x - c)}
  have hH (r) : MeasurableSet (H r) := (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  have h1 : H 1 = upperHalf w c := by
    ext x
    simp [H, upperHalf, real_inner_comm]
  have h2 : H (-1) = lowerHalf w c := by
    ext x
    simp [H, lowerHalf, real_inner_comm]
  have heq : μ (upperHalf w c) = μ (lowerHalf w c) :=
    (measureReal_eq_measureReal_iff).1 (sub_eq_zero.1 hc)
  have hadd : μ (upperHalf w c) + μ (lowerHalf w c) = μ univ := by
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    exact measure_upperHalf_add_lowerHalf hnull (b := c) (Or.inl hw)
  have hhalf (r) (hr : r ∈ ({1, -1} : Set ℝ)) : μ (H r) = μ univ / 2 := by
    rw [ENNReal.eq_div_iff (by simp) (by simp), two_mul]
    rcases hr with rfl | hr
    · rw [h1]
      nth_rw 2 [heq]
      exact hadd
    · rw [hr, h2]
      nth_rw 1 [← heq]
      exact hadd
  obtain ⟨u, a, hu⟩ := h ![μ.restrict (H 1), μ.restrict (H (-1))]
    (Fin.forall_fin_two.2 ⟨hμ.restrict _, hμ.restrict _⟩)
  refine ⟨c, u, a, (hu 0).1, fun r hr s hs => ?_⟩
  have hres : IsEquipartitionK (μ.restrict (H r)) u a := by
    rcases hr with rfl | hr
    · exact hu 0
    · rw [hr]
      exact hu 1
  have h3 := hres.measure_closed (hμ.restrict _) hs
  rw [Measure.restrict_apply_univ, hhalf r hr, Measure.restrict_apply' (hH r), inter_comm] at h3
  refine h3.trans ?_
  rw [pow_succ', ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (by simp) (by simp)]
  ring

/-- **Division of a body into eight equal parts** (H. Hadwiger, *Simultane Vierteilung zweier
Körper*, 1966, second corollary). For a compact set `A ⊆ ℝ³` and a direction `w ≠ 0` there are a
plane with normal `w` and two further planes such that each of the eight closed parts of space
contains an eighth of the volume of `A`. -/
theorem exists_division_into_eight {A : Set (E 3)} (hA : IsCompact A) {w : E 3} (hw : w ≠ 0) :
    ∃ (u v : E 3) (a b c : ℝ), u ≠ 0 ∧ v ≠ 0 ∧
      ∀ r ∈ ({1, -1} : Set ℝ), ∀ s ∈ ({1, -1} : Set ℝ), ∀ t ∈ ({1, -1} : Set ℝ),
        volume (A ∩ {x | 0 ≤ r * (inner ℝ w x - c) ∧ 0 ≤ s * (inner ℝ u x - a) ∧
          0 ≤ t * (inner ℝ v x - b)}) = volume A / 8 := by
  obtain ⟨c, u, a, hu, h⟩ := exists_equipartition_prescribed_normal
    massEquipartPropK_two_two_three (isMass_volume_restrict hA) hw
  refine ⟨u 0, u 1, a 0, a 1, c, hu 0, hu 1, fun r hr s hs t ht => ?_⟩
  have h := h r hr ![s, t] (Fin.forall_fin_two.2 ⟨hs, ht⟩)
  simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [Measure.restrict_apply_univ, Measure.restrict_apply' hA.measurableSet] at h
  rw [inter_comm, h]
  norm_num

end TopComb.MassPartition
