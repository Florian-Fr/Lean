module

public import NeuralCodes.Grid

/-!
# Interpolation on the space-time grid

The product of the one-dimensional tent functions at a grid site is positive exactly when
every scaled coordinate differs from the corresponding index by less than one. Rounding
down gives such a site in the cubical realization. Normalizing the products gives a
continuous partition of unity whose active sites are neighbors in space and time.
-/

@[expose] public section

namespace NeuralCodes.Grid

noncomputable section

variable {n m : ℕ} {K : Complex n}

/-- A spatial node paired with an integer time index. -/
abbrev Site (K : Complex n) (m : ℕ) := Node K m × Fin (m + 1)

/-- The piecewise linear tent centered at an integer grid coordinate. -/
def tent (a : ℕ) (x : ℝ) : ℝ := max (1 - |x - a|) 0

private theorem tent_nonneg (a : ℕ) (x : ℝ) : 0 ≤ tent a x :=
  le_max_right _ _

private theorem tent_pos {a : ℕ} {x : ℝ} : 0 < tent a x ↔ |x - a| < 1 := by
  simp [tent, lt_max_iff, sub_pos]

/-- The product of the spatial and temporal tent functions. -/
def rawWeight (p : Site K m) (x : unitInterval × cube K) : ℝ :=
  tent p.2.val (m * x.1.val) * ∏ i, tent (p.1.val i).val (m * x.2.val i)

private theorem raw_nonneg (p : Site K m) (x : unitInterval × cube K) : 0 ≤ rawWeight p x :=
  mul_nonneg (tent_nonneg _ _) (Finset.prod_nonneg fun _ _ => tent_nonneg _ _)

private theorem continuous_raw (p : Site K m) : Continuous (rawWeight p) := by
  unfold rawWeight tent
  apply Continuous.mul
  · fun_prop
  · apply continuous_finsetProd
    intro i _
    fun_prop

private theorem raw_pos_iff (p : Site K m) (x : unitInterval × cube K) :
    0 < rawWeight p x ↔ |(m : ℝ) * x.1.val - p.2.val| < 1 ∧
      ∀ i, |(m : ℝ) * x.2.val i - (p.1.val i).val| < 1 := by
  unfold rawWeight
  simp only [← tent_pos]
  constructor
  · intro h
    refine ⟨pos_of_mul_pos_left h (Finset.prod_nonneg fun _ _ => tent_nonneg _ _), ?_⟩
    intro i
    have hp := pos_of_mul_pos_right h (tent_nonneg _ _)
    apply lt_of_le_of_ne (tent_nonneg _ _)
    intro he
    exact hp.ne (Finset.prod_eq_zero (Finset.mem_univ i) he.symm).symm
  · rintro ⟨ht, hq⟩
    exact mul_pos ht (Finset.prod_pos fun i _ => hq i)

private def roundDown (m : ℕ) (a : ℝ) (ha : a ≤ 1) : Fin (m + 1) :=
  ⟨⌊(m : ℝ) * a⌋₊, Nat.lt_succ_of_le (by
    simpa using Nat.floor_mono (mul_le_of_le_one_right (Nat.cast_nonneg m : (0 : ℝ) ≤ m) ha))⟩

private theorem roundDown_one {a : ℝ} {ha : a ≤ 1} (h : a = 1) :
    roundDown m a ha = Fin.last m := by
  apply Fin.ext
  simp [roundDown, h]

private theorem roundDown_bound (m : ℕ) {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) :
    |(m : ℝ) * a - (roundDown m a hb).val| < 1 := by
  have h := Nat.floor_le (mul_nonneg (Nat.cast_nonneg m) ha)
  have h' := Nat.lt_floor_add_one ((m : ℝ) * a)
  rw [abs_lt]
  simp only [roundDown]
  constructor <;> linarith

private theorem raw_cover (hm : 0 < m) (x : unitInterval × cube K) :
    ∃ p : Site K m, 0 < rawWeight p x := by
  obtain ⟨hx, ⟨i, hi⟩, hK⟩ := x.2.property
  let q : Fin n → Fin (m + 1) := fun j => roundDown m (x.2.val j) (hx j).2
  have hqi : q i = Fin.last m := roundDown_one hi
  have hne : (supp q).Nonempty := by
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rwa [hqi]
  have hsub : supp q ⊆ posSet x.2.val := by
    intro j hj
    apply mem_posSet.mpr
    have h := (Finset.mem_filter.mp hj).2
    apply lt_of_le_of_ne (hx j).1
    intro he
    simp [q, roundDown, ← he] at h
  have hqK := (K.isRelLowerSet_faces hK).2 hsub hne
  refine ⟨(⟨q, ⟨i, hqi⟩, hqK⟩, roundDown m x.1.val x.1.property.2), (raw_pos_iff _ _).mpr ?_⟩
  exact ⟨roundDown_bound m x.1.property.1 x.1.property.2,
    fun j => roundDown_bound m (hx j).1 (hx j).2⟩

private theorem total_pos (hm : 0 < m) (x : unitInterval × cube K) :
    0 < ∑ p : Site K m, rawWeight p x := by
  obtain ⟨p, hp⟩ := raw_cover hm x
  exact Finset.sum_pos' (fun _ _ => raw_nonneg _ _) ⟨p, Finset.mem_univ _, hp⟩

/-- Normalized interpolation weights at grid sites. -/
def weight (p : Site K m) (x : unitInterval × cube K) : ℝ :=
  rawWeight p x / ∑ q : Site K m, rawWeight q x

theorem continuous_weight (hm : 0 < m) (p : Site K m) : Continuous (weight p) :=
  (continuous_raw p).div (continuous_finsetSum _ fun q _ => continuous_raw q)
    fun x => (total_pos hm x).ne'

theorem weight_nonneg (p : Site K m) (x : unitInterval × cube K) : 0 ≤ weight p x :=
  div_nonneg (raw_nonneg _ _) (Finset.sum_nonneg fun _ _ => raw_nonneg _ _)

/-- The interpolation weights form a partition of unity for every positive grid size. -/
theorem sum_weight (hm : 0 < m) (x : unitInterval × cube K) :
    ∑ p : Site K m, weight p x = 1 := by
  simp only [weight, ← Finset.sum_div, div_self (total_pos hm x).ne']

theorem exists_weight_pos (hm : 0 < m) (x : unitInterval × cube K) :
    ∃ p : Site K m, 0 < weight p x := by
  obtain ⟨p, hp⟩ := raw_cover hm x
  exact ⟨p, div_pos hp (total_pos hm x)⟩

private theorem raw_pos_of_weight_pos {p : Site K m} {x : unitInterval × cube K}
    (h : 0 < weight p x) : 0 < rawWeight p x := by
  apply lt_of_le_of_ne (raw_nonneg _ _)
  intro hz
  simp [weight, ← hz] at h

/-- The open boxes on which the interpolation weights are positive. -/
theorem weight_pos_iff (hm : 0 < m) (p : Site K m) (x : unitInterval × cube K) :
    0 < weight p x ↔ |(m : ℝ) * x.1.val - p.2.val| < 1 ∧
      ∀ i, |(m : ℝ) * x.2.val i - (p.1.val i).val| < 1 :=
  (div_pos_iff_of_pos_right (total_pos hm x)).trans (raw_pos_iff _ _)

private theorem close_of_dist {a b : ℕ} {t : ℝ} (ha : |t - a| < 1) (hb : |t - b| < 1) :
    close a b := by
  rw [abs_lt] at ha hb
  have hab : (a : ℝ) ≤ b + 2 := by linarith
  have hba : (b : ℝ) ≤ a + 2 := by linarith
  exact ⟨by exact_mod_cast hab, by exact_mod_cast hba⟩

/-- Sites whose interpolation weights are positive at the same point are neighbors. -/
theorem near_of_weight_pos {p q : Site K m} {x : unitInterval × cube K}
    (hp : 0 < weight p x) (hq : 0 < weight q x) :
    near p.1 q.1 ∧ close p.2.val q.2.val := by
  obtain ⟨ht, hr⟩ := (raw_pos_iff _ _).mp (raw_pos_of_weight_pos hp)
  obtain ⟨hu, hs⟩ := (raw_pos_iff _ _).mp (raw_pos_of_weight_pos hq)
  exact ⟨fun i => close_of_dist (hr i) (hs i), close_of_dist ht hu⟩

private theorem zero_of_dist {a : ℕ} (h : |(0 : ℝ) - a| < 1) : a = 0 := by
  have hlt : (a : ℝ) < 1 := by linarith [(abs_lt.mp h).1]
  have : a < 1 := by exact_mod_cast hlt
  omega

/-- Every active spatial node lies in the support of the point being interpolated. -/
theorem supp_subset_of_weight_pos {p : Site K m} {x : unitInterval × cube K}
    (h : 0 < weight p x) : supp p.1.val ⊆ posSet x.2.val := by
  intro i hi
  apply mem_posSet.mpr
  apply lt_of_le_of_ne (x.2.property.1 i).1
  intro he
  have hd := ((raw_pos_iff _ _).mp (raw_pos_of_weight_pos h)).2 i
  rw [← he, mul_zero] at hd
  exact (Finset.mem_filter.mp hi).2.ne' (zero_of_dist hd)

/-- Only the first time layer contributes at the initial endpoint. -/
theorem time_zero_of_weight_pos {p : Site K m} {z : cube K}
    (h : 0 < weight p (0, z)) : p.2 = 0 := by
  have hd := ((raw_pos_iff _ _).mp (raw_pos_of_weight_pos h)).1
  exact Fin.ext (zero_of_dist (by simpa using hd))

/-- Only the last time layer contributes at the terminal endpoint. -/
theorem time_one_of_weight_pos {p : Site K m} {z : cube K}
    (h : 0 < weight p (1, z)) : p.2 = Fin.last m := by
  have hd := ((raw_pos_iff _ _).mp (raw_pos_of_weight_pos h)).1
  have ht : |(m : ℝ) - p.2.val| < 1 := by simpa using hd
  have hb : (m : ℝ) < p.2.val + 1 := by linarith [(abs_lt.mp ht).2]
  have hl : m < p.2.val + 1 := by exact_mod_cast hb
  apply Fin.ext
  rw [Fin.val_last]
  omega

end
end NeuralCodes.Grid
