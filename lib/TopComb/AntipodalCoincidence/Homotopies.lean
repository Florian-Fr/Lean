module

public import PaperLib.AlgebraicTopology.Sphere.Degree
public import TopComb.BorsukUlam
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates

@[expose] public section

/-!
# Two homotopies to the identity

* `hemiCollapse n : Sⁿ → Sⁿ` collapses the closed lower hemisphere `{x_n ≤ 0}` to the south pole
  and maps the upper hemisphere `(y, t)`, `t ≥ 0`, to `(2ty, 2t² - 1)`. It never sends a point to
  its antipode, so it is homotopic to the identity (`hemiCollapse_homotopic_id`).
* `vertexPush c v : |K| → |K|`, for a point `c` of the realization of a finite complex and a
  vertex `v` of its support `τ`, adds `λ(p) (e_v - c)` to `p`, where `λ(p) = min_{i ∈ τ} p_i / c_i`.
  It stays in the closed face of `p`, sends `c` to the vertex `v` (`vertexPush_self`) and is
  homotopic to the identity along the straight segments (`vertexPush_homotopic_id`).

Together they deform a map `f : Sⁿ → |K|` to a map that is constant, equal to a vertex, on the
lower hemisphere (in the proof of `exists_not_disjoint_support`).
-/

noncomputable section

open Metric Set Finset

namespace TopComb.AntipodalCoincidence

open Examples

/-! ### The hemisphere collapse -/

/-- The vector `(2 t⁺ y, 2 (t⁺)² - 1)` for `x = (y, t)`, `t⁺ = max t 0`. -/
def hemiVec {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 fun i => if i = Fin.last n then 2 * max (x (Fin.last n)) 0 ^ 2 - 1
    else 2 * max (x (Fin.last n)) 0 * x i

theorem continuous_hemiVec {n : ℕ} : Continuous (hemiVec (n := n)) := by
  unfold hemiVec
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  split_ifs <;> fun_prop

theorem hemiVec_last {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) :
    hemiVec x (Fin.last n) = 2 * max (x (Fin.last n)) 0 ^ 2 - 1 := by
  simp [hemiVec]

theorem hemiVec_castSucc {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) (j : Fin n) :
    hemiVec x j.castSucc = 2 * max (x (Fin.last n)) 0 * x j.castSucc := by
  simp [hemiVec, Fin.castSucc_ne_last]

theorem norm_sq_split {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖x‖ ^ 2 = ∑ j : Fin n, x j.castSucc ^ 2 + x (Fin.last n) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]

theorem norm_hemiVec {n : ℕ} (x : Sphere n) : ‖hemiVec x.1‖ = 1 := by
  have hx : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
  have h1 := norm_sq_split x.1
  rw [hx] at h1
  set t := x.1 (Fin.last n)
  set s := max t 0
  have hst : s ^ 2 * t ^ 2 = s ^ 4 := by
    rcases le_total t 0 with h | h
    · simp [s, max_eq_right h]
    · simp only [s, max_eq_left h]; ring
  have h2 := norm_sq_split (hemiVec x.1)
  simp only [hemiVec_castSucc, hemiVec_last] at h2
  have h3 : ∑ j : Fin n, (2 * s * x.1 j.castSucc) ^ 2 =
      4 * s ^ 2 * ∑ j : Fin n, x.1 j.castSucc ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [h3] at h2
  have h4 : ‖hemiVec x.1‖ ^ 2 = 1 := by
    rw [h2]
    have : ∑ j : Fin n, x.1 j.castSucc ^ 2 = 1 - t ^ 2 := by linarith
    rw [this]
    nlinarith [hst]
  have := norm_nonneg (hemiVec x.1)
  nlinarith

/-- The hemisphere collapse `Sⁿ → Sⁿ`. -/
def hemiCollapse (n : ℕ) : C(Sphere n, Sphere n) where
  toFun x := ⟨hemiVec x.1, mem_sphere_zero_iff_norm.2 (norm_hemiVec x)⟩
  continuous_toFun := (continuous_hemiVec.comp continuous_subtype_val).subtype_mk _

/-- The south pole `-e_n` of `Sⁿ`. -/
def southPole (n : ℕ) : Sphere n :=
  ⟨-EuclideanSpace.single (Fin.last n) 1, by simp⟩

theorem hemiCollapse_of_le {n : ℕ} (x : Sphere n) (hx : x.1 (Fin.last n) ≤ 0) :
    hemiCollapse n x = southPole n := by
  apply Subtype.ext
  change hemiVec x.1 = _
  ext i
  simp only [hemiVec, max_eq_right hx, southPole]
  by_cases hi : i = Fin.last n
  · subst hi; simp
  · simp [hi]

theorem hemiCollapse_ne_neg {n : ℕ} (x : Sphere n) : hemiCollapse n x ≠ -x := by
  intro h
  have hv : hemiVec x.1 = -x.1 := congrArg Subtype.val h
  have hx : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
  have h1 := norm_sq_split x.1
  rw [hx] at h1
  set t := x.1 (Fin.last n)
  set s := max t 0 with hs
  have hs0 : 0 ≤ s := le_max_right _ _
  have hlast : 2 * s ^ 2 - 1 = -t := by
    have := congrFun (congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) => (z : Fin (n + 1) → ℝ))
      hv) (Fin.last n)
    simpa [hemiVec_last] using this
  have hzero : ∀ j : Fin n, x.1 j.castSucc = 0 := by
    intro j
    have := congrFun (congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) => (z : Fin (n + 1) → ℝ))
      hv) j.castSucc
    have h' : 2 * s * x.1 j.castSucc = -x.1 j.castSucc := by simpa [hemiVec_castSucc] using this
    nlinarith
  have hsum : ∑ j : Fin n, x.1 j.castSucc ^ 2 = 0 := by simp [hzero]
  have ht : t ^ 2 = 1 := by linarith
  rcases le_total t 0 with h | h
  · rw [hs, max_eq_right h] at hlast
    nlinarith
  · rw [hs, max_eq_left h] at hlast
    nlinarith

/-- The hemisphere collapse is homotopic to the identity. -/
theorem hemiCollapse_homotopic_id (n : ℕ) :
    (hemiCollapse n).Homotopic (ContinuousMap.id (Sphere n)) :=
  ContinuousMap.homotopic_id_of_forall_ne_neg hemiCollapse_ne_neg

/-! ### Lifting coordinate maps into a finite realization -/

open AbstractSimplicialComplex

variable {ι : Type} [Fintype ι] {K : AbstractSimplicialComplex ι}

/-- A continuous map to coordinate space with values in the realization of a finite complex is a
continuous map to the realization. -/
def liftRealization {Y : Type*} [TopologicalSpace Y] (F : C(Y, ι → ℝ))
    (hF : ∀ y, F y ∈ range (fun x : K.Realization => (x.1 : ι → ℝ))) : C(Y, K.Realization) :=
  (⟨(K.realizationHomeomorphRange (Set.toFinite _)).symm,
    (K.realizationHomeomorphRange (Set.toFinite _)).symm.continuous⟩ : C(_, K.Realization)).comp
    ⟨fun y => ⟨F y, hF y⟩, F.continuous.subtype_mk _⟩

@[simp]
theorem liftRealization_apply_coe {Y : Type*} [TopologicalSpace Y] (F : C(Y, ι → ℝ))
    (hF : ∀ y, F y ∈ range (fun x : K.Realization => (x.1 : ι → ℝ))) (y : Y) :
    ((liftRealization F hF y).1 : ι → ℝ) = F y := by
  simp [liftRealization]

/-- A nonnegative coordinate vector summing to one whose support lies in the support of a point of
the realization is the coordinate vector of a point of the realization. -/
theorem mem_range_of_support_subset {z : ι → ℝ} (p : K.Realization) (hnn : ∀ i, 0 ≤ z i)
    (hsum : ∑ i, z i = 1) (hsupp : ∀ i, z i ≠ 0 → p.1 i ≠ 0) :
    z ∈ range (fun x : K.Realization => (x.1 : ι → ℝ)) := by
  classical
  refine mem_range_realization_coe_iff.2 ⟨hnn, hsum, ?_⟩
  refine (K.isRelLowerSet_faces (support_mem K p)).2 ?_ ?_
  · intro i hi
    rw [Finsupp.mem_support_iff] at hi ⊢
    exact hsupp i (by simpa using hi)
  · by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hne
    have : ∀ i, z i = 0 := fun i => by
      simpa using congrArg (fun g : ι →₀ ℝ => g i) hne
    simp [this] at hsum

/-! ### The vertex push -/

variable [DecidableEq ι] (c : K.Realization) {v : ι} (hv : v ∈ c.1.support)

/-- `λ(p) = min_{i ∈ supp c} p_i / c_i`. -/
def pushWeight (p : K.Realization) : ℝ :=
  (c.1.support).inf' ⟨v, hv⟩ fun i => p.1 i / c.1 i

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_pushWeight : Continuous (pushWeight c hv) := by
  unfold pushWeight
  refine Continuous.finset_inf'_apply _ fun i _ => ?_
  exact ((continuous_apply i).comp (continuous_realization_coe K)).div_const _

omit [Fintype ι] [DecidableEq ι] in
theorem pushWeight_nonneg (p : K.Realization) : 0 ≤ pushWeight c hv p := by
  unfold pushWeight
  refine (Finset.le_inf'_iff _ _).2 fun i _ => div_nonneg (Realization.nonneg K p i)
    (Realization.nonneg K c i)

omit [Fintype ι] [DecidableEq ι] in
theorem pushWeight_mul_le (p : K.Realization) (i : ι) :
    pushWeight c hv p * c.1 i ≤ p.1 i := by
  by_cases hi : i ∈ c.1.support
  · have hci : 0 < c.1 i := Realization.pos_of_mem_support K c hi
    have h := Finset.inf'_le (fun i => p.1 i / c.1 i) hi
    calc pushWeight c hv p * c.1 i ≤ p.1 i / c.1 i * c.1 i :=
          mul_le_mul_of_nonneg_right h hci.le
      _ = p.1 i := div_mul_cancel₀ _ hci.ne'
  · rw [Finsupp.notMem_support_iff.1 hi, mul_zero]
    exact Realization.nonneg K p i

/-- The coordinates of the straight path from `p` to its push, at time `s`. -/
def pushVec (s : ℝ) (p : K.Realization) : ι → ℝ :=
  fun i => p.1 i + s * pushWeight c hv p * ((if i = v then 1 else 0) - c.1 i)

theorem pushVec_mem (s : unitInterval) (p : K.Realization) :
    pushVec c hv s p ∈ range (fun x : K.Realization => (x.1 : ι → ℝ)) := by
  classical
  have hw := pushWeight_nonneg c hv p
  have hs0 : (0 : ℝ) ≤ s := s.2.1
  have hs1 : (s : ℝ) ≤ 1 := s.2.2
  refine mem_range_of_support_subset p (fun i => ?_) ?_ (fun i hi => ?_)
  · have h1 := pushWeight_mul_le c hv p i
    have h2 : (s : ℝ) * pushWeight c hv p ≤ pushWeight c hv p := by nlinarith
    have hci := Realization.nonneg K c i
    simp only [pushVec]
    split_ifs <;> nlinarith [mul_nonneg hs0 hw]
  · have hp := Realization.sum_eq_one K p
    have hc := Realization.sum_eq_one K c
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hp hc
    simp only [pushVec, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, hp, hc]
    ring
  · by_contra hpi
    have hw0 : pushWeight c hv p = 0 := by
      by_contra hne
      have hpos : 0 < pushWeight c hv p := lt_of_le_of_ne hw (Ne.symm hne)
      -- every coordinate of `p` on `supp c` is positive, so `i ∉ supp c ∪ {v}` is impossible
      have hci : c.1 i = 0 := by
        by_contra hci
        have := pushWeight_mul_le c hv p i
        have hcpos : 0 < c.1 i := Realization.pos_of_mem_support K c
          (Finsupp.mem_support_iff.2 hci)
        nlinarith [mul_pos hpos hcpos]
      have hiv : i ≠ v := by
        rintro rfl
        have := pushWeight_mul_le c hv p i
        have hcpos : 0 < c.1 i := Realization.pos_of_mem_support K c hv
        nlinarith [mul_pos hpos hcpos]
      exact hi (by simp [pushVec, hpi, hci, hiv])
    exact hi (by simp [pushVec, hpi, hw0])

omit [Fintype ι] in
theorem continuous_pushVec :
    Continuous fun q : unitInterval × K.Realization => pushVec c hv q.1 q.2 := by
  unfold pushVec
  refine continuous_pi fun i => ?_
  have h1 := (continuous_pushWeight c hv).comp (continuous_snd (X := unitInterval))
  have h2 := ((continuous_apply i).comp (continuous_realization_coe K)).comp
    (continuous_snd (X := unitInterval) (Y := K.Realization))
  have h3 := continuous_subtype_val.comp (continuous_fst (X := unitInterval)
    (Y := K.Realization))
  exact h2.add ((h3.mul h1).mul continuous_const)

/-- The vertex push at time `s`. -/
def pushPath : C(unitInterval × K.Realization, K.Realization) :=
  liftRealization ⟨_, continuous_pushVec c hv⟩ fun q => pushVec_mem c hv q.1 q.2

/-- The vertex push: `p ↦ p + λ(p) (e_v - c)`. -/
def vertexPush : C(K.Realization, K.Realization) :=
  pushPath c hv |>.comp ⟨fun p => (1, p), by fun_prop⟩

theorem vertexPush_coe (p : K.Realization) :
    ((vertexPush c hv p).1 : ι → ℝ) = pushVec c hv 1 p := by
  simp [vertexPush, pushPath]

/-- The vertex push is homotopic to the identity. -/
theorem vertexPush_homotopic_id : (vertexPush c hv).Homotopic (ContinuousMap.id _) := by
  refine ⟨{ toFun := fun q => pushPath c hv (unitInterval.symm q.1, q.2)
            continuous_toFun := by fun_prop
            map_zero_left := fun p => ?_
            map_one_left := fun p => ?_ }⟩
  · apply injective_realization_coe K
    simp [vertexPush, pushPath]
  · apply injective_realization_coe K
    simp only [pushPath, liftRealization_apply_coe, ContinuousMap.coe_mk]
    funext i
    simp [pushVec]

/-- The vertex push sends `c` to the vertex `v`. -/
theorem vertexPush_self : vertexPush c hv c = vertex K v := by
  apply injective_realization_coe K
  change ((vertexPush c hv c).1 : ι → ℝ) = ((vertex K v).1 : ι → ℝ)
  rw [vertexPush_coe]
  have hw : pushWeight c hv c = 1 := by
    unfold pushWeight
    refine le_antisymm (le_trans (Finset.inf'_le _ hv) (le_of_eq (div_self
      (Realization.pos_of_mem_support K c hv).ne'))) ((Finset.le_inf'_iff _ _).2 fun i hi => ?_)
    rw [div_self (Realization.pos_of_mem_support K c hi).ne']
  funext i
  simp only [pushVec, hw, one_mul, vertex_val]
  by_cases hi : i = v
  · subst hi; simp
  · simp [hi]

end TopComb.AntipodalCoincidence
