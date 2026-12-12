module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Topology.Homotopy.Contractible
public import PaperLib.AlgebraicTopology.SimplicialComplex.MetricComplex

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Instances.ZMultiples
import Mathlib.Topology.PartialHomeomorph.Basic

/-!
# Small arcs of a circle: contractible ball intersections and Čech–Rips equivalence

Let `AddCircle p` (`p > 0`) carry its quotient metric, the geodesic metric of the circle of
circumference `p`.

* A nonempty finite intersection of open balls of radius `ρ ≤ p / 4` is contractible: it is an
  open arc, homeomorphic through the covering map `ℝ → AddCircle p` to an interval. This makes
  the covers by such balls good covers.
* For `X ⊆ AddCircle p` and `0 < r` with `3 r < p`, the Vietoris–Rips complex `VR(X; r)` equals
  the ambient Čech complex `Č(X; r / 2)`: a finite set of diameter `< r` lies in an arc of length
  `< r`, whose midpoint is within `r / 2` of all of its points. For `p = 2π` this is Lemma 4.4 of
  arXiv:2309.16648 (H. Adams, F. Frick, S. Majhi, N. McBride).

## Main results

* `TopComb.AddCircle.abs_lt_of_norm_coe_lt`: the circle distance of `0` and `x` agrees with `|x|`
  below a threshold.
* `TopComb.AddCircle.exists_coe_eq_sub`: a lift of `w - z` of absolute value `dist w z`.
* `TopComb.AddCircle.contractibleSpace_iInter_ball`: contractibility of ball intersections.
* `TopComb.AddCircle.vietorisRipsComplex_eq_cechComplex`: `VR(X; r) = Č(X; r / 2)`.
-/

@[expose] public section

open Metric AbstractSimplicialComplex

namespace TopComb.AddCircle

variable {p : ℝ} [hp : Fact (0 < p)]

/-- The circle norm of `x` is at most `|x|`. -/
theorem norm_coe_le_abs (x : ℝ) : ‖(x : AddCircle p)‖ ≤ |x| := by
  rw [AddCircle.norm_eq' p hp.out]
  calc p * |p⁻¹ * x - round (p⁻¹ * x)| ≤ p * |p⁻¹ * x - ((0 : ℤ) : ℝ)| :=
        mul_le_mul_of_nonneg_left (round_le _ _) hp.out.le
    _ = |x| := by
        rw [Int.cast_zero, sub_zero, abs_mul, abs_inv, abs_of_pos hp.out, ← mul_assoc,
          mul_inv_cancel₀ hp.out.ne', one_mul]

/-- If the circle norm of `x` is less than `r` and `|x| + r ≤ p`, then `|x| < r`. -/
theorem abs_lt_of_norm_coe_lt {x r : ℝ} (h : ‖(x : AddCircle p)‖ < r) (hx : |x| + r ≤ p) :
    |x| < r := by
  rw [AddCircle.norm_eq] at h
  set k := round (p⁻¹ * x)
  rcases eq_or_ne k 0 with hk | hk
  · simpa [hk] using h
  · -- For `k ≠ 0`, `|x - k p| ≥ |k| p - |x| ≥ p - |x| ≥ r`.
    exfalso
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hk
    have h1 : |(k : ℝ) * p| - |x| ≤ |x - k * p| := by
      have := abs_sub_abs_le_abs_sub ((k : ℝ) * p) x
      rwa [abs_sub_comm] at this
    have h2 : p ≤ |(k : ℝ) * p| := by
      rw [abs_mul, abs_of_pos hp.out]
      nlinarith [hp.out]
    linarith

omit hp in
/-- Every difference `w - z` of points of the circle has a lift to `ℝ` of absolute value
`dist w z`. -/
theorem exists_coe_eq_sub (w z : AddCircle p) :
    ∃ a : ℝ, (a : AddCircle p) = w - z ∧ |a| = dist w z := by
  obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (w - z)
  refine ⟨b - round (p⁻¹ * b) * p, ?_, ?_⟩
  · rw [AddCircle.coe_sub, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero,
      sub_zero]
    exact hb
  · rw [dist_eq_norm, ← hb]
    exact (AddCircle.norm_eq (p := p)).symm

omit hp in
theorem dist_coe_coe (s t : ℝ) : dist (s : AddCircle p) (t : AddCircle p) =
    ‖((s - t : ℝ) : AddCircle p)‖ := by
  rw [dist_eq_norm, AddCircle.coe_sub]

/-- **Contractible arcs.** A nonempty finite intersection of open balls of radius `ρ ≤ p / 4` in
`AddCircle p` is contractible (arXiv:2309.16648, proof of Theorem 2: the ball covers of the circle
are good covers). -/
theorem contractibleSpace_iInter_ball {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (y : ι → AddCircle p) {ρ : ℝ} (hρ : ρ ≤ p / 4) (hne : (⋂ i ∈ s, ball (y i) ρ).Nonempty) :
    ContractibleSpace ↥(⋂ i ∈ s, ball (y i) ρ) := by
  obtain ⟨z, hz⟩ := hne
  have hz' : ∀ i ∈ s, dist z (y i) < ρ := fun i hi ↦ Set.mem_iInter₂.mp hz i hi
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective z
  set W := ⋂ i ∈ s, ball (y i) ρ
  -- Lifts `b i` of the centres near `c`.
  choose a ha using fun i ↦ exists_coe_eq_sub (y i) (c : AddCircle p)
  set b : ι → ℝ := fun i ↦ c + a i
  have hb : ∀ i, ((b i : ℝ) : AddCircle p) = y i := fun i ↦ by
    simp only [b, AddCircle.coe_add, (ha i).1, add_sub_cancel]
  have hab : ∀ i ∈ s, |a i| < ρ := fun i hi ↦ by
    rw [(ha i).2, dist_comm]; exact hz' i hi
  -- On the arc `(c - p/2, c + p/2)`, membership in a ball is membership in an interval.
  have key : ∀ i ∈ s, ∀ t ∈ Set.Ioo (c - p / 2) (c + p / 2),
      ((t : AddCircle p) ∈ ball (y i) ρ ↔ |t - b i| < ρ) := by
    intro i hi t ht
    rw [mem_ball, ← hb i, dist_coe_coe]
    constructor
    · intro h
      refine abs_lt_of_norm_coe_lt h ?_
      have : |t - b i| ≤ |t - c| + |a i| := by
        have := abs_sub_le t c (b i)
        simpa [b, abs_neg] using this
      have htc : |t - c| < p / 2 := by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
      linarith [hab i hi]
    · exact fun h ↦ (norm_coe_le_abs _).trans_lt h
  let e := AddCircle.openPartialHomeomorphCoe p (c - p / 2)
  set I : Set ℝ := Set.Ioo (c - p / 2) (c - p / 2 + p) ∩ (↑) ⁻¹' W
  have hsrc : I ⊆ e.source := Set.inter_subset_left
  have hpp : c - p / 2 + p = c + p / 2 := by ring
  have himage : e '' I = W := by
    ext w
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ht.2
    · intro hw
      obtain ⟨i₀, hi₀⟩ := hs
      obtain ⟨d, hd, hdist⟩ := exists_coe_eq_sub w (c : AddCircle p)
      have hwd : dist w (c : AddCircle p) < p / 2 := by
        have h1 : dist w (y i₀) < ρ := Set.mem_iInter₂.mp hw i₀ hi₀
        have h2 := hz' i₀ hi₀
        linarith [dist_triangle w (y i₀) (c : AddCircle p), dist_comm (c : AddCircle p) (y i₀)]
      have hdl : |d| < p / 2 := hdist ▸ hwd
      have hwc : ((c + d : ℝ) : AddCircle p) = w := by
        rw [AddCircle.coe_add, hd, add_sub_cancel]
      refine ⟨c + d, ⟨?_, ?_⟩, hwc⟩
      · rw [hpp]
        constructor <;> linarith [abs_lt.mp hdl]
      · simp only [Set.mem_preimage, hwc]
        exact hw
  have hI : I = Set.Ioo (c - p / 2) (c + p / 2) ∩ ⋂ i ∈ s, Set.Ioo (b i - ρ) (b i + ρ) := by
    ext t
    simp only [I, hpp, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter₂]
    constructor
    · rintro ⟨ht, hW⟩
      refine ⟨ht, fun i hi ↦ ?_⟩
      have := (key i hi t ht).mp (Set.mem_iInter₂.mp hW i hi)
      rw [abs_lt] at this
      constructor <;> linarith
    · rintro ⟨ht, hW⟩
      refine ⟨ht, Set.mem_iInter₂.mpr fun i hi ↦ (key i hi t ht).mpr ?_⟩
      rw [abs_lt]
      constructor <;> linarith [(hW i hi).1, (hW i hi).2]
  have hconv : Convex ℝ I := by
    rw [hI]
    exact (convex_Ioo _ _).inter (convex_iInter₂ fun i _ ↦ convex_Ioo _ _)
  have hIne : I.Nonempty := by
    rw [← Set.image_nonempty (f := e), himage]
    exact ⟨_, hz⟩
  have : ContractibleSpace I := hconv.contractibleSpace hIne
  exact (e.homeomorphOfImageSubsetSource hsrc himage).symm.contractibleSpace

/-- **Čech–Rips equivalence on the circle.** For `X ⊆ AddCircle p` and `0 < r` with `3 r < p`,
the Vietoris–Rips complex `VR(X; r)` equals the ambient Čech complex `Č(X; r / 2)`. For `p = 2π`
this is Lemma 4.4 of arXiv:2309.16648. -/
theorem vietorisRipsComplex_eq_cechComplex (X : Set (AddCircle p)) {r : ℝ} (hr : 0 < r)
    (hrp : 3 * r < p) : vietorisRipsComplex X r hr = cechComplex X (r / 2) (half_pos hr) := by
  refine le_antisymm (fun σ hσ ↦ ?_) (fun σ hσ ↦ ?_)
  · obtain ⟨hne, hdist⟩ := mem_vietorisRipsComplex_iff.mp hσ
    obtain ⟨x₀, hx₀⟩ := hne
    -- Lift every point of `σ` to `ℝ` near a lift of `x₀`.
    choose a ha using fun x : X ↦ exists_coe_eq_sub (x : AddCircle p) (x₀ : AddCircle p)
    have hpair : ∀ x ∈ σ, ∀ y ∈ σ, |a x - a y| < r := by
      intro x hx y hy
      have hxy : ‖((a x - a y : ℝ) : AddCircle p)‖ < r := by
        rw [AddCircle.coe_sub, (ha x).1, (ha y).1, sub_sub_sub_cancel_right, ← dist_eq_norm]
        exact hdist x hx y hy
      refine abs_lt_of_norm_coe_lt hxy ?_
      have h1 : |a x| < r := by rw [(ha x).2]; exact hdist x hx x₀ hx₀
      have h2 : |a y| < r := by rw [(ha y).2]; exact hdist y hy x₀ hx₀
      have := abs_sub (a x) (a y)
      linarith
    obtain ⟨xM, hxM, hM⟩ := Finset.exists_max_image σ a ⟨x₀, hx₀⟩
    obtain ⟨xm, hxm, hm⟩ := Finset.exists_min_image σ a ⟨x₀, hx₀⟩
    have hMm : a xM - a xm < r := (abs_lt.mp (hpair xM hxM xm hxm)).2
    -- The midpoint of the arc from `xm` to `xM` is within `r / 2` of every point of `σ`.
    refine mem_cechComplex_iff.mpr ⟨⟨x₀, hx₀⟩,
      (x₀ : AddCircle p) + ((a xM + a xm) / 2 : ℝ), fun x hx ↦ ?_⟩
    have hx' : (x : AddCircle p) = (x₀ : AddCircle p) + (a x : AddCircle p) := by
      rw [(ha x).1, add_sub_cancel]
    rw [hx', dist_add_left, dist_coe_coe]
    refine (norm_coe_le_abs _).trans_lt ?_
    rw [abs_lt]
    constructor <;> linarith [hM x hx, hm x hx]
  · obtain ⟨hne, z, hz⟩ := mem_cechComplex_iff.mp hσ
    refine mem_vietorisRipsComplex_iff.mpr ⟨hne, fun x hx y hy ↦ ?_⟩
    rw [Subtype.dist_eq]
    linarith [hz x hx, hz y hy, dist_triangle (x : AddCircle p) z (y : AddCircle p),
      dist_comm z (x : AddCircle p)]

end TopComb.AddCircle
