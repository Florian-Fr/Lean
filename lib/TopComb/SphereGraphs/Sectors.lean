module

public import TopComb.SphereGraphs.CyclicAngles
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Sectors between consecutive radii of a disc

Let `K` be a subset of the plane that meets an open disc with centre `p` in finitely many radii
`ray p r (θ i)`, possibly together with `p`. The sector of `i` lies between the radius of `i` and
the next radius in the counterclockwise order.

* `TopComb.SphereGraphs.disjoint_sector`: the sector is disjoint from `K`.
* `TopComb.SphereGraphs.ray_subset_closure_sector`, `ray_next_subset_closure_sector`: both radii lie
  in the closure of the sector.
* `TopComb.SphereGraphs.exists_sector_of_mem_closure`: a set that is disjoint from `K` and has a
  point of the radius of `i` in its closure meets the sector of `i` or the sector before it.
-/

@[expose] public section

open Set Real Topology

namespace TopComb.SphereGraphs

/-- The open radius with the angle `θ` of the disc with centre `p` and radius `r`. -/
noncomputable def ray (p : ℂ) (r θ : ℝ) : Set ℂ :=
  (fun s : ℝ => p + s * Complex.exp (θ * Complex.I)) '' Ioo 0 r

/-- The open sector with the angles between `α` and `β` of the disc with centre `p` and radius
`r`. -/
noncomputable def sector (p : ℂ) (r α β : ℝ) : Set ℂ :=
  (fun w : ℂ => p + Complex.exp w) '' {w | w.re < log r ∧ w.im ∈ Ioo α β}

variable {p : ℂ} {r α β : ℝ}

theorem mem_sector (hr : 0 < r) {y : ℂ} : y ∈ sector p r α β ↔
    ∃ s ∈ Ioo 0 r, ∃ φ ∈ Ioo α β, y = p + s * Complex.exp (φ * Complex.I) := by
  constructor
  · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
    refine ⟨exp w.re, ⟨exp_pos _, (lt_log_iff_exp_lt hr).1 h1⟩, w.im, h2, ?_⟩
    rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  · rintro ⟨s, hs, φ, hφ, rfl⟩
    refine ⟨log s + φ * Complex.I, ⟨?_, ?_⟩, ?_⟩
    · simpa using log_lt_log hs.1 hs.2
    · simpa using hφ
    · simp only [Complex.exp_add, ← Complex.ofReal_exp, exp_log hs.1]

theorem isOpen_sector : IsOpen (sector p r α β) := by
  have h : IsOpen {w : ℂ | w.re < log r ∧ w.im ∈ Ioo α β} :=
    (isOpen_lt Complex.continuous_re continuous_const).inter
      (isOpen_Ioo.preimage Complex.continuous_im)
  exact ((Homeomorph.addLeft p).isOpenMap.comp Complex.isOpenMap_exp) _ h

theorem isPreconnected_sector : IsPreconnected (sector p r α β) := by
  have h : Convex ℝ {w : ℂ | w.re < log r ∧ w.im ∈ Ioo α β} :=
    (convex_halfSpace_re_lt _).inter
      ((convex_halfSpace_im_gt α).inter (convex_halfSpace_im_lt β))
  exact h.isPreconnected.image _ (by fun_prop)

theorem sector_nonempty (hr : 0 < r) (h : α < β) : (sector p r α β).Nonempty := by
  obtain ⟨φ, hφ⟩ := exists_between h
  exact ⟨_, (mem_sector hr).2 ⟨r / 2, ⟨by linarith, by linarith⟩, φ, hφ, rfl⟩⟩

theorem ray_subset_closure (hr : 0 < r) (h : α < β) {θ : ℝ} (hθ : θ ∈ Icc α β) :
    ray p r θ ⊆ closure (sector p r α β) := by
  rintro _ ⟨s, hs, rfl⟩
  have h1 : θ ∈ closure (Ioo α β) := by rwa [closure_Ioo h.ne]
  have h2 : Continuous fun φ : ℝ => p + s * Complex.exp (φ * Complex.I) := by fun_prop
  refine closure_mono ?_ (image_closure_subset_closure_image h2 (mem_image_of_mem _ h1))
  rintro _ ⟨φ, hφ, rfl⟩
  exact (mem_sector hr).2 ⟨s, hs, φ, hφ, rfl⟩

/-- Equal points of two radii belong to the same angle up to multiples of `2π`. -/
theorem exists_int_of_eq {s s' φ φ' : ℝ} (hs : 0 < s) (hs' : 0 < s')
    (h : p + s * Complex.exp (φ * Complex.I) = p + s' * Complex.exp (φ' * Complex.I)) :
    s = s' ∧ ∃ k : ℤ, φ = φ' + k * (2 * π) := by
  have h1 := add_left_cancel h
  have h2 : s = s' := by
    have := congrArg norm h1
    simpa [Complex.norm_exp_ofReal_mul_I, abs_of_pos hs, abs_of_pos hs'] using this
  subst h2
  have h3 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hs.ne') h1
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h3
  refine ⟨rfl, k, ?_⟩
  have := congrArg Complex.im hk
  simpa using this

theorem ray_add (θ : ℝ) (k : ℤ) : ray p r (θ + k * (2 * π)) = ray p r θ := by
  have h : Complex.exp ((θ + k * (2 * π) : ℝ) * Complex.I) = Complex.exp (θ * Complex.I) :=
    Complex.exp_eq_exp_iff_exists_int.2 ⟨k, by push_cast; ring⟩
  rw [ray, ray, h]

theorem ray_eq_of_isAngle {ι : Type*} {θ : ι → ℝ} {i : ι} {φ : ℝ} (h : IsAngle θ i φ) :
    ray p r φ = ray p r (θ i) := by
  obtain ⟨k, rfl⟩ := h
  exact ray_add _ _

theorem sector_add (k : ℤ) :
    sector p r (α + k * (2 * π)) (β + k * (2 * π)) = sector p r α β := by
  have h1 : ∀ w : ℂ, Complex.exp (w + k * (2 * π * Complex.I)) = Complex.exp w := fun w =>
    Complex.exp_eq_exp_iff_exists_int.2 ⟨k, rfl⟩
  ext y
  constructor
  · rintro ⟨w, ⟨h2, h3⟩, rfl⟩
    refine ⟨w - k * (2 * π * Complex.I), ⟨by simpa using h2, ?_⟩, ?_⟩
    · have h4 : (w - k * (2 * π * Complex.I)).im = w.im - k * (2 * π) := by simp
      rw [h4]
      exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
    · simp only
      rw [← h1 (w - _), sub_add_cancel]
  · rintro ⟨w, ⟨h2, h3⟩, rfl⟩
    refine ⟨w + k * (2 * π * Complex.I), ⟨by simpa using h2, ?_⟩, by simp only [h1]⟩
    have h4 : (w + k * (2 * π * Complex.I)).im = w.im + k * (2 * π) := by simp
    rw [h4]
    exact ⟨by linarith [h3.1], by linarith [h3.2]⟩

section Star

variable {ι : Type*} [Finite ι] {θ : ι → ℝ} {K : Set ℂ}

/-- The sector between two consecutive radii is disjoint from the set. -/
theorem disjoint_sector (hr : 0 < r)
    (hK : ∀ y ∈ K, dist y p < r → y = p ∨ ∃ i, y ∈ ray p r (θ i)) (i : ι) :
    Disjoint (sector p r (θ i) (nextAngle θ i)) K := by
  rw [disjoint_left]
  intro y hy hyK
  obtain ⟨s, hs, φ, hφ, rfl⟩ := (mem_sector hr).1 hy
  have h1 : dist (p + s * Complex.exp (φ * Complex.I)) p = s := by
    simp [dist_eq_norm, Complex.norm_exp_ofReal_mul_I, abs_of_pos hs.1]
  rcases hK _ hyK (h1.trans_lt hs.2) with h | ⟨j, s', hs', h⟩
  · rw [h, dist_self] at h1
    exact hs.1.ne h1
  · obtain ⟨-, k, hk⟩ := exists_int_of_eq hs.1 hs'.1 h.symm
    exact (nextAngle_le (l := j) ⟨k, hk⟩ hφ.1).not_gt hφ.2

theorem ray_subset_closure_sector (hr : 0 < r) (i : ι) :
    ray p r (θ i) ⊆ closure (sector p r (θ i) (nextAngle θ i)) :=
  ray_subset_closure hr (lt_nextAngle θ i) ⟨le_rfl, (lt_nextAngle θ i).le⟩

theorem ray_next_subset_closure_sector (hr : 0 < r) (i : ι) :
    ray p r (θ (next θ i)) ⊆ closure (sector p r (θ i) (nextAngle θ i)) := by
  rw [← ray_eq_of_isAngle (isAngle_nextAngle θ i)]
  exact ray_subset_closure hr (lt_nextAngle θ i) ⟨(lt_nextAngle θ i).le, le_rfl⟩

/-- A set that is disjoint from the radii and has a point of the radius of `next θ i` in its closure
meets the sector before or the sector after this radius. -/
theorem exists_sector_of_mem_closure (hr : 0 < r) (hK : ∀ i, ray p r (θ i) ⊆ K) {F : Set ℂ}
    (hF : Disjoint F K) (i : ι) {x : ℂ} (hx : x ∈ ray p r (θ (next θ i))) (hxF : x ∈ closure F) :
    (F ∩ sector p r (θ (next θ i)) (nextAngle θ (next θ i))).Nonempty ∨
      (F ∩ sector p r (θ i) (nextAngle θ i)).Nonempty := by
  obtain ⟨k, hk⟩ := isAngle_nextAngle θ i
  set j := next θ i
  have h1 : θ i + (-k : ℤ) * (2 * π) < θ j := by
    have := lt_nextAngle θ i
    push_cast
    linarith
  obtain ⟨s, hs, rfl⟩ := hx
  obtain ⟨y, hy, hyF⟩ := mem_closure_iff.1 hxF
    (sector p r (θ i + (-k : ℤ) * (2 * π)) (nextAngle θ j)) isOpen_sector
    ((mem_sector hr).2 ⟨s, hs, θ j, ⟨h1, lt_nextAngle θ j⟩, rfl⟩)
  obtain ⟨s', hs', φ, hφ, rfl⟩ := (mem_sector hr).1 hy
  rcases lt_trichotomy φ (θ j) with h | rfl | h
  · refine Or.inr ⟨_, hyF, ?_⟩
    rw [← sector_add (-k)]
    refine (mem_sector hr).2 ⟨s', hs', φ, ⟨hφ.1, h.trans_eq ?_⟩, rfl⟩
    rw [hk]
    push_cast
    ring
  · exact absurd (hK j ⟨s', hs', rfl⟩) (disjoint_left.1 hF hyF)
  · exact Or.inl ⟨_, hyF, (mem_sector hr).2 ⟨s', hs', φ, ⟨h, hφ.2⟩, rfl⟩⟩

end Star

end TopComb.SphereGraphs
