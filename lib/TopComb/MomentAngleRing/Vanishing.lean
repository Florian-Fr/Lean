module

public import TopComb.MomentAngleRing.Multigrading
public import TopComb.PolyhedralProducts.MomentAngle

/-!
# Products of classes for intersecting sets of vertices

The cohomology ring of a moment-angle complex `Z_K` is the direct sum of its parts for the sets of
vertices. **If `I` and `J` are not disjoint, then the product of a class of the part for `I` and a
class of the part for `J` is zero** (I. V. Baskakov; V. M. Buchstaber and T. E. Panov). The proof
here uses no cochain model: for a vertex `i ∈ I ∩ J` there are two maps `Z_K → Z_K`, both homotopic
to the identity, that change the coordinate `x i ∈ D²` only. The first map sends the part
`{Im (x i) < 1/2}` of `Z_K` to `{x i = 1}`, and the second one sends `{Im (x i) > -1/2}` to
`{x i = 1}`. So the first class vanishes on the first set and the second class on the second set.
These sets are open and cover `Z_K`.

For the real moment-angle complexes the statement does not hold, since the pair `(D¹, S⁰)` has no
such maps.

## Main statements

* `TopComb.MomentAngleRing.mul_eq_zero_of_isOpen_cover`: the cup product of classes that vanish on
  two open sets that cover the space is zero, for all commutative rings of coefficients.
* `TopComb.MomentAngleRing.mul_eq_zero_of_not_disjoint`: the theorem.

## References

* I. V. Baskakov, *Cohomology of K-powers of spaces and the combinatorics of simplicial divisions*,
  2002.
* V. M. Buchstaber, T. E. Panov, *Toric topology*, arXiv:1210.2368, Chapter 4.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory TauCeti Metric TopComb.PolyhedralProducts

namespace TopComb.MomentAngleRing

/-! ### Cup products and open covers -/

section Cover

variable {R Y : Type} [CommRing R] [TopologicalSpace Y]

open MonoidalCategory in
theorem cohomologyCup_eq_zero_of_isOpen_cover {A B : Set Y} (hA : IsOpen A) (hB : IsOpen B)
    (hAB : A ∪ B = univ) {p q n : ℕ} (h : p + q = n) (y : CohomologyGroup R (TopCat.of Y) p)
    (z : CohomologyGroup R (TopCat.of Y) q)
    (hy : cohomologyMap (TopCat.ofHom (ContinuousMap.subtypeVal A)) p y = 0)
    (hz : cohomologyMap (TopCat.ofHom (ContinuousMap.subtypeVal B)) q z = 0) :
    cohomologyCup h y z = 0 := by
  have lift (U : Set Y) (m : ℕ) (c : CohomologyGroup R (TopCat.of Y) m)
      (hc : cohomologyMap (TopCat.ofHom (ContinuousMap.subtypeVal U)) m c = 0) :
      ∃ u, (TopPair.ofSubset (X := TopCat.of Y) U).singularCohomologyπ (𝟙_ (ModuleCat.{0} R)) R
        (𝟙_ (ModuleCat.{0} R)) m u = c :=
    (ShortComplex.moduleCat_exact_iff _).mp ((TopPair.ofSubset (X := TopCat.of Y)
      U).singularCohomology_exact_space (𝟙_ (ModuleCat.{0} R)) R (𝟙_ (ModuleCat.{0} R)) m) c hc
  obtain ⟨u, hu⟩ := lift A p y hy
  obtain ⟨v, hv⟩ := lift B q z hz
  have hA' : IsOpen ((↑) ⁻¹' A : Set ↥(A ∪ B)) := hA.preimage continuous_subtype_val
  have hB' : IsOpen ((↑) ⁻¹' B : Set ↥(A ∪ B)) := hB.preimage continuous_subtype_val
  have H := TopCat.singularCohomologyπ_singularRelativeCup (X := TopCat.of Y) R
    (λ_ (𝟙_ (ModuleCat.{0} R))).inv (λ_ (𝟙_ (ModuleCat.{0} R))).hom A B hA' hB' p q n h u v
  have hh : ∃ w, (TopPair.ofSubset (X := TopCat.of Y) (A ∪ B)).singularCohomologyπ
      (𝟙_ (ModuleCat.{0} R)) R (𝟙_ (ModuleCat.{0} R)) n w = cohomologyCup h y z :=
    ⟨_, H.trans (congrArg₂ (fun a b => (TopCat.of Y).singularCup R
      (λ_ (𝟙_ (ModuleCat.{0} R))).inv (λ_ (𝟙_ (ModuleCat.{0} R))).hom p q n h a b) hu hv)⟩
  rw [hAB] at hh
  obtain ⟨w, hw⟩ := hh
  rw [← hw]
  exact ConcreteCategory.congr_hom (TopPair.singularCohomologyπ_ofSubset_univ _ _) w

/-- **Cup products and covers by two open sets.** If the open sets `A` and `B` cover the space, `y`
vanishes on `A` and `z` vanishes on `B`, then `y * z = 0` in the cohomology ring. -/
theorem mul_eq_zero_of_isOpen_cover {A B : Set Y} (hA : IsOpen A) (hB : IsOpen B)
    (hAB : A ∪ B = univ) {y z : CohomologyRing R (TopCat.of Y)}
    (hy : ringPull R (ContinuousMap.subtypeVal A) y = 0)
    (hz : ringPull R (ContinuousMap.subtypeVal B) z = 0) : y * z = 0 := by
  classical
  have hy' (n : ℕ) : cohomologyMap (TopCat.ofHom (ContinuousMap.subtypeVal A)) n (y n) = 0 :=
    (cohomologyRingMap_apply (TopCat.ofHom (ContinuousMap.subtypeVal A)) y n).symm.trans
      (congrArg (fun w : CohomologyRing R (TopCat.of A) => w n) hy)
  have hz' (n : ℕ) : cohomologyMap (TopCat.ofHom (ContinuousMap.subtypeVal B)) n (z n) = 0 :=
    (cohomologyRingMap_apply (TopCat.ofHom (ContinuousMap.subtypeVal B)) z n).symm.trans
      (congrArg (fun w : CohomologyRing R (TopCat.of B) => w n) hz)
  rw [← DirectSum.sum_support_of y, ← DirectSum.sum_support_of z, Finset.sum_mul_sum]
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
  refine (cohomologyOf_mul (K := R) (X := TopCat.of Y) rfl (y p) (z q)).trans ?_
  rw [cohomologyCup_eq_zero_of_isOpen_cover hA hB hAB rfl _ _ (hy' p) (hz' q), map_zero]

end Cover

/-! ### Self-maps of the pair of the disk and the circle -/

section Disk

/-- The maps of the plane that preserve the closed unit disk and the unit circle. -/
def IsDiskMap (u : ℂ → ℂ) : Prop := (∀ z, ‖z‖ ≤ 1 → ‖u z‖ ≤ 1) ∧ ∀ z, ‖z‖ = 1 → ‖u z‖ = 1

theorem isDiskMap_id : IsDiskMap id := ⟨fun _ h => h, fun _ h => h⟩

/-- The point `w / (‖w‖ + |1 - ‖z‖|)`. -/
def diskNormalize (z w : ℂ) : ℂ := ((‖w‖ + |1 - ‖z‖|)⁻¹ : ℝ) • w

theorem norm_diskNormalize (z w : ℂ) : ‖diskNormalize z w‖ = ‖w‖ / (‖w‖ + |1 - ‖z‖|) := by
  rw [diskNormalize, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]

theorem norm_diskNormalize_le (z w : ℂ) : ‖diskNormalize z w‖ ≤ 1 := by
  rw [norm_diskNormalize]
  exact div_le_one_of_le₀ (le_add_of_nonneg_right (abs_nonneg _)) (by positivity)

theorem norm_diskNormalize_eq {z w : ℂ} (hz : ‖z‖ = 1) (hw : w ≠ 0) :
    ‖diskNormalize z w‖ = 1 := by
  rw [norm_diskNormalize, hz, sub_self, abs_zero, add_zero, div_self (norm_ne_zero_iff.mpr hw)]

theorem diskNormalize_eq_self {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    diskNormalize z w = w := by
  rw [diskNormalize, hz, hw, sub_self, abs_zero, add_zero, inv_one, one_smul]

theorem continuous_diskNormalize {T : Type*} [TopologicalSpace T] {f g : T → ℂ} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ t, ‖f t‖ = 1 → g t ≠ 0) :
    Continuous fun t => diskNormalize (f t) (g t) := by
  refine Continuous.smul (Continuous.inv₀ (hg.norm.add (continuous_const.sub hf.norm).abs)
    fun t ht => ?_) hg
  replace ht : ‖g t‖ + |1 - ‖f t‖| = 0 := ht
  have h₁ := norm_nonneg (g t)
  have h₂ := abs_nonneg (1 - ‖f t‖)
  have h₃ : |1 - ‖f t‖| = 0 := by linarith
  exact h t (by linarith [abs_eq_zero.mp h₃]) (norm_eq_zero.mp (by linarith))

/-- The relation "homotopic through maps of the pair of the disk and the circle". -/
def DiskHomotopic (u v : C(ℂ, ℂ)) : Prop := u.HomotopicWith v fun w => IsDiskMap w

/-- Maps of the pair of the disk and the circle that agree on the circle are homotopic. -/
theorem diskHomotopic_of_eq {u v : C(ℂ, ℂ)} (hu : IsDiskMap u) (hv : IsDiskMap v)
    (h : ∀ z, ‖z‖ = 1 → u z = v z) : DiskHomotopic u v := by
  refine ⟨⟨⟨⟨fun p => (1 - (p.1 : ℝ)) • u p.2 + (p.1 : ℝ) • v p.2, by fun_prop⟩, fun z => by simp,
    fun z => by simp⟩, fun t => ⟨fun z hz => ?_, fun z hz => ?_⟩⟩⟩
  · have := convex_closedBall (0 : ℂ) 1 (mem_closedBall_zero_iff.mpr (hu.1 z hz))
      (mem_closedBall_zero_iff.mpr (hv.1 z hz)) (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel _ _)
    exact mem_closedBall_zero_iff.mp this
  · change ‖(1 - (t : ℝ)) • u z + (t : ℝ) • v z‖ = 1
    rw [h z hz, ← add_smul, sub_add_cancel, one_smul]
    exact hv.2 z hz

/-- **Two self-maps of the pair of the disk and the circle are homotopic if they have no opposite
values on the circle.** -/
theorem diskHomotopic_of_add_ne_zero {u v : C(ℂ, ℂ)} (hu : IsDiskMap u) (hv : IsDiskMap v)
    (h : ∀ z, ‖z‖ = 1 → u z + v z ≠ 0) : DiskHomotopic u v := by
  have hne (w : C(ℂ, ℂ)) (hw : IsDiskMap w) (z : ℂ) (hz : ‖z‖ = 1) : w z ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hw.2 z hz]; exact one_ne_zero)
  let n (w : C(ℂ, ℂ)) (hw : IsDiskMap w) : C(ℂ, ℂ) :=
    ⟨fun z => diskNormalize z (w z), continuous_diskNormalize continuous_id w.continuous
      (hne w hw)⟩
  have hn (w : C(ℂ, ℂ)) (hw : IsDiskMap w) : DiskHomotopic w (n w hw) :=
    diskHomotopic_of_eq hw ⟨fun z _ => norm_diskNormalize_le _ _,
      fun z hz => norm_diskNormalize_eq hz (hne w hw z hz)⟩
      fun z hz => (diskNormalize_eq_self hz (hw.2 z hz)).symm
  have key (t : unitInterval) (z : ℂ) (hz : ‖z‖ = 1) :
      (1 - (t : ℝ)) • u z + (t : ℝ) • v z ≠ 0 := by
    intro h'
    have h₁ : (1 - (t : ℝ)) • u z = -((t : ℝ) • v z) := eq_neg_of_add_eq_zero_left h'
    have h₂ := congrArg norm h₁
    rw [norm_neg, norm_smul, norm_smul, hu.2 z hz, hv.2 z hz, mul_one, mul_one,
      Real.norm_of_nonneg (sub_nonneg.mpr t.2.2), Real.norm_of_nonneg t.2.1] at h₂
    have h₃ : (t : ℝ) = 1 / 2 := by linarith
    rw [h₃, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← smul_add] at h'
    exact h z hz ((smul_eq_zero.mp h').resolve_left (by norm_num))
  refine (hn u hu).trans (ContinuousMap.HomotopicWith.trans ?_ (hn v hv).symm)
  refine ⟨⟨⟨⟨fun p => diskNormalize p.2 ((1 - (p.1 : ℝ)) • u p.2 + (p.1 : ℝ) • v p.2),
    continuous_diskNormalize continuous_snd (by fun_prop) fun p => key p.1 p.2⟩,
    fun z => by simp [n], fun z => by simp [n]⟩, fun t =>
      ⟨fun z _ => norm_diskNormalize_le _ _, fun z hz => norm_diskNormalize_eq hz (key t z hz)⟩⟩⟩

/-- The map `z ↦ z² + 1 - |z|²` on the upper half plane, continued by the constant `1`. -/
def halfWrap : C(ℂ, ℂ) := ⟨fun z => 1 + 2 * Complex.I * (max z.im 0 : ℝ) * z, by fun_prop⟩

theorem halfWrap_of_nonneg {z : ℂ} (hz : 0 ≤ z.im) :
    halfWrap z = z ^ 2 + (1 - ‖z‖ ^ 2 : ℝ) := by
  change 1 + 2 * Complex.I * (max z.im 0 : ℝ) * z = _
  rw [max_eq_left hz, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  apply Complex.ext <;> simp [pow_two] <;> ring

theorem halfWrap_of_nonpos {z : ℂ} (hz : z.im ≤ 0) : halfWrap z = 1 := by
  change 1 + 2 * Complex.I * (max z.im 0 : ℝ) * z = 1
  rw [max_eq_right hz]
  simp

theorem isDiskMap_halfWrap : IsDiskMap halfWrap := by
  constructor
  · intro z hz
    rcases le_total 0 z.im with h | h
    · rw [halfWrap_of_nonneg h]
      have h₁ : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
      refine (norm_add_le _ _).trans ?_
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    · rw [halfWrap_of_nonpos h, norm_one]
  · intro z hz
    rcases le_total 0 z.im with h | h
    · rw [halfWrap_of_nonneg h, hz]
      simp [hz]
    · rw [halfWrap_of_nonpos h, norm_one]

/-- The map `halfWrap` is homotopic to the identity. -/
theorem diskHomotopic_halfWrap : DiskHomotopic halfWrap (.id ℂ) := by
  let r : C(ℂ, ℂ) := ⟨fun z => Complex.I * z, by fun_prop⟩
  have hr : IsDiskMap r := ⟨fun z hz => by simpa [r] using hz, fun z hz => by simpa [r] using hz⟩
  have h₁ : DiskHomotopic halfWrap r := by
    refine diskHomotopic_of_add_ne_zero isDiskMap_halfWrap hr fun z hz h => ?_
    change halfWrap z + Complex.I * z = 0 at h
    rcases le_total 0 z.im with h' | h'
    · rw [halfWrap_of_nonneg h', hz] at h
      have h₂ : z * (z + Complex.I) = 0 := by
        rw [← h]
        push_cast
        ring
      rcases mul_eq_zero.mp h₂ with h₃ | h₃
      · rw [h₃, norm_zero] at hz
        exact zero_ne_one hz
      · rw [eq_neg_of_add_eq_zero_left h₃] at h'
        norm_num at h'
    · rw [halfWrap_of_nonpos h'] at h
      have h₂ : z = Complex.I := by
        have : Complex.I * (1 + Complex.I * z) = 0 := by rw [h, mul_zero]
        rw [mul_add, ← mul_assoc, Complex.I_mul_I, mul_one, neg_one_mul] at this
        exact (add_neg_eq_zero.mp this).symm
      rw [h₂] at h'
      norm_num at h'
  refine h₁.trans (diskHomotopic_of_add_ne_zero hr isDiskMap_id fun z hz h => ?_)
  change Complex.I * z + z = 0 at h
  have h₂ : (Complex.I + 1) * z = 0 := by rw [add_mul, one_mul, h]
  rcases mul_eq_zero.mp h₂ with h₃ | h₃
  · have := congrArg Complex.im h₃
    norm_num at this
  · rw [h₃, norm_zero] at hz
    exact zero_ne_one hz

/-- A map of the disk that moves the points with imaginary part less than `1/2` to the lower half
plane. -/
def pushDown : C(ℂ, ℂ) := ⟨fun z => diskNormalize z (z - Complex.I / 2),
  continuous_diskNormalize continuous_id (by fun_prop) fun z hz h => by
    rw [sub_eq_zero.mp h] at hz
    norm_num at hz⟩

theorem isDiskMap_pushDown : IsDiskMap pushDown := by
  refine ⟨fun z _ => norm_diskNormalize_le _ _, fun z hz => norm_diskNormalize_eq hz fun h => ?_⟩
  rw [sub_eq_zero.mp h] at hz
  norm_num at hz

theorem im_pushDown_nonpos {z : ℂ} (hz : z.im < 1 / 2) : (pushDown z).im ≤ 0 := by
  change (((‖z - Complex.I / 2‖ + |1 - ‖z‖|)⁻¹ : ℝ) • (z - Complex.I / 2)).im ≤ 0
  rw [Complex.smul_im, smul_eq_mul]
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
  simp only [Complex.sub_im, Complex.div_ofNat_im, Complex.I_im]
  linarith

/-- The map `pushDown` is homotopic to the identity. -/
theorem diskHomotopic_pushDown : DiskHomotopic pushDown (.id ℂ) := by
  refine diskHomotopic_of_add_ne_zero isDiskMap_pushDown isDiskMap_id fun z hz h => ?_
  change ((‖z - Complex.I / 2‖ + |1 - ‖z‖|)⁻¹ : ℝ) • (z - Complex.I / 2) + z = 0 at h
  set r : ℝ := (‖z - Complex.I / 2‖ + |1 - ‖z‖|)⁻¹
  have hr : 0 ≤ r := by positivity
  have h₁ : (1 + r) • z = r • (Complex.I / 2) := by
    rw [add_smul, one_smul, ← sub_eq_zero, ← h, smul_sub]
    ring
  have h₂ := congrArg norm h₁
  rw [norm_smul, norm_smul, hz, Real.norm_of_nonneg hr, Real.norm_of_nonneg (by linarith)] at h₂
  norm_num at h₂
  linarith

end Disk

/-! ### Self-maps of moment-angle complexes -/

section MomentAngle

variable {ι : Type} [DecidableEq ι] (K : PreAbstractSimplicialComplex ι)

/-- The moment-angle complex is closed under replacing coordinates by `1`. -/
theorem resetClosed_momentAngleComplex : ResetClosed (fun _ => 1) (momentAngleComplex K) := by
  intro z hz i
  rw [mem_diskSphereProduct] at hz ⊢
  obtain ⟨h, σ, hσ, h'⟩ := hz
  refine ⟨fun j => ?_, σ, hσ, fun j hj => ?_⟩ <;> rcases eq_or_ne j i with rfl | hne
  · simp
  · rw [Function.update_of_ne hne]; exact h j
  · simp
  · rw [Function.update_of_ne hne]; exact h' j hj

variable {K} in
theorem update_mem_momentAngleComplex {u : ℂ → ℂ} (hu : IsDiskMap u) {z : ι → ℂ}
    (hz : z ∈ momentAngleComplex K) (i : ι) :
    Function.update z i (u (z i)) ∈ momentAngleComplex K := by
  rw [mem_diskSphereProduct] at hz ⊢
  obtain ⟨h, σ, hσ, h'⟩ := hz
  refine ⟨fun j => ?_, σ, hσ, fun j hj => ?_⟩ <;> rcases eq_or_ne j i with rfl | hne
  · rw [Function.update_self]; exact hu.1 _ (h j)
  · rw [Function.update_of_ne hne]; exact h j
  · rw [Function.update_self]; exact hu.2 _ (h' j hj)
  · rw [Function.update_of_ne hne]; exact h' j hj

/-- The self-map of the moment-angle complex that applies a self-map of the pair of the disk and the
circle to one coordinate. -/
def coordinateMap (i : ι) (u : C(ℂ, ℂ)) (hu : IsDiskMap u) :
    C(momentAngleComplex K, momentAngleComplex K) :=
  ⟨fun z => ⟨Function.update z.1 i (u (z.1 i)), update_mem_momentAngleComplex hu z.2 i⟩,
    (continuous_subtype_val.update i (u.continuous.comp
      ((continuous_apply i).comp continuous_subtype_val))).subtype_mk _⟩

@[simp]
theorem coordinateMap_val (i : ι) (u : C(ℂ, ℂ)) (hu : IsDiskMap u) (z : momentAngleComplex K) :
    (coordinateMap K i u hu z).1 = Function.update z.1 i (u (z.1 i)) := rfl

theorem coordinateMap_id (i : ι) : coordinateMap K i (.id ℂ) isDiskMap_id = .id _ :=
  ContinuousMap.ext fun z => Subtype.ext (Function.update_eq_self i z.1)

/-- Homotopic self-maps of the pair of the disk and the circle give homotopic self-maps of the
moment-angle complex. -/
theorem homotopic_coordinateMap (i : ι) {u v : C(ℂ, ℂ)} (hu : IsDiskMap u) (hv : IsDiskMap v)
    (h : DiskHomotopic u v) : (coordinateMap K i u hu).Homotopic (coordinateMap K i v hv) := by
  obtain ⟨H⟩ := h
  refine ⟨⟨⟨fun p => ⟨Function.update p.2.1 i (H (p.1, p.2.1 i)),
    update_mem_momentAngleComplex (u := fun z => H (p.1, z)) (H.prop p.1) p.2.2 i⟩,
      ((continuous_subtype_val.comp continuous_snd).update i (H.continuous.comp
        (continuous_fst.prodMk ((continuous_apply i).comp
          (continuous_subtype_val.comp continuous_snd))))).subtype_mk _⟩, fun z => ?_, fun z => ?_⟩⟩
  · exact Subtype.ext (congrArg (Function.update z.1 i) (H.apply_zero _))
  · exact Subtype.ext (congrArg (Function.update z.1 i) (H.apply_one _))

/-- There is a self-map of the moment-angle complex that is homotopic to the identity and maps the
points with `Im (z i) < 1/2` to points with `z i = 1`. -/
theorem exists_homotopic_id_lower (i : ι) : ∃ f : C(momentAngleComplex K, momentAngleComplex K),
    f.Homotopic (.id _) ∧ ∀ z : momentAngleComplex K, (z.1 i).im < 1 / 2 → (f z).1 i = 1 := by
  refine ⟨(coordinateMap K i halfWrap isDiskMap_halfWrap).comp
    (coordinateMap K i pushDown isDiskMap_pushDown), ?_, fun z hz => ?_⟩
  · have h₁ := homotopic_coordinateMap K i isDiskMap_halfWrap isDiskMap_id diskHomotopic_halfWrap
    have h₂ := homotopic_coordinateMap K i isDiskMap_pushDown isDiskMap_id diskHomotopic_pushDown
    rw [coordinateMap_id] at h₁ h₂
    exact h₁.comp h₂
  · simp only [ContinuousMap.comp_apply, coordinateMap_val, Function.update_self]
    exact halfWrap_of_nonpos (im_pushDown_nonpos hz)

/-- There is a self-map of the moment-angle complex that is homotopic to the identity and maps the
points with `Im (z i) > -1/2` to points with `z i = 1`. -/
theorem exists_homotopic_id_upper (i : ι) : ∃ f : C(momentAngleComplex K, momentAngleComplex K),
    f.Homotopic (.id _) ∧ ∀ z : momentAngleComplex K, -(1 / 2) < (z.1 i).im → (f z).1 i = 1 := by
  obtain ⟨f, hf, h⟩ := exists_homotopic_id_lower K i
  let u : C(ℂ, ℂ) := ⟨starRingEnd ℂ, Complex.continuous_conj⟩
  have hu : IsDiskMap u := ⟨fun z hz => (Complex.norm_conj z).trans_le hz,
    fun z hz => (Complex.norm_conj z).trans hz⟩
  let c := coordinateMap K i u hu
  have hc : c.comp c = .id _ := ContinuousMap.ext fun z => Subtype.ext (by
    simp only [c, ContinuousMap.comp_apply, coordinateMap_val, Function.update_self,
      Function.update_idem]
    exact (congrArg (Function.update z.1 i) (Complex.conj_conj _)).trans
      (Function.update_eq_self i z.1))
  refine ⟨c.comp (f.comp c), ?_, fun z hz => ?_⟩
  · have := ((ContinuousMap.Homotopic.refl c).comp (hf.comp (.refl c)))
    rwa [ContinuousMap.id_comp, hc] at this
  · have h₁ : ((c z).1 i).im < 1 / 2 := by
      simp only [c, coordinateMap_val, Function.update_self]
      change (starRingEnd ℂ (z.1 i)).im < 1 / 2
      rw [Complex.conj_im]
      linarith
    have h₂ := h _ h₁
    simp only [ContinuousMap.comp_apply]
    rw [coordinateMap_val, Function.update_self, h₂]
    exact map_one (starRingEnd ℂ)

variable {K} {R : Type} [CommRing R]

/-- If a map `f` that is homotopic to the identity maps `U` to points with `z i = 1`, then the
classes that vanish on `{z i = 1}` vanish on `U`. -/
theorem ringPull_subtypeVal_eq_zero {i : ι}
    {f : C(momentAngleComplex K, momentAngleComplex K)} (hf : f.Homotopic (.id _))
    {U : Set (momentAngleComplex K)} (hU : ∀ z ∈ U, (f z).1 i = 1)
    {y : CohomologyRing R (TopCat.of (momentAngleComplex K))}
    (hy : ringPull R (resetOn (resetClosed_momentAngleComplex K) {i}) y = 0) :
    ringPull R (ContinuousMap.subtypeVal U) y = 0 := by
  have h₁ : (resetOn (resetClosed_momentAngleComplex K) {i}).comp
      (f.comp (ContinuousMap.subtypeVal U)) = f.comp (ContinuousMap.subtypeVal U) := by
    refine ContinuousMap.ext fun z => Subtype.ext (funext fun j => ?_)
    change Finset.piecewise {i} (fun _ => 1) (f z.1).1 j = (f z.1).1 j
    by_cases h : j = i
    · subst h
      rw [Finset.piecewise_eq_of_mem _ _ _ (Finset.mem_singleton_self _), hU z.1 z.2]
    · exact Finset.piecewise_eq_of_notMem _ _ _ fun h' => h (Finset.mem_singleton.mp h')
  have h₂ : ringPull R f y = y := by rw [ringPull_homotopic R hf, ringPull_id]
  rw [← h₂, ← ringPull_comp, ← h₁, ringPull_comp, hy, map_zero]

/-- **Products of classes for intersecting sets of vertices are zero** (I. V. Baskakov;
V. M. Buchstaber and T. E. Panov). Let `y` and `z` be classes of the parts of the cohomology ring of
the moment-angle complex `Z_K` for sets `I` and `J` of vertices with `I ∩ J ≠ ∅`. Then `y * z = 0`.
The coefficients are any commutative ring. -/
theorem mul_eq_zero_of_not_disjoint {I J : Finset ι} (hIJ : ¬ Disjoint I J)
    {y z : CohomologyRing R (TopCat.of (momentAngleComplex K))}
    (hy : y ∈ cohomologyPart R (resetClosed_momentAngleComplex K) I)
    (hz : z ∈ cohomologyPart R (resetClosed_momentAngleComplex K) J) : y * z = 0 := by
  obtain ⟨i, hI, hJ⟩ := Finset.not_disjoint_iff.mp hIJ
  rw [mem_cohomologyPart] at hy hz
  obtain ⟨f, hf, hf'⟩ := exists_homotopic_id_lower K i
  obtain ⟨g, hg, hg'⟩ := exists_homotopic_id_upper K i
  have hc : Continuous fun z : momentAngleComplex K => (z.1 i).im :=
    Complex.continuous_im.comp ((continuous_apply i).comp continuous_subtype_val)
  refine mul_eq_zero_of_isOpen_cover (A := {z | (z.1 i).im < 1 / 2})
    (B := {z | -(1 / 2) < (z.1 i).im}) (isOpen_Iio.preimage hc) (isOpen_Ioi.preimage hc)
    (eq_univ_of_forall fun z => ?_)
    (ringPull_subtypeVal_eq_zero hf hf' (hy.1 i hI))
    (ringPull_subtypeVal_eq_zero hg hg' (hz.1 i hJ))
  rcases lt_or_ge (z.1 i).im (1 / 2) with h | h
  · exact .inl h
  · exact .inr (lt_of_lt_of_le (by norm_num) h)

end MomentAngle

end TopComb.MomentAngleRing
