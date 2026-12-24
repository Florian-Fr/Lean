module

public import TopComb.Homotopy.CofibrationGluing
public import TopComb.Nerve.FinitePosetCover
public import TauCeti.AlgebraicTopology.Sphere.Contractible
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The circle and a space with four points

The gluing lemma for two open sets needs a condition on the spaces. The example is the map from the
circle to the space with four points that identifies the points of the open upper half circle, and
the points of the open lower half circle. The space with four points is covered by the images of the
complements of `-1` and of `1`. The map restricts to homotopy equivalences between the members of
the two coverings and between their intersections, but every map from the space with four points to
the circle is constant, so the spaces are not homotopy equivalent.

## Main statements

* `TopComb.exists_isOpen_union_isEmpty_homotopyEquiv`.

## References

* M. C. McCord, *Singular homology groups and homotopy groups of finite topological spaces*, Duke
  Math. J. 33 (1966), 465–474.
-/

@[expose] public noncomputable section

open Set Topology Metric unitInterval
open scoped ContinuousMap

namespace TopComb

/-- A continuous map from a connected space to a `T₁` space that takes finitely many values is
constant. -/
theorem apply_eq_apply_of_finite_range {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    [PreconnectedSpace X] [T1Space Z] {g : X → Z} (hg : Continuous g) (hf : (range g).Finite)
    (x x' : X) : g x = g x' := by
  have hc : ∀ s : Set Z, IsClosed (g ⁻¹' (range g ∩ s)) := fun s =>
    (hf.subset inter_subset_left).isClosed.preimage hg
  have ho : IsClopen (g ⁻¹' (range g ∩ {g x'})) := by
    refine ⟨hc _, ?_⟩
    have : g ⁻¹' (range g ∩ {g x'}) = (g ⁻¹' (range g ∩ {g x'}ᶜ))ᶜ := by
      ext y
      simp
    rw [this]
    exact (hc _).isOpen_compl
  have h : x ∈ g ⁻¹' (range g ∩ {g x'}) :=
    ho.eq_univ ⟨x', ⟨x', rfl⟩, rfl⟩ ▸ mem_univ x
  exact h.2

/-- The map from the circle to a set with four points: the upper and the lower half circle and the
points `1` and `-1`. -/
def circleToFour (z : sphere (0 : ℂ) 1) : Fin 4 :=
  if 0 < z.1.im then 0 else if z.1.im < 0 then 1 else if 0 < z.1.re then 2 else 3

theorem circleToFour_eq_zero {z : sphere (0 : ℂ) 1} : circleToFour z = 0 ↔ 0 < z.1.im := by
  unfold circleToFour
  split_ifs <;> simp_all

theorem circleToFour_eq_one {z : sphere (0 : ℂ) 1} : circleToFour z = 1 ↔ z.1.im < 0 := by
  unfold circleToFour
  split_ifs <;> simp_all
  linarith

private theorem sq_add_sq_eq_one (z : sphere (0 : ℂ) 1) : z.1.re ^ 2 + z.1.im ^ 2 = 1 := by
  have h := z.2
  rw [mem_sphere_zero_iff_norm] at h
  have := Complex.sq_norm z.1
  rw [h, Complex.normSq_apply] at this
  linarith

theorem circleToFour_eq_two {z : sphere (0 : ℂ) 1} : circleToFour z = 2 ↔ z.1 = 1 := by
  have h := sq_add_sq_eq_one z
  unfold circleToFour
  constructor
  · split_ifs with h₁ h₂ h₃ <;> intro h₄ <;> simp at h₄
    have h0 : z.1.im = 0 := by linarith
    rw [h0] at h
    refine Complex.ext ?_ h0
    rw [Complex.one_re]
    nlinarith
  · intro h
    simp [h]

theorem circleToFour_eq_three {z : sphere (0 : ℂ) 1} : circleToFour z = 3 ↔ z.1 = -1 := by
  have h := sq_add_sq_eq_one z
  unfold circleToFour
  constructor
  · split_ifs with h₁ h₂ h₃ <;> intro h₄ <;> simp at h₄
    have h0 : z.1.im = 0 := by linarith
    rw [h0] at h
    refine Complex.ext ?_ (by simpa using h0)
    rw [Complex.neg_re, Complex.one_re]
    nlinarith
  · intro h
    simp [h]

/-- The complement of a point of the circle is contractible. -/
theorem contractibleSpace_circle_compl (v : sphere (0 : ℂ) 1) :
    ContractibleSpace ↥({v}ᶜ : Set (sphere (0 : ℂ) 1)) := by
  have hv : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  have h := (stereographic hv).toHomeomorphSourceTarget
  have hs : (stereographic hv).source = {v}ᶜ := stereographic_source hv
  have ht : (stereographic hv).target = univ := stereographic_target hv
  exact ((Homeomorph.setCongr hs.symm).trans
    (h.trans ((Homeomorph.setCongr ht).trans (Homeomorph.Set.univ _)))).contractibleSpace

/-- Every neighbourhood of a real point of the circle contains points of both open half circles. -/
theorem exists_im_pos_im_neg {W : Set (sphere (0 : ℂ) 1)} (hW : IsOpen W) {p : sphere (0 : ℂ) 1}
    (hp : p ∈ W) (hr : p.1.im = 0) : (∃ z ∈ W, 0 < z.1.im) ∧ ∃ z ∈ W, z.1.im < 0 := by
  have hn : ∀ t : ℝ, ‖p.1 * Complex.exp (t * Complex.I)‖ = 1 := fun t => by
    rw [norm_mul, mem_sphere_zero_iff_norm.mp p.2, Complex.norm_exp_ofReal_mul_I, one_mul]
  let c : ℝ → sphere (0 : ℂ) 1 := fun t => ⟨p.1 * Complex.exp (t * Complex.I),
    mem_sphere_zero_iff_norm.mpr (hn t)⟩
  have hc : Continuous c := by fun_prop
  have h0 : c 0 = p := Subtype.ext (by simp [c])
  have him : ∀ t, (c t).1.im = p.1.re * Real.sin t := fun t => by
    simp [c, Complex.mul_im, hr, Complex.exp_ofReal_mul_I_im]
  have hre : p.1.re ^ 2 = 1 := by simpa [hr] using sq_add_sq_eq_one p
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp (hW.preimage hc) 0 (by simpa [h0] using hp)
  let t := min (ε / 2) 1
  have ht : 0 < t := by positivity
  have hs : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi ht ((min_le_right _ _).trans_lt (by linarith [Real.two_le_pi]))
  have htε : t < ε := (min_le_left _ _).trans_lt (by linarith)
  have h₁ : c t ∈ W := hb (by simpa [abs_of_pos ht] using htε)
  have h₂ : c (-t) ∈ W := hb (by simpa [abs_of_pos ht] using htε)
  have him' : (c (-t)).1.im = -(p.1.re * Real.sin t) := by rw [him, Real.sin_neg, mul_neg]
  obtain h | h : p.1.re = 1 ∨ p.1.re = -1 := mul_self_eq_one_iff.mp (by rw [← sq, hre])
  · rw [h, one_mul] at him'
    exact ⟨⟨_, h₁, by rw [him, h]; linarith⟩, _, h₂, by rw [him']; linarith⟩
  · rw [h] at him'
    exact ⟨⟨_, h₂, by rw [him']; linarith⟩, _, h₁, by rw [him, h]; linarith⟩

/-- The segment between two real numbers of the same sign does not contain zero. -/
private theorem segment_ne_zero {t x y : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) (h : 0 < x * y) :
    (1 - t) * x + t * y ≠ 0 := by
  intro h0
  have h₂ : (1 - t) * x ^ 2 + t * (x * y) = 0 := by linear_combination x * h0
  have h₃ : 0 < x ^ 2 := by
    have : x ≠ 0 := left_ne_zero_of_mul h.ne'
    positivity
  obtain rfl | h₄ := h₁.eq_or_lt
  · linarith
  · have := mul_pos (sub_pos.mpr h₄) h₃
    have := mul_nonneg h₀ h.le
    linarith

/-- **An example for the gluing lemma.** There are a finite topological space `Y`, a map `f` from
the circle to `Y`, a covering of the circle by two open sets `A` and `B`, and a covering of `Y` by
two open sets `C` and `D`, such that `f` restricts to homotopy equivalences `A → C`, `B → D`, and
`A ∩ B → C ∩ D`, while the circle and `Y` are not homotopy equivalent. -/
theorem exists_isOpen_union_isEmpty_homotopyEquiv :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (f : C(sphere (0 : ℂ) 1, Y))
      (A B : Set (sphere (0 : ℂ) 1)) (C D : Set Y), Finite Y ∧ IsOpen A ∧ IsOpen B ∧ IsOpen C ∧
        IsOpen D ∧ A ∪ B = univ ∧ C ∪ D = univ ∧ IsHomotopyEquivOn f A C ∧
          IsHomotopyEquivOn f B D ∧ IsHomotopyEquivOn f (A ∩ B) (C ∩ D) ∧
            IsEmpty (sphere (0 : ℂ) 1 ≃ₕ Y) := by
  let X := sphere (0 : ℂ) 1
  let tY : TopologicalSpace (Fin 4) := .coinduced circleToFour inferInstance
  have hcont : Continuous circleToFour := continuous_coinduced_rng
  let f : C(X, Fin 4) := ⟨circleToFour, hcont⟩
  have hop : ∀ T : Set (Fin 4), IsOpen T ↔ IsOpen (circleToFour ⁻¹' T) := fun _ => Iff.rfl
  let p₁ : X := ⟨1, mem_sphere_zero_iff_norm.mpr norm_one⟩
  let p₂ : X := ⟨-1, mem_sphere_zero_iff_norm.mpr ((norm_neg _).trans norm_one)⟩
  let i₁ : X := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
  let i₂ : X := ⟨-Complex.I, mem_sphere_zero_iff_norm.mpr ((norm_neg _).trans Complex.norm_I)⟩
  have hX : PreconnectedSpace X := isPreconnected_iff_preconnectedSpace.mp
    (isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) (0 : ℂ) 1)
  have hA : f ⁻¹' {3}ᶜ = {p₂}ᶜ := by
    ext z
    exact not_congr (circleToFour_eq_three.trans (Subtype.ext_iff (a2 := p₂)).symm)
  have hB : f ⁻¹' {2}ᶜ = {p₁}ᶜ := by
    ext z
    exact not_congr (circleToFour_eq_two.trans (Subtype.ext_iff (a2 := p₁)).symm)
  have hAc := contractibleSpace_circle_compl p₂
  have hBc := contractibleSpace_circle_compl p₁
  -- the two open sets of the space with four points are contractible
  have key : ∀ (T : Set (Fin 4)) (p : X), p.1.im = 0 → f p ∈ T → T ⊆ {0, 1, f p} →
      ContractibleSpace T := fun T p hp hT hs => by
    refine Nerve.contractibleSpace_of_forall_isOpen_eq_univ ⟨f p, hT⟩ ?_
    rintro _ ⟨O, hO, rfl⟩ ha
    obtain ⟨⟨z, hz, hz'⟩, w, hw, hw'⟩ := exists_im_pos_im_neg ((hop O).mp hO) ha hp
    refine eq_univ_of_forall fun y => ?_
    obtain h | h | h := hs y.2
    · exact (congrArg (· ∈ O) (h.trans (circleToFour_eq_zero.mpr hz').symm)).mpr hz
    · exact (congrArg (· ∈ O) (h.trans (circleToFour_eq_one.mpr hw').symm)).mpr hw
    · exact (congrArg (· ∈ O) h).mpr ha
  have h₁ : f p₁ = 2 := circleToFour_eq_two.mpr rfl
  have h₂ : f p₂ = 3 := circleToFour_eq_three.mpr rfl
  have hC : ContractibleSpace ({3}ᶜ : Set (Fin 4)) := key _ p₁ (by simp [p₁]) (by rw [h₁]; decide)
    (by rw [h₁]; intro y; fin_cases y <;> simp)
  have hD : ContractibleSpace ({2}ᶜ : Set (Fin 4)) := key _ p₂ (by simp [p₂]) (by rw [h₂]; decide)
    (by rw [h₂]; intro y; fin_cases y <;> simp)
  have hCo : IsOpen ({3}ᶜ : Set (Fin 4)) := (hop _).mpr (hA ▸ isOpen_compl_singleton)
  have hDo : IsOpen ({2}ᶜ : Set (Fin 4)) := (hop _).mpr (hB ▸ isOpen_compl_singleton)
  refine ⟨Fin 4, tY, f, {p₂}ᶜ, {p₁}ᶜ, {3}ᶜ, {2}ᶜ, inferInstance, isOpen_compl_singleton,
    isOpen_compl_singleton, hCo, hDo, ?_, ?_, ?_, ?_, ?_, ⟨fun e => ?_⟩⟩
  · rw [← compl_inter, singleton_inter_eq_empty.mpr, compl_empty]
    intro h
    have : (-1 : ℂ) = 1 := congrArg Subtype.val h
    norm_num at this
  · ext y
    fin_cases y <;> simp
  · exact isHomotopyEquivOn_of_contractibleSpace f hA.ge
  · exact isHomotopyEquivOn_of_contractibleSpace f hB.ge
  · -- the two open half circles are contracted to `i` and `-i`
    have hI : ∀ z : X, z ∈ ({p₂}ᶜ ∩ {p₁}ᶜ : Set X) ↔ z.1.im ≠ 0 := fun z => by
      have h := sq_add_sq_eq_one z
      constructor
      · rintro ⟨hz₂, hz₁⟩ h0
        rw [h0] at h
        obtain h' | h' : z.1.re = 1 ∨ z.1.re = -1 := mul_self_eq_one_iff.mp (by nlinarith)
        · exact hz₁ (Subtype.ext (Complex.ext (by simpa [p₁] using h') (by simpa [p₁] using h0)))
        · exact hz₂ (Subtype.ext (Complex.ext (by simpa [p₂] using h') (by simpa [p₂] using h0)))
      · exact fun h0 => ⟨fun hz => h0 (by rw [mem_singleton_iff.mp hz]; simp [p₂]),
          fun hz => h0 (by rw [mem_singleton_iff.mp hz]; simp [p₁])⟩
    let E : Set X := {p₂}ᶜ ∩ {p₁}ᶜ
    let F : Set (Fin 4) := {3}ᶜ ∩ {2}ᶜ
    have hF : ∀ y : F, y.1 = 0 ∨ y.1 = 1 := fun y =>
      (by decide : ∀ y : Fin 4, ¬y = 3 → ¬y = 2 → y = 0 ∨ y = 1) y.1 y.2.1 y.2.2
    have h0o : IsOpen ({0} : Set (Fin 4)) := (hop _).mpr (by
      have : circleToFour ⁻¹' {0} = {z | 0 < z.1.im} := by
        ext z
        exact circleToFour_eq_zero
      rw [this]
      exact isOpen_lt continuous_const (Complex.continuous_im.comp continuous_subtype_val))
    have h1o : IsOpen ({1} : Set (Fin 4)) := (hop _).mpr (by
      have : circleToFour ⁻¹' {1} = {z | z.1.im < 0} := by
        ext z
        exact circleToFour_eq_one
      rw [this]
      exact isOpen_lt (Complex.continuous_im.comp continuous_subtype_val) continuous_const)
    have hdisc : DiscreteTopology F := discreteTopology_iff_isOpen_singleton.mpr fun y => by
      have : ({y} : Set F) = Subtype.val ⁻¹' {y.1} := by
        ext y'
        exact Subtype.ext_iff
      rw [this]
      obtain h | h := hF y
      · exact h ▸ h0o.preimage continuous_subtype_val
      · exact h ▸ h1o.preimage continuous_subtype_val
    let a : C(E, F) := ⟨fun z => ⟨f z.1, hA.ge z.2.1, hB.ge z.2.2⟩,
      (hcont.comp continuous_subtype_val).subtype_mk _⟩
    let b : C(F, E) := ⟨fun y => if y.1 = 0 then ⟨i₁, (hI _).mpr (by simp [i₁])⟩ else
      ⟨i₂, (hI _).mpr (by simp [i₂])⟩, continuous_of_discreteTopology⟩
    have hab : a.comp b = .id F := ContinuousMap.ext fun y => Subtype.ext (by
      obtain h | h := hF y
      · refine Eq.trans ?_ h.symm
        have : b y = ⟨i₁, (hI _).mpr (by simp [i₁])⟩ := ite_eq_left h
        change f (b y).1 = 0
        rw [this]
        exact circleToFour_eq_zero.mpr (by simp [i₁])
      · refine Eq.trans ?_ h.symm
        have : b y = ⟨i₂, (hI _).mpr (by simp [i₂])⟩ := ite_eq_right (by rw [h]; decide)
        change f (b y).1 = 1
        rw [this]
        exact circleToFour_eq_one.mpr (by simp [i₂]))
    -- the segment from a point to `i` or `-i` does not meet the real line
    let w : I × E → ℂ := fun q => (1 - q.1.1 : ℝ) * q.2.1.1 + (q.1.1 : ℝ) * (b (a q.2)).1.1
    have hw : Continuous w := by
      have h1 : Continuous fun q : I × E => (b (a q.2)).1.1 := by fun_prop
      have h2 : Continuous fun q : I × E => q.2.1.1 := by fun_prop
      have h3 : Continuous fun q : I × E => q.1.1 := by fun_prop
      exact ((Complex.continuous_ofReal.comp (continuous_const.sub h3)).mul h2).add
        ((Complex.continuous_ofReal.comp h3).mul h1)
    have hwi : ∀ q, (w q).im ≠ 0 := fun q => by
      have h2 := q.1.2.1
      have h3 := q.1.2.2
      have hq := (hI _).mp q.2.2
      have him : (w q).im = (1 - q.1.1) * q.2.1.1.im + q.1.1 * (b (a q.2)).1.1.im := by
        simp [w, Complex.mul_im]
      rw [him]
      obtain h | h := lt_or_gt_of_ne hq
      · have : b (a q.2) = ⟨i₂, (hI _).mpr (by simp [i₂])⟩ :=
          ite_eq_right (by
            change ¬circleToFour q.2.1 = 0
            rw [circleToFour_eq_zero]
            exact h.not_gt)
        rw [this]
        refine segment_ne_zero h2 h3 (mul_pos_of_neg_of_neg h ?_)
        simp [i₂]
      · have : b (a q.2) = ⟨i₁, (hI _).mpr (by simp [i₁])⟩ :=
          ite_eq_left (circleToFour_eq_zero.mpr h)
        rw [this]
        refine segment_ne_zero h2 h3 (mul_pos h ?_)
        simp [i₁]
    have hwn : ∀ q, ‖w q‖ ≠ 0 := fun q h => hwi q (by rw [norm_eq_zero.mp h, Complex.zero_im])
    have hwu : ∀ q, ‖((‖w q‖⁻¹ : ℝ) : ℂ) * w q‖ = 1 := fun q => by
      rw [norm_mul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (hwn q)]
    have hone : ∀ q (z : E), w q = z.1.1 → ((‖w q‖⁻¹ : ℝ) : ℂ) * w q = z.1.1 := fun q z h => by
      rw [h, mem_sphere_zero_iff_norm.mp z.1.2]
      simp
    refine ⟨⟨a, b, ContinuousMap.Homotopic.symm ⟨{
      toFun := fun q => ⟨⟨((‖w q‖⁻¹ : ℝ) : ℂ) * w q, mem_sphere_zero_iff_norm.mpr (hwu q)⟩,
        (hI _).mpr (by
          rw [Complex.im_ofReal_mul]
          exact mul_ne_zero (inv_ne_zero (hwn q)) (hwi q))⟩
      continuous_toFun := (((Complex.continuous_ofReal.comp (hw.norm.inv₀ hwn)).mul
        hw).subtype_mk _).subtype_mk _
      map_zero_left := fun z => Subtype.ext (Subtype.ext (hone (0, z) z (by simp [w])))
      map_one_left := fun z => Subtype.ext (Subtype.ext (hone (1, z) (b (a z)) (by simp [w]))) }⟩,
      hab ▸ .refl _⟩, fun _ => rfl⟩
  · -- every map from the space with four points to the circle is constant
    have hs : Function.Surjective circleToFour := by
      intro y
      fin_cases y
      · exact ⟨i₁, circleToFour_eq_zero.mpr (by simp [i₁])⟩
      · exact ⟨i₂, circleToFour_eq_one.mpr (by simp [i₂])⟩
      · exact ⟨p₁, h₁⟩
      · exact ⟨p₂, h₂⟩
    have hP : PreconnectedSpace (Fin 4) := ⟨by
      rw [← hs.range_eq]
      exact isPreconnected_range hcont⟩
    have hc : e.invFun.comp e.toFun = .const _ (e.invFun 0) := ContinuousMap.ext fun x =>
      apply_eq_apply_of_finite_range e.invFun.continuous (toFinite _) _ _
    have hcontr : ContractibleSpace X := (contractible_iff_id_nullhomotopic _).2
      ⟨e.invFun 0, hc ▸ e.left_inv.symm⟩
    exact TauCeti.not_contractibleSpace_sphere hcontr

end TopComb
