module

public import ZeroMeanRoots.ConvexCurve
public import TopComb.Circle.TrigPoly

/-!
# The trigonometric moment body

We parametrize the circle by turns. A product of `2d` shifted sines is an affine functional
of the first `d` trigonometric moments. Simple factors give interpolation at `2d + 1` distinct
points. Squared factors give a nonnegative functional vanishing exactly on a prescribed set
of at most `d` points. These two constructions distinguish the quadrature bound of `d + 1`
from the boundary bound of `d` and the uniqueness of the boundary weights.
-/

@[expose] public section

noncomputable section

namespace ZeroMeanRoots

open TopComb.Circle Set Real
open scoped RealInnerProductSpace

variable {d : ℕ}

theorem trigPeriodic (d : ℕ) : Function.Periodic (trigMomentCurve d) 1 := by
  intro t
  simpa using trigMomentCurve_add_nat d 1 t

/-- The trigonometric moment curve on the circle of period one, with cosine then sine at
each successive frequency from `1` to `d`. -/
def trigMoment (d : ℕ) : C(S1, V (2 * d)) where
  toFun := (trigPeriodic d).lift
  continuous_toFun := by
    apply (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).continuous_iff.mpr
    change Continuous (trigMomentCurve d)
    have hc : Continuous (fun t => (trigMomentCurve d t).ofLp) := by
      apply continuous_pi
      intro i
      obtain ⟨j, -, -, h | h⟩ := trigMomentCurve_apply i <;> rw [h] <;> fun_prop
    exact (PiLp.continuous_toLp 2 (fun _ : Fin (2 * d) => ℝ)).comp hc

@[simp] theorem trigMoment_coe (d : ℕ) (t : ℝ) :
    trigMoment d (t : S1) = trigMomentCurve d t :=
  (trigPeriodic d).lift_coe t

private def reprTurn (x : S1) : ℝ := (AddCircle.equivIco (1 : ℝ) 0 x).val

private theorem coe_reprTurn (x : S1) : (reprTurn x : S1) = x :=
  AddCircle.coe_equivIco

private theorem sin_reprTurn_eq_zero (x a : S1) :
    sin (π * reprTurn x - π * reprTurn a) = 0 ↔ x = a := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := sin_eq_zero_iff.mp h
    have hk' : k • (1 : ℝ) = reprTurn x - reprTurn a := by
      rw [zsmul_eq_mul, mul_one]
      exact mul_right_cancel₀ pi_ne_zero (by rw [hk]; ring)
    have he := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨k, hk'⟩
    rwa [AddCircle.coe_sub, coe_reprTurn, coe_reprTurn, sub_eq_zero] at he
  · rintro rfl
    simp

private def sineProduct (s : Finset S1) (u : ℝ) : ℝ :=
  ∏ a ∈ s, sin (u - π * reprTurn a)

private theorem sineProduct_zero (s : Finset S1) (x : S1) :
    sineProduct s (π * reprTurn x) = 0 ↔ x ∈ s := by
  classical
  simp [sineProduct, Finset.prod_eq_zero_iff, sin_reprTurn_eq_zero]

private theorem mul_sineProduct {r : ℕ} {f : ℝ → ℝ}
    (hf : f ∈ Submodule.span ℝ (trigGen r)) (s : Finset S1) :
    (fun u => f u * sineProduct s u) ∈ Submodule.span ℝ (trigGen (r + s.card)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [sineProduct] using hf
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, ← Nat.add_assoc]
    convert mul_sin_sub_mem_span_trigGen ih (π * reprTurn a) using 2 with u
    rw [sineProduct, Finset.prod_insert ha, sineProduct]
    ring

private theorem sineProduct_mem (s : Finset S1) :
    sineProduct s ∈ Submodule.span ℝ (trigGen s.card) := by
  have h0 : (fun _ : ℝ => (1 : ℝ)) ∈ Submodule.span ℝ (trigGen 0) :=
    Submodule.subset_span ⟨0, by simp, by simp, Or.inl (funext fun t => by simp)⟩
  simpa using mul_sineProduct h0 s

private theorem exists_affine_trigMoment {f : ℝ → ℝ}
    (hf : f ∈ Submodule.span ℝ (trigGen (2 * d))) :
    ∃ c : ℝ, ∃ z : V (2 * d), ∀ x : S1,
      f (π * reprTurn x) = c + ⟪z, trigMoment d x⟫ := by
  obtain ⟨c, g, hg, heq⟩ := exists_const_add_of_mem_span_trigGen hf
  obtain ⟨z, hz⟩ := mem_homTrigSpace_iff.mp hg
  refine ⟨c, z, fun x => ?_⟩
  rw [heq, hz, homTrigPoly, ← trigMoment_coe, coe_reprTurn]

/-- A prescribed set of at most `d` points is the zero set of a nonnegative affine
functional on the trigonometric moment curve. -/
theorem trigMoment_exposing (s : Finset S1) (hs : s.card ≤ d) :
    ∃ c : ℝ, ∃ z : V (2 * d), ∀ x : S1, 0 ≤ c + ⟪z, trigMoment d x⟫ ∧
      (c + ⟪z, trigMoment d x⟫ = 0 ↔ x ∈ s) := by
  have h := span_trigGen_mono _ (d - s.card) (mul_sineProduct (sineProduct_mem s) s)
  rw [show s.card + s.card + 2 * (d - s.card) = 2 * d by omega] at h
  obtain ⟨c, z, heq⟩ := exists_affine_trigMoment h
  refine ⟨c, z, fun x => ?_⟩
  rw [← heq]
  exact ⟨mul_self_nonneg _, by simp [mul_eq_zero, sineProduct_zero]⟩

/-- The first pair of coordinates already determines the parameter. -/
theorem trigMoment_injective (hd : 1 ≤ d) : Function.Injective (trigMoment d) := by
  intro x y h
  obtain ⟨c, z, hz⟩ := trigMoment_exposing {y} (by simpa using hd)
  have hx := (hz x).2
  rw [h, (hz y).2, Finset.mem_singleton] at hx
  exact Finset.mem_singleton.mp (hx.mp (by simp))

/-! ### Affine interpolation at distinct parameters -/

private def evalTrig (d : ℕ) (s : Finset S1) : (ℝ × V (2 * d)) →ₗ[ℝ] (s → ℝ) where
  toFun b x := b.1 + ⟪b.2, trigMoment d x⟫
  map_add' := by
    intro a b
    ext x
    simp [inner_add_left]
    ring
  map_smul' := by
    intro r a
    ext x
    simp [real_inner_smul_left, mul_add]

private theorem evalTrig_surjective {s : Finset S1} (hs : s.card = 2 * d + 1) :
    Function.Surjective (evalTrig d s) := by
  classical
  intro f
  have hsep (i : s) : ∃ b, ∀ j : s, evalTrig d s b j = if i = j then f i else 0 := by
    have hp := sineProduct_mem (s.erase i.val)
    rw [Finset.card_erase_of_mem i.property, hs, Nat.add_sub_cancel] at hp
    obtain ⟨c, z, hcz⟩ := exists_affine_trigMoment hp
    let q := fun j : s => sineProduct (s.erase i.val) (π * reprTurn j.val)
    have hi : q i ≠ 0 := by simp [q, sineProduct_zero]
    refine ⟨(f i / q i) • (c, z), fun j => ?_⟩
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    change f i / q i * (c + ⟪z, trigMoment d j⟫) = _
    rw [← hcz]
    by_cases hij : i = j
    · subst j
      exact (div_mul_cancel₀ (f i) hi).trans (ite_eq_left rfl).symm
    · have hji : j.val ≠ i.val := fun he => hij (Subtype.ext he.symm)
      rw [(sineProduct_zero _ _).mpr (Finset.mem_erase.mpr ⟨hji, j.property⟩)]
      simp [hij]
  choose b hb using hsep
  refine ⟨∑ i, b i, ?_⟩
  ext j
  simp [map_sum, Finset.sum_apply, hb]

private theorem no_level_set {s : Finset S1} (hs : s.card = 2 * d + 1)
    {a : V (2 * d)} (ha : a ≠ 0) {b : ℝ}
    (h : ∀ x ∈ s, ⟪a, trigMoment d x⟫ = b) : False := by
  have dim : Module.finrank ℝ (ℝ × V (2 * d)) = Module.finrank ℝ (s → ℝ) := by
    rw [Module.finrank_prod, Module.finrank_pi, finrank_euclideanSpace_fin]
    simp [hs, Nat.add_comm]
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr
    (evalTrig_surjective hs)
  have hz : evalTrig d s (-b, a) = 0 := by
    ext x
    exact (congrArg (-b + ·) (h x x.property)).trans (neg_add_cancel _)
  rw [← map_zero (evalTrig d s)] at hz
  exact ha (congrArg Prod.snd (hi hz))

/-- No affine hyperplane meets the trigonometric moment curve in more than `2d`
parameters. Indeed, affine functional values on `2d + 1` parameters can be prescribed
arbitrarily by interpolation. -/
theorem trigMoment_isConvexCurve (d : ℕ) : IsConvexCurve (2 * d) (trigMoment d) := by
  intro a ha b
  let Z := {x : S1 | ⟪a, trigMoment d x⟫ = b}
  constructor
  · by_contra hinf
    obtain ⟨s, hsub, hs⟩ := Set.Infinite.exists_subset_card_eq (s := Z) hinf (2 * d + 1)
    exact no_level_set hs ha (b := b) fun _ hx => hsub hx
  · by_contra! hcard
    obtain ⟨t, hsub, hfin, ht⟩ := Set.exists_subset_ncard_eq (s := Z)
      (show 2 * d + 1 ≤ Z.ncard from hcard)
    rw [Set.ncard_eq_toFinset_card _ hfin] at ht
    exact no_level_set ht ha (b := b) fun _ hx => hsub (hfin.mem_toFinset.mp hx)

/-! ### Atomic representation -/

/-- The compact convex body of trigonometric moments. -/
def trigMomentBody (d : ℕ) : Set (V (2 * d)) :=
  convexHull ℝ (range (trigMoment d))

/-- A positive atomic probability with moment vector `y`. A finitely supported function
merges repeated atoms and omits zero weights from its support. -/
structure RepresentsTrigMoments (w : S1 →₀ ℝ) (y : V (2 * d)) : Prop where
  nonneg : ∀ x, 0 ≤ w x
  mass : ∑ x ∈ w.support, w x = 1
  moment : ∑ x ∈ w.support, w x • trigMoment d x = y

variable {y : V (2 * d)} {w v : S1 →₀ ℝ}

theorem RepresentsTrigMoments.pos (hw : RepresentsTrigMoments w y)
    {x : S1} (hx : x ∈ w.support) : 0 < w x :=
  lt_of_le_of_ne (hw.nonneg x) (Finsupp.mem_support_iff.mp hx).symm

theorem RepresentsTrigMoments.mem_body (hw : RepresentsTrigMoments w y) :
    y ∈ trigMomentBody d := by
  rw [← hw.moment, ← Finset.centerMass_eq_of_sum_1 _ _ hw.mass]
  exact Finset.centerMass_mem_convexHull _ (fun i _ => hw.nonneg i)
    (hw.mass.symm ▸ zero_lt_one) (fun i _ => mem_range_self i)

/-- Affine functionals of a moment vector equal the corresponding weighted averages. -/
theorem RepresentsTrigMoments.average (hw : RepresentsTrigMoments w y)
    (c : ℝ) (z : V (2 * d)) :
    ∑ x ∈ w.support, w x * (c + ⟪z, trigMoment d x⟫) = c + ⟪z, y⟫ := by
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw.mass, one_mul,
    ← hw.moment, inner_sum, inner_smul_right]

private theorem atomic_of_mem_convexHull (hd : 1 ≤ d) {s : Finset S1}
    (hy : y ∈ convexHull ℝ (trigMoment d '' (s : Set S1))) :
    ∃ w : S1 →₀ ℝ, RepresentsTrigMoments w y ∧ w.support ⊆ s := by
  classical
  rw [← Finset.coe_image] at hy
  obtain ⟨f, hf, hmass, hmom⟩ := Finset.mem_convexHull'.mp hy
  rw [Finset.sum_image (trigMoment_injective hd).injOn] at hmass hmom
  let w := Finsupp.onFinset s (fun x => if x ∈ s then f (trigMoment d x) else 0)
    (by intro x h; by_contra hx; simp [hx] at h)
  have hsub : w.support ⊆ s := Finsupp.support_onFinset_subset
  have heq (x : S1) (hx : x ∈ s) : w x = f (trigMoment d x) := ite_eq_left hx
  have hz (x : S1) (_ : x ∈ s) (hx : x ∉ w.support) : w x = 0 :=
    Finsupp.notMem_support_iff.mp hx
  refine ⟨w, ⟨?_, ?_, ?_⟩, hsub⟩
  · intro x
    by_cases hx : x ∈ s
    · rw [heq x hx]
      exact hf _ (Finset.mem_image_of_mem _ hx)
    · exact le_of_eq (ite_eq_right hx).symm
  · rw [Finset.sum_subset hsub hz]
    exact (Finset.sum_congr rfl heq).trans hmass
  · rw [Finset.sum_subset hsub (fun x hx h => by rw [hz x hx h, zero_smul])]
    exact (Finset.sum_congr rfl (fun i hi => by rw [heq i hi])).trans hmom

/-- Every point of the moment body is the barycenter of at most `d + 1` atoms. -/
theorem trig_quadrature (hd : 1 ≤ d) (hy : y ∈ trigMomentBody d) :
    ∃ w : S1 →₀ ℝ, RepresentsTrigMoments w y ∧ w.support.card ≤ d + 1 := by
  classical
  obtain ⟨x, hx⟩ := theorem_2_8 (trigMoment d)
    ((trigMoment_isConvexCurve d).mono (Nat.le_succ _)) hy
  rw [range_comp, ← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image] at hx
  obtain ⟨w, hw, hsub⟩ := atomic_of_mem_convexHull hd hx
  exact ⟨w, hw, (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans (by simp))⟩

/-- **Carathéodory (1911).** Every boundary point is represented by at most
`d` atoms of positive mass. -/
theorem boundary_support (hd : 1 ≤ d) (hy : y ∈ frontier (trigMomentBody d)) :
    ∃ w : S1 →₀ ℝ, RepresentsTrigMoments w y ∧ w.support.card ≤ d := by
  have hclosed : IsClosed (trigMomentBody d) :=
    (isCompact_convexHull_V (isCompact_range (trigMoment d).continuous)).isClosed
  have hy' : y ∈ trigMomentBody d := hclosed.closure_eq ▸ hy.1
  obtain ⟨s, hs, hys⟩ := exists_finset_of_not_mem_interior
    ((trigMoment_isConvexCurve d).mono (Nat.le_succ _)) hy' hy.2
  obtain ⟨w, hw, hsub⟩ := atomic_of_mem_convexHull hd hys
  exact ⟨w, hw, (Finset.card_le_card hsub).trans hs⟩

/-! ### Uniqueness and the converse boundary criterion -/

private theorem average_zero_on_support (hw : RepresentsTrigMoments w y)
    {c : ℝ} {z : V (2 * d)} (h : ∀ x ∈ w.support, c + ⟪z, trigMoment d x⟫ = 0) :
    c + ⟪z, y⟫ = 0 := by
  rw [← hw.average]
  exact Finset.sum_eq_zero fun x hx => by rw [h x hx, mul_zero]

/-- If one representation has at most `d` atoms, every other representation is
concentrated on those same parameters. -/
theorem RepresentsTrigMoments.support_subset (hw : RepresentsTrigMoments w y)
    (hs : w.support.card ≤ d) (hv : RepresentsTrigMoments v y) :
    v.support ⊆ w.support := by
  obtain ⟨c, z, h⟩ := trigMoment_exposing w.support hs
  have hy : c + ⟪z, y⟫ = 0 := average_zero_on_support hw fun x hx => (h x).2.mpr hx
  have hsum := (hv.average c z).trans hy
  intro x hx
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
    mul_nonneg (hv.nonneg a) (h a).1).mp hsum x hx
  exact (h x).2.mp ((mul_eq_zero.mp hzero).resolve_left (hv.pos hx).ne')

/-- **Carathéodory (1911).** If an atomic probability has at most `d` support
points, its first `d` trigonometric moments determine it uniquely among all atomic
probabilities, without any bound on the support of the second representation. -/
theorem boundary_unique (hw : RepresentsTrigMoments w y) (hs : w.support.card ≤ d)
    (hv : RepresentsTrigMoments v y) : w = v := by
  classical
  have hsub := hw.support_subset hs hv
  ext x
  by_cases hx : x ∈ w.support
  · obtain ⟨c, z, h⟩ := trigMoment_exposing (w.support.erase x)
      ((Finset.card_le_card (Finset.erase_subset _ _)).trans hs)
    have hi {u : S1 →₀ ℝ} (hu : RepresentsTrigMoments u y) (huw : u.support ⊆ w.support) :
        c + ⟪z, y⟫ = u x * (c + ⟪z, trigMoment d x⟫) := by
      rw [← hu.average]
      refine Finset.sum_eq_single x (fun b hb hbx => ?_) (fun hxu => ?_)
      · rw [(h b).2.mpr (Finset.mem_erase.mpr ⟨hbx, huw hb⟩), mul_zero]
      · rw [Finsupp.notMem_support_iff.mp hxu, zero_mul]
    exact mul_right_cancel₀ (by simp [(h x).2])
      ((hi hw (Finset.Subset.refl _)).symm.trans (hi hv hsub))
  · rw [Finsupp.notMem_support_iff.mp hx, Finsupp.notMem_support_iff.mp (mt (@hsub x) hx)]

open Filter Topology in
/-- **Carathéodory (1911).** Every probability carried by at most `d` points
of the curve has its moment vector on the frontier. -/
theorem boundary_of_small_support (hw : RepresentsTrigMoments w y) (hs : w.support.card ≤ d) :
    y ∈ frontier (trigMomentBody d) := by
  obtain ⟨c, z, h⟩ := trigMoment_exposing w.support hs
  have hy : c + ⟪z, y⟫ = 0 := average_zero_on_support hw fun x hx => (h x).2.mpr hx
  have hbody : ∀ u ∈ trigMomentBody d, 0 ≤ c + ⟪z, u⟫ := by
    intro u hu
    obtain ⟨ι, _, p, x, hp, hmass, hx, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hu
    have havg : ∑ i, p i * (c + ⟪z, x i⟫) = c + ⟪z, ∑ i, p i • x i⟫ := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hmass, one_mul,
        inner_sum, inner_smul_right]
    rw [← havg]
    apply Finset.sum_nonneg
    intro i _
    obtain ⟨t, ht⟩ := hx i
    rw [← ht]
    exact mul_nonneg (hp i) (h t).1
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset w.support
  have hpos := lt_of_le_of_ne (h a).1 (Ne.symm (mt (h a).2.mp ha))
  refine ⟨subset_closure hw.mem_body, fun hi => ?_⟩
  let f := fun t : ℝ => y + t • (y - trigMoment d a)
  have hc : Continuous f := by unfold f; fun_prop
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ∈ trigMomentBody d :=
    hc.continuousWithinAt (x := 0) (s := Ioi 0) (by simpa [f] using mem_interior_iff_mem_nhds.mp hi)
  obtain ⟨t, ht, hp⟩ := (hev.and self_mem_nhdsWithin).exists
  have hle := hbody _ ht
  simp only [f, inner_add_right, inner_smul_right, inner_sub_right] at hle
  change 0 < t at hp
  nlinarith [mul_pos hp hpos]

/-- The boundary of the trigonometric moment body consists precisely of points
representable by at most `d` atoms. -/
theorem mem_frontier_trigMomentBody_iff (hd : 1 ≤ d) :
    y ∈ frontier (trigMomentBody d) ↔
      ∃ w : S1 →₀ ℝ, RepresentsTrigMoments w y ∧ w.support.card ≤ d :=
  ⟨boundary_support hd, fun ⟨_, hw, hs⟩ => boundary_of_small_support hw hs⟩

/-- Each boundary point has exactly one finitely supported probability representation.
Its support has at most `d` points. -/
theorem boundary_exists_unique (hd : 1 ≤ d) (hy : y ∈ frontier (trigMomentBody d)) :
    ∃ w : S1 →₀ ℝ, RepresentsTrigMoments w y ∧ w.support.card ≤ d ∧
      ∀ v : S1 →₀ ℝ, RepresentsTrigMoments v y → v = w := by
  obtain ⟨w, hw, hs⟩ := boundary_support hd hy
  exact ⟨w, hw, hs, fun _ hv => (boundary_unique hw hs hv).symm⟩

end ZeroMeanRoots
