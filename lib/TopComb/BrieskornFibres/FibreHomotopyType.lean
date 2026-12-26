module

public import TopComb.BrieskornFibres.CollaredInterior
public import TopComb.BrieskornFibres.HalfPlanePart
public import TopComb.BrieskornFibres.Scaling
public import TopComb.CircleBoundaryIndex.EquivariantRetraction

@[expose] public section

/-!
# The homotopy type of the Brieskorn fibre

Let `f(u) = ∑ uᵢ^{aᵢ}`. The compact fibre `V` is homotopy equivalent to the open set
`U(f) = {u | Re f(u) > 0}` (`TopComb.BrieskornFibres.nonempty_fibreEquivRePos`): the fibre is
homotopy equivalent to its interior `{x ∈ V | f(x) > 0}`, and `u ∈ U(f)` corresponds to the point
`(f(u)^{-1/aᵢ} uᵢ)` with the value `1`, which has a multiple in the interior.

For exponents of which all but two are `2`, the fibre is `(|ι| - 2)`-connected
(`TopComb.BrieskornFibres.isConnBelow_fibre`).
-/

noncomputable section

open Set Function Topology ContinuousMap TauCeti TopComb.Whitney TopologicalSpace

open scoped unitInterval ContDiff Manifold

namespace TopComb.BrieskornFibres

open Brieskorn

variable {ι : Type} [Fintype ι] {a : ι → ℕ} [ha : ∀ i, NeZero (a i)]

/-! ### Division by a complex number of positive real part -/

variable (a) in
/-- **The point** `(w^{-1/aᵢ} uᵢ)`, where `f` has the value `f(u)/w`. -/
def divide (w : ℂ) (u : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun i => (w⁻¹) ^ ((a i : ℂ)⁻¹) * u i

theorem poly_divide (w : ℂ) (u : EuclideanSpace ℂ ι) :
    poly a (divide a w u) = w⁻¹ * poly a u := by
  rw [poly, poly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((w⁻¹) ^ ((a i : ℂ)⁻¹) * u i) ^ a i = _
  rw [mul_pow, Complex.cpow_nat_inv_pow _ (NeZero.ne _)]

omit [Fintype ι] ha in
theorem divide_one (u : EuclideanSpace ℂ ι) : divide a 1 u = u := by
  ext i
  change ((1 : ℂ)⁻¹) ^ ((a i : ℂ)⁻¹) * u i = u i
  rw [inv_one, Complex.one_cpow, one_mul]

theorem divide_ofReal {c : ℝ} (hc : 0 < c) (u : EuclideanSpace ℂ ι) :
    divide a (c : ℂ) u = (cone a).scale c⁻¹ u := by
  ext i
  change ((c : ℂ)⁻¹) ^ ((a i : ℂ)⁻¹) * u i = ((c⁻¹ ^ ((a i : ℝ)⁻¹) : ℝ) : ℂ) * u i
  rw [Complex.ofReal_cpow (inv_nonneg.2 hc.le)]
  push_cast
  rfl

theorem inv_re_pos {w : ℂ} (hw : 0 < w.re) : 0 < (w⁻¹).re := by
  rw [Complex.inv_re]
  exact div_pos hw (Complex.normSq_pos.2 fun h => by simp [h] at hw)

omit [Fintype ι] ha in
theorem continuous_divide {T : Type*} [TopologicalSpace T] {w : T → ℂ} (hw : Continuous w)
    (h : ∀ t, 0 < (w t).re) {u : T → EuclideanSpace ℂ ι} (hu : Continuous u) :
    Continuous fun t => divide a (w t) (u t) := by
  have h₁ : Continuous fun t => (w t)⁻¹ := hw.inv₀ fun t h' => by
    have := h t
    simp [h'] at this
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  exact (h₁.cpow continuous_const fun t => Or.inl (inv_re_pos (h t))).mul
    ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp hu)

/-- The real part of `z/((1 - t) + t z)` is positive for `Re z > 0`. -/
theorem quotient_re_pos {z : ℂ} (hz : 0 < z.re) (t : I) :
    0 < (1 - (t : ℝ) + t * z.re) ∧ 0 < (((1 - (t : ℝ) : ℝ) + (t : ℝ) * z : ℂ)⁻¹ * z).re := by
  have h₁ : 0 < (1 - (t : ℝ) + t * z.re) := by
    rcases t.2.1.eq_or_lt with h | h
    · rw [← h]
      simp
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 t.2.2) (mul_pos h hz)
  refine ⟨h₁, ?_⟩
  set w : ℂ := ((1 - (t : ℝ) : ℝ) + (t : ℝ) * z : ℂ)
  have hwr : w.re = 1 - (t : ℝ) + t * z.re := by
    simp only [w, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]
  have hwi : w.im = t * z.im := by
    simp only [w, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, zero_add]
  have hw : 0 < Complex.normSq w := Complex.normSq_pos.2 fun h => by
    rw [h, Complex.zero_re] at hwr
    exact h₁.ne hwr
  rw [Complex.mul_re, Complex.inv_re, Complex.inv_im, hwr, hwi]
  have e : (1 - (t : ℝ) + t * z.re) / Complex.normSq w * z.re -
      -(t * z.im) / Complex.normSq w * z.im =
        ((1 - (t : ℝ)) * z.re + t * (z.re ^ 2 + z.im ^ 2)) / Complex.normSq w := by
    field_simp
    ring
  rw [e]
  refine div_pos ?_ hw
  have h₂ : 0 < z.re ^ 2 + z.im ^ 2 := add_pos_of_pos_of_nonneg (pow_pos hz 2) (sq_nonneg _)
  rcases t.2.1.eq_or_lt with h | h
  · rw [← h]
    simpa using hz
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 t.2.2) hz.le) (mul_pos h h₂)

/-! ### The interior of the fibre -/

variable (a) in
/-- The points of the fibre with `f(x) > 0`. -/
def posFibre : Set (Fibre a) := {x | 0 < (poly a x.val).re}

/-- The multiple in the fibre of the point `(f(u)^{-1/aᵢ} uᵢ)`. -/
def retractPoint (u : ↥(cone a).rePos) : ↥(cone a).posSet :=
  ⟨divide a (poly a u.1) u.1, by
    have h : poly a (divide a (poly a u.1) u.1) = 1 := by
      rw [poly_divide, inv_mul_cancel₀]
      intro h
      have := u.2
      change 0 < (poly a u.1).re at this
      rw [h] at this
      exact lt_irrefl _ this
    refine ⟨fun h' => ?_, ?_, ?_⟩
    · have h₁ : (cone a).f (cone a).o = 0 := (cone a).f_o
      rw [← h'] at h₁
      exact one_ne_zero (h.symm.trans h₁)
    · exact (congrArg Complex.im h).trans Complex.one_im
    · exact zero_le_one.trans_eq (congrArg Complex.re h).symm⟩

theorem poly_retractPoint (u : ↥(cone a).rePos) : poly a (retractPoint u).1 = 1 := by
  change poly a (divide a (poly a u.1) u.1) = 1
  rw [poly_divide, inv_mul_cancel₀]
  intro h
  have := u.2
  change 0 < (poly a u.1).re at this
  rw [h] at this
  exact lt_irrefl _ this

theorem continuous_retractPoint : Continuous (retractPoint (a := a)) :=
  (continuous_divide (continuous_poly.comp continuous_subtype_val) (fun u => u.2)
    continuous_subtype_val).subtype_mk _

/-- The inclusion of the interior of the fibre in `U(f)`. -/
def posFibreIncl : C(↥(posFibre a), ↥(cone a).rePos) :=
  ⟨fun x => ⟨x.1.val, x.2⟩, (Fibre.continuous_val.comp continuous_subtype_val).subtype_mk _⟩

theorem toFibre_retractPoint_mem (u : ↥(cone a).rePos) :
    toFibre (retractPoint u) ∈ posFibre a := by
  change 0 < (poly a ((cone a).scale _ _)).re
  rw [poly_scale (time_spec (retractPoint u).2).1.le, poly_retractPoint, mul_one,
    Complex.ofReal_re]
  exact (time_spec (retractPoint u).2).1

/-- The retraction of `U(f)` to the interior of the fibre. -/
def rePosRetract : C(↥(cone a).rePos, ↥(posFibre a)) :=
  ⟨fun u => ⟨toFibre (retractPoint u), toFibre_retractPoint_mem u⟩,
    (toFibre.continuous.comp continuous_retractPoint).subtype_mk _⟩

/-- **The interior of the fibre is homotopy equivalent to** `U(f)`. -/
def posFibreEquiv : ↥(posFibre a) ≃ₕ ↥(cone a).rePos where
  toFun := posFibreIncl
  invFun := rePosRetract
  left_inv := by
    have h : ∀ x : ↥(posFibre a), toFibre (retractPoint ⟨x.1.val, x.2⟩) = x.1 := by
      intro x
      have h₁ : poly a x.1.val = (((poly a x.1.val).re : ℝ) : ℂ) :=
        Complex.ext rfl x.1.im_eq_zero
      have h₂ : retractPoint ⟨x.1.val, x.2⟩ =
          ⟨(cone a).scale ((poly a x.1.val).re)⁻¹ (fibreIncl x.1).1,
            scale_mem_posSet (inv_pos.2 x.2) (fibreIncl x.1).2⟩ :=
        Subtype.ext ((congrArg (fun w => divide a w x.1.val) h₁).trans (divide_ofReal x.2 _))
      rw [h₂, toFibre_scale _ (inv_pos.2 x.2), toFibre_fibreIncl]
    rw [show rePosRetract.comp posFibreIncl = ContinuousMap.id ↥(posFibre a) from
      ContinuousMap.ext fun x => Subtype.ext (h x)]
  right_inv := by
    let g : C(↥(cone a).rePos, ↥(cone a).rePos) := ⟨fun u => ⟨(retractPoint u).1, by
      change 0 < (poly a _).re
      rw [poly_retractPoint, Complex.one_re]
      exact one_pos⟩, (continuous_subtype_val.comp continuous_retractPoint).subtype_mk _⟩
    have hc : Continuous fun p : I × ↥(cone a).rePos =>
        ((1 - (p.1 : ℝ) : ℝ) + (p.1 : ℝ) * poly a p.2.1 : ℂ) := by
      have : Continuous fun p : I × ↥(cone a).rePos => poly a p.2.1 :=
        continuous_poly.comp (continuous_subtype_val.comp continuous_snd)
      fun_prop
    have h₁ : (ContinuousMap.id ↥(cone a).rePos).Homotopic g :=
      WeightedCone.homotopic_of_family
        (fun p => divide a ((1 - (p.1 : ℝ) : ℝ) + (p.1 : ℝ) * poly a p.2.1 : ℂ) p.2.1)
        (continuous_divide hc (fun p => by
            rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]
            exact (quotient_re_pos p.2.2 p.1).1)
          (continuous_subtype_val.comp continuous_snd))
        (fun p => by
          change 0 < (poly a _).re
          rw [poly_divide]
          exact (quotient_re_pos p.2.2 p.1).2)
        (fun u => by simp [divide_one]) fun u => by simp [retractPoint, g]
    refine Homotopic.symm (h₁.trans ?_)
    refine WeightedCone.homotopic_of_family
      (fun p => (cone a).scale ((1 - (p.1 : ℝ)) + p.1 * time a (retractPoint p.2).1)
        (retractPoint p.2).1) ?_ (fun p => ?_) (fun u => ?_) fun u => ?_
    · have h₂ : Continuous fun p : I × ↥(cone a).rePos => retractPoint p.2 :=
        continuous_retractPoint.comp continuous_snd
      have h₃ : Continuous fun p : I × ↥(cone a).rePos => time a (retractPoint p.2).1 :=
        continuous_time.comp h₂
      exact (cone a).continuous_scale.comp
        (.prodMk (by fun_prop) (continuous_subtype_val.comp h₂))
    · have ht := (time_spec (retractPoint p.2).2).1
      have h₂ : 0 < (1 - (p.1 : ℝ)) + p.1 * time a (retractPoint p.2).1 := by
        rcases p.1.2.1.eq_or_lt with h | h
        · rw [← h]
          simp
        · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 p.1.2.2) (mul_pos h ht)
      change 0 < (poly a _).re
      rw [poly_scale h₂.le, poly_retractPoint, mul_one, Complex.ofReal_re]
      exact h₂
    · simp [(cone a).scale_one]
      rfl
    · simp
      rfl

/-! ### The homotopy type of the fibre -/

variable {n : ℕ} [DecidableEq ι] [hn : Fact (2 * Fintype.card ι = n + 3)]

theorem isSmoothlyEmbedded_boundaryIncl : IsSmoothlyEmbedded (EuclideanSpace ℝ (Fin n))
    (𝓡∂ (n + 1)) (boundaryIncl : Brieskorn a → Fibre a) :=
  .of_isSmoothEmbedding isSmoothEmbedding_boundaryIncl

omit [DecidableEq ι] in
theorem mem_boundary_iff (x : Fibre a) :
    x ∈ (𝓡∂ (n + 1)).boundary (Fibre a) ↔ (poly a x.val).re = 0 := by
  rw [boundary_fibre, x.poly_eq, Complex.ofReal_re, sub_eq_zero, eq_comm,
    pow_eq_one_iff_of_nonneg (sq_nonneg _) topExp_pos.ne']
  rfl

include hn in
/-- **The fibre is homotopy equivalent to** `U(f) = {u | Re f(u) > 0}`. -/
theorem nonempty_fibreEquivRePos [Nonempty (Brieskorn a)] :
    Nonempty (Fibre a ≃ₕ ↥(cone a).rePos) := by
  obtain ⟨-, -, -, -, -, c, -, -, -, -, hb⟩ :=
    exists_collaredInterior (isSmoothlyEmbedded_boundaryIncl (a := a) (n := n)) range_boundaryIncl
  have h : {x | 0 < c.dist x} = posFibre a := by
    ext x
    have h₁ : c.dist x = 0 ↔ (poly a x.val).re = 0 := by
      rw [← mem_boundary_iff (n := n), ← hb]
      rfl
    change 0 < c.dist x ↔ 0 < _
    rw [(c.dist_nonneg x).lt_iff_ne', x.zero_le_re.lt_iff_ne', Ne, h₁]
  exact ⟨(interiorEquiv c).trans ((Homeomorph.setCongr h).toHomotopyEquiv.trans posFibreEquiv)⟩

include hn in
/-- **The connectivity of the fibre**: if all exponents but two are `2`, `|ι| = m + 2`, the
fibre is `m`-connected. -/
theorem isConnBelow_fibre [Nonempty (Brieskorn a)] {m : ℕ} (hm : Fintype.card ι = m + 2) {u v : ι}
    (huv : u ≠ v) (h₂ : ∀ j, j ≠ u → j ≠ v → a j = 2) : IsConnBelow (m + 1) (Fibre a) := by
  obtain ⟨e⟩ := nonempty_fibreEquivRePos (a := a) (n := n)
  exact (IsConnBelow.homotopyEquiv_iff e _).2
    (WeightedCone.isConnBelow_rePos_brieskorn m _ huv h₂ hm)

end TopComb.BrieskornFibres
