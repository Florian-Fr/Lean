module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TopComb.Arrangement.ChainCone
public import TopComb.Arrangement.ConeModel

/-!
# The strata of the cone model

Let `A` be a system of subspaces of `V` indexed by a finite partially ordered set `L` with a largest
element `⊤`. The points of the model `TopComb.FlatSystem.model` outside the part over `L ∖ {⊤}` are
the triples `(x, v, s)` of size less than `1` with `x = ⊤` or `s ⊤ ≠ 0`. For fixed `x` they form an
open subset (`TopComb.FlatSystem.stratum`).

* For `x = ⊤` this subset is homeomorphic to `V`, if `W ⊤ = V`
  (`TopComb.FlatSystem.topStratumHomeomorph`).
* For `x ≠ ⊤` it is homeomorphic to the product of the open cone over the order complex of the open
  interval `(x, ⊤)` with `W x × ℝ` (`TopComb.FlatSystem.stratumHomeomorph`).
-/

@[expose] public section

noncomputable section

open Set Topology

namespace TopComb.FlatSystem

variable {L V : Type} [PartialOrder L] [Fintype L] [OrderTop L] [NormedAddCommGroup V]
  [NormedSpace ℝ V] (A : FlatSystem L V)

/-- The points `(x, v, s)` of the model over `x` that do not lie in the part over `L ∖ {⊤}`. -/
def stratum (x : L) : Set A.model := {p | p.1.1 = x ∧ p ∉ A.part (Iio ⊤)}

variable {A}

omit [OrderTop L] in
/-- The points outside of a part of the model have size less than `1`. -/
theorem size_lt_one_of_notMem_part {G : Set L} {p : A.model} (hp : p ∉ A.part G) :
    size p.1 < 1 :=
  lt_of_le_of_ne p.2.2 fun h => hp (Or.inl h)

/-- Over an element `x ≠ ⊤` the points outside the part over `L ∖ {⊤}` have `s ⊤ > 0`. -/
theorem pos_top_of_mem_stratum {x : L} (hx : x ≠ ⊤) {p : A.model} (hp : p ∈ A.stratum x) :
    0 < p.1.2.2 ⊤ := by
  refine lt_of_le_of_ne (p.2.1.nonneg ⊤) fun h => hp.2 (Or.inr ⟨?_, fun a ha => ?_⟩)
  · rw [hp.1]
    exact Ne.lt_top hx
  · exact Ne.lt_top fun h' => ha (h' ▸ h.symm)

omit [OrderTop L] in
/-- The coordinates of a point of the model with indices that are not above its element are zero. -/
theorem eq_zero_of_not_lt {p : A.model} {a : L} (h : ¬ p.1.1 < a) : p.1.2.2 a = 0 :=
  by_contra fun h' => h (p.2.1.lt a h')

section Top

variable [TopologicalSpace L]

/-- **The stratum of the largest element** is homeomorphic to `V`. -/
def topStratumHomeomorph (htop : A.space ⊤ = ⊤) : A.stratum ⊤ ≃ₜ V where
  toFun p := (1 - ‖p.1.1.2.1‖)⁻¹ • p.1.1.2.1
  invFun v := ⟨⟨(⊤, (1 + ‖v‖)⁻¹ • v, 0), ⟨by rw [htop]; trivial, fun _ => le_rfl,
      fun _ h => absurd rfl h, fun _ _ h => absurd rfl h⟩, by
        have := norm_nonneg v
        simp only [size, Pi.zero_apply, Finset.sum_const_zero, add_zero, norm_smul, norm_inv]
        rw [Real.norm_of_nonneg (by linarith), inv_mul_le_iff₀ (by linarith)]
        linarith⟩, rfl, by
      rintro (h | h)
      · have := norm_nonneg v
        simp only [size, Pi.zero_apply, Finset.sum_const_zero, add_zero, norm_smul, norm_inv] at h
        rw [Real.norm_of_nonneg (by linarith), inv_mul_eq_iff_eq_mul₀ (by linarith)] at h
        linarith
      · exact (lt_irrefl _ h.1).elim⟩
  left_inv p := by
    have h₀ : p.1.1.2.2 = 0 := funext fun a => eq_zero_of_not_lt (by
      rw [p.2.1]
      exact not_top_lt)
    have h₁ : ‖p.1.1.2.1‖ < 1 := by
      have := size_lt_one_of_notMem_part p.2.2
      simpa only [size, h₀, Pi.zero_apply, Finset.sum_const_zero, add_zero] using this
    refine Subtype.ext (Subtype.ext (Prod.ext p.2.1.symm (Prod.ext ?_ h₀.symm)))
    change (1 + ‖(1 - ‖p.1.1.2.1‖)⁻¹ • p.1.1.2.1‖)⁻¹ • (1 - ‖p.1.1.2.1‖)⁻¹ • p.1.1.2.1 = _
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (by linarith), smul_smul]
    have h : (1 : ℝ) - ‖p.1.1.2.1‖ ≠ 0 := by linarith
    convert one_smul ℝ p.1.1.2.1 using 2
    field_simp
    ring
  right_inv v := by
    have h₁ := norm_nonneg v
    change (1 - ‖(1 + ‖v‖)⁻¹ • v‖)⁻¹ • (1 + ‖v‖)⁻¹ • v = v
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (by linarith), smul_smul]
    have h : (1 : ℝ) + ‖v‖ ≠ 0 := by linarith
    convert one_smul ℝ v using 2
    field_simp
    ring
  continuous_toFun := by
    have h : Continuous fun p : A.stratum ⊤ => p.1.1.2.1 := by fun_prop
    refine ((continuous_const.sub h.norm).inv₀ fun p => ?_).smul h
    have h₁ := size_lt_one_of_notMem_part p.2.2
    have h₂ : 0 ≤ ∑ a, p.1.1.2.2 a := Finset.sum_nonneg fun a _ => p.1.2.1.nonneg a
    rw [size] at h₁
    exact (show (0 : ℝ) < 1 - ‖p.1.1.2.1‖ by linarith).ne'
  continuous_invFun := by
    have h : Continuous fun v : V => (1 + ‖v‖)⁻¹ • v := by
      have h₁ : Continuous fun v : V => 1 + ‖v‖ := by fun_prop
      refine (h₁.inv₀ fun v => ?_).smul continuous_id
      have := norm_nonneg v
      linarith
    exact ((continuous_const.prodMk (h.prodMk continuous_const)).subtype_mk _).subtype_mk _

end Top

section Stratum

variable {x : L}

variable (x) in
/-- The function on `L` with the values of `q` on the open interval `(x, ⊤)`, the value `e` at `⊤`
and the value `0` elsewhere. -/
def extendTop (q : Ioo x ⊤ → ℝ) (e : ℝ) (a : L) : ℝ :=
  open Classical in if h : a ∈ Ioo x ⊤ then q ⟨a, h⟩ else if a = ⊤ then e else 0

omit [Fintype L] in
/-- The extended function has the given values on the open interval `(x, ⊤)`. -/
theorem extendTop_of_mem {q : Ioo x ⊤ → ℝ} {e : ℝ} {a : L} (h : a ∈ Ioo x ⊤) :
    extendTop x q e a = q ⟨a, h⟩ := dite_eq_left h

omit [Fintype L] in
/-- The extended function has the given value at `⊤`. -/
theorem extendTop_top (q : Ioo x ⊤ → ℝ) (e : ℝ) : extendTop x q e ⊤ = e := by
  rw [extendTop, dite_eq_right (fun h => lt_irrefl _ h.2), ite_eq_left rfl]

omit [Fintype L] in
/-- The extended function is zero at the elements that are not above `x`. -/
theorem extendTop_of_not_lt {q : Ioo x ⊤ → ℝ} {e : ℝ} {a : L} (h : ¬ x < a) (hx : x ≠ ⊤) :
    extendTop x q e a = 0 := by
  rw [extendTop, dite_eq_right (fun h' => h h'.1), ite_eq_right]
  rintro rfl
  exact h (Ne.lt_top hx)

omit [Fintype L] in
/-- The function on `L` is determined by its values on `(x, ⊤)` and at `⊤`. -/
theorem extendTop_restrict (hx : x ≠ ⊤) {s : L → ℝ} (hs : ∀ a, ¬ x < a → s a = 0) :
    extendTop x (fun a => s a) (s ⊤) = s := by
  funext a
  by_cases h : a ∈ Ioo x ⊤
  · rw [extendTop_of_mem h]
  · by_cases ha : a = ⊤
    · rw [ha, extendTop_top]
    · have h' : ¬ x < a := fun h' => h ⟨h', Ne.lt_top ha⟩
      rw [extendTop_of_not_lt h' hx, hs a h']

variable [Fintype (Ioo x ⊤)]

/-- The sum of the values of the function on `L`. -/
theorem sum_extendTop (q : Ioo x ⊤ → ℝ) (e : ℝ) :
    ∑ a, extendTop x q e a = ∑ a, q a + e := by
  classical
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (⊤ : L)), extendTop_top]
  congr 1
  have h : ∑ a : Ioo x ⊤, q a = ∑ a : Ioo x ⊤, extendTop x q e a :=
    Finset.sum_congr rfl fun a _ => (extendTop_of_mem a.2).symm
  rw [h, ← Finset.sum_subtype (Finset.univ.filter fun a => a ∈ Ioo x ⊤) (by simp)
    (fun a => extendTop x q e a)]
  symm
  refine Finset.sum_subset (fun a ha => ?_) fun a ha ha' => ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact Finset.mem_erase.2 ⟨ha.2.ne, Finset.mem_univ _⟩
  · rw [extendTop, dite_eq_right (by simpa using ha'), ite_eq_right (Finset.ne_of_mem_erase ha)]

omit [Fintype L] [Fintype (Ioo x ⊤)] in
/-- The extension by a value at `⊤` is homogeneous. -/
theorem extendTop_smul (c : ℝ) (q : Ioo x ⊤ → ℝ) (e : ℝ) :
    c • extendTop x q e = extendTop x (c • q) (c * e) := by
  funext a
  rw [Pi.smul_apply]
  simp only [extendTop]
  split_ifs <;> simp

omit [Fintype L] [Fintype (Ioo x ⊤)] in
/-- The extension of an element of the chain cone of the open interval `(x, ⊤)` by a nonnegative
value at `⊤`, together with a vector of the subspace with the index `x`, satisfies the conditions of
the model. -/
theorem isConePoint_extendTop (hx : x ≠ ⊤) {q : Ioo x ⊤ → ℝ} (hq : q ∈ chainCone (Ioo x ⊤))
    {e : ℝ} (he : 0 ≤ e) {v : V} (hv : v ∈ A.space x) : A.IsConePoint x v (extendTop x q e) := by
  have key : ∀ a, extendTop x q e a ≠ 0 → a = ⊤ ∨ ∃ h : a ∈ Ioo x ⊤, q ⟨a, h⟩ ≠ 0 := by
    intro a ha
    by_cases h : a ∈ Ioo x ⊤
    · rw [extendTop_of_mem h] at ha
      exact Or.inr ⟨h, ha⟩
    · refine Or.inl (by_contra fun h' => ha ?_)
      rw [extendTop, dite_eq_right h, ite_eq_right h']
  refine ⟨hv, fun a => ?_, fun a ha => ?_, fun a b ha hb => ?_⟩
  · by_cases h : a ∈ Ioo x ⊤
    · rw [extendTop_of_mem h]
      exact hq.1 _
    · rw [extendTop, dite_eq_right h]
      split_ifs
      exacts [he, le_rfl]
  · rcases key a ha with rfl | ⟨h, -⟩
    exacts [Ne.lt_top hx, h.1]
  · rcases key a ha with rfl | ⟨h, ha⟩
    · exact Or.inr le_top
    · rcases key b hb with rfl | ⟨h', hb⟩
      · exact Or.inl le_top
      · exact hq.2 _ _ ha hb

omit [Fintype L] [Fintype (Ioo x ⊤)] in
/-- The extended function depends continuously on the given function and on the value at `⊤`. -/
theorem continuous_extendTop {X : Type*} [TopologicalSpace X] {q : X → Ioo x ⊤ → ℝ} {e : X → ℝ}
    (hq : Continuous q) (he : Continuous e) : Continuous fun y => extendTop x (q y) (e y) := by
  refine continuous_pi fun a => ?_
  by_cases h : a ∈ Ioo x ⊤
  · simp only [extendTop_of_mem h]
    exact (continuous_apply _).comp hq
  · by_cases ha : a = ⊤
    · subst ha
      simp only [extendTop_top]
      exact he
    · simp only [extendTop, dite_eq_right h, ite_eq_right ha]
      exact continuous_const

variable (A) in
/-- The size of the point of the open cone, the subspace and the line. -/
def conicalSize (y : chainCone (Ioo x ⊤) × A.space x × ℝ) : ℝ :=
  ‖y.2.1‖ + (∑ a, y.1.1 a + Real.exp y.2.2)

omit [Fintype L] in
/-- The size in the conical coordinates is positive. -/
theorem conicalSize_pos (y : chainCone (Ioo x ⊤) × A.space x × ℝ) : 0 < A.conicalSize y := by
  have h₁ := norm_nonneg y.2.1
  have h₂ := sum_nonneg_of_mem_chainCone y.1.2
  have h₃ := Real.exp_pos y.2.2
  rw [conicalSize]
  linarith

/-- The point of the product of the open cone, the subspace and the line that belongs to a point of
the stratum. -/
def toConical (p : A.stratum x) : chainCone (Ioo x ⊤) × A.space x × ℝ :=
  (⟨fun a => (1 - size p.1.1)⁻¹ * p.1.1.2.2 a, by
      have h := size_lt_one_of_notMem_part p.2.2
      refine smul_mem_chainCone (s := fun a : Ioo x ⊤ => p.1.1.2.2 a) ⟨fun a => p.1.2.1.nonneg a,
        fun a b ha hb => p.1.2.1.chain a b ha hb⟩ (inv_nonneg.2 (by linarith))⟩,
    ⟨(1 - size p.1.1)⁻¹ • p.1.1.2.1, by
      have := p.1.2.1.mem
      rw [p.2.1] at this
      exact Submodule.smul_mem _ _ this⟩, Real.log ((1 - size p.1.1)⁻¹ * p.1.1.2.2 ⊤))

omit [Fintype (Ioo x ⊤)] in
/-- The exponential of the last conical coordinate is the coordinate at `⊤`, divided by `1` minus
the size. -/
theorem exp_toConical (hx : x ≠ ⊤) (p : A.stratum x) :
    Real.exp (toConical p).2.2 = (1 - size p.1.1)⁻¹ * p.1.1.2.2 ⊤ :=
  Real.exp_log (mul_pos (inv_pos.2 (sub_pos.2 (size_lt_one_of_notMem_part p.2.2)))
    (pos_top_of_mem_stratum hx p.2))

omit [Fintype (Ioo x ⊤)] in
/-- The first and the last conical coordinate determine the function `s`, divided by `1` minus the
size. -/
theorem extendTop_toConical (hx : x ≠ ⊤) (p : A.stratum x) :
    extendTop x (toConical p).1.1 (Real.exp (toConical p).2.2) =
      (1 - size p.1.1)⁻¹ • p.1.1.2.2 := by
  rw [exp_toConical hx]
  refine extendTop_restrict (s := (1 - size p.1.1)⁻¹ • p.1.1.2.2) hx fun a ha => ?_
  rw [Pi.smul_apply, eq_zero_of_not_lt (by rwa [p.2.1]), smul_zero]

/-- The size in the conical coordinates is the quotient of the size by `1` minus the size. -/
theorem conicalSize_toConical (hx : x ≠ ⊤) (p : A.stratum x) :
    A.conicalSize (toConical p) = (1 - size p.1.1)⁻¹ * size p.1.1 := by
  have h := sub_pos.2 (size_lt_one_of_notMem_part p.2.2)
  rw [conicalSize, ← sum_extendTop, extendTop_toConical hx, sum_smul_apply]
  change ‖(1 - size p.1.1)⁻¹ • p.1.1.2.1‖ + _ = _
  rw [norm_smul, norm_inv, Real.norm_of_nonneg h.le, ← mul_add]
  rfl

/-- The point of the stratum that belongs to a point of the product. -/
def ofConical (hx : x ≠ ⊤) (y : chainCone (Ioo x ⊤) × A.space x × ℝ) : A.stratum x :=
  ⟨⟨(x, (1 + A.conicalSize y)⁻¹ • (y.2.1 : V),
      (1 + A.conicalSize y)⁻¹ • extendTop x y.1.1 (Real.exp y.2.2)), by
        have h := A.conicalSize_pos y
        rw [extendTop_smul]
        exact isConePoint_extendTop hx (smul_mem_chainCone y.1.2 (inv_nonneg.2 (by linarith)))
          (mul_nonneg (inv_nonneg.2 (by linarith)) (Real.exp_pos _).le)
          (Submodule.smul_mem _ _ y.2.1.2), by
        have h := A.conicalSize_pos y
        simp only [size]
        rw [sum_smul_apply, sum_extendTop, norm_smul, norm_inv, Real.norm_of_nonneg (by linarith),
          ← mul_add, inv_mul_le_iff₀ (by linarith)]
        change A.conicalSize y ≤ _
        linarith⟩, rfl, by
      have h := A.conicalSize_pos y
      rintro (h' | h')
      · simp only [size] at h'
        rw [sum_smul_apply, sum_extendTop, norm_smul, norm_inv, Real.norm_of_nonneg (by linarith),
          ← mul_add, inv_mul_eq_iff_eq_mul₀ (by linarith)] at h'
        change A.conicalSize y = _ at h'
        linarith
      · refine lt_irrefl _ (h'.2 ⊤ ?_)
        change (1 + A.conicalSize y)⁻¹ * extendTop x y.1.1 (Real.exp y.2.2) ⊤ ≠ 0
        rw [extendTop_top]
        exact (mul_pos (inv_pos.2 (by linarith)) (Real.exp_pos _)).ne'⟩

/-- The size of the point with given conical coordinates. -/
theorem one_sub_size_ofConical (hx : x ≠ ⊤) (y : chainCone (Ioo x ⊤) × A.space x × ℝ) :
    1 - size (ofConical hx y).1.1 = (1 + A.conicalSize y)⁻¹ := by
  have h := A.conicalSize_pos y
  have h₁ : size (ofConical hx y).1.1 = (1 + A.conicalSize y)⁻¹ * A.conicalSize y := by
    simp only [size, ofConical]
    rw [sum_smul_apply, sum_extendTop, norm_smul, norm_inv, Real.norm_of_nonneg (by linarith),
      ← mul_add]
    rfl
  have h₂ : 1 + A.conicalSize y ≠ 0 := by linarith
  rw [h₁]
  field_simp
  ring

variable [TopologicalSpace L]

/-- **The stratum of an element `x ≠ ⊤`** is homeomorphic to the product of the open cone over the
order complex of the interval `(x, ⊤)`, the subspace `W x` and a line. -/
def stratumHomeomorph (hx : x ≠ ⊤) :
    A.stratum x ≃ₜ chainCone (Ioo x ⊤) × A.space x × ℝ where
  toFun := toConical
  invFun := ofConical hx
  left_inv p := by
    have h := sub_pos.2 (size_lt_one_of_notMem_part p.2.2)
    have h₁ : (1 + A.conicalSize (toConical p))⁻¹ * (1 - size p.1.1)⁻¹ = 1 := by
      rw [conicalSize_toConical hx]
      have h' := h.ne'
      field_simp
      ring
    refine Subtype.ext (Subtype.ext (Prod.ext p.2.1.symm (Prod.ext ?_ ?_)))
    · change (1 + A.conicalSize (toConical p))⁻¹ • (1 - size p.1.1)⁻¹ • p.1.1.2.1 = _
      rw [smul_smul, h₁, one_smul]
    · change (1 + A.conicalSize (toConical p))⁻¹ • extendTop x (toConical p).1.1
        (Real.exp (toConical p).2.2) = _
      rw [extendTop_toConical hx, smul_smul, h₁, one_smul]
  right_inv y := by
    have h : (1 + A.conicalSize y) ≠ 0 := by
      have := A.conicalSize_pos y
      linarith
    have key : ∀ c : ℝ, (1 - size (ofConical hx y).1.1)⁻¹ * ((1 + A.conicalSize y)⁻¹ * c) = c := by
      intro c
      rw [one_sub_size_ofConical, inv_inv, mul_inv_cancel_left₀ h]
    refine Prod.ext (Subtype.ext (funext fun a => ?_)) (Prod.ext (Subtype.ext ?_) ?_)
    · refine (congrArg (fun t => (1 - size (ofConical hx y).1.1)⁻¹ *
        ((1 + A.conicalSize y)⁻¹ * t)) (extendTop_of_mem a.2)).trans (key _)
    · change (1 - size (ofConical hx y).1.1)⁻¹ • (1 + A.conicalSize y)⁻¹ • (y.2.1 : V) = _
      rw [one_sub_size_ofConical, inv_inv, smul_inv_smul₀ h]
    · refine (congrArg (fun t => Real.log ((1 - size (ofConical hx y).1.1)⁻¹ *
        ((1 + A.conicalSize y)⁻¹ * t))) (extendTop_top _ _)).trans ?_
      rw [key, Real.log_exp]
  continuous_toFun := by
    have hs : Continuous fun p : A.stratum x => (1 - size p.1.1)⁻¹ :=
      (continuous_const.sub (continuous_size.comp
        (continuous_subtype_val.comp continuous_subtype_val))).inv₀ fun p =>
          (sub_pos.2 (size_lt_one_of_notMem_part p.2.2)).ne'
    have hv : ∀ a, Continuous fun p : A.stratum x => p.1.1.2.2 a := fun a => by fun_prop
    refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
    · exact (continuous_pi fun a : Ioo x ⊤ => hs.mul (hv a)).subtype_mk _
    · exact (hs.smul (by fun_prop)).subtype_mk _
    · exact (hs.mul (hv ⊤)).log fun p => (mul_pos (inv_pos.2 (sub_pos.2
        (size_lt_one_of_notMem_part p.2.2))) (pos_top_of_mem_stratum hx p.2)).ne'
  continuous_invFun := by
    have he : Continuous fun y : chainCone (Ioo x ⊤) × A.space x × ℝ =>
        extendTop x y.1.1 (Real.exp y.2.2) :=
      continuous_extendTop (by fun_prop) (by fun_prop)
    have hs : Continuous fun y : chainCone (Ioo x ⊤) × A.space x × ℝ =>
        (1 + A.conicalSize y)⁻¹ := by
      have h : Continuous fun y : chainCone (Ioo x ⊤) × A.space x × ℝ =>
          1 + A.conicalSize y := by
        unfold conicalSize
        fun_prop
      refine h.inv₀ fun y => ?_
      have := A.conicalSize_pos y
      linarith
    exact ((continuous_const.prodMk ((hs.smul (by fun_prop)).prodMk (hs.smul he))).subtype_mk
      _).subtype_mk _

end Stratum

end TopComb.FlatSystem
