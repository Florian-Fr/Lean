module

public import TopComb.Connectivity.Glue
public import TopComb.TransformationGroups.BrieskornPages.BrieskornCone

@[expose] public section

/-!
# The points of positive real part of a weighted cone

For a weighted cone with the function `f` let `U(f) = {u | Re f(u) > 0}`
(`TopComb.WeightedCone.rePos`), an open set.

* `TopComb.WeightedCone.isConnBelow_rePos_addPow_two`: if `U(f)` is `(m - 1)`-connected, then
  `U(f + z²)` is `m`-connected. It is the union of the open sets where `Re f > 0` or `Re z > 0`,
  and where `Re f > 0` or `Re z < 0`. Both are contractible, the intersection is homotopy
  equivalent to `U(f)`.
* `TopComb.WeightedCone.isConnBelow_rePos_addPow`: if `U(f)` is not empty, then `U(f + z^a)` is
  path connected.
* `TopComb.WeightedCone.isConnBelow_rePos_brieskorn`: for `f = u₁^{a₁} + u₂^{a₂} + ∑ zⱼ²` in
  `m + 2` variables the set `U(f)` is `m`-connected.
-/

noncomputable section

open Set Topology TopologicalSpace ContinuousMap

open scoped unitInterval

namespace TopComb.WeightedCone

variable {U : Type} [TopologicalSpace U] (C : WeightedCone U)

/-- **The points of positive real part** `U(f) = {u | Re f(u) > 0}`. -/
def rePos : Set U := {u | 0 < (C.f u).re}

theorem isOpen_rePos : IsOpen C.rePos :=
  isOpen_lt continuous_const (Complex.continuous_re.comp C.continuous_f)

/-- A family of maps of a subset into itself is a homotopy. -/
theorem homotopic_of_family {Z : Type} [TopologicalSpace Z] {A : Set Z} (F : I × A → Z)
    (hF : Continuous F) (h : ∀ p, F p ∈ A) {g₀ g₁ : C(A, A)} (h₀ : ∀ x, (g₀ x).1 = F (0, x))
    (h₁ : ∀ x, (g₁ x).1 = F (1, x)) : g₀.Homotopic g₁ :=
  ⟨{  toFun := fun p => ⟨F p, h p⟩
      continuous_toFun := hF.subtype_mk _
      map_zero_left := fun x => Subtype.ext (h₀ x).symm
      map_one_left := fun x => Subtype.ext (h₁ x).symm }⟩

/-! ### Adding a square -/

/-- The part of `U(f + z²)` where `Re f > 0` or `ε Re z > 0`. -/
def halfPart (ε : ℝ) : Set (U × ℂ) :=
  {p | 0 < (C.f p.1).re + (p.2.re ^ 2 - p.2.im ^ 2) ∧ (0 < (C.f p.1).re ∨ 0 < ε * p.2.re)}

variable {C}

theorem mem_rePos_addPow_two {p : U × ℂ} : p ∈ (C.addPow 2 one_le_two).rePos ↔
    0 < (C.f p.1).re + (p.2.re ^ 2 - p.2.im ^ 2) := by
  change 0 < (C.f p.1 + p.2 ^ 2).re ↔ _
  rw [Complex.add_re, sq p.2, Complex.mul_re, sq, sq]

/-- The coordinate `x + ε (|x| + 1)`. -/
theorem shifted_bounds {ε x : ℝ} (hε : ε ^ 2 = 1) :
    1 ≤ ε * (x + ε * (|x| + 1)) := by
  have h : ε * (x + ε * (|x| + 1)) = ε * x + ε ^ 2 * (|x| + 1) := by ring
  have h' : |ε * x| = |x| := by
    rw [abs_mul, (pow_eq_one_iff_of_nonneg (abs_nonneg ε) two_ne_zero).1 (by rw [sq_abs, hε]),
      one_mul]
  rw [h, hε]
  have := neg_abs_le (ε * x)
  linarith

/-- **The two parts are contractible**: `Im z` is contracted to `0`, then `Re z` to
`Re z + ε (|Re z| + 1)`, then `u` along `c · u`, `c` from `1` to `0`, then the point `z`. -/
theorem contractibleSpace_halfPart {ε : ℝ} (hε : ε ^ 2 = 1) :
    ContractibleSpace (C.halfPart ε) := by
  let r : ℝ → ℝ := fun x => x + ε * (|x| + 1)
  have hr : Continuous r := by fun_prop
  have hr₁ (x : ℝ) : 1 ≤ ε * r x := shifted_bounds hε
  have hsq (x : ℝ) : (ε * x) ^ 2 = x ^ 2 := by rw [mul_pow, hε, one_mul]
  have hr₂ (x : ℝ) (hx : 0 < ε * x) : x ^ 2 ≤ (r x) ^ 2 := by
    rw [← hsq x, ← hsq (r x)]
    refine pow_le_pow_left₀ hx.le ?_ 2
    have : ε * r x = ε * x + ε ^ 2 * (|x| + 1) := by ring
    rw [this, hε]
    have := abs_nonneg x
    linarith
  have hf : Continuous C.f := C.continuous_f
  have hval : Continuous fun x : C.halfPart ε => (x.1 : U × ℂ) := continuous_subtype_val
  have hre : Continuous fun x : C.halfPart ε => x.1.2.re :=
    Complex.continuous_re.comp (continuous_snd.comp hval)
  -- the real part after the second step
  have key (x : C.halfPart ε) : 0 < (C.f x.1.1).re + (r x.1.2.re) ^ 2 := by
    obtain ⟨h₁, h₂⟩ := x.2
    rcases h₂ with h₂ | h₂
    · exact add_pos_of_pos_of_nonneg h₂ (sq_nonneg _)
    · have := hr₂ _ h₂
      have := sq_nonneg x.1.2.im
      linarith
  have hrp (x : ℝ) : 0 < (r x) ^ 2 := by
    rw [← hsq]
    exact pow_pos (one_pos.trans_le (hr₁ x)) 2
  -- the maps
  let F₁ : I × C.halfPart ε → U × ℂ := fun p =>
    (p.2.1.1, ((p.2.1.2.re : ℝ) : ℂ) + (((1 - (p.1 : ℝ)) * p.2.1.2.im : ℝ) : ℂ) * Complex.I)
  have m₁ (p) : F₁ p ∈ C.halfPart ε := by
    obtain ⟨h₁, h₂⟩ := p.2.2
    refine ⟨?_, ?_⟩
    · simp only [F₁, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, mul_zero,
        mul_one, add_zero, zero_add]
      have h₃ : ((1 - (p.1 : ℝ)) * p.2.1.2.im) ^ 2 ≤ p.2.1.2.im ^ 2 := by
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _)
          (pow_le_one₀ (sub_nonneg.2 p.1.2.2) (sub_le_self _ p.1.2.1))
      linarith
    · simpa [F₁] using h₂
  let F₂ : I × C.halfPart ε → U × ℂ := fun p =>
    (p.2.1.1, ((p.2.1.2.re + p.1 * (ε * (|p.2.1.2.re| + 1)) : ℝ) : ℂ))
  have m₂ (p) : F₂ p ∈ C.halfPart ε := by
    obtain ⟨h₁, h₂⟩ := p.2.2
    have h₃ : ε * (p.2.1.2.re + p.1 * (ε * (|p.2.1.2.re| + 1))) =
        ε * p.2.1.2.re + ε ^ 2 * (p.1 * (|p.2.1.2.re| + 1)) := by ring
    have h₄ : 0 ≤ (p.1 : ℝ) * (|p.2.1.2.re| + 1) := mul_nonneg p.1.2.1 (by positivity)
    rw [hε, one_mul] at h₃
    refine ⟨?_, ?_⟩
    · simp only [F₂, Complex.ofReal_re, Complex.ofReal_im]
      rcases h₂ with h₂ | h₂
      · have := sq_nonneg (p.2.1.2.re + p.1 * (ε * (|p.2.1.2.re| + 1)))
        linarith
      · have h₅ : p.2.1.2.re ^ 2 ≤ (p.2.1.2.re + p.1 * (ε * (|p.2.1.2.re| + 1))) ^ 2 := by
          rw [← hsq p.2.1.2.re, ← hsq (_ + _), h₃]
          exact pow_le_pow_left₀ h₂.le (le_add_of_nonneg_right h₄) 2
        have := sq_nonneg p.2.1.2.im
        linarith
    · simp only [F₂, Complex.ofReal_re]
      rw [h₃]
      exact h₂.imp_right fun h => add_pos_of_pos_of_nonneg h h₄
  let F₃ : I × C.halfPart ε → U × ℂ := fun p =>
    (C.scale (1 - (p.1 : ℝ)) p.2.1.1, ((r p.2.1.2.re : ℝ) : ℂ))
  have m₃ (p) : F₃ p ∈ C.halfPart ε := by
    refine ⟨?_, Or.inr ?_⟩
    · have hs : (0 : ℝ) ≤ 1 - p.1 := sub_nonneg.2 p.1.2.2
      simp only [F₃, C.f_scale hs, Complex.re_ofReal_mul, Complex.ofReal_re, Complex.ofReal_im]
      have h₁ := key p.2
      have h₂ := hrp p.2.1.2.re
      rcases p.1.2.1.eq_or_lt with h | h
      · rw [← h]
        linarith
      · have := mul_nonneg hs h₁.le
        have := mul_pos h h₂
        nlinarith
    · simp only [F₃, Complex.ofReal_re]
      exact one_pos.trans_le (hr₁ _)
  let F₄ : I × C.halfPart ε → U × ℂ := fun p =>
    (C.o, (((1 - (p.1 : ℝ)) * r p.2.1.2.re + p.1 * ε : ℝ) : ℂ))
  have m₄ (p) : F₄ p ∈ C.halfPart ε := by
    have h₁ : 1 ≤ ε * ((1 - (p.1 : ℝ)) * r p.2.1.2.re + p.1 * ε) := by
      have e : ε * ((1 - (p.1 : ℝ)) * r p.2.1.2.re + p.1 * ε) =
        (1 - (p.1 : ℝ)) * (ε * r p.2.1.2.re) + p.1 * ε ^ 2 := by ring
      rw [e, hε]
      have := mul_le_mul_of_nonneg_left (hr₁ p.2.1.2.re) (sub_nonneg.2 p.1.2.2)
      linarith
    refine ⟨?_, Or.inr ?_⟩
    · simp only [F₄, C.f_o, Complex.zero_re, Complex.ofReal_re, Complex.ofReal_im]
      rw [← hsq ((1 - (p.1 : ℝ)) * _ + _)]
      have := one_le_pow₀ h₁ (n := 2)
      linarith
    · simp only [F₄, Complex.ofReal_re]
      exact one_pos.trans_le h₁
  have c₁ : Continuous F₁ := by fun_prop
  have c₂ : Continuous F₂ := by fun_prop
  have c₃ : Continuous F₃ := (C.continuous_scale.comp (by fun_prop :
    Continuous fun p : I × C.halfPart ε => (1 - (p.1 : ℝ), p.2.1.1))).prodMk (by fun_prop)
  have c₄ : Continuous F₄ := by fun_prop
  let G (F : I × C.halfPart ε → U × ℂ) (c : Continuous F) (m : ∀ p, F p ∈ C.halfPart ε) (t : I) :
      C(C.halfPart ε, C.halfPart ε) := ⟨fun x => ⟨F (t, x), m _⟩, by fun_prop⟩
  have h₁ : (ContinuousMap.id _).Homotopic (G F₁ c₁ m₁ 1) :=
    homotopic_of_family F₁ c₁ m₁ (fun x => by
      refine Prod.ext rfl (Complex.ext ?_ ?_) <;> simp [F₁]) fun _ => rfl
  have h₂ : (G F₁ c₁ m₁ 1).Homotopic (G F₂ c₂ m₂ 1) :=
    homotopic_of_family F₂ c₂ m₂ (fun x => by
      refine Prod.ext rfl (Complex.ext ?_ ?_) <;> simp [F₁, F₂, G]) fun _ => rfl
  have h₃ : (G F₂ c₂ m₂ 1).Homotopic (G F₃ c₃ m₃ 1) :=
    homotopic_of_family F₃ c₃ m₃ (fun x => by
      refine Prod.ext ?_ ?_
      · simp [F₂, F₃, G, C.scale_one]
      · simp [F₂, F₃, G, r]) fun _ => rfl
  have h₄ : (G F₃ c₃ m₃ 1).Homotopic (.const _ ⟨(C.o, (ε : ℂ)), by
      refine ⟨?_, Or.inr ?_⟩
      · simp [C.f_o, hε]
      · rw [Complex.ofReal_re, ← sq, hε]
        exact one_pos⟩) :=
    homotopic_of_family F₄ c₄ m₄ (fun x => by
      refine Prod.ext ?_ ?_
      · simp [F₃, F₄, G, C.scale_zero]
      · simp [F₃, F₄, G]) fun x => by simp [F₄]
  exact contractible_iff_id_nullhomotopic _ |>.2 ⟨_, ((h₁.trans h₂).trans h₃).trans h₄⟩

/-- The set `{p ∈ U(f + z²) | Re f > 0}` is homotopy equivalent to `U(f)`. -/
def midEquiv : ↥({p : U × ℂ | 0 < (C.f p.1).re + (p.2.re ^ 2 - p.2.im ^ 2) ∧
    0 < (C.f p.1).re}) ≃ₕ ↥C.rePos where
  toFun := ⟨fun p => ⟨p.1.1, p.2.2⟩, by fun_prop⟩
  invFun := ⟨fun u => ⟨(u.1, 0), by
    refine ⟨?_, u.2⟩
    simp only [Complex.zero_re, Complex.zero_im, sub_self, add_zero]
    exact u.2⟩, by fun_prop⟩
  left_inv := homotopic_of_family (fun p => (p.2.1.1, ((p.1 : ℝ) : ℂ) * p.2.1.2)) (by fun_prop)
    (fun p => by
      obtain ⟨h₁, h₂⟩ := p.2.2
      refine ⟨?_, h₂⟩
      simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      have h₃ : 0 ≤ (p.1 : ℝ) ^ 2 := sq_nonneg _
      have h₄ : (p.1 : ℝ) ^ 2 ≤ 1 := pow_le_one₀ p.1.2.1 p.1.2.2
      rcases h₃.eq_or_lt with h | h
      · rw [mul_pow, mul_pow, ← h]
        linarith
      · have := mul_pos h h₁
        have := mul_nonneg (sub_nonneg.2 h₄) h₂.le
        nlinarith)
    (fun x => by simp) (fun x => by simp)
  right_inv := .refl _

/-- **The connectivity goes up by one with every square.** -/
theorem isConnBelow_rePos_addPow_two {m : ℕ} (h : IsConnBelow m ↥C.rePos) :
    IsConnBelow (m + 1) ↥(C.addPow 2 one_le_two).rePos := by
  let X := ↥(C.addPow 2 one_le_two).rePos
  let v : X → U × ℂ := fun x => x.1
  have hv : Continuous v := continuous_subtype_val
  have hX (x : X) := mem_rePos_addPow_two.1 x.2
  have hf : Continuous fun x : X => (C.f x.1.1).re :=
    Complex.continuous_re.comp (C.continuous_f.comp (continuous_fst.comp continuous_subtype_val))
  have hz : Continuous fun x : X => x.1.2.re :=
    Complex.continuous_re.comp (continuous_snd.comp continuous_subtype_val)
  let P (ε : ℝ) : Set X := {x | 0 < (C.f x.1.1).re ∨ 0 < ε * x.1.2.re}
  have hP (ε : ℝ) : IsOpen (P ε) := (isOpen_lt continuous_const hf).union
    (isOpen_lt continuous_const (continuous_const.mul hz))
  let e (ε : ℝ) : ↥(P ε) ≃ₜ ↥(C.halfPart ε) :=
    { toFun := fun x => ⟨v x.1, hX x.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, mem_rePos_addPow_two.2 x.2.1⟩, x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hc (ε : ℝ) (hε : ε ^ 2 = 1) : IsConnBelow (m + 1) ↥(P ε) := by
    have := contractibleSpace_halfPart (C := C) hε
    exact (IsConnBelow.homeomorph_iff (e ε) _).2 (.of_contractibleSpace _)
  let e' : ↥(P 1 ∩ P (-1)) ≃ₜ ↥({p : U × ℂ | 0 < (C.f p.1).re + (p.2.re ^ 2 - p.2.im ^ 2) ∧
      0 < (C.f p.1).re}) :=
    { toFun := fun x => ⟨v x.1, hX x.1, by
        obtain ⟨h₁ | h₁, h₂ | h₂⟩ := x.2
        · exact h₁
        · exact h₁
        · exact h₂
        · linarith⟩
      invFun := fun x => ⟨⟨x.1, mem_rePos_addPow_two.2 x.2.1⟩, Or.inl x.2.2, Or.inl x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine isConnBelow_of_isOpen_cover (hP 1) (hP (-1)) (eq_univ_of_forall fun x => ?_)
    (hc 1 (one_pow 2)) (hc (-1) (by norm_num)) ((IsConnBelow.homotopyEquiv_iff
      (e'.toHomotopyEquiv.trans midEquiv) m).2 h)
  by_cases h₁ : 0 < (C.f x.1.1).re
  · exact Or.inl (Or.inl h₁)
  · have h₂ : x.1.2.re ≠ 0 := fun h => by
      have := hX x
      rw [h] at this
      have := sq_nonneg x.1.2.im
      linarith
    rcases h₂.lt_or_gt with h | h
    · exact Or.inr (Or.inr (by linarith))
    · exact Or.inl (Or.inr (by linarith))

/-! ### Adding a power -/

variable {a : ℕ} {ha : 1 ≤ a}

theorem mem_rePos_addPow {p : U × ℂ} : p ∈ (C.addPow a ha).rePos ↔
    0 < (C.f p.1).re + (p.2 ^ a).re := by
  change 0 < (C.f p.1 + p.2 ^ a).re ↔ _
  rw [Complex.add_re]

/-- **`U(f + z^a)` is path connected** if `U(f)` is not empty. -/
theorem isConnBelow_rePos_addPow (hC : C.rePos.Nonempty) :
    IsConnBelow 1 ↥(C.addPow a ha).rePos := by
  obtain ⟨v, hv⟩ := hC
  have hv : 0 < (C.f v).re := hv
  let R := (C.addPow a ha).rePos
  have join {x y : U × ℂ} (γ : I → U × ℂ) (hγ : Continuous γ) (h₀ : γ 0 = x) (h₁ : γ 1 = y)
      (h : ∀ t, γ t ∈ R) : JoinedIn R x y := ⟨⟨⟨γ, hγ⟩, h₀, h₁⟩, h⟩
  have hs (u : U) : Continuous fun t : I => C.scale t u :=
    C.continuous_scale.comp (g := fun p : ℝ × U => C.scale p.1 p.2) (f := fun t : I => ((t : ℝ), u))
      (by fun_prop)
  have hpow (t : I) : 0 ≤ (t : ℝ) ^ a ∧ (t : ℝ) ^ a ≤ 1 :=
    ⟨pow_nonneg t.2.1 _, pow_le_one₀ t.2.1 t.2.2⟩
  have conv {α β t : ℝ} (h₁ : 0 < α) (h₂ : 0 < α + β) (h : 0 ≤ t ∧ t ≤ 1) : 0 < α + t * β := by
    rcases h.1.eq_or_lt with h' | h'
    · rw [← h', zero_mul, add_zero]
      exact h₁
    · have := mul_pos h' h₂
      have := mul_nonneg (sub_nonneg.2 h.2) h₁.le
      nlinarith
  -- the points with `Re f(u) > 0`
  have case₁ (u : U) (z : ℂ) (hu : 0 < (C.f u).re) (h : 0 < (C.f u).re + (z ^ a).re) :
      JoinedIn R (C.o, 1) (u, z) := by
    have j₁ : JoinedIn R (u, 0) (u, z) := join (fun t => (u, ((t : ℝ) : ℂ) * z)) (by fun_prop)
      (by simp) (by simp) fun t => mem_rePos_addPow.2 (by
        rw [mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
        exact conv hu h (hpow t))
    have j₂ : JoinedIn R (u, 0) (u, 1) := join (fun t => (u, ((t : ℝ) : ℂ))) (by fun_prop)
      (by simp) (by simp) fun t => mem_rePos_addPow.2 (by
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
        exact add_pos_of_pos_of_nonneg hu (hpow t).1)
    have j₃ : JoinedIn R (C.o, 1) (u, 1) := join (fun t => (C.scale t u, 1))
      ((hs u).prodMk continuous_const) (by simp [C.scale_zero]) (by simp [C.scale_one])
      fun t => mem_rePos_addPow.2 (by
        rw [C.f_scale t.2.1, Complex.re_ofReal_mul, one_pow, Complex.one_re]
        exact add_pos_of_nonneg_of_pos (mul_nonneg t.2.1 hu.le) one_pos)
    exact (j₃.trans j₂.symm).trans j₁
  have main (p : U × ℂ) (hp : p ∈ R) : JoinedIn R (C.o, 1) p := by
    obtain ⟨u, z⟩ := p
    have hp : 0 < (C.f u).re + (z ^ a).re := mem_rePos_addPow.1 hp
    by_cases hu : 0 < (C.f u).re
    · exact case₁ u z hu hp
    · have hz : 0 < (z ^ a).re := by linarith
      have j₁ : JoinedIn R (C.o, z) (u, z) := join (fun t => (C.scale t u, z))
        ((hs u).prodMk continuous_const) (by simp [C.scale_zero]) (by simp [C.scale_one])
        fun t => mem_rePos_addPow.2 (by
          rw [C.f_scale t.2.1, Complex.re_ofReal_mul, add_comm]
          exact conv hz (by linarith) t.2)
      have j₂ : JoinedIn R (C.o, z) (v, z) := join (fun t => (C.scale t v, z))
        ((hs v).prodMk continuous_const) (by simp [C.scale_zero]) (by simp [C.scale_one])
        fun t => mem_rePos_addPow.2 (by
          rw [C.f_scale t.2.1, Complex.re_ofReal_mul]
          exact add_pos_of_nonneg_of_pos (mul_nonneg t.2.1 hv.le) hz)
      exact ((case₁ v z hv (by linarith)).trans j₂.symm).trans j₁
  have h₀ : ((C.o, 1) : U × ℂ) ∈ R := mem_rePos_addPow.2 (by simp [C.f_o])
  have : IsPathConnected R := ⟨_, h₀, fun {p} hp => main p hp⟩
  exact (isConnBelow_one_iff _).2 ⟨⟨⟨_, h₀⟩⟩, isPathConnected_iff_pathConnectedSpace.1 this⟩

/-! ### Brieskorn polynomials -/

/-- Maps of weighted cones that preserve the function. -/
def rePosHomeomorph {U V : Type} [TopologicalSpace U] [TopologicalSpace V] {C : WeightedCone U}
    {D : WeightedCone V} (e : U ≃ₜ V) (hf : ∀ u, D.f (e u) = C.f u) : ↥C.rePos ≃ₜ ↥D.rePos :=
  e.subtype fun u => by
    change 0 < (C.f u).re ↔ 0 < (D.f (e u)).re
    rw [hf]

variable {κ : Type} [Fintype κ]

/-- **`U(f)` with one coordinate split off.** -/
def splitRePos [DecidableEq κ] (a : κ → ℕ) (ha : ∀ i, 1 ≤ a i) (i₀ : κ) {n : ℕ} (hn : 1 ≤ n)
    (h : a i₀ = n) : ↥(brieskorn a ha).rePos ≃ₜ
      ↥((brieskorn (fun j : {j // j ≠ i₀} => a j.1) fun j => ha j.1).addPow n hn).rePos :=
  rePosHomeomorph (splitHomeomorph i₀) fun u => by
    subst h
    exact (add_comm _ _).trans (Brieskorn.sum_split i₀ u).symm

theorem nonempty_rePos_brieskorn [Nonempty κ] (a : κ → ℕ) (ha : ∀ i, 1 ≤ a i) :
    (brieskorn a ha).rePos.Nonempty := by
  refine ⟨WithLp.toLp 2 fun _ => 1, ?_⟩
  change 0 < (∑ i, (1 : ℂ) ^ a i).re
  simp [Fintype.card_pos]

/-- **The connectivity of `U(f)`**, `f = u₁^{a₁} + u₂^{a₂} + ∑ zⱼ²` with `m + 2` variables: the set
`U(f)` is `m`-connected. -/
theorem isConnBelow_rePos_brieskorn (m : ℕ) : ∀ {κ : Type} [Fintype κ] {a : κ → ℕ}
    (ha : ∀ i, 1 ≤ a i) {u v : κ}, u ≠ v → (∀ j, j ≠ u → j ≠ v → a j = 2) →
      Fintype.card κ = m + 2 → IsConnBelow (m + 1) ↥(brieskorn a ha).rePos := by
  classical
  induction m with
  | zero =>
    intro κ _ a ha u v huv _ hcard
    have : Nonempty {j // j ≠ u} := ⟨⟨v, huv.symm⟩⟩
    exact (IsConnBelow.homeomorph_iff (splitRePos a ha u (ha u) rfl) _).2
      (isConnBelow_rePos_addPow (nonempty_rePos_brieskorn _ _))
  | succ m ih =>
    intro κ _ a ha u v huv h₂ hcard
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, i₀ ∉ ({u, v} : Finset κ) := by
      by_contra! h
      have := Finset.card_le_card (fun i _ => h i : (Finset.univ : Finset κ) ⊆ {u, v})
      rw [Finset.card_univ, hcard] at this
      have := this.trans Finset.card_le_two
      omega
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hi₀
    refine (IsConnBelow.homeomorph_iff (splitRePos a ha i₀ one_le_two (h₂ i₀ hi₀.1 hi₀.2)) _).2
      (isConnBelow_rePos_addPow_two (ih (u := ⟨u, Ne.symm hi₀.1⟩) (v := ⟨v, Ne.symm hi₀.2⟩) _
        (fun h => huv (congrArg Subtype.val h))
        (fun j hj hj' => h₂ j.1 (fun h => hj (Subtype.ext h)) fun h => hj' (Subtype.ext h)) ?_))
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
    omega

end TopComb.WeightedCone
