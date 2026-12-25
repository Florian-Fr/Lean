module

public import TopComb.TransformationGroups.BrieskornVariety

/-!
# Rotations of the quadratic coordinates of a Brieskorn variety

The varieties `W_{p,q}^{4n+1} ⊂ S^{4n+3}`, `u^p + v^q + z₁² + ⋯ + z_{2n}² = 0`, and
`W_q^{4n-1} ⊂ S^{4n+1}`, `v^q + z₁² + ⋯ + z_{2n}² = 0`, of G. E. Bredon, *Introduction to Compact
Transformation Groups*, pp. 391-392, as the cases `a = (p, q)` and `a = (q)` of the variety
`∑ᵢ xᵢ^{aᵢ} + ∑ₖ (y_{k,0}² + y_{k,1}²) = 0`, `i ∈ κ`, `k < n`. The circle acts on it as the diagonal
subgroup of `SO(2)ⁿ ⊂ SO(2n)`: `c` rotates each pair `(y_{k,0}, y_{k,1})` by the angle of `c`.

* `TopComb.RotVariety`: the variety, with the coordinates `RotVariety.base` (the `xᵢ`) and
  `RotVariety.fib` (the `yₖ`), and the action of the circle;
* `TopComb.RotVariety.smul_eq_self_iff`: the action is semifree, with fixed set `y = 0`;
* the action of the `aᵢ`-th roots of unity on `xᵢ`, which commutes with the rotations;
* `TopComb.RotVariety.incl`: the equivariant embedding `W_q^{4n-1} → W_{p,q}^{4n+1}` onto `u = 0`.
-/

@[expose] public section

noncomputable section

open Set MulAction Topology

namespace TopComb

/-- **The Brieskorn variety with rotations** (Bredon, *Introduction to Compact Transformation
Groups*, pp. 391-392): the points `(x, y)` of the unit sphere of `ℂ^κ × (ℂ²)ⁿ` with
`∑ᵢ xᵢ^{aᵢ} + ∑ₖ (y_{k,0}² + y_{k,1}²) = 0`. -/
def RotVariety {κ : Type} [Fintype κ] [DecidableEq κ] (a : κ → ℕ) (n : ℕ) : Type :=
  Brieskorn (Sum.elim a fun _ : Fin n × Fin 2 => 2)

namespace RotVariety

variable {κ : Type} [Fintype κ] [DecidableEq κ] {a : κ → ℕ} {n : ℕ}

instance : TopologicalSpace (RotVariety a n) :=
  inferInstanceAs (TopologicalSpace (Brieskorn (Sum.elim a fun _ : Fin n × Fin 2 => 2)))

instance : T2Space (RotVariety a n) :=
  inferInstanceAs (T2Space (Brieskorn (Sum.elim a fun _ : Fin n × Fin 2 => 2)))

instance : CompactSpace (RotVariety a n) :=
  inferInstanceAs (CompactSpace (Brieskorn (Sum.elim a fun _ : Fin n × Fin 2 => 2)))

/-- The point of `ℂ^κ × (ℂ²)ⁿ`. -/
def val (w : RotVariety a n) : EuclideanSpace ℂ (κ ⊕ Fin n × Fin 2) := Subtype.val w

/-- **The coordinates `xᵢ`**; for `W_{p,q}` these are `u` and `v`. -/
def base (w : RotVariety a n) (i : κ) : ℂ := w.val (Sum.inl i)

/-- **The coordinates `y_{k,0}`, `y_{k,1}`**, the variables `z₁, …, z_{2n}` of the book. -/
def fib (w : RotVariety a n) (k : Fin n × Fin 2) : ℂ := w.val (Sum.inr k)

theorem continuous_val : Continuous (val : RotVariety a n → _) := continuous_subtype_val

@[fun_prop]
theorem continuous_base (i : κ) : Continuous fun w : RotVariety a n => w.base i :=
  (continuous_apply (Sum.inl i)).comp ((PiLp.continuous_ofLp 2 _).comp continuous_val)

@[fun_prop]
theorem continuous_fib (k : Fin n × Fin 2) : Continuous fun w : RotVariety a n => w.fib k :=
  (continuous_apply (Sum.inr k)).comp ((PiLp.continuous_ofLp 2 _).comp continuous_val)

@[ext]
theorem ext {w w' : RotVariety a n} (h : ∀ i, w.base i = w'.base i) (h' : ∀ k, w.fib k = w'.fib k) :
    w = w' :=
  Subtype.ext (PiLp.ext fun j => j.rec h h')

theorem norm_sq_add (w : RotVariety a n) : ∑ i, ‖w.base i‖ ^ 2 + ∑ k, ‖w.fib k‖ ^ 2 = 1 := by
  have h := congrArg (· ^ 2) (Brieskorn.norm_eq_one w)
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, one_pow] at h
  exact h

theorem sum_add (w : RotVariety a n) : ∑ i, w.base i ^ a i + ∑ k, w.fib k ^ 2 = 0 := by
  have h := Brieskorn.sum_pow_eq_zero w
  rw [Fintype.sum_sum_type] at h
  exact h

/-- The point with given coordinates. -/
def mk (x : κ → ℂ) (y : Fin n × Fin 2 → ℂ) (h : ∑ i, ‖x i‖ ^ 2 + ∑ k, ‖y k‖ ^ 2 = 1)
    (h' : ∑ i, x i ^ a i + ∑ k, y k ^ 2 = 0) : RotVariety a n :=
  ⟨WithLp.toLp 2 (Sum.elim x y), by
    refine ⟨(sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_, ?_⟩
    · rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, one_pow]
      exact h
    · rw [Fintype.sum_sum_type]
      exact h'⟩

theorem continuous_mk {T : Type*} [TopologicalSpace T] {x : T → κ → ℂ}
    {y : T → Fin n × Fin 2 → ℂ} (hx : ∀ i, Continuous fun t => x t i)
    (hy : ∀ k, Continuous fun t => y t k) (h : ∀ t, ∑ i, ‖x t i‖ ^ 2 + ∑ k, ‖y t k‖ ^ 2 = 1)
    (h' : ∀ t, ∑ i, x t i ^ a i + ∑ k, y t k ^ 2 = 0) :
    Continuous fun t => (mk (x t) (y t) (h t) (h' t) : RotVariety a n) :=
  ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => j.rec hx hy)).subtype_mk _

/-! ### The rotations -/

/-- The rotation of the pairs `(y_{k,0}, y_{k,1})` by `c`. -/
def rotate (c : ℂ) (y : Fin n × Fin 2 → ℂ) (k : Fin n × Fin 2) : ℂ :=
  ![c.re * y (k.1, 0) - c.im * y (k.1, 1), c.im * y (k.1, 0) + c.re * y (k.1, 1)] k.2

theorem re_sq_add_im_sq (c : Circle) : (c : ℂ).re ^ 2 + (c : ℂ).im ^ 2 = 1 := by
  have h := Complex.sq_norm (c : ℂ)
  rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at h
  linarith

theorem sum_norm_rotate (c : Circle) (y : Fin n × Fin 2 → ℂ) :
    ∑ k, ‖rotate (c : ℂ) y k‖ ^ 2 = ∑ k, ‖y k‖ ^ 2 := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [rotate, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.sq_norm,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  linear_combination ((y (k, 0)).re ^ 2 + (y (k, 0)).im ^ 2 + (y (k, 1)).re ^ 2 +
    (y (k, 1)).im ^ 2) * re_sq_add_im_sq c

theorem sum_sq_rotate (c : Circle) (y : Fin n × Fin 2 → ℂ) :
    ∑ k, rotate (c : ℂ) y k ^ 2 = ∑ k, y k ^ 2 := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [rotate, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h : ((c : ℂ).re : ℂ) ^ 2 + ((c : ℂ).im : ℂ) ^ 2 = 1 := by exact_mod_cast re_sq_add_im_sq c
  linear_combination (y (k, 0) ^ 2 + y (k, 1) ^ 2) * h

/-- **The action of the circle** by the diagonal subgroup of `SO(2)ⁿ` on the coordinates `y`
(Bredon, *Introduction to Compact Transformation Groups*, p. 391). -/
instance : MulAction Circle (RotVariety a n) where
  smul c w := mk w.base (rotate c w.fib) (by rw [sum_norm_rotate, norm_sq_add])
    (by rw [sum_sq_rotate, sum_add])
  one_smul w := ext (fun _ => rfl) fun ⟨k, j⟩ => by
    change rotate _ _ _ = _
    fin_cases j <;> simp [rotate]
  mul_smul c d w := ext (fun _ => rfl) fun ⟨k, j⟩ => by
    change rotate _ _ _ = rotate _ (rotate _ _) _
    fin_cases j <;> simp [rotate] <;> ring

@[simp]
theorem base_smul (c : Circle) (w : RotVariety a n) (i : κ) : (c • w).base i = w.base i := rfl

theorem fib_smul (c : Circle) (w : RotVariety a n) : (c • w).fib = rotate c w.fib := rfl

instance : ContinuousSMul Circle (RotVariety a n) :=
  ⟨continuous_mk (x := fun t : Circle × RotVariety a n => t.2.base)
    (y := fun t => rotate t.1 t.2.fib) (fun i => (continuous_base i).comp continuous_snd)
    (fun ⟨k, j⟩ => by
      have h1 : Continuous fun t : Circle × RotVariety a n => (((t.1 : ℂ).re : ℝ) : ℂ) := by
        fun_prop
      have h2 : Continuous fun t : Circle × RotVariety a n => (((t.1 : ℂ).im : ℝ) : ℂ) := by
        fun_prop
      have h3 : ∀ j, Continuous fun t : Circle × RotVariety a n => t.2.fib (k, j) := fun j =>
        (continuous_fib _).comp continuous_snd
      fin_cases j
      exacts [(h1.mul (h3 0)).sub (h2.mul (h3 1)), (h2.mul (h3 0)).add (h1.mul (h3 1))]) _ _⟩

/-- **The action is semifree with fixed set `y = 0`** (Bredon, *Introduction to Compact
Transformation Groups*, p. 391): `c ≠ 1` fixes exactly the points with `y = 0`. -/
theorem smul_eq_self_iff {c : Circle} (hc : c ≠ 1) (w : RotVariety a n) :
    c • w = w ↔ ∀ k, w.fib k = 0 := by
  refine ⟨fun h => ?_, fun h => ext (fun _ => rfl) fun ⟨k, j⟩ => ?_⟩
  · have hc' : ((c : ℂ).re - 1) ^ 2 + (c : ℂ).im ^ 2 ≠ 0 := fun h0 => hc (Circle.ext (by
      have h1 : (c : ℂ).re - 1 = 0 := by
        nlinarith [sq_nonneg ((c : ℂ).re - 1), sq_nonneg (c : ℂ).im]
      have h2 : (c : ℂ).im = 0 := by nlinarith [sq_nonneg ((c : ℂ).re - 1), sq_nonneg (c : ℂ).im]
      exact Complex.ext (by simpa using sub_eq_zero.1 h1) (by simpa using h2)))
    have hc'' : (((c : ℂ).re : ℂ) - 1) ^ 2 + ((c : ℂ).im : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hc'
    rintro ⟨k, j⟩
    have h0 : ((c : ℂ).re : ℂ) * w.fib (k, 0) - (c : ℂ).im * w.fib (k, 1) = w.fib (k, 0) :=
      congrArg (fun w => w.fib (k, 0)) h
    have h1 : ((c : ℂ).im : ℂ) * w.fib (k, 0) + (c : ℂ).re * w.fib (k, 1) = w.fib (k, 1) :=
      congrArg (fun w => w.fib (k, 1)) h
    fin_cases j
    · change w.fib (k, 0) = 0
      refine (mul_eq_zero.1 ?_).resolve_left hc''
      linear_combination (((c : ℂ).re : ℂ) - 1) * h0 + ((c : ℂ).im : ℂ) * h1
    · change w.fib (k, 1) = 0
      refine (mul_eq_zero.1 ?_).resolve_left hc''
      linear_combination (((c : ℂ).re : ℂ) - 1) * h1 - ((c : ℂ).im : ℂ) * h0
  · change rotate _ _ _ = _
    fin_cases j <;> simp [rotate, h]

/-! ### The roots of unity -/

/-- **The group `ℤ_{aᵢ}`** of the `aᵢ`-th roots of unity, acting on `xᵢ`. -/
abbrev Roots (a : κ → ℕ) (n : ℕ) (i : κ) : Type :=
  Brieskorn.CoordRoots (Sum.elim a fun _ : Fin n × Fin 2 => 2) (Sum.inl i)

instance (i : κ) [h : NeZero (a i)] :
    NeZero ((Sum.elim a fun _ : Fin n × Fin 2 => 2) (Sum.inl i)) := h

variable (i : κ) [NeZero (a i)]

/-- **The action of `ℤ_{aᵢ}`** by multiplication of `xᵢ` with the roots of unity (Bredon,
*Introduction to Compact Transformation Groups*, p. 392). -/
instance : MulAction (Roots a n i) (RotVariety a n) :=
  inferInstanceAs (MulAction (Roots a n i) (Brieskorn (Sum.elim a fun _ : Fin n × Fin 2 => 2)))

theorem base_roots_smul (ζ : Roots a n i) (w : RotVariety a n) (j : κ) :
    (ζ • w).base j = if j = i then ζ.val * w.base j else w.base j := by
  refine (Brieskorn.coordRoots_smul_coe_apply ζ _ _).trans ?_
  simp only [Sum.inl.injEq]
  rfl

@[simp]
theorem fib_roots_smul (ζ : Roots a n i) (w : RotVariety a n) (k : Fin n × Fin 2) :
    (ζ • w).fib k = w.fib k := by
  refine (Brieskorn.coordRoots_smul_coe_apply ζ _ _).trans ?_
  simp only [reduceCtorEq, ↓reduceIte]
  rfl

theorem continuous_roots_smul (ζ : Roots a n i) :
    Continuous fun w : RotVariety a n => ζ • w :=
  ((Brieskorn.continuous_coordMul (Sum.inl i) ζ.val).comp continuous_val).subtype_mk _

/-- The two actions commute. -/
instance : SMulCommClass (Roots a n i) Circle (RotVariety a n) :=
  ⟨fun ζ c w => ext (fun j => by rw [base_roots_smul, base_smul, base_smul, base_roots_smul])
    fun k => by
      rw [fib_roots_smul, fib_smul, fib_smul]
      exact congrArg (rotate _ · k) (funext fun k => (fib_roots_smul i ζ w k).symm)⟩

/-! ### The subvariety `u = 0` -/

/-- **The embedding `W_q^{4n-1} → W_{p,q}^{4n+1}`**, `(v, z) ↦ (0, v, z)` (Bredon, *Introduction to
Compact Transformation Groups*, p. 392). -/
def incl {p q : ℕ} (hp : p ≠ 0) (w : RotVariety (fun _ : Unit => q) n) : RotVariety ![p, q] n :=
  mk ![0, w.base ()] w.fib (by simpa using w.norm_sq_add) (by simpa [hp] using w.sum_add)

theorem continuous_incl {p q : ℕ} (hp : p ≠ 0) :
    Continuous (incl hp : RotVariety (fun _ : Unit => q) n → RotVariety ![p, q] n) :=
  continuous_mk (fun i => by fin_cases i; exacts [continuous_const, continuous_base ()])
    continuous_fib _ _

theorem incl_smul {p q : ℕ} (hp : p ≠ 0) (c : Circle) (w : RotVariety (fun _ : Unit => q) n) :
    incl hp (c • w) = c • incl hp w := rfl

theorem incl_injective {p q : ℕ} (hp : p ≠ 0) :
    Function.Injective (incl hp : RotVariety (fun _ : Unit => q) n → RotVariety ![p, q] n) :=
  fun _ _ h => ext (fun _ => congrArg (fun w => w.base 1) h) fun k => congrArg (fun w => w.fib k) h

theorem exists_incl_eq {p q : ℕ} (hp : p ≠ 0) {w : RotVariety ![p, q] n} (hw : w.base 0 = 0) :
    ∃ w', incl hp w' = w :=
  ⟨mk (fun _ => w.base 1) w.fib (by simpa [hw] using w.norm_sq_add)
    (by simpa [hw, hp] using w.sum_add), ext (fun j => by fin_cases j; exacts [hw.symm, rfl])
      fun _ => rfl⟩

end RotVariety

end TopComb
