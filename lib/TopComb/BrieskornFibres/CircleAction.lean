module

public import TopComb.BrieskornFibres.SmoothStructure
public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

@[expose] public section

/-!
# Circle actions on Brieskorn fibres

Let `a` be exponents on `κ`, extended by the exponent `2` for `r` pairs of further coordinates. The
circle acts by rotation of the `r` pairs. The sum `z² + w²` and the norm
are invariant under a rotation of `(z, w)`, so the circle acts on the compact fibre
`TopComb.BrieskornFibres.CircleFibre a r` and on its boundary, the Brieskorn manifold
`TopComb.BrieskornFibres.CircleBoundary a r`.

* The action is smooth, and the inclusion of the boundary is equivariant
  (`TopComb.BrieskornFibres.circleIncl_smul`).
* The action is semifree: each isotropy group is trivial or the circle
  (`TopComb.BrieskornFibres.CircleFibre.eq_one_or_mem_fixedPoints`).
* The fixed points are the points with vanishing pair coordinates. They form the image of the
  fibre `CircleFibre a 0` without pair coordinates under the smooth closed embedding
  `TopComb.BrieskornFibres.CircleFibre.fixedIncl`; the same holds on the boundary.
-/

noncomputable section

open Set Function Module Filter Topology TauCeti Manifold MulAction

open scoped ContDiff Manifold ComplexConjugate

namespace TopComb.BrieskornFibres

open Brieskorn

variable {κ : Type} [Fintype κ] {r : ℕ}

/-! ### Rotation of pairs of coordinates -/

/-- **The space `ℂ^κ × (ℂ²)^r`** of points with `r` pairs of coordinates. -/
abbrev Coord (κ : Type) (r : ℕ) : Type := EuclideanSpace ℂ (κ ⊕ Fin r × Fin 2)

/-- **The rotation** of the `r` pairs. -/
def rot (c : ℂ) (x : Coord κ r) : Coord κ r :=
  WithLp.toLp 2 (Sum.elim (fun k => x (.inl k)) fun p =>
    if p.2 = 0 then (c.re : ℂ) * x (.inr (p.1, 0)) - c.im * x (.inr (p.1, 1))
    else (c.im : ℂ) * x (.inr (p.1, 0)) + c.re * x (.inr (p.1, 1)))

omit [Fintype κ] in
@[simp]
theorem rot_inl (c : ℂ) (x : Coord κ r) (k : κ) :
    rot c x (.inl k) = x (.inl k) := rfl

omit [Fintype κ] in
@[simp]
theorem rot_inr_zero (c : ℂ) (x : Coord κ r) (i : Fin r) :
    rot c x (.inr (i, 0)) = c.re * x (.inr (i, 0)) - c.im * x (.inr (i, 1)) := rfl

omit [Fintype κ] in
@[simp]
theorem rot_inr_one (c : ℂ) (x : Coord κ r) (i : Fin r) :
    rot c x (.inr (i, 1)) = c.im * x (.inr (i, 0)) + c.re * x (.inr (i, 1)) := rfl

omit [Fintype κ] in
/-- Points are equal if their coordinates are. -/
theorem ext_coord {x y : Coord κ r} (h : ∀ k, x (.inl k) = y (.inl k))
    (h₀ : ∀ i, x (.inr (i, 0)) = y (.inr (i, 0))) (h₁ : ∀ i, x (.inr (i, 1)) = y (.inr (i, 1))) :
    x = y := by
  ext j
  rcases j with k | ⟨i, l⟩
  · exact h k
  · fin_cases l
    · exact h₀ i
    · exact h₁ i

omit [Fintype κ] in
theorem rot_one (x : Coord κ r) : rot 1 x = x :=
  ext_coord (fun _ => rfl) (fun _ => by simp) fun _ => by simp

omit [Fintype κ] in
theorem rot_mul (c d : ℂ) (x : Coord κ r) :
    rot (c * d) x = rot c (rot d x) := by
  refine ext_coord (fun _ => rfl) (fun _ => ?_) fun _ => ?_
  · simp only [rot_inr_zero, rot_inr_one, Complex.mul_re, Complex.mul_im]
    push_cast
    ring
  · simp only [rot_inr_zero, rot_inr_one, Complex.mul_re, Complex.mul_im]
    push_cast
    ring

theorem contDiff_rot : ContDiff ℝ ∞ fun p : ℂ × Coord κ r =>
    rot p.1 p.2 := by
  have h (j : κ ⊕ Fin r × Fin 2) :
      ContDiff ℝ ∞ fun p : ℂ × Coord κ r => p.2 j :=
    (((EuclideanSpace.proj j : Coord κ r →L[ℂ] ℂ).restrictScalars
      ℝ).contDiff).comp contDiff_snd
  have hre : ContDiff ℝ ∞ fun p : ℂ × Coord κ r => (p.1.re : ℂ) :=
    (Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff).comp contDiff_fst
  have him : ContDiff ℝ ∞ fun p : ℂ × Coord κ r => (p.1.im : ℂ) :=
    (Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff).comp contDiff_fst
  refine contDiff_piLp' 2 fun j => ?_
  rcases j with k | ⟨i, l⟩
  · exact h _
  · fin_cases l
    · exact (hre.mul (h _)).sub (him.mul (h _))
    · exact (him.mul (h _)).add (hre.mul (h _))

/-- The sum over the pairs of coordinates. -/
theorem sum_coord {M : Type*} [AddCommMonoid M] (f : κ ⊕ Fin r × Fin 2 → M) :
    ∑ j, f j = ∑ k, f (.inl k) + ∑ i, (f (.inr (i, 0)) + f (.inr (i, 1))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp_rw [Fin.sum_univ_two]

theorem norm_rot {c : ℂ} (hc : ‖c‖ = 1) (x : Coord κ r) :
    ‖rot c x‖ = ‖x‖ := by
  have hc' : c.re ^ 2 + c.im ^ 2 = 1 := by
    rw [← one_pow 2, ← hc, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, sum_coord, sum_coord]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => ?_)
  rw [rot_inr_zero, rot_inr_one]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  linear_combination ((x (.inr (i, 0))).re ^ 2 + (x (.inr (i, 0))).im ^ 2 +
    (x (.inr (i, 1))).re ^ 2 + (x (.inr (i, 1))).im ^ 2) * hc'

variable (a : κ → ℕ)

variable (r) in
/-- **The exponents** `a`, followed by `2 r` entries `2`. -/
def pairExp : κ ⊕ Fin r × Fin 2 → ℕ := Sum.elim a fun _ => 2

instance [∀ k, NeZero (a k)] (j : κ ⊕ Fin r × Fin 2) : NeZero (pairExp r a j) :=
  match j with
  | .inl k => inferInstanceAs (NeZero (a k))
  | .inr _ => inferInstanceAs (NeZero 2)

variable {a}

theorem poly_rot {c : ℂ} (hc : ‖c‖ = 1) (x : Coord κ r) :
    poly (pairExp r a) (rot c x) = poly (pairExp r a) x := by
  have hc' : (c.re : ℂ) ^ 2 + (c.im : ℂ) ^ 2 = 1 := by
    have : c.re ^ 2 + c.im ^ 2 = 1 := by
      rw [← one_pow 2, ← hc, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    exact_mod_cast this
  rw [poly, poly, sum_coord, sum_coord]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => ?_)
  change rot c x (.inr (i, 0)) ^ 2 + rot c x (.inr (i, 1)) ^ 2 =
    x (.inr (i, 0)) ^ 2 + x (.inr (i, 1)) ^ 2
  rw [rot_inr_zero, rot_inr_one]
  linear_combination (x (.inr (i, 0)) ^ 2 + x (.inr (i, 1)) ^ 2) * hc'

omit [Fintype κ] in
/-- **The fixed vectors of a rotation** different from the identity have vanishing pair
coordinates. -/
theorem eq_zero_of_rot_eq {c : ℂ} (hc : c ≠ 1) (hc₁ : ‖c‖ = 1)
    {x : Coord κ r} (h : rot c x = x) (p : Fin r × Fin 2) :
    x (.inr p) = 0 := by
  have hc' : c.re ^ 2 + c.im ^ 2 = 1 := by
    rw [← one_pow 2, ← hc₁, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hre : c.re ≠ 1 := fun h1 => hc (Complex.ext h1 (by
    rw [h1] at hc'
    exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)))
  have hd : ((c.re - 1) ^ 2 + c.im ^ 2 : ℂ) ≠ 0 := by
    have : (c.re - 1) ^ 2 + c.im ^ 2 ≠ 0 := by
      have h2 : (c.re - 1) ^ 2 + c.im ^ 2 = 2 * (1 - c.re) := by linear_combination hc'
      rw [h2]
      exact mul_ne_zero two_ne_zero (sub_ne_zero.2 hre.symm)
    exact_mod_cast this
  obtain ⟨i, l⟩ := p
  have h₀ := congrArg (fun y : Coord κ r => y (.inr (i, 0))) h
  have h₁ := congrArg (fun y : Coord κ r => y (.inr (i, 1))) h
  simp only [rot_inr_zero, rot_inr_one] at h₀ h₁
  fin_cases l
  · refine (mul_eq_zero.1 (?_ : _ * x (.inr (i, 0)) = 0)).resolve_left hd
    linear_combination (c.re - 1 : ℂ) * h₀ + (c.im : ℂ) * h₁
  · refine (mul_eq_zero.1 (?_ : _ * x (.inr (i, 1)) = 0)).resolve_left hd
    linear_combination (c.re - 1 : ℂ) * h₁ - (c.im : ℂ) * h₀

omit [Fintype κ] in
theorem rot_eq_self {x : Coord κ r} (h : ∀ p, x (.inr p) = 0) (c : ℂ) :
    rot c x = x :=
  ext_coord (fun _ => rfl) (fun _ => by simp [h]) fun _ => by simp [h]

/-! ### The action on the fibre and on its boundary -/

/-- **The compact fibre of `∑ x_k^{a_k} + ∑ (zᵢ² + wᵢ²)`** with the circle action that rotates the
`r` pairs `(zᵢ, wᵢ)`. -/
def CircleFibre (a : κ → ℕ) (r : ℕ) : Type := Fibre (pairExp r a)

/-- **The Brieskorn manifold of `∑ x_k^{a_k} + ∑ (zᵢ² + wᵢ²)`** with the circle action that rotates
the `r` pairs `(zᵢ, wᵢ)`. -/
def CircleBoundary [DecidableEq κ] (a : κ → ℕ) (r : ℕ) : Type := Brieskorn (pairExp r a)

namespace CircleFibre

instance : TopologicalSpace (CircleFibre a r) := inferInstanceAs (TopologicalSpace (Fibre _))
instance : T2Space (CircleFibre a r) := inferInstanceAs (T2Space (Fibre _))
instance : CompactSpace (CircleFibre a r) := inferInstanceAs (CompactSpace (Fibre _))

/-- The point of `ℂ^ι` of a point of the fibre. -/
def val (x : CircleFibre a r) : Coord κ r := Fibre.val x

theorem ext {x y : CircleFibre a r} (h : x.val = y.val) : x = y := Fibre.ext h

theorem isEmbedding_val : IsEmbedding (val : CircleFibre a r → _) := Fibre.isEmbedding_val

instance : MulAction Circle (CircleFibre a r) where
  smul c x := Fibre.mk (rot c x.val) (by
    rw [mem_openFibre, poly_rot c.norm_coe, norm_rot c.norm_coe]
    exact Fibre.poly_eq x) (by
    rw [norm_rot c.norm_coe]
    exact Fibre.norm_sq_le x)
  one_smul x := ext (rot_one x.val)
  mul_smul c d x := ext (rot_mul c d x.val)

@[simp]
theorem val_smul (c : Circle) (x : CircleFibre a r) : (c • x).val = rot c x.val := rfl

/-- **The fixed points** are the points with vanishing pair coordinates. -/
theorem mem_fixedPoints_iff {x : CircleFibre a r} :
    x ∈ MulAction.fixedPoints Circle (CircleFibre a r) ↔ ∀ p, x.val (.inr p) = 0 := by
  refine ⟨fun h => ?_, fun h c => ext (rot_eq_self h c)⟩
  have h₁ : (-1 : ℂ) ≠ 1 := by norm_num
  have h₂ := congrArg val (h (-1))
  exact eq_zero_of_rot_eq h₁ (by simp) (by simpa using h₂)

/-- **The action is semifree**: an element `c ≠ 1` of the circle fixes only the points that are
fixed by the whole circle. -/
theorem eq_one_or_mem_fixedPoints {c : Circle} {x : CircleFibre a r} (h : c • x = x) :
    c = 1 ∨ x ∈ MulAction.fixedPoints Circle (CircleFibre a r) := by
  by_cases hc : c = 1
  · exact .inl hc
  · exact .inr (mem_fixedPoints_iff.2 (eq_zero_of_rot_eq
      (fun h => hc (Circle.coe_eq_one.1 h)) c.norm_coe (congrArg val h)))

end CircleFibre

namespace CircleBoundary

variable [DecidableEq κ]

instance : TopologicalSpace (CircleBoundary a r) :=
  inferInstanceAs (TopologicalSpace (Brieskorn _))
instance : T2Space (CircleBoundary a r) := inferInstanceAs (T2Space (Brieskorn _))
instance : CompactSpace (CircleBoundary a r) := inferInstanceAs (CompactSpace (Brieskorn _))

/-- The point of `ℂ^ι` of a point of the Brieskorn manifold. -/
def val (x : CircleBoundary a r) : Coord κ r := Subtype.val x

theorem ext {x y : CircleBoundary a r} (h : x.val = y.val) : x = y := Subtype.ext h

theorem isEmbedding_val : IsEmbedding (val : CircleBoundary a r → _) := IsEmbedding.subtypeVal

instance : MulAction Circle (CircleBoundary a r) where
  smul c x := ⟨rot c x.val, (norm_rot c.norm_coe _).trans x.2.1,
    (poly_rot c.norm_coe _).trans x.2.2⟩
  one_smul x := ext (rot_one x.val)
  mul_smul c d x := ext (rot_mul c d x.val)

@[simp]
theorem val_smul (c : Circle) (x : CircleBoundary a r) : (c • x).val = rot c x.val := rfl

/-- **The fixed points** are the points with vanishing pair coordinates. -/
theorem mem_fixedPoints_iff {x : CircleBoundary a r} :
    x ∈ MulAction.fixedPoints Circle (CircleBoundary a r) ↔ ∀ p, x.val (.inr p) = 0 := by
  refine ⟨fun h => ?_, fun h c => ext (rot_eq_self h c)⟩
  have h₁ : (-1 : ℂ) ≠ 1 := by norm_num
  have h₂ := congrArg val (h (-1))
  exact eq_zero_of_rot_eq h₁ (by simp) (by simpa using h₂)

/-- **The action is semifree**: an element `c ≠ 1` of the circle fixes only the points that are
fixed by the whole circle. -/
theorem eq_one_or_mem_fixedPoints {c : Circle} {x : CircleBoundary a r} (h : c • x = x) :
    c = 1 ∨ x ∈ MulAction.fixedPoints Circle (CircleBoundary a r) := by
  by_cases hc : c = 1
  · exact .inl hc
  · exact .inr (mem_fixedPoints_iff.2 (eq_zero_of_rot_eq
      (fun h => hc (Circle.coe_eq_one.1 h)) c.norm_coe (congrArg val h)))

end CircleBoundary

/-- **The inclusion of the boundary.** -/
def circleIncl [DecidableEq κ] (x : CircleBoundary a r) : CircleFibre a r := boundaryIncl x

@[simp]
theorem val_circleIncl [DecidableEq κ] (x : CircleBoundary a r) : (circleIncl x).val = x.val := rfl

/-- **The inclusion of the boundary is equivariant.** -/
theorem circleIncl_smul [DecidableEq κ] (c : Circle) (x : CircleBoundary a r) :
    circleIncl (c • x) = c • circleIncl x := rfl

section Smooth

variable {n : ℕ} [ha : ∀ k, NeZero (a k)] [hn : Fact (2 * Fintype.card (κ ⊕ Fin r × Fin 2) = n + 3)]

instance : ChartedSpace (EuclideanHalfSpace (n + 1)) (CircleFibre a r) :=
  inferInstanceAs (ChartedSpace _ (Fibre (pairExp r a)))

instance : IsManifold (𝓡∂ (n + 1)) ∞ (CircleFibre a r) :=
  inferInstanceAs (IsManifold _ _ (Fibre (pairExp r a)))

instance : IsManifold (𝓡∂ (n + 1)) 1 (CircleFibre a r) := .of_le (n := ∞) (by simp)

theorem CircleFibre.contMDiff_val :
    ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, Coord κ r) ∞ (val : CircleFibre a r → _) :=
  Fibre.contMDiff_val (a := pairExp r a)

/-- **Maps into the compact fibre** are smooth if and only if they are smooth as maps into
`ℂ^ι`. -/
theorem CircleFibre.contMDiff_iff {E' H M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H] {I : ModelWithCorners ℝ E' H} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → CircleFibre a r} :
    ContMDiff I (𝓡∂ (n + 1)) ∞ f ↔ ContMDiff I 𝓘(ℝ, Coord κ r) ∞ fun x => (f x).val :=
  contMDiff_fibre_iff (a := pairExp r a)

attribute [local instance] finrank_real_complex_fact'

/-- **The circle action on the compact fibre is smooth.** -/
instance : ContMDiffSMul (𝓡 1) (𝓡∂ (n + 1)) ∞ Circle (CircleFibre a r) where
  contMDiff_smul := CircleFibre.contMDiff_iff.2 (contDiff_rot.contMDiff.comp
    (((contMDiff_coe_sphere (n := 1) (E := ℂ)).comp contMDiff_fst).prodMk_space
      (CircleFibre.contMDiff_val.comp contMDiff_snd)))

variable [DecidableEq κ]

instance : ChartedSpace (EuclideanSpace ℝ (Fin n)) (CircleBoundary a r) :=
  inferInstanceAs (ChartedSpace _ (Brieskorn (pairExp r a)))

instance : IsManifold (𝓡 n) ∞ (CircleBoundary a r) :=
  inferInstanceAs (IsManifold _ _ (Brieskorn (pairExp r a)))

theorem CircleBoundary.contMDiff_val :
    ContMDiff (𝓡 n) 𝓘(ℝ, Coord κ r) ∞ (val : CircleBoundary a r → _) :=
  contMDiff_coe (a := pairExp r a)

/-- **Maps into the Brieskorn manifold** are smooth if and only if they are smooth as maps into
`ℂ^ι`. -/
theorem CircleBoundary.contMDiff_iff {E' H M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H] {I : ModelWithCorners ℝ E' H} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → CircleBoundary a r} :
    ContMDiff I (𝓡 n) ∞ f ↔ ContMDiff I 𝓘(ℝ, Coord κ r) ∞ fun x => (f x).val :=
  Brieskorn.contMDiff_iff (a := pairExp r a)

/-- **The circle action on the Brieskorn manifold is smooth.** -/
instance : ContMDiffSMul (𝓡 1) (𝓡 n) ∞ Circle (CircleBoundary a r) where
  contMDiff_smul := CircleBoundary.contMDiff_iff.2 (contDiff_rot.contMDiff.comp
    (((contMDiff_coe_sphere (n := 1) (E := ℂ)).comp contMDiff_fst).prodMk_space
      (CircleBoundary.contMDiff_val.comp contMDiff_snd)))

theorem isSmoothEmbedding_circleIncl :
    IsSmoothEmbedding (𝓡 n) (𝓡∂ (n + 1)) ∞ (circleIncl : CircleBoundary a r → CircleFibre a r) :=
  isSmoothEmbedding_boundaryIncl (a := pairExp r a)

theorem range_circleIncl :
    range (circleIncl : CircleBoundary a r → _) = (𝓡∂ (n + 1)).boundary (CircleFibre a r) :=
  range_boundaryIncl (a := pairExp r a)

end Smooth

/-! ### The fixed set -/

/-- **The inclusion `x ↦ (x, 0)`** of the space without pair coordinates. -/
def extendZero (κ : Type) (r : ℕ) : Coord κ 0 →L[ℝ] Coord κ r :=
  { toFun x := WithLp.toLp 2 (Sum.elim (fun k => x (.inl k)) fun _ => 0)
    map_add' _ _ := ext_coord (fun _ => rfl) (fun _ => (add_zero _).symm)
      fun _ => (add_zero _).symm
    map_smul' c _ := ext_coord (fun _ => rfl) (fun _ => (smul_zero (c : ℝ)).symm)
      fun _ => (smul_zero (c : ℝ)).symm
    cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => match j with
      | .inl k => (EuclideanSpace.proj (𝕜 := ℂ) (Sum.inl k : κ ⊕ Fin 0 × Fin 2)).continuous
      | .inr _ => continuous_const) }

omit [Fintype κ] in
@[simp]
theorem extendZero_inl (x : Coord κ 0) (k : κ) : extendZero κ r x (.inl k) = x (.inl k) := rfl

omit [Fintype κ] in
@[simp]
theorem extendZero_inr (x : Coord κ 0) (p : Fin r × Fin 2) : extendZero κ r x (.inr p) = 0 := rfl

omit [Fintype κ] in
theorem injective_extendZero : Injective (extendZero κ r) := fun _ _ h =>
  ext_coord (fun k => congrArg (fun z : Coord κ r => z (.inl k)) h) (fun i => i.elim0)
    fun i => i.elim0

theorem norm_extendZero (x : Coord κ 0) : ‖extendZero κ r x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp

theorem poly_extendZero (x : Coord κ 0) :
    poly (pairExp r a) (extendZero κ r x) = poly (pairExp 0 a) x := by
  rw [poly, poly, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [pairExp]

theorem topExp_pairExp (r : ℕ) : topExp (pairExp r a) = max 2 (Finset.univ.sup a) := by
  refine le_antisymm (max_le (le_max_left _ _) (Finset.sup_le fun j _ => ?_))
    (max_le (le_max_left _ _) (Finset.sup_le fun k _ => le_topExp (a := pairExp r a) (.inl k)))
  rcases j with k | p
  · exact (Finset.le_sup (f := a) (Finset.mem_univ k)).trans (le_max_right _ _)
  · exact le_max_left _ _

omit [Fintype κ] in
/-- A point with vanishing pair coordinates is in the image of `x ↦ (x, 0)`. -/
theorem exists_extendZero_eq {x : Coord κ r} (h : ∀ p, x (.inr p) = 0) :
    ∃ y, extendZero κ r y = x :=
  ⟨WithLp.toLp 2 (Sum.elim (fun k => x (.inl k)) fun p => p.1.elim0),
    ext_coord (fun _ => rfl) (fun _ => (h _).symm) fun _ => (h _).symm⟩

namespace CircleFibre

/-- **The inclusion of the fibre without pair coordinates.** -/
def fixedIncl (r : ℕ) (x : CircleFibre a 0) : CircleFibre a r :=
  Fibre.mk (extendZero κ r x.val) (by
    rw [mem_openFibre, poly_extendZero, norm_extendZero, topExp_pairExp, ← topExp_pairExp 0]
    exact Fibre.poly_eq x) (by
    rw [norm_extendZero]
    exact Fibre.norm_sq_le x)

@[simp]
theorem val_fixedIncl (x : CircleFibre a 0) : (fixedIncl r x).val = extendZero κ r x.val := rfl

theorem injective_fixedIncl : Injective (fixedIncl r : CircleFibre a 0 → _) := fun _ _ h =>
  ext (injective_extendZero (congrArg val h))

theorem continuous_fixedIncl : Continuous (fixedIncl r : CircleFibre a 0 → _) :=
  isEmbedding_val.continuous_iff.2 ((extendZero κ r).continuous.comp isEmbedding_val.continuous)

/-- **The fixed set is the image of the fibre without pair coordinates.** -/
theorem range_fixedIncl :
    range (fixedIncl r : CircleFibre a 0 → _) = MulAction.fixedPoints Circle (CircleFibre a r) := by
  ext x
  rw [mem_fixedPoints_iff]
  refine ⟨fun ⟨y, hy⟩ p => hy ▸ rfl, fun h => ?_⟩
  obtain ⟨y, hy⟩ := exists_extendZero_eq h
  refine ⟨Fibre.mk y ?_ ?_, ext hy⟩
  · have hx := Fibre.poly_eq x
    change poly _ x.val = ((1 - (‖x.val‖ ^ 2) ^ _ : ℝ) : ℂ) at hx
    rw [← hy, poly_extendZero, norm_extendZero, topExp_pairExp, ← topExp_pairExp 0] at hx
    exact mem_openFibre.2 hx
  · have hx := Fibre.norm_sq_le x
    change ‖x.val‖ ^ 2 ≤ 1 at hx
    rwa [← hy, norm_extendZero] at hx

/-- The circle acts trivially on the fibre without pair coordinates. -/
theorem smul_eq_self (c : Circle) (x : CircleFibre a 0) : c • x = x :=
  ext (rot_eq_self (fun p => p.1.elim0) c)

end CircleFibre

namespace CircleBoundary

variable [DecidableEq κ]

/-- **The inclusion of the Brieskorn manifold without pair coordinates.** -/
def fixedIncl (r : ℕ) (x : CircleBoundary a 0) : CircleBoundary a r :=
  ⟨extendZero κ r x.val, (norm_extendZero _).trans x.2.1, (poly_extendZero _).trans x.2.2⟩

@[simp]
theorem val_fixedIncl (x : CircleBoundary a 0) : (fixedIncl r x).val = extendZero κ r x.val := rfl

/-- The inclusions of the fixed sets commute with the inclusions of the boundaries. -/
theorem circleIncl_fixedIncl (x : CircleBoundary a 0) :
    circleIncl (fixedIncl r x) = CircleFibre.fixedIncl r (circleIncl x) := rfl

theorem injective_fixedIncl : Injective (fixedIncl r : CircleBoundary a 0 → _) := fun _ _ h =>
  ext (injective_extendZero (congrArg val h))

theorem continuous_fixedIncl : Continuous (fixedIncl r : CircleBoundary a 0 → _) :=
  isEmbedding_val.continuous_iff.2 ((extendZero κ r).continuous.comp isEmbedding_val.continuous)

/-- **The fixed set is the image of the Brieskorn manifold without pair coordinates.** -/
theorem range_fixedIncl : range (fixedIncl r : CircleBoundary a 0 → _) =
    MulAction.fixedPoints Circle (CircleBoundary a r) := by
  ext x
  rw [mem_fixedPoints_iff]
  refine ⟨fun ⟨y, hy⟩ p => hy ▸ rfl, fun h => ?_⟩
  obtain ⟨y, hy⟩ := exists_extendZero_eq h
  refine ⟨⟨y, ?_, ?_⟩, ext hy⟩
  · have hx : ‖x.val‖ = 1 := x.2.1
    rwa [← hy, norm_extendZero] at hx
  · have hx : poly (pairExp r a) x.val = 0 := x.2.2
    rwa [← hy, poly_extendZero] at hx

/-- The circle acts trivially on the Brieskorn manifold without pair coordinates. -/
theorem smul_eq_self (c : Circle) (x : CircleBoundary a 0) : c • x = x :=
  ext (rot_eq_self (fun p => p.1.elim0) c)

end CircleBoundary

section SmoothFixed

variable {n d : ℕ} [∀ k, NeZero (a k)] [Fact (2 * Fintype.card (κ ⊕ Fin r × Fin 2) = n + 3)]
  [Fact (2 * Fintype.card (κ ⊕ Fin 0 × Fin 2) = d + 3)]

theorem CircleFibre.contMDiff_fixedIncl :
    ContMDiff (𝓡∂ (d + 1)) (𝓡∂ (n + 1)) ∞ (fixedIncl r : CircleFibre a 0 → CircleFibre a r) :=
  CircleFibre.contMDiff_iff.2
    ((extendZero κ r).contDiff.contMDiff.comp CircleFibre.contMDiff_val)

/-- **The inclusion of the fixed set is an immersion.** -/
theorem CircleFibre.injective_mfderiv_fixedIncl (x : CircleFibre a 0) : Injective
    (mfderiv (𝓡∂ (d + 1)) (𝓡∂ (n + 1)) (fixedIncl r : CircleFibre a 0 → CircleFibre a r) x) := by
  have h₁ := mfderiv_comp x
    ((CircleFibre.contMDiff_val (n := n) (fixedIncl r x)).mdifferentiableAt (by simp))
    ((CircleFibre.contMDiff_fixedIncl (n := n) (d := d) x).mdifferentiableAt (by simp))
  have h₂ := mfderiv_comp x ((extendZero κ r).contMDiff.contMDiffAt.mdifferentiableAt one_ne_zero)
    ((CircleFibre.contMDiff_val (n := d) x).mdifferentiableAt (by simp))
  have h₃ : Injective (mfderiv (𝓡∂ (d + 1)) 𝓘(ℝ, Coord κ r) (extendZero κ r ∘ val) x) := by
    rw [h₂]
    rw [ContinuousLinearMap.mfderiv_eq]
    exact injective_extendZero.comp (Fibre.injective_mfderiv_val (n := d) _)
  have h₄ : Injective (mfderiv (𝓡∂ (d + 1)) 𝓘(ℝ, Coord κ r)
    (val ∘ (fixedIncl r : CircleFibre a 0 → CircleFibre a r)) x) := h₃
  rw [h₁] at h₄
  exact Injective.of_comp h₄

variable [DecidableEq κ]

theorem CircleBoundary.contMDiff_fixedIncl :
    ContMDiff (𝓡 d) (𝓡 n) ∞ (fixedIncl r : CircleBoundary a 0 → CircleBoundary a r) :=
  CircleBoundary.contMDiff_iff.2
    ((extendZero κ r).contDiff.contMDiff.comp CircleBoundary.contMDiff_val)

/-- **The inclusion of the fixed set of the boundary is a smooth embedding.** -/
theorem CircleBoundary.isSmoothEmbedding_fixedIncl : IsSmoothEmbedding (𝓡 d) (𝓡 n) ∞
    (fixedIncl r : CircleBoundary a 0 → CircleBoundary a r) := by
  refine ⟨ContMDiff.isImmersion_of_injective_mfderiv CircleBoundary.contMDiff_fixedIncl
    (by simp) fun x => ?_,
    ((continuous_fixedIncl).isClosedEmbedding injective_fixedIncl).isEmbedding⟩
  have h₁ := mfderiv_comp x
    ((CircleBoundary.contMDiff_val (n := n) (fixedIncl r x)).mdifferentiableAt (by simp))
    ((CircleBoundary.contMDiff_fixedIncl (n := n) (d := d) x).mdifferentiableAt (by simp))
  have h₂ := mfderiv_comp x ((extendZero κ r).contMDiff.contMDiffAt.mdifferentiableAt one_ne_zero)
    ((CircleBoundary.contMDiff_val (n := d) x).mdifferentiableAt (by simp))
  have h₃ : Injective (mfderiv (𝓡 d) 𝓘(ℝ, Coord κ r) (extendZero κ r ∘ val) x) := by
    rw [h₂]
    rw [ContinuousLinearMap.mfderiv_eq]
    exact injective_extendZero.comp (injective_tangentIncl (a := pairExp 0 a) (n := d) x)
  have h₄ : Injective (mfderiv (𝓡 d) 𝓘(ℝ, Coord κ r)
    (val ∘ (fixedIncl r : CircleBoundary a 0 → CircleBoundary a r)) x) := h₃
  rw [h₁] at h₄
  exact Injective.of_comp h₄

end SmoothFixed

end TopComb.BrieskornFibres
