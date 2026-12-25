module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import PaperLib.Topology.Homotopy.EquivariantDescent
public import TopComb.ConfigurationBundle.EquivariantStiefel
public import TopComb.LittleCubes.CubesOperad

/-!
# Little cubes and configuration spaces

The evaluation at the centres of the cubes, `ev : C_d(n) → F(ℝ^d, n)`, is **an `𝔖_n`-equivariant
homotopy equivalence** (`cubesEquivConfiguration`). This is Lemma 7.9 of P. V. M. Blagojević,
F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler, *Equivariant cohomology of configuration spaces
mod 2* (2021), arXiv:2004.12350; it goes back to Theorem 4.8 of J. P. May, *The geometry of iterated
loop spaces* (1972).

For `n` different points `x₁, …, x_n` of the open cube `(0, 1)^d` let `r(x) > 0` be the minimum of
`1/2`, the distances of the points from the walls of the cube and the halves of their mutual
distances in the maximum norm (`cubeRadius`). The cubes with centres `xᵢ` and with one half side
`ρ > 0` form an element of `C_d(n)` if `ρ ≤ r(x)` (`equalCubes`). The homotopy inverse moves the
configuration into `(0, 1)^d` by an increasing function in every coordinate, and takes the cubes
with half side `r`. The homotopy on `C_d(n)` first shrinks all cubes to the smallest half side that
occurs, then it moves the centres and lets the common half side grow to `r`.

The symmetric group acts from the left on both spaces by `(σ x)ᵢ = x_{σ⁻¹(i)}`.
-/

@[expose] public section

noncomputable section

open Topology

namespace TopComb

open InverseBundle

/-! ### Minima of finite families -/

section FiniteMin

variable {κ : Type*} [Fintype κ]

/-- The minimum of `1/2` and the numbers of a finite family. -/
def finMin (f : κ → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun o : Option κ ↦ o.elim (1 / 2) f

theorem le_finMin_iff {f : κ → ℝ} {a : ℝ} : a ≤ finMin f ↔ a ≤ 1 / 2 ∧ ∀ k, a ≤ f k := by
  simp only [finMin, Finset.le_inf'_iff, Finset.mem_univ, true_imp_iff, Option.forall,
    Option.elim_none, Option.elim_some]

theorem finMin_pos {f : κ → ℝ} (h : ∀ k, 0 < f k) : 0 < finMin f := by
  rw [finMin, Finset.lt_inf'_iff]
  rintro (_ | k) -
  · exact one_half_pos
  · exact h k

theorem finMin_le (f : κ → ℝ) (k : κ) : finMin f ≤ f k := (le_finMin_iff.1 le_rfl).2 k

theorem _root_.Continuous.finMin {Z : Type*} [TopologicalSpace Z] {f : Z → κ → ℝ}
    (hf : ∀ k, Continuous fun z ↦ f z k) : Continuous fun z ↦ finMin (f z) :=
  Continuous.finset_inf'_apply _ fun o _ ↦ match o with
    | none => continuous_const
    | some k => hf k

end FiniteMin

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-! ### Cubes with one half side -/

/-- The number `r(x)`: the minimum of `1/2`, the distances of the points `xᵢ` from the walls of the
cube `I^d` and the halves of their mutual distances in the maximum norm. -/
def cubeRadius (x : Fin n → ι → ℝ) : ℝ :=
  finMin (κ := (Fin n × ι) ⊕ (Fin n × ι) ⊕ (Fin n × Fin n))
    (Sum.elim (fun p ↦ x p.1 p.2) (Sum.elim (fun p ↦ 1 - x p.1 p.2)
      fun p ↦ if p.1 = p.2 then 1 / 2 else dist (x p.1) (x p.2) / 2))

theorem le_cubeRadius_iff {x : Fin n → ι → ℝ} {ρ : ℝ} : ρ ≤ cubeRadius x ↔ ρ ≤ 1 / 2 ∧
    (∀ i s, ρ ≤ x i s) ∧ (∀ i s, ρ ≤ 1 - x i s) ∧
      ∀ i j, i ≠ j → 2 * ρ ≤ dist (x i) (x j) := by
  rw [cubeRadius, le_finMin_iff, and_congr_right_iff]
  intro hρ
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.forall]
  refine and_congr_right' (and_congr_right' (forall₂_congr fun i j ↦ ?_))
  by_cases h : i = j
  · simp only [h, ↓reduceIte, ne_eq, not_true_eq_false, false_imp_iff, hρ]
  · simp only [h, ↓reduceIte, ne_eq, not_false_eq_true, true_imp_iff]
    rw [le_div_iff₀' two_pos]

theorem cubeRadius_pos {x : Fin n → ι → ℝ} (h0 : ∀ i s, 0 < x i s) (h1 : ∀ i s, x i s < 1)
    (hx : Function.Injective x) : 0 < cubeRadius x := by
  refine finMin_pos ?_
  rintro (p | p | p)
  · exact h0 p.1 p.2
  · exact sub_pos.2 (h1 p.1 p.2)
  · simp only [Sum.elim_inr]
    split_ifs with h
    · exact one_half_pos
    · exact half_pos (dist_pos.2 (hx.ne h))

theorem cubeRadius_comp (x : Fin n → ι → ℝ) (σ : Equiv.Perm (Fin n)) :
    cubeRadius (x ∘ σ) = cubeRadius x := by
  refine eq_of_forall_le_iff fun ρ ↦ ?_
  simp only [le_cubeRadius_iff, Function.comp_apply]
  rw [σ.forall_congr_left (p := fun i ↦ ∀ s, ρ ≤ x (σ i) s),
    σ.forall_congr_left (p := fun i ↦ ∀ s, ρ ≤ 1 - x (σ i) s),
    σ.forall_congr_left (p := fun i ↦ ∀ j, i ≠ j → 2 * ρ ≤ dist (x (σ i)) (x (σ j)))]
  simp only [Equiv.apply_symm_apply]
  refine and_congr_right' (and_congr_right' (and_congr_right' (forall_congr' fun i ↦ ?_)))
  rw [σ.forall_congr_left (p := fun j ↦ σ.symm i ≠ j → 2 * ρ ≤ dist (x i) (x (σ j)))]
  simp only [Equiv.apply_symm_apply, ne_eq, EmbeddingLike.apply_eq_iff_eq]

theorem _root_.Continuous.cubeRadius {Z : Type*} [TopologicalSpace Z] {x : Z → Fin n → ι → ℝ}
    (hx : Continuous x) : Continuous fun z ↦ cubeRadius (x z) := by
  refine Continuous.finMin ?_
  rintro (p | p | p)
  · exact (continuous_apply p.2).comp ((continuous_apply p.1).comp hx)
  · exact continuous_const.sub ((continuous_apply p.2).comp ((continuous_apply p.1).comp hx))
  · simp only [Sum.elim_inr]
    split_ifs with h
    · exact continuous_const
    · exact (((continuous_apply p.1).comp hx).dist ((continuous_apply p.2).comp hx)).div_const 2

/-- The configuration of the little cubes with centres `xᵢ` and one half side `ρ`,
`0 < ρ ≤ r(x)`. -/
def equalCubes (x : Fin n → ι → ℝ) (ρ : ℝ) (h0 : 0 < ρ) (h : ρ ≤ cubeRadius x) :
    CubeConfiguration ι n :=
  ⟨fun i ↦
    { lower := fun s ↦ x i s - ρ
      upper := fun s ↦ x i s + ρ
      lower_nonneg := fun s ↦ sub_nonneg.2 ((le_cubeRadius_iff.1 h).2.1 i s)
      lower_lt_upper := fun s ↦ by linarith
      upper_le_one := fun s ↦ by linarith [(le_cubeRadius_iff.1 h).2.2.1 i s] },
    fun i j hij ↦ by
      have h2 := (le_cubeRadius_iff.1 h).2.2.2 i j hij
      have h3 : ¬ ∀ s, dist (x i s) (x j s) < 2 * ρ := fun h4 ↦
        h2.not_gt ((dist_pi_lt_iff (by positivity)).2 h4)
      push Not at h3
      obtain ⟨s, hs⟩ := h3
      rw [Real.dist_eq] at hs
      refine ⟨s, ?_⟩
      rcases le_abs'.1 hs with h4 | h4
      · exact .inl (show x i s + ρ ≤ x j s - ρ by linarith)
      · exact .inr (show x j s + ρ ≤ x i s - ρ by linarith)⟩

theorem equalCubes_congr {x x' : Fin n → ι → ℝ} {ρ ρ' : ℝ} {h0 : 0 < ρ} {h : ρ ≤ cubeRadius x}
    {h0' : 0 < ρ'} {h' : ρ' ≤ cubeRadius x'} (hx : x = x') (hρ : ρ = ρ') :
    equalCubes x ρ h0 h = equalCubes x' ρ' h0' h' := by
  subst hx hρ
  rfl

theorem equalCubes_smul (x : Fin n → ι → ℝ) (ρ : ℝ) (h0 : 0 < ρ) (h : ρ ≤ cubeRadius x)
    (σ : Equiv.Perm (Fin n)) : σ • equalCubes x ρ h0 h =
      equalCubes (x ∘ σ.symm) ρ h0 (h.trans_eq (cubeRadius_comp x σ.symm).symm) := rfl

theorem _root_.Continuous.equalCubes {Z : Type*} [TopologicalSpace Z] {x : Z → Fin n → ι → ℝ}
    {ρ : Z → ℝ} (hx : Continuous x) (hρ : Continuous ρ) (h0 : ∀ z, 0 < ρ z)
    (h : ∀ z, ρ z ≤ cubeRadius (x z)) :
    Continuous fun z ↦ equalCubes (x z) (ρ z) (h0 z) (h z) := by
  have hx' (i) (s) := (continuous_apply s).comp ((continuous_apply i).comp hx)
  exact CubeConfiguration.continuous_iff.2 fun i ↦ LittleCube.continuous_iff.2
    ⟨fun s ↦ (hx' i s).sub hρ, fun s ↦ (hx' i s).add hρ⟩

/-! ### Centres and half sides -/

namespace LittleCube

omit [Fintype ι]

/-- The centre `c(1/2, …, 1/2)` of a little cube. -/
def centre (c : LittleCube ι) (s : ι) : ℝ := (c.lower s + c.upper s) / 2

/-- The half sides of a little cube. -/
def halfSide (c : LittleCube ι) (s : ι) : ℝ := (c.upper s - c.lower s) / 2

/-- The centre is the image of the centre `(1/2, …, 1/2)` of the cube `I^d`. -/
theorem centre_eq_toMap (c : LittleCube ι) (s : ι) :
    c.centre s = c.toMap (fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩) s := by
  rw [coe_toMap, coord, centre]
  ring

theorem halfSide_pos (c : LittleCube ι) (s : ι) : 0 < c.halfSide s :=
  half_pos (sub_pos.2 (c.lower_lt_upper s))

theorem halfSide_le_centre (c : LittleCube ι) (s : ι) : c.halfSide s ≤ c.centre s := by
  linarith [c.lower_nonneg s, halfSide.eq_1 c s, centre.eq_1 c s]

theorem halfSide_le_one_sub (c : LittleCube ι) (s : ι) : c.halfSide s ≤ 1 - c.centre s := by
  linarith [c.upper_le_one s, halfSide.eq_1 c s, centre.eq_1 c s]

theorem continuous_centre (s : ι) : Continuous fun c : LittleCube ι ↦ c.centre s :=
  ((continuous_lower s).add (continuous_upper s)).div_const 2

theorem continuous_halfSide (s : ι) : Continuous fun c : LittleCube ι ↦ c.halfSide s :=
  ((continuous_upper s).sub (continuous_lower s)).div_const 2

/-- The distance of the centres of two separated cubes is at least the sum of the half sides, for
some coordinate. -/
theorem Separated.exists_halfSide_add_le {c c' : LittleCube ι} (h : c.Separated c') :
    ∃ s, c.halfSide s + c'.halfSide s ≤ |c.centre s - c'.centre s| := by
  obtain ⟨s, h⟩ := h
  refine ⟨s, le_abs'.2 ?_⟩
  simp only [halfSide, centre]
  rcases h with h | h
  · exact .inl (by linarith)
  · exact .inr (by linarith)

/-- The cube with the same centre and smaller half sides `h`. -/
def shrink (c : LittleCube ι) (h : ι → ℝ) (h0 : ∀ s, 0 < h s) (h1 : ∀ s, h s ≤ c.halfSide s) :
    LittleCube ι where
  lower s := c.centre s - h s
  upper s := c.centre s + h s
  lower_nonneg s := sub_nonneg.2 ((h1 s).trans (c.halfSide_le_centre s))
  lower_lt_upper s := by linarith [h0 s]
  upper_le_one s := by linarith [(h1 s).trans (c.halfSide_le_one_sub s)]

theorem shrink_subset (c : LittleCube ι) (h : ι → ℝ) (h0 : ∀ s, 0 < h s)
    (h1 : ∀ s, h s ≤ c.halfSide s) (s : ι) :
    c.lower s ≤ (c.shrink h h0 h1).lower s ∧ (c.shrink h h0 h1).upper s ≤ c.upper s := by
  have h2 := h1 s
  simp only [shrink, halfSide, centre] at h2 ⊢
  constructor <;> linarith

end LittleCube

namespace CubeConfiguration

/-- The centres of the cubes of a configuration. -/
def centres (c : CubeConfiguration ι n) (i : Fin n) (s : ι) : ℝ := (c.cube i).centre s

omit [Fintype ι] in
theorem continuous_centres : Continuous (centres (ι := ι) (n := n)) :=
  continuous_pi fun i ↦ continuous_pi fun s ↦
    (LittleCube.continuous_centre s).comp (continuous_cube i)

omit [Fintype ι] in
theorem centres_injective (c : CubeConfiguration ι n) : Function.Injective c.centres :=
  fun i j h ↦ by
    by_contra hij
    obtain ⟨s, hs⟩ := (c.separated hij).exists_halfSide_add_le
    have h1 : (c.cube i).centre s = (c.cube j).centre s := congrFun h s
    rw [h1, sub_self, abs_zero] at hs
    linarith [(c.cube i).halfSide_pos s, (c.cube j).halfSide_pos s]

omit [Fintype ι] in
theorem centres_smul (σ : Equiv.Perm (Fin n)) (c : CubeConfiguration ι n) :
    (σ • c).centres = c.centres ∘ σ.symm := rfl

/-- The smallest half side of the cubes of a configuration. -/
def minHalfSide (c : CubeConfiguration ι n) : ℝ :=
  finMin fun p : Fin n × ι ↦ (c.cube p.1).halfSide p.2

theorem minHalfSide_pos (c : CubeConfiguration ι n) : 0 < c.minHalfSide :=
  finMin_pos fun p ↦ (c.cube p.1).halfSide_pos p.2

theorem minHalfSide_le (c : CubeConfiguration ι n) (i : Fin n) (s : ι) :
    c.minHalfSide ≤ (c.cube i).halfSide s := finMin_le _ (i, s)

theorem minHalfSide_smul (σ : Equiv.Perm (Fin n)) (c : CubeConfiguration ι n) :
    (σ • c).minHalfSide = c.minHalfSide := by
  refine eq_of_forall_le_iff fun ρ ↦ ?_
  simp only [minHalfSide, le_finMin_iff, Prod.forall]
  rw [σ.symm.forall_congr_left (p := fun i ↦ ∀ s, ρ ≤ ((σ • c).cube i).halfSide s)]
  exact and_congr_right' (forall_congr' fun i ↦ by rw [Equiv.symm_symm, cube_smul_apply])

theorem continuous_minHalfSide : Continuous (minHalfSide (ι := ι) (n := n)) :=
  Continuous.finMin fun p ↦ (LittleCube.continuous_halfSide p.2).comp (continuous_cube p.1)

/-- The cubes of a configuration can be shrunk to cubes with one half side. -/
theorem minHalfSide_le_cubeRadius (c : CubeConfiguration ι n) :
    c.minHalfSide ≤ cubeRadius c.centres := by
  refine le_cubeRadius_iff.2 ⟨(le_finMin_iff.1 le_rfl).1,
    fun i s ↦ (c.minHalfSide_le i s).trans ((c.cube i).halfSide_le_centre s),
    fun i s ↦ (c.minHalfSide_le i s).trans ((c.cube i).halfSide_le_one_sub s), fun i j hij ↦ ?_⟩
  obtain ⟨s, hs⟩ := (c.separated hij).exists_halfSide_add_le
  refine le_trans ?_ (dist_le_pi_dist (c.centres i) (c.centres j) s)
  rw [Real.dist_eq]
  refine le_trans ?_ hs
  linarith [c.minHalfSide_le i s, c.minHalfSide_le j s]

theorem centres_equalCubes (x : Fin n → ι → ℝ) (ρ : ℝ) (h0 : 0 < ρ) (h : ρ ≤ cubeRadius x) :
    (equalCubes x ρ h0 h).centres = x := funext fun i ↦ funext fun s ↦ by
  change (x i s - ρ + (x i s + ρ)) / 2 = x i s
  ring

end CubeConfiguration

/-! ### Moving points into the open cube -/

/-- The function `u ↦ (1 - t) u + t S(u)`, where `S : ℝ → (0, 1)` is the increasing function
`1 / (1 + e^{-u})`. -/
def slide (t : unitInterval) (u : ℝ) : ℝ := (1 - t) * u + t * Real.sigmoid u

theorem slide_zero (u : ℝ) : slide 0 u = u := by simp [slide]

theorem slide_one (u : ℝ) : slide 1 u = Real.sigmoid u := by simp [slide]

theorem continuous_slide : Continuous fun p : unitInterval × ℝ ↦ slide p.1 p.2 := by
  have h := continuous_sigmoid
  unfold slide
  fun_prop

theorem strictMono_slide (t : unitInterval) : StrictMono (slide t) := fun u v h ↦ by
  have h1 := Real.sigmoid_strictMono h
  have ht := t.2.1
  have ht' := t.2.2
  unfold slide
  rcases ht.eq_or_lt with h0 | h0
  · rw [← h0]
    linarith
  · have h2 := mul_lt_mul_of_pos_left h1 h0
    have h3 := mul_le_mul_of_nonneg_left h.le (sub_nonneg.2 ht')
    linarith

/-- The points of the open interval `(0, 1)` stay in this interval. -/
theorem slide_mem (t : unitInterval) {u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    0 < slide t u ∧ slide t u < 1 := by
  have h : slide t u ∈ Set.Ioo (0 : ℝ) 1 :=
    convex_Ioo (0 : ℝ) 1 ⟨h0, h1⟩ ⟨Real.sigmoid_pos u, Real.sigmoid_lt_one u⟩
      (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _)
  exact h

/-- The points `xᵢ`, moved in every coordinate by the function `slide t`. -/
def slidePoints (t : unitInterval) (x : Fin n → ι → ℝ) (i : Fin n) (s : ι) : ℝ := slide t (x i s)

omit [Fintype ι] in
theorem injective_slidePoints (t : unitInterval) {x : Fin n → ι → ℝ} (hx : Function.Injective x) :
    Function.Injective (slidePoints t x) := fun _ _ h ↦
  hx (funext fun s ↦ (strictMono_slide t).injective (congrFun h s))

omit [Fintype ι] in
theorem _root_.Continuous.slidePoints {Z : Type*} [TopologicalSpace Z] {t : Z → unitInterval}
    {x : Z → Fin n → ι → ℝ} (ht : Continuous t) (hx : Continuous x) :
    Continuous fun z ↦ slidePoints (t z) (x z) :=
  continuous_pi fun i ↦ continuous_pi fun s ↦ continuous_slide.comp
    (ht.prodMk ((continuous_apply s).comp ((continuous_apply i).comp hx)))

/-! ### The equivalence -/

omit [Fintype ι] in
/-- The coordinates of the points of a configuration in `ℝ^d`. -/
theorem continuous_coordinates : Continuous
    fun (x : OrderedConfiguration (EuclideanSpace ℝ ι) n) (i : Fin n) (s : ι) ↦ x.point i s :=
  continuous_pi fun i ↦ continuous_pi fun s ↦ (continuous_apply s).comp
    ((PiLp.continuous_ofLp 2 _).comp (OrderedConfiguration.continuous_point i))

omit [Fintype ι] in
theorem injective_coordinates (x : OrderedConfiguration (EuclideanSpace ℝ ι) n) :
    Function.Injective fun (i : Fin n) (s : ι) ↦ x.point i s := fun _ _ h ↦
  x.point_injective (PiLp.ext fun s ↦ congrFun h s)

/-- The configuration in `ℝ^d` with given coordinates. -/
def ofCoordinates (x : Fin n → ι → ℝ) (hx : Function.Injective x) :
    OrderedConfiguration (EuclideanSpace ℝ ι) n :=
  ⟨fun i ↦ WithLp.toLp 2 (x i), fun _ _ h ↦ hx (congrArg WithLp.ofLp h)⟩

omit [Fintype ι] in
theorem _root_.Continuous.ofCoordinates {Z : Type*} [TopologicalSpace Z] {x : Z → Fin n → ι → ℝ}
    (h : Continuous x) (hx : ∀ z, Function.Injective (x z)) :
    Continuous fun z ↦ ofCoordinates (x z) (hx z) :=
  (continuous_pi fun i ↦ (PiLp.continuous_toLp 2 _).comp
    ((continuous_apply i).comp h)).subtype_mk _

/-- **The evaluation at the centres of the cubes** `ev : C_d(n) → F(ℝ^d, n)`: formula (110) of
arXiv:2004.12350. -/
def evCentres (ι : Type*) (n : ℕ) : EquivariantMap (Equiv.Perm (Fin n)) (CubeConfiguration ι n)
    (OrderedConfiguration (EuclideanSpace ℝ ι) n) where
  toFun c := ofCoordinates c.centres c.centres_injective
  continuous_toFun := CubeConfiguration.continuous_centres.ofCoordinates _
  map_smul' _ _ := rfl

omit [Fintype ι] in
theorem evCentres_point (c : CubeConfiguration ι n) (i : Fin n) (s : ι) :
    (evCentres ι n c).point i s = (c.cube i).centre s := rfl

theorem cubeRadius_slidePoints_pos (c : CubeConfiguration ι n) (t : unitInterval) :
    0 < cubeRadius (slidePoints t c.centres) :=
  have h (i s) := slide_mem t
    (((c.cube i).halfSide_pos s).trans_le ((c.cube i).halfSide_le_centre s))
    (sub_pos.1 (((c.cube i).halfSide_pos s).trans_le ((c.cube i).halfSide_le_one_sub s)))
  cubeRadius_pos (fun i s ↦ (h i s).1) (fun i s ↦ (h i s).2)
    (injective_slidePoints t c.centres_injective)

theorem cubeRadius_sigmoid_pos (x : OrderedConfiguration (EuclideanSpace ℝ ι) n) :
    0 < cubeRadius (slidePoints 1 fun i s ↦ x.point i s) :=
  cubeRadius_pos (fun _ _ ↦ (Real.sigmoid_pos _).trans_eq (slide_one _).symm)
    (fun _ _ ↦ (slide_one _).trans_lt (Real.sigmoid_lt_one _))
    (injective_slidePoints 1 (injective_coordinates x))

/-- The configuration of cubes for a configuration `x` in `ℝ^d`: the points are moved into
`(0, 1)^d`, and the cubes have the largest half side `r`. -/
def largestCubes (x : OrderedConfiguration (EuclideanSpace ℝ ι) n) : CubeConfiguration ι n :=
  equalCubes (slidePoints 1 fun i s ↦ x.point i s) _ (cubeRadius_sigmoid_pos x) le_rfl

theorem centres_largestCubes (x : OrderedConfiguration (EuclideanSpace ℝ ι) n) :
    (largestCubes x).centres = slidePoints 1 fun i s ↦ x.point i s :=
  CubeConfiguration.centres_equalCubes _ _ _ _

theorem largestCubes_smul (σ : Equiv.Perm (Fin n))
    (x : OrderedConfiguration (EuclideanSpace ℝ ι) n) :
    largestCubes (σ • x) = σ • largestCubes x := by
  rw [largestCubes, largestCubes, equalCubes_smul]
  exact equalCubes_congr rfl (cubeRadius_comp (slidePoints 1 fun i s ↦ x.point i s) σ.symm)

theorem continuous_largestCubes : Continuous (largestCubes (ι := ι) (n := n)) :=
  have h := Continuous.slidePoints (continuous_const (y := (1 : unitInterval)))
    (continuous_coordinates (ι := ι) (n := n))
  h.equalCubes h.cubeRadius _ _

/-- The homotopy inverse `x ↦ largestCubes x` of the evaluation. -/
def cubesOfConfiguration (ι : Type*) [Fintype ι] (n : ℕ) : EquivariantMap (Equiv.Perm (Fin n))
    (OrderedConfiguration (EuclideanSpace ℝ ι) n) (CubeConfiguration ι n) where
  toFun := largestCubes
  continuous_toFun := continuous_largestCubes
  map_smul' := largestCubes_smul

/-- The homotopy that shrinks the cubes to the smallest half side. -/
def shrinkCubes (t : unitInterval) (c : CubeConfiguration ι n) : CubeConfiguration ι n :=
  have h (i s) : (1 - (t : ℝ)) * (c.cube i).halfSide s + t * c.minHalfSide ∈
      Set.Icc c.minHalfSide ((c.cube i).halfSide s) :=
    convex_Icc _ _ ⟨c.minHalfSide_le i s, le_rfl⟩ ⟨le_rfl, c.minHalfSide_le i s⟩
      (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _)
  ⟨fun i ↦ (c.cube i).shrink _ (fun s ↦ c.minHalfSide_pos.trans_le (h i s).1) fun s ↦ (h i s).2,
    fun _ _ hij ↦ (c.separated hij).mono (LittleCube.shrink_subset _ _ _ _)
      (LittleCube.shrink_subset _ _ _ _)⟩

theorem continuous_shrinkCubes :
    Continuous fun p : unitInterval × CubeConfiguration ι n ↦ shrinkCubes p.1 p.2 := by
  have h1 (i s) := (LittleCube.continuous_centre s).comp
    ((CubeConfiguration.continuous_cube (ι := ι) (n := n) i).comp
      (continuous_snd (X := unitInterval)))
  have h2 (i s) := (LittleCube.continuous_halfSide s).comp
    ((CubeConfiguration.continuous_cube (ι := ι) (n := n) i).comp
      (continuous_snd (X := unitInterval)))
  have h3 := (CubeConfiguration.continuous_minHalfSide (ι := ι) (n := n)).comp
    (continuous_snd (X := unitInterval))
  have h4 : Continuous fun p : unitInterval × CubeConfiguration ι n ↦ (p.1 : ℝ) := by fun_prop
  have h5 (i s) := ((continuous_const (y := (1 : ℝ))).sub h4).mul (h2 i s) |>.add (h4.mul h3)
  exact CubeConfiguration.continuous_iff.2 fun i ↦ LittleCube.continuous_iff.2
    ⟨fun s ↦ (h1 i s).sub (h5 i s), fun s ↦ (h1 i s).add (h5 i s)⟩

theorem growRadius_mem (t : unitInterval) (c : CubeConfiguration ι n) :
    (1 - (t : ℝ)) * min c.minHalfSide (cubeRadius (slidePoints t c.centres)) +
      t * cubeRadius (slidePoints t c.centres) ∈
        Set.Ioc 0 (cubeRadius (slidePoints t c.centres)) :=
  have hr := cubeRadius_slidePoints_pos c t
  convex_Ioc _ _ ⟨lt_min c.minHalfSide_pos hr, min_le_right _ _⟩ ⟨hr, le_rfl⟩
    (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _)

/-- The homotopy that moves the centres into their final position and lets the common half side
grow. -/
def growCubes (t : unitInterval) (c : CubeConfiguration ι n) : CubeConfiguration ι n :=
  equalCubes (slidePoints t c.centres) _ (growRadius_mem t c).1 (growRadius_mem t c).2

theorem continuous_growCubes :
    Continuous fun p : unitInterval × CubeConfiguration ι n ↦ growCubes p.1 p.2 := by
  have h1 := Continuous.slidePoints (continuous_fst (X := unitInterval))
    ((CubeConfiguration.continuous_centres (ι := ι) (n := n)).comp
      (continuous_snd (X := unitInterval)))
  have h2 := h1.cubeRadius
  have h3 := (CubeConfiguration.continuous_minHalfSide (ι := ι) (n := n)).comp
    (continuous_snd (X := unitInterval))
  have h4 : Continuous fun p : unitInterval × CubeConfiguration ι n ↦ (p.1 : ℝ) := by fun_prop
  exact h1.equalCubes
    ((((continuous_const (y := (1 : ℝ))).sub h4).mul (h3.min h2)).add (h4.mul h2))
    (fun p ↦ (growRadius_mem p.1 p.2).1) fun p ↦ (growRadius_mem p.1 p.2).2

theorem shrinkCubes_smul (t : unitInterval) (σ : Equiv.Perm (Fin n)) (c : CubeConfiguration ι n) :
    shrinkCubes t (σ • c) = σ • shrinkCubes t c := by
  refine CubeConfiguration.ext fun i ↦ ?_
  obtain ⟨i, rfl⟩ := σ.surjective i
  rw [CubeConfiguration.cube_smul_apply]
  simp only [shrinkCubes, CubeConfiguration.cube, CubeConfiguration.minHalfSide_smul]
  have h : (σ • c).1 (σ i) = c.1 i := CubeConfiguration.cube_smul_apply σ c i
  simp only [h]

theorem growCubes_smul (t : unitInterval) (σ : Equiv.Perm (Fin n)) (c : CubeConfiguration ι n) :
    growCubes t (σ • c) = σ • growCubes t c := by
  have h : cubeRadius (slidePoints t (σ • c).centres) = cubeRadius (slidePoints t c.centres) :=
    cubeRadius_comp (slidePoints t c.centres) σ.symm
  rw [growCubes, growCubes, equalCubes_smul]
  exact equalCubes_congr rfl (by rw [h, CubeConfiguration.minHalfSide_smul])

/-- The equivariant map that shrinks all cubes to the smallest half side. -/
def shrinkMap (ι : Type*) [Fintype ι] (n : ℕ) :
    EquivariantMap (Equiv.Perm (Fin n)) (CubeConfiguration ι n) (CubeConfiguration ι n) where
  toFun := shrinkCubes 1
  continuous_toFun := continuous_shrinkCubes.comp (Continuous.prodMk_right 1)
  map_smul' := shrinkCubes_smul 1

theorem shrinkCubes_zero (c : CubeConfiguration ι n) : shrinkCubes 0 c = c :=
  CubeConfiguration.ext fun i ↦ LittleCube.ext
    (funext fun s ↦ by
      change (c.cube i).centre s - ((1 - (0 : ℝ)) * _ + 0 * _) = _
      rw [LittleCube.centre, LittleCube.halfSide]
      ring)
    (funext fun s ↦ by
      change (c.cube i).centre s + ((1 - (0 : ℝ)) * _ + 0 * _) = _
      rw [LittleCube.centre, LittleCube.halfSide]
      ring)

theorem growCubes_zero (c : CubeConfiguration ι n) : growCubes 0 c = shrinkCubes 1 c := by
  have h : slidePoints 0 c.centres = c.centres := funext fun i ↦ funext fun s ↦ slide_zero _
  have h1 : (1 - ((0 : unitInterval) : ℝ)) * min c.minHalfSide
      (cubeRadius (slidePoints 0 c.centres)) +
        ((0 : unitInterval) : ℝ) * cubeRadius (slidePoints 0 c.centres) =
      (1 - ((1 : unitInterval) : ℝ)) * 0 + ((1 : unitInterval) : ℝ) * c.minHalfSide := by
    rw [h, min_eq_left c.minHalfSide_le_cubeRadius]
    simp
  refine CubeConfiguration.ext fun i ↦ LittleCube.ext (funext fun s ↦ ?_) (funext fun s ↦ ?_)
  · change slidePoints 0 c.centres i s - _ = (c.cube i).centre s - _
    rw [h1, h]
    simp [CubeConfiguration.centres]
  · change slidePoints 0 c.centres i s + _ = (c.cube i).centre s + _
    rw [h1, h]
    simp [CubeConfiguration.centres]

theorem growCubes_one (c : CubeConfiguration ι n) :
    growCubes 1 c = largestCubes (evCentres ι n c) := by
  refine equalCubes_congr rfl ?_
  rw [Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_mul]
  rfl

/-- **Lemma 7.9 of arXiv:2004.12350**: the evaluation `ev : C_d(n) → F(ℝ^d, n)` at the centres of
the cubes is an `𝔖_n`-equivariant homotopy equivalence. -/
def cubesEquivConfiguration (ι : Type*) [Fintype ι] (n : ℕ) :
    EquivariantHomotopyEquiv (Equiv.Perm (Fin n)) (CubeConfiguration ι n)
      (OrderedConfiguration (EuclideanSpace ℝ ι) n) where
  toFun := evCentres ι n
  invFun := cubesOfConfiguration ι n
  left_inv := by
    have h1 : EquivariantHomotopic (EquivariantMap.id _ _) (shrinkMap ι n) :=
      ⟨{ toFun := fun p ↦ shrinkCubes p.1 p.2
         continuous_toFun := continuous_shrinkCubes
         map_zero_left := shrinkCubes_zero
         map_one_left := fun _ ↦ rfl
         prop' := fun t σ c ↦ shrinkCubes_smul t σ c }⟩
    have h2 : EquivariantHomotopic (shrinkMap ι n)
        ((cubesOfConfiguration ι n).comp (evCentres ι n)) :=
      ⟨{ toFun := fun p ↦ growCubes p.1 p.2
         continuous_toFun := continuous_growCubes
         map_zero_left := growCubes_zero
         map_one_left := growCubes_one
         prop' := fun t σ c ↦ growCubes_smul t σ c }⟩
    exact (h1.trans h2).symm
  right_inv := by
    have h : EquivariantHomotopic (EquivariantMap.id _ _)
        ((evCentres ι n).comp (cubesOfConfiguration ι n)) :=
      ⟨{ toFun := fun p ↦ ofCoordinates (slidePoints p.1 fun i s ↦ p.2.point i s)
           (injective_slidePoints _ (injective_coordinates p.2))
         continuous_toFun := (continuous_fst.slidePoints
           (continuous_coordinates.comp continuous_snd)).ofCoordinates _
         map_zero_left := fun x ↦ Subtype.ext (funext fun i ↦ PiLp.ext fun s ↦ slide_zero _)
         map_one_left := fun x ↦ Subtype.ext (funext fun i ↦ PiLp.ext fun s ↦
           (congrFun (congrFun (centres_largestCubes x) i) s).symm)
         prop' := fun _ _ _ ↦ rfl }⟩
    exact h.symm

theorem cubesEquivConfiguration_toFun (ι : Type*) [Fintype ι] (n : ℕ) :
    (cubesEquivConfiguration ι n).toFun = evCentres ι n := rfl

end TopComb
