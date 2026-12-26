module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import TauCeti.AlgebraicTopology.FundamentalGroupoid.Glue
public import TauCeti.Topology.Homotopy.Path
public import TauCeti.Topology.MetricSpace.Length
public import TopComb.MetricConvergence.ApproxIsometry
import TauCeti.AlgebraicTopology.FundamentalGroupoid.CoverGeneration
import TauCeti.Topology.MetricSpace.Length.Lipschitz

/-!
# Approximations and fundamental groupoids

Let `Y` be a length space in which paths in a ball of radius `4 ρ` with the same ends are homotopic
in `Y`. Then points `u` and `v` with `dist u v < ρ` are joined by a well defined class of short
paths, `shortClass`. A map `f : X → Y` that sends points at distance less than `2 r` to points at
distance less than `ρ` therefore defines a functor `coarseFunctor` of the fundamental groupoids,
whether or not `f` is continuous: the class of a path in a ball of radius `r` goes to the class of
short paths between the images of the ends. If `f` is continuous, then this is the functor that `f`
induces.

If `X` is a length space, too, and `f` is an `ε`-isometry for a small number `ε`, then the functor
is full: a path in `Y` can be divided into short paths, and these are the images of short paths in
`X`. So `f` defines surjective homomorphisms of the fundamental groups.

## Main definitions

* `shortClass`: the class of the short paths between two points.
* `coarseFunctor`: the functor given by a map that need not be continuous.

## Main results

* `coarseFunctor_map_mk`: the functor on paths in small balls.
* `coarseFunctor_eq_map`: the case of a continuous map.
* `exists_coarseFunctor_map_eq`: for approximations of length spaces the functor is full.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Exercise 7.5.11.
-/

@[expose] public section

open CategoryTheory Filter Metric Set Topology TauCeti TopComb.MetricConvergence

namespace TopComb.LengthSpaceLimits

/-! ### Classes of short paths -/

section ShortClass

variable {Y : Type*} [MetricSpace Y] [IsLengthSpace Y] {ρ : ℝ} {u v w : Y}

/-- In a length space points at distance less than `r` are joined by a path in the ball of radius
`r`. -/
theorem exists_path_range_subset_ball (h : dist u v < ρ) : ∃ p : Path u v, range p ⊆ ball u ρ := by
  obtain ⟨s, hs, hsρ⟩ := exists_between h
  obtain ⟨f, h0, h1, hf⟩ := IsLengthSpace.exists_lipschitz_path hs
  have hs0 : 0 ≤ s := dist_nonneg.trans hs.le
  refine ⟨⟨f, h0, h1⟩, ?_⟩
  rintro _ ⟨t, rfl⟩
  change f t ∈ ball u ρ
  have h2 := hf.dist_le_mul t 0
  rw [h0, Real.coe_toNNReal _ hs0, Subtype.dist_eq, Real.dist_eq] at h2
  have h3 : |(t : ℝ) - ((0 : unitInterval) : ℝ)| ≤ 1 := by
    rw [Icc.coe_zero, sub_zero, abs_of_nonneg t.2.1]
    exact t.2.2
  exact mem_ball.2 (h2.trans_lt ((mul_le_of_le_one_right hs0 h3).trans_lt hsρ))

/-- The class of the short paths from `u` to `v`, where `dist u v < ρ`. It does not depend on the
choice of the path if paths in balls of radius `4 ρ` with the same ends are homotopic. -/
noncomputable def shortClass (h : dist u v < ρ) : FundamentalGroupoid.mk u ⟶ .mk v :=
  Path.Homotopic.Quotient.mk (exists_path_range_subset_ball h).choose

variable (hY : ∀ y : Y, IsPathHomotopyTrivial (ball y (4 * ρ)))
include hY

/-- Every path in a ball of radius `2 ρ` represents the class of the short paths. -/
theorem mk_eq_shortClass (h : dist u v < ρ) (p : Path u v) (hp : range p ⊆ ball w (2 * ρ)) :
    (Path.Homotopic.Quotient.mk p : FundamentalGroupoid.mk u ⟶ .mk v) = shortClass h := by
  have hρ : 0 < ρ := dist_nonneg.trans_lt h
  have hu : dist u w < 2 * ρ := mem_ball.1 (hp ⟨0, p.source⟩)
  refine Path.Homotopic.Quotient.eq.2 (isPathHomotopyTrivial_def.1 (hY w) p _
    (hp.trans (ball_subset_ball (by linarith))) ?_)
  exact (exists_path_range_subset_ball h).choose_spec.trans (ball_subset_ball' (by linarith))

theorem shortClass_self (h : dist u u < ρ) : shortClass h = 𝟙 (FundamentalGroupoid.mk u) := by
  have hρ : 0 < ρ := dist_nonneg.trans_lt h
  refine (mk_eq_shortClass hY (w := u) h (Path.refl u) ?_).symm
  rw [Path.refl_range, singleton_subset_iff]
  exact mem_ball_self (by positivity)

theorem shortClass_comp (huv : dist u v < ρ) (hvw : dist v w < ρ) (huw : dist u w < ρ) :
    shortClass huv ≫ shortClass hvw = shortClass huw := by
  have hρ : 0 < ρ := dist_nonneg.trans_lt huv
  refine mk_eq_shortClass hY (w := u) huw ((exists_path_range_subset_ball huv).choose.trans
    (exists_path_range_subset_ball hvw).choose) ?_
  rw [Path.trans_range, union_subset_iff]
  refine ⟨(exists_path_range_subset_ball huv).choose_spec.trans (ball_subset_ball (by linarith)),
    (exists_path_range_subset_ball hvw).choose_spec.trans (ball_subset_ball' ?_)⟩
  rw [dist_comm]
  linarith

theorem shortClass_comp_symm (huv : dist u v < ρ) (hvu : dist v u < ρ) :
    shortClass huv ≫ shortClass hvu = 𝟙 _ := by
  have h : dist u u < ρ := by rw [dist_self]; exact dist_nonneg.trans_lt huv
  rw [shortClass_comp hY huv hvu h, shortClass_self hY]

end ShortClass

/-! ### The functor of a map that need not be continuous -/

section CoarseFunctor

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [IsLengthSpace Y] {ρ r : ℝ}
  {f : X → Y} (hY : ∀ y : Y, IsPathHomotopyTrivial (ball y (4 * ρ)))

/-- The functor on the fundamental groupoid of a set whose image under `f` is small: all morphisms
go to classes of short paths. -/
noncomputable def smallFunctor {U : Set X} (hU : ∀ a b : U, dist (f a) (f b) < ρ) :
    FundamentalGroupoid U ⥤ FundamentalGroupoid Y where
  obj a := .mk (f a.as)
  map {a b} _ := shortClass (hU a.as b.as)
  map_id a := shortClass_self hY (hU a.as a.as)
  map_comp {a b c} _ _ := (shortClass_comp hY (hU a.as b.as) (hU b.as c.as) (hU a.as c.as)).symm

variable (hr : 0 < r) (hf : ∀ a b : X, dist a b < 2 * r → dist (f a) (f b) < ρ)

omit [IsLengthSpace Y] in
include hf in
theorem dist_map_lt_of_mem_ball {c : X} (a b : ball c r) : dist (f a) (f b) < ρ :=
  hf a b ((dist_triangle_right (a : X) b c).trans_lt (by
    linarith [mem_ball.1 a.2, mem_ball.1 b.2]))

/-- The functor that is glued from the functors on the balls of radius `r`. -/
noncomputable def gluedFunctor : FundamentalGroupoid X ⥤ FundamentalGroupoid Y :=
  TauCeti.FundamentalGroupoid.glue (U := fun c : X ↦ ball c r)
    (fun c ↦ ⟨c, ball_mem_nhds c hr⟩)
    (fun _ ↦ smallFunctor hY (dist_map_lt_of_mem_ball hf)) fun _ _ ↦ rfl

theorem gluedFunctor_obj (x : FundamentalGroupoid X) :
    (gluedFunctor hY hr hf).obj x = .mk (f x.as) :=
  TauCeti.FundamentalGroupoid.glue_obj_mk _ _ _ x.as (mem_ball_self hr)

/-- **The functor of a map that need not be continuous.** Let `f : X → Y` map points at distance
less than `2 r` to points at distance less than `ρ`, and let paths in the balls of radius `4 ρ` of
the length space `Y` with the same ends be homotopic in `Y`. Then `f` defines a functor of the
fundamental groupoids. It maps the class of a path in a ball of radius `r` to the class of the short
paths between the images of the ends. -/
noncomputable def coarseFunctor : FundamentalGroupoid X ⥤ FundamentalGroupoid Y :=
  (gluedFunctor hY hr hf).copyObj (fun x ↦ .mk (f x.as))
    fun x ↦ eqToIso (gluedFunctor_obj hY hr hf x)

@[simp] theorem coarseFunctor_obj (x : FundamentalGroupoid X) :
    (coarseFunctor hY hr hf).obj x = .mk (f x.as) := rfl

/-- On the class of a path in a ball of radius `r` the functor is the class of the short paths. -/
theorem coarseFunctor_map_mk {x y c : X} (p : Path x y) (hp : range p ⊆ ball c r)
    (h : dist (f x) (f y) < ρ) :
    (coarseFunctor hY hr hf).map (Path.Homotopic.Quotient.mk p : FundamentalGroupoid.mk x ⟶ .mk y) =
      shortClass h := by
  have hmem (t : unitInterval) : p t ∈ ball c r := hp (mem_range_self t)
  have hx : x ∈ ball c r := p.source ▸ hmem 0
  have hy : y ∈ ball c r := p.target ▸ hmem 1
  let q : Path (⟨x, hx⟩ : ball c r) ⟨y, hy⟩ := p.codRestrict hmem
  have h1 := Functor.congr_hom (TauCeti.FundamentalGroupoid.map_subtypeVal_comp_glue
    (U := fun c : X ↦ ball c r) (fun c ↦ ⟨c, ball_mem_nhds c hr⟩)
    (fun _ ↦ smallFunctor hY (dist_map_lt_of_mem_ball hf)) (fun _ _ ↦ rfl) c)
    (Path.Homotopic.Quotient.mk q : FundamentalGroupoid.mk _ ⟶ .mk _)
  have h2 : (gluedFunctor hY hr hf).map
      (Path.Homotopic.Quotient.mk p : FundamentalGroupoid.mk x ⟶ .mk y) =
        eqToHom (gluedFunctor_obj hY hr hf (.mk x)) ≫ shortClass h ≫
          eqToHom (gluedFunctor_obj hY hr hf (.mk y)).symm := by
    have hq : q.map continuous_subtype_val = p :=
      Path.map_codRestrict (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) p hmem
    rw [← hq]
    exact h1
  change (eqToIso _).inv ≫ (gluedFunctor hY hr hf).map _ ≫ (eqToIso _).hom = _
  rw [h2]
  simp

/-- **Continuous maps**: the functor is the functor that the map induces. -/
theorem coarseFunctor_eq_map (hfc : Continuous f) :
    coarseFunctor hY hr hf = FundamentalGroupoid.map ⟨f, hfc⟩ := by
  refine TauCeti.FundamentalGroupoid.functor_ext (U := fun c : X ↦ ball c r)
    (fun c ↦ ⟨c, ball_mem_nhds c hr⟩) fun c ↦ ?_
  refine CategoryTheory.Functor.hext (fun _ ↦ rfl) fun a b p ↦ heq_of_eq ?_
  induction p using Path.Homotopic.Quotient.ind with | mk p =>
  have hab := dist_map_lt_of_mem_ball hf a.as b.as
  have hρ : 0 < ρ := dist_nonneg.trans_lt hab
  let q : Path (a.as : X) (b.as : X) := p.map continuous_subtype_val
  have hq : range q ⊆ ball c r := by
    rintro _ ⟨t, rfl⟩
    exact (p t).2
  refine (coarseFunctor_map_mk hY hr hf q hq hab).trans ?_
  refine (mk_eq_shortClass hY (w := f a.as) hab (q.map hfc) ?_).symm
  rintro _ ⟨t, rfl⟩
  have h1 := dist_map_lt_of_mem_ball hf (p t) a.as
  exact mem_ball.2 (h1.trans (by linarith))

end CoarseFunctor

/-! ### Approximations of length spaces -/

section Full

private theorem conj_comp_conj {C : Type*} [Category C] {x c d e y z : C} {s : x ⟶ c} {g : c ⟶ d}
    {t : d ⟶ z} {t' : z ⟶ d} {g' : d ⟶ e} {u : e ⟶ y} (h : t ≫ t' = 𝟙 d) :
    (s ≫ g ≫ t) ≫ (t' ≫ g' ≫ u) = s ≫ (g ≫ g') ≫ u := by
  simp only [Category.assoc]
  rw [← Category.assoc t, h, Category.id_comp]

private theorem conj_comp_conj_inv {C : Type*} [Category C] {x c d z : C} {s : x ⟶ c} {g : c ⟶ d}
    [IsIso g] {t : d ⟶ z} {t' : z ⟶ d} {s' : c ⟶ x} (h : t ≫ t' = 𝟙 d) (h' : s ≫ s' = 𝟙 x) :
    (s ≫ g ≫ t) ≫ (t' ≫ inv g ≫ s') = 𝟙 x := by
  rw [conj_comp_conj h, IsIso.hom_inv_id, Category.id_comp, h']

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [IsLengthSpace Y] {ρ ε : ℝ}
  {f : X → Y}

omit [IsLengthSpace Y] in
theorem _root_.TopComb.MetricConvergence.IsApproxIsometry.dist_lt_of_dist_lt_half
    (hf : IsApproxIsometry ε f) (hε : ε < ρ / 2) (a b : X) (h : dist a b < 2 * (ρ / 4)) :
    dist (f a) (f b) < ρ := by
  linarith [hf.dist_le a b]

variable [IsLengthSpace X] (hY : ∀ y : Y, IsPathHomotopyTrivial (ball y (4 * ρ))) (hρ : 0 < ρ)
  (hf : IsApproxIsometry ε f) (hε : ε ≤ ρ / 32)

include hρ hf hε in
/-- **The functor of an approximation of length spaces is full.** Let `f` be an `ε`-isometry of
length spaces, `ε ≤ ρ / 32`, and let paths in the balls of radius `4 ρ` of `Y` with the same ends be
homotopic. Then every homotopy class of paths in `Y` between points `f x` and `f y` is the image of
a class of paths between `x` and `y`. -/
theorem exists_coarseFunctor_map_eq (x y : X)
    (g : FundamentalGroupoid.mk (f x) ⟶ FundamentalGroupoid.mk (f y)) :
    ∃ k : FundamentalGroupoid.mk x ⟶ .mk y,
      (coarseFunctor hY (show 0 < ρ / 4 by positivity)
        (hf.dist_lt_of_dist_lt_half (by linarith))).map k = g := by
  set F := coarseFunctor hY (show 0 < ρ / 4 by positivity)
    (hf.dist_lt_of_dist_lt_half (by linarith)) with hF
  have hdist {a b : X} (h : dist (f a) (f b) < 7 / 32 * ρ) : dist a b < ρ / 4 := by
    linarith [hf.dist_le' a b]
  have h16 : ρ / 16 < ρ := by linarith
  -- The classes that come from `X` after their ends have been moved a little to the image of `f`.
  let S : Subgroupoid (FundamentalGroupoid Y) :=
    { arrows := fun c d ↦ {g | ∀ (x y : X) (hx : dist (f x) c.as < ρ / 16)
        (hy : dist d.as (f y) < ρ / 16), ∃ k : FundamentalGroupoid.mk x ⟶ .mk y,
          F.map k = shortClass (hx.trans h16) ≫ g ≫ shortClass (hy.trans h16)}
      inv := fun {c d g} hg x y hx hy ↦ by
        obtain ⟨k, hk⟩ := hg y x (by rwa [dist_comm]) (by rwa [dist_comm])
        refine ⟨Groupoid.inv k, ?_⟩
        rw [Groupoid.inv_eq_inv, Groupoid.inv_eq_inv, Functor.map_inv]
        refine IsIso.inv_eq_of_hom_inv_id ?_
        rw [hk]
        exact conj_comp_conj_inv (shortClass_comp_symm hY _ _) (shortClass_comp_symm hY _ _)
      mul := fun {c d e g} hg {g'} hg' x y hx hy ↦ by
        obtain ⟨z, hz⟩ := hf.exists_dist_le d.as
        have hz' : dist (f z) d.as < ρ / 16 := by linarith
        obtain ⟨k, hk⟩ := hg x z hx (by rwa [dist_comm])
        obtain ⟨k', hk'⟩ := hg' z y hz' hy
        refine ⟨k ≫ k', ?_⟩
        rw [Functor.map_comp, hk, hk']
        exact conj_comp_conj (shortClass_comp_symm hY _ _) }
  have hS : S = ⊤ := by
    rw [eq_top_iff, ← TauCeti.FundamentalGroupoid.iSup_im_map_subtypeVal_eq_top
      (U := fun c : Y ↦ ball c (ρ / 64)) fun c ↦ ⟨c, ball_mem_nhds c (by positivity)⟩]
    refine iSup_le fun c ↦ ?_
    rw [Subgroupoid.im, Subgroupoid.map_le_iff_le_comap]
    rintro ⟨a, b, g⟩ -
    induction g using Path.Homotopic.Quotient.ind with | mk p =>
    intro x y hx hy
    have ha : dist (a.as : Y) c < ρ / 64 := mem_ball.1 a.as.2
    have hb : dist (b.as : Y) c < ρ / 64 := mem_ball.1 b.as.2
    have hx : dist (f x) a.as < ρ / 16 := hx
    have hy : dist (b.as : Y) (f y) < ρ / 16 := hy
    have hab : dist (a.as : Y) b.as < ρ := by linarith [dist_triangle_right (a.as : Y) b.as c]
    have hxy : dist (f x) (f y) < 7 / 32 * ρ := by
      linarith [dist_triangle4 (f x) a.as b.as (f y), dist_triangle_right (a.as : Y) b.as c]
    obtain ⟨q, hq⟩ := exists_path_range_subset_ball (hdist hxy)
    refine ⟨Path.Homotopic.Quotient.mk q, ?_⟩
    have hxy' : dist (f x) (f y) < ρ := hxy.trans (by linarith)
    refine (coarseFunctor_map_mk hY _ _ q hq hxy').trans ?_
    have h1 : (FundamentalGroupoid.map (ContinuousMap.subtypeVal (ball c (ρ / 64)))).map
        (Path.Homotopic.Quotient.mk p : a ⟶ b) = shortClass hab := by
      refine mk_eq_shortClass hY (w := c) hab (p.map continuous_subtype_val) ?_
      rintro _ ⟨t, rfl⟩
      exact ball_subset_ball (by linarith) (p t).2
    rw [h1]
    have hay : dist (a.as : Y) (f y) < ρ := by
      linarith [dist_triangle (a.as : Y) b.as (f y), dist_triangle_right (a.as : Y) b.as c]
    exact ((congrArg _ (shortClass_comp hY hab _ hay)).trans (shortClass_comp hY _ hay hxy')).symm
  have hg : g ∈ S.arrows _ _ := by rw [hS]; trivial
  obtain ⟨k, hk⟩ := hg x y (by simpa using by positivity) (by simpa using by positivity)
  refine ⟨k, hk.trans ?_⟩
  rw [shortClass_self hY, shortClass_self hY, Category.id_comp, Category.comp_id]

end Full

end TopComb.LengthSpaceLimits
