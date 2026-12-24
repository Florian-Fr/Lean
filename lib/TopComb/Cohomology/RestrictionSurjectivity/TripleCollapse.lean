module

public import TopComb.Cohomology.RestrictionSurjectivity.CirclePowers
public import TopComb.Cohomology.Singular
public import TopComb.ClassifyingSpaces.OrbitDimension.WangSequence
public import TopComb.EquivariantHomotopy.HomotopyRep.ConeCohomology
public import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Basic

/-!
# A space with few cohomology groups and a large subspace

Let `B` be a space with cone `CB`. We consider the space `X` of the triples `(l, w, y)`, `l ∈ CB`,
`w ∈ S¹`, `y ∈ ℂ` with `y³ = |y|³ w`, such that `l` is not the vertex of the cone if `y = 0`. The
subspace `y = 0` is `B × S¹` up to homotopy, and the part `y ≠ 0` is a circle up to homotopy. Up to
homotopy `X` is obtained from `B × S¹ × [0, 1]` by the identifications `(b, z, 0) ~ (b', z, 0)` and
`(b, z, 1) ~ (b, ζ z, 1)` for `ζ³ = 1`.

If the integer two annihilates the integral cohomology of `B` in positive degrees, then
`Hⁱ(X; ℤ) = 0` for `i ≥ 3`, by the Mayer–Vietoris sequence: `(b, z) ↦ (b, z³)` induces the identity
of `Hⁱ(B × S¹; ℤ)` for `i ≥ 2`. But the cohomology of the subspace `y = 0` can be different
from zero.

* `TopComb.TripleCollapse B`: the space `X`;
* `TopComb.TripleCollapse.subsingleton_cohomology`: the vanishing of `Hⁱ(X; ℤ)`, `i ≥ 3`;
* `TopComb.isZero_of_restrictions`: the part of the Mayer–Vietoris sequence that is used.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Set Topology TauCeti
open TopComb.PairLocalization (H pull)
open TopComb.CirclePower
open scoped unitInterval

namespace TopComb

/-! ### Pullbacks -/

section Pull

variable {K : Type} [CommRing K] (M : ModuleCat.{0} K) {X Y Z : Type} [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace Z]

/-- If `s ∘ r` is homotopic to the identity, then `r^* s^* = 1`. -/
theorem pull_pull_of_homotopic_id {r : C(X, Y)} {s : C(Y, X)}
    (h : (s.comp r).Homotopic (.id X)) (n : ℕ) (x : H M (TopCat.of X) n) :
    pull M (TopCat.ofHom r) n (pull M (TopCat.ofHom s) n x) = x :=
  (Postnikov.pull_comp r s M n x).symm.trans
    ((ConcreteCategory.congr_hom (Postnikov.pull_homotopic h M n) x).trans (Postnikov.pull_id x))

/-- A part of the Mayer–Vietoris sequence: let `Y = U ∪ V` with open sets `U`, `V`. If
`Hⁿ⁺¹(V) = 0`, if `Hⁿ⁺¹(U) → Hⁿ⁺¹(U ∩ V)` is injective and `Hⁿ(U) → Hⁿ(U ∩ V)` is surjective, then
`Hⁿ⁺¹(Y) = 0`. -/
theorem isZero_of_restrictions {U V : Set Y} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (n : ℕ) (h : Subsingleton (H M (TopCat.of V) (n + 1)))
    (hi : Function.Injective
      (pull M (TopCat.ofHom
        (ContinuousMap.inclusion (inter_subset_left (s := U) (t := V)))) (n + 1)))
    (hs : Function.Surjective
      (pull M (TopCat.ofHom (ContinuousMap.inclusion (inter_subset_left (s := U) (t := V)))) n)) :
    Subsingleton (H M (TopCat.of Y) (n + 1)) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  let R₀ := ModuleCat.of K K
  have h1 : pull M (TopCat.ofHom (ContinuousMap.subtypeVal U)) (n + 1) x = 0 := by
    apply hi
    have h2 : (ContinuousMap.subtypeVal U).comp
        (ContinuousMap.inclusion (inter_subset_left (s := U) (t := V))) =
          (ContinuousMap.subtypeVal V).comp (ContinuousMap.inclusion inter_subset_right) := rfl
    have h3 := Postnikov.pull_comp (ContinuousMap.inclusion (inter_subset_left (s := U) (t := V)))
      (ContinuousMap.subtypeVal U) M (n + 1) x
    rw [h2] at h3
    refine h3.symm.trans ((Postnikov.pull_comp _ _ M (n + 1) x).trans ?_)
    refine (congrArg (pull M _ (n + 1))
      (Subsingleton.elim (α := H M (TopCat.of V) (n + 1)) _ 0)).trans
      ((map_zero _).trans (map_zero _).symm)
  have h2 : pull M (TopCat.ofHom (ContinuousMap.subtypeVal V)) (n + 1) x = 0 :=
    Subsingleton.elim _ _
  have h3 : TopCat.singularCohomologyMayerVietorisToBiprod (X := TopCat.of Y) R₀ K M U V (n + 1) x =
      0 := by
    refine MappingTorus.biprod_ext ?_ ?_
    · refine (ConcreteCategory.congr_hom (TopCat.singularCohomologyMayerVietorisToBiprod_fst
        (X := TopCat.of Y) R₀ K M U V (n + 1)) x).trans (h1.trans (map_zero _).symm)
    · refine (ConcreteCategory.congr_hom (TopCat.singularCohomologyMayerVietorisToBiprod_snd
        (X := TopCat.of Y) R₀ K M U V (n + 1)) x).trans (h2.trans (map_zero _).symm)
  obtain ⟨z, rfl⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (TopCat.singularCohomologyMayerVietoris_exact₁ (X := TopCat.of Y) R₀ K M hU hV hUV n
      (n + 1) rfl) x h3
  obtain ⟨u, rfl⟩ := hs z
  have h4 := ConcreteCategory.congr_hom (TopCat.singularCohomologyMayerVietorisFromBiprod_δ
    (X := TopCat.of Y) R₀ K M hU hV hUV n (n + 1) rfl)
      ((biprod.inl : (TopCat.of U).singularCohomology R₀ K M n ⟶
      _ ⊞ (TopCat.of V).singularCohomology R₀ K M n) u)
  have h5 := ConcreteCategory.congr_hom (TopCat.inl_singularCohomologyMayerVietorisFromBiprod
    (X := TopCat.of Y) R₀ K M U V n) u
  refine Eq.trans (congrArg _ h5.symm) h4

end Pull

/-! ### The space -/

open PairJoin ConeCohomology

variable (B : Type) [TopologicalSpace B]

/-- The space of the triples `(l, w, y)` with `l` in the cone on `B`, `w ∈ S¹` and `y ∈ ℂ` such that
`y³ = |y|³ w`, and such that `l` is not the vertex if `y = 0`. -/
def TripleCollapse : Type :=
  {p : PairJoin B Unit × Circle × ℂ //
    p.2.2 ^ 3 = (‖p.2.2‖ : ℂ) ^ 3 * p.2.1 ∧ (p.2.2 = 0 → 0 < p.1.wt)}

namespace TripleCollapse

instance : TopologicalSpace (TripleCollapse B) := inferInstanceAs (TopologicalSpace (Subtype _))

instance [T2Space B] : T2Space (TripleCollapse B) := inferInstanceAs (T2Space (Subtype _))

variable {B}

/-- The coordinate in the cone. -/
def cone (x : TripleCollapse B) : PairJoin B Unit := x.1.1

/-- The coordinate in the circle. -/
def angle (x : TripleCollapse B) : Circle := x.1.2.1

/-- The complex coordinate. -/
def root (x : TripleCollapse B) : ℂ := x.1.2.2

@[fun_prop]
theorem continuous_cone : Continuous (cone : TripleCollapse B → _) :=
  continuous_fst.comp continuous_subtype_val

@[fun_prop]
theorem continuous_angle : Continuous (angle : TripleCollapse B → _) :=
  continuous_fst.comp (continuous_snd.comp continuous_subtype_val)

@[fun_prop]
theorem continuous_root : Continuous (root : TripleCollapse B → _) :=
  continuous_snd.comp (continuous_snd.comp continuous_subtype_val)

omit [TopologicalSpace B] in
theorem root_pow (x : TripleCollapse B) : x.root ^ 3 = (‖x.root‖ : ℂ) ^ 3 * x.angle := x.2.1

omit [TopologicalSpace B] in
theorem cone_pos (x : TripleCollapse B) (h : x.root = 0) : 0 < x.cone.wt := x.2.2 h

omit [TopologicalSpace B] in
theorem ext {x y : TripleCollapse B} (h1 : x.cone = y.cone) (h2 : x.angle = y.angle)
    (h3 : x.root = y.root) : x = y :=
  Subtype.ext (Prod.ext h1 (Prod.ext h2 h3))

/-- The neighbourhood of the subspace `y = 0` where `l` is not the vertex. -/
def near (B : Type) : Set (TripleCollapse B) := {x | 0 < x.cone.wt}

/-- The complement of the subspace `y = 0`. -/
def away (B : Type) : Set (TripleCollapse B) := {x | x.root ≠ 0}

theorem isOpen_near : IsOpen (near B) :=
  isOpen_lt continuous_const (continuous_wt.comp continuous_cone)

theorem isOpen_away : IsOpen (away B) := isOpen_ne_fun continuous_root continuous_const

omit [TopologicalSpace B] in
theorem near_union_away : near B ∪ away B = univ :=
  eq_univ_of_forall fun x ↦ (em (x.root = 0)).imp x.cone_pos id

/-- The point of the cone on the segment between `b` and `p`, for a point `p = (b, s)`. -/
def pushCone (t : I) (p : PairJoin B Unit) (h : 0 < p.wt) : PairJoin B Unit :=
  ⟨σ (t * σ p.wt), fun _ ↦ p.fst h, fun _ ↦ ()⟩

omit [TopologicalSpace B] in
theorem pushCone_pos (t : I) (p : PairJoin B Unit) (h : 0 < p.wt) : 0 < (pushCone t p h).wt := by
  have h1 : ((t * σ p.wt : I) : ℝ) < 1 := by
    have h2 : (0 : ℝ) < p.wt := h
    have h3 := t.2.1
    have h4 := t.2.2
    have h5 := p.wt.2.2
    rw [Icc.coe_mul, unitInterval.coe_symm_eq]
    nlinarith
  change (0 : ℝ) < σ (t * σ p.wt)
  rw [unitInterval.coe_symm_eq]
  linarith

omit [TopologicalSpace B] in
theorem pushCone_one (p : PairJoin B Unit) (h : 0 < p.wt) : pushCone 1 p h = p :=
  PairJoin.ext (by simp [pushCone]) (fun _ _ ↦ rfl) fun _ _ ↦ rfl

theorem pushCone_zero (p : PairJoin B Unit) (h : 0 < p.wt) :
    pushCone 0 p h = inFst B Unit (p.fst h) :=
  PairJoin.ext (by simp [pushCone, inFst]) (fun _ _ ↦ rfl) fun _ _ ↦ rfl

theorem continuous_pushCone {W : Type*} [TopologicalSpace W] {t : W → I} {p : W → PairJoin B Unit}
    (ht : Continuous t) (hp : Continuous p) (h : ∀ w, 0 < (p w).wt) :
    Continuous fun w ↦ pushCone (t w) (p w) (h w) :=
  PairJoin.continuous_of (by
      have := continuous_wt.comp hp
      change Continuous fun w ↦ σ (t w * σ (p w).wt)
      fun_prop)
    ((PairJoin.fst_comp hp h).comp continuous_subtype_val) continuous_const

/-- The points of the segment between the vertex and a point of the cone. -/
def shrinkCone (t : I) (p : PairJoin B Unit) : PairJoin B Unit :=
  ⟨t * p.wt, fun h ↦ p.fst (unitInterval.pos_iff_ne_zero.2 fun h0 ↦ by simp [h0] at h),
    fun _ ↦ ()⟩

omit [TopologicalSpace B] in
theorem shrinkCone_one (p : PairJoin B Unit) : shrinkCone 1 p = p :=
  PairJoin.ext (by simp [shrinkCone]) (fun _ _ ↦ rfl) fun _ _ ↦ rfl

omit [TopologicalSpace B] in
theorem shrinkCone_zero (p q : PairJoin B Unit) : shrinkCone 0 p = shrinkCone 0 q :=
  PairJoin.ext (by simp [shrinkCone]) (fun h _ ↦ absurd h (by simp [shrinkCone])) fun _ _ ↦ rfl

theorem continuous_shrinkCone : Continuous fun z : I × PairJoin B Unit ↦ shrinkCone z.1 z.2 :=
  PairJoin.continuous_of (by
      have := continuous_wt (X := B) (Y := Unit)
      change Continuous fun z : I × PairJoin B Unit ↦ z.1 * z.2.wt
      fun_prop)
    (PairJoin.fst_comp (f := fun w : {z : I × PairJoin B Unit // 0 < (shrinkCone z.1 z.2).wt} ↦
      w.1.2) (by fun_prop) fun w ↦ unitInterval.pos_iff_ne_zero.2 fun h0 ↦ by
        have := w.2
        simp [shrinkCone, h0] at this) continuous_const

/-- A point with the coordinates `l`, `w` and `s y`, `s ≥ 0`. -/
def scale (x : TripleCollapse B) (l : PairJoin B Unit) (s : ℝ) (hs : 0 ≤ s)
    (h : (s : ℂ) * x.root = 0 → 0 < l.wt) : TripleCollapse B :=
  ⟨(l, x.angle, s * x.root), by
    dsimp only
    rw [mul_pow, root_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs, Complex.ofReal_mul,
      mul_pow, mul_assoc], h⟩

/-! ### Homotopies -/

/-- The product of the circle and `B`. -/
abbrev Cyl (B : Type) : Type := TopCat.sphere.{0} 1 × B

/-- The map `(z, b) ↦ (z³, b)`. -/
def cube : C(Cyl B, Cyl B) := (power 3).hom.prodMap (.id B)

/-- The coordinates `(w, b)` on the neighbourhood of `y = 0`. -/
def nearCoord : C(near B, Cyl B) :=
  ⟨fun x ↦ (circleSphere x.1.angle, x.1.cone.fst x.2),
    (circleSphere.continuous.comp (by fun_prop)).prodMk
      (PairJoin.fst_comp (by fun_prop) fun x : near B ↦ x.2)⟩

/-- The point `(b, w, 0)`. -/
def zeroPoint (b : B) (w : Circle) : TripleCollapse B :=
  ⟨(inFst B Unit b, w, 0), by simp, fun _ ↦ zero_lt_one⟩

theorem continuous_zeroPoint : Continuous fun p : B × Circle ↦ zeroPoint p.1 p.2 :=
  Continuous.subtype_mk (((inFst B Unit).continuous.comp _root_.continuous_fst).prodMk
    (_root_.continuous_snd.prodMk continuous_const)) _

/-- The subspace `y = 0`: the points `(b, w, 0)`. -/
def nearPoint : C(Cyl B, near B) :=
  ⟨fun p ↦ ⟨zeroPoint p.2 (circleSphere.symm p.1), (zero_lt_one : (0 : I) < 1)⟩,
    (continuous_zeroPoint.comp (_root_.continuous_snd.prodMk
      (circleSphere.symm.continuous.comp _root_.continuous_fst))).subtype_mk _⟩

/-- The neighbourhood of `y = 0` contracts to `y = 0`. -/
theorem near_homotopic : (nearPoint.comp nearCoord).Homotopic (.id (near B)) := by
  refine ⟨⟨⟨fun z ↦ ⟨z.2.1.scale (pushCone z.1 z.2.1.cone z.2.2) z.1 z.1.2.1
    fun _ ↦ pushCone_pos _ _ _, pushCone_pos _ _ _⟩, ?_⟩, fun x ↦ ?_, fun x ↦ ?_⟩⟩
  · refine (Continuous.subtype_mk ((continuous_pushCone (by fun_prop) (by fun_prop) _).prodMk
      (Continuous.prodMk (by fun_prop) ?_)) _).subtype_mk _
    exact (Complex.continuous_ofReal.comp (by fun_prop)).mul (by fun_prop)
  · refine Subtype.ext (ext (pushCone_zero x.1.cone x.2) ?_ ?_)
    · exact (circleSphere.symm_apply_apply x.1.angle).symm
    · exact (congrArg (· * x.1.root) Complex.ofReal_zero).trans (zero_mul x.1.root)
  · refine Subtype.ext (ext (pushCone_one _ _) rfl ?_)
    exact (congrArg (· * _) Complex.ofReal_one).trans (one_mul _)

/-- The direction `y / |y|` of a number `y ≠ 0`. -/
def direction (y : ℂ) (h : y ≠ 0) : Circle :=
  ⟨(‖y‖⁻¹ : ℝ) * y, mem_sphere_zero_iff_norm.2 (by
    rw [norm_mul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)])⟩

theorem continuous_direction {W : Type*} [TopologicalSpace W] {f : W → ℂ} (hf : Continuous f)
    (h : ∀ w, f w ≠ 0) : Continuous fun w ↦ direction (f w) (h w) :=
  ((Complex.continuous_ofReal.comp (hf.norm.inv₀ fun w ↦ norm_ne_zero_iff.2 (h w))).mul
    hf).subtype_mk _

omit [TopologicalSpace B] in
theorem direction_pow (x : TripleCollapse B) (h : x.root ≠ 0) :
    direction x.root h ^ 3 = x.angle := by
  refine Circle.ext ?_
  have h1 : (‖x.root‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h)
  rw [Circle.coe_pow]
  change ((‖x.root‖⁻¹ : ℝ) * x.root) ^ 3 = (x.angle : ℂ)
  rw [mul_pow, root_pow, Complex.ofReal_inv, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ h1, one_pow,
    one_mul]

/-- The point `(l, z³, z)`. -/
def unitPoint (l : PairJoin B Unit) (z : Circle) : TripleCollapse B :=
  ⟨(l, z ^ 3, z), by simp [Circle.norm_coe], fun h ↦ absurd h (Circle.coe_ne_zero z)⟩

theorem continuous_unitPoint : Continuous fun p : PairJoin B Unit × Circle ↦ unitPoint p.1 p.2 :=
  Continuous.subtype_mk (by fun_prop) _

/-- The numbers `(1 - t) / |y| + t`. -/
def factor (t : I) (y : ℂ) : ℝ := (1 - t) * ‖y‖⁻¹ + t

theorem factor_pos (t : I) {y : ℂ} (h : y ≠ 0) : 0 < factor t y := by
  have h1 : 0 < ‖y‖⁻¹ := inv_pos.2 (norm_pos_iff.2 h)
  have h2 := t.2.1
  have h3 := t.2.2
  unfold factor
  rcases h2.eq_or_lt with h4 | h4
  · rw [← h4]; linarith
  · have : 0 ≤ (1 - (t : ℝ)) * ‖y‖⁻¹ := mul_nonneg (by linarith) h1.le
    linarith

theorem continuous_factor {W : Type*} [TopologicalSpace W] {t : W → I} {f : W → ℂ}
    (ht : Continuous t) (hf : Continuous f) (h : ∀ w, f w ≠ 0) :
    Continuous fun w ↦ factor (t w) (f w) := by
  have := hf.norm.inv₀ fun w ↦ norm_ne_zero_iff.2 (h w)
  unfold factor
  exact ((continuous_const.sub (continuous_subtype_val.comp ht)).mul this).add
    (continuous_subtype_val.comp ht)

/-- The homotopy from `(l, w, y)` to `(l', w, y / |y|)`. -/
def radialPoint (t : I) (x : TripleCollapse B) (h : x.root ≠ 0) (l : PairJoin B Unit) :
    TripleCollapse B :=
  x.scale l (factor t x.root) (factor_pos t h).le fun h0 ↦
    absurd h0 (mul_ne_zero (Complex.ofReal_ne_zero.2 (factor_pos t h).ne') h)

theorem continuous_radialPoint {W : Type*} [TopologicalSpace W] {t : W → I}
    {f : W → TripleCollapse B} {l : W → PairJoin B Unit} (ht : Continuous t) (hf : Continuous f)
    (hl : Continuous l) (h : ∀ w, (f w).root ≠ 0) :
    Continuous fun w ↦ radialPoint (t w) (f w) (h w) (l w) :=
  Continuous.subtype_mk (hl.prodMk ((continuous_angle.comp hf).prodMk
    ((Complex.continuous_ofReal.comp (continuous_factor ht (continuous_root.comp hf) h)).mul
      (continuous_root.comp hf)))) _

omit [TopologicalSpace B] in
theorem radialPoint_one (x : TripleCollapse B) (h : x.root ≠ 0) :
    radialPoint 1 x h x.cone = x := by
  refine ext rfl rfl ?_
  change ((factor 1 x.root : ℝ) : ℂ) * x.root = x.root
  simp [factor]

omit [TopologicalSpace B] in
theorem radialPoint_zero (x : TripleCollapse B) (h : x.root ≠ 0) (l : PairJoin B Unit) :
    radialPoint 0 x h l = unitPoint l (direction x.root h) := by
  refine ext rfl (direction_pow x h).symm ?_
  change ((factor 0 x.root : ℝ) : ℂ) * x.root = (‖x.root‖⁻¹ : ℝ) * x.root
  simp [factor]

omit [TopologicalSpace B] in
theorem radialPoint_root (t : I) (x : TripleCollapse B) (h : x.root ≠ 0) (l : PairJoin B Unit) :
    (radialPoint t x h l).root ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.2 (factor_pos t h).ne') h

/-- The points `(b, z³, z)` of the intersection. -/
def overlapPoint : C(Cyl B, ↥(near B ∩ away B)) :=
  ⟨fun p ↦ ⟨unitPoint (inFst B Unit p.2) (circleSphere.symm p.1),
    (zero_lt_one : (0 : I) < 1),
    Circle.coe_ne_zero _⟩, (continuous_unitPoint.comp
      (((inFst B Unit).continuous.comp _root_.continuous_snd).prodMk
        (circleSphere.symm.continuous.comp _root_.continuous_fst))).subtype_mk _⟩

/-- The coordinates `(y / |y|, b)` of the intersection. -/
def overlapCoord : C(↥(near B ∩ away B), Cyl B) :=
  ⟨fun x ↦ (circleSphere (direction x.1.root x.2.2), x.1.cone.fst x.2.1),
    (circleSphere.continuous.comp (continuous_direction (by fun_prop) fun x ↦ x.2.2)).prodMk
      (PairJoin.fst_comp (by fun_prop) fun x : ↥(near B ∩ away B) ↦ x.2.1)⟩

/-- The intersection is homotopy equivalent to `S¹ × B`. -/
theorem overlap_homotopic :
    (overlapPoint.comp overlapCoord).Homotopic (.id ↥(near B ∩ away B)) := by
  refine ⟨⟨⟨fun z ↦ ⟨radialPoint z.1 z.2.1 z.2.2.2 (pushCone z.1 z.2.1.cone z.2.2.1),
    pushCone_pos _ _ _, radialPoint_root _ _ _ _⟩, ?_⟩, fun x ↦ ?_, fun x ↦ ?_⟩⟩
  · exact (continuous_radialPoint (by fun_prop) (by fun_prop)
      (continuous_pushCone (by fun_prop) (by fun_prop) _) _).subtype_mk _
  · refine Subtype.ext ((radialPoint_zero x.1 x.2.2 _).trans ?_)
    change unitPoint _ _ = unitPoint _ (circleSphere.symm (circleSphere _))
    rw [Homeomorph.symm_apply_apply]
    exact congrArg (unitPoint · _) (pushCone_zero _ _)
  · refine Subtype.ext (Eq.trans ?_ (radialPoint_one _ x.2.2))
    exact congrArg (radialPoint 1 x.1 x.2.2) (pushCone_one _ _)

/-- The points `(vertex, z³, z)`, for a point `b₀` of `B`. -/
def awayPoint (b₀ : B) : C(TopCat.sphere.{0} 1, away B) :=
  ⟨fun z ↦ ⟨unitPoint (shrinkCone 0 (inFst B Unit b₀)) (circleSphere.symm z),
    Circle.coe_ne_zero _⟩, (continuous_unitPoint.comp (continuous_const.prodMk
      circleSphere.symm.continuous)).subtype_mk _⟩

/-- The direction of `y` on the part `y ≠ 0`. -/
def awayCoord : C(away B, TopCat.sphere.{0} 1) :=
  ⟨fun x ↦ circleSphere (direction x.1.root x.2),
    circleSphere.continuous.comp (continuous_direction (by fun_prop) fun x ↦ x.2)⟩

/-- The part `y ≠ 0` is homotopy equivalent to a circle. -/
theorem away_homotopic (b₀ : B) : ((awayPoint b₀).comp awayCoord).Homotopic (.id (away B)) := by
  refine ⟨⟨⟨fun z ↦ ⟨radialPoint z.1 z.2.1 z.2.2 (shrinkCone z.1 z.2.1.cone),
    radialPoint_root _ _ _ _⟩, ?_⟩, fun x ↦ ?_, fun x ↦ ?_⟩⟩
  · exact (continuous_radialPoint (by fun_prop) (by fun_prop)
      (continuous_shrinkCone.comp (Continuous.prodMk (by fun_prop) (by fun_prop))) _).subtype_mk _
  · refine Subtype.ext ((radialPoint_zero x.1 x.2 _).trans ?_)
    change unitPoint _ _ = unitPoint _ (circleSphere.symm (circleSphere _))
    rw [Homeomorph.symm_apply_apply]
    exact congrArg (unitPoint · _) (shrinkCone_zero _ _)
  · refine Subtype.ext (Eq.trans ?_ (radialPoint_one _ x.2))
    exact congrArg (radialPoint 1 x.1 x.2) (shrinkCone_one _)

/-- The coordinates `(w, b)` of the point `(b, z³, z)` are `(z³, b)`. -/
theorem nearCoord_overlapPoint :
    (nearCoord.comp (ContinuousMap.inclusion inter_subset_left)).comp overlapPoint =
      (cube : C(Cyl B, Cyl B)) := rfl

/-! ### Cohomology -/

variable (hB : ∀ n, ∀ x : H (ModuleCat.of ℤ ℤ) (TopCat.of B) (n + 1), 2 • x = 0)

include hB

/-- The map `(z, b) ↦ (z³, b)` induces the identity in degrees at least two. -/
theorem pull_cube (n : ℕ) (x : H (ModuleCat.of ℤ ℤ) (TopCat.of (Cyl B)) (n + 2)) :
    pull (ModuleCat.of ℤ ℤ) (TopCat.ofHom cube) (n + 2) x = x :=
  pull_power_prod (B := TopCat.of B) (n := n + 1) (k := 2) (hB n) x

/-- **The cohomology of `X`**: if the integer two annihilates the cohomology of `B` in positive
degrees, then `Hⁱ(X; ℤ) = 0` for `i ≥ 3`. -/
theorem subsingleton_cohomology (b₀ : B) {i : ℕ} (hi : 2 < i) :
    Subsingleton (H (ModuleCat.of ℤ ℤ) (TopCat.of (TripleCollapse B)) i) := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 + 1 := ⟨i - 3, by omega⟩
  let M := ModuleCat.of ℤ ℤ
  let j : C(↥(near B ∩ away B), near B) := ContinuousMap.inclusion inter_subset_left
  have hj (k : ℕ) (q : H M (TopCat.of (Cyl B)) k) :
      pull M (TopCat.ofHom overlapPoint) k (pull M (TopCat.ofHom j) k
        (pull M (TopCat.ofHom nearCoord) k q)) = pull M (TopCat.ofHom cube) k q :=
    ((congrArg _ (Postnikov.pull_comp j nearCoord M k q)).symm.trans
      (Postnikov.pull_comp overlapPoint (nearCoord.comp j) M k q).symm)
  refine isZero_of_restrictions M isOpen_near isOpen_away near_union_away (n + 2) ?_ ?_ ?_
  · refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    have h := ModuleCat.subsingleton_of_isZero
      (isZero_singularCohomology_topCatSphere_of_ne ℤ M 1 (n + 2) (by omega))
    rw [← pull_pull_of_homotopic_id M (away_homotopic b₀) (n + 2 + 1) x]
    exact (congrArg _ (h.elim _ 0)).trans (map_zero _)
  · refine (injective_iff_map_eq_zero _).2 fun u hu ↦ ?_
    rw [← pull_pull_of_homotopic_id M near_homotopic (n + 2 + 1) u] at hu ⊢
    have h := hj (n + 2 + 1) (pull M (TopCat.ofHom nearPoint) _ u)
    rw [pull_cube hB (n + 1)] at h
    rw [← h]
    exact (congrArg _ ((congrArg _ hu).trans (map_zero _))).trans (map_zero _)
  · intro z
    let q := pull M (TopCat.ofHom overlapPoint) (n + 2) z
    refine ⟨pull M (TopCat.ofHom nearCoord) (n + 2) q, ?_⟩
    have h := hj (n + 2) q
    rw [pull_cube hB n] at h
    refine (pull_pull_of_homotopic_id M overlap_homotopic (n + 2) _).symm.trans ?_
    exact (congrArg _ h).trans (pull_pull_of_homotopic_id M overlap_homotopic (n + 2) z)

end TripleCollapse

end TopComb
