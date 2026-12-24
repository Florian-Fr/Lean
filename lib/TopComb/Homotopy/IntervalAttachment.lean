module

public import Mathlib.Analysis.Normed.Module.Convex
public import TopComb.BorsukUlam
public import TopComb.Homotopy.AttachEquiv
public import TopComb.TransformationGroups.TwistedCircleBundle
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Topology.Homotopy.Contractible
import TauCeti.Topology.Homotopy.Extension.Prod

/-!
# Spaces with an attached interval, and the torus with a disk

* `AttachedInterval a b`: the space obtained from `X` by attaching the interval `[0, 1]` at its two
  ends to the points `a` and `b`.
* `PointWedge x₀ y₀`: the wedge of `X` and `Y`, the union in which `x₀` and `y₀` are identified.
* `TorusWithDisk`: the torus `S¹ × S¹` with a disk that is attached along the circle `S¹ × {1}`.

## Main results

* `exists_homotopyEquiv_attachedInterval`: for a path connected space `X`, the space
  `AttachedInterval a b` is homotopy equivalent to the wedge of `X` and the circle.
* `nonempty_homotopyEquiv_torusWithDisk`: the torus with a disk is homotopy equivalent to the sphere
  `S²` with an interval that is attached at the two poles, and hence to the wedge of `S²` and `S¹`.

Both spaces in the second statement are obtained by gluing the two ends of the cylinder
`S¹ × [0, 1]` to a contractible space: to the disk, and to the interval.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set TauCeti Topology unitInterval
open TopComb.CircleTwist TopComb.Examples
open scoped ContinuousMap

namespace TopComb

/-! ### Definitions -/

/-- The identification of the ends `0` and `1` of the interval with the points `a` and `b`. -/
inductive AttachedIntervalRel {X : Type*} (a b : X) : X ⊕ I → X ⊕ I → Prop
  /-- The end `0` is glued to `a`. -/
  | zero : AttachedIntervalRel a b (.inl a) (.inr 0)
  /-- The end `1` is glued to `b`. -/
  | one : AttachedIntervalRel a b (.inl b) (.inr 1)

/-- The space obtained from `X` by attaching the interval at its two ends to `a` and `b`. -/
abbrev AttachedInterval {X : Type*} (a b : X) : Type _ := Quot (AttachedIntervalRel a b)

/-- The identification of the points `x₀` and `y₀`. -/
inductive PointWedgeRel {X Y : Type*} (x₀ : X) (y₀ : Y) : X ⊕ Y → X ⊕ Y → Prop
  /-- The point `x₀` is glued to `y₀`. -/
  | point : PointWedgeRel x₀ y₀ (.inl x₀) (.inr y₀)

/-- The wedge of `X` and `Y` at the points `x₀` and `y₀`. -/
abbrev PointWedge {X Y : Type*} (x₀ : X) (y₀ : Y) : Type _ := Quot (PointWedgeRel x₀ y₀)

/-- The identification of the boundary point `z` of the disk with the point `(z, 1)` of the
torus. -/
inductive TorusWithDiskRel :
    (Circle × Circle) ⊕ Metric.closedBall (0 : ℂ) 1 →
      (Circle × Circle) ⊕ Metric.closedBall (0 : ℂ) 1 → Prop
  /-- The boundary point `z` is glued to `(z, 1)`. -/
  | glue (z : Circle) : TorusWithDiskRel (.inl (z, 1)) (.inr ⟨z, by simp⟩)

/-- The torus with a disk that is attached along the circle `S¹ × {1}`. -/
abbrev TorusWithDisk : Type := Quot TorusWithDiskRel

/-! ### Pushouts -/

private theorem isPushout_of_exists_desc {A B Y Z : TopCat.{0}} {i : A ⟶ B} {f : A ⟶ Y} {j : B ⟶ Z}
    {k : Y ⟶ Z} (comm : ∀ a, j (i a) = k (f a)) (hs : ∀ z, (∃ b, j b = z) ∨ ∃ y, k y = z)
    (h : ∀ (T : TopCat.{0}) (u : C(B, T)) (v : C(Y, T)), (∀ a, u (i a) = v (f a)) →
      ∃ l : C(Z, T), (∀ b, l (j b) = u b) ∧ ∀ y, l (k y) = v y) : IsPushout i f j k := by
  have hc : i ≫ j = f ≫ k := by
    ext a
    exact comm a
  have hd (s : Limits.PushoutCocone i f) : ∃ l : Z ⟶ s.pt, j ≫ l = s.inl ∧ k ≫ l = s.inr := by
    obtain ⟨l, h1, h2⟩ := h s.pt s.inl.hom s.inr.hom
      fun a => ConcreteCategory.congr_hom s.condition a
    exact ⟨TopCat.ofHom l, by ext b; exact h1 b, by ext y; exact h2 y⟩
  choose l h1 h2 using hd
  refine ⟨⟨hc⟩, ⟨Limits.PushoutCocone.IsColimit.mk hc l h1 h2 fun s m hm1 hm2 => ?_⟩⟩
  ext z
  obtain ⟨b, rfl⟩ | ⟨y, rfl⟩ := hs z
  · exact (ConcreteCategory.congr_hom hm1 b).trans (ConcreteCategory.congr_hom (h1 s) b).symm
  · exact (ConcreteCategory.congr_hom hm2 y).trans (ConcreteCategory.congr_hom (h2 s) y).symm

/-- The inclusion of the two ends of the interval. -/
private def ends : C(Bool, I) := ⟨fun b => if b then 1 else 0, continuous_of_discreteTopology⟩

private theorem injective_ends : Function.Injective ends := by
  intro a b h
  cases a <;> cases b
  exacts [rfl, (zero_ne_one h).elim, (one_ne_zero h).elim, rfl]

private theorem range_ends : range ends = ({0, 1} : Set I) := by
  ext t
  constructor
  · rintro ⟨b, rfl⟩
    cases b
    exacts [Or.inl rfl, Or.inr rfl]
  · rintro (rfl | rfl)
    exacts [⟨false, rfl⟩, ⟨true, rfl⟩]

/-! ### The interval -/

section Interval

variable {X : Type} [TopologicalSpace X]

private def pair (a b : X) : C(Bool, X) := ⟨fun e => if e then b else a,
  continuous_of_discreteTopology⟩

private theorem isPushout_attachedInterval (a b : X) :
    IsPushout (TopCat.ofHom ends) (TopCat.ofHom (pair a b))
      (TopCat.ofHom (⟨fun t => Quot.mk _ (.inr t), continuous_quot_mk.comp continuous_inr⟩ :
        C(I, AttachedInterval a b)))
      (TopCat.ofHom (⟨fun x => Quot.mk _ (.inl x), continuous_quot_mk.comp continuous_inl⟩ :
        C(X, AttachedInterval a b))) := by
  refine isPushout_of_exists_desc (fun e => ?_) ?_ fun T u v h => ?_
  · cases e
    exacts [(Quot.sound .zero).symm, (Quot.sound .one).symm]
  · rintro ⟨x | t⟩
    exacts [Or.inr ⟨x, rfl⟩, Or.inl ⟨t, rfl⟩]
  · refine ⟨⟨Quot.lift (Sum.elim v u) ?_, continuous_quot_lift _ (by fun_prop)⟩, fun _ => rfl,
      fun _ => rfl⟩
    rintro _ _ (_ | _)
    exacts [(h false).symm, (h true).symm]

private theorem isPushout_pointWedge (x₀ : X) :
    IsPushout (TopCat.ofHom ends) (TopCat.ofHom (pair x₀ x₀))
      (TopCat.ofHom (⟨fun t => Quot.mk _ (.inr (expI t)),
        continuous_quot_mk.comp (continuous_inr.comp expI.continuous)⟩ :
        C(I, PointWedge x₀ (1 : Circle))))
      (TopCat.ofHom (⟨fun x => Quot.mk _ (.inl x), continuous_quot_mk.comp continuous_inl⟩ :
        C(X, PointWedge x₀ (1 : Circle)))) := by
  have h0 : expI 0 = 1 := by simp [expI]
  have h1 : expI 1 = 1 := expI_zero_eq_one.symm.trans h0
  refine isPushout_of_exists_desc (fun e => ?_) ?_ fun T u v h => ?_
  · cases e
    · exact (congrArg (fun z => Quot.mk _ (Sum.inr z)) h0).trans (Quot.sound .point).symm
    · exact (congrArg (fun z => Quot.mk _ (Sum.inr z)) h1).trans (Quot.sound .point).symm
  · rintro ⟨x | z⟩
    · exact Or.inr ⟨x, rfl⟩
    · obtain ⟨t, rfl⟩ := expI_surjective z
      exact Or.inl ⟨t, rfl⟩
  · have hu0 : u 0 = v x₀ := h false
    have hu1 : u 1 = v x₀ := h true
    have hf : Function.FactorsThrough u expI := by
      intro s t hst
      obtain rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := expI_eq_cases hst
      exacts [rfl, hu0.trans hu1.symm, hu1.trans hu0.symm]
    let w : C(Circle, T) := isQuotientMap_expI.lift u hf
    have hw (t : I) : w (expI t) = u t :=
      congrArg (fun f : C(I, T) => f t) (isQuotientMap_expI.lift_comp u hf)
    refine ⟨⟨Quot.lift (Sum.elim v w) ?_, continuous_quot_lift _ (by fun_prop)⟩, hw, fun _ => rfl⟩
    rintro _ _ ⟨⟩
    exact hu0.symm.trans ((hw 0).symm.trans (congrArg w h0))

/-- **A space with an interval attached at both ends.** If `X` is path connected, then the space
obtained from `X` by attaching an interval at its two ends to arbitrary points `a` and `b` is
homotopy equivalent to the wedge of `X` and the circle, by a map that is the identity on `X`. -/
theorem exists_homotopyEquiv_attachedInterval [PathConnectedSpace X] (a b x₀ : X) :
    ∃ E : AttachedInterval a b ≃ₕ PointWedge x₀ (1 : Circle),
      ∀ x, E (Quot.mk _ (.inl x)) = Quot.mk _ (.inl x) := by
  have hemb : IsEmbedding ends :=
    (ends.continuous.isClosedEmbedding injective_ends).isEmbedding
  have hA : HasHomotopyExtensionProperty (range ends) := by
    rw [range_ends]
    exact hasHomotopyExtensionProperty_zero_one
  obtain ⟨γ⟩ := PathConnectedSpace.joined a x₀
  obtain ⟨δ⟩ := PathConnectedSpace.joined b x₀
  have hhom : (pair a b).Homotopic (pair x₀ x₀) := by
    refine ⟨⟨⟨fun p => if p.2 then δ p.1 else γ p.1, ?_⟩, fun e => ?_, fun e => ?_⟩⟩
    · refine continuous_prod_of_discrete_right.2 fun e => ?_
      cases e
      · simpa using γ.continuous
      · simpa using δ.continuous
    · cases e <;> simp [pair]
    · cases e <;> simp [pair]
  exact exists_homotopyEquiv_attach_of_homotopic (isPushout_attachedInterval a b)
    (isPushout_pointWedge x₀) hemb hA (ContinuousMap.HomotopyEquiv.refl X) hhom

end Interval

/-! ### The sphere as a quotient of the cylinder -/

/-- The point `(√(1 - (2t - 1)²) z, 2t - 1)` of the sphere. -/
private def cylinderToSphereFun (p : Circle × I) : EuclideanSpace ℝ (Fin 3) :=
  !₂[√(1 - (2 * p.2 - 1) ^ 2) * (p.1 : ℂ).re, √(1 - (2 * p.2 - 1) ^ 2) * (p.1 : ℂ).im,
    2 * p.2 - 1]

private theorem circle_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have := z.normSq_coe
  rw [Complex.normSq_apply] at this
  linear_combination this

private theorem height_sq (t : I) : 0 ≤ 1 - (2 * (t : ℝ) - 1) ^ 2 := by
  have h1 := t.2.1
  have h2 := t.2.2
  nlinarith [mul_nonneg h1 (sub_nonneg.2 h2)]

private theorem mem_sphere_iff_sq (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↔ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg x) two_ne_zero,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

private def cylinderToSphere : C(Circle × I, Sphere 2) :=
  ⟨fun p => ⟨cylinderToSphereFun p, by
    rw [mem_sphere_iff_sq]
    change (_ * _) ^ 2 + (_ * _) ^ 2 + (2 * (p.2 : ℝ) - 1) ^ 2 = 1
    have h1 := Real.sq_sqrt (height_sq p.2)
    have h2 := circle_sq p.1
    linear_combination √(1 - (2 * (p.2 : ℝ) - 1) ^ 2) ^ 2 * h2 + h1⟩, by
    refine Continuous.subtype_mk ?_ _
    unfold cylinderToSphereFun
    fun_prop⟩

private theorem cylinderToSphere_surjective : Function.Surjective cylinderToSphere := by
  rintro ⟨x, hx⟩
  have hx' := (mem_sphere_iff_sq x).1 hx
  have hs : √(1 - x 2 ^ 2) ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [Real.sq_sqrt (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])]
    linarith
  have ht : 2 * ((x 2 + 1) / 2) - 1 = x 2 := by ring
  have hmem : (x 2 + 1) / 2 ∈ I := by
    have := abs_le_one_iff_mul_self_le_one.2
      (show x 2 * x 2 ≤ 1 by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
    have := abs_le.1 this
    constructor <;> linarith
  suffices h : ∃ z : Circle, √(1 - x 2 ^ 2) * (z : ℂ).re = x 0 ∧
      √(1 - x 2 ^ 2) * (z : ℂ).im = x 1 by
    obtain ⟨z, h1, h2⟩ := h
    refine ⟨(z, ⟨(x 2 + 1) / 2, hmem⟩), Subtype.ext (PiLp.ext fun i => ?_)⟩
    change !₂[√(1 - (2 * ((x 2 + 1) / 2) - 1) ^ 2) * (z : ℂ).re,
      √(1 - (2 * ((x 2 + 1) / 2) - 1) ^ 2) * (z : ℂ).im, 2 * ((x 2 + 1) / 2) - 1] i = x i
    rw [ht, h1, h2]
    fin_cases i <;> rfl
  by_cases h0 : √(1 - x 2 ^ 2) = 0
  · rw [h0] at hs ⊢
    have h1 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have h2 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    exact ⟨1, by rw [h1, zero_mul], by rw [h2, zero_mul]⟩
  · refine ⟨⟨⟨x 0 / √(1 - x 2 ^ 2), x 1 / √(1 - x 2 ^ 2)⟩, mem_sphere_zero_iff_norm.2 ?_⟩,
      mul_div_cancel₀ _ h0, mul_div_cancel₀ _ h0⟩
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, Complex.sq_norm,
      Complex.normSq_mk]
    field_simp
    linarith

private theorem cylinderToSphere_eq {z w : Circle} {s t : I}
    (h : cylinderToSphere (z, s) = cylinderToSphere (w, t)) :
    s = t ∧ (z = w ∨ s = 0 ∨ s = 1) := by
  have h' := congrArg Subtype.val h
  have h0 : √(1 - (2 * (s : ℝ) - 1) ^ 2) * (z : ℂ).re =
      √(1 - (2 * (t : ℝ) - 1) ^ 2) * (w : ℂ).re := congrArg (fun x => x.ofLp 0) h'
  have h1 : √(1 - (2 * (s : ℝ) - 1) ^ 2) * (z : ℂ).im =
      √(1 - (2 * (t : ℝ) - 1) ^ 2) * (w : ℂ).im := congrArg (fun x => x.ofLp 1) h'
  have h2 : 2 * (s : ℝ) - 1 = 2 * (t : ℝ) - 1 := congrArg (fun x => x.ofLp 2) h'
  obtain rfl : s = t := Subtype.ext (by linarith)
  refine ⟨rfl, ?_⟩
  by_cases hs : √(1 - (2 * (s : ℝ) - 1) ^ 2) = 0
  · have h3 : (s : ℝ) * (1 - s) = 0 := by
      have := Real.sq_sqrt (height_sq s)
      rw [hs] at this
      linarith
    rcases mul_eq_zero.1 h3 with h | h
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr (Subtype.ext (show (s : ℝ) = 1 by linarith)))
  · exact Or.inl (Circle.ext (Complex.ext (mul_left_cancel₀ hs h0) (mul_left_cancel₀ hs h1)))

private theorem cylinderToSphere_zero (z w : Circle) :
    cylinderToSphere (z, 0) = cylinderToSphere (w, 0) := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  change cylinderToSphereFun _ i = cylinderToSphereFun _ i
  fin_cases i <;> simp [cylinderToSphereFun]

private theorem cylinderToSphere_one (z w : Circle) :
    cylinderToSphere (z, 1) = cylinderToSphere (w, 1) := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  change cylinderToSphereFun _ i = cylinderToSphereFun _ i
  fin_cases i <;> norm_num [cylinderToSphereFun]

private theorem isQuotientMap_cylinderToSphere : IsQuotientMap cylinderToSphere :=
  cylinderToSphere.continuous.isClosedMap.isQuotientMap cylinderToSphere.continuous
    cylinderToSphere_surjective

/-! ### The torus with a disk -/

private def cylinderEnds : C(Circle × Bool, Circle × I) := (ContinuousMap.id Circle).prodMap ends

private def southPole : Sphere 2 := cylinderToSphere (1, 0)

private def northPole : Sphere 2 := cylinderToSphere (1, 1)

private theorem isPushout_sphere :
    IsPushout (TopCat.ofHom cylinderEnds) (TopCat.ofHom (ends.comp ContinuousMap.snd))
      (TopCat.ofHom (⟨fun p => Quot.mk _ (.inl (cylinderToSphere p)),
        continuous_quot_mk.comp (continuous_inl.comp cylinderToSphere.continuous)⟩ :
        C(Circle × I, AttachedInterval southPole northPole)))
      (TopCat.ofHom (⟨fun t => Quot.mk _ (.inr t), continuous_quot_mk.comp continuous_inr⟩ :
        C(I, AttachedInterval southPole northPole))) := by
  refine isPushout_of_exists_desc ?_ ?_ fun T u v h => ?_
  · rintro ⟨z, e⟩
    cases e
    · exact (congrArg (fun x => Quot.mk _ (Sum.inl x)) (cylinderToSphere_zero z 1)).trans
        (Quot.sound .zero)
    · exact (congrArg (fun x => Quot.mk _ (Sum.inl x)) (cylinderToSphere_one z 1)).trans
        (Quot.sound .one)
  · rintro ⟨x | t⟩
    · obtain ⟨p, rfl⟩ := cylinderToSphere_surjective x
      exact Or.inl ⟨p, rfl⟩
    · exact Or.inr ⟨t, rfl⟩
  · have hu0 (z : Circle) : u (z, 0) = v 0 := h (z, false)
    have hu1 (z : Circle) : u (z, 1) = v 1 := h (z, true)
    have hf : Function.FactorsThrough u cylinderToSphere := by
      rintro ⟨z, s⟩ ⟨w, t⟩ hst
      obtain ⟨rfl, rfl | rfl | rfl⟩ := cylinderToSphere_eq hst
      exacts [rfl, (hu0 z).trans (hu0 w).symm, (hu1 z).trans (hu1 w).symm]
    let l : C(Sphere 2, T) := isQuotientMap_cylinderToSphere.lift u hf
    have hl (p : Circle × I) : l (cylinderToSphere p) = u p :=
      congrArg (fun f : C(Circle × I, T) => f p) (isQuotientMap_cylinderToSphere.lift_comp u hf)
    refine ⟨⟨Quot.lift (Sum.elim l v) ?_, continuous_quot_lift _ (by fun_prop)⟩, hl, fun _ => rfl⟩
    rintro _ _ (_ | _)
    exacts [(hl _).trans (hu0 1), (hl _).trans (hu1 1)]

private def circleToDisk : C(Circle, Metric.closedBall (0 : ℂ) 1) :=
  ⟨fun z => ⟨z, by simp⟩, by fun_prop⟩

private theorem isPushout_torusWithDisk :
    IsPushout (TopCat.ofHom cylinderEnds) (TopCat.ofHom (circleToDisk.comp ContinuousMap.fst))
      (TopCat.ofHom (⟨fun p => Quot.mk _ (.inl (p.1, expI p.2)),
        continuous_quot_mk.comp (by fun_prop)⟩ : C(Circle × I, TorusWithDisk)))
      (TopCat.ofHom (⟨fun x => Quot.mk _ (.inr x), continuous_quot_mk.comp continuous_inr⟩ :
        C(Metric.closedBall (0 : ℂ) 1, TorusWithDisk))) := by
  have h0 : expI 0 = 1 := by simp [expI]
  have h1 : expI 1 = 1 := expI_zero_eq_one.symm.trans h0
  refine isPushout_of_exists_desc ?_ ?_ fun T u v h => ?_
  · rintro ⟨z, e⟩
    cases e
    · exact (congrArg (fun x => Quot.mk _ (Sum.inl (z, x))) h0).trans (Quot.sound (.glue z))
    · exact (congrArg (fun x => Quot.mk _ (Sum.inl (z, x))) h1).trans (Quot.sound (.glue z))
  · rintro ⟨⟨z, w⟩ | x⟩
    · obtain ⟨t, rfl⟩ := expI_surjective w
      exact Or.inl ⟨(z, t), rfl⟩
    · exact Or.inr ⟨x, rfl⟩
  · have hu0 (z : Circle) : u (z, 0) = v (circleToDisk z) := h (z, false)
    have hu1 (z : Circle) : u (z, 1) = v (circleToDisk z) := h (z, true)
    let q : C(Circle × I, Circle × Circle) := (ContinuousMap.id Circle).prodMap expI
    have hq : IsQuotientMap q := q.continuous.isClosedMap.isQuotientMap q.continuous
      (Function.surjective_id.prodMap expI_surjective)
    have hf : Function.FactorsThrough u q := by
      rintro ⟨z, s⟩ ⟨w, t⟩ hst
      obtain rfl : z = w := congrArg Prod.fst hst
      obtain rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := expI_eq_cases (congrArg Prod.snd hst)
      exacts [rfl, (hu0 z).trans (hu1 z).symm, (hu1 z).trans (hu0 z).symm]
    let l : C(Circle × Circle, T) := hq.lift u hf
    have hl (p : Circle × I) : l (q p) = u p :=
      congrArg (fun f : C(Circle × I, T) => f p) (hq.lift_comp u hf)
    refine ⟨⟨Quot.lift (Sum.elim l v) ?_, continuous_quot_lift _ (by fun_prop)⟩, hl, fun _ => rfl⟩
    rintro _ _ ⟨z⟩
    refine Eq.trans ?_ ((hl (z, 0)).trans (hu0 z))
    exact congrArg (fun w => l (z, w)) h0.symm

/-- **The torus with a disk and the sphere with an interval.** The torus `S¹ × S¹` with a disk that
is attached along `S¹ × {1}` is homotopy equivalent to the sphere `S²` with an interval that is
attached at its two ends to two points. -/
theorem exists_homotopyEquiv_torusWithDisk_attachedInterval :
    ∃ a b : Sphere 2, a ≠ b ∧ Nonempty (TorusWithDisk ≃ₕ AttachedInterval a b) := by
  refine ⟨southPole, northPole, fun h => ?_, ?_⟩
  · exact zero_ne_one (cylinderToSphere_eq h).1
  have hemb : IsEmbedding cylinderEnds := (cylinderEnds.continuous.isClosedEmbedding
    (Function.injective_id.prodMap injective_ends)).isEmbedding
  have hA : HasHomotopyExtensionProperty (range cylinderEnds) := by
    have : range cylinderEnds = univ ×ˢ ({0, 1} : Set I) := by
      rw [← range_ends, ← range_id, ← range_prodMap]
      rfl
    rw [this]
    exact hasHomotopyExtensionProperty_zero_one.univ_prod (toFinite _).isClosed
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall 0 1).contractibleSpace ⟨0, by simp⟩
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  obtain ⟨e⟩ := ContractibleSpace.hequiv (Metric.closedBall (0 : ℂ) 1) I
  obtain ⟨E, -⟩ := exists_homotopyEquiv_attach_of_homotopic isPushout_torusWithDisk
    isPushout_sphere hemb hA e (ContinuousMap.homotopic_of_contractibleSpace _ _)
  exact ⟨E⟩

/-- **The torus with a disk.** The torus `S¹ × S¹` with a disk that is attached along `S¹ × {1}` is
homotopy equivalent to the wedge of `S²` and `S¹`. -/
theorem nonempty_homotopyEquiv_torusWithDisk (x₀ : Sphere 2) :
    Nonempty (TorusWithDisk ≃ₕ PointWedge x₀ (1 : Circle)) := by
  obtain ⟨a, b, -, ⟨E⟩⟩ := exists_homotopyEquiv_torusWithDisk_attachedInterval
  have : PathConnectedSpace (Sphere 2) := isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  obtain ⟨E', -⟩ := exists_homotopyEquiv_attachedInterval a b x₀
  exact ⟨E.trans E'⟩

end TopComb
