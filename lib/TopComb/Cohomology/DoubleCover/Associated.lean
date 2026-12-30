module

public import TopComb.Cohomology.DoubleCover.Naturality
public import TopComb.Covering.PrincipalCharts

/-!
# The double cover of a character

Let a finite group `G` act freely on a compact Hausdorff space `P` with orbit space `Y`, and let
`χ : G → {±1}` be a homomorphism. The group `G` acts on `P × {±1}` by `g (x, e) = (g x, χ(g) e)`,
and the orbit space `P ×_G {±1}` with the involution of the second factor is a double cover of `Y`.

* `SignedProduct P χ`: the space `P × {±1}` with the action of `G`;
* `AssociatedCover P χ`: its orbit space with the involution, and `AssociatedCover.mk`;
* `AssociatedCover.isQuotientCoveringMap_toBase`: the projection to `Y` is a principal double cover;
* `AssociatedCover.pullback`: for two characters `μ`, `χ` the pullback of the cover of `χ` to the
  total space of the cover of `μ` is the cover of `χ` for the space `SignedProduct P μ`.
-/

@[expose] public section

noncomputable section

open Topology MulAction

/-- For a free action of a finite group on a Hausdorff space, every quotient map whose fibres are
the orbits is a principal covering. -/
theorem Topology.IsQuotientMap.isQuotientCoveringMap_of_finite {Γ X Y : Type*} [Group Γ] [Finite Γ]
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [MulAction Γ X] [ContinuousConstSMul Γ X]
    [IsCancelSMul Γ X] {f : X → Y} (hf : IsQuotientMap f)
    (h : ∀ {x y}, f x = f y ↔ x ∈ orbit Γ y) : IsQuotientCoveringMap f Γ :=
  { hf with
    apply_eq_iff_mem_orbit := h
    continuous_const_smul := continuous_const_smul
    disjoint := (IsFreeAction.isQuotientCoveringMap_of_finite (Γ := Γ) (X := X)
      fun _ _ => IsCancelSMul.eq_one_of_smul).disjoint }

namespace TopComb.Height.DoubleCover

variable {G : Type} [Group G]

/-- The product `P × {±1}`, on which `G` acts by `g (x, e) = (g x, χ(g) e)`. -/
def SignedProduct (P : Type) (_χ : G →* ℤˣ) : Type := P × ℤˣ

namespace SignedProduct

variable {P : Type} [MulAction G P] (χ : G →* ℤˣ)

instance : MulAction G (SignedProduct P χ) where
  smul g z := (g • z.1, χ g * z.2)
  one_smul z := Prod.ext (one_smul G z.1) (by
    change χ 1 * z.2 = z.2
    rw [map_one, one_mul])
  mul_smul g h z := Prod.ext (mul_smul g h z.1) (by
    change χ (g * h) * z.2 = χ g * (χ h * z.2)
    rw [map_mul, mul_assoc])

variable {χ} in
theorem smul_def (g : G) (z : SignedProduct P χ) :
    g • z = ((g • z.1, χ g * z.2) : P × ℤˣ) := rfl

instance [IsCancelSMul G P] : IsCancelSMul G (SignedProduct P χ) where
  right_cancel' _ _ z h := IsCancelSMul.right_cancel _ _ z.1 (congrArg Prod.fst h)

variable [TopologicalSpace P]

instance : TopologicalSpace (SignedProduct P χ) := inferInstanceAs (TopologicalSpace (P × ℤˣ))

instance [T2Space P] : T2Space (SignedProduct P χ) := inferInstanceAs (T2Space (P × ℤˣ))

instance [CompactSpace P] : CompactSpace (SignedProduct P χ) :=
  inferInstanceAs (CompactSpace (P × ℤˣ))

instance [ContinuousConstSMul G P] : ContinuousConstSMul G (SignedProduct P χ) where
  continuous_const_smul g := (Continuous.prodMap (continuous_const_smul g)
    (continuous_const.mul continuous_id) : Continuous (Prod.map (g • ·) (χ g * ·) : P × ℤˣ → _))

/-- The projection to `P`. -/
def fst : C(SignedProduct P χ, P) := ⟨Prod.fst, continuous_fst⟩

/-- The involution `(x, e) ↦ (x, -e)`. -/
def swap : C(SignedProduct P χ, SignedProduct P χ) :=
  ⟨fun z => (z.1, -1 * z.2), continuous_fst.prodMk (continuous_const.mul continuous_snd)⟩

end SignedProduct

/-- The orbit space `P ×_G {±1}` for the homomorphism `χ : G → {±1}`. -/
def AssociatedCover (P : Type) [MulAction G P] (χ : G →* ℤˣ) : Type :=
  orbitRel.Quotient G (SignedProduct P χ)

namespace AssociatedCover

variable {P : Type} [MulAction G P] (χ : G →* ℤˣ)

/-- The involution of the second factor. -/
instance : MulAction ℤˣ (AssociatedCover P χ) where
  smul e := Quotient.map (fun z : SignedProduct P χ => ((z.1, e * z.2) : SignedProduct P χ))
    fun a b ⟨g, hg⟩ => ⟨g, by
      rw [← hg]
      exact Prod.ext rfl (mul_left_comm (χ g) e b.2)⟩
  one_smul z := by
    induction z using Quotient.inductionOn with
    | h z =>
      have h : ((z.1, 1 * z.2) : P × ℤˣ) = z := Prod.ext rfl (one_mul z.2)
      exact congrArg (Quotient.mk (orbitRel G (SignedProduct P χ))) h
  mul_smul e f z := by
    induction z using Quotient.inductionOn with
    | h z =>
      have h : ((z.1, e * f * z.2) : P × ℤˣ) = (z.1, e * (f * z.2)) :=
        Prod.ext rfl (mul_assoc e f z.2)
      exact congrArg (Quotient.mk (orbitRel G (SignedProduct P χ))) h

variable [TopologicalSpace P]

instance : TopologicalSpace (AssociatedCover P χ) :=
  inferInstanceAs (TopologicalSpace (Quotient _))

instance [CompactSpace P] : CompactSpace (AssociatedCover P χ) :=
  inferInstanceAs (CompactSpace (Quotient _))

/-- The class of `(x, e)`. -/
def mk : C(SignedProduct P χ, AssociatedCover P χ) := ⟨Quotient.mk _, continuous_quot_mk⟩

theorem mk_surjective : Function.Surjective (mk (P := P) χ) := Quotient.mk_surjective

theorem mk_eq_mk_iff {z z' : SignedProduct P χ} : mk χ z = mk χ z' ↔ ∃ g : G, g • z' = z :=
  Quotient.eq

theorem mk_smul (g : G) (z : SignedProduct P χ) : mk χ (g • z) = mk χ z :=
  Quotient.sound ⟨g, rfl⟩

theorem smul_mk (e : ℤˣ) (z : SignedProduct P χ) :
    e • mk χ z = mk χ ((z.1, e * z.2) : P × ℤˣ) := rfl

theorem isQuotientMap_mk : IsQuotientMap (mk (P := P) χ) := isQuotientMap_quotient_mk'

instance : ContinuousConstSMul ℤˣ (AssociatedCover P χ) where
  continuous_const_smul _ := (isQuotientMap_mk χ).continuous_iff.2
    ((mk χ).continuous.comp (continuous_fst.prodMk (continuous_const.mul continuous_snd)))

variable [Finite G] [T2Space P] [ContinuousConstSMul G P] [IsCancelSMul G P]

/-- The projection `P × {±1} → P ×_G {±1}` is a principal covering. -/
theorem isQuotientCoveringMap_mk : IsQuotientCoveringMap (mk (P := P) χ) G :=
  (isQuotientMap_mk χ).isQuotientCoveringMap_of_finite Quotient.eq

instance [CompactSpace P] : T2Space (AssociatedCover P χ) :=
  inferInstanceAs (T2Space (Quotient (orbitRel G (SignedProduct P χ))))

variable {Y : Type} [TopologicalSpace Y] {q : C(P, Y)} (hq : IsQuotientCoveringMap q G)

/-- The projection `P ×_G {±1} → Y`. -/
def toBase : C(AssociatedCover P χ, Y) where
  toFun := Quotient.lift (fun z : SignedProduct P χ => q z.1) fun a b ⟨g, hg⟩ => by
    rw [← hg]
    exact hq.map_smul g
  continuous_toFun := continuous_quot_lift _ (q.continuous.comp continuous_fst)

omit [Finite G] [T2Space P] [ContinuousConstSMul G P] [IsCancelSMul G P] in
@[simp] theorem toBase_mk (z : SignedProduct P χ) : toBase χ hq (mk χ z) = q z.1 := rfl

omit [Finite G] [T2Space P] [ContinuousConstSMul G P] [IsCancelSMul G P] in
theorem isCancelSMul (hq : IsQuotientCoveringMap q G) : IsCancelSMul ℤˣ (AssociatedCover P χ) := by
  have := hq.isCancelSMul
  refine isCancelSMul_iff_eq_one_of_smul_eq.2 fun e z h => ?_
  obtain ⟨z, rfl⟩ := mk_surjective χ z
  obtain ⟨g, hg⟩ := (mk_eq_mk_iff χ).1 h
  obtain rfl : g = 1 := IsCancelSMul.eq_one_of_smul (congrArg Prod.fst hg)
  have h2 : χ 1 * z.2 = e * z.2 := congrArg Prod.snd hg
  rw [map_one] at h2
  exact (mul_right_cancel h2).symm

omit [IsCancelSMul G P] in
/-- **The associated double cover.** -/
theorem isQuotientCoveringMap_toBase [CompactSpace P] :
    IsQuotientCoveringMap (toBase χ hq) ℤˣ := by
  have := isCancelSMul χ hq
  refine IsQuotientMap.isQuotientCoveringMap_of_finite ?_ fun {x y} => ?_
  · refine IsQuotientMap.of_comp (mk χ).continuous (toBase χ hq).continuous ?_
    exact hq.isOpenQuotientMap.isQuotientMap.comp isOpenQuotientMap_fst.isQuotientMap
  · obtain ⟨x, rfl⟩ := mk_surjective χ x
    obtain ⟨y, rfl⟩ := mk_surjective χ y
    rw [toBase_mk, toBase_mk, hq.apply_eq_iff_mem_orbit]
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨x.2 * (χ g * y.2)⁻¹, ?_⟩
      change _ • mk χ y = _
      rw [← mk_smul χ g y, smul_mk]
      exact congrArg (mk χ) (Prod.ext hg (inv_mul_cancel_right _ _))
    · rintro ⟨e, he⟩
      obtain ⟨g, hg⟩ := (mk_eq_mk_iff χ).1 (show mk χ ((y.1, e * y.2) : P × ℤˣ) = mk χ x from he)
      exact ⟨g⁻¹, (inv_smul_eq_iff.2 (congrArg Prod.fst hg).symm)⟩

/-- For characters `μ` and `χ`, the map of the double covers of `χ` that lies over the projection
`P ×_G {±1} → Y` of the double cover of `μ`. -/
def pullback (μ : G →* ℤˣ) : C(AssociatedCover (SignedProduct P μ) χ, AssociatedCover P χ) where
  toFun := Quotient.map (fun z : SignedProduct (SignedProduct P μ) χ =>
    ((z.1.1, z.2) : SignedProduct P χ)) fun a b ⟨g, hg⟩ => ⟨g, by rw [← hg]; rfl⟩
  continuous_toFun := continuous_quot_lift _ ((mk χ).continuous.comp
    ((continuous_fst.comp continuous_fst).prodMk continuous_snd))

end AssociatedCover

end TopComb.Height.DoubleCover
