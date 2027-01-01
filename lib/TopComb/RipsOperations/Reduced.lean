module

public import TopComb.RipsOperations.MetricWedge
public import TopComb.OperationStability.Modules

/-!
# Wedge decomposition for reduced persistent cohomology operations

Use the kernel of pullback by the constant endomorphism for the reduced part
of a contravariant linear functor. For an image or kernel of an operation this
agrees with taking the image or kernel after reduction. Collapse of the opposite
side splits restriction to either side of a metric wedge.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open TopComb.OperationStability

universe u

namespace TopComb.RipsOperations

variable {k : Type u} [Field k]
variable {X Y W Z : Type u} [MetricSpace X] [MetricSpace Y] [MetricSpace W] [MetricSpace Z]

variable (F : TopCat.{u} ⥤ (ModuleCat.{u} k)ᵒᵖ)

/-- Evaluation of a contravariant functor at one Rips scale. -/
abbrev value (X : Type u) [MetricSpace X] (r : ℝ) :=
  (F.obj ((openRips X).obj r)).unop

/-- Pullback by a nonexpanding map with a possible scale change. -/
def action (f : X → Y) (hf : Short f) {r s : ℝ} (h : r ≤ s) :
    value F Y s →ₗ[k] value F X r :=
  (F.map (lift f hf h)).unop.hom

theorem action_comp {f : X → Y} {g : Y → Z} {j : X → Z}
    (hf : Short f) (hg : Short g) (hj : Short j) (he : g ∘ f = j)
    {r s t : ℝ} (h : r ≤ s) (h' : s ≤ t) (z : value F Z t) :
    action F f hf h (action F g hg h' z) = action F j hj (h.trans h') z := by
  unfold action
  rw [← lift_comp hf hg hj he h h', F.map_comp]
  rfl

theorem action_id {r : ℝ} (z : value F X r) : action F id short_id le_rfl z = z := by
  unfold action
  rw [lift_id, F.map_id]
  rfl

/-- The reduced part, using the pointed endomorphism even at empty scales. -/
def reduced (x : X) (r : ℝ) : Submodule k (value F X r) :=
  LinearMap.ker (action F (fun _ : X => x) (short_const _) (le_refl r))

/-- Pullback between reduced spaces of pointed Rips filtrations. -/
def restrict {x : X} {y : Y} (f : X → Y) (hf : Short f) (he : f x = y)
    {r s : ℝ} (h : r ≤ s) : reduced F y s →ₗ[k] reduced F x r :=
  (action F f hf h).restrict (by
    intro a ha
    rw [reduced, LinearMap.mem_ker] at ha ⊢
    rw [action_comp F (short_const x) hf (short_const y) (funext fun _ => he),
      ← action_comp F hf (short_const y) (short_const y) rfl h le_rfl, ha, map_zero])

theorem restrict_comp {x : X} {y : Y} {z : Z} {f : X → Y} {g : Y → Z} {j : X → Z}
    (hf : Short f) (hg : Short g) (hj : Short j) (he : g ∘ f = j)
    (fx : f x = y) (gy : g y = z) (jx : j x = z)
    {r s t : ℝ} (h : r ≤ s) (h' : s ≤ t) (a : reduced F z t) :
    restrict F f hf fx h (restrict F g hg gy h' a) =
      restrict F j hj jx (h.trans h') a :=
  Subtype.ext (action_comp F hf hg hj he h h' a.val)

theorem restrict_id {x : X} {r : ℝ} (a : reduced F x r) :
    restrict F id short_id (show id x = x from rfl) le_rfl a = a :=
  Subtype.ext (action_id F a.val)

theorem restrict_const (x : X) {y : Y} {r : ℝ} (a : reduced F y r) :
    restrict F (x := x) (fun _ : X => y) (short_const y) rfl le_rfl a =
      0 := by
  apply Subtype.ext
  change action F (fun _ : X => y) (short_const y) (le_refl r) a.val = 0
  have ha := LinearMap.mem_ker.mp a.property
  have he := action_comp F (short_const (X := X) y) (short_const y) (short_const y)
    rfl (le_refl r) le_rfl a.val
  rw [ha, map_zero] at he
  exact he.symm

/-- Restriction in the scale parameter. -/
def transition (x : X) {r s : ℝ} (h : r ≤ s) : reduced F x s →ₗ[k] reduced F x r :=
  restrict F id short_id rfl h

theorem natural {x : X} {y : Y} (f : X → Y) (hf : Short f) (he : f x = y)
    {r s : ℝ} (h : r ≤ s) (a : reduced F y s) :
    restrict F f hf he le_rfl (transition F y h a) =
      transition F x h (restrict F f hf he le_rfl a) :=
  (restrict_comp F hf short_id hf rfl he rfl he le_rfl h a).trans
    (restrict_comp F short_id hf hf rfl rfl he he h le_rfl a).symm

variable {x : X} {y : Y} (G : Wedge x y W)

/-- Direct sum of two persistence modules, expressed as a family of linear
equivalences commuting with every transition. -/
def Splits : Prop :=
  ∃ e : ∀ r, reduced F (G.left x) r ≃ₗ[k] (reduced F x r × reduced F y r),
    ∀ ⦃r s⦄ (h : r ≤ s) (a : reduced F (G.left x) s),
      e r (transition F (G.left x) h a) =
        (transition F x h (e s a).1, transition F y h (e s a).2)

/-- The two inclusion pullbacks. -/
def splitMap (r : ℝ) : reduced F (G.left x) r →ₗ[k] (reduced F x r × reduced F y r) :=
  (restrict F G.left G.short_left rfl le_rfl).prod
    (restrict F G.right G.short_right G.base.symm le_rfl)

theorem split_surjective (r : ℝ) : Function.Surjective (splitMap F G r) := by
  rintro ⟨a, b⟩
  have h₁ : G.project (G.left x) = x := G.project_left x
  have h₂ : G.swap.project (G.left x) = y := G.swap.project_right x
  let l := restrict F G.project G.short_project h₁ (le_refl r)
  let m := restrict F G.swap.project G.swap.short_project h₂ (le_refl r)
  let i := restrict F G.left G.short_left (show G.left x = G.left x from rfl) (le_refl r)
  let j := restrict F G.right G.short_right G.base.symm (le_refl r)
  have hla : i (l a) = a :=
    (restrict_comp F _ _ short_id (funext G.project_left) rfl h₁ rfl le_rfl le_rfl a).trans
      (restrict_id F a)
  have hlb : j (m b) = b :=
    (restrict_comp F _ _ short_id (funext G.swap.project_left) G.base.symm h₂ rfl le_rfl le_rfl
      b).trans (restrict_id F b)
  have hma : j (l a) = 0 :=
    (restrict_comp F _ _ (short_const x) (funext G.project_right) G.base.symm h₁ rfl
      le_rfl le_rfl a).trans (restrict_const F y a)
  have hmb : i (m b) = 0 :=
    (restrict_comp F _ _ (short_const y) (funext G.swap.project_right) rfl h₂ rfl
      le_rfl le_rfl b).trans (restrict_const F x b)
  refine ⟨l a + m b, ?_⟩
  change (i (l a + m b), j (l a + m b)) = (a, b)
  rw [map_add, map_add, hla, hlb, hma, hmb, zero_add, add_zero]

theorem splits_of_joint (hi : ∀ r, Function.Injective (splitMap F G r)) : Splits F G := by
  refine ⟨fun r => LinearEquiv.ofBijective _ ⟨hi r, split_surjective F G r⟩, ?_⟩
  intro r s h a
  exact Prod.ext (natural F G.left G.short_left rfl h a)
    (natural F G.right G.short_right G.base.symm h a)

variable {l m : ℕ}

/-- Theorem A and §3.5.2 of arXiv:2503.17130, image of a linear cohomology operation
on the Rips filtration of a metric wedge. -/
theorem image_wedge (θ : Operation k l m) : Splits θ.image G := by
  apply splits_of_joint
  intro r a b he
  apply Subtype.ext
  apply Subtype.ext
  exact G.joint k m r (congrArg (fun p => p.1.val.val) he) (congrArg (fun p => p.2.val.val) he)

/-- The kernel conclusion of §3.5.2 of arXiv:2503.17130. -/
theorem kernel_wedge (θ : Operation k l m) : Splits θ.kernel G := by
  apply splits_of_joint
  intro r a b he
  apply Subtype.ext
  apply Subtype.ext
  exact G.joint k l r (congrArg (fun p => p.1.val.val) he) (congrArg (fun p => p.2.val.val) he)

/-- The basepoint projection on cohomology at one Rips scale. -/
def projection (k : Type u) [Field k] (n : ℕ) (x : X) (r : ℝ) :=
  (pull k n (lift (fun _ : X => x) (short_const _) (le_refl r))).hom

theorem projection_idem (k : Type u) [Field k] (n : ℕ) (x : X) (r : ℝ)
    (a : H k n ((openRips X).obj r)) :
    projection k n x r (projection k n x r a) = projection k n x r a := by
  let c := lift (fun _ : X => x) (short_const _) (le_refl r)
  have he : c ≫ c = c := lift_comp _ _ _ rfl _ _
  have hp : pull k n c ≫ pull k n c = pull k n c := by
    unfold pull
    rw [← TopCat.singularCohomologyMap_comp, he]
  exact ConcreteCategory.congr_hom hp a

/-- Reducing the image and taking the image on reduced classes give the same
classes. This includes degree zero, with the convention of §3.1.1. -/
theorem mem_reduced_image (θ : Operation k l m) (x : X) (r : ℝ) (a : value θ.image X r) :
    a ∈ reduced θ.image x r ↔
      ∃ b : H k l ((openRips X).obj r), projection k l x r b = 0 ∧
        θ.extend _ b = a.val := by
  have hn (b : H k l ((openRips X).obj r)) :
      θ.extend _ (projection k l x r b) = projection k m x r (θ.extend _ b) :=
    ConcreteCategory.congr_hom (θ.extend_natural
      (lift (fun _ : X => x) (short_const _) (le_refl r))) b
  rw [reduced, LinearMap.mem_ker]
  constructor
  · intro h
    have hz : projection k m x r a.val = 0 := congrArg Subtype.val h
    obtain ⟨b, hb⟩ := (show ∃ b : H k l ((openRips X).obj r), θ.extend _ b = a.val from
      a.property)
    change θ.extend _ b = a.val at hb
    refine ⟨b - projection k l x r b, ?_, ?_⟩
    · rw [map_sub, projection_idem, sub_self]
    · rw [map_sub, hn, hb, hz]
      exact sub_zero (a.val : H k m ((openRips X).obj r))
  · rintro ⟨b, hb, he⟩
    apply Subtype.ext
    change projection k m x r a.val = 0
    rw [← he, ← hn, hb, map_zero]

/-- A class in the kernel is reduced precisely when its basepoint pullback vanishes. -/
theorem mem_reduced_kernel (θ : Operation k l m) (x : X) (r : ℝ) (a : value θ.kernel X r) :
    a ∈ reduced θ.kernel x r ↔ projection k l x r a.val = 0 := by
  rw [reduced, LinearMap.mem_ker]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

end TopComb.RipsOperations
