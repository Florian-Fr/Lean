module

public import PaperLib.AlgebraicTopology.Sphere.Degree
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Algebra.Field.ZMod

/-!
# A nontrivial semifree action with a fixed sphere of the same dimension

For a group `G`, let `axes G` be the union of the coordinate intervals in the
cube `G → [0,1]`. Left translation of the indices is free away from the common
origin. For any space `Y` the product `↥(axes G) × Y` retracts equivariantly onto
that origin times `Y`. On taking `Y = Sⁿ`, the fixed inclusion has integral
mapping degree one with the orientations from projection to the sphere.
-/

@[expose] public section

noncomputable section

namespace TopComb.SemifreeSphere

open MulAction CategoryTheory
open scoped unitInterval Classical

variable (G : Type) [Group G] (Y : Type) [TopologicalSpace Y]

/-- A model for the cone on the discrete finite set `G`. -/
def axes (G : Type) : Set (G → I) := {x | ∀ i j : G, i ≠ j → x i = 0 ∨ x j = 0}

omit [Group G] in
theorem axes_closed : IsClosed (axes G) := by
  have he : axes G = ⋂ (i : G) (j : G) (_ : i ≠ j), {x : G → I | x i = 0} ∪ {x | x j = 0} := by
    ext x
    simp [axes]
  rw [he]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    (isClosed_eq (continuous_apply i) continuous_const).union
      (isClosed_eq (continuous_apply j) continuous_const)

/-- The underlying product space. -/
def Space (G Y : Type) := ↥(axes G) × Y

instance : TopologicalSpace (Space G Y) := inferInstanceAs (TopologicalSpace (↥(axes G) × Y))

instance [T2Space Y] : T2Space (Space G Y) := inferInstanceAs (T2Space (↥(axes G) × Y))

instance [CompactSpace Y] : CompactSpace (Space G Y) := by
  have : CompactSpace (axes G) := isCompact_iff_compactSpace.mp (axes_closed G).isCompact
  exact inferInstanceAs (CompactSpace (↥(axes G) × Y))

/-- The tip shared by all the arms. -/
def origin : ↥(axes G) := ⟨0, fun _ _ _ => Or.inl rfl⟩

/-- The point at the end of the arm indexed by `g`. -/
def endPoint (g : G) : ↥(axes G) :=
  ⟨fun h => if h = g then 1 else 0, by
    intro i j hij
    by_cases h : i = g
    · exact Or.inr (ite_eq_right (fun e => hij (h.trans e.symm)))
    exact Or.inl (ite_eq_right h)⟩

instance : MulAction G (Space G Y) where
  smul g x := (⟨fun i => x.1.val (g⁻¹ * i),
    fun i j hij => x.1.property _ _ fun h => hij (mul_left_cancel h)⟩, x.2)
  one_smul x := Prod.ext (Subtype.ext (funext fun i => by
    change x.1.val (1⁻¹ * i) = x.1.val i
    rw [inv_one, one_mul])) rfl
  mul_smul g h x := Prod.ext (Subtype.ext (funext fun i => by
    change x.1.val ((g * h)⁻¹ * i) = x.1.val (h⁻¹ * (g⁻¹ * i))
    rw [mul_inv_rev, mul_assoc])) rfl

instance : ContinuousConstSMul G (Space G Y) where
  continuous_const_smul g := by
    change Continuous (fun x : Space G Y => ((g • x).1, (g • x).2))
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) continuous_snd
    exact continuous_pi fun i => (continuous_apply (g⁻¹ * i)).comp
      (continuous_subtype_val.comp continuous_fst)

omit [TopologicalSpace Y] in
/-- A nonidentity stabilizer forces the first coordinate to be the common origin. -/
theorem smul_eq_iff (g : G) (hg : g ≠ 1) (x : Space G Y) : g • x = x ↔ x.1 = origin G := by
  constructor
  · intro h
    apply Subtype.ext
    funext i
    have he : x.1.val (g⁻¹ * i) = x.1.val i := congrArg (fun y : Space G Y => y.1.val i) h
    have hne : g⁻¹ * i ≠ i := fun e => hg (inv_eq_one.mp (mul_eq_right.mp e))
    exact (x.1.property _ _ hne).elim (fun h' => he.symm.trans h') id
  · rintro h
    refine Prod.ext ?_ rfl
    apply Subtype.ext
    funext i
    change x.1.val (g⁻¹ * i) = x.1.val i
    exact (congrArg (fun u : ↥(axes G) => u.val (g⁻¹ * i)) h).trans
      (congrArg (fun u : ↥(axes G) => u.val i) h).symm

omit [TopologicalSpace Y] in
theorem semifree (g : G) (x : Space G Y) (hg : g ≠ 1) (h : g • x = x) :
    x ∈ fixedPoints G (Space G Y) := by
  intro a
  by_cases ha : a = 1
  · rw [ha, one_smul]
  exact (smul_eq_iff G Y a ha x).mpr ((smul_eq_iff G Y g hg x).mp h)

omit [TopologicalSpace Y] in
/-- A free orbit over each point. -/
theorem free_orbit (y : Y) :
    ∃ x : Space G Y, stabilizer G x = ⊥ := by
  let x : Space G Y := (endPoint G 1, y)
  refine ⟨x, eq_bot_iff.mpr ?_⟩
  intro g hg
  apply Subgroup.mem_bot.mpr
  by_contra hn
  have h := (smul_eq_iff G Y g hn x).mp hg
  have he := congrArg (fun v : ↥(axes G) => v.val 1) h
  simp [x, endPoint, origin] at he

/-- Scale all the intervals at once. -/
def scale (t : I) (x : Space G Y) : Space G Y :=
  (⟨fun i => t * x.1.val i, fun i j h => (x.1.property i j h).imp
    (fun he => (congrArg (t * ·) he).trans (mul_zero t)) (fun he => (congrArg (t * ·) he).trans (mul_zero t))⟩, x.2)

omit [Group G] in
theorem continuous_scale : Continuous (fun q : I × Space G Y => scale G Y q.1 q.2) := by
  change Continuous (fun q : I × (↥(axes G) × Y) => (scale G Y q.1 q.2 : ↥(axes G) × Y))
  refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (continuous_snd.comp continuous_snd)
  exact continuous_pi fun i => continuous_fst.mul ((continuous_apply i).comp
    (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))

omit [TopologicalSpace Y] in
theorem scale_smul (t : I) (g : G) (x : Space G Y) :
    scale G Y t (g • x) = g • scale G Y t x := rfl

omit [Group G] in
omit [TopologicalSpace Y] in
theorem scale_origin (t : I) (y : Y) :
    scale G Y t (origin G, y) = (origin G, y) := by
  exact Prod.ext (Subtype.ext (funext fun _ => mul_zero t)) rfl

/-- Projection and inclusion are inverse up to an equivariant deformation
which fixes the central copy of `Y` throughout. -/
def projection : ContinuousMap.HomotopyEquiv (Space G Y) Y where
  toFun := ⟨fun x => x.2, continuous_snd⟩
  invFun := ⟨fun y => (origin G, y), continuous_const.prodMk continuous_id⟩
  left_inv := ⟨{
    toFun := fun q => scale G Y q.1 q.2
    continuous_toFun := continuous_scale G Y
    map_zero_left := fun x => Prod.ext (Subtype.ext (funext fun i => zero_mul (x.1.val i))) rfl
    map_one_left := fun x => Prod.ext (Subtype.ext (funext fun i => one_mul (x.1.val i))) rfl }⟩
  right_inv := ContinuousMap.Homotopic.refl _

/-- The fixed set is precisely the central copy of `Y`. -/
def fixedHomeomorph [Nontrivial G] : ↥(fixedPoints G (Space G Y)) ≃ₜ Y where
  toFun x := x.val.2
  invFun y := ⟨(origin G, y), fun _ => rfl⟩
  left_inv x := by
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    exact Subtype.ext (Prod.ext ((smul_eq_iff G Y g hg x.val).mp (x.property g)).symm rfl)
  right_inv _ := rfl
  continuous_toFun := (projection G Y).toFun.continuous.comp continuous_subtype_val
  continuous_invFun := (projection G Y).invFun.continuous.subtype_mk _

/-- Transport of the actual fixed inclusion by the two sphere identifications. -/
def sphereInclusion [Nontrivial G] (n : ℕ) : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n :=
  let S := TopCat.sphere.{0} n
  TopCat.ofHom (⟨(fixedHomeomorph G S).symm, (fixedHomeomorph G S).symm.continuous⟩ :
    C(S, fixedPoints G (Space G S))) ≫
    TopCat.ofHom (ContinuousMap.subtypeVal (fixedPoints G (Space G S))) ≫
    TopCat.ofHom (projection G S).toFun

theorem degree_one [Nontrivial G] (n : ℕ) : (sphereInclusion G n).sphereDegree = 1 :=
  TopCat.Hom.sphereDegree_id n

theorem degree_nonzero [Nontrivial G] (n p : ℕ) [Fact p.Prime] :
    ((sphereInclusion G n).sphereDegree : ZMod p) ≠ 0 := by
  rw [degree_one, Int.cast_one]
  exact one_ne_zero

end TopComb.SemifreeSphere
