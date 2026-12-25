module

public import TopComb.Index.TwistedProducts
public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Algebra.ContinuousAffineMap
public import Mathlib.Topology.Homotopy.Lifting

/-!
# Free `ℤ/2`-spaces of coindex one and arbitrary height

For every `n ≥ 1` there is a free `ℤ/2`-space `X` of Stiefel–Whitney height `n` and coindex `1`
(T. Matsushita, *Some examples of non-tidy spaces*, Math. J. Okayama Univ. 59 (2017), 21–25,
arXiv:1404.5848, Theorem 1.1). The spaces are the iterated twisted products of that paper: `X₁` is
the circle with the antipodal action and `Xₙ₊₁ = Xₙ ×_{ℤ/2} S¹_b`.

* `TopComb.Z2.circleTower`: the space `Xₙ₊₁`, for `n : ℕ`;
* `TopComb.Z2.ht_circleTower`: `ht Xₙ₊₁ = n + 1`;
* `TopComb.Z2.coind_circleTower`: `coind Xₙ₊₁ = 1`;
* `TopComb.Z2.exists_ht_eq_coind_eq_one`: Theorem 1.1 of the paper;
* `TopComb.Z2.coindexGE_two_iff`: Theorem 2.3 of the paper, a free path-connected `X` has an
  equivariant map from `S²` if and only if the fundamental group of the orbit space has an element
  `α` with `α² = 1` outside the image of the fundamental group of `X`.

The coindex is bounded with an affine model `p : V → X` (`TopComb.Z2.AffineModel`): a real vector
space over `X` to which maps of `S²` lift, such that every pair of points of one orbit is related by
an affine map of `V` over the identity or the involution of `X`. The lift of an odd map `S² → X`
would give an affine map over the involution that exchanges two points; it fixes their midpoint,
and the involution of `X` would have a fixed point
(`TopComb.Z2.AffineModel.not_coindexGE_two`).
-/

@[expose] public section

noncomputable section

open Set Topology TopComb.Examples

namespace TopComb.Z2

/-! ### Affine models -/

/-- An affine model of a `ℤ/2`-space `X`: a real topological vector space `V` with a map `p` to `X`
along which maps of the sphere `S²` lift, with uniqueness, such that points of `V` over one orbit of
`X` are related by affine maps over the action. -/
structure AffineModel (X : Type) [TopologicalSpace X] [MulAction ℤˣ X] where
  /-- The vector space. -/
  V : Type
  [addCommGroup : AddCommGroup V]
  [module : Module ℝ V]
  [topology : TopologicalSpace V]
  [isTopologicalAddGroup : IsTopologicalAddGroup V]
  [continuousSMul : ContinuousSMul ℝ V]
  /-- The projection. -/
  p : C(V, X)
  lift : ∀ f : C(Sphere 2, X), ∃ F : C(Sphere 2, V), ∀ x, p (F x) = f x
  unique : ∀ F F' : C(Sphere 2, V), (∀ x, p (F x) = p (F' x)) → ∀ x₀, F x₀ = F' x₀ →
    ∀ x, F x = F' x
  deck : ∀ (g : ℤˣ) (v w : V), p w = g • p v →
    ∃ A : V →ᴬ[ℝ] V, A v = w ∧ ∀ u, p (A u) = g • p u

attribute [instance] AffineModel.addCommGroup AffineModel.module AffineModel.topology
  AffineModel.isTopologicalAddGroup AffineModel.continuousSMul

/-- A free `ℤ/2`-space with an affine model has no equivariant map from `S²`. -/
theorem AffineModel.not_coindexGE_two {X : Type} [TopologicalSpace X] [MulAction ℤˣ X]
    [IsCancelSMul ℤˣ X] (M : AffineModel X) : ¬ CoindexGE X 2 := by
  rintro ⟨f, hf⟩
  obtain ⟨F, hF⟩ := M.lift f
  obtain ⟨x₀⟩ := sphere_nonempty 2
  obtain ⟨A, hA, hAp⟩ := M.deck (-1) (F x₀) (F (-x₀)) (by rw [hF, hF]; exact hf x₀)
  have h : ∀ x, A (F x) = F (-x) :=
    M.unique ⟨fun x => A (F x), by fun_prop⟩ ⟨fun x => F (-x), by fun_prop⟩ (fun x => by
      change M.p (A (F x)) = M.p (F (-x))
      rw [hAp, hF, hF]
      exact (hf x).symm) x₀ hA
  have h' : A (F (-x₀)) = F x₀ := by rw [h, neg_neg]
  have hm : A (midpoint ℝ (F x₀) (F (-x₀))) = midpoint ℝ (F x₀) (F (-x₀)) := by
    have := A.toAffineMap.map_midpoint (F x₀) (F (-x₀))
    rw [ContinuousAffineMap.coe_toAffineMap, hA, h', midpoint_comm (F (-x₀))] at this
    exact this
  refine neg_one_smul_ne (M.p (midpoint ℝ (F x₀) (F (-x₀)))) ?_
  rw [← hAp, hm]

/-! ### The circle -/

/-- The map `t ↦ (sin t, cos t)` onto the unit circle. -/
def circ : C(ℝ, Sphere 1) :=
  ⟨fun t => ⟨!₂[Real.sin t, Real.cos t], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp⟩,
   by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i
    · exact Real.continuous_sin
    · exact Real.continuous_cos⟩

@[simp] theorem circ_zero (t : ℝ) : (circ t : EuclideanSpace ℝ (Fin 2)) 0 = Real.sin t := rfl

@[simp] theorem circ_one (t : ℝ) : (circ t : EuclideanSpace ℝ (Fin 2)) 1 = Real.cos t := rfl

/-- The unit circle of the plane in the complex numbers, `(a, b) ↦ b + a i`. -/
def toCircle : C(Sphere 1, Circle) :=
  ⟨fun x => ⟨⟨(x : EuclideanSpace ℝ (Fin 2)) 1, (x : EuclideanSpace ℝ (Fin 2)) 0⟩, by
    have h := EuclideanSpace.real_norm_sq_eq (x : EuclideanSpace ℝ (Fin 2))
    rw [mem_sphere_zero_iff_norm.mp x.2, Fin.sum_univ_two] at h
    rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
      ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
    linarith⟩,
   by
    refine Continuous.subtype_mk (Complex.equivRealProdCLM.symm.continuous.comp
      (Continuous.prodMk (f := fun x : Sphere 1 => (x : EuclideanSpace ℝ (Fin 2)) 1)
        (g := fun x : Sphere 1 => (x : EuclideanSpace ℝ (Fin 2)) 0) ?_ ?_)) _ <;> fun_prop⟩

theorem toCircle_injective : Function.Injective toCircle := fun x y h => by
  have h' : ((toCircle x : Circle) : ℂ) = (toCircle y : Circle) := congrArg _ h
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i
  · exact congrArg Complex.im h'
  · exact congrArg Complex.re h'

theorem toCircle_circ (t : ℝ) : toCircle (circ t) = Circle.exp t := by
  refine Subtype.ext (Complex.ext ?_ ?_)
  · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    rfl
  · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    rfl

theorem circ_eq_iff {s t : ℝ} : circ s = circ t ↔ ∃ m : ℤ, s = t + m * (2 * Real.pi) := by
  rw [← toCircle_injective.eq_iff, toCircle_circ, toCircle_circ, Circle.exp_eq_exp]

theorem circ_neg (t : ℝ) : circ (-t) = (flipZero 1).map (circ t) := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  rw [flipZero_apply]
  fin_cases i <;> simp

theorem circ_add_pi (t : ℝ) : circ (t + Real.pi) = (-1 : ℤˣ) • circ t := by
  rw [TauCeti.Sphere.neg_one_smul]
  refine Subtype.ext (PiLp.ext fun i => ?_)
  rw [coe_neg_sphere, PiLp.neg_apply]
  fin_cases i <;> simp

/-- A map `h` of the circle covered by `t ↦ ε t + c` is covered by such a map that takes a given
point `t` to a given point `s` over `h (circ t)`. -/
theorem exists_affine_circ {h : Sphere 1 → Sphere 1} (ε c : ℝ)
    (hh : ∀ r, circ (ε * r + c) = h (circ r)) {s t : ℝ} (hs : circ s = h (circ t)) :
    ∃ A : ℝ →ᴬ[ℝ] ℝ, A t = s ∧ ∀ r, circ (A r) = h (circ r) := by
  rw [← hh, circ_eq_iff] at hs
  obtain ⟨m, hm⟩ := hs
  refine ⟨(ε • ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ ℝ (c + m * (2 * Real.pi)), ?_, fun r => ?_⟩
  · change ε * t + (c + m * (2 * Real.pi)) = s
    rw [hm]
    ring
  · change circ (ε * r + (c + m * (2 * Real.pi))) = _
    rw [← hh, circ_eq_iff]
    exact ⟨m, by ring⟩

/-- The affine maps of the line over the action on the circle. -/
theorem exists_affine_circ_smul (g : ℤˣ) {s t : ℝ} (hs : circ s = g • circ t) :
    ∃ A : ℝ →ᴬ[ℝ] ℝ, A t = s ∧ ∀ r, circ (A r) = g • circ r := by
  rcases Int.units_eq_one_or g with rfl | rfl
  · exact exists_affine_circ (h := fun x => (1 : ℤˣ) • x) 1 0 (fun r => by simp) hs
  · exact exists_affine_circ (h := fun x => (-1 : ℤˣ) • x) 1 Real.pi
      (fun r => by rw [one_mul, circ_add_pi]) hs

/-- The affine maps of the line over the action on the circle, composed with the reflection. -/
theorem exists_affine_circ_smul_flip (g : ℤˣ) {s t : ℝ}
    (hs : circ s = g • (flipZero 1).map (circ t)) :
    ∃ A : ℝ →ᴬ[ℝ] ℝ, A t = s ∧ ∀ r, circ (A r) = g • (flipZero 1).map (circ r) := by
  rcases Int.units_eq_one_or g with rfl | rfl
  · exact exists_affine_circ (h := fun x => (1 : ℤˣ) • (flipZero 1).map x) (-1) 0
      (fun r => by simp [circ_neg]) hs
  · exact exists_affine_circ (h := fun x => (-1 : ℤˣ) • (flipZero 1).map x) (-1) Real.pi
      (fun r => by rw [circ_add_pi, neg_one_mul, circ_neg]) hs

theorem locallyPathConnectedSpace_sphere_two : LocallyPathConnectedSpace (Sphere 2) := by
  have h : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) (Sphere 2)

theorem simplyConnectedSpace_sphere_two : SimplyConnectedSpace (Sphere 2) :=
  TauCeti.simplyConnectedSpace_sphere_euclideanSpace le_rfl

theorem exists_lift_circ (f : C(Sphere 2, Sphere 1)) :
    ∃ F : C(Sphere 2, ℝ), ∀ x, circ (F x) = f x := by
  have := locallyPathConnectedSpace_sphere_two
  have := simplyConnectedSpace_sphere_two
  obtain ⟨x₀⟩ := sphere_nonempty 2
  obtain ⟨a₀, ha₀⟩ := Circle.exp_surjective (toCircle (f x₀))
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (toCircle.comp f) x₀ a₀ ha₀
  exact ⟨F, fun x => toCircle_injective ((toCircle_circ _).trans (congrFun hF x))⟩

theorem lift_circ_unique {F F' : C(Sphere 2, ℝ)} (h : ∀ x, circ (F x) = circ (F' x)) {x₀ : Sphere 2}
    (h₀ : F x₀ = F' x₀) (x : Sphere 2) : F x = F' x := by
  have := simplyConnectedSpace_sphere_two
  exact congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq F.continuous F'.continuous
    (funext fun x => by
      change Circle.exp (F x) = Circle.exp (F' x)
      rw [← toCircle_circ, ← toCircle_circ, h]) x₀ h₀) x

/-- The line as an affine model of the circle with the antipodal action. -/
def circleModel : AffineModel (Sphere 1) where
  V := ℝ
  p := circ
  lift := exists_lift_circ
  unique _ _ h _ h₀ := lift_circ_unique h h₀
  deck g _ _ h := exists_affine_circ_smul g h

/-! ### The affine model of a twisted product with the circle -/

section Step

variable {X : Type} [TopologicalSpace X] [MulAction ℤˣ X] [T2Space X] [ContinuousConstSMul ℤˣ X]
  [IsCancelSMul ℤˣ X]

/-- An affine model of `X` gives one of `X ×_{ℤ/2} S¹_b`. -/
def AffineModel.twist (M : AffineModel X) : AffineModel (TwistProd X (flipZero 1)) where
  V := M.V × ℝ
  p := (TwistProd.mk (flipZero 1)).comp ⟨fun q => (M.p q.1, circ q.2), by fun_prop⟩
  lift f := by
    have := locallyPathConnectedSpace_sphere_two
    have := simplyConnectedSpace_sphere_two
    obtain ⟨x₀⟩ := sphere_nonempty 2
    have hc := (isQuotientCoveringMap_orbitMap (X := TwistPre X (flipZero 1))).isCoveringMap
    obtain ⟨a₀, ha₀⟩ := (TwistProd.isQuotientMap_mk (flipZero 1)).surjective (f x₀)
    obtain ⟨F, ⟨-, hF⟩, -⟩ := hc.existsUnique_continuousMap_lifts f x₀ a₀ ha₀
    obtain ⟨F₁, h₁⟩ := M.lift ⟨fun x => (F x).1, continuous_fst.comp F.continuous⟩
    obtain ⟨F₂, h₂⟩ := exists_lift_circ ⟨fun x => (F x).2, continuous_snd.comp F.continuous⟩
    refine ⟨F₁.prodMk F₂, fun x => Eq.trans ?_ (congrFun hF x)⟩
    exact congrArg (TwistProd.mk (flipZero 1)) (Prod.ext (h₁ x) (h₂ x))
  unique F F' h x₀ h₀ x := by
    have := simplyConnectedSpace_sphere_two
    have hc := (isQuotientCoveringMap_orbitMap (X := TwistPre X (flipZero 1))).isCoveringMap
    let G (F : C(Sphere 2, M.V × ℝ)) : Sphere 2 → TwistPre X (flipZero 1) :=
      fun x => (M.p (F x).1, circ (F x).2)
    have hG (F : C(Sphere 2, M.V × ℝ)) : Continuous (G F) := by
      change Continuous fun x => (M.p (F x).1, circ (F x).2)
      fun_prop
    have key : G F = G F' := hc.eq_of_comp_eq (hG F) (hG F') (funext h) x₀
      (congrArg (fun q : M.V × ℝ => (M.p q.1, circ q.2)) h₀)
    refine Prod.ext ?_ ?_
    · exact M.unique ⟨fun x => (F x).1, by fun_prop⟩ ⟨fun x => (F' x).1, by fun_prop⟩
        (fun x => congrArg Prod.fst (congrFun key x)) x₀ (congrArg Prod.fst h₀) x
    · exact lift_circ_unique (F := ⟨fun x => (F x).2, by fun_prop⟩)
        (F' := ⟨fun x => (F' x).2, by fun_prop⟩)
        (fun x => congrArg Prod.snd (congrFun key x)) (congrArg Prod.snd h₀) x
  deck g := by
    rintro ⟨v, t⟩ ⟨w, s⟩ h
    have hs (x : X) (z : Sphere 1) : g • TwistProd.mk (flipZero 1) (x, z) =
        TwistProd.mk (flipZero 1) (x, g • z) := by
      rcases Int.units_eq_one_or g with rfl | rfl
      · rw [one_smul, one_smul]
      · exact TwistProd.smul_mk _ x z
    have h' : TwistProd.mk (flipZero 1) (M.p w, circ s) =
      TwistProd.mk (flipZero 1) (M.p v, g • circ t) := h.trans (hs _ _)
    have hf (z : Sphere 1) : (flipZero 1).map (g • z) = g • (flipZero 1).map z := by
      rcases Int.units_eq_one_or g with rfl | rfl
      · rw [one_smul, one_smul]
      · exact (flipZero 1).map_neg z
    rw [TwistProd.mk_eq_iff, hf] at h'
    rcases h' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · obtain ⟨A, hA, hA'⟩ := M.deck 1 v w (by rw [h₁, one_smul])
      obtain ⟨B, hB, hB'⟩ := exists_affine_circ_smul g h₂
      refine ⟨(A.comp (ContinuousLinearMap.fst ℝ M.V ℝ).toContinuousAffineMap).prod
        (B.comp (ContinuousLinearMap.snd ℝ M.V ℝ).toContinuousAffineMap), Prod.ext hA hB, ?_⟩
      rintro ⟨u, r⟩
      change TwistProd.mk (flipZero 1) (M.p (A u), circ (B r)) =
        g • TwistProd.mk (flipZero 1) (M.p u, circ r)
      rw [hs, hA', hB', one_smul]
    · obtain ⟨A, hA, hA'⟩ := M.deck (-1) v w h₁
      obtain ⟨B, hB, hB'⟩ := exists_affine_circ_smul_flip g h₂
      refine ⟨(A.comp (ContinuousLinearMap.fst ℝ M.V ℝ).toContinuousAffineMap).prod
        (B.comp (ContinuousLinearMap.snd ℝ M.V ℝ).toContinuousAffineMap), Prod.ext hA hB, ?_⟩
      rintro ⟨u, r⟩
      change TwistProd.mk (flipZero 1) (M.p (A u), circ (B r)) =
        g • TwistProd.mk (flipZero 1) (M.p u, circ r)
      rw [hs, hA', hB', ← hf, TwistProd.mk_neg_map]

omit [T2Space X] [ContinuousConstSMul ℤˣ X] [IsCancelSMul ℤˣ X] in
/-- `coind (X ×_{ℤ/2} Sⁿ_b) ≥ n` for nonempty `X`. -/
theorem coindexGE_twistProd_sphere (x : X) (n : ℕ) :
    CoindexGE (TwistProd X (flipZero n)) n :=
  ⟨(TwistProd.mk _).comp ⟨fun z => (x, z), by fun_prop⟩, fun z => by
    change TwistProd.mk _ (x, -z) = (-1 : ℤˣ) • TwistProd.mk _ (x, z)
    rw [TwistProd.smul_mk, TauCeti.Sphere.neg_one_smul]⟩

end Step

/-! ### The iterated twisted products -/

/-- A Hausdorff space with a free action of `ℤ/2`. -/
structure FreeSpace where
  /-- The space. -/
  carrier : Type
  [topology : TopologicalSpace carrier]
  [action : MulAction ℤˣ carrier]
  [t2 : T2Space carrier]
  [continuous : ContinuousConstSMul ℤˣ carrier]
  [free : IsCancelSMul ℤˣ carrier]

attribute [instance] FreeSpace.topology FreeSpace.action FreeSpace.t2 FreeSpace.continuous
  FreeSpace.free

/-- The space `Xₙ₊₁` of T. Matsushita, *Some examples of non-tidy spaces*, arXiv:1404.5848: `X₁` is
the circle with the antipodal action, and `Xₙ₊₁ = Xₙ ×_{ℤ/2} S¹_b`. -/
def circleTower : ℕ → FreeSpace
  | 0 => ⟨Sphere 1⟩
  | n + 1 => ⟨TwistProd (circleTower n).carrier (flipZero 1)⟩

/-- `ht Xₙ₊₁ = n + 1`. -/
theorem ht_circleTower (n : ℕ) : ht (circleTower n).carrier = (n + 1 : ℕ) := by
  induction n with
  | zero => exact ht_sphere 1
  | succ n ih => exact (ht_twistProd_sphere _ 1).trans (by rw [ih]; norm_cast)

/-- The affine model of `Xₙ₊₁`, of dimension `n + 1`. -/
def circleTowerModel : (n : ℕ) → AffineModel (circleTower n).carrier
  | 0 => circleModel
  | n + 1 => (circleTowerModel n).twist

/-- `coind Xₙ₊₁ = 1`. -/
theorem coind_circleTower (n : ℕ) : coind (circleTower n).carrier = 1 := by
  refine le_antisymm (le_of_forall_natCast_le fun m hm => ?_) ?_
  · by_contra h
    refine (circleTowerModel n).not_coindexGE_two ((le_coind_iff.mp hm).mono ?_)
    by_contra h'
    exact h (by exact_mod_cast (by omega : m ≤ 1))
  cases n with
  | zero => exact (coind_sphere 1).ge
  | succ n =>
    have : Nonempty (circleTower n).carrier := by
      rw [← heightGE_zero_iff]
      exact (le_ht_iff.mp (ht_circleTower n).ge).mono (Nat.zero_le _)
    exact le_coind_iff.mpr (coindexGE_twistProd_sphere this.some 1)

/-- The spaces `Xₙ` are compact. -/
theorem compactSpace_circleTower (n : ℕ) : CompactSpace (circleTower n).carrier := by
  induction n with
  | zero => exact inferInstanceAs (CompactSpace (Sphere 1))
  | succ n ih =>
    have := ih
    have : CompactSpace (TwistPre (circleTower n).carrier (flipZero 1)) :=
      inferInstanceAs (CompactSpace ((circleTower n).carrier × Sphere 1))
    exact inferInstanceAs (CompactSpace (Orbits (TwistPre (circleTower n).carrier (flipZero 1))))

/-- **Theorem 1.1** of T. Matsushita, *Some examples of non-tidy spaces*, Math. J. Okayama Univ. 59
(2017), 21–25, arXiv:1404.5848: for every positive integer `n` there is a (compact Hausdorff) space
with a free involution of Stiefel–Whitney height `n` and coindex `1`. -/
theorem exists_ht_eq_coind_eq_one (n : ℕ) (hn : 0 < n) :
    ∃ X : FreeSpace, CompactSpace X.carrier ∧ ht X.carrier = n ∧ coind X.carrier = 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact ⟨circleTower n, compactSpace_circleTower n, ht_circleTower n, coind_circleTower n⟩

/-! ### Coindex two and the fundamental group of the orbit space -/

section FundamentalGroup

variable {X : Type} [TopologicalSpace X] [MulAction ℤˣ X]

theorem circ_surjective : Function.Surjective circ := fun y => by
  obtain ⟨t, ht⟩ := Circle.exp_surjective (toCircle y)
  exact ⟨t, toCircle_injective ((toCircle_circ t).trans ht)⟩

/-- A null-homotopic loop is the composite of a null-homotopic map of the circle with
`t ↦ circ (2πt)`. -/
theorem exists_nullhomotopic_of_loop {Y : Type} [TopologicalSpace Y] {x : Y} (ψ : Path x x)
    (h : ψ.Homotopic (Path.refl x)) : ∃ F : C(Sphere 1, Y), F.Nullhomotopic ∧
      ∀ t : unitInterval, F (circ (2 * Real.pi * t)) = ψ t := by
  obtain ⟨H⟩ := h
  let q : C(unitInterval × unitInterval, unitInterval × Sphere 1) :=
    ⟨fun p => (p.1, circ (2 * Real.pi * p.2)), by fun_prop⟩
  have hpi := Real.pi_pos
  have hq : IsQuotientMap q := .of_surjective_continuous (by
    rintro ⟨s, y⟩
    obtain ⟨t, rfl⟩ := circ_surjective y
    refine ⟨(s, ⟨Int.fract (t / (2 * Real.pi)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩),
      Prod.ext rfl ?_⟩
    change circ (2 * Real.pi * Int.fract (t / (2 * Real.pi))) = circ t
    rw [circ_eq_iff]
    refine ⟨-⌊t / (2 * Real.pi)⌋, ?_⟩
    rw [Int.fract]
    push_cast
    field_simp
    ring) q.continuous
  have hf : Function.FactorsThrough H.toHomotopy.toContinuousMap q := by
    rintro ⟨s, t⟩ ⟨s', t'⟩ hst
    obtain rfl : s = s' := congrArg Prod.fst hst
    have ht : circ (2 * Real.pi * t) = circ (2 * Real.pi * t') := congrArg Prod.snd hst
    obtain ⟨m, hm⟩ := circ_eq_iff.mp ht
    have hm' : (t : ℝ) = t' + m := by
      have : 2 * Real.pi * ((t : ℝ) - t' - m) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · linarith
    have h0 : H (s, 0) = x := H.source s
    have h1 : H (s, 1) = x := H.target s
    change H (s, t) = H (s, t')
    have hm1 : -1 ≤ m := by
      have : (-1 : ℝ) ≤ m := by linarith [t.2.1, t'.2.2]
      exact_mod_cast this
    have hm2 : m ≤ 1 := by
      have : (m : ℝ) ≤ 1 := by linarith [t.2.2, t'.2.1]
      exact_mod_cast this
    obtain rfl | rfl | rfl : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    · push_cast at hm'
      rw [show t = 0 from Subtype.ext (by change (t : ℝ) = 0; linarith [t.2.1, t'.2.2]),
        show t' = 1 from Subtype.ext (by change (t' : ℝ) = 1; linarith [t.2.1, t'.2.2]), h0, h1]
    · rw [show t = t' from Subtype.ext (by simpa using hm')]
    · push_cast at hm'
      rw [show t = 1 from Subtype.ext (by change (t : ℝ) = 1; linarith [t.2.2, t'.2.1]),
        show t' = 0 from Subtype.ext (by change (t' : ℝ) = 0; linarith [t.2.2, t'.2.1]), h0, h1]
  let G := hq.lift H.toHomotopy.toContinuousMap hf
  have hG (s t : unitInterval) : G (s, circ (2 * Real.pi * t)) = H (s, t) :=
    DFunLike.congr_fun (hq.lift_comp _ hf) (s, t)
  refine ⟨G.comp ⟨fun y => (0, y), by fun_prop⟩, ⟨x, ⟨⟨G, fun _ => rfl, fun y => ?_⟩⟩⟩,
    fun t => (hG 0 t).trans (H.apply_zero t)⟩
  obtain ⟨⟨s, t⟩, hst⟩ := hq.surjective (1, y)
  have h2 : circ (2 * Real.pi * t) = y := congrArg Prod.snd hst
  rw [← h2]
  exact (hG 1 t).trans (H.apply_one t)

variable [ContinuousConstSMul ℤˣ X]

/-- The image `-γ` under the involution of a path `γ` from `x` to `-x`, a path from `-x`
to `x`. -/
def negPath {x : X} (γ : Path x ((-1 : ℤˣ) • x)) : Path ((-1 : ℤˣ) • x) x :=
  (γ.map (continuous_const_smul (-1 : ℤˣ))).cast rfl (neg_one_smul_neg_one_smul x).symm

theorem negPath_apply {x : X} (γ : Path x ((-1 : ℤˣ) • x)) (t : unitInterval) :
    negPath γ t = (-1 : ℤˣ) • γ t := rfl

/-- If the loop `γ · (-γ)` of a path `γ` from `x` to `-x` is null-homotopic, then there is an
equivariant map from `S²`. -/
theorem coindexGE_two_of_path {x : X} (γ : Path x ((-1 : ℤˣ) • x))
    (h : (γ.trans (negPath γ)).Homotopic (Path.refl x)) : CoindexGE X 2 := by
  obtain ⟨F, hF, hFt⟩ := exists_nullhomotopic_of_loop _ h
  refine ConnectedCover.next (τ := ⟨fun x : X => (-1 : ℤˣ) • x, continuous_const_smul _⟩)
    neg_one_smul_neg_one_smul F (fun y => ?_) hF
  change F (-y) = (-1 : ℤˣ) • F y
  have hpi := Real.pi_pos
  have key (t : unitInterval) (ht : (t : ℝ) ≤ 1 / 2) :
      F (-circ (2 * Real.pi * t)) = (-1 : ℤˣ) • F (circ (2 * Real.pi * t)) := by
    let t' : unitInterval := ⟨t + 1 / 2, by linarith [t.2.1], by linarith⟩
    have e : -circ (2 * Real.pi * t) = circ (2 * Real.pi * t') := by
      rw [← TauCeti.Sphere.neg_one_smul, ← circ_add_pi]
      congr 1
      change _ = 2 * Real.pi * (t + 1 / 2 : ℝ)
      ring
    rw [e, hFt, hFt, Path.trans_apply, Path.trans_apply, dite_eq_left ht]
    by_cases h0 : (t' : ℝ) ≤ 1 / 2
    · have ht0 : (t : ℝ) = 0 := by
        have : (t : ℝ) + 1 / 2 ≤ 1 / 2 := h0
        linarith [t.2.1]
      rw [dite_eq_left h0]
      have h1 : (⟨2 * (t' : ℝ), by constructor <;> linarith [t'.2.1]⟩ : unitInterval) = 1 :=
        Subtype.ext (by change 2 * ((t : ℝ) + 1 / 2) = 1; rw [ht0]; norm_num)
      have h2 : (⟨2 * (t : ℝ), by constructor <;> linarith [t.2.1]⟩ : unitInterval) = 0 :=
        Subtype.ext (by change 2 * (t : ℝ) = 0; rw [ht0]; norm_num)
      rw [h1, h2, γ.source, γ.target]
    · rw [dite_eq_right h0, negPath_apply]
      congr 2
      exact Subtype.ext (by change 2 * ((t : ℝ) + 1 / 2) - 1 = 2 * (t : ℝ); ring)
  obtain ⟨r, rfl⟩ := circ_surjective y
  obtain ⟨t, ht⟩ : ∃ t : unitInterval, circ (2 * Real.pi * t) = circ r := by
    refine ⟨⟨Int.fract (r / (2 * Real.pi)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    rw [circ_eq_iff]
    refine ⟨-⌊r / (2 * Real.pi)⌋, ?_⟩
    change 2 * Real.pi * Int.fract (r / (2 * Real.pi)) = _
    rw [Int.fract]
    push_cast
    field_simp
    ring
  rw [← ht]
  by_cases h1 : (t : ℝ) ≤ 1 / 2
  · exact key t h1
  · let u : unitInterval := ⟨t - 1 / 2, by linarith, by linarith [t.2.2]⟩
    have e : circ (2 * Real.pi * t) = -circ (2 * Real.pi * u) := by
      rw [← TauCeti.Sphere.neg_one_smul, ← circ_add_pi]
      congr 1
      change _ = 2 * Real.pi * (t - 1 / 2 : ℝ) + Real.pi
      ring
    rw [e, neg_neg, key u (by change (t : ℝ) - 1 / 2 ≤ 1 / 2; linarith [t.2.2]),
      neg_one_smul_neg_one_smul]

/-- An equivariant map from `S²` gives a path `γ` from some `x` to `-x` such that the loop
`γ · (-γ)` is null-homotopic. -/
theorem CoindexGE.exists_path (h : CoindexGE X 2) : ∃ (x : X) (γ : Path x ((-1 : ℤˣ) • x)),
    (γ.trans (negPath γ)).Homotopic (Path.refl x) := by
  have := simplyConnectedSpace_sphere_two
  obtain ⟨f, hf⟩ := h
  obtain ⟨z⟩ := sphere_nonempty 2
  let σ : Path z (-z) := PathConnectedSpace.somePath z (-z)
  let σ' : Path (-z) z := (σ.map continuous_neg).cast rfl (neg_neg z).symm
  refine ⟨f z, (σ.map f.continuous).cast rfl (hf z).symm, ?_⟩
  have h1 := (SimplyConnectedSpace.paths_homotopic (σ.trans σ') (Path.refl z)).map f
  have e : ((σ.map f.continuous).cast rfl (hf z).symm).trans
      (negPath ((σ.map f.continuous).cast rfl (hf z).symm)) = (σ.trans σ').map f.continuous := by
    ext t
    change _ = f ((σ.trans σ') t)
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · rfl
    · exact (hf _).symm
  rw [e]
  exact h1

variable [T2Space X] [IsCancelSMul ℤˣ X]

/-- **Theorem 2.3** of T. Matsushita, *Some examples of non-tidy spaces*, Math. J. Okayama Univ. 59
(2017), 21–25, arXiv:1404.5848: a path-connected free `ℤ/2`-space `X` has an equivariant map from
`S²` if and only if the fundamental group of the orbit space has an element `α` with `α² = 1` that
is not in the image of the fundamental group of `X`. -/
theorem coindexGE_two_iff [PathConnectedSpace X] (x₀ : X) :
    CoindexGE X 2 ↔ ∃ α : FundamentalGroup (Orbits X) (orbitMap X x₀), α * α = 1 ∧
      α ∉ (FundamentalGroup.map (orbitMap X) x₀).range := by
  have hc := (isQuotientCoveringMap_orbitMap (X := X)).isCoveringMap
  have hnn (x : X) : orbitMap X ((-1 : ℤˣ) • x) = orbitMap X x := orbitMap_smul (-1) x
  constructor
  · intro h
    obtain ⟨x, γ, hγ⟩ := h.exists_path
    let β : FundamentalGroup (Orbits X) (orbitMap X x) :=
      .of (.mk ((γ.map (orbitMap X).continuous).cast rfl (hnn x).symm))
    have hβ : β * β = 1 := by
      have e := (Path.Homotopic.Quotient.eq.mpr (hγ.map (orbitMap X)))
      refine congrArg FundamentalGroup.fromPath (Eq.trans ?_ e)
      refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
      change _ = orbitMap X ((γ.trans (negPath γ)) t)
      rw [Path.trans_apply, Path.trans_apply]
      split_ifs
      · rfl
      · exact (hnn _).symm
    let δ : Path x x₀ := PathConnectedSpace.somePath x x₀
    let e := FundamentalGroup.fundamentalGroupMulEquivOfPath (δ.map (orbitMap X).continuous)
    refine ⟨e β, by rw [← map_mul, hβ, map_one], ?_⟩
    rintro ⟨a, ha⟩
    have h1 : hc.monodromy (e β).asHom ⟨x₀, rfl⟩ = ⟨x₀, rfl⟩ := by
      rw [← ha]
      exact hc.monodromy_map a.asHom
    have h3 : hc.monodromy (.mk (δ.symm.map (orbitMap X).continuous)) ⟨x₀, rfl⟩ = ⟨x, rfl⟩ :=
      hc.monodromy_map (.mk δ.symm)
    have h4 : hc.monodromy β.asHom ⟨x, rfl⟩ = ⟨(-1 : ℤˣ) • x, hnn x⟩ :=
      Subtype.ext ((hc.monodromy_eq_apply_one (Γ := γ.toContinuousMap) rfl γ.source).trans γ.target)
    have h5 : hc.monodromy (.mk (δ.map (orbitMap X).continuous)) ⟨(-1 : ℤˣ) • x, hnn x⟩ =
        ⟨(-1 : ℤˣ) • x₀, hnn x₀⟩ := by
      let δ' := δ.map (continuous_const_smul (-1 : ℤˣ))
      exact Subtype.ext ((hc.monodromy_eq_apply_one (γ := δ.map (orbitMap X).continuous)
        (Γ := δ'.toContinuousMap) (funext fun t => hnn (δ t)) δ'.source).trans δ'.target)
    have h6 : hc.monodromy (e β).asHom ⟨x₀, rfl⟩ = ⟨(-1 : ℤˣ) • x₀, hnn x₀⟩ :=
      (hc.monodromy_trans_apply (.mk (δ.symm.map (orbitMap X).continuous)) _ _).trans
        ((congrArg _ h3).trans ((hc.monodromy_trans_apply β.asHom _ _).trans
          ((congrArg _ h4).trans h5)))
    exact neg_one_smul_ne x₀ (congrArg Subtype.val (h6.symm.trans h1))
  · rintro ⟨α, h1, h2⟩
    obtain ⟨a, ha⟩ := Path.Homotopic.Quotient.mk_surjective α.asHom
    have hα : α = .of (.mk a) := by rw [ha]
    subst hα
    let Γ := hc.liftPath a x₀ a.source
    have hΓ : orbitMap X ∘ Γ = a := hc.liftPath_lifts _ _ _
    have hΓ0 : Γ 0 = x₀ := hc.liftPath_zero _ _ _
    have hΓ1 : orbitMap X (Γ 1) = orbitMap X x₀ := (congrFun hΓ 1).trans a.target
    obtain ⟨g, hg⟩ := isQuotientCoveringMap_orbitMap.apply_eq_iff_mem_orbit.mp hΓ1
    rcases Int.units_eq_one_or g with rfl | rfl
    · refine absurd ⟨.of (.mk ⟨Γ, hΓ0, hg.symm.trans (one_smul _ _)⟩), ?_⟩ h2
      exact congrArg (fun p => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
        (Path.ext hΓ)
    · let γ : Path x₀ ((-1 : ℤˣ) • x₀) := ⟨Γ, hΓ0, hg.symm⟩
      refine coindexGE_two_of_path γ (Path.Homotopic.Quotient.eq.mp
        (hc.injective_path_homotopic_map _ _ ?_))
      have h3 : (Path.Homotopic.Quotient.mk a).trans (.mk a) =
        .mk (Path.refl (orbitMap X x₀)) := congrArg CategoryTheory.End.asHom h1
      refine Eq.trans ?_ h3
      refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
      change orbitMap X ((γ.trans (negPath γ)) t) = _
      rw [Path.trans_apply, Path.trans_apply]
      split_ifs
      · exact congrFun hΓ _
      · exact (hnn _).trans (congrFun hΓ _)

end FundamentalGroup

end TopComb.Z2
