module

public import TopComb.TransformationGroups.VectorBundle.OrbitDescent
public import TopComb.TransformationGroups.VectorBundleSum.InverseBundle
public import PaperLib.Topology.BorsukUlam.SignCharacter

/-!
# The line bundle of a double covering

Let `p : Y → B` be a principal bundle for the group `C` of order two. The orbit space
`L = Y ×_C ℝ`, where `C` acts on `ℝ` by the sign, is a real line bundle over `B`
(`TopComb.DoubleCover.lineBundle`). We consider `L` as a `G`-vector bundle for a group `G` which
acts trivially on `B` and on `L`.

* `TopComb.DoubleCover.isTrivialOver`: if `W ⊆ B` is open and `φ : Y → ℝ` is a function with
  `φ(g y) = sign(g) φ(y)` which is continuous and different from zero on `p⁻¹(W)`, then `L` is
  trivial over `W`;
* `TopComb.DoubleCover.exists_odd_of_isInverse`: if `L` has an inverse bundle, then there is a
  continuous map `f : Y → ℝⁿ ∖ {0}` with `f(g y) = sign(g) f(y)`.

This is used for T. tom Dieck, *Transformation Groups* (de Gruyter 1987), I.(9.7), p. 69.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory Function MulAction
open SignCharacter
open TopComb.LinearBundle

namespace TopComb.DoubleCover

/-- The group of order two. -/
abbrev C₂ : Type := Multiplicative (ZMod 2)

/-! ### The sign representation -/

/-- The real numbers with the action of `C₂` by the sign. -/
def SignLine : Type := ℝ

namespace SignLine

instance : AddCommGroup SignLine := inferInstanceAs (AddCommGroup ℝ)
instance : Module ℝ SignLine := inferInstanceAs (Module ℝ ℝ)
instance : TopologicalSpace SignLine := inferInstanceAs (TopologicalSpace ℝ)
instance : IsTopologicalAddGroup SignLine := inferInstanceAs (IsTopologicalAddGroup ℝ)
instance : ContinuousSMul ℝ SignLine := inferInstanceAs (ContinuousSMul ℝ ℝ)
instance : T2Space SignLine := inferInstanceAs (T2Space ℝ)
instance : FiniteDimensional ℝ SignLine := inferInstanceAs (FiniteDimensional ℝ ℝ)

/-- A real number as an element of the sign representation. -/
def of (v : ℝ) : SignLine := v

/-- An element of the sign representation as a real number. -/
def val (v : SignLine) : ℝ := v

instance : DistribMulAction C₂ SignLine where
  smul g v := of (zmod2Sign g * v.val)
  one_smul v := by
    change zmod2Sign 1 * v.val = v.val
    rw [zmod2Sign_one, one_mul]
  mul_smul g h v := by
    change zmod2Sign (g * h) * v.val = zmod2Sign g * (zmod2Sign h * v.val)
    rw [zmod2Sign_mul, mul_assoc]
  smul_zero g := mul_zero (zmod2Sign g)
  smul_add g v w := mul_add (zmod2Sign g) v.val w.val

theorem val_smul (g : C₂) (v : SignLine) : (g • v).val = zmod2Sign g * v.val := rfl

instance : SMulCommClass C₂ ℝ SignLine :=
  ⟨fun g c v ↦ mul_left_comm (zmod2Sign g) c v.val⟩

instance : ContinuousSMul C₂ SignLine :=
  ⟨continuous_prod_of_discrete_left.2 fun g ↦
    show Continuous fun v : ℝ ↦ zmod2Sign g * v from continuous_const.mul continuous_id⟩

end SignLine

/-! ### The line bundle -/

variable {Y : Type} [TopologicalSpace Y] [MulAction C₂ Y] [ContinuousSMul C₂ Y] {B : Type}
  [TopologicalSpace B] {p : Y → B} (h : HasEquivariantCharts C₂ p)

/-- The bundle `Y × ℝ` over `Y` with the action by the sign. -/
abbrev signBundle (Y : Type) [TopologicalSpace Y] [MulAction C₂ Y] [ContinuousSMul C₂ Y] :
    EquivariantVectorBundle.{0, 0, 0, 0} ℝ C₂ Y :=
  .trivial ℝ C₂ Y SignLine

/-- **The line bundle** `Y ×_C ℝ` over `B`. -/
def lineBundle : TopVectorBundle.{0, 0, 0} ℝ B := (signBundle Y).orbitBundle h

/-- The class of `(y, v)` in `Y ×_C ℝ`. -/
def lineMk (y : Y) (v : ℝ) : (lineBundle h).Total :=
  (signBundle Y).toOrbitBundle h ⟨y, SignLine.of v⟩

theorem lineMk_smul (g : C₂) (y : Y) (v : ℝ) :
    lineMk h (g • y) (zmod2Sign g * v) = lineMk h y v :=
  (signBundle Y).toOrbitBundle_smul h g ⟨y, SignLine.of v⟩

theorem continuous_lineMk (v : ℝ) : Continuous fun y ↦ lineMk h y v :=
  ((signBundle Y).isQuotientMap_toOrbitBundle h).continuous.comp
    ((EquivariantVectorBundle.trivialHomeomorph ℝ Y SignLine).symm.continuous.comp
      (continuous_id.prodMk continuous_const))

/-- The function `[y, v] ↦ φ(y) v` on the line bundle, for `φ(g y) = sign(g) φ(y)`. -/
def pairing (φ : Y → ℝ) (e : (lineBundle h).Total) : ℝ :=
  φ ((signBundle Y).orbitLift h e).proj * SignLine.val ((signBundle Y).orbitLift h e).2

variable {φ : Y → ℝ} (hφ : ∀ (g : C₂) y, φ (g • y) = zmod2Sign g * φ y)

include hφ

theorem pairing_toOrbitBundle (e : (signBundle Y).Total) :
    pairing h φ ((signBundle Y).toOrbitBundle h e) = φ e.proj * SignLine.val e.2 := by
  have h1 := (signBundle Y).orbitLift_orbitMk h e
  unfold pairing
  rw [show (signBundle Y).orbitLift h ((signBundle Y).toOrbitBundle h e) = _ from h1]
  change φ (_ • e.proj) * (zmod2Sign _ * SignLine.val e.2) = _
  rw [hφ, mul_mul_mul_comm, ← sq, zmod2Sign_sq, one_mul]

theorem pairing_lineMk (y : Y) (v : ℝ) : pairing h φ (lineMk h y v) = φ y * v :=
  pairing_toOrbitBundle h hφ ⟨y, SignLine.of v⟩

theorem continuousOn_pairing {W : Set B} (hW : IsOpen W) (hc : ContinuousOn φ (p ⁻¹' W)) :
    ContinuousOn (pairing h φ) {e | e.proj ∈ W} := by
  have hW' : IsOpen {e : (lineBundle h).Total | e.proj ∈ W} :=
    hW.preimage (lineBundle h).continuous_proj
  refine (((signBundle Y).isQuotientMap_toOrbitBundle h).continuousOn_isOpen_iff hW').2 ?_
  have h1 := (EquivariantVectorBundle.trivialHomeomorph ℝ Y SignLine (G := C₂)).continuous
  refine ContinuousOn.congr (f := fun e : (signBundle Y).Total ↦ φ e.proj * SignLine.val e.2) ?_
    fun e _ ↦ pairing_toOrbitBundle h hφ e
  exact (hc.comp (continuous_fst.comp h1).continuousOn fun e he ↦ he).mul
    (continuous_snd.comp h1).continuousOn

omit hφ in
/-- The map `v ↦ [y, v]` is a linear isomorphism from `ℝ` to the fibre over `p(y)`. -/
theorem exists_fiber_equiv (y : Y) : ∃ L : ℝ ≃ₗ[ℝ] (lineBundle h).Fiber (p y),
    ∀ v, lineMk h y v = ⟨p y, L v⟩ :=
  (signBundle Y).linearEquivAt_toOrbitBundle h y

/-- On the fibre over `b` with `φ ≠ 0` over `b` the function `[y, v] ↦ φ(y) v` is a linear
isomorphism. -/
theorem bijective_pairing (b : B) (hb : ∀ y, p y = b → φ y ≠ 0) :
    IsLinearMap ℝ (fun v : (lineBundle h).Fiber b ↦ pairing h φ ⟨b, v⟩) ∧
      Function.Bijective fun v : (lineBundle h).Fiber b ↦ pairing h φ ⟨b, v⟩ := by
  obtain ⟨y, rfl⟩ := h.surjective b
  obtain ⟨L, hL⟩ := exists_fiber_equiv h y
  have h3 : (fun v : (lineBundle h).Fiber (p y) ↦ pairing h φ ⟨p y, v⟩) =
      ((LinearEquiv.smulOfNeZero ℝ ℝ (φ y) (hb y rfl)).toLinearMap ∘ₗ L.symm.toLinearMap) := by
    funext v
    have h2 := pairing_lineMk h hφ y (L.symm v)
    rw [hL, L.apply_symm_apply] at h2
    exact h2
  rw [h3]
  exact ⟨LinearMap.isLinear _,
    (LinearEquiv.smulOfNeZero ℝ ℝ (φ y) (hb y rfl)).bijective.comp L.symm.bijective⟩

omit hφ

/-! ### The bundle with a trivial action -/

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MulAction G B]
  [ContinuousSMul G B] (hG : ∀ (g : G) (b : B), g • b = b)

/-- The line bundle with the trivial action of a group `G`. -/
def gLineBundle : EquivariantVectorBundle.{0, 0, 0, 0} ℝ G B :=
  (lineBundle h).invariantPullback (.id B) hG

/-- The points of the bundle with the trivial action. -/
def toGLine : (gLineBundle h hG).Total → (lineBundle h).Total :=
  (lineBundle h).invariantPullbackMap (.id B) hG

omit [IsTopologicalGroup G] in
theorem continuous_toGLine : Continuous (toGLine h hG) :=
  (lineBundle h).continuous_invariantPullbackMap (.id B) hG

omit [IsTopologicalGroup G] in
theorem exists_toGLine (b : B) : ∃ L : (gLineBundle h hG).Fiber b ≃ₗ[ℝ] (lineBundle h).Fiber b,
    ∀ v, toGLine h hG ⟨b, v⟩ = ⟨b, L v⟩ :=
  (lineBundle h).linearEquivAt_invariantPullbackMap (.id B) hG b

/-- The trivial action of `G` on `ℝ`. -/
abbrev TrivialLine (G : Type) [Group G] : Type :=
  RepresentationSpace (1 : Representation ℝ G ℝ)

instance : ContinuousSMul G (TrivialLine G) := ⟨continuous_snd⟩

include hφ hG

omit [IsTopologicalGroup G] in
/-- **Trivializations of the line bundle**: let `W ⊆ B` be open. If `φ(g y) = sign(g) φ(y)` and `φ`
is continuous and different from zero on `p⁻¹(W)`, then the bundle is trivial over `W`. -/
theorem isTrivialOver (W : SubMulAction G B) (hW : IsOpen (W : Set B))
    (hc : ContinuousOn φ (p ⁻¹' W)) (h0 : ∀ y, p y ∈ W → φ y ≠ 0) :
    (gLineBundle h hG).IsTrivialOver W := by
  let E := gLineBundle h hG
  let i := EquivariantVectorBundle.subspaceInclusion W
  have : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
  have hcs : ContinuousSMul G (G ⧸ (⊤ : Subgroup G)) :=
    ⟨continuous_of_const fun _ _ ↦ Subsingleton.elim _ _⟩
  let T : (E.restrict W).Total → TrivialLine G := fun e ↦
    pairing h φ (toGLine h hG (E.inducedTo i e))
  have hT : Continuous T := (continuousOn_pairing h hφ hW hc).comp_continuous
    ((continuous_toGLine h hG).comp (E.continuous_inducedTo i)) fun e ↦ e.proj.2
  have hb (x : W) : IsLinearMap ℝ (fun v : (E.restrict W).Fiber x ↦ T ⟨x, v⟩) ∧
      Function.Bijective fun v : (E.restrict W).Fiber x ↦ T ⟨x, v⟩ := by
    obtain ⟨L₁, hL₁⟩ := E.linearEquivAt_inducedTo i x
    obtain ⟨L₂, hL₂⟩ := exists_toGLine h hG x
    obtain ⟨h1, h2⟩ := bijective_pairing h hφ x fun y hy ↦ h0 y (hy ▸ x.2)
    have h3 : (fun v : (E.restrict W).Fiber x ↦ T ⟨x, v⟩) =
        (h1.mk' _ ∘ₗ L₂.toLinearMap) ∘ₗ L₁.toLinearMap := funext fun v ↦
      congrArg (pairing h φ) ((congrArg (toGLine h hG) (hL₁ v)).trans (hL₂ (L₁ v)))
    rw [h3]
    exact ⟨LinearMap.isLinear _, (h2.comp L₂.bijective).comp L₁.bijective⟩
  have hs (g : G) (e : (E.restrict W).Total) : T (g • e) = g • T e := by
    refine congrArg (pairing h φ) ((congrArg (toGLine h hG) (E.inducedTo_smul i g e)).trans ?_)
    exact (lineBundle h).invariantPullbackMap_smul (.id B) hG g _
  let f : EquivariantMap G W (G ⧸ (⊤ : Subgroup G)) :=
    ⟨⟨fun _ ↦ QuotientGroup.mk 1, continuous_const⟩, fun _ _ ↦ Subsingleton.elim _ _⟩
  let j₁ : E.restrict W ≅ .trivial ℝ G W (TrivialLine G) :=
    EquivariantVectorBundle.isoOfBijective
      (EquivariantVectorBundle.toTrivial T hT (fun x ↦ (hb x).1) hs) fun x ↦ by
        have h4 : (EquivariantVectorBundle.fiberMap
            (EquivariantVectorBundle.toTrivial T hT (fun x ↦ (hb x).1) hs) x :
              (E.restrict W).Fiber x → _) = fun v ↦ T ⟨x, v⟩ :=
          funext fun v ↦ EquivariantVectorBundle.fiberMap_toTrivial T hT _ hs x v
        rw [h4]
        exact (hb x).2
  let j₂ : EquivariantVectorBundle.trivial ℝ G W (TrivialLine G) ≅
      (EquivariantVectorBundle.trivial ℝ G (G ⧸ (⊤ : Subgroup G)) (TrivialLine G)).induced f :=
    EquivariantVectorBundle.isoInduced f (fun e ↦ ⟨f e.proj, e.2⟩)
      ((EquivariantVectorBundle.trivialHomeomorph ℝ _ (TrivialLine G)).symm.continuous.comp
        ((f.continuous.comp continuous_fst).prodMk continuous_snd |>.comp
          (EquivariantVectorBundle.trivialHomeomorph ℝ W (TrivialLine G) (G := G)).continuous))
      (fun x ↦ ⟨.refl ℝ _, fun _ ↦ rfl⟩) fun g e ↦ by
        refine (EquivariantVectorBundle.trivialHomeomorph ℝ _ (TrivialLine G)).injective ?_
        exact Prod.ext (Subsingleton.elim _ _) rfl
  exact ⟨⊤, isClosed_univ, hcs, _, f, ⟨j₁ ≪≫ j₂⟩⟩

omit hφ

/-- **Inverse bundles and odd maps**: if the line bundle has an inverse bundle, then there is a
continuous map `f : Y → ℝⁿ` without zeros such that `f(g y) = sign(g) f(y)`. -/
theorem exists_odd_of_isInverse [CompactSpace G]
    (hE : ∃ F, (gLineBundle h hG).IsInverse F) : ∃ (n : ℕ) (f : C(Y, EuclideanSpace ℝ (Fin n))),
      (∀ y, f y ≠ 0) ∧ ∀ (g : C₂) y, f (g • y) = zmod2Sign g • f y := by
  obtain ⟨n, π, T, -, -, hT⟩ :=
    EquivariantVectorBundle.exists_isInverse_iff_exists_representationMap.1 hE
  let s : Y → (gLineBundle h hG).Total := fun y ↦
    (lineBundle h).toPullback (ContinuousMap.id B) (p y) (lineMk h y 1) rfl
  have hs (y : Y) : toGLine h hG (s y) = lineMk h y 1 :=
    (lineBundle h).pullbackMap_toPullback (ContinuousMap.id B) _ _ _
  have hsc : Continuous s := (TopVectorBundle.continuous_pullback_iff (E := lineBundle h)
    (f := ContinuousMap.id B)).2 ⟨h.continuous_proj,
      (continuous_lineMk h 1).congr fun y ↦ (hs y).symm⟩
  let w (y : Y) : (gLineBundle h hG).Fiber (p y) := (s y).2
  have hg (g : C₂) (y : Y) : s (g • y) = ⟨p y, zmod2Sign g • w y⟩ := by
    refine TopVectorBundle.invariantPullback_ext (p := .id B) (hp := hG) (D := lineBundle h)
      (h.proj_smul g y) ((hs (g • y)).trans ?_)
    obtain ⟨L, hL⟩ := exists_fiber_equiv h y
    obtain ⟨L₂, hL₂⟩ := exists_toGLine h hG (p y)
    have h1 : L₂ (w y) = L 1 := Bundle.TotalSpace.mk_injective (F := Unit) (p y)
      ((hL₂ _).symm.trans ((hs y).trans (hL 1)))
    refine Eq.trans ?_ (hL₂ _).symm
    refine Eq.trans ?_ (congrArg (Bundle.TotalSpace.mk (p y))
      ((map_smul L₂ _ _).trans (congrArg _ h1))).symm
    rw [← map_smul, ← hL, ← lineMk_smul h g y, smul_eq_mul, mul_one, ← sq,
      zmod2Sign_sq]
  refine ⟨n, ⟨fun y ↦ T.toFun (s y), T.continuous_toFun.comp hsc⟩, fun y h0 ↦ ?_, fun g y ↦ ?_⟩
  · have h1 : w y = 0 := hT (p y) (h0.trans (map_zero (T.app (p y))).symm)
    obtain ⟨L, hL⟩ := exists_fiber_equiv h y
    obtain ⟨L₂, hL₂⟩ := exists_toGLine h hG (p y)
    have h2 : L₂ (w y) = L 1 := Bundle.TotalSpace.mk_injective (F := Unit) (p y)
      ((hL₂ _).symm.trans ((hs y).trans (hL 1)))
    have h3 : L 1 = 0 := h2.symm.trans ((congrArg L₂ h1).trans (map_zero L₂))
    exact one_ne_zero (L.injective (h3.trans (map_zero L).symm))
  · exact (congrArg T.toFun (hg g y)).trans (map_smul (T.app (p y)) (zmod2Sign g) (w y))

end TopComb.DoubleCover
