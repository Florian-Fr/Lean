module

public import TopComb.BurnsideRing.Exercises.CyclicRepresentations
public import TopComb.KTheory.EquivariantPairs.BundleMorphisms

/-!
# Tensor products with one-dimensional representations

Let `χ : G → ℂˣ` be a homomorphism. The bundle `twist χ E` has the same fibres as the `G`-bundle
`E`, and the action of `g` is multiplied by `χ(g)`. It is isomorphic to the tensor product of `E`
with the one-dimensional representation `L_χ`, so that its class is `[L_χ] [E]`
(`TopComb.BurnsideRing.of_twist`).

Morphisms of bundles are given by equivariant families of linear maps of the fibres. A `G`-map
`f : X → L_χ`, that is, a function with `f(g x) = χ(g) f(x)`, defines the morphism `E → twist χ E`
which is the multiplication by `f(x)` on the fibre over `x`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Topology TopComb.ExteriorCharacters
open scoped Classical MonoidalCategory

namespace TopComb.BurnsideRing

universe u v w

variable {G : Type u} [Group G] {X : Type v} [TopologicalSpace X] [MulAction G X]

/-- The representation `V ⊗ L_χ`, on the same vector space as `V`. -/
def twistRep (χ : G →* ℂˣ) (V : FDRep ℂ G) : FDRep ℂ G where
  V := V.V
  ρ :=
    { toFun g := .of ((χ g : ℂ) • actionHom V g)
      map_one' := by
        rw [map_one, Units.val_one, one_smul, actionHom_one]
        rfl
      map_mul' g h := by
        refine congrArg End.of ?_
        change _ = ((χ h : ℂ) • actionHom V h) ≫ ((χ g : ℂ) • actionHom V g)
        rw [actionHom_mul, Linear.smul_comp, Linear.comp_smul, smul_smul, map_mul, Units.val_mul,
          mul_comm] }

theorem actionHom_twistRep (χ : G →* ℂˣ) (V : FDRep ℂ G) (g : G) :
    actionHom (twistRep χ V) g = (χ g : ℂ) • actionHom V g := rfl

/-- The family of vector spaces of a bundle with the action multiplied by `χ`. -/
def twistFamily (χ : G →* ℂˣ) (E : DiscreteBundle ℂ G X) : DiscreteBundle ℂ G X where
  obj y := E.obj y
  map a := (χ a.hom : ℂ) • E.map a
  map_id y := by
    have h : (𝟙 y : y ⟶ y).hom = (1 : G) := rfl
    rw [h, map_one, Units.val_one, one_smul, E.map_id]
  map_comp a b := by
    have h : (a ≫ b).hom = (b.hom * a.hom : G) := rfl
    rw [h, E.map_comp, Linear.smul_comp, Linear.comp_smul, smul_smul, map_mul, Units.val_mul,
      mul_comm]

/-- A morphism of families as a morphism of the families with the action multiplied by `χ`. -/
def twistFamilyMap (χ : G →* ℂˣ) {E F : DiscreteBundle ℂ G X} (u : E ⟶ F) :
    twistFamily χ E ⟶ twistFamily χ F where
  app y := u.app y
  naturality y y' a := by
    change ((χ a.hom : ℂ) • E.map a) ≫ u.app y' = u.app y ≫ ((χ a.hom : ℂ) • F.map a)
    rw [Linear.smul_comp, Linear.comp_smul, u.naturality]

/-- The bundle `E ⊗ L_χ`, with the same fibres as `E`. -/
def twist (χ : G →* ℂˣ) (E : ContinuousBundle G X) : ContinuousBundle G X where
  family := twistFamily χ E.family
  ambient := twistRep χ E.ambient
  incl := { app := fun y ↦ E.incl.app y
            naturality := fun _ _ a ↦ (twistFamilyMap χ E.incl).naturality a }
  proj := { app := fun y ↦ E.proj.app y
            naturality := fun _ _ a ↦ (twistFamilyMap χ E.proj).naturality a }
  retract := NatTrans.ext (funext fun y ↦ by
    have h := congrArg (fun u ↦ NatTrans.app u y) E.retract
    exact h)
  regular := E.regular

/-! ### Morphisms given by linear maps of the fibres -/

/-- The linear map of the fibres over `x` of a morphism of bundles. -/
def onFibre {E F : ContinuousBundle G X} (u : E ⟶ F) (x : X) :
    E.family.obj (ActionCategory.objEquiv G X x) ⟶ F.family.obj (ActionCategory.objEquiv G X x) :=
  u.val.app (ActionCategory.objEquiv G X x)

section Fibres

variable {E F H : ContinuousBundle G X}

theorem hom_ext_onFibre {u v : E ⟶ F} (h : ∀ x, onFibre u x = onFibre v x) : u = v :=
  hom_ext_fibre h

theorem onFibre_comp (u : E ⟶ F) (v : F ⟶ H) (x : X) :
    onFibre (u ≫ v) x = onFibre u x ≫ onFibre v x := rfl

theorem onFibre_id (x : X) : onFibre (𝟙 E) x = 𝟙 _ := rfl

theorem onFibre_zero (x : X) : onFibre (0 : E ⟶ F) x = 0 := rfl

theorem onFibre_add (u v : E ⟶ F) (x : X) : onFibre (u + v) x = onFibre u x + onFibre v x := rfl

theorem onFibre_neg (u : E ⟶ F) (x : X) : onFibre (-u) x = -onFibre u x := rfl

theorem onFibre_sub (u v : E ⟶ F) (x : X) : onFibre (u - v) x = onFibre u x - onFibre v x := by
  rw [sub_eq_add_neg, onFibre_add, onFibre_neg, ← sub_eq_add_neg]

/-- A morphism `E → F` as a morphism `twist χ E → twist χ F`. -/
def twistMap (χ : G →* ℂˣ) (u : E ⟶ F) : twist χ E ⟶ twist χ F :=
  ⟨twistFamilyMap χ u.val, u.property⟩

theorem onFibre_twistMap (χ : G →* ℂˣ) (u : E ⟶ F) (x : X) :
    onFibre (twistMap χ u) x = onFibre u x := rfl

/-- The function `X → Hom(V, W)` of the ambient representations given by a morphism of bundles. -/
def ambientFun (u : E ⟶ F) (x : X) : E.ambient.V ⟶ F.ambient.V :=
  fibreMap (ambientHom u) x

theorem matrixContinuous_ambientFun (u : E ⟶ F) : MatrixContinuous (ambientFun u) :=
  regular_ambientHom u

theorem ambientFun_naturality (u : E ⟶ F) (g : G) (x : X) :
    actionHom E.ambient g ≫ ambientFun u (g • x) = ambientFun u x ≫ actionHom F.ambient g :=
  fibreMap_naturality _ g x

theorem ambientFun_eq_zero_iff (u : E ⟶ F) (x : X) : ambientFun u x = 0 ↔ onFibre u x = 0 := by
  let y := ActionCategory.objEquiv G X x
  constructor
  · intro h
    have h1 := congrArg (fun m ↦ NatTrans.app m y) (incl_ambientHom_proj u)
    change E.incl.app y ≫ (ambientHom u).app y ≫ F.proj.app y = u.val.app y at h1
    change (ambientHom u).app y = 0 at h
    rw [h, zero_comp, comp_zero] at h1
    exact h1.symm
  · intro h
    change E.proj.app y ≫ u.val.app y ≫ F.incl.app y = 0
    change u.val.app y = 0 at h
    rw [h, zero_comp, comp_zero]

/-- The morphism `E → twist χ F` which is the product of a morphism `u : E → F` with a function
`c : X → ℂ` such that `c(g x) = χ(g) c(x)`. The product of `c` with the matrix entries of `u` has to
be continuous. -/
def scaleTo (χ : G →* ℂˣ) (u : E ⟶ F) (c : X → ℂ) (hc : ∀ g x, c (g • x) = χ g * c x)
    (h : MatrixContinuous fun x ↦ c x • ambientFun u x) : E ⟶ twist χ F :=
  ⟨{ app := fun y ↦ (c y.back • u.val.app y : E.family.obj y ⟶ F.family.obj y)
     naturality := fun y y' a ↦ by
      have ha : (a.hom : G) • y.back = y'.back := a.map_val
      change E.family.map a ≫ (c y'.back • u.val.app y') =
        (c y.back • u.val.app y) ≫ ((χ a.hom : ℂ) • F.family.map a)
      rw [← ha, hc, Linear.comp_smul, Linear.smul_comp, Linear.comp_smul, smul_smul,
        u.val.naturality, mul_comm] }, by
    refine fun l ↦ (h l).congr fun x ↦ congrArg l ?_
    let y := ActionCategory.objEquiv G X x
    change c x • (E.proj.app y ≫ u.val.app y ≫ F.incl.app y) =
      E.proj.app y ≫ (c x • u.val.app y) ≫ F.incl.app y
    rw [Linear.smul_comp, Linear.comp_smul]⟩

theorem onFibre_scaleTo (χ : G →* ℂˣ) (u : E ⟶ F) (c : X → ℂ)
    (hc : ∀ g x, c (g • x) = χ g * c x) (h : MatrixContinuous fun x ↦ c x • ambientFun u x)
    (x : X) :
    onFibre (scaleTo χ u c hc h) x = c x • onFibre u x := rfl

/-- The morphism `twist χ E → F` which is the product of a morphism `u : E → F` with a function
`c : X → ℂ` such that `χ(g) c(g x) = c(x)`. -/
def scaleFrom (χ : G →* ℂˣ) (u : E ⟶ F) (c : X → ℂ) (hc : ∀ g x, χ g * c (g • x) = c x)
    (h : MatrixContinuous fun x ↦ c x • ambientFun u x) : twist χ E ⟶ F :=
  ⟨{ app := fun y ↦ (c y.back • u.val.app y : E.family.obj y ⟶ F.family.obj y)
     naturality := fun y y' a ↦ by
      have ha : (a.hom : G) • y.back = y'.back := a.map_val
      change ((χ a.hom : ℂ) • E.family.map a) ≫ (c y'.back • u.val.app y') =
        (c y.back • u.val.app y) ≫ F.family.map a
      rw [← ha, ← hc a.hom y.back, Linear.comp_smul, Linear.smul_comp, Linear.smul_comp, smul_smul,
        u.val.naturality, mul_comm] }, by
    refine fun l ↦ (h l).congr fun x ↦ congrArg l ?_
    let y := ActionCategory.objEquiv G X x
    change c x • (E.proj.app y ≫ u.val.app y ≫ F.incl.app y) =
      E.proj.app y ≫ (c x • u.val.app y) ≫ F.incl.app y
    rw [Linear.smul_comp, Linear.comp_smul]⟩

theorem onFibre_scaleFrom (χ : G →* ℂˣ) (u : E ⟶ F) (c : X → ℂ)
    (hc : ∀ g x, χ g * c (g • x) = c x) (h : MatrixContinuous fun x ↦ c x • ambientFun u x)
    (x : X) : onFibre (scaleFrom χ u c hc h) x = c x • onFibre u x := rfl

end Fibres

/-! ### The class of a twisted bundle -/

section TensorIso

open MonoidalCategory

/-- The isomorphism `V ≅ V ⊗ L_χ` of vector spaces. -/
def twistVecIso (χ : G →* ℂˣ) (U : FGModuleCat.{0} ℂ) : U ≅ U ⊗ (lineRep χ).V := (ρ_ U).symm

theorem twistVecIso_naturality (χ : G →* ℂˣ) {U U' : FGModuleCat.{0} ℂ} (f : U ⟶ U') :
    f ≫ (twistVecIso χ U').hom = (twistVecIso χ U).hom ≫ (f ⊗ₘ 𝟙 (lineRep χ).V) := by
  rw [tensorHom_id]
  exact (rightUnitor_inv_naturality f)

theorem twistVecIso_action (χ : G →* ℂˣ) {U U' : FGModuleCat.{0} ℂ} (f : U ⟶ U') (g : G) :
    ((χ g : ℂ) • f) ≫ (twistVecIso χ U').hom =
      (twistVecIso χ U).hom ≫ (f ⊗ₘ actionHom (lineRep χ) g) := by
  have h : actionHom (lineRep χ) g = (χ g : ℂ) • 𝟙 (lineRep χ).V := rfl
  rw [h, tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, whiskerLeft_id,
    Category.comp_id, Linear.comp_smul, Linear.smul_comp, twistVecIso_naturality, tensorHom_id]

/-- **`twist χ E ≅ E ⊗ L_χ`.** -/
def twistIso (χ : G →* ℂˣ) (E : ContinuousBundle G X) :
    twist χ E ≅ E ⊗ (ContinuousBundle.trivial G X).obj (lineRep χ) :=
  ContinuousBundle.liftIso
    (NatIso.ofComponents (fun y ↦ twistVecIso χ (E.family.obj y))
      fun a ↦ twistVecIso_action χ (E.family.map a) a.hom)
    (NatIso.ofComponents (fun _ ↦ twistVecIso χ E.ambient.V)
      fun a ↦ twistVecIso_action χ (actionHom E.ambient a.hom) a.hom)
    (MatrixContinuous.const _) (MatrixContinuous.const _)
    (NatTrans.ext (funext fun y ↦ (twistVecIso_naturality χ (E.incl.app y)).symm))

/-- The class of `twist χ E` is `[L_χ] [E]`. -/
theorem of_twist (χ : G →* ℂˣ) (E : ContinuousBundle G X) :
    (SplitK0.of (twist χ E) : ContinuousK G X) = lineClass χ • SplitK0.of E := by
  rw [SplitK0.of_congr (twistIso χ E), ← SplitK0.of_mul_of, mul_comm, Algebra.smul_def, lineClass]
  exact congrArg (· * _) (productBundleK_of G X _).symm

end TensorIso

/-! ### Rescaling of functions -/

/-- A function which is continuous outside the zero set of `f` and bounded by a continuous function
with the same zero set is continuous. -/
theorem continuous_of_norm_le {f : X → ℂ} {F : X → ℂ} {h : X → ℝ}
    (hF : ∀ x, f x ≠ 0 → ContinuousAt F x) (hh : Continuous h) (h0 : ∀ x, f x = 0 → h x = 0)
    (hle : ∀ x, ‖F x‖ ≤ h x) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  by_cases hx : f x = 0
  · have h1 : F x = 0 := norm_le_zero_iff.1 ((hle x).trans (h0 x hx).le)
    rw [ContinuousAt, h1]
    refine squeeze_zero_norm hle ?_
    have := hh.continuousAt (x := x)
    rwa [ContinuousAt, h0 x hx] at this
  · exact hF x hx

/-- Let `f : X → L_χ` be a `G`-map and let `m` be a continuous function with values in a
finite-dimensional space which vanishes at the zeros of `f`. Then there is a `G`-map `f' : X → L_χ`
with the same zeros as `f` such that `m / f'` is continuous. -/
theorem exists_rescaling [Finite G] [ContinuousConstSMul G X] {χ : G →* ℂˣ} {f : X → ℂ}
    (hf : Continuous f) (hχ : ∀ g x, f (g • x) = χ g * f x) {H : Type*} [AddCommGroup H]
    [Module ℂ H] [Module.Finite ℂ H] {m : X → H} (hm : MatrixContinuous m)
    (h0 : ∀ x, f x = 0 → m x = 0) :
    ∃ f' : X → ℂ, Continuous f' ∧ (∀ g x, f' (g • x) = χ g * f' x) ∧
      (∀ x, f' x = 0 ↔ f x = 0) ∧ MatrixContinuous fun x ↦ (f' x)⁻¹ • m x := by
  have := Fintype.ofFinite G
  let b := Module.finBasis ℂ H
  have hχ1 (g : G) : ‖(χ g : ℂ)‖ = 1 := by
    have h1 : (χ g : ℂ) ^ Fintype.card G = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one, Units.val_one]
    exact Complex.norm_eq_one_of_pow_eq_one h1 Fintype.card_ne_zero
  let δ : X → ℝ := fun x ↦ ∑ g : G, ∑ i, ‖b.repr (m (g • x)) i‖
  have hδ : Continuous δ := continuous_finsetSum _ fun g _ ↦ continuous_finsetSum _ fun i _ ↦
    (((MatrixContinuous.coordinates b).1 hm i).comp (continuous_const_smul g)).norm
  have hδ0 (x : X) : 0 ≤ δ x := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    norm_nonneg _
  have hδG (g : G) (x : X) : δ (g • x) = δ x :=
    Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h ↦ by rw [smul_smul]; rfl
  have hδz (x : X) (hx : f x = 0) : δ x = 0 := Finset.sum_eq_zero fun g _ ↦
    Finset.sum_eq_zero fun i _ ↦ by rw [h0 (g • x) (by rw [hχ, hx, mul_zero])]; simp
  have hδm (x : X) (i) : ‖b.repr (m x) i‖ ≤ δ x := by
    refine le_trans ?_ (Finset.single_le_sum (fun g _ ↦ Finset.sum_nonneg fun i _ ↦
      norm_nonneg (b.repr (m (g • x)) i)) (Finset.mem_univ (1 : G)))
    rw [one_smul]
    exact Finset.single_le_sum (fun i _ ↦ norm_nonneg (b.repr (m x) i)) (Finset.mem_univ i)
  let r : X → ℝ := fun x ↦ √(δ x + ‖f x‖ ^ 2)
  have hr : Continuous r := (hδ.add (hf.norm.pow 2)).sqrt
  have hr0 (x : X) (hx : f x ≠ 0) : r x ≠ 0 := by
    refine (Real.sqrt_pos.2 ?_).ne'
    have := norm_pos_iff.2 hx
    have := hδ0 x
    positivity
  let f' : X → ℂ := fun x ↦ f x / ‖f x‖ * r x
  have hz (x : X) : f' x = 0 ↔ f x = 0 := by
    refine ⟨fun h ↦ by_contra fun hx ↦ ?_, fun h ↦ by simp [f', h]⟩
    have h1 : (‖f x‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hx).ne'
    exact mul_ne_zero (div_ne_zero hx h1) (by exact_mod_cast hr0 x hx) h
  have hn (x : X) (hx : f x ≠ 0) : ‖f' x‖ = r x := by
    have h1 := (norm_pos_iff.2 hx).ne'
    rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, norm_norm, div_self h1, one_mul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hc (x : X) (hx : f x ≠ 0) : ContinuousAt f' x := by
    refine (hf.continuousAt.div (Complex.continuous_ofReal.comp hf.norm).continuousAt ?_).mul
      (Complex.continuous_ofReal.comp hr).continuousAt
    exact Complex.ofReal_ne_zero.2 (norm_pos_iff.2 hx).ne'
  refine ⟨f', ?_, fun g x ↦ ?_, hz, (MatrixContinuous.coordinates b).2 fun i ↦ ?_⟩
  · refine continuous_of_norm_le hc hr (fun x hx ↦ ?_) fun x ↦ ?_
    · simp [r, hx, hδz x hx]
    · by_cases hx : f x = 0
      · rw [(hz x).2 hx, norm_zero]
        exact Real.sqrt_nonneg _
      · exact (hn x hx).le
  · simp only [f', r, hχ, norm_mul, hχ1, one_mul, hδG]
    ring
  · refine continuous_of_norm_le (f := f) (h := fun x ↦ √(δ x)) (fun x hx ↦ ?_) hδ.sqrt
      (fun x hx ↦ by simp [hδz x hx]) fun x ↦ ?_
    · simp only [map_smul, Finsupp.smul_apply]
      exact ((hc x hx).inv₀ fun h ↦ hx ((hz x).1 h)).smul
        ((MatrixContinuous.coordinates b).1 hm i).continuousAt
    · simp only [map_smul, Finsupp.smul_apply, norm_smul, norm_inv]
      by_cases hx : f x = 0
      · rw [h0 x hx]
        simp
      · rw [hn x hx, inv_mul_le_iff₀ ((Real.sqrt_nonneg _).lt_of_ne' (hr0 x hx))]
        refine (hδm x i).trans ?_
        conv_lhs => rw [← Real.mul_self_sqrt (hδ0 x)]
        refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
        exact le_add_of_nonneg_right (sq_nonneg _)

end TopComb.BurnsideRing
