module

public import TopComb.GroupTheory.ExteriorPolynomial
public import TopComb.KTheory.EquivariantPairs.FixedPointTransfer
public import TopComb.KTheory.EquivariantPeriodicity.OperatorKernels

/-!
# Bundles given by idempotents, and characters at fixed points

Let `V` be a representation of `G` and let `f` be a continuous equivariant function on the `G`-space
`X` whose values are idempotent endomorphisms of `V`. The images of the idempotents `f(x)` form a
`G`-bundle `TopComb.BurnsideRing.idemBundle` with the ambient representation `V`.

If the element `g` fixes the point `x`, then the trace of `g` on the fibres over `x` defines a ring
homomorphism `TopComb.BurnsideRing.fixedCharacter` from `K_G(X)` to the complex numbers. The value
on the class of a bundle is the trace of the composite of its idempotent and of `g`
(`TopComb.BurnsideRing.fixedCharacter_of`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Topology
open scoped Classical MonoidalCategory

namespace TopComb.BurnsideRing

open ContinuousBundle ExteriorCharacters

universe u v w

variable {G : Type u} [Group G] {X : Type v} [TopologicalSpace X] [MulAction G X]

/-! ### The bundle of an idempotent function -/

section Idempotent

variable {V : FDRep ℂ G} (f : X → (V.V ⟶ V.V))
  (hf : ∀ g x, actionHom V g ≫ f (g • x) = f x ≫ actionHom V g) (hc : MatrixContinuous f)
  (hi : ∀ x, f x ≫ f x = f x)

/-- The bundle of the images of a continuous equivariant function with values in the idempotent
endomorphisms of a representation. -/
def idemBundle : ContinuousBundle G X :=
  have h : homOfFun f hf ≫ homOfFun f hf = homOfFun f hf := NatTrans.ext (funext fun y ↦ hi y.back)
  have e := IsIdempotentComplete.idempotents_split _ _ h
  { family := e.choose
    ambient := V
    incl := e.choose_spec.choose
    proj := e.choose_spec.choose_spec.choose
    retract := e.choose_spec.choose_spec.choose_spec.1
    regular := by
      rw [e.choose_spec.choose_spec.choose_spec.2]
      exact regular_homOfFun hf hc }

theorem idemFun_idemBundle (x : X) : idemFun (idemBundle f hf hc hi) x = f x := by
  have h : homOfFun f hf ≫ homOfFun f hf = homOfFun f hf := NatTrans.ext (funext fun y ↦ hi y.back)
  have e := (IsIdempotentComplete.idempotents_split _ _ h).choose_spec.choose_spec.choose_spec.2
  let y := ActionCategory.objEquiv G X x
  have h1 (E : ContinuousBundle G X) : idemFun E x = (E.proj ≫ E.incl).app y := by
    change E.proj.app y ≫ 𝟙 _ ≫ E.incl.app y = _
    rw [Category.id_comp]
    rfl
  rw [h1]
  exact congrArg (fun m ↦ NatTrans.app m y) e

/-- Two bundles are isomorphic if there are equivariant continuous functions with values in the
linear maps of the ambient representations whose composites are the idempotents of the bundles. -/
theorem nonempty_iso_of_ambientFun {E F : ContinuousBundle G X}
    (a : X → (E.ambient.V ⟶ F.ambient.V)) (b : X → (F.ambient.V ⟶ E.ambient.V))
    (ha : ∀ g x, actionHom E.ambient g ≫ a (g • x) = a x ≫ actionHom F.ambient g)
    (hb : ∀ g x, actionHom F.ambient g ≫ b (g • x) = b x ≫ actionHom E.ambient g)
    (hac : MatrixContinuous a) (hbc : MatrixContinuous b)
    (hab : ∀ x, a x ≫ b x = idemFun E x) (hba : ∀ x, b x ≫ a x = idemFun F x) :
    Nonempty (E ≅ F) := by
  have key {E F : ContinuousBundle G X} (a : X → (E.ambient.V ⟶ F.ambient.V))
      (b : X → (F.ambient.V ⟶ E.ambient.V))
      (ha : ∀ g x, actionHom E.ambient g ≫ a (g • x) = a x ≫ actionHom F.ambient g)
      (hac : MatrixContinuous a) (hab : ∀ x, a x ≫ b x = idemFun E x)
      (hba : ∀ x, b x ≫ a x = idemFun F x) :
      ∃ u : E ⟶ F, ∀ x, ambientFun u x = idemFun E x ≫ a x := by
    have h1 (x : X) : idemFun E x ≫ a x = a x ≫ idemFun F x := by
      rw [← hab, ← hba, Category.assoc]
    refine ⟨homOfAmbientFun (fun x ↦ idemFun E x ≫ a x) (fun g x ↦ ?_)
      ((matrixContinuous_idemFun E).comp hac), fun x ↦ ambientFun_homOfAmbientFun _ _ _
        (fun x ↦ ?_) (fun x ↦ ?_) x⟩
    · rw [← Category.assoc, show actionHom E.ambient g ≫ idemFun E (g • x) = _ from
        ambientFun_naturality (𝟙 E) g x, Category.assoc, ha, Category.assoc]
      rfl
    · rw [← Category.assoc, idemFun_idem]
    · rw [h1, Category.assoc, idemFun_idem]
  obtain ⟨u, hu⟩ := key a b ha hac hab hba
  obtain ⟨w, hw⟩ := key b a hb hbc hba hab
  have h1 (x : X) : idemFun E x ≫ a x = a x ≫ idemFun F x := by
    rw [← hab, ← hba, Category.assoc]
  have h2 (x : X) : idemFun F x ≫ b x = b x ≫ idemFun E x := by
    rw [← hab, ← hba, Category.assoc]
  refine ⟨⟨u, w, ambientFun_injective fun x ↦ ?_, ambientFun_injective fun x ↦ ?_⟩⟩
  · rw [ambientFun_comp_apply, hu, hw, h2, h1, Category.assoc, ← Category.assoc (idemFun F x), h2,
      Category.assoc, idemFun_idem, ← Category.assoc, hab, idemFun_idem]
    rfl
  · rw [ambientFun_comp_apply, hu, hw, h1, h2, Category.assoc, ← Category.assoc (idemFun E x), h1,
      Category.assoc, idemFun_idem, ← Category.assoc, hba, idemFun_idem]
    rfl

/-- The class of a bundle whose idempotent is the sum of two orthogonal idempotents. -/
theorem of_idemBundle_add {f₁ f₂ : X → (V.V ⟶ V.V)}
    (hf₁ : ∀ g x, actionHom V g ≫ f₁ (g • x) = f₁ x ≫ actionHom V g) (hc₁ : MatrixContinuous f₁)
    (hi₁ : ∀ x, f₁ x ≫ f₁ x = f₁ x)
    (hf₂ : ∀ g x, actionHom V g ≫ f₂ (g • x) = f₂ x ≫ actionHom V g) (hc₂ : MatrixContinuous f₂)
    (hi₂ : ∀ x, f₂ x ≫ f₂ x = f₂ x) (h₁₂ : ∀ x, f₁ x ≫ f₂ x = 0) (h₂₁ : ∀ x, f₂ x ≫ f₁ x = 0)
    (h : ∀ x, f x = f₁ x + f₂ x) :
    (SplitK0.of (idemBundle f hf hc hi) : ContinuousK G X) =
      SplitK0.of (idemBundle f₁ hf₁ hc₁ hi₁) + SplitK0.of (idemBundle f₂ hf₂ hc₂ hi₂) := by
  let T := (trivial G X).obj V
  have hT (x : X) : idemFun T x = 𝟙 V.V := by
    change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = _
    rw [Category.id_comp, Category.id_comp]
    rfl
  -- the inclusion and the projection for the image of an idempotent
  have key (k : X → (V.V ⟶ V.V)) (hk : ∀ g x, actionHom V g ≫ k (g • x) = k x ≫ actionHom V g)
      (hkc : MatrixContinuous k) (hki : ∀ x, k x ≫ k x = k x) :
      ∃ (i : idemBundle k hk hkc hki ⟶ T) (p : T ⟶ idemBundle k hk hkc hki),
        i ≫ p = 𝟙 _ ∧ ∀ x, ambientFun (p ≫ i) x = k x := by
    have hki' (x : X) : idemFun (idemBundle k hk hkc hki) x = k x :=
      idemFun_idemBundle k hk hkc hki x
    let i : idemBundle k hk hkc hki ⟶ T := homOfAmbientFun k hk hkc
    let p : T ⟶ idemBundle k hk hkc hki := homOfAmbientFun k hk hkc
    have h1 (x : X) : ambientFun i x = k x := ambientFun_homOfAmbientFun _ _ _
      (fun x ↦ (congrArg (· ≫ _) (hki' x)).trans (hki x))
      (fun x ↦ (congrArg (_ ≫ ·) (hT x)).trans (Category.comp_id _)) x
    have h2 (x : X) : ambientFun p x = k x := ambientFun_homOfAmbientFun _ _ _
      (fun x ↦ (congrArg (· ≫ _) (hT x)).trans (Category.id_comp _))
      (fun x ↦ (congrArg (_ ≫ ·) (hki' x)).trans (hki x)) x
    refine ⟨i, p, ambientFun_injective fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [ambientFun_comp_apply, h1, h2]
      exact (hki x).trans (hki' x).symm
    · rw [ambientFun_comp_apply, h1, h2]
      exact hki x
  obtain ⟨i, p, h1, h2⟩ := key f hf hc hi
  obtain ⟨i₁, p₁, h3, h4⟩ := key f₁ hf₁ hc₁ hi₁
  obtain ⟨i₂, p₂, h5, h6⟩ := key f₂ hf₂ hc₂ hi₂
  let P : Bool → ContinuousBundle G X :=
    fun b ↦ bif b then idemBundle f₁ hf₁ hc₁ hi₁ else idemBundle f₂ hf₂ hc₂ hi₂
  have h7 := SplitK0.of_eq_sum_of_split (J := Bool) (P := P) h1 rfl
    (c := fun b ↦ match b with | true => p₁ ≫ i₁ | false => p₂ ≫ i₂)
    (i' := fun b ↦ match b with | true => i₁ | false => i₂)
    (p' := fun b ↦ match b with | true => p₁ | false => p₂)
    (fun b ↦ by cases b; exacts [h5, h3]) (fun b ↦ by cases b <;> rfl) (fun b c hbc ↦ ?_)
    ?_
  · rw [Fintype.sum_bool] at h7
    exact h7
  · cases b <;> cases c
    · exact absurd rfl hbc
    · exact ambientFun_injective fun x ↦ by
        rw [ambientFun_comp_apply, h4, h6, ambientFun_zero_apply]
        exact h₂₁ x
    · exact ambientFun_injective fun x ↦ by
        rw [ambientFun_comp_apply, h4, h6, ambientFun_zero_apply]
        exact h₁₂ x
    · exact absurd rfl hbc
  · rw [Fintype.sum_bool]
    exact ambientFun_injective fun x ↦ by
      rw [ambientFun_add_apply, h2, h4, h6, h]
      rfl

end Idempotent

/-! ### Bundles given by idempotent operators -/

section Operators

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  (ρ : Representation ℂ G V) (e : X → V →L[ℂ] V) (hc : Continuous e)
  (hi : ∀ x v, e x (e x v) = e x v) (hg : ∀ g x v, e (g • x) (ρ g v) = ρ g (e x v))

/-- The bundle of the images of a continuous equivariant function with values in the idempotent
operators on a representation. -/
def opBundle : ContinuousBundle G X :=
  idemBundle (V := FDRep.of ρ) (fun x ↦ ofOp (e x))
    (fun g x ↦ FGModuleCat.hom_ext (LinearMap.ext fun v ↦ hg g x v)) (matrixContinuous_ofOp hc)
    fun x ↦ FGModuleCat.hom_ext (LinearMap.ext fun v ↦ hi x v)

theorem idemFun_opBundle (x : X) : idemFun (opBundle ρ e hc hi hg) x = ofOp (e x) :=
  idemFun_idemBundle (V := FDRep.of ρ) (fun x ↦ ofOp (e x)) _ _ _ x

end Operators

/-! ### Characters at fixed points -/

section Character

/-- The trace of an endomorphism in the category of finite-dimensional vector spaces. -/
def homTrace {A : FGModuleCat.{0} ℂ} (f : A ⟶ A) : ℂ := LinearMap.trace ℂ A f.hom.hom

theorem homTrace_comp_comm {A B : FGModuleCat.{0} ℂ} (f : A ⟶ B) (h : B ⟶ A) :
    homTrace (f ≫ h) = homTrace (h ≫ f) :=
  LinearMap.trace_comp_comm' _ _

theorem homTrace_of_retract {A B : FGModuleCat.{0} ℂ} {a : B ⟶ B} {r : A ⟶ A} {i : B ⟶ A}
    {p : A ⟶ B} (h : a ≫ i = i ≫ r) (h' : i ≫ p = 𝟙 B) :
    homTrace a = homTrace ((p ≫ i) ≫ r) := by
  rw [Category.assoc, homTrace_comp_comm, ← h, Category.assoc, h', Category.comp_id]

variable (g : G) (x : X) (hx : g • x = x)

/-- **The character at a fixed point.** If `g` fixes `x`, then the trace of `g` on the fibre over
`x` is a ring homomorphism on `K_G(X)`. -/
def fixedCharacter : ContinuousK G X →+* ℂ :=
  (atElement ℂ (⟨g, hx⟩ : MulAction.stabilizer G x)).comp
    ((fibreK ℂ G x).comp (forgetContinuousK G X))

theorem fixedCharacter_of (E : ContinuousBundle G X) :
    fixedCharacter g x hx (SplitK0.of E) = homTrace (idemFun E x ≫ actionHom E.ambient g) := by
  have h : fixedCharacter g x hx (SplitK0.of E) =
      atElement ℂ (⟨g, hx⟩ : MulAction.stabilizer G x)
        (fibreK ℂ G x (forgetContinuousK G X (SplitK0.of E))) := rfl
  rw [h, forgetContinuousK_of, fibreK_bundleClass, atElement_of]
  let y := ActionCategory.objEquiv G X x
  let a : y ⟶ y := Functor.Elements.homMk g hx
  change homTrace (E.family.map a) = _
  have h1 : E.family.map a ≫ E.incl.app y = E.incl.app y ≫ actionHom E.ambient g :=
    E.incl.naturality a
  have h2 : E.incl.app y ≫ E.proj.app y = 𝟙 _ := congrArg (fun m ↦ NatTrans.app m y) E.retract
  have h3 : idemFun E x = E.proj.app y ≫ E.incl.app y := by
    change E.proj.app y ≫ 𝟙 _ ≫ E.incl.app y = _
    rw [Category.id_comp]
  rw [h3]
  exact homTrace_of_retract h1 h2

theorem fixedCharacter_opBundle {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (e : X → V →L[ℂ] V) (hc : Continuous e)
    (hi : ∀ x v, e x (e x v) = e x v) (hg : ∀ g x v, e (g • x) (ρ g v) = ρ g (e x v)) :
    fixedCharacter g x hx (SplitK0.of (opBundle ρ e hc hi hg)) =
      LinearMap.trace ℂ V (ρ g ∘ₗ (e x).toLinearMap) := by
  rw [fixedCharacter_of]
  exact congrArg (fun m : FGModuleCat.of ℂ V ⟶ FGModuleCat.of ℂ V ↦
    homTrace (m ≫ FGModuleCat.ofHom (ρ g))) (idemFun_opBundle ρ e hc hi hg x)

theorem fixedCharacter_productBundleK (r : repRing ℂ G) :
    fixedCharacter g x hx (productBundleK G X r) = atElement ℂ g r := by
  induction r using SplitK0.induction_on with
  | zero => simp only [map_zero]
  | of V =>
    rw [productBundleK_of, fixedCharacter_of, atElement_of]
    have h : idemFun ((trivial G X).obj V) x = 𝟙 V.V := by
      change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = _
      rw [Category.id_comp, Category.id_comp]
      rfl
    rw [h]
    exact congrArg homTrace (Category.id_comp (actionHom V g))
  | add a b ha hb => simp only [map_add, ha, hb]
  | neg a ha => simp only [map_neg, ha]

theorem fixedCharacter_smul (r : repRing ℂ G) (a : ContinuousK G X) :
    fixedCharacter g x hx (r • a) = atElement ℂ g r * fixedCharacter g x hx a := by
  rw [Algebra.smul_def, map_mul]
  exact congrArg (· * _) (fixedCharacter_productBundleK g x hx r)

variable {Y : Type w} [TopologicalSpace Y] [MulAction G Y]

theorem fixedCharacter_pull (f : X →[G] Y) (hf : Continuous f) (a : ContinuousK G Y) :
    fixedCharacter g x hx (pullContinuousK f hf a) =
      fixedCharacter g (f x) (by rw [← map_smul, hx]) a := by
  induction a using SplitK0.induction_on with
  | zero => simp only [map_zero]
  | of E =>
    rw [pullContinuousK_of, fixedCharacter_of, fixedCharacter_of]
    rfl
  | add a b ha hb => simp only [map_add, ha, hb]
  | neg a ha => simp only [map_neg, ha]

end Character

end TopComb.BurnsideRing
