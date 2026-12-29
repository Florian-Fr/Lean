module

public import SymRestr.GenericForms
public import SymRestr.Lib.GenericZeros
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Nondegenerate zero subspaces of real forms and their signs

Let `f₁, …, fₘ` be real forms of degrees `d₁, …, dₘ` on a Euclidean space `E`, and let `V ⊆ E` be a
subspace on which all of them vanish. The forms define a section of the bundle `⨁ Sym^{dᵢ} γ*` over
the Grassmannian, whose value at `V` is the tuple of the restrictions `fᵢ|_V`. The tangent space of
the Grassmannian at `V` is `Hom(V, V^⊥)`, and at a zero `V` the derivative of the section is the
linear map

`Hom(V, V^⊥) → ⨁ Sym^{dᵢ} V*`, `h ↦ (y ↦ Dfᵢ(y)(h y))ᵢ`.

* `SymRestr.realZeroSubspaces k f`: the `k`-dimensional subspaces on which all `fᵢ` vanish;
* `SymRestr.normalDeriv f X Y`: the map `h ↦ (y ↦ Dfᵢ(X y)(Y (h y)))ᵢ` on `Hom(U, W)`, for linear
  maps `X : U → E` and `Y : W → E`;
* `SymRestr.isNondegenerateOn_iff_bijective_subtype`: the zero `V` is nondegenerate in the sense of
  `SymRestr.IsNondegenerateOn` if and only if the derivative of the section at `V` is bijective;
* `SymRestr.frameSign Φ f X Y`: the sign of the determinant of `Φ ∘ normalDeriv f X Y`, for a fixed
  isomorphism `Φ` of the coordinate spaces `⨁ Sym^{dᵢ} U*` and `Hom(U, W)`;
* `SymRestr.subspaceSign Φ f V`: the local sign of a zero `V`. It is `frameSign Φ f X Y` for a
  linear isometry `X` of `U` onto `V` and a linear isometry `Y` of `W` onto `V^⊥`. If the dimension
  of `V` is even and the bundle and the tangent bundle have the same first Stiefel–Whitney class,
  this does not depend on `X` and `Y`; this is proved in `SymRestr/RealSubspaces/FrameSign.lean`.
-/

@[expose] public section

noncomputable section

open Set Topology Module

namespace SymRestr

variable {U W U' W' E : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup U'] [InnerProductSpace ℝ U']
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Form

variable {d : ℕ}

theorem fderiv_apply_mem (Q : Form E d) (A B : U →L[ℝ] E) :
    ∃ P : Form U d, ∀ y, P y = fderiv ℝ (fun x => Q x) (A y) (B y) := by
  classical
  obtain ⟨M, hM⟩ := mem_formSpace_iff.1 Q.2
  refine ⟨∑ i, ⟨diagonal U d (M.compContinuousLinearMap (Function.update (fun _ => A) i B)),
    _, rfl⟩, fun y => ?_⟩
  have h1 : HasFDerivAt (fun x => Q x) ((M.linearDeriv fun _ => A y) ∘L
      ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ E) (A y) := by
    rw [show (fun x => Q x) = fun x => M fun _ => x from funext hM]
    exact (M.hasFDerivAt fun _ => A y).comp (A y)
      (ContinuousLinearMap.pi fun _ : Fin d => ContinuousLinearMap.id ℝ E).hasFDerivAt
  rw [h1.fderiv]
  have h2 (P : Fin d → Form U d) : (∑ i, P i) y = ∑ i, P i y :=
    map_sum ({ toFun := fun Q => Q y, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
      Form U d →ₗ[ℝ] ℝ) _ _
  rw [h2]
  simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.linearDeriv_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change M (fun j => Function.update (fun _ => A) i B j y) = _
  congr 1
  funext j
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [h]

/-- The form `y ↦ DQ(A y)(B y)`, which is linear in `B`. It is the derivative of `B ↦ Q ∘ B` at `A`
in the direction `B`. -/
def polar (Q : Form E d) (A : U →L[ℝ] E) : (U →L[ℝ] E) →ₗ[ℝ] Form U d where
  toFun B := (fderiv_apply_mem Q A B).choose
  map_add' B C := ext fun y => by
    rw [add_apply, (fderiv_apply_mem Q A _).choose_spec, (fderiv_apply_mem Q A _).choose_spec,
      (fderiv_apply_mem Q A _).choose_spec]
    exact map_add _ _ _
  map_smul' c B := ext fun y => by
    rw [smul_apply, (fderiv_apply_mem Q A _).choose_spec, (fderiv_apply_mem Q A _).choose_spec]
    exact map_smul _ _ _

@[simp] theorem polar_apply (Q : Form E d) (A B : U →L[ℝ] E) (y : U) :
    polar Q A B y = fderiv ℝ (fun x => Q x) (A y) (B y) :=
  (fderiv_apply_mem Q A B).choose_spec y

/-- If `Q ∘ A = 0`, then the derivative of `B ↦ Q ∘ B` at `A` vanishes in the directions `A ∘ C`. -/
theorem polar_comp_self {Q : Form E d} {A : U →L[ℝ] E} (h : Q.comp A = 0) (C : U →L[ℝ] U) :
    polar Q A (A ∘L C) = 0 := by
  refine ext fun y => ?_
  rw [polar_apply]
  have h1 : HasDerivAt (fun t : ℝ => A y + t • A (C y)) (A (C y)) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const (A (C y))).const_add (A y)
    rwa [one_smul] at h
  have h2 : HasDerivAt (fun t : ℝ => Q (A y + t • A (C y)))
      (fderiv ℝ (fun x => Q x) (A y) (A (C y))) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using (Q.differentiable (A y)).hasFDerivAt) h1
  refine h2.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
    (.of_forall fun t => ?_))
  have h3 := congrArg (fun R : Form U d => R (y + t • C y)) h
  simpa using h3

end Form

variable {m : ℕ} {d : Fin m → ℕ}

/-- The `k`-dimensional subspaces of `E` on which all forms `f₁, …, fₘ` vanish. -/
def realZeroSubspaces (k : ℕ) (f : ∀ i, Form E (d i)) : Set (Submodule ℝ E) :=
  {V | finrank ℝ V = k ∧ ∀ i, ∀ y ∈ V, f i y = 0}

/-- The linear map `h ↦ (y ↦ Dfᵢ(X y)(Y (h y)))ᵢ` from `Hom(U, W)` to the tuples of forms of degrees
`d₁, …, dₘ` on `U`, for linear maps `X : U → E` and `Y : W → E`. -/
def normalDeriv (f : ∀ i, Form E (d i)) (X : U →L[ℝ] E) (Y : W →L[ℝ] E) :
    (U →L[ℝ] W) →ₗ[ℝ] ∀ i, Form U (d i) where
  toFun h i := (f i).polar X (Y ∘L h)
  map_add' g h := funext fun i => by rw [ContinuousLinearMap.comp_add, map_add]; rfl
  map_smul' c h := funext fun i => by rw [ContinuousLinearMap.comp_smul, map_smul]; rfl

@[simp] theorem normalDeriv_apply (f : ∀ i, Form E (d i)) (X : U →L[ℝ] E) (Y : W →L[ℝ] E)
    (h : U →L[ℝ] W) (i : Fin m) (y : U) :
    normalDeriv f X Y h i y = fderiv ℝ (fun x => f i x) (X y) (Y (h y)) :=
  Form.polar_apply _ _ _ _

/-- The map `y ↦ (f₁(y), …, fₘ(y))`. -/
def formMap (f : ∀ i, Form E (d i)) (y : E) : Fin m → ℝ := fun i => f i y

theorem formMap_eq_zero_iff {f : ∀ i, Form E (d i)} {y : E} :
    formMap f y = 0 ↔ ∀ i, f i y = 0 := funext_iff

theorem mem_realZeroSubspaces_iff {k : ℕ} {f : ∀ i, Form E (d i)} {V : Submodule ℝ E} :
    V ∈ realZeroSubspaces k f ↔ finrank ℝ V = k ∧ ∀ y ∈ V, formMap f y = 0 := by
  simp only [realZeroSubspaces, mem_ofPred_eq, formMap_eq_zero_iff]
  exact and_congr_right fun _ => ⟨fun h y hy i => h i y hy, fun h i y hy => h y hy i⟩

theorem fderiv_formMap (f : ∀ i, Form E (d i)) (y v : E) (i : Fin m) :
    fderiv ℝ (formMap f) y v i = fderiv ℝ (fun x => f i x) y v := by
  have h : HasFDerivAt (formMap f)
      (ContinuousLinearMap.pi fun i => fderiv ℝ (fun x => f i x) y) y :=
    hasFDerivAt_pi.2 fun i => ((f i).differentiable y).hasFDerivAt
  rw [h.fderiv]
  rfl

/-- The sign of the determinant of `h ↦ (y ↦ Dfᵢ(X y)(Y (h y)))ᵢ`, a linear map from `Hom(U, W)` to
the tuples of forms on `U`. The determinant is computed with a fixed isomorphism `Φ` of these
spaces. -/
def frameSign (Φ : (∀ i, Form U (d i)) ≃ₗ[ℝ] (U →L[ℝ] W)) (f : ∀ i, Form E (d i)) (X : U →L[ℝ] E)
    (Y : W →L[ℝ] E) : ℤ :=
  SignType.sign ((Φ : (∀ i, Form U (d i)) →ₗ[ℝ] (U →L[ℝ] W)) ∘ₗ normalDeriv f X Y).det

/-- The linear isometries `X : U → E` and `Y : W → E` have the images `V` and `V^⊥`. So they give an
orthonormal frame of `E` whose first vectors span `V`. -/
def IsAdaptedFrame (V : Submodule ℝ E) (X : U →ₗᵢ[ℝ] E) (Y : W →ₗᵢ[ℝ] E) : Prop :=
  LinearMap.range X.toLinearMap = V ∧ LinearMap.range Y.toLinearMap = Vᗮ

open Classical in
/-- **The local sign** of a nondegenerate zero `V` of the section of `⨁ Sym^{dᵢ} γ*` defined by the
forms `fᵢ`. The derivative `Hom(V, V^⊥) → ⨁ Sym^{dᵢ} V*`, `h ↦ (y ↦ Dfᵢ(y)(h y))ᵢ`, is written in
the coordinates given by an orthonormal frame of `E` whose first vectors span `V`, that is, by
isometries `X : U ≃ V` and `Y : W ≃ V^⊥`. The sign of its determinant is taken with respect to a
fixed isomorphism `Φ` of the coordinate spaces `⨁ Sym^{dᵢ} U*` and `Hom(U, W)`; another choice of
`Φ` changes all signs by the same factor. For the dimensions in Theorem D the sign does not depend
on the frame, see `SymRestr.subspaceSign_eq_frameSign`. -/
def subspaceSign (Φ : (∀ i, Form U (d i)) ≃ₗ[ℝ] (U →L[ℝ] W)) (f : ∀ i, Form E (d i))
    (V : Submodule ℝ E) : ℤ :=
  if h : ∃ p : (U →ₗᵢ[ℝ] E) × (W →ₗᵢ[ℝ] E), IsAdaptedFrame V p.1 p.2 then
    frameSign Φ f h.choose.1.toContinuousLinearMap h.choose.2.toContinuousLinearMap else 0

/-! ### Frames -/

/-- A subspace of the dimension of `U` is the image of a linear isometry of `U`. -/
theorem exists_isometry_range_eq [FiniteDimensional ℝ E] [FiniteDimensional ℝ U]
    (V : Submodule ℝ E) (h : finrank ℝ V = finrank ℝ U) :
    ∃ X : U →ₗᵢ[ℝ] E, LinearMap.range X.toLinearMap = V := by
  let e : U ≃ₗᵢ[ℝ] V := (stdOrthonormalBasis ℝ U).equiv (stdOrthonormalBasis ℝ V)
    (finCongr h.symm)
  refine ⟨V.subtypeₗᵢ.comp e.toLinearIsometry, ?_⟩
  ext y
  exact ⟨fun ⟨x, hx⟩ => hx ▸ (e x).2, fun hy => ⟨e.symm ⟨y, hy⟩, by
    change ((e (e.symm ⟨y, hy⟩) : V) : E) = y
    rw [e.apply_symm_apply]⟩⟩

theorem exists_isAdaptedFrame [FiniteDimensional ℝ E] [FiniteDimensional ℝ U]
    [FiniteDimensional ℝ W] {V : Submodule ℝ E} (hU : finrank ℝ V = finrank ℝ U)
    (hE : finrank ℝ E = finrank ℝ U + finrank ℝ W) :
    ∃ (X : U →ₗᵢ[ℝ] E) (Y : W →ₗᵢ[ℝ] E), IsAdaptedFrame V X Y := by
  have h1 := V.finrank_add_finrank_orthogonal
  obtain ⟨X, hX⟩ := exists_isometry_range_eq (U := U) V hU
  obtain ⟨Y, hY⟩ := exists_isometry_range_eq (U := W) Vᗮ (by omega)
  exact ⟨X, Y, hX, hY⟩

theorem finrank_range_isometry (X : U →ₗᵢ[ℝ] E) :
    finrank ℝ (LinearMap.range X.toLinearMap) = finrank ℝ U :=
  LinearMap.finrank_range_of_inj X.injective

/-- Two linear isometries with the same image differ by an isometry of the source. -/
theorem exists_isometryEquiv_of_range_eq {X : U →ₗᵢ[ℝ] E} {X' : U' →ₗᵢ[ℝ] E}
    (h : LinearMap.range X'.toLinearMap = LinearMap.range X.toLinearMap) :
    ∃ a : U' ≃ₗᵢ[ℝ] U, X' = X.comp a.toLinearIsometry := by
  have hr (y : U') : X' y ∈ LinearMap.range X.toLinearMap := h ▸ ⟨y, rfl⟩
  refine ⟨X'.equivRange.trans ((LinearIsometryEquiv.ofEq _ _ h).trans X.equivRange.symm), ?_⟩
  refine LinearIsometry.ext fun y => ?_
  have h1 := X.equivRange.apply_symm_apply ⟨X' y, hr y⟩
  exact (congrArg Subtype.val h1).symm

theorem comp_eq_zero_iff {f : ∀ i, Form E (d i)} {X : U →ₗᵢ[ℝ] E} :
    (∀ i, (f i).comp X.toContinuousLinearMap = 0) ↔
      LinearMap.range X.toLinearMap ∈ realZeroSubspaces (finrank ℝ U) f := by
  constructor
  · refine fun h => ⟨finrank_range_isometry X, ?_⟩
    rintro i _ ⟨y, rfl⟩
    exact congrArg (fun Q : Form U (d i) => Q y) (h i)
  · exact fun h i => Form.ext fun y => h.2 i _ ⟨y, rfl⟩

/-! ### Changes of the frame -/

/-- The composition `(Qᵢ)ᵢ ↦ (Qᵢ ∘ a)ᵢ` with an isometry, on tuples of forms. -/
def pullback (d : Fin m → ℕ) (a : U' ≃ₗᵢ[ℝ] U) :
    (∀ i, Form U (d i)) ≃ₗ[ℝ] ∀ i, Form U' (d i) where
  toFun Q i := (Q i).comp a.toLinearIsometry.toContinuousLinearMap
  invFun Q i := (Q i).comp a.symm.toLinearIsometry.toContinuousLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv Q := funext fun i => Form.ext fun y => congrArg (Q i) (a.apply_symm_apply y)
  right_inv Q := funext fun i => Form.ext fun y => congrArg (Q i) (a.symm_apply_apply y)

@[simp] theorem pullback_apply (a : U' ≃ₗᵢ[ℝ] U) (Q : ∀ i, Form U (d i)) (i : Fin m) (y : U') :
    pullback d a Q i y = Q i (a y) := rfl

/-- The conjugation `h ↦ b ∘ h ∘ a⁻¹` of `Hom(U', W')`. -/
def homConj (a : U' ≃ₗᵢ[ℝ] U) (b : W' ≃ₗᵢ[ℝ] W) : (U' →L[ℝ] W') ≃ₗ[ℝ] (U →L[ℝ] W) where
  toFun h := b.toLinearIsometry.toContinuousLinearMap ∘L h ∘L
    a.symm.toLinearIsometry.toContinuousLinearMap
  invFun h := b.symm.toLinearIsometry.toContinuousLinearMap ∘L h ∘L
    a.toLinearIsometry.toContinuousLinearMap
  map_add' g h := by ext; simp
  map_smul' c h := by ext; simp
  left_inv h := by ext; simp
  right_inv h := by ext; simp

@[simp] theorem homConj_apply (a : U' ≃ₗᵢ[ℝ] U) (b : W' ≃ₗᵢ[ℝ] W) (h : U' →L[ℝ] W') (y : U) :
    homConj a b h y = b (h (a.symm y)) := rfl

/-- The derivative in another frame. -/
theorem normalDeriv_comp (f : ∀ i, Form E (d i)) (X : U →ₗᵢ[ℝ] E) (Y : W →ₗᵢ[ℝ] E)
    (a : U' ≃ₗᵢ[ℝ] U) (b : W' ≃ₗᵢ[ℝ] W) :
    normalDeriv f (X.comp a.toLinearIsometry).toContinuousLinearMap
      (Y.comp b.toLinearIsometry).toContinuousLinearMap =
      (pullback d a : _ →ₗ[ℝ] _) ∘ₗ normalDeriv f X.toContinuousLinearMap Y.toContinuousLinearMap ∘ₗ
        (homConj a b : _ →ₗ[ℝ] _) := by
  refine LinearMap.ext fun h => funext fun i => Form.ext fun y => ?_
  simp

/-- The sign in another frame is the sign in the first frame, for another isomorphism `Φ`. -/
theorem frameSign_comp (Φ : (∀ i, Form U' (d i)) ≃ₗ[ℝ] (U' →L[ℝ] W')) (f : ∀ i, Form E (d i))
    (X : U →ₗᵢ[ℝ] E) (Y : W →ₗᵢ[ℝ] E) (a : U' ≃ₗᵢ[ℝ] U) (b : W' ≃ₗᵢ[ℝ] W) :
    frameSign Φ f (X.comp a.toLinearIsometry).toContinuousLinearMap
      (Y.comp b.toLinearIsometry).toContinuousLinearMap =
    frameSign ((pullback d a).trans (Φ.trans (homConj a b))) f X.toContinuousLinearMap
      Y.toContinuousLinearMap := by
  rw [frameSign, frameSign, normalDeriv_comp, ← LinearMap.det_conj _ (homConj a b)]
  congr 3
  refine LinearMap.ext fun h => ?_
  simp

/-! ### Nondegenerate zeros -/

/-- The derivative of a form in the directions of a subspace on which the form vanishes. -/
theorem fderiv_eq_zero_of_mem {k : ℕ} {Q : Form E k} {V : Submodule ℝ E} (h : ∀ y ∈ V, Q y = 0)
    {y v : E} (hy : y ∈ V) (hv : v ∈ V) : fderiv ℝ (fun x => Q x) y v = 0 := by
  have h1 : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
    rwa [one_smul] at h
  have h2 : HasDerivAt (fun t : ℝ => Q (y + t • v)) (fderiv ℝ (fun x => Q x) y v) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using (Q.differentiable y).hasFDerivAt) h1
  exact h2.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
    (.of_forall fun t => h _ (V.add_mem hy (V.smul_mem t hv))))

/-- **Nondegeneracy in terms of a frame.** A zero `V` of the forms is nondegenerate if and only if
`h ↦ (y ↦ Dfᵢ(X y)(Y (h y)))ᵢ` is injective on `Hom(U, W)`. -/
theorem isNondegenerateOn_iff_injective [FiniteDimensional ℝ E] [FiniteDimensional ℝ U]
    [FiniteDimensional ℝ W] {f : ∀ i, Form E (d i)} {V : Submodule ℝ E}
    (hV : ∀ i, ∀ y ∈ V, f i y = 0) {X : U →ₗᵢ[ℝ] E} {Y : W →ₗᵢ[ℝ] E} (h : IsAdaptedFrame V X Y) :
    IsNondegenerateOn (𝕜 := ℝ) (formMap f) V ↔
      Function.Injective (normalDeriv f X.toContinuousLinearMap Y.toContinuousLinearMap) := by
  obtain ⟨rfl, hY⟩ := h
  constructor
  · refine fun hn => (injective_iff_map_eq_zero _).2 fun g hg => ?_
    have h1 := hn (Y.toLinearMap ∘ₗ g.toLinearMap ∘ₗ X.equivRange.symm.toLinearEquiv.toLinearMap)
      fun y => funext fun i => by
        obtain ⟨u, rfl⟩ := X.equivRange.surjective y
        have h2 := congrArg (fun Q : ∀ i, Form U (d i) => Q i u) hg
        refine (fderiv_formMap f _ _ i).trans (Eq.trans ?_ h2)
        simp only [normalDeriv_apply]
        congr 2
        change Y (g (X.equivRange.symm (X.equivRange u))) = Y (g u)
        rw [LinearIsometryEquiv.symm_apply_apply]
    refine ContinuousLinearMap.ext fun u => ?_
    have h2 := h1 (X.equivRange u)
    change Y (g (X.equivRange.symm (X.equivRange u))) ∈ _ at h2
    rw [LinearIsometryEquiv.symm_apply_apply] at h2
    have h3 : Y (g u) ∈ (LinearMap.range X.toLinearMap)ᗮ := hY ▸ ⟨g u, rfl⟩
    have h4 : Y (g u) = 0 := (Submodule.disjoint_def.1
      (Submodule.orthogonal_disjoint _)) _ h2 h3
    exact Y.injective (h4.trans (map_zero Y).symm)
  · intro hi g hg
    let A : E →L[ℝ] W := Y.toContinuousLinearMap.adjoint
    have hA (w : E) : w - Y (A w) ∈ LinearMap.range X.toLinearMap := by
      rw [← Submodule.orthogonal_orthogonal (LinearMap.range X.toLinearMap), ← hY]
      refine (Submodule.mem_orthogonal' _ _).2 ?_
      rintro _ ⟨z, rfl⟩
      rw [inner_sub_left, sub_eq_zero]
      exact (ContinuousLinearMap.adjoint_inner_left Y.toContinuousLinearMap z w).symm.trans
        (Y.inner_map_map _ _).symm
    let g₀ : U →L[ℝ] W := LinearMap.toContinuousLinearMap
      (A.toLinearMap ∘ₗ g ∘ₗ X.equivRange.toLinearEquiv.toLinearMap)
    have h0 : g₀ = 0 := (injective_iff_map_eq_zero _).1 hi g₀ <| by
      refine funext fun i => Form.ext fun u => ?_
      have h1 := congrFun (hg (X.equivRange u)) i
      rw [fderiv_formMap] at h1
      have h2 := fderiv_eq_zero_of_mem (hV i) (X.equivRange u).2 (hA (g (X.equivRange u)))
      rw [map_sub, sub_eq_zero] at h2
      exact (normalDeriv_apply f _ _ _ _ _).trans (h2.symm.trans h1)
    intro y
    obtain ⟨u, rfl⟩ := X.equivRange.surjective y
    have h1 := hA (g (X.equivRange u))
    have h2 : A (g (X.equivRange u)) = 0 := DFunLike.congr_fun h0 u
    rwa [h2, map_zero, sub_zero] at h1

/-- If the tuples of forms on `U` have the dimension of `Hom(U, W)`, then `V` is nondegenerate if
and only if the derivative `h ↦ (y ↦ Dfᵢ(X y)(Y (h y)))ᵢ` is bijective. -/
theorem isNondegenerateOn_iff_bijective [FiniteDimensional ℝ E] [FiniteDimensional ℝ U]
    [FiniteDimensional ℝ W] {f : ∀ i, Form E (d i)} {V : Submodule ℝ E}
    (Φ : (∀ i, Form U (d i)) ≃ₗ[ℝ] (U →L[ℝ] W))
    (hV : ∀ i, ∀ y ∈ V, f i y = 0) {X : U →ₗᵢ[ℝ] E} {Y : W →ₗᵢ[ℝ] E} (h : IsAdaptedFrame V X Y) :
    IsNondegenerateOn (𝕜 := ℝ) (formMap f) V ↔
      Function.Bijective (normalDeriv f X.toContinuousLinearMap Y.toContinuousLinearMap) := by
  rw [isNondegenerateOn_iff_injective hV h]
  exact ⟨fun hi => ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Φ.finrank_eq.symm).1 hi⟩, fun hb => hb.1⟩

/-- The same without coordinates: a zero `V` is nondegenerate if and only if the derivative
`Hom(V, V^⊥) → ⨁ Sym^{dᵢ} V*`, `h ↦ (y ↦ Dfᵢ(y)(h y))ᵢ`, is bijective. -/
theorem isNondegenerateOn_iff_bijective_subtype [FiniteDimensional ℝ E] {f : ∀ i, Form E (d i)}
    {V : Submodule ℝ E} (Φ : (∀ i, Form V (d i)) ≃ₗ[ℝ] (V →L[ℝ] Vᗮ))
    (hV : ∀ i, ∀ y ∈ V, f i y = 0) : IsNondegenerateOn (𝕜 := ℝ) (formMap f) V ↔
      Function.Bijective (normalDeriv f V.subtypeL Vᗮ.subtypeL) :=
  isNondegenerateOn_iff_bijective Φ hV (X := V.subtypeₗᵢ) (Y := Vᗮ.subtypeₗᵢ)
    ⟨Submodule.range_subtype _, Submodule.range_subtype _⟩

/-- The sign of a nondegenerate zero is `1` or `-1`. -/
theorem frameSign_eq_one_or_neg_one [FiniteDimensional ℝ U] [FiniteDimensional ℝ W]
    (Φ : (∀ i, Form U (d i)) ≃ₗ[ℝ] (U →L[ℝ] W)) {f : ∀ i, Form E (d i)} {X : U →L[ℝ] E}
    {Y : W →L[ℝ] E} (h : Function.Bijective (normalDeriv f X Y)) :
    frameSign Φ f X Y = 1 ∨ frameSign Φ f X Y = -1 := by
  have h1 : ((Φ : (∀ i, Form U (d i)) →ₗ[ℝ] (U →L[ℝ] W)) ∘ₗ normalDeriv f X Y).det ≠ 0 := by
    refine ((LinearMap.isUnit_iff_isUnit_det _).1 ((Module.End.isUnit_iff _).2 ?_)).ne_zero
    exact Φ.bijective.comp h
  rw [frameSign]
  rcases lt_or_gt_of_ne h1 with h | h
  · exact .inr (by rw [sign_neg h]; rfl)
  · exact .inl (by rw [sign_pos h]; rfl)

/-- Another isomorphism `Φ` changes all signs by the same factor. -/
theorem frameSign_trans (Φ Φ' : (∀ i, Form U (d i)) ≃ₗ[ℝ] (U →L[ℝ] W)) (f : ∀ i, Form E (d i))
    (X : U →L[ℝ] E) (Y : W →L[ℝ] E) : frameSign Φ' f X Y =
      SignType.sign ((Φ.symm.trans Φ' : (U →L[ℝ] W) ≃ₗ[ℝ] (U →L[ℝ] W)) :
        (U →L[ℝ] W) →ₗ[ℝ] (U →L[ℝ] W)).det * frameSign Φ f X Y := by
  rw [frameSign, frameSign, ← SignType.coe_mul, ← sign_mul, ← LinearMap.det_comp]
  congr 3
  refine LinearMap.ext fun h => ?_
  simp

end SymRestr
