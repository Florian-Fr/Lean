module

public import TopComb.KTheory.StructuredIndex.IndexPresentation
public import TopComb.KTheory.StructuredIndex.PoleDivisibility
public import TopComb.KTheory.StructuredIndex.QuantizationSymmetry
public import TopComb.KTheory.UnitaryHomotopyConjugation

/-!
# Bundles with a real or quaternionic structure

Let `E` be a `G`-bundle, given by a continuous family of idempotent operators `e(x)` on a complex
vector space. A structure of type `ε = ±1` on `E` (`TopComb.RealSphereBundles.IsStructured`) is a
conjugate-linear map `J` with `J² = ε` which commutes with all operators `e(x)`. The
complexifications of real bundles have a structure of type `1`, and the complex bundles which
underlie quaternionic bundles have a structure of type `-1`.

* `TopComb.RealSphereBundles.IsStructured.pull`: pullbacks;
* `TopComb.RealSphereBundles.isStructured_polyBundle`: the index bundle in degree `n` of a bundle
  of type `ε` which is invariant under a conjugate symmetry has a structure of type `(-1)ⁿ ε`;
* `TopComb.RealSphereBundles.IsStructured.exists_eq_two_mul`: over a discrete space the class of a
  bundle of type `-1` is divisible by two;
* `TopComb.RealSphereBundles.StructuredEven`: the condition on a space that the class of each bundle
  of type `ε` has the form `z + 2 u` with an integer `z`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Module MeasureTheory
open scoped Classical ComplexConjugate

namespace TopComb.RealSphereBundles

open BurnsideRing ContinuousBundle Quantization KTheory

/-! ### Structures -/

section Structure

variable {G : Type} [Group G] {X : Type} [TopologicalSpace X] [MulAction G X]

/-- The class of a bundle in the ring `K_G(X)`. -/
abbrev bundleCls (E : ContinuousBundle G X) : ContinuousK G X := SplitK0.of E

theorem bundleCls_congr {E F : ContinuousBundle G X} (e : E ≅ F) : bundleCls E = bundleCls F :=
  SplitK0.of_congr e

theorem pull_bundleCls {Y : Type} [TopologicalSpace Y] [MulAction G Y] (f : Y →[G] X)
    (hf : Continuous f) (E : ContinuousBundle G X) : pullContinuousK f hf (bundleCls E) =
      bundleCls ((ContinuousBundle.pull f hf).obj E) := pullContinuousK_of f hf E

/-- The idempotent operators of a bundle in coordinates. -/
def coordIdem (E : ContinuousBundle G X) (x : X) :
    CoordSpace E.ambient.V →L[ℂ] CoordSpace E.ambient.V := homOp _ _ (idemFun E x)

theorem coordIdem_idem (E : ContinuousBundle G X) (x : X) (v : CoordSpace E.ambient.V) :
    coordIdem E x (coordIdem E x v) = coordIdem E x v := by
  have h := homOp_comp (idemFun E x) (idemFun E x)
  rw [idemFun_idem] at h
  exact (DFunLike.congr_fun h v).symm

/-- **A structure of type `ε`** on a bundle: a conjugate-linear map with square `ε` which commutes
with the idempotent operators of the bundle. For `ε = 1` this is a real structure, and for `ε = -1`
a quaternionic structure. -/
def IsStructured (ε : ℂ) (E : ContinuousBundle G X) : Prop :=
  ∃ J : CoordSpace E.ambient.V →L⋆[ℂ] CoordSpace E.ambient.V, (∀ v, J (J v) = ε • v) ∧
    ∀ x v, J (coordIdem E x v) = coordIdem E x (J v)

/-- A structure is given by a conjugate-linear map on the space of the idempotent operators. -/
theorem isStructured_of_ofOp {ε : ℂ} (E : ContinuousBundle G X) {A : Type} [NormedAddCommGroup A]
    [NormedSpace ℂ A] [FiniteDimensional ℂ A] (T : X → A →L[ℂ] A)
    (hA : E.ambient.V = FGModuleCat.of ℂ A)
    (hE : ∀ x, idemFun E x = eqToHom hA ≫ ofOp (T x) ≫ eqToHom hA.symm)
    (J : A →L⋆[ℂ] A) (hJ : ∀ v, J (J v) = ε • v) (hT : ∀ x v, J (T x v) = T x (J v)) :
    IsStructured ε E := by
  let i := FGModuleCat.isoToLinearEquiv (eqToIso hA)
  let c : CoordSpace E.ambient.V ≃L[ℂ] A :=
    ((coordEquiv E.ambient.V).symm.trans i).toContinuousLinearEquiv
  have hc (x : X) (v : CoordSpace E.ambient.V) : c (coordIdem E x v) = T x (c v) := by
    obtain ⟨v, rfl⟩ := (coordEquiv E.ambient.V).surjective v
    have h1 : coordIdem E x (coordEquiv _ v) = coordEquiv _ ((idemFun E x).hom.hom v) :=
      homOp_apply _ _
    have h2 (w : E.ambient.V) : c (coordEquiv _ w) = i w :=
      congrArg i ((coordEquiv E.ambient.V).symm_apply_apply w)
    rw [h1, h2, h2, hE]
    have h3 : (eqToHom hA ≫ ofOp (T x) ≫ eqToHom hA.symm) ≫ eqToHom hA =
        eqToHom hA ≫ ofOp (T x) := by simp
    exact congrArg (fun f : E.ambient.V ⟶ FGModuleCat.of ℂ A ↦ f.hom.hom v) h3
  refine ⟨(c.symm : A →L[ℂ] _).comp (J.comp (c : _ →L[ℂ] A)), fun v ↦ ?_, fun x v ↦ ?_⟩
  · change c.symm (J (c (c.symm (J (c v))))) = _
    rw [ContinuousLinearEquiv.apply_symm_apply, hJ, map_smul,
      ContinuousLinearEquiv.symm_apply_apply]
  · change c.symm (J (c (coordIdem E x v))) = coordIdem E x (c.symm (J (c v)))
    rw [hc, hT, ContinuousLinearEquiv.symm_apply_eq, hc, ContinuousLinearEquiv.apply_symm_apply]

theorem coordIdem_pull {Y : Type} [TopologicalSpace Y] [MulAction G Y] (f : Y →[G] X)
    (hf : Continuous f) (E : ContinuousBundle G X) (y : Y) :
    coordIdem ((ContinuousBundle.pull f hf).obj E) y = coordIdem E (f y) := rfl

/-- The pullback of a bundle with a structure. -/
theorem IsStructured.pull {ε : ℂ} {E : ContinuousBundle G X} (h : IsStructured ε E) {Y : Type}
    [TopologicalSpace Y] [MulAction G Y] (f : Y →[G] X) (hf : Continuous f) :
    IsStructured ε ((ContinuousBundle.pull f hf).obj E) := by
  obtain ⟨J, hJ, h⟩ := h
  exact ⟨J, hJ, fun y v ↦ h (f y) v⟩

/-- The bundle of a family of idempotent operators which commute with a conjugate-linear map. -/
theorem isStructured_opBundle {ε : ℂ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (e : X → V →L[ℂ] V) (hc : Continuous e)
    (hi : ∀ x v, e x (e x v) = e x v) (hg : ∀ g x v, e (g • x) (ρ g v) = ρ g (e x v))
    (J : V →L⋆[ℂ] V) (hJ : ∀ v, J (J v) = ε • v) (he : ∀ x v, J (e x v) = e x (J v)) :
    IsStructured ε (opBundle ρ e hc hi hg) :=
  isStructured_of_ofOp _ e rfl (fun x ↦ by
    rw [idemFun_opBundle]
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm) J hJ he

end Structure

/-! ### Index bundles -/

section Index

open EquivariantThom ConjSymmetry

variable {G : Type} [Group G] {X : Type} [TopologicalSpace X] [MulAction G X]
  {P S : Type} [TopologicalSpace P] [MeasureSpace P] [TopologicalSpace S] [Quantization P S]
  [CompactProbabilitySpace P] [MulAction G P] [MulAction G S] [Invariant G P] [CompactSpace X]
  {E : ContinuousBundle G (X × S)} {n : ℕ} {δ : ℝ}

/-- **The index bundles of a bundle with a structure**: let `E` be a bundle of type `ε` over
`X × S` whose idempotents are invariant under a conjugate symmetry of the quantized space. Then the
index bundle in degree `n` has the type `(-1)ⁿ ε`. -/
theorem isStructured_polyBundle {ε : ℂ} (hε : ε = 1 ∨ ε = -1) (τ : ConjSymmetry P)
    (hE : IsStructured ε E) (hτ : ∀ x (s : P),
      coordIdem E (x, Quantization.proj (τ.toHomeomorph s)) = coordIdem E (x, Quantization.proj s))
    (hδ : ∀ x, ‖EquivariantThom.idemCommutator P E n x‖ ≤ δ)
    (hs : 100 * EquivariantThom.idemBound P E ^ 11 * δ ≤ 1) :
    IsStructured ((-1) ^ n * ε) (polyBundle hδ hs) := by
  obtain ⟨J, hJ, h⟩ := hE
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hεc : conj ε = ε := by rcases hε with rfl | rfl <;> simp
  let J' : CoordSpace E.ambient.V →L⋆[ℂ] CoordSpace E.ambient.V := ε • J
  have hJ' (v) : J (J' v) = v := by
    change J (ε • J v) = v
    rw [J.map_smulₛₗ, hεc, hJ, smul_smul, hεε, one_smul]
  have hJ'' (v) : J' (J v) = v := by
    change ε • J (J v) = v
    rw [hJ, smul_smul, hεε, one_smul]
  refine isStructured_of_ofOp _ (polyIdem P E n) rfl (fun x ↦ ?_) (polyConj τ J n)
    (polyConj_polyConj τ J hJ n) fun x v ↦ polyConj_polyIdem τ hδ hs hJ' hJ'' x (fun s v ↦ ?_) v
  · rw [idemFun_polyBundle]
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  · refine (h (basePt x s) v).trans ?_
    change coordIdem E (x, Quantization.proj s) (J v) =
      coordIdem E (x, Quantization.proj (τ.toHomeomorph s)) (J v)
    rw [hτ]

end Index

/-! ### Bundles over discrete spaces -/

/-- An idempotent endomorphism of even rank is `c d + d c` for endomorphisms `c` and `d` with
`c² = d² = 0`, `c d c = c` and `d c d = d`. -/
theorem exists_split_of_even_finrank {H : Type*} [AddCommGroup H] [Module ℂ H]
    [FiniteDimensional ℂ H] {p : H →ₗ[ℂ] H} (hp : ∀ v, p (p v) = p v)
    (h : Even (finrank ℂ (LinearMap.range p))) : ∃ c d : H →ₗ[ℂ] H, (∀ v, c (c v) = 0) ∧
      (∀ v, d (d v) = 0) ∧ (∀ v, c (d (c v)) = c v) ∧ (∀ v, d (c (d v)) = d v) ∧
        ∀ v, p v = c (d v) + d (c v) := by
  obtain ⟨m, hm⟩ := h
  let e : LinearMap.range p ≃ₗ[ℂ] (Fin m → ℂ) × (Fin m → ℂ) :=
    LinearEquiv.ofFinrankEq _ _ (by simp [hm])
  let i : LinearMap.range p →ₗ[ℂ] H := (LinearMap.range p).subtype
  let r : H →ₗ[ℂ] LinearMap.range p := p.rangeRestrict
  have hr (w : LinearMap.range p) : r (i w) = w := by
    obtain ⟨_, v, rfl⟩ := w
    exact Subtype.ext (hp v)
  let a : H →ₗ[ℂ] (Fin m → ℂ) × (Fin m → ℂ) := e.toLinearMap ∘ₗ r
  let b : (Fin m → ℂ) × (Fin m → ℂ) →ₗ[ℂ] H := i ∘ₗ e.symm.toLinearMap
  have hab (w) : a (b w) = w := (congrArg e (hr _)).trans (e.apply_symm_apply w)
  have hba (v) : b (a v) = p v := congrArg i (e.symm_apply_apply (r v))
  let U := Fin m → ℂ
  let σ : U × U →ₗ[ℂ] U × U := LinearMap.inl ℂ U U ∘ₗ LinearMap.snd ℂ U U
  let τ : U × U →ₗ[ℂ] U × U := LinearMap.inr ℂ U U ∘ₗ LinearMap.fst ℂ U U
  refine ⟨b ∘ₗ σ ∘ₗ a, b ∘ₗ τ ∘ₗ a, fun v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_⟩
  · change b (σ (a (b (σ (a v))))) = 0
    rw [hab, show σ (σ (a v)) = 0 from rfl, map_zero]
  · change b (τ (a (b (τ (a v))))) = 0
    rw [hab, show τ (τ (a v)) = 0 from rfl, map_zero]
  · change b (σ (a (b (τ (a (b (σ (a v)))))))) = b (σ (a v))
    rw [hab, hab]
    rfl
  · change b (τ (a (b (σ (a (b (τ (a v)))))))) = b (τ (a v))
    rw [hab, hab]
    rfl
  · change p v = b (σ (a (b (τ (a v))))) + b (τ (a (b (σ (a v)))))
    rw [hab, hab, ← map_add, ← hba]
    congr 1
    exact Prod.ext (add_zero _).symm (zero_add _).symm

section Discrete

variable {G : Type} [Group G] [Subsingleton G] {X : Type} [TopologicalSpace X] [MulAction G X]

omit [TopologicalSpace X] in
/-- For the group with one element each family of morphisms is equivariant. -/
theorem actionHom_comp_eq (V W : FDRep ℂ G) (f : X → (V.V ⟶ W.V)) (g : G) (x : X) :
    actionHom V g ≫ f (g • x) = f x ≫ actionHom W g := by
  have hV : actionHom V (1 : G) = 𝟙 _ := actionHom_one V
  have hW : actionHom W (1 : G) = 𝟙 _ := actionHom_one W
  rw [Subsingleton.elim g 1, hV, hW, one_smul, Category.id_comp, Category.comp_id]

omit [Subsingleton G] in
/-- The ranks of a bundle with a structure of type `-1` are even. -/
theorem IsStructured.even_finrank {E : ContinuousBundle G X} (h : IsStructured (-1) E) (x : X) :
    Even (finrank ℂ (LinearMap.range (idemFun E x).hom.hom)) := by
  obtain ⟨J, hJ, h⟩ := h
  let c := coordEquiv E.ambient.V
  let J' : E.ambient.V →ₗ⋆[ℂ] E.ambient.V :=
    { toFun v := c.symm (J (c v))
      map_add' v w := by rw [map_add, map_add, map_add]
      map_smul' a v := by rw [map_smul, J.map_smulₛₗ, map_smul] }
  refine even_finrank_range (J := J') (fun v ↦ ?_) fun v ↦ ?_
  · change c.symm (J (c (c.symm (J (c v))))) = -v
    rw [LinearEquiv.apply_symm_apply, hJ, neg_one_smul, map_neg, LinearEquiv.symm_apply_apply]
  · change c.symm (J (c ((idemFun E x).hom.hom v))) = (idemFun E x).hom.hom (c.symm (J (c v)))
    have h1 (w : E.ambient.V) : c ((idemFun E x).hom.hom w) = coordIdem E x (c w) :=
      (homOp_apply _ _).symm
    rw [LinearEquiv.symm_apply_eq, h1, h1, h, LinearEquiv.apply_symm_apply]

/-- **Quaternionic bundles over a discrete space**: the class of a bundle with a structure of type
`-1` is divisible by two. -/
theorem IsStructured.exists_eq_two_mul [DiscreteTopology X] {E : ContinuousBundle G X}
    (h : IsStructured (-1) E) : ∃ u : ContinuousK G X, bundleCls E = 2 * u := by
  have hi (x : X) (v : E.ambient.V) :
      (idemFun E x).hom.hom ((idemFun E x).hom.hom v) = (idemFun E x).hom.hom v :=
    congrArg (fun f : E.ambient.V ⟶ E.ambient.V ↦ f.hom.hom v) (idemFun_idem E x)
  choose c d hcc hdd hcdc hdcd hcd using fun x ↦
    exists_split_of_even_finrank (hi x) (h.even_finrank x)
  let C (x : X) : E.ambient.V ⟶ E.ambient.V := FGModuleCat.ofHom (c x)
  let D (x : X) : E.ambient.V ⟶ E.ambient.V := FGModuleCat.ofHom (d x)
  have hcont (f : X → (E.ambient.V ⟶ E.ambient.V)) : MatrixContinuous f :=
    fun _ ↦ continuous_of_discreteTopology
  have hCC (x) : C x ≫ C x = 0 := FGModuleCat.hom_ext (LinearMap.ext (hcc x))
  have hDD (x) : D x ≫ D x = 0 := FGModuleCat.hom_ext (LinearMap.ext (hdd x))
  have hCDC (x) : C x ≫ D x ≫ C x = C x := FGModuleCat.hom_ext (LinearMap.ext (hcdc x))
  have hDCD (x) : D x ≫ C x ≫ D x = D x := FGModuleCat.hom_ext (LinearMap.ext (hdcd x))
  have hCD (x) : idemFun E x = D x ≫ C x + C x ≫ D x :=
    FGModuleCat.hom_ext (LinearMap.ext (hcd x))
  have hP (x) : (D x ≫ C x) ≫ D x ≫ C x = D x ≫ C x := by
    rw [Category.assoc, hCDC]
  have hQ (x) : (C x ≫ D x) ≫ C x ≫ D x = C x ≫ D x := by
    rw [Category.assoc, hDCD]
  have hPQ (x) : (D x ≫ C x) ≫ C x ≫ D x = 0 := by
    rw [Category.assoc, ← Category.assoc (C x), hCC, Limits.zero_comp, Limits.comp_zero]
  have hQP (x) : (C x ≫ D x) ≫ D x ≫ C x = 0 := by
    rw [Category.assoc, ← Category.assoc (D x), hDD, Limits.zero_comp, Limits.comp_zero]
  have act (f : X → (E.ambient.V ⟶ E.ambient.V)) := actionHom_comp_eq E.ambient E.ambient f
  let p (x : X) : E.ambient.V ⟶ E.ambient.V := D x ≫ C x
  let q (x : X) : E.ambient.V ⟶ E.ambient.V := C x ≫ D x
  let P := idemBundle (V := E.ambient) p (act p) (hcont p) hP
  let Q := idemBundle (V := E.ambient) q (act q) (hcont q) hQ
  let E' := idemBundle (V := E.ambient) (idemFun E) (act _) (hcont _) (idemFun_idem E)
  have h1 : Nonempty (E ≅ E') := nonempty_iso_of_ambientFun (idemFun E) (idemFun E) (act _) (act _)
    (hcont _) (hcont _) (idemFun_idem E) fun x ↦
      (idemFun_idem E x).trans (idemFun_idemBundle _ _ _ _ x).symm
  have h2 : Nonempty (P ≅ Q) := nonempty_iso_of_ambientFun D C (act D) (act C)
    (hcont D) (hcont C) (fun x ↦ (idemFun_idemBundle (V := E.ambient) p _ _ _ x).symm)
      fun x ↦ (idemFun_idemBundle (V := E.ambient) q _ _ _ x).symm
  refine ⟨bundleCls P, ?_⟩
  rw [bundleCls_congr h1.some, bundleCls, of_idemBundle_add (idemFun E) _ _ _ (act p) (hcont p) hP
    (act q) (hcont q) hQ hPQ hQP hCD, two_mul]
  exact congrArg (bundleCls P + ·) (bundleCls_congr h2.some).symm

end Discrete

/-! ### The parity condition -/

variable (G : Type) [Group G]

/-- The condition on a `G`-space `X` that the class of each bundle with a structure of type `ε` has
the form `z + 2 u` with an integer `z` and an element `u` of `K_G(X)`. -/
def StructuredEven (ε : ℂ) (X : Type) [TopologicalSpace X] [MulAction G X] : Prop :=
  ∀ E : ContinuousBundle G X, IsStructured ε E →
    ∃ (z : ℤ) (u : ContinuousK G X), bundleCls E = z + 2 * u

variable {G}

/-- The parity condition holds for bundles of type `-1` over a discrete space with an action of the
group with one element. -/
theorem structuredEven_of_discrete [Subsingleton G] (X : Type) [TopologicalSpace X] [MulAction G X]
    [DiscreteTopology X] : StructuredEven G (-1) X := fun _ h ↦ by
  obtain ⟨u, hu⟩ := h.exists_eq_two_mul
  exact ⟨0, u, by rw [hu, Int.cast_zero, zero_add]⟩

/-- The parity condition is invariant under equivariant homeomorphisms. -/
theorem StructuredEven.of_homeomorph {ε : ℂ} {X Y : Type} [TopologicalSpace X] [MulAction G X]
    [TopologicalSpace Y] [MulAction G Y] (h : StructuredEven G ε X) (e : X ≃ₜ Y)
    (he : ∀ (g : G) x, e (g • x) = g • e x) : StructuredEven G ε Y := fun E hE ↦ by
  let f : X →[G] Y := ⟨e, he⟩
  let f' : Y →[G] X := ⟨e.symm, fun g y ↦ e.injective (by
    rw [e.apply_symm_apply]
    exact ((he _ _).trans (congrArg (g • ·) (e.apply_symm_apply y))).symm)⟩
  have hf : Continuous f := e.continuous
  have hf' : Continuous f' := e.symm.continuous
  obtain ⟨z, u, hu⟩ := h _ (hE.pull f hf)
  refine ⟨z, pullContinuousK f' hf' u, ?_⟩
  have h1 := congrArg (pullContinuousK f' hf') hu
  rw [← pull_bundleCls, ← pullContinuousK_comp, map_add, map_mul, map_intCast,
    map_ofNat] at h1
  rw [← h1]
  have h2 : f.comp f' = MulActionHom.id G := MulActionHom.ext e.apply_symm_apply
  simp only [h2]
  exact (pullContinuousK_id _).symm

end TopComb.RealSphereBundles
