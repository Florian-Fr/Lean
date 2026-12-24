module

public import TopComb.IntegralCohomologySpheres.CellularToSingular
public import TopComb.IntegralCohomologySpheres.CochainClasses
public import TopComb.IntegralCohomologySpheres.ComplexTransgression
public import TopComb.Cohomology.BorelVectorBundle
public import TopComb.Volovikov.EquivariantChains

/-!
# The transgression of the orientation of a sphere with free action

Let a finite group `G` act freely on a finite-dimensional complex `X` which is an oriented integral
homology `n`-sphere. The Euler class of the action in `Hⁿ⁺¹(BG; ℤ)` is defined by the cellular
chains of `X`. We compare it with the bundle `EG ×_G X → BG`.

* `TopComb.SphereTransgression.exists_cochains`: there are an integral cochain `Φ` on
  `EG ×_G X` and a cocycle `c` on `BG` in the Euler class with `Φ ∘ d = c ∘ π_*`, such that `Φ`
  restricts to the fibres as the negative of the orientation, up to the values of `c`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex TauCeti TopComb.SpherePeriod
  TopComb.PeriodicExtensions TopComb.CochainClasses TopComb.CellularToSingular
  AlgebraicTopology

namespace TopComb.SphereTransgression

local notation "A" => ModuleCat.of ℤ ℤ

/-- The class of a singular `0`-chain has the sum of its coefficients as augmentation. -/
theorem exists_class_zero (X : TopCat.{0}) (z : ((singularChains ℤ).obj X).X 0) :
    ∃ x : ((singularChains ℤ).obj X).homology 0,
      IsCycleOfClass ((singularChains ℤ).obj X) 0 z x ∧
        X.singularHomology₀ε A x = singularAugment ℤ X z := by
  let C := (singularChains ℤ).obj X
  let l : C.X 0 ⟶ C.cycles 0 := C.liftCycles (𝟙 _) 0 (by simp) (by simp)
  refine ⟨C.homologyπ 0 (l z), ⟨l z, ?_, rfl⟩, ?_⟩
  · exact (ConcreteCategory.congr_hom (C.liftCycles_i (𝟙 _) 0 (by simp) (by simp)) z)
  · have h : (l ≫ C.homologyπ 0 ≫ X.singularHomology₀ε A).hom = singularAugment ℤ X := by
      refine singularChains_linearMap_ext fun σ ↦ ?_
      let ι : A ⟶ C.X 0 := (TopCat.toSSet.obj X).ιChainComplex σ
      have h₁ : C.liftCycles ι 0 (by simp) (by simp) ≫ C.homologyπ 0 ≫
          X.singularHomology₀ε A = 𝟙 A :=
        SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε (X := TopCat.toSSet.obj X) A σ
      have h₂ : ι ≫ l = C.liftCycles ι 0 (by simp) (by simp) := by
        rw [← cancel_mono (C.iCycles 0), C.liftCycles_i, Category.assoc, C.liftCycles_i,
          Category.comp_id]
      refine (ConcreteCategory.congr_hom (((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ C.homologyπ 0 ≫ X.singularHomology₀ε A) h₂)).trans h₁) (1 : ℤ)).trans ?_
      exact (singularAugment_simplexChain X σ (1 : ℤ)).symm
    exact LinearMap.congr_fun h z

section Elements

theorem map_comp_apply {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (i : ℕ)
    (z : ((singularChains ℤ).obj X).X i) :
    ((singularChains ℤ).map (f ≫ g)).f i z =
      ((singularChains ℤ).map g).f i (((singularChains ℤ).map f).f i z) := by
  rw [Functor.map_comp]
  exact ConcreteCategory.comp_apply _ _ _

theorem map_d_apply {X Y : TopCat.{0}} (f : X ⟶ Y) (i : ℕ)
    (z : ((singularChains ℤ).obj X).X (i + 1)) :
    ((singularChains ℤ).obj Y).d (i + 1) i (((singularChains ℤ).map f).f (i + 1) z) =
      ((singularChains ℤ).map f).f i (((singularChains ℤ).obj X).d (i + 1) i z) :=
  ConcreteCategory.congr_hom (((singularChains ℤ).map f).comm (i + 1) i) z

variable {G : Type} [Group G]

theorem rep_d_apply (E : TopCat.{0}) [MulAction G E] [ContinuousConstSMul G E] (i : ℕ)
    (z : ((singularChains ℤ).obj E).X (i + 1)) :
    ((singularChainsRep ℤ E G).d (i + 1) i).hom z =
      ((singularChains ℤ).obj E).d (i + 1) i z := by
  rw [singularChainsRep_d]
  exact singularChainsRepDifferential_hom_apply ℤ E G i z

theorem leftRegular_ext {M : Rep ℤ G} {f g : Rep.leftRegular ℤ G ⟶ M}
    (h : f.hom (.single 1 1) = g.hom (.single 1 1)) : f = g :=
  (Rep.leftRegularHomEquiv M).injective h

theorem leftRegularHom_one {M : Rep ℤ G} (x : M) :
    (Rep.leftRegularHom M x).hom (.single 1 1) = x :=
  (Rep.leftRegularHomEquiv_symm_single x 1).trans (by rw [map_one]; rfl)

theorem leftRegularHom_comp_one {M N : Rep ℤ G} (x : M) (f : M ⟶ N) :
    (Rep.leftRegularHom M x ≫ f).hom (.single 1 1) = f.hom x :=
  congrArg f.hom (leftRegularHom_one x)

theorem leftRegularHom_comp_ext {M M' N : Rep ℤ G} {x : M} {y : M'} {f : M ⟶ N} {g : M' ⟶ N}
    (h : f.hom x = g.hom y) : Rep.leftRegularHom M x ≫ f = Rep.leftRegularHom M' y ≫ g :=
  leftRegular_ext ((leftRegularHom_comp_one x f).trans (h.trans (leftRegularHom_comp_one y g).symm))

theorem apply_of_eq_sub {T : Rep ℤ G} {f g k : T ⟶ Rep.trivial ℤ G ℤ} (h : f = g - k) (t : T)
    {a b c : ℤ} (ha : f.hom t = a) (hb : g.hom t = b) (hc : k.hom t = c) : a = b - c := by
  subst h ha hb hc
  rfl

end Elements

section Complex

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  (K : GCWComplex G (Set.univ : Set X)) (hfree : ∀ x : X, MulAction.stabilizer G x = ⊥)
  (hbounded : ∃ m : ℕ, ∀ i > m, IsEmpty (K.cell i)) {n : ℕ} (h : Sphere G X n)

/-- The projection `EG × X → X` on singular chains. -/
abbrev secondProjection (G X : Type) [Group G] [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] :
    singularChainsRep ℤ (TopCat.of (universalGSpace G × X)) G ⟶
      singularChainsRep ℤ (TopCat.of X) G :=
  singularChainsRepResMap ℤ (TopCat.ofHom ⟨Prod.snd, continuous_snd⟩)
    (φ := MonoidHom.id G) (fun _ _ => rfl)

/-- The projection `EG × X → EG` on singular chains. -/
abbrev firstProjection (G X : Type) [Group G] [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] :
    singularChainsRep ℤ (TopCat.of (universalGSpace G × X)) G ⟶
        singularChainsRep ℤ (TopCat.of (universalGSpace G)) G :=
  singularChainsRepResMap ℤ (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩)
    (φ := MonoidHom.id G) (fun _ _ => rfl)

theorem augment_apply
    (ψ : singularChainsRep ℤ (TopCat.of X) G ⟶ K.cellularChains ℤ)
    (hψ : ∀ (i : ℕ) (z : ((singularChains ℤ).obj (TopCat.of X)).X i)
        (x : ((singularChains ℤ).obj (TopCat.of X)).homology i),
        IsCycleOfClass ((singularChains ℤ).obj (TopCat.of X)) i z x →
        ∀ y : ((K.cellularChains ℤ).cycles i).V,
          ((K.cellularChains ℤ).iCycles i).hom y = (ψ.f i).hom z →
          (equivariantComparison K i).hom.hom (((K.cellularChains ℤ).homologyπ i).hom y) = x)
    {T : Rep ℤ G} (f : T ⟶ (singularChainsRep ℤ (TopCat.of X) G).X 0) (t : T) :
    (augment (resolution K hfree hbounded h) (f ≫ ψ.f 0)).hom t =
      singularAugment ℤ (TopCat.of X) (f.hom t) := by
  obtain ⟨x, hx, hx'⟩ := exists_class_zero (TopCat.of X) (f.hom t)
  let y := ((K.cellularChains ℤ).liftCycles (f ≫ ψ.f 0) 0 (by simp) (by simp)).hom t
  have hy : ((K.cellularChains ℤ).iCycles 0).hom y = (ψ.f 0).hom (f.hom t) :=
    congrArg (fun g ↦ g.hom t)
      ((K.cellularChains ℤ).liftCycles_i (f ≫ ψ.f 0) 0 (by simp) (by simp))
  exact (congrArg ((TopCat.of X).singularHomology₀ε A) (hψ 0 _ x hx y hy)).trans hx'

theorem orient_apply {m : ℕ} (h : Sphere G X (m + 1))
    (ψ : singularChainsRep ℤ (TopCat.of X) G ⟶ K.cellularChains ℤ)
    (hψ : ∀ (i : ℕ) (z : ((singularChains ℤ).obj (TopCat.of X)).X i)
        (x : ((singularChains ℤ).obj (TopCat.of X)).homology i),
        IsCycleOfClass ((singularChains ℤ).obj (TopCat.of X)) i z x →
        ∀ y : ((K.cellularChains ℤ).cycles i).V,
          ((K.cellularChains ℤ).iCycles i).hom y = (ψ.f i).hom z →
          (equivariantComparison K i).hom.hom (((K.cellularChains ℤ).homologyπ i).hom y) = x)
    {T : Rep ℤ G} (f : T ⟶ (K.cellularChains ℤ).X (m + 1))
    (hf : f ≫ (K.cellularChains ℤ).d (m + 1) m = 0) (t : T)
    {z : ((singularChains ℤ).obj (TopCat.of X)).X (m + 1)}
    {x : ((singularChains ℤ).obj (TopCat.of X)).homology (m + 1)}
    (hz : IsCycleOfClass ((singularChains ℤ).obj (TopCat.of X)) (m + 1) z x)
    (hf' : f.hom t = (ψ.f (m + 1)).hom z) :
    (ComplexTransgression.orient (resolution K hfree hbounded h) f hf).hom t = h.generator x := by
  let y := ((K.cellularChains ℤ).liftCycles f m (by simp) hf).hom t
  have hy : ((K.cellularChains ℤ).iCycles (m + 1)).hom y = (ψ.f (m + 1)).hom z :=
    (congrArg (fun g ↦ g.hom t)
      ((K.cellularChains ℤ).liftCycles_i f m (by simp) hf)).trans hf'
  exact congrArg h.generator (hψ (m + 1) z x hz y hy)

end Complex

section Bundle

variable (G X : Type) [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- The projection `EG × X → EG ×_G X`. -/
abbrev total : TopCat.of (universalGSpace G × X) ⟶ TopCat.of (borelSpace G X) :=
  TopCat.ofHom ⟨fun p ↦ borelMk G p.1 p.2, continuous_quotient_mk'⟩

/-- The projection `EG ×_G X → BG`. -/
abbrev base : TopCat.of (borelSpace G X) ⟶ TopCat.of (classifyingSpace G) :=
  TopCat.ofHom (borelBaseProj G X)

variable {G}

/-- The inclusion `x ↦ (e, x)` of a slice of `EG × X`. -/
abbrev slice (e : universalGSpace G) : TopCat.of X ⟶ TopCat.of (universalGSpace G × X) :=
  TopCat.ofHom ⟨fun x ↦ (e, x), by fun_prop⟩

/-- The inclusion `x ↦ [e, x]` of a fibre of `EG ×_G X`. -/
abbrev fibre (e : universalGSpace G) : TopCat.of X ⟶ TopCat.of (borelSpace G X) :=
  slice X e ≫ total G X

/-- The constant map `X → EG` with value `e`. -/
abbrev const (e : universalGSpace G) : TopCat.of X ⟶ TopCat.of (universalGSpace G) :=
  TopCat.ofHom ⟨fun _ ↦ e, continuous_const⟩

/-- The projection `EG × X → EG`. -/
abbrev first : TopCat.of (universalGSpace G × X) ⟶ TopCat.of (universalGSpace G) :=
  TopCat.ofHom ⟨Prod.fst, continuous_fst⟩

omit [ContinuousConstSMul G X] in
theorem total_base : total G X ≫ base G X = first X ≫ proj G :=
  ConcreteCategory.hom_ext _ _ fun x ↦ borelBaseProj_mk x.1 x.2

variable {X}

theorem firstProjection_apply (i : ℕ)
    (s : ((singularChains ℤ).obj (TopCat.of (universalGSpace G × X))).X i) :
    ((firstProjection G X).f i).hom s = ((singularChains ℤ).map (first X)).f i s :=
  singularChainsRepResMap_f_hom_apply ℤ _ (φ := MonoidHom.id G) (fun _ _ => rfl) i s

theorem secondProjection_apply (i : ℕ)
    (s : ((singularChains ℤ).obj (TopCat.of (universalGSpace G × X))).X i) :
    ((secondProjection G X).f i).hom s =
      ((singularChains ℤ).map (TopCat.ofHom ⟨Prod.snd, continuous_snd⟩)).f i s :=
  singularChainsRepResMap_f_hom_apply ℤ _ (φ := MonoidHom.id G) (fun _ _ => rfl) i s

theorem second_slice (e : universalGSpace G) (i : ℕ)
    (z : ((singularChains ℤ).obj (TopCat.of X)).X i) :
    ((secondProjection G X).f i).hom (((singularChains ℤ).map (slice X e)).f i z) = z := by
  refine (secondProjection_apply i _).trans ((map_comp_apply _ _ _ _).symm.trans ?_)
  have : slice X e ≫ TopCat.ofHom ⟨Prod.snd, continuous_snd⟩ = 𝟙 (TopCat.of X) := rfl
  rw [this, CategoryTheory.Functor.map_id]
  rfl

theorem slice_d {n : ℕ} (e : universalGSpace G)
    {z : ((singularChains ℤ).obj (TopCat.of X)).X (n + 1)}
    (hz : ((singularChains ℤ).obj (TopCat.of X)).d (n + 1) n z = 0) :
    Rep.leftRegularHom ((singularChainsRep ℤ (TopCat.of (universalGSpace G × X)) G).X (n + 1))
        (((singularChains ℤ).map (slice X e)).f (n + 1) z) ≫
      (singularChainsRep ℤ (TopCat.of (universalGSpace G × X)) G).d (n + 1) n = 0 := by
  refine leftRegular_ext ((leftRegularHom_comp_one _ _).trans ?_)
  refine (rep_d_apply _ n _).trans ((map_d_apply _ n z).trans ?_)
  exact (congrArg _ hz).trans (map_zero _)

theorem slice_first {n : ℕ} (e : universalGSpace G)
    {z : ((singularChains ℤ).obj (TopCat.of X)).X n}
    {v : ((singularChains ℤ).obj (TopCat.of (universalGSpace G))).X (n + 1)}
    (hv : ((singularChains ℤ).obj (TopCat.of (universalGSpace G))).d (n + 1) n v =
      ((singularChains ℤ).map (const X e)).f n z) :
    Rep.leftRegularHom ((singularChainsRep ℤ (TopCat.of (universalGSpace G)) G).X (n + 1)) v ≫
        (singularChainsRep ℤ (TopCat.of (universalGSpace G)) G).d (n + 1) n =
      Rep.leftRegularHom ((singularChainsRep ℤ (TopCat.of (universalGSpace G × X)) G).X n)
        (((singularChains ℤ).map (slice X e)).f n z) ≫ (firstProjection G X).f n := by
  refine leftRegularHom_comp_ext ?_
  refine (rep_d_apply (G := G) _ n v).trans (hv.trans ?_)
  exact (map_comp_apply (slice X e) (first X) n z).trans (firstProjection_apply _ _).symm

/-- A cochain `Φ` on `EG ×_G X` and a cochain `c` on `BG` form a transgression of a homomorphism
`o : Hₙ(X) → ℤ` if `Φ ∘ d = c ∘ π_*` and `Φ` takes the value `o([z]) + c(p_* v)` on the image of a
cycle `z` in the fibre through `e`, for every chain `v` of `EG` with boundary the image of `z`
under the constant map with value `e`. -/
structure Transgresses {n : ℕ} (o : ((singularChains ℤ).obj (TopCat.of X)).homology n → ℤ)
    (Φ : ((singularChains ℤ).obj (TopCat.of (borelSpace G X))).X n ⟶ A)
    (c : ((singularChains ℤ).obj (TopCat.of (classifyingSpace G))).X (n + 1) ⟶ A) : Prop where
  d : ((singularChains ℤ).obj (TopCat.of (borelSpace G X))).d (n + 1) n ≫ Φ =
    ((singularChains ℤ).map (base G X)).f (n + 1) ≫ c
  fibre : ∀ (e : universalGSpace G) (z : ((singularChains ℤ).obj (TopCat.of X)).X n)
    (x : ((singularChains ℤ).obj (TopCat.of X)).homology n)
    (v : ((singularChains ℤ).obj (TopCat.of (universalGSpace G))).X (n + 1)),
    IsCycleOfClass ((singularChains ℤ).obj (TopCat.of X)) n z x →
    ((singularChains ℤ).obj (TopCat.of (universalGSpace G))).d (n + 1) n v =
      ((singularChains ℤ).map (const X e)).f n z →
    Φ (((singularChains ℤ).map (SphereTransgression.fibre X e)).f n z) =
      o x + c (((singularChains ℤ).map (proj G)).f (n + 1) v)

end Bundle

section Existence

variable {G X : Type} [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  (K : GCWComplex G (Set.univ : Set X)) (hfree : ∀ x : X, MulAction.stabilizer G x = ⊥)
  (hbounded : ∃ m : ℕ, ∀ i > m, IsEmpty (K.cell i)) {n : ℕ} (h : Sphere G X n)

omit [TopologicalSpace G] [DiscreteTopology G] in
theorem toBase_tateClass_eq (P : ProjectiveResolution (Rep.trivial ℤ G ℤ)) {n : ℕ}
    (f : P.complex.X (n + 1) ⟶ Rep.trivial ℤ G ℤ)
    (hf : P.complex.d (n + 2) (n + 1) ≫ f = 0) :
    toBase G (n + 1) (tateClass P f hf) =
      (classifyingSpaceSingularCohomologyIsoGroupCohomology ℤ G ℤ (n + 1)).inv
        (groupClass P f hf) := by
  rw [tateClass, Rep.fromGroupCohomology_succ]
  refine congrArg (classifyingSpaceSingularCohomologyIsoGroupCohomology ℤ G ℤ (n + 1)).inv ?_
  exact ConcreteCategory.congr_hom
    ((TateCohomology.isoGroupCohomology (R := ℤ) (G := G) (n + 1)).inv_hom_id_app
      (Rep.trivial ℤ G ℤ)) _

omit [Fintype G] in
/-- The value on a cycle of a slice of a transgression of the orientation. -/
theorem value_slice {m : ℕ} (h : Sphere G X (m + 1))
    (ψ : singularChainsRep ℤ (TopCat.of X) G ⟶ K.cellularChains ℤ)
    (hψ : ∀ (i : ℕ) (z : ((singularChains ℤ).obj (TopCat.of X)).X i)
        (x : ((singularChains ℤ).obj (TopCat.of X)).homology i),
        IsCycleOfClass ((singularChains ℤ).obj (TopCat.of X)) i z x →
        ∀ y : ((K.cellularChains ℤ).cycles i).V,
          ((K.cellularChains ℤ).iCycles i).hom y = (ψ.f i).hom z →
          (equivariantComparison K i).hom.hom (((K.cellularChains ℤ).homologyπ i).hom y) = x)
    (θ : (singularChainsRep ℤ (TopCat.of (universalGSpace G × X)) G).X (m + 1) ⟶
      Rep.trivial ℤ G ℤ)
    (c : (chainResolution G).complex.X (m + 2) ⟶ Rep.trivial ℤ G ℤ)
    (hθ : ∀ (T : Rep ℤ G)
      (z : T ⟶ (singularChainsRep ℤ (TopCat.of (universalGSpace G × X)) G).X (m + 1))
      (v : T ⟶ (chainResolution G).complex.X (m + 2))
      (hz : z ≫ (singularChainsRep ℤ (TopCat.of (universalGSpace G × X)) G).d (m + 1) m = 0)
      (_ : v ≫ (chainResolution G).complex.d (m + 2) (m + 1) =
        z ≫ (firstProjection G X).f (m + 1)),
      z ≫ θ = ComplexTransgression.orient (resolution K hfree hbounded h)
        (z ≫ (secondProjection G X ≫ ψ).f (m + 1)) (by
          rw [Category.assoc, (secondProjection G X ≫ ψ).comm, reassoc_of% hz, zero_comp]) -
          v ≫ c)
    (e : universalGSpace G) {z : ((singularChains ℤ).obj (TopCat.of X)).X (m + 1)}
    {x : ((singularChains ℤ).obj (TopCat.of X)).homology (m + 1)}
    {v : ((singularChains ℤ).obj (TopCat.of (universalGSpace G))).X (m + 2)}
    (hz : IsCycleOfClass ((singularChains ℤ).obj (TopCat.of X)) (m + 1) z x)
    (hv : ((singularChains ℤ).obj (TopCat.of (universalGSpace G))).d (m + 2) (m + 1) v =
      ((singularChains ℤ).map (const X e)).f (m + 1) z) :
    (θ.hom (((singularChains ℤ).map (slice X e)).f (m + 1) z) : ℤ) =
      h.generator x - c.hom v := by
  have hz' := slice_d (n := m) e (hz.d_eq_zero m)
  have hzψ : (Rep.leftRegularHom
      ((singularChainsRep ℤ (TopCat.of (universalGSpace G × X)) G).X (m + 1))
        (((singularChains ℤ).map (slice X e)).f (m + 1) z) ≫
      (secondProjection G X ≫ ψ).f (m + 1)) ≫ (K.cellularChains ℤ).d (m + 1) m = 0 := by
    rw [Category.assoc, (secondProjection G X ≫ ψ).comm, reassoc_of% hz', zero_comp]
  have h₄ := orient_apply K hfree hbounded h ψ hψ _ hzψ (.single 1 1) hz
    ((leftRegularHom_comp_one _ _).trans (congrArg (ψ.f (m + 1)).hom (second_slice e _ z)))
  have hE := hθ _ _ _ hz' (slice_first e hv)
  exact apply_of_eq_sub hE _ (leftRegularHom_comp_one _ θ) h₄ (leftRegularHom_comp_one
    (M := (singularChainsRep ℤ (TopCat.of (universalGSpace G)) G).X (m + 2)) v c)

/-- **The Euler class is the transgression of the orientation.** The Euler class in `Hⁿ⁺¹(BG; ℤ)`
of a free action on an oriented integral homology `n`-sphere `X` is represented by a cocycle `c`
which is the transgression, by a cochain on `EG ×_G X`, of the negative of the orientation. -/
theorem exists_cochains :
    ∃ (Φ : ((singularChains ℤ).obj (TopCat.of (borelSpace G X))).X n ⟶ A)
      (c : ((singularChains ℤ).obj (TopCat.of (classifyingSpace G))).X (n + 1) ⟶ A)
      (hc : ((singularChains ℤ).obj (TopCat.of (classifyingSpace G))).d (n + 2) (n + 1) ≫ c = 0),
      cls c hc = baseEuler K hfree hbounded h ∧ Transgresses (fun x ↦ -h.generator x) Φ c := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_pos h.positive).symm⟩
  obtain ⟨ψ, hψ⟩ := exists_singularToCellular K hfree
  let P := chainResolution G
  let H := resolution K hfree hbounded h
  let p := firstProjection G X
  let q := secondProjection G X
  obtain ⟨φ⟩ := PartialMap.nonempty P H
  have hp₀ : p.f 0 ≫ P.π.f 0 =
      (singularChainsRepAugmentation ℤ (TopCat.of (universalGSpace G × X)) G).f 0 :=
    singularChainsRepResMap_f_zero_comp_augmentation ℤ
      (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩) (φ := MonoidHom.id G) (fun _ _ => rfl)
  have h₀ : augment H ((q ≫ ψ).f 0) = p.f 0 ≫ P.π.f 0 := by
    rw [hp₀]
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun s ↦ ?_))
    refine (augment_apply K hfree hbounded h ψ hψ (q.f 0) s).trans ?_
    refine (congrArg (singularAugment ℤ _) (secondProjection_apply 0 s)).trans ?_
    refine (singularAugment_map (TopCat.ofHom ⟨Prod.snd, continuous_snd⟩) s).trans ?_
    rw [singularChainsRepAugmentation_f_zero]
    exact (LinearMap.congr_fun (singularAugmentRep_hom_toLinearMap ℤ _ G) s).symm
  have : IsCancelSMul G (universalGSpace G × X) :=
    isCancelSMul_iff_eq_one_of_smul_eq.mpr fun _ x h =>
      IsCancelSMul.eq_one_of_smul (x := x.1) (congrArg Prod.fst h)
  obtain ⟨θ, hθ, hθ'⟩ := ComplexTransgression.exists_cochain φ p (q ≫ ψ) h₀
  have hq := isQuotientCoveringMap_borelMk G X
  have hb := isQuotientCoveringMap_classifyingSpaceProj G
  obtain ⟨Φ, hΦ⟩ := exists_descend (E := TopCat.of (universalGSpace G × X))
    (p := total G X) hq (-θ)
  obtain ⟨c, hc⟩ := exists_descend (E := TopCat.of (universalGSpace G)) (p := proj G) hb
    φ.topCocycle
  have hcd : ((singularChains ℤ).obj (TopCat.of (classifyingSpace G))).d (m + 3) (m + 2) ≫ c =
      0 := by
    refine cochain_ext (E := TopCat.of (universalGSpace G)) (p := proj G) hb fun s ↦ ?_
    refine (congrArg c (map_d_apply (proj G) (m + 2) s)).trans ((hc _).trans ?_)
    refine (congrArg φ.topCocycle.hom (rep_d_apply (G := G) _ (m + 2) s).symm).trans ?_
    exact congrArg (fun g ↦ g.hom s) φ.d_topCocycle
  refine ⟨Φ, c, hcd, ?_, ?_, fun e z x v hz hv ↦ ?_⟩
  · refine Eq.trans ?_ (congrArg (toBase G (m + 2)) φ.euler_eq).symm
    rw [toBase_tateClass_eq, ← classifying_cls G c hcd φ.topCocycle φ.d_topCocycle
      fun s ↦ (hc s).symm]
    exact (ConcreteCategory.congr_hom
      (classifyingSpaceSingularCohomologyIsoGroupCohomology ℤ G ℤ (m + 2)).hom_inv_id _).symm
  · refine cochain_ext (E := TopCat.of (universalGSpace G × X)) (p := total G X) hq fun s ↦ ?_
    refine (congrArg Φ (map_d_apply (total G X) (m + 1) s)).trans ((hΦ _).trans ?_)
    refine (congrArg (-θ).hom (rep_d_apply (G := G) _ (m + 1) s).symm).trans ?_
    have h₁ : (θ.hom (((singularChainsRep ℤ (TopCat.of (universalGSpace G × X)) G).d
        (m + 2) (m + 1)).hom s) : ℤ) = -φ.topCocycle.hom ((p.f (m + 2)).hom s) :=
      congrArg (fun g ↦ g.hom s) hθ
    have h₂ : (p.f (m + 2)).hom s = ((singularChains ℤ).map (first X)).f (m + 2) s :=
      firstProjection_apply _ s
    refine (neg_eq_iff_eq_neg.2 h₁).trans
      ((congrArg φ.topCocycle.hom h₂).trans ((hc _).symm.trans ?_))
    refine congrArg c ((map_comp_apply _ _ _ _).symm.trans ?_)
    refine Eq.trans ?_ (map_comp_apply _ _ _ _)
    exact congrArg (fun g ↦ ((singularChains ℤ).map g).f (m + 2) s) (total_base X).symm
  · let a := ((singularChains ℤ).map (slice X e)).f (m + 1) z
    have h₅ : (θ.hom a : ℤ) = h.generator x - φ.topCocycle.hom v :=
      value_slice K hfree hbounded h ψ hψ θ φ.topCocycle hθ' e hz hv
    refine (congrArg Φ (map_comp_apply _ _ _ _)).trans ((hΦ a).trans ?_)
    refine (congrArg (fun t : ℤ ↦ -t) h₅).trans ?_
    rw [hc v]
    exact (neg_sub _ _).trans (sub_eq_neg_add _ _)

end Existence

end TopComb.SphereTransgression
