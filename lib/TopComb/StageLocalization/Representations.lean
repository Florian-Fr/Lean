module

public import TopComb.StageLocalization.Injectivity

/-!
# Thom classes of representations of the circle

Let `V = V_{m_1} ⊕ ⋯ ⊕ V_{m_q}` be the representation of the circle on `ℂ^q` with the weights
`m_1, …, m_q ≥ 0`, and let `c ∈ H²(BS¹; K)` be the Euler class of a Thom class of the universal line
bundle `ES¹ ×_{S¹} ℂ`. For a circle space `S` with an equivariant map to `ES¹` we construct a class
in `H^{2q}(S ×_{S¹} V, S ×_{S¹} (V ∖ 0); K)`, as the product of classes for the lines `V_{m_i}`. Its
Euler class is `m_1 ⋯ m_q c^q`, and its restriction to the fibre `V` is a class in
`H^{2q}(V, V ∖ 0; K)` that does not depend on `S`.

* `TopComb.StageLocalization.supportProd`: products of classes with support;
* `TopComb.StageLocalization.CircleRep`: the representation `V`;
* `TopComb.StageLocalization.universalThom`: the class for `S = ES¹`;
* `TopComb.StageLocalization.forget_universalThom`: it is mapped to `m_1 ⋯ m_q c^q`;
* `TopComb.StageLocalization.localClass`: the class in `H^{2q}(V, V ∖ 0; K)`;
* `TopComb.StageLocalization.supportPull_fiberIncl_universalThom`: the restriction to the fibres.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TauCeti Bundle CategoryTheory MonoidalCategory

namespace TopComb.StageLocalization

/-! ### Products and homotopies of classes with support -/

section Support

variable {K : Type} [CommRing K] {X Y₁ Y₂ Z : Type} [TopologicalSpace X] [TopologicalSpace Y₁]
  [TopologicalSpace Y₂] [TopologicalSpace Z] {A : Set X} {B₁ : Set Y₁} {B₂ : Set Y₂}

/-- **The product of classes with support.** For maps `f_i : X → Y_i` and closed subsets
`B_i ⊆ Y_i` with `f₁⁻¹(B₁) ∩ f₂⁻¹(B₂) ⊆ A` this is the product
`H^p_{B₁}(Y₁) × H^q_{B₂}(Y₂) → H^n_A(X)`, `(a, b) ↦ f₁^*a ⌣ f₂^*b`, `n = p + q`. -/
def supportProd (f₁ : C(X, Y₁)) (f₂ : C(X, Y₂)) (h₁ : IsClosed B₁) (h₂ : IsClosed B₂)
    (hA : ∀ x, f₁ x ∈ B₁ → f₂ x ∈ B₂ → x ∈ A) {p q n : ℕ} (h : p + q = n)
    (a : SupportGroup K B₁ p) (b : SupportGroup K B₂ q) : SupportGroup K A n :=
  TopCat.singularRelativeCupPullback (X := TopCat.of X) (Y₁ := TopCat.of Y₁) (Y₂ := TopCat.of Y₂) K
    (λ_ (𝟙_ (ModuleCat.{0} K))).inv (λ_ (𝟙_ (ModuleCat.{0} K))).hom (TopCat.ofHom f₁)
    (TopCat.ofHom f₂) (A₁ := B₁ᶜ) (A₂ := B₂ᶜ) h₁.isOpen_compl h₂.isOpen_compl (Z := Aᶜ)
    (fun x hx ↦ by
      by_contra hc
      simp only [mem_union, mem_preimage, mem_compl_iff, not_or, not_not] at hc
      exact hx (hA x hc.1 hc.2)) p q n h a b

/-- Forgetting supports in a product. -/
theorem forget_supportProd (f₁ : C(X, Y₁)) (f₂ : C(X, Y₂)) (h₁ : IsClosed B₁) (h₂ : IsClosed B₂)
    (hA : ∀ x, f₁ x ∈ B₁ → f₂ x ∈ B₂ → x ∈ A) {p q n : ℕ} (h : p + q = n)
    (a : SupportGroup K B₁ p) (b : SupportGroup K B₂ q) :
    forget A n (supportProd f₁ f₂ h₁ h₂ hA h a b) =
      cohomologyCup h (pull f₁ p (forget B₁ p a)) (pull f₂ q (forget B₂ q b)) :=
  TopCat.singularCohomologyπ_singularRelativeCupPullback (X := TopCat.of X) (Y₁ := TopCat.of Y₁)
    (Y₂ := TopCat.of Y₂) K (λ_ (𝟙_ (ModuleCat.{0} K))).inv (λ_ (𝟙_ (ModuleCat.{0} K))).hom
    (TopCat.ofHom f₁) (TopCat.ofHom f₂) h₁.isOpen_compl h₂.isOpen_compl _ p q n h a b

/-- Homotopic maps have the same pullback of classes with support, if the homotopy respects the
supports. -/
theorem supportPull_eq_of_homotopy {f g : C(X, Z)} {C : Set Z} (H : f.Homotopy g)
    (hH : ∀ t x, H (t, x) ∈ C → x ∈ A) (hf : ∀ x, f x ∈ C → x ∈ A) (hg : ∀ x, g x ∈ C → x ∈ A)
    (n : ℕ) (a : SupportGroup K C n) : supportPull f hf n a = supportPull g hg n a :=
  ConcreteCategory.congr_hom ((TopPair.ofSubsetHomotopy (X := TopCat.of X) (Y := TopCat.of Z)
    (g₀ := TopCat.ofHom f) (g₁ := TopCat.ofHom g) (B := Aᶜ) (B' := Cᶜ) H
      fun t x hx h ↦ hx (hH t x h)).congr_singularCohomologyMap (ModuleCat.of K K) K
        (ModuleCat.of K K) n) a

/-- Forgetting supports is bijective if the support is the whole space. -/
theorem bijective_forget_of_univ (hA : ∀ x, x ∈ A) (n : ℕ) :
    Function.Bijective (forget (K := K) A n) := by
  have : IsEmpty (TopPair.ofSubset (X := TopCat.of X) Aᶜ).snd := ⟨fun x ↦ x.2 (hA x.1)⟩
  have := TopPair.isIso_singularCohomologyπ_of_isEmpty (R := ModuleCat.of K K) (k := K)
    (M := ModuleCat.of K K) (P := TopPair.ofSubset (X := TopCat.of X) Aᶜ) n
  exact (ConcreteCategory.isIso_iff_bijective _).1 this

end Support

/-! ### Representations -/

/-- **The representation** `V_{m_1} ⊕ ⋯ ⊕ V_{m_q}` of the circle on `ℂ^q`. -/
abbrev CircleRep {q : ℕ} (m : Fin q → ℕ) : Type := ∀ i, CirclePowerRep (m i)

/-- The circle fixes the zero vector of `V_m`. -/
theorem smul_zero_powerRep (m : ℕ) (g : Circle) : g • (0 : CirclePowerRep m) = 0 :=
  mul_zero (M₀ := ℂ) _

variable {q : ℕ} (m : Fin q → ℕ)

/-- The circle fixes the zero vector of a representation. -/
theorem smul_zero_circleRep (g : Circle) : g • (0 : CircleRep m) = 0 :=
  funext fun i ↦ smul_zero_powerRep (m i) g

/-- The zero section of `S ×_{S¹} X` for a set `A` of vectors: the classes `[z, x]`, `x ∈ A`. -/
def stageSet (S : Type) [MulAction Circle S] {X : Type} [MulAction Circle X] (A : Set X) :
    Set (Stage S X) :=
  {w | ∃ z : S × X, z.2 ∈ A ∧ stageMk z = w}

/-- Membership in the subset of an invariant set `A`. -/
theorem stageMk_mem_stageSet {S : Type} [MulAction Circle S] {X : Type} [MulAction Circle X]
    {A : Set X}
    (hA : ∀ (g : Circle) x, x ∈ A → g • x ∈ A) {z : S × X} :
    stageMk z ∈ stageSet S A ↔ z.2 ∈ A := by
  refine ⟨?_, fun h ↦ ⟨z, h, rfl⟩⟩
  rintro ⟨w, hw, h⟩
  obtain ⟨g, hg⟩ := Quotient.exact h
  have h₂ : g • z.2 = w.2 := congrArg Prod.snd hg
  have := hA g⁻¹ _ hw
  rwa [← h₂, inv_smul_smul] at this

/-- The subset of a closed invariant set is closed. -/
theorem isClosed_stageSet {S : Type} [TopologicalSpace S] [MulAction Circle S] {X : Type}
    [TopologicalSpace X] [MulAction Circle X] {A : Set X}
    (hA : ∀ (g : Circle) x, x ∈ A → g • x ∈ A) (h : IsClosed A) : IsClosed (stageSet S A) := by
  refine isQuotientMap_quotient_mk'.isClosed_preimage.1 ?_
  have e : (Quotient.mk (orbitRel Circle (S × X))) ⁻¹' stageSet S A = Prod.snd ⁻¹' A :=
    Set.ext fun _ ↦ stageMk_mem_stageSet hA
  exact e ▸ h.preimage continuous_snd

/-- The subset of an open invariant set is open. -/
theorem isOpen_stageSet {S : Type} [TopologicalSpace S] [MulAction Circle S] {X : Type}
    [TopologicalSpace X] [MulAction Circle X] {A : Set X}
    (hA : ∀ (g : Circle) x, x ∈ A → g • x ∈ A) (h : IsOpen A) : IsOpen (stageSet S A) := by
  refine isQuotientMap_quotient_mk'.isOpen_preimage.1 ?_
  have e : (Quotient.mk (orbitRel Circle (S × X))) ⁻¹' stageSet S A = Prod.snd ⁻¹' A :=
    Set.ext fun _ ↦ stageMk_mem_stageSet hA
  exact e ▸ h.preimage continuous_snd

/-- The zero vector is an invariant subset. -/
theorem smul_mem_zero_circleRep (g : Circle) (v : CircleRep m)
    (hv : v ∈ ({0} : Set (CircleRep m))) :
    g • v ∈ ({0} : Set (CircleRep m)) := by
  rw [mem_singleton_iff] at hv ⊢
  rw [hv, smul_zero_circleRep]

/-- The zero vector is an invariant subset of `V_m`. -/
theorem smul_mem_zero_powerRep (m : ℕ) (g : Circle) (v : CirclePowerRep m)
    (hv : v ∈ ({0} : Set (CirclePowerRep m))) : g • v ∈ ({0} : Set (CirclePowerRep m)) := by
  rw [mem_singleton_iff] at hv ⊢
  rw [hv, smul_zero_powerRep]

/-! ### The lines -/

/-- The projection `ES¹ ×_{S¹} X → BS¹`. -/
abbrev universalProj (X : Type) [TopologicalSpace X] [MulAction Circle X] :
    C(Stage (MilnorJoin Circle) X, MilnorJoin.Base Circle) :=
  stageProj (ContinuousMap.id (MilnorJoin Circle)) (fun _ _ ↦ rfl) X

/-- The map from `ES¹ ×_{S¹} V_m` to the total space of the line bundle `L_m` over `BS¹`. -/
def lineMap (m : ℕ) : C(Stage (MilnorJoin Circle) (CirclePowerRep m),
    TotalSpace ℂ (universalNumeration.powerLine m).Fiber) :=
  ⟨Quotient.lift (universalNumeration.toLine m) (by
    rintro z w ⟨g, rfl⟩
    exact universalNumeration.toLine_smul m g w),
  (universalNumeration.continuous_toLine m).quotient_lift _⟩

/-- The line map maps nonzero vectors to nonzero vectors. -/
theorem lineMap_ne_zero (m : ℕ) (w : Stage (MilnorJoin Circle) (CirclePowerRep m))
    (hw : w ∉ stageSet (MilnorJoin Circle) ({0} : Set (CirclePowerRep m))) :
    (lineMap m w).2 ≠ 0 := by
  induction w using Quotient.inductionOn with | _ z
  exact mul_ne_zero (M₀ := ℂ) (Circle.coe_ne_zero _) fun h ↦ hw ⟨z, h, rfl⟩

/-- The line map as a map to the pair of the total space and the nonzero vectors. -/
theorem lineMap_mapsTo (m : ℕ) : MapsTo (TopCat.ofHom (lineMap m))
    ((stageSet (MilnorJoin Circle) ({0} : Set (CirclePowerRep m)))ᶜ :
      Set (TopCat.of (Stage (MilnorJoin Circle) (CirclePowerRep m))))
    (zeroSectionCompl ℂ (universalNumeration.powerLine m).Fiber) := fun x hx ↦
  mem_zeroSectionCompl.2 (lineMap_ne_zero m x hx)

variable {K : Type} [CommRing K]

/-- If `c` is an Euler class of the universal line, then `m c` is an Euler class of its `m`-th
power. -/
theorem isLineEulerClass_smul {c : CohomologyGroup K (TopCat.of (MilnorJoin.Base Circle)) 2}
    (hc : universalNumeration.IsLineEulerClass 1 c) (m : ℕ) :
    universalNumeration.IsLineEulerClass m (m • c) := by
  have h := hc.pullback_pow universalNumeration
    (MilnorJoin.mapHom ((ContinuousMonoidHom.id Circle) ^ m)) m
    (fun g x ↦ by rw [MilnorJoin.mapHom_smul, ContinuousMonoidHom.pow_apply]; rfl)
    (classifyingMap ((ContinuousMonoidHom.id Circle) ^ m))
    fun _ ↦ rfl
  rw [mul_one] at h
  obtain ⟨a, ha⟩ := (bijective_smul_circleChernPow K 1).2 c
  have h₁ : circleChernPow K 1 = circleChern K := cohomologyCup_one_left _ _
  have ha' : a • circleChern K = c := by rw [← h₁]; exact ha
  have h' := characterChern_pow K (ContinuousMonoidHom.id Circle) m
  rw [characterChern_id] at h'
  have e : pull (classifyingMap ((ContinuousMonoidHom.id Circle) ^ m)) 2 c = m • c := by
    rw [← ha', map_smul, smul_comm]
    exact congrArg (a • ·) h'
  exact e ▸ h

variable {c : CohomologyGroup K (TopCat.of (MilnorJoin.Base Circle)) 2}
  (hc : universalNumeration.IsLineEulerClass 1 c)

/-- The Thom class of `ES¹ ×_{S¹} V_m` with the Euler class `m c`. -/
def lineThom (m : ℕ) :
    SupportGroup K (stageSet (MilnorJoin Circle) ({0} : Set (CirclePowerRep m))) 2 :=
  TopPair.singularCohomologyMap
    (TopPair.ofSubsetMap (TopCat.ofHom (lineMap m)) (lineMap_mapsTo m)) 2
    (isLineEulerClass_smul hc m).choose

/-- The class of the line is mapped to `m c`. -/
theorem forget_lineThom (m : ℕ) :
    forget _ 2 (lineThom hc m) = (m : K) • pull (universalProj (CirclePowerRep m)) 2 c := by
  have h := (isLineEulerClass_smul hc m).choose_spec.2
  rw [eulerOf, eulerClass_def, ConcreteCategory.comp_apply] at h
  have e₁ := TopPair.singularCohomologyπ_singularCohomologyMap_ofSubsetMap (R := ModuleCat.of K K)
    (k := K) (M := ModuleCat.of K K) (TopCat.ofHom (lineMap m)) (lineMap_mapsTo m) 2
    (isLineEulerClass_smul hc m).choose
  refine Eq.trans e₁ ?_
  rw [Nat.cast_smul_eq_nsmul, ← map_nsmul]
  have e₂ := thomPairProj_zeroSection (F := ℂ) (E := (universalNumeration.powerLine m).Fiber)
    (M := ModuleCat.of K K) 2
    ((thomPair ℂ (universalNumeration.powerLine m).Fiber).singularCohomologyπ (ModuleCat.of K K) K
      (ModuleCat.of K K) 2 (isLineEulerClass_smul hc m).choose)
  let ρ : C(TotalSpace ℂ (universalNumeration.powerLine m).Fiber, MilnorJoin.Base Circle) :=
    ⟨TotalSpace.proj, FiberBundle.continuous_proj ℂ (universalNumeration.powerLine m).Fiber⟩
  have e₃ : universalProj (CirclePowerRep m) = ρ.comp (lineMap m) :=
    ContinuousMap.ext fun w ↦ Quotient.inductionOn w fun _ ↦ rfl
  rw [e₃, pull_comp]
  rw [h] at e₂
  refine congrArg (pull (lineMap m) 2) (e₂.symm.trans ?_)
  exact ConcreteCategory.congr_hom (congrArg (fun f ↦ TopCat.singularCohomologyMap
    (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) f 2)
      (thomPairProj_def ℂ (universalNumeration.powerLine m).Fiber)) (m • c)

/-! ### Products of lines -/

variable (c) in
/-- The power `c^k ∈ H^{2k}(BS¹; K)`. -/
def classPow : ∀ k : ℕ, CohomologyGroup K (TopCat.of (MilnorJoin.Base Circle)) (2 * k)
  | 0 => cohomologyOne
  | k + 1 => cohomologyCup (rfl : 2 * k + 2 = 2 * (k + 1)) (classPow k) c

/-- The projection to the first `q` coordinates. -/
def initMap {q : ℕ} (m : Fin (q + 1) → ℕ) :
    C(CircleRep m, CircleRep fun i : Fin q ↦ m i.castSucc) :=
  ⟨fun v i ↦ v i.castSucc, by fun_prop⟩

/-- The projection to the last coordinate. -/
def lastMap {q : ℕ} (m : Fin (q + 1) → ℕ) : C(CircleRep m, CirclePowerRep (m (Fin.last q))) :=
  ⟨fun v ↦ v (Fin.last q), by fun_prop⟩

/-- The projection to the first `q` coordinates is equivariant. -/
theorem initMap_smul {q : ℕ} (m : Fin (q + 1) → ℕ) (g : Circle) (v : CircleRep m) :
    initMap m (g • v) = g • initMap m v := rfl

/-- The projection to the last coordinate is equivariant. -/
theorem lastMap_smul {q : ℕ} (m : Fin (q + 1) → ℕ) (g : Circle) (v : CircleRep m) :
    lastMap m (g • v) = g • lastMap m v := rfl

/-- A vector is zero if its first `q` coordinates and its last coordinate are zero. -/
theorem mem_stageSet_zero_of_init_last {q : ℕ} (m : Fin (q + 1) → ℕ)
    (w : Stage (MilnorJoin Circle) (CircleRep m))
    (h₁ : stageMap _ (initMap m) (initMap_smul m) w ∈
      stageSet (MilnorJoin Circle) ({0} : Set (CircleRep fun i : Fin q ↦ m i.castSucc)))
    (h₂ : stageMap _ (lastMap m) (lastMap_smul m) w ∈
      stageSet (MilnorJoin Circle) ({0} : Set (CirclePowerRep (m (Fin.last q))))) :
    w ∈ stageSet (MilnorJoin Circle) ({0} : Set (CircleRep m)) := by
  induction w using Quotient.inductionOn with | _ z
  have h₁' := (stageMk_mem_stageSet (smul_mem_zero_circleRep _)).1 h₁
  have h₂' := (stageMk_mem_stageSet (smul_mem_zero_powerRep _)).1 h₂
  refine (stageMk_mem_stageSet (smul_mem_zero_circleRep m)).2 (funext fun i ↦ ?_)
  induction i using Fin.lastCases with
  | last => exact h₂'
  | cast i => exact congrFun h₁' i

/-- **The Thom class of** `ES¹ ×_{S¹} V`, `V = V_{m_1} ⊕ ⋯ ⊕ V_{m_q}`: the product of the classes of
the lines `V_{m_i}`. -/
def universalThom : ∀ {q : ℕ} (m : Fin q → ℕ),
    SupportGroup K (stageSet (MilnorJoin Circle) ({0} : Set (CircleRep m))) (2 * q)
  | 0, _ => (bijective_forget_of_univ (K := K) (fun w ↦ Quotient.inductionOn w fun z ↦
      ⟨z, funext fun i ↦ i.elim0, rfl⟩) 0).2 cohomologyOne |>.choose
  | q + 1, m => supportProd (stageMap _ (initMap m) (initMap_smul m))
      (stageMap _ (lastMap m) (lastMap_smul m))
      (isClosed_stageSet (smul_mem_zero_circleRep _) isClosed_singleton)
      (isClosed_stageSet (smul_mem_zero_powerRep _) isClosed_singleton)
      (mem_stageSet_zero_of_init_last m) (rfl : 2 * q + 2 = 2 * (q + 1))
      (universalThom fun i : Fin q ↦ m i.castSucc) (lineThom hc (m (Fin.last q)))

/-- **The Euler class of a representation**: the Thom class of `V_{m_1} ⊕ ⋯ ⊕ V_{m_q}` is mapped to
`m_1 ⋯ m_q c^q`. -/
theorem forget_universalThom {q : ℕ} (m : Fin q → ℕ) :
    forget _ (2 * q) (universalThom hc m) =
      (∏ i, (m i : K)) • pull (universalProj (CircleRep m)) (2 * q) (classPow c q) := by
  induction q with
  | zero =>
    refine ((bijective_forget_of_univ (K := K) (fun w ↦ Quotient.inductionOn w fun z ↦
      ⟨z, funext fun i ↦ i.elim0, rfl⟩) 0).2 cohomologyOne).choose_spec.trans ?_
    rw [Fin.prod_univ_zero, one_smul]
    exact (cohomologyMap_one _).symm
  | succ q ih =>
    refine (forget_supportProd _ _ _ _ _ _ _ _).trans ?_
    have e₁ : pull (stageMap (MilnorJoin Circle) (initMap m) (initMap_smul m)) (2 * q)
        (pull (universalProj _) (2 * q) (classPow c q)) =
          pull (universalProj (CircleRep m)) (2 * q) (classPow c q) :=
      (pull_comp _ _ _ _).symm.trans
        (congrArg (fun f ↦ pull f (2 * q) (classPow c q)) (stageProj_comp_stageMap _ _ _ _))
    have e₂ : pull (stageMap (MilnorJoin Circle) (lastMap m) (lastMap_smul m)) 2
        (pull (universalProj _) 2 c) = pull (universalProj (CircleRep m)) 2 c :=
      (pull_comp _ _ _ _).symm.trans
        (congrArg (fun f ↦ pull f 2 c) (stageProj_comp_stageMap _ _ _ _))
    rw [ih, forget_lineThom, map_smul, map_smul, map_smul, LinearMap.smul_apply, map_smul,
      smul_smul, Fin.prod_univ_castSucc, e₁, e₂]
    exact congrArg _ (pull_cup (universalProj (CircleRep m)) (rfl : 2 * q + 2 = 2 * (q + 1))
      (classPow c q) c).symm

/-! ### The restriction to the fibres -/

/-- The fibre inclusions respect the zero sections. -/
theorem fiberIncl_mem_stageSet {S : Type} [TopologicalSpace S] [MulAction Circle S] (z : S)
    (v : CircleRep m) (hv : fiberIncl (CircleRep m) z v ∈ stageSet S ({0} : Set (CircleRep m))) :
    v ∈ ({0} : Set (CircleRep m)) :=
  (stageMk_mem_stageSet (smul_mem_zero_circleRep m)).1 hv

/-- A point of `ES¹`. -/
def joinPoint : MilnorJoin Circle :=
  have : ContractibleSpace (MilnorJoin Circle) := Lashof.contractible Circle
  Classical.arbitrary _

/-- **The local class** in `H^{2q}(V, V ∖ 0; K)` of the representation `V = V_{m_1} ⊕ ⋯ ⊕ V_{m_q}`:
the restriction of the Thom class of `ES¹ ×_{S¹} V` to a fibre. -/
def localClass : SupportGroup K ({0} : Set (CircleRep m)) (2 * q) :=
  supportPull (fiberIncl (CircleRep m) joinPoint) (fiberIncl_mem_stageSet m joinPoint) (2 * q)
    (universalThom hc m)

/-- The restrictions of the Thom class to all fibres agree. -/
theorem supportPull_fiberIncl_universalThom (z : MilnorJoin Circle) :
    supportPull (fiberIncl (CircleRep m) z) (fiberIncl_mem_stageSet m z) (2 * q)
      (universalThom hc m) = localClass m hc := by
  have : ContractibleSpace (MilnorJoin Circle) := Lashof.contractible Circle
  obtain ⟨γ⟩ := PathConnectedSpace.joined z (joinPoint : MilnorJoin Circle)
  let H : (fiberIncl (CircleRep m) z).Homotopy (fiberIncl (CircleRep m) joinPoint) :=
    { toFun := fun x ↦ stageMk (γ x.1, x.2)
      continuous_toFun := continuous_quotient_mk'.comp
        ((γ.continuous.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := fun v ↦ by
        change stageMk (γ 0, v) = stageMk (z, v)
        rw [γ.source]
      map_one_left := fun v ↦ by
        change stageMk (γ 1, v) = stageMk (joinPoint, v)
        rw [γ.target] }
  exact supportPull_eq_of_homotopy H
    (fun t v hv ↦ (stageMk_mem_stageSet (smul_mem_zero_circleRep m)).1 hv) _ _ _ _

end TopComb.StageLocalization
