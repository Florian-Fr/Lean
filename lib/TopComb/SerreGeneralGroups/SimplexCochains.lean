module

public import TauCeti.AlgebraicTopology.SimplicialSet.Cochains.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
public import TopComb.SerreSecondPage.CocycleClasses
public import TopComb.SerreSecondPage.RelativeSimplices
public import TauCeti.AlgebraicTopology.Cohomology.Relative

/-!
# Cochains of simplicial sets as functions on simplices

Let `k` be a commutative ring. The cochains of degree `n` of a simplicial set `K` with values in `k`
are functions on the `n`-simplices of `K`, with the coboundary `TopComb.simplexCobd`, the
alternating sum of the values on the faces. The cochains of a pair `P` of simplicial sets are the
functions that vanish on the simplices of the subcomplex (`TopComb.relValues`,
`TopComb.exists_relValues_eq`).

* `TopComb.chainEval`: the value of a function on a chain;
* `TopComb.IsRelCobd`: a function is the coboundary of a function that vanishes on a given set of
  simplices;
* `TopComb.isRelCobd_of_contraction`: if a homotopy from the identity to a map into a subcomplex
  preserves the subcomplex, every cocycle that vanishes on the subcomplex is such a coboundary.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex

namespace TopComb

variable {k : Type} [CommRing k]

local notation "kk" => ModuleCat.of k k

/-! ### The coboundary of functions on simplices -/

section Functions

variable {K L : SSet.{0}} {n : ℕ}

/-- The coboundary of a function on the `n`-simplices: the alternating sum over the faces. -/
def simplexCobd (K : SSet.{0}) (n : ℕ) : (K _⦋n⦌ → k) →ₗ[k] (K _⦋n + 1⦌ → k) where
  toFun φ σ := ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • φ (K.δ i σ)
  map_add' φ ψ := by
    funext σ
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' a φ := by
    funext σ
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _

theorem simplexCobd_apply (φ : K _⦋n⦌ → k) (σ : K _⦋n + 1⦌) :
    simplexCobd K n φ σ = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • φ (K.δ i σ) := rfl

theorem simplexCobd_comp (f : K ⟶ L) (φ : L _⦋n⦌ → k) :
    simplexCobd K n (φ ∘ f.app (op ⦋n⦌)) = simplexCobd L n φ ∘ f.app (op ⦋n + 1⦌) := by
  funext σ
  simp only [simplexCobd_apply, Function.comp_apply]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (fun x ↦ (-1 : ℤ) ^ (i : ℕ) • φ x)
    (SSet.δ_naturality_apply f i σ)

/-- The value of a function on simplices on a chain with coefficients in `k`. -/
def chainEval (φ : K _⦋n⦌ → k) (c : kk ⟶ (K.chainComplex kk).X n) : k :=
  (c ≫ (cochainValuesEquiv k kk K n).symm φ) (1 : k)

@[simp]
theorem chainEval_ι (φ : K _⦋n⦌ → k) (σ : K _⦋n⦌) :
    chainEval φ (K.ιChainComplex σ) = φ σ := by
  rw [chainEval, ModuleCat.comp_apply, cochainValuesEquiv_symm_apply, one_smul]

theorem chainEval_add (φ : K _⦋n⦌ → k) (c c' : kk ⟶ (K.chainComplex kk).X n) :
    chainEval φ (c + c') = chainEval φ c + chainEval φ c' := by
  rw [chainEval, Preadditive.add_comp]
  rfl

theorem chainEval_zsmul (φ : K _⦋n⦌ → k) (a : ℤ) (c : kk ⟶ (K.chainComplex kk).X n) :
    chainEval φ (a • c) = a • chainEval φ c := by
  rw [chainEval, Preadditive.zsmul_comp]
  rfl

theorem chainEval_sum {ι : Type*} (s : Finset ι) (φ : K _⦋n⦌ → k)
    (c : ι → (kk ⟶ (K.chainComplex kk).X n)) :
    chainEval φ (∑ i ∈ s, c i) = ∑ i ∈ s, chainEval φ (c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, chainEval, zero_comp]; rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, chainEval_add, ih]

theorem chainEval_fun_add (φ ψ : K _⦋n⦌ → k) (c : kk ⟶ (K.chainComplex kk).X n) :
    chainEval (φ + ψ) c = chainEval φ c + chainEval ψ c := by
  rw [chainEval, map_add, Preadditive.comp_add]
  rfl

theorem chainEval_fun_smul (a : k) (φ : K _⦋n⦌ → k) (c : kk ⟶ (K.chainComplex kk).X n) :
    chainEval (a • φ) c = a • chainEval φ c := by
  have h : (cochainValuesEquiv k kk K n).symm (a • φ) =
      a • (cochainValuesEquiv k kk K n).symm φ := by
    simpa only [coe_cochainValuesLinearEquiv_symm] using
      (cochainValuesLinearEquiv k kk K n).symm.map_smul a φ
  rw [chainEval, h, Linear.comp_smul]
  rfl

theorem chainEval_comp {m : ℕ} (φ : K _⦋n⦌ → k) (ψ : L _⦋m⦌ → k)
    (g : (L.chainComplex kk).X m ⟶ (K.chainComplex kk).X n)
    (h : ∀ σ, chainEval φ (L.ιChainComplex σ ≫ g) = ψ σ) (c : kk ⟶ (L.chainComplex kk).X m) :
    chainEval φ (c ≫ g) = chainEval ψ c := by
  have h₁ : g ≫ (cochainValuesEquiv k kk K n).symm φ = (cochainValuesEquiv k kk L m).symm ψ := by
    refine (cochainValuesEquiv k kk L m).injective ?_
    rw [LinearEquiv.apply_symm_apply]
    funext σ
    rw [cochainValuesEquiv_apply, ← h σ, chainEval, Category.assoc]
    rfl
  rw [chainEval, Category.assoc, h₁]
  rfl

theorem chainEval_map (f : L ⟶ K) (φ : K _⦋n⦌ → k) (c : kk ⟶ (L.chainComplex kk).X n) :
    chainEval φ (c ≫ (chainComplexMap f kk).f n) = chainEval (φ ∘ f.app (op ⦋n⦌)) c :=
  chainEval_comp _ _ _ (fun σ ↦ by rw [ι_chainComplexMap_f, chainEval_ι]; rfl) c

theorem chainEval_d (φ : K _⦋n⦌ → k) (c : kk ⟶ (K.chainComplex kk).X (n + 1)) :
    chainEval φ (c ≫ (K.chainComplex kk).d (n + 1) n) = chainEval (simplexCobd K n φ) c :=
  chainEval_comp _ _ _ (fun σ ↦ by
    rw [ιChainComplex_d, chainEval_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [chainEval_zsmul, chainEval_ι]) c

theorem chainEval_eq_zero {φ : K _⦋n⦌ → k} (h : ∀ σ, φ σ = 0) (c : kk ⟶ (K.chainComplex kk).X n) :
    chainEval φ c = 0 := by
  rw [show φ = 0 from funext h, chainEval, map_zero, comp_zero]
  rfl

theorem simplexCobd_simplexCobd (φ : K _⦋n⦌ → k) :
    simplexCobd K (n + 1) (simplexCobd K n φ) = 0 := by
  funext σ
  rw [← chainEval_ι (simplexCobd K (n + 1) (simplexCobd K n φ)), ← chainEval_d, ← chainEval_d,
    Category.assoc, HomologicalComplex.d_comp_d, comp_zero]
  exact chainEval_zero φ
where
  chainEval_zero (φ : K _⦋n⦌ → k) : chainEval φ (0 : kk ⟶ _) = 0 := by
    rw [chainEval, zero_comp]
    rfl

/-- The function `φ` vanishes on the simplices of a subcomplex. -/
def VanishesOn (S : K.Subcomplex) (φ : K _⦋n⦌ → k) : Prop :=
  ∀ σ ∈ S.obj (op ⦋n⦌), φ σ = 0

theorem VanishesOn.cobd {S : K.Subcomplex} {φ : K _⦋n⦌ → k} (h : VanishesOn S φ) :
    VanishesOn S (simplexCobd K n φ) := fun σ hσ ↦ by
  rw [simplexCobd_apply]
  exact Finset.sum_eq_zero fun i _ ↦
    (congrArg _ (h _ (S.map (SimplexCategory.δ i).op hσ))).trans (smul_zero _)

theorem VanishesOn.add {S : K.Subcomplex} {φ ψ : K _⦋n⦌ → k} (h : VanishesOn S φ)
    (h' : VanishesOn S ψ) : VanishesOn S (φ + ψ) := fun σ hσ ↦ by
  rw [Pi.add_apply, h σ hσ, h' σ hσ, add_zero]

theorem VanishesOn.sub {S : K.Subcomplex} {φ ψ : K _⦋n⦌ → k} (h : VanishesOn S φ)
    (h' : VanishesOn S ψ) : VanishesOn S (φ - ψ) := fun σ hσ ↦ by
  rw [Pi.sub_apply, h σ hσ, h' σ hσ, sub_zero]

theorem VanishesOn.smul {S : K.Subcomplex} {φ : K _⦋n⦌ → k} (h : VanishesOn S φ) (a : k) :
    VanishesOn S (a • φ) := fun σ hσ ↦ by
  rw [Pi.smul_apply, h σ hσ, smul_zero]

theorem VanishesOn.mono {S S' : K.Subcomplex} {φ : K _⦋n⦌ → k} (h : VanishesOn S φ)
    (hS : S' ≤ S) : VanishesOn S' φ := fun σ hσ ↦ h σ (hS _ hσ)

/-- The function `φ` is the coboundary of a function that vanishes on a subcomplex; in degree zero,
`φ = 0`. -/
def IsRelCobd (S : K.Subcomplex) {n : ℕ} (φ : K _⦋n⦌ → k) : Prop :=
  match n, φ with
  | 0, φ => φ = 0
  | n + 1, φ => ∃ w : K _⦋n⦌ → k, VanishesOn S w ∧ simplexCobd K n w = φ

theorem isRelCobd_zero (S : K.Subcomplex) : IsRelCobd S (0 : K _⦋n⦌ → k) := by
  cases n with
  | zero => exact rfl
  | succ n => exact ⟨0, fun _ _ ↦ rfl, map_zero _⟩

theorem IsRelCobd.add {S : K.Subcomplex} {φ ψ : K _⦋n⦌ → k} (h : IsRelCobd S φ)
    (h' : IsRelCobd S ψ) : IsRelCobd S (φ + ψ) := by
  cases n with
  | zero => rw [show φ = 0 from h, show ψ = 0 from h', add_zero]; exact rfl
  | succ n =>
    obtain ⟨w, hw, rfl⟩ := h
    obtain ⟨w', hw', rfl⟩ := h'
    exact ⟨w + w', hw.add hw', map_add _ _ _⟩

theorem IsRelCobd.smul {S : K.Subcomplex} {φ : K _⦋n⦌ → k} (h : IsRelCobd S φ) (a : k) :
    IsRelCobd S (a • φ) := by
  cases n with
  | zero => rw [show φ = 0 from h, smul_zero]; exact rfl
  | succ n =>
    obtain ⟨w, hw, rfl⟩ := h
    exact ⟨a • w, hw.smul a, map_smul _ _ _⟩

theorem IsRelCobd.neg {S : K.Subcomplex} {φ : K _⦋n⦌ → k} (h : IsRelCobd S φ) :
    IsRelCobd S (-φ) := by
  rw [← neg_one_smul k]
  exact h.smul _

theorem IsRelCobd.sub {S : K.Subcomplex} {φ ψ : K _⦋n⦌ → k} (h : IsRelCobd S φ)
    (h' : IsRelCobd S ψ) : IsRelCobd S (φ - ψ) := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

theorem IsRelCobd.zsmul {S : K.Subcomplex} {φ : K _⦋n⦌ → k} (h : IsRelCobd S φ) (a : ℤ) :
    IsRelCobd S (a • φ) := by
  rw [← Int.cast_smul_eq_zsmul k]
  exact h.smul _

theorem IsRelCobd.vanishesOn {S : K.Subcomplex} {φ : K _⦋n⦌ → k} (h : IsRelCobd S φ) :
    VanishesOn S φ := by
  cases n with
  | zero => rw [show φ = 0 from h]; exact fun _ _ ↦ rfl
  | succ n =>
    obtain ⟨w, hw, rfl⟩ := h
    exact hw.cobd

theorem IsRelCobd.comp {S : K.Subcomplex} {T : L.Subcomplex} {φ : K _⦋n⦌ → k} (h : IsRelCobd S φ)
    (f : L ⟶ K) (hf : T ≤ S.preimage f) : IsRelCobd T (φ ∘ f.app (op ⦋n⦌)) := by
  cases n with
  | zero => rw [show φ = 0 from h]; exact rfl
  | succ n =>
    obtain ⟨w, hw, rfl⟩ := h
    exact ⟨w ∘ f.app _, fun σ hσ ↦ hw _ (hf _ hσ), simplexCobd_comp f w⟩

/-! ### Contractions -/

/-- The prism operator of a homotopy on functions. -/
theorem chainEval_homotopy {f g : K ⟶ L} (H : SSet.Homotopy f g) (φ : L _⦋n + 1⦌ → k)
    (σ : K _⦋n⦌) : chainEval φ (K.ιChainComplex σ ≫ (H.chainComplexMap kk).hom n (n + 1)) =
      -∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • φ (H.toSimplicialObjectHomotopy.h i σ) := by
  have h : (H.chainComplexMap kk).hom n (n + 1) = -∑ i : Fin (n + 1), ((-1 : ℤ) ^ (i : ℕ)) •
      (H.toSimplicialObjectHomotopy.whiskerRight (sigmaConst.obj kk)).h i :=
    SimplicialObject.Homotopy.ToChainHomotopy.hom_eq _ n
  rw [h, Preadditive.comp_neg, ← neg_one_zsmul, chainEval_zsmul, neg_one_zsmul,
    Preadditive.comp_sum, chainEval_sum]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [Preadditive.comp_zsmul, chainEval_zsmul]
  refine congrArg _ ((congrArg (chainEval φ) ?_).trans (chainEval_ι φ _))
  exact (Sigma.ι_comp_map' _ _ σ).trans (Category.id_comp _)

/-- **Contractions.** Let `H` be a homotopy between a self-map `g` of `K` and the identity. If `H`
preserves the subcomplex `S` and `g` maps `K` to `S`, every cocycle that vanishes on `S` is the
coboundary of a function that vanishes on `S`. -/
theorem isRelCobd_of_contraction {S : K.Subcomplex} {g : K ⟶ K} (H : SSet.Homotopy g (𝟙 K))
    (hg : ∀ (n : ℕ) (σ : K _⦋n⦌), g.app _ σ ∈ S.obj (op ⦋n⦌))
    (hH : ∀ (n : ℕ) (z : (K ⊗ Δ[1]) _⦋n⦌), z.1 ∈ S.obj (op ⦋n⦌) → H.h.app _ z ∈ S.obj (op ⦋n⦌))
    {φ : K _⦋n⦌ → k} (hφ : VanishesOn S φ) (hd : simplexCobd K n φ = 0) : IsRelCobd S φ := by
  have hcomm (σ : K _⦋n⦌) := congrArg (fun u ↦ chainEval φ (K.ιChainComplex σ ≫ u))
    ((H.chainComplexMap kk).comm n)
  have h₁ (σ : K _⦋n⦌) : chainEval φ (K.ιChainComplex σ ≫ (chainComplexMap g kk).f n) = 0 := by
    rw [ι_chainComplexMap_f, chainEval_ι, hφ _ (hg n σ)]
  have h₂ (σ : K _⦋n⦌) :
      chainEval φ (K.ιChainComplex σ ≫ (chainComplexMap (𝟙 K) kk).f n) = φ σ := by
    rw [ι_chainComplexMap_f, chainEval_ι]
    rfl
  have h₃ (σ : K _⦋n⦌) : chainEval φ (K.ιChainComplex σ ≫
      prevD n (H.chainComplexMap kk).hom) = 0 := by
    rw [Homotopy.prevD_chainComplex, ← Category.assoc, chainEval_d, hd]
    exact chainEval_eq_zero (fun _ ↦ rfl) _
  cases n with
  | zero =>
    funext σ
    have h := hcomm σ
    rw [h₁, Preadditive.comp_add, Preadditive.comp_add, chainEval_add, chainEval_add, h₂, h₃,
      Homotopy.dNext_zero_chainComplex, comp_zero, chainEval, zero_comp, add_zero] at h
    exact (h.trans (zero_add _)).symm
  | succ n =>
    let w : K _⦋n⦌ → k := fun σ ↦
      ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • φ (H.toSimplicialObjectHomotopy.h i σ)
    refine ⟨w, fun σ hσ ↦ Finset.sum_eq_zero fun i _ ↦ ?_, funext fun σ ↦ ?_⟩
    · refine (congrArg _ (hφ _ (hH _ _ ?_))).trans (smul_zero _)
      exact S.map _ hσ
    · have h := hcomm σ
      have h₄ : chainEval φ (K.ιChainComplex σ ≫ dNext (n + 1) (H.chainComplexMap kk).hom) =
          -simplexCobd K n w σ := by
        rw [Homotopy.dNext_succ_chainComplex, ← Category.assoc,
          chainEval_comp φ (-w) _ (fun τ ↦ chainEval_homotopy H φ τ), chainEval_d, chainEval_ι,
          map_neg]
        rfl
      rw [h₁, Preadditive.comp_add, Preadditive.comp_add, chainEval_add, chainEval_add, h₂, h₃,
        h₄, add_zero] at h
      exact (neg_add_eq_zero.1 h.symm)

end Functions

/-! ### Relative cochains -/

section Relative

variable (k) in
/-- The complex of relative cochains of a pair of simplicial sets with values in `k`. -/
abbrev relCochains (P : SSetPair.{0}) : CochainComplex (ModuleCat.{0} k) ℕ :=
  (P.chainComplex kk).linearYonedaObj k kk

variable {P Q : SSetPair.{0}} {n : ℕ}

/-- The subcomplex of a pair of simplicial sets. -/
abbrev pairSub (P : SSetPair.{0}) : P.right.Subcomplex := Subcomplex.range P.hom

theorem mem_pairSub {σ : P.right _⦋n⦌} :
    σ ∈ (pairSub P).obj (op ⦋n⦌) ↔ σ ∈ Set.range (P.hom.app (op ⦋n⦌)) := by
  simp

/-- The values of a relative cochain on the simplices of the ambient simplicial set. -/
def relValues (P : SSetPair.{0}) (n : ℕ) : (relCochains k P).X n →ₗ[k] (P.right _⦋n⦌ → k) where
  toFun x σ := (simplexGen kk P σ ≫ (show (P.chainComplex kk).X n ⟶ kk from x)) (1 : k)
  map_add' x y := by
    funext σ
    exact congrArg (fun u : kk ⟶ kk ↦ u (1 : k)) (Preadditive.comp_add _ _ _ (simplexGen kk P σ)
      (show (P.chainComplex kk).X n ⟶ kk from x) (show (P.chainComplex kk).X n ⟶ kk from y))
  map_smul' a x := by
    funext σ
    exact congrArg (fun u : kk ⟶ kk ↦ u (1 : k)) (Linear.comp_smul _ _ _ (simplexGen kk P σ) a
      (show (P.chainComplex kk).X n ⟶ kk from x))

theorem relValues_apply (x : (P.chainComplex kk).X n ⟶ kk) (σ : P.right _⦋n⦌) :
    relValues P n x σ = (simplexGen kk P σ ≫ x) (1 : k) := rfl

theorem relValues_injective : Function.Injective (relValues (k := k) P n) := by
  intro x y h
  refine relativeChain_hom_ext (P := P) fun σ ↦ ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  exact congrFun h σ

theorem vanishesOn_relValues (x : (relCochains k P).X n) :
    VanishesOn (pairSub P) (relValues P n x) := fun σ hσ ↦ by
  have h : simplexGen kk P σ = 0 := simplexGen_eq_zero kk (mem_pairSub.1 hσ)
  change (simplexGen kk P σ ≫ _) (1 : k) = 0
  rw [h, zero_comp]
  rfl

theorem exists_relValues_eq {φ : P.right _⦋n⦌ → k} (hφ : VanishesOn (pairSub P) φ) :
    ∃ x : (relCochains k P).X n, relValues P n x = φ := by
  refine ⟨relativeDesc (fun σ ↦ ModuleCat.ofHom (LinearMap.toSpanSingleton k k (φ σ)))
    fun a ↦ ?_, funext fun σ ↦ ?_⟩
  · rw [hφ _ (mem_pairSub.2 ⟨a, rfl⟩), LinearMap.toSpanSingleton_zero]
    rfl
  · rw [relValues_apply, simplexGen_relativeDesc]
    exact LinearMap.toSpanSingleton_apply_one k k (φ σ)

theorem relValues_d (x : (relCochains k P).X n) :
    relValues P (n + 1) ((relCochains k P).d n (n + 1) x) =
      simplexCobd P.right n (relValues P n x) := by
  funext σ
  let x' : (P.right.chainComplex kk).X n ⟶ kk := (P.chainComplexπ kk).f n ≫ x
  have h := cochainValuesEquiv_d k kk P.right n x' σ
  refine Eq.trans ?_ (h.trans ?_)
  · rw [ChainComplex.linearYonedaObj_d_apply, relValues_apply, cochainValuesEquiv_apply, simplexGen,
      ← ModuleCat.comp_apply]
    refine (congrArg (fun u : kk ⟶ kk ↦ u (1 : k)) (Category.assoc _ _ _)).trans ?_
    exact congrArg (fun u : (P.right.chainComplex kk).X (n + 1) ⟶ (P.chainComplex kk).X n ↦
      (P.right.ιChainComplex σ ≫ u ≫ x) (1 : k)) ((P.chainComplexπ kk).comm (n + 1) n)
  · refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
    rw [cochainValuesEquiv_apply, ← ModuleCat.comp_apply]
    exact congrArg (fun u : kk ⟶ kk ↦ u (1 : k)) (Category.assoc _ _ _).symm

theorem relValues_map (f : P ⟶ Q) (x : (relCochains k Q).X n) :
    relValues P n ((SSetPair.cochainComplexMap f).f n x) =
      relValues Q n x ∘ f.right.app (op ⦋n⦌) := by
  funext σ
  exact congrArg (fun u : kk ⟶ kk ↦ u (1 : k)) (simplexGen_map_assoc kk f σ
    (show (Q.chainComplex kk).X n ⟶ kk from x))

theorem isRelCobd_relValues_iff (x : (relCochains k P).X n) :
    IsRelCobd (pairSub P) (relValues P n x) ↔
      ∃ w : (relCochains k P).X (n - 1), (relCochains k P).d (n - 1) n w = x := by
  cases n with
  | zero =>
    constructor
    · intro h
      exact ⟨0, (map_zero _).trans (relValues_injective (h.trans (map_zero _).symm)).symm⟩
    · rintro ⟨w, rfl⟩
      rw [(relCochains k P).shape _ _ (by simp)]
      exact map_zero (relValues P 0)
  | succ n =>
    constructor
    · rintro ⟨w, hw, h⟩
      obtain ⟨w, rfl⟩ := exists_relValues_eq hw
      exact ⟨w, relValues_injective ((relValues_d w).trans h)⟩
    · rintro ⟨w, rfl⟩
      exact ⟨relValues P n w, vanishesOn_relValues w, (relValues_d w).symm⟩

/-! ### Classes of cocycles -/

variable (k) in
/-- The functions on the `n`-simplices of a pair that vanish on the subcomplex and have the
coboundary zero. -/
def relCocycles (P : SSetPair.{0}) (n : ℕ) : Submodule k (P.right _⦋n⦌ → k) where
  carrier := {φ | VanishesOn (pairSub P) φ ∧ simplexCobd P.right n φ = 0}
  add_mem' h h' := ⟨h.1.add h'.1, by rw [map_add, h.2, h'.2, add_zero]⟩
  zero_mem' := ⟨fun _ _ ↦ rfl, map_zero _⟩
  smul_mem' a _ h := ⟨h.1.smul a, by rw [map_smul, h.2, smul_zero]⟩

theorem mem_relCocycles {φ : P.right _⦋n⦌ → k} : φ ∈ relCocycles k P n ↔
    VanishesOn (pairSub P) φ ∧ simplexCobd P.right n φ = 0 := Iff.rfl

theorem relValues_mem_relCocycles_iff (x : (relCochains k P).X n) :
    relValues P n x ∈ relCocycles k P n ↔ (relCochains k P).d n (n + 1) x = 0 := by
  rw [mem_relCocycles, and_iff_right (vanishesOn_relValues x), ← relValues_d,
    ← map_zero (relValues P (n + 1)), relValues_injective.eq_iff]

/-- The cochain with given values. -/
def ofRelValues {φ : P.right _⦋n⦌ → k} (hφ : VanishesOn (pairSub P) φ) : (relCochains k P).X n :=
  (exists_relValues_eq hφ).choose

@[simp]
theorem relValues_ofRelValues {φ : P.right _⦋n⦌ → k} (hφ : VanishesOn (pairSub P) φ) :
    relValues P n (ofRelValues hφ) = φ :=
  (exists_relValues_eq hφ).choose_spec

theorem ofRelValues_relValues (x : (relCochains k P).X n) :
    ofRelValues (vanishesOn_relValues x) = x :=
  relValues_injective (relValues_ofRelValues _)

theorem d_ofRelValues (φ : relCocycles k P n) :
    (relCochains k P).d n (n + 1) (ofRelValues φ.2.1) = 0 :=
  (relValues_mem_relCocycles_iff _).1 (by rw [relValues_ofRelValues]; exact φ.2)

variable (k) in
/-- The cohomology class of a function with coboundary zero that vanishes on the subcomplex. -/
def relClass (P : SSetPair.{0}) (n : ℕ) :
    relCocycles k P n →ₗ[k] (relCochains k P).homology n where
  toFun φ := kerClass (ofRelValues φ.2.1) (d_ofRelValues φ)
  map_add' φ ψ := by
    have h : ofRelValues (φ + ψ).2.1 = ofRelValues φ.2.1 + ofRelValues ψ.2.1 :=
      relValues_injective (by rw [map_add]; simp)
    rw [← kerClass_add (d_ofRelValues φ) (d_ofRelValues ψ) (h ▸ d_ofRelValues (φ + ψ))]
    exact kerClass_congr h _
  map_smul' a φ := by
    have h : ofRelValues (a • φ).2.1 = a • ofRelValues φ.2.1 :=
      relValues_injective (by rw [map_smul]; simp)
    rw [RingHom.id_apply, ← kerClass_smul a (d_ofRelValues φ) (h ▸ d_ofRelValues (a • φ))]
    exact kerClass_congr h _

theorem relClass_relValues (x : (relCochains k P).X n) (hx : (relCochains k P).d n (n + 1) x = 0) :
    relClass k P n ⟨relValues P n x, (relValues_mem_relCocycles_iff x).2 hx⟩ = kerClass x hx :=
  kerClass_congr (ofRelValues_relValues x) _

theorem surjective_relClass : Function.Surjective (relClass k P n) := by
  intro c
  obtain ⟨z, hz, rfl⟩ := exists_kerClass c
  exact ⟨_, relClass_relValues z hz⟩

theorem relClass_eq_zero_iff (φ : relCocycles k P n) :
    relClass k P n φ = 0 ↔ IsRelCobd (pairSub P) φ.1 := by
  refine (kerClass_eq_zero_iff _ _).trans ((isRelCobd_relValues_iff _).symm.trans ?_)
  rw [relValues_ofRelValues]

theorem relClass_eq_iff (φ ψ : relCocycles k P n) :
    relClass k P n φ = relClass k P n ψ ↔ IsRelCobd (pairSub P) (φ.1 - ψ.1) := by
  rw [← sub_eq_zero, ← map_sub, relClass_eq_zero_iff]
  rfl

theorem comp_mem_relCocycles (f : P ⟶ Q) {φ : Q.right _⦋n⦌ → k} (hφ : φ ∈ relCocycles k Q n) :
    φ ∘ f.right.app (op ⦋n⦌) ∈ relCocycles k P n := by
  refine ⟨fun σ hσ ↦ ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := mem_pairSub.1 hσ
    refine hφ.1 _ (mem_pairSub.2 ⟨f.left.app _ a, ?_⟩)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (MorphismProperty.Arrow.w f) (op ⦋n⦌)) a
  · rw [simplexCobd_comp, hφ.2]
    rfl

theorem homologyMap_relClass (f : P ⟶ Q) (φ : relCocycles k Q n) :
    homologyMap (SSetPair.cochainComplexMap f) n (relClass k Q n φ) =
      relClass k P n ⟨_, comp_mem_relCocycles f φ.2⟩ := by
  refine (homologyMap_kerClass _ _ _).trans (kerClass_congr (relValues_injective ?_) _)
  rw [relValues_map, relValues_ofRelValues, relValues_ofRelValues]

end Relative

end TopComb
