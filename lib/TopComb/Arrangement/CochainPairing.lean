module

public import Mathlib.Algebra.Homology.Embedding.RestrictionHomology
public import TopComb.Arrangement.HomComplex

/-!
# Chains as homomorphisms from cochains

Let `X` be a simplicial set with finitely many nondegenerate simplices, `R` a ring and `N` an
`R`-module. The evaluation of cochains on chains identifies the augmented chain complex of `X` with
coefficients in `N` with the complex of the homomorphisms from the augmented integral cochains to
`N` (`TopComb.bijective_chainPairing`, `TopComb.chainPairing_d`). The complex of the augmented
integral cochains, read backwards from a degree `c`, is a chain complex of free abelian groups
(`TopComb.reversedCochains`). Its homology in degree `q + 1` is `H̃^{c-q-2}(X; ℤ)`
(`TopComb.nonempty_reversedCochains_homology_equiv`), and the cohomology with coefficients in `N` of
this chain complex in degree `q + 1` is `H̃_{c-q-2}(X; N)`
(`TopComb.nonempty_homComplex_reversedCochains_equiv`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex Module Opposite Simplicial SSet

namespace TopComb

section Pairing

variable (R : Type) [Ring R] (N : Type) [AddCommGroup N] [Module R N] (X : SSet.{0})

/-- The evaluation of integral cochains at the chain `y σ`. -/
def evalCochain {n : ℕ} (σ : X _⦋n⦌) : N →ₗ[R] (cellFunctions ℤ ℤ X ⊥ n →+ N) where
  toFun y :=
    { toFun := fun c => c.1 σ • y
      map_zero' := zero_smul ℤ y
      map_add' := fun c c' => add_smul (c.1 σ) (c'.1 σ) y }
  map_add' y y' := AddMonoidHom.ext fun c => smul_add (c.1 σ) y y'
  map_smul' r y := AddMonoidHom.ext fun c => smul_comm (c.1 σ) r y

/-- **The evaluation of integral cochains on chains** with coefficients in `N`, for the augmented
complexes. -/
def chainPairing (n : ℕ) :
    (augCellChains R N X).X n →ₗ[R] ((augCellCochains ℤ ℤ X).X n →+ N) :=
  match n with
  | 0 =>
    { toFun := fun y =>
        { toFun := fun c => (show ℤ from c PUnit.unit) • (show N from y)
          map_zero' := zero_smul ℤ (show N from y)
          map_add' := fun c c' => add_smul (c PUnit.unit) (c' PUnit.unit) (show N from y) }
      map_add' := fun y y' => AddMonoidHom.ext fun c =>
        smul_add (show ℤ from c PUnit.unit) (show N from y) (show N from y')
      map_smul' := fun r y => AddMonoidHom.ext fun c =>
        smul_comm (show ℤ from c PUnit.unit) r (show N from y) }
  | n + 1 => cellChainsLift R N X n fun σ => evalCochain R N X σ.1

variable {R N X} in
/-- The value of the pairing on a chain given by one simplex is the evaluation at this simplex. -/
theorem chainPairing_cellChain {n : ℕ} (σ : X _⦋n⦌) (y : N) :
    chainPairing R N X (n + 1) (cellChain R N X σ y) = evalCochain R N X σ y := by
  by_cases hσ : σ ∈ X.degenerate n
  · refine ((congrArg (chainPairing R N X (n + 1)) (cellChain_eq_zero hσ y)).trans
      (map_zero _)).trans (AddMonoidHom.ext fun c => ?_)
    exact ((congrArg (· • y) (c.2.1 σ hσ)).trans (zero_smul ℤ y)).symm
  · exact cellChainsLift_cellChain R N X n _ ⟨σ, hσ⟩ y

/-- The evaluation is compatible with the boundary and the coboundary. -/
theorem chainPairing_d (n : ℕ) (x : (augCellChains R N X).X (n + 1)) :
    chainPairing R N X n ((augCellChains R N X).d (n + 1) n x) =
      (chainPairing R N X (n + 1) x).comp
        ((augCellCochains ℤ ℤ X).d n (n + 1)).hom.toAddMonoidHom := by
  cases n with
  | zero =>
    let f : (X.normalizedChainComplex (ModuleCat.of R N)).X 0 →ₗ[R]
        ((augCellCochains ℤ ℤ X).X 0 →+ N) :=
      chainPairing R N X 0 ∘ₗ ((augCellChains R N X).d 1 0).hom
    let g : (X.normalizedChainComplex (ModuleCat.of R N)).X 0 →ₗ[R]
        ((augCellCochains ℤ ℤ X).X 0 →+ N) :=
      precompHom R N ((augCellCochains ℤ ℤ X).d 0 1) ∘ₗ chainPairing R N X 1
    have h : f = g := cellChains_hom_ext fun σ _ y => by
      refine (congrArg (chainPairing R N X 0) (cellChainAugmentation_cellChain σ y)).trans ?_
      refine Eq.trans ?_ (congrArg (precompHom R N ((augCellCochains ℤ ℤ X).d 0 1))
        (chainPairing_cellChain σ y)).symm
      rfl
    exact LinearMap.congr_fun h x
  | succ n =>
    let f : (X.normalizedChainComplex (ModuleCat.of R N)).X (n + 1) →ₗ[R]
        ((augCellCochains ℤ ℤ X).X (n + 1) →+ N) :=
      chainPairing R N X (n + 1) ∘ₗ ((augCellChains R N X).d (n + 2) (n + 1)).hom
    let g : (X.normalizedChainComplex (ModuleCat.of R N)).X (n + 1) →ₗ[R]
        ((augCellCochains ℤ ℤ X).X (n + 1) →+ N) :=
      precompHom R N ((augCellCochains ℤ ℤ X).d (n + 1) (n + 2)) ∘ₗ chainPairing R N X (n + 2)
    have h : f = g := cellChains_hom_ext fun σ _ y => by
      refine (congrArg (chainPairing R N X (n + 1)) (cellChain_d σ y)).trans ?_
      refine Eq.trans ?_ (congrArg (precompHom R N ((augCellCochains ℤ ℤ X).d (n + 1) (n + 2)))
        (chainPairing_cellChain σ y)).symm
      refine (map_sum (chainPairing R N X (n + 1)) _ _).trans ?_
      refine AddMonoidHom.ext fun c => ?_
      let c' : cellFunctions ℤ ℤ X ⊥ n := c
      have hc : ((cellCochains ℤ ℤ X ⊥).d n (n + 1) c').1 σ =
          ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • c'.1 (X.δ i σ) :=
        cellCochains_d_apply ℤ n c' σ
      refine Eq.trans ?_ (congrArg (· • y) hc).symm
      rw [Finset.sum_smul, AddMonoidHom.finsetSum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine (DFunLike.congr_fun ((map_zsmul (chainPairing R N X (n + 1)) ((-1 : ℤ) ^ (i : ℕ))
        (cellChain R N X (X.δ i σ) y)).trans (congrArg ((-1 : ℤ) ^ (i : ℕ) • ·)
          (chainPairing_cellChain (X.δ i σ) y))) c).trans ?_
      exact (smul_assoc ((-1 : ℤ) ^ (i : ℕ)) (c'.1 (X.δ i σ)) y).symm
    exact LinearMap.congr_fun h x

/-- The integral cochain with the value `1` on a nondegenerate simplex and `0` on the others. -/
def cellIndicator {n : ℕ} (σ : X.nonDegenerate n) : cellFunctions ℤ ℤ X ⊥ n :=
  open Classical in
  ⟨fun τ => if τ = σ.1 then 1 else 0, fun _ hτ => ite_eq_right fun h : _ = σ.1 =>
    (mem_nonDegenerate_iff_notMem_degenerate _ _).1 σ.2 (h ▸ hτ),
    fun τ hτ => absurd hτ (Set.notMem_empty τ)⟩

/-- **Chains are homomorphisms from the integral cochains** of a simplicial set with finitely many
nondegenerate simplices. -/
theorem bijective_chainPairing [X.Finite] (n : ℕ) :
    Function.Bijective (chainPairing R N X n) := by
  classical
  cases n with
  | zero =>
    constructor
    · intro y y' h
      have h' := DFunLike.congr_fun h (fun _ => (1 : ℤ))
      exact ((one_zsmul (show N from y)).symm.trans h').trans (one_zsmul (show N from y'))
    · intro φ
      let φ' : (PUnit.{1} → ℤ) →+ N := φ
      refine ⟨φ' fun _ => 1, AddMonoidHom.ext fun c => ?_⟩
      let c' : PUnit.{1} → ℤ := c
      have hc : c' = c' PUnit.unit • fun _ => (1 : ℤ) := funext fun _ => (mul_one _).symm
      exact (map_zsmul φ' (c' PUnit.unit) _).symm.trans (congrArg φ' hc.symm)
  | succ n =>
    have := Fintype.ofFinite (X.nonDegenerate n)
    let g : (cellFunctions ℤ ℤ X ⊥ n →+ N) → (X.normalizedChainComplex (ModuleCat.of R N)).X n :=
      fun φ => ∑ σ : X.nonDegenerate n, cellChain R N X σ.1 (φ (cellIndicator X σ))
    refine Function.bijective_iff_has_inverse.2 ⟨g, fun x => ?_, fun φ => ?_⟩
    · let f : (X.normalizedChainComplex (ModuleCat.of R N)).X n →ₗ[R]
          (X.normalizedChainComplex (ModuleCat.of R N)).X n :=
        ∑ σ : X.nonDegenerate n, cellChain R N X σ.1 ∘ₗ
          { toFun := fun x => (show cellFunctions ℤ ℤ X ⊥ n →+ N from
              chainPairing R N X (n + 1) x) (cellIndicator X σ)
            map_add' := fun x x' => DFunLike.congr_fun (map_add (chainPairing R N X (n + 1)) x x') _
            map_smul' := fun r x =>
              DFunLike.congr_fun (map_smul (chainPairing R N X (n + 1)) r x) _ }
      have h : f = LinearMap.id := cellChains_hom_ext fun σ hσ y => by
        rw [LinearMap.sum_apply]
        have key : ∀ τ : X.nonDegenerate n, (show cellFunctions ℤ ℤ X ⊥ n →+ N from
            chainPairing R N X (n + 1) (cellChain R N X σ y)) (cellIndicator X τ) =
              if τ = ⟨σ, hσ⟩ then y else 0 := by
          intro τ
          refine (DFunLike.congr_fun (chainPairing_cellChain σ y) (cellIndicator X τ)).trans ?_
          change (if σ = τ.1 then (1 : ℤ) else 0) • y = _
          by_cases h : τ = ⟨σ, hσ⟩
          · rw [ite_eq_left h, ite_eq_left (congrArg Subtype.val h).symm, one_smul]
          · rw [ite_eq_right h, ite_eq_right fun h' => h (Subtype.ext h'.symm), zero_smul]
        refine (Finset.sum_eq_single (⟨σ, hσ⟩ : X.nonDegenerate n) (fun τ _ hτ => ?_)
          fun h => absurd (Finset.mem_univ _) h).trans ?_
        · refine (congrArg (cellChain R N X τ.1) ((key τ).trans (ite_eq_right hτ))).trans
            (map_zero _)
        · exact congrArg (cellChain R N X σ) ((key ⟨σ, hσ⟩).trans (ite_eq_left rfl))
      exact (LinearMap.sum_apply _ _ x).symm.trans (LinearMap.congr_fun h x)
    · refine (map_sum (chainPairing R N X (n + 1)) _ _).trans (AddMonoidHom.ext fun c => ?_)
      let c' : cellFunctions ℤ ℤ X ⊥ n := c
      let φ' : cellFunctions ℤ ℤ X ⊥ n →+ N := φ
      have hc : c' = ∑ σ : X.nonDegenerate n, c'.1 σ.1 • cellIndicator X σ := by
        refine Subtype.ext (funext fun τ => ?_)
        rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
        by_cases hτ : τ ∈ X.nonDegenerate n
        · refine (Eq.trans (Finset.sum_eq_single (⟨τ, hτ⟩ : X.nonDegenerate n) (fun σ _ hσ => ?_)
            fun h => absurd (Finset.mem_univ _) h) ?_).symm
          · exact (congrArg (c'.1 σ.1 * ·) (ite_eq_right fun h : τ = σ.1 =>
              hσ (Subtype.ext h.symm))).trans (mul_zero _)
          · exact (congrArg (c'.1 τ * ·) (ite_eq_left rfl)).trans (mul_one _)
        · refine (c'.2.1 τ (by_contra fun h =>
            hτ ((mem_nonDegenerate_iff_notMem_degenerate _ _).2 h))).trans
              (Finset.sum_eq_zero fun σ _ => ?_).symm
          exact (congrArg (c'.1 σ.1 * ·) (ite_eq_right fun h : τ = σ.1 =>
            hτ (h ▸ σ.2))).trans (mul_zero _)
      rw [AddMonoidHom.finsetSum_apply]
      refine Eq.trans ?_ (congrArg φ' hc.symm)
      rw [map_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [map_zsmul]
      exact DFunLike.congr_fun (chainPairing_cellChain σ.1 _) c

end Pairing

/-! ### The complexes indexed by the integers -/

section Extend

variable (R : Type) [Ring R] (N : Type) [AddCommGroup N] [Module R N] (X : SSet.{0})

/-- The augmented chains with coefficients in `N` as a complex indexed by `ℤ`: the `d`-chains are in
degree `-(d + 1)`. -/
abbrev chainsInt : CochainComplex (ModuleCat.{0} R) ℤ :=
  (augCellChains R N X).extend ComplexShape.embeddingDownNat

/-- The augmented integral cochains as a complex indexed by `ℤ`: the `d`-cochains are in degree
`d + 1`. -/
abbrev cochainsInt : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  (augCellCochains ℤ ℤ X).extend ComplexShape.embeddingUpNat

/-- The evaluation of cochains on chains in the degree `n`, written for the complexes indexed by
`ℤ`. -/
def pairingAt {a b : ℤ} {n : ℕ} (ha : ComplexShape.embeddingDownNat.f n = a)
    (hb : ComplexShape.embeddingUpNat.f n = b) :
    (chainsInt R N X).X a →ₗ[R] ((cochainsInt X).X b →+ N) :=
  precompHom R N ((augCellCochains ℤ ℤ X).extendXIso ComplexShape.embeddingUpNat hb).hom ∘ₗ
    chainPairing R N X n ∘ₗ
      ((augCellChains R N X).extendXIso ComplexShape.embeddingDownNat ha).hom.hom

/-- For `a + b = 0` the chains in degree `a` are the homomorphisms from the cochains in degree `b`
to `N`, compatibly with the differentials. -/
theorem exists_pairingInt [X.Finite] :
    ∃ e : ∀ a b : ℤ, a + b = 0 → ((chainsInt R N X).X a ≃ₗ[R] ((cochainsInt X).X b →+ N)),
      ∀ (a a' b b' : ℤ) (h : a + b = 0) (h' : a' + b' = 0), a + 1 = a' →
        ∀ x, e a' b' h' ((chainsInt R N X).d a a' x) =
          precompHom R N ((cochainsInt X).d b' b) (e a b h x) := by
  have hbij : ∀ a b : ℤ, a + b = 0 → ∃ f : (chainsInt R N X).X a →ₗ[R] ((cochainsInt X).X b →+ N),
      Function.Bijective f ∧ ∀ (n : ℕ) (ha : ComplexShape.embeddingDownNat.f n = a)
        (hb : ComplexShape.embeddingUpNat.f n = b), f = pairingAt R N X ha hb := by
    intro a b h
    rcases lt_or_ge b 0 with hb | hb
    · have h₁ : Subsingleton ((chainsInt R N X).X a) := ModuleCat.subsingleton_of_isZero
        ((augCellChains R N X).isZero_extend_X ComplexShape.embeddingDownNat a fun i hi => by
          change -(i : ℤ) = a at hi
          lia)
      have h₂ : Subsingleton ((cochainsInt X).X b) := ModuleCat.subsingleton_of_isZero
        ((augCellCochains ℤ ℤ X).isZero_extend_X ComplexShape.embeddingUpNat b fun i hi => by
          change (i : ℤ) = b at hi
          lia)
      have h₃ : Subsingleton ((cochainsInt X).X b →+ N) :=
        ⟨fun f g => AddMonoidHom.ext fun x => by
          rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
      refine ⟨0, ⟨Function.injective_of_subsingleton _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩,
        fun n _ hb' => ?_⟩
      change (n : ℤ) = b at hb'
      lia
    · have ha' : ComplexShape.embeddingDownNat.f b.toNat = a := by
        change -(b.toNat : ℤ) = a
        lia
      have hb' : ComplexShape.embeddingUpNat.f b.toNat = b := Int.toNat_of_nonneg hb
      refine ⟨pairingAt R N X ha' hb', ?_, fun n _ hn => ?_⟩
      · have key : ∀ {A B C D : Type} {f : A → B} {g : B → C} {h : C → D}, Function.Bijective f →
            Function.Bijective g → Function.Bijective h → Function.Bijective fun x => h (g (f x)) :=
          fun hf hg hh => hh.comp (hg.comp hf)
        refine key (h := precompHom R N ((augCellCochains ℤ ℤ X).extendXIso
          ComplexShape.embeddingUpNat hb').hom) (g := chainPairing R N X _)
          (f := ((augCellChains R N X).extendXIso ComplexShape.embeddingDownNat ha').hom)
          ?_ (bijective_chainPairing R N X _) ?_
        · exact ((augCellChains R N X).extendXIso ComplexShape.embeddingDownNat
            ha').toLinearEquiv.bijective
        · let i := (augCellCochains ℤ ℤ X).extendXIso ComplexShape.embeddingUpNat hb'
          refine Function.bijective_iff_has_inverse.2
            ⟨precompHom R N i.inv, fun φ => AddMonoidHom.ext fun x => ?_,
              fun φ => AddMonoidHom.ext fun x => ?_⟩
          · exact congrArg φ (ConcreteCategory.congr_hom i.inv_hom_id x)
          · exact congrArg φ (ConcreteCategory.congr_hom i.hom_inv_id x)
      · change (n : ℤ) = b at hn
        obtain rfl : n = b.toNat := by lia
        rfl
  choose f hf hfn using hbij
  refine ⟨fun a b h => LinearEquiv.ofBijective (f a b h) (hf a b h), ?_⟩
  intro a a' b b' h h' haa' x
  change f a' b' h' _ = precompHom R N _ (f a b h x)
  rcases lt_or_ge b' 0 with hb | hb
  · have h₂ : Subsingleton ((cochainsInt X).X b') := ModuleCat.subsingleton_of_isZero
      ((augCellCochains ℤ ℤ X).isZero_extend_X ComplexShape.embeddingUpNat b' fun i hi => by
        change (i : ℤ) = b' at hi
        lia)
    exact AddMonoidHom.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hb
    have ha₁ : ComplexShape.embeddingDownNat.f (n + 1) = a := by
      change -((n + 1 : ℕ) : ℤ) = a
      push_cast
      lia
    have hb₁ : ComplexShape.embeddingUpNat.f (n + 1) = b := by
      change ((n + 1 : ℕ) : ℤ) = b
      push_cast
      lia
    have ha₂ : ComplexShape.embeddingDownNat.f n = a' := by
      change -(n : ℤ) = a'
      lia
    have hb₂ : ComplexShape.embeddingUpNat.f n = (n : ℤ) := rfl
    rw [hfn a' n h' n ha₂ hb₂, hfn a b h (n + 1) ha₁ hb₁]
    refine AddMonoidHom.ext fun y => ?_
    let y' := ((augCellCochains ℤ ℤ X).extendXIso ComplexShape.embeddingUpNat hb₂).hom y
    let x' := ((augCellChains R N X).extendXIso ComplexShape.embeddingDownNat ha₁).hom x
    have h₁ : ((augCellChains R N X).extendXIso ComplexShape.embeddingDownNat ha₂).hom
        ((chainsInt R N X).d a a' x) = (augCellChains R N X).d (n + 1) n x' := by
      rw [(augCellChains R N X).extend_d_eq ComplexShape.embeddingDownNat ha₁ ha₂]
      exact ConcreteCategory.congr_hom ((augCellChains R N X).extendXIso
        ComplexShape.embeddingDownNat ha₂).inv_hom_id ((augCellChains R N X).d (n + 1) n x')
    have h₂ : ((augCellCochains ℤ ℤ X).extendXIso ComplexShape.embeddingUpNat hb₁).hom
        ((cochainsInt X).d n b y) = (augCellCochains ℤ ℤ X).d n (n + 1) y' := by
      rw [(augCellCochains ℤ ℤ X).extend_d_eq ComplexShape.embeddingUpNat hb₂ hb₁]
      exact ConcreteCategory.congr_hom ((augCellCochains ℤ ℤ X).extendXIso
        ComplexShape.embeddingUpNat hb₁).inv_hom_id ((augCellCochains ℤ ℤ X).d n (n + 1) y')
    refine (congrArg (fun z => chainPairing R N X n z y') h₁).trans ?_
    refine (DFunLike.congr_fun (chainPairing_d R N X n x') y').trans ?_
    exact (congrArg (chainPairing R N X (n + 1) x') h₂).symm

/-! ### The reversed cochain complex -/

/-- **The integral cochains read backwards** from the degree `c` of the augmented complex: the chain
complex with the `(c - q - 1)`-cochains of `X` in degree `q`. -/
def reversedCochains (c : ℤ) : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  (cochainsInt X).restriction (ComplexShape.embeddingUpIntLE c)

/-- The groups of the integral augmented cochain complex of a finite simplicial set, indexed by the
integers, are free. -/
instance free_cochainsInt_X [X.Finite] (b : ℤ) : Module.Free ℤ ((cochainsInt X).X b) := by
  rcases lt_or_ge b 0 with hb | hb
  · have : Subsingleton ((cochainsInt X).X b) := ModuleCat.subsingleton_of_isZero
      ((augCellCochains ℤ ℤ X).isZero_extend_X ComplexShape.embeddingUpNat b fun i hi => by
        change (i : ℤ) = b at hi
        lia)
    infer_instance
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hb
    have h : Module.Free ℤ ((augCellCochains ℤ ℤ X).X n) := by
      cases n with
      | zero => exact inferInstanceAs (Module.Free ℤ (PUnit.{1} → ℤ))
      | succ n => exact Module.Free.of_equiv (cellFunctionsEquiv ℤ ℤ (⊥ : X.Subcomplex) n).symm
    exact Module.Free.of_equiv ((augCellCochains ℤ ℤ X).extendXIso ComplexShape.embeddingUpNat
      (i := n) rfl).toLinearEquiv.symm

/-- The groups of the reversed cochain complex of a finite simplicial set are free. -/
instance free_reversedCochains_X [X.Finite] (c : ℤ) (q : ℕ) :
    Module.Free ℤ ((reversedCochains X c).X q) :=
  free_cochainsInt_X X (c - q)

/-- The homology of the reversed complex in degree `q + 1` is the reduced cohomology of `X` in
degree `c - q - 2`. -/
theorem nonempty_reversedCochains_homology_equiv (c : ℤ) (q : ℕ) :
    Nonempty ((reversedCochains X c).homology (q + 1) ≃ₗ[ℤ]
      augCellCohomology ℤ ℤ X (c - q - 2)) :=
  ⟨((cochainsInt X).restrictionHomologyIso (ComplexShape.embeddingUpIntLE c) (q + 2) (q + 1) q
    (i' := c - q - 2) (j' := c - q - 2 + 1) (k' := c - q) (ChainComplex.prev _ _)
    (ChainComplex.next_nat_succ _) (by simp; lia) (by simp; lia) (by simp)
    (by simp) (by simp; lia)).toLinearEquiv⟩

/-- **Duality for the reversed complex**: the cohomology with coefficients in `N` of the reversed
complex of integral cochains, in degree `q + 1`, is the reduced homology `H̃_{c-q-2}(X; N)`. -/
theorem nonempty_homComplex_reversedCochains_equiv [X.Finite] (c : ℤ) (q : ℕ) :
    Nonempty ((homComplex R N (reversedCochains X c)).homology (q + 1) ≃ₗ[R]
      augCellHomology R N X (c - q - 2)) := by
  obtain ⟨e, he⟩ := exists_pairingInt R N X
  let i : ℤ := (q : ℤ) - c
  let e₁ := e i (c - q) (by lia)
  let e₂ := e (-(c - q - 2 + 1)) (c - ((q + 1 : ℕ) : ℤ)) (by push_cast; lia)
  let e₃ := e ((q : ℤ) + 2 - c) (c - ((q + 2 : ℕ) : ℤ)) (by push_cast; lia)
  let S := (homComplex R N (reversedCochains X c)).sc' q (q + 1) (q + 2)
  let S' := (chainsInt R N X).sc' i (-(c - q - 2 + 1)) ((q : ℤ) + 2 - c)
  let f : S' ≅ S := ShortComplex.isoMk e₁.toModuleIso e₂.toModuleIso e₃.toModuleIso
    (ModuleCat.hom_ext (LinearMap.ext fun x => (he _ _ _ _ _ _ (by lia) x).symm))
    (ModuleCat.hom_ext (LinearMap.ext fun x => (he _ _ _ _ _ _ (by lia) x).symm))
  exact ⟨((homComplex R N (reversedCochains X c)).homologyIsoSc' q (q + 1) (q + 2)
      (CochainComplex.prev_nat_succ _) (CochainComplex.next _ _) ≪≫
    (ShortComplex.homologyMapIso f).symm ≪≫
    ((chainsInt R N X).homologyIsoSc' i (-(c - q - 2 + 1)) ((q : ℤ) + 2 - c)
      (by simp; lia) (by simp; lia)).symm).toLinearEquiv⟩

end Extend

end TopComb
