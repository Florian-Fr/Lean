module

public import TopComb.Arrangement.CochainPairing
public import TopComb.Trisp.Homology

/-!
# Finite products of complexes, and reduced homology

* `TopComb.piComplex`: the product of chain complexes of modules. Its homology is the product of the
  homology modules (`TopComb.piComplexHomologyEquiv`), and for a finite family its cohomology
  with coefficients in a module is the product of the cohomology modules
  (`TopComb.homPiComplexHomologyEquiv`).
* `TopComb.nonempty_cellHomology_zero_equiv`: for a simplicial set `X` with a vertex,
  `H₀(X; N) ≅ H̃₀(X; N) ⊕ N`, with the normalized chains.
* `TopComb.nonempty_augCellChains_homology_equiv`: in positive degrees the reduced homology is the
  homology.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex Module Opposite Simplicial SSet

namespace TopComb

/-! ### Products -/

section Products

variable {k : Type} [Ring k] {ι : Type} (K : ι → ChainComplex (ModuleCat.{0} k) ℕ)

/-- **The product of chain complexes** of modules. -/
def piComplex : ChainComplex (ModuleCat.{0} k) ℕ where
  X n := ModuleCat.of k (∀ i, (K i).X n)
  d m n := ModuleCat.ofHom (LinearMap.pi fun i => ((K i).d m n).hom ∘ₗ LinearMap.proj i)
  shape m n h := ModuleCat.hom_ext (LinearMap.ext fun x => funext fun i =>
    congrArg (fun f : (K i).X m ⟶ (K i).X n => f (x i)) ((K i).shape m n h))
  d_comp_d' l m n _ _ := ModuleCat.hom_ext (LinearMap.ext fun x => funext fun i =>
    ConcreteCategory.congr_hom ((K i).d_comp_d l m n) (x i))

/-- A finite product of complexes of free modules is a complex of free modules. -/
instance free_piComplex_X [Finite ι] [∀ i n, Module.Free k ((K i).X n)] (n : ℕ) :
    Module.Free k ((piComplex K).X n) :=
  inferInstanceAs (Module.Free k (∀ i, (K i).X n))

/-- The projection of the product onto a factor. -/
def piComplexProj (i : ι) : piComplex K ⟶ K i where
  f _ := ModuleCat.ofHom (LinearMap.proj i)
  comm' _ _ _ := rfl

/-- The homology of a product of chain complexes is the product of the homology modules. -/
def piComplexHomologyEquiv (n : ℕ) :
    (piComplex K).homology n ≃ₗ[k] ∀ i, (K i).homology n :=
  homologyPiEquiv (piComplexProj K) (fun _ => Function.bijective_id) n

/-- The additive form of `TopComb.piComplexHomologyEquiv`. -/
def piComplexHomologyAddEquiv (n : ℕ) : (piComplex K).homology n ≃+ ∀ i, (K i).homology n :=
  (piComplexHomologyEquiv K n).toAddEquiv

/-- The inclusion of a factor in the product. -/
def piComplexIncl [DecidableEq ι] (i : ι) : K i ⟶ piComplex K where
  f n := ModuleCat.ofHom (LinearMap.single k (fun i => (K i).X n) i)
  comm' m n _ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun j => ?_)
    change (K j).d m n (Pi.single (M := fun i => (K i).X m) i x j) =
      Pi.single (M := fun i => (K i).X n) i ((K i).d m n x) j
    exact (Pi.apply_single (fun j => (K j).d m n) (fun j => map_zero _) i x j).symm ▸ rfl

variable (K : ι → ChainComplex (ModuleCat.{0} ℤ) ℕ)
variable (R : Type) [Ring R] (N : Type) [AddCommGroup N] [Module R N]

/-- A homomorphism from a finite product of complexes to `N` is given by its restrictions to the
factors. -/
theorem bijective_homPiComplex [Finite ι] [DecidableEq ι] (n : ℕ) :
    Function.Bijective fun (φ : (homComplex R N (piComplex K)).X n) i =>
      (homComplexMap R N (piComplexIncl K i)).f n φ := by
  have := Fintype.ofFinite ι
  constructor
  · intro φ ψ h
    refine AddMonoidHom.ext fun x : ∀ i, (K i).X n => ?_
    have hx : x = ∑ i, Pi.single i (x i) := (Finset.univ_sum_single x).symm
    have h' : ∀ i, (show (∀ i, (K i).X n) →+ N from φ) (Pi.single i (x i)) =
        (show (∀ i, (K i).X n) →+ N from ψ) (Pi.single i (x i)) := fun i =>
      congrArg (fun f : (K i).X n →+ N => f (x i)) (congrFun h i)
    rw [hx]
    exact ((map_sum (show (∀ i, (K i).X n) →+ N from φ) _ _).trans
      (Finset.sum_congr rfl fun i _ => h' i)).trans
        (map_sum (show (∀ i, (K i).X n) →+ N from ψ) _ _).symm
  · intro ψ
    let ψ' : ∀ i, (K i).X n →+ N := ψ
    let φ : (∀ i, (K i).X n) →+ N :=
      ∑ i, (ψ' i).comp (Pi.evalAddMonoidHom (fun i => (K i).X n) i)
    refine ⟨φ, funext fun i => AddMonoidHom.ext fun x => ?_⟩
    have h : φ (Pi.single (M := fun i => (K i).X n) i x) = ψ' i x := by
      rw [AddMonoidHom.finsetSum_apply, Finset.sum_eq_single i]
      · exact congrArg (ψ' i) (Pi.single_eq_same (M := fun i => (K i).X n) i x)
      · intro j _ hj
        exact (congrArg (ψ' j) (Pi.single_eq_of_ne (M := fun i => (K i).X n) hj x)).trans
          (map_zero _)
      · exact fun h => absurd (Finset.mem_univ i) h
    exact h

open Classical in
/-- For a finite family the cohomology of the product with coefficients in `N` is the product of
the cohomology modules. -/
def homPiComplexHomologyEquiv [Finite ι] (n : ℕ) :
    (homComplex R N (piComplex K)).homology n ≃ₗ[R] ∀ i, (homComplex R N (K i)).homology n :=
  homologyPiEquiv (fun i => homComplexMap R N (piComplexIncl K i)) (bijective_homPiComplex K R N) n

end Products

/-! ### Reduced homology -/

section Reduced

variable (R : Type) [Ring R] (N : Type) [AddCommGroup N] [Module R N] (X : SSet.{0})

/-- The reduced homology in the lowest degree of a simplicial set with a vertex vanishes. -/
theorem subsingleton_augCellChains_homology_zero [h : Nonempty (X _⦋0⦌)] :
    Subsingleton ((augCellChains R N X).homology 0) := by
  obtain ⟨σ⟩ := h
  exact subsingleton_homology_of_exact _ (ChainComplex.prev _ 0) ChainComplex.next_nat_zero
    fun x _ => ⟨cellChain R N X σ (show N from x),
      cellChainAugmentation_cellChain σ (show N from x)⟩

/-- **Homology and reduced homology in degree zero**: `H₀(X; N) ≅ H̃₀(X; N) ⊕ N` for a simplicial
set with a vertex. -/
theorem nonempty_cellHomology_zero_equiv [h : Nonempty (X _⦋0⦌)] :
    Nonempty ((X.normalizedChainComplex (ModuleCat.of R N)).homology 0 ≃ₗ[R]
      (augCellChains R N X).homology 1 × N) := by
  obtain ⟨σ⟩ := h
  let C := X.normalizedChainComplex (ModuleCat.of R N)
  let ε : C.X 0 →ₗ[R] N := cellChainAugmentation R N X
  let v : N →ₗ[R] C.X 0 := cellChain R N X σ
  have hv : ∀ y, ε (v y) = y := cellChainAugmentation_cellChain (R := R) (N := N) σ
  let Z := LinearMap.ker ε
  let c : Z →ₗ[R] (augCellChains R N X).homology 1 :=
    (augCellChains R N X).moduleCatKerHomologyClass (ChainComplex.next_nat_succ 0)
  have hc : ∀ z : Z, c z = 0 ↔ ∃ y, C.d 1 0 y = z.1 :=
    kerHomologyClass_eq_zero_iff (augCellChains R N X) (ChainComplex.prev _ 1)
      (ChainComplex.next_nat_succ 0)
  have hd : C.d 0 0 = 0 := C.shape _ _ (by simp)
  let p : C.X 0 →ₗ[R] C.homology 0 := C.moduleCatKerHomologyClass ChainComplex.next_nat_zero ∘ₗ
    LinearMap.codRestrict _ LinearMap.id fun x => by
      rw [LinearMap.mem_ker, hd]
      rfl
  have hp : ∀ x, p x = 0 ↔ ∃ y, C.d 1 0 y = x := fun x =>
    kerHomologyClass_eq_zero_iff C (ChainComplex.prev _ 0) ChainComplex.next_nat_zero _
  have hp' : Function.Surjective p := fun ξ => by
    obtain ⟨z, rfl⟩ := C.moduleCatKerHomologyClass_surjective ChainComplex.next_nat_zero ξ
    exact ⟨z.1, rfl⟩
  have hεd : ∀ y, ε (C.d 1 0 y) = 0 := fun y =>
    ConcreteCategory.congr_hom (d_comp_cellChainAugmentation R N X) y
  let r : C.X 0 →ₗ[R] Z := LinearMap.codRestrict _
      (LinearMap.id - v ∘ₗ ε) fun x => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub, LinearMap.comp_apply, hv,
      LinearMap.id_apply, sub_self]
  let F : C.X 0 →ₗ[R] (augCellChains R N X).homology 1 × N := (c ∘ₗ r).prod ε
  have hF : LinearMap.ker F = LinearMap.ker p := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, hp]
    constructor
    · intro hx
      have h₁ : ε x = 0 := congrArg Prod.snd hx
      obtain ⟨y, hy⟩ := (hc (r x)).1 (congrArg Prod.fst hx)
      refine ⟨y, hy.trans ?_⟩
      change x - v (ε x) = x
      rw [h₁, map_zero, sub_zero]
    · rintro ⟨y, rfl⟩
      refine Prod.ext ((hc _).2 ⟨y, ?_⟩) (hεd y)
      change _ = C.d 1 0 y - v (ε (C.d 1 0 y))
      rw [hεd, map_zero, sub_zero]
  have hF' : Function.Surjective F := by
    rintro ⟨ξ, m⟩
    obtain ⟨z, rfl⟩ := (augCellChains R N X).moduleCatKerHomologyClass_surjective
      (ChainComplex.next_nat_succ 0) ξ
    let z' : Z := z
    have hz : ε z'.1 = 0 := z'.2
    have h₁ : ε (z'.1 + v m) = m := by
      rw [map_add, hv, hz, zero_add]
    refine ⟨z'.1 + v m, Prod.ext ?_ h₁⟩
    refine congrArg c (Subtype.ext ?_ : r (z'.1 + v m) = z')
    change z'.1 + v m - v (ε (z'.1 + v m)) = z'.1
    rw [h₁, add_sub_cancel_right]
  exact ⟨(p.quotKerEquivOfSurjective hp').symm ≪≫ₗ Submodule.quotEquivOfEq _ _ hF.symm ≪≫ₗ
    F.quotKerEquivOfSurjective hF'⟩

/-- The additive form of `TopComb.nonempty_cellHomology_zero_equiv`. -/
theorem nonempty_cellHomology_zero_addEquiv [Nonempty (X _⦋0⦌)] :
    Nonempty ((X.normalizedChainComplex (ModuleCat.of R N)).homology 0 ≃+
      (augCellChains R N X).homology 1 × N) :=
  (nonempty_cellHomology_zero_equiv R N X).map fun e => e.toAddEquiv

/-- In positive degrees the reduced homology is the homology of the normalized chains. -/
theorem nonempty_augCellChains_homology_equiv (n : ℕ) :
    Nonempty ((augCellChains R N X).homology (n + 2) ≃ₗ[R]
      (X.normalizedChainComplex (ModuleCat.of R N)).homology (n + 1)) :=
  ⟨(ShortComplex.homologyMapIso ((augCellChains R N X).isoSc' (n + 3) (n + 2) (n + 1)
      (ChainComplex.prev _ _) (ChainComplex.next_nat_succ _)) ≪≫
    (ShortComplex.homologyMapIso ((X.normalizedChainComplex (ModuleCat.of R N)).isoSc'
      (n + 2) (n + 1) n (ChainComplex.prev _ _)
        (ChainComplex.next_nat_succ _))).symm).toLinearEquiv⟩

end Reduced

section Free

variable (k : Type) [Ring k] (X : SSet.{0})

/-- The normalized chains with coefficients in `k` are free modules. -/
instance free_normalizedChains (n : ℕ) :
    Module.Free k ((X.normalizedChainComplex (ModuleCat.of k k)).X n) :=
  have : Module.Free k (Cofan.mk (ModuleCat.of k (X.nonDegenerate n →₀ k)) fun i =>
      ModuleCat.ofHom (Finsupp.lsingle (R := k) i)).pt :=
    inferInstanceAs (Module.Free k (X.nonDegenerate n →₀ k))
  Module.Free.of_equiv ((X.isColimitCofanNormalizedChainComplex (ModuleCat.of k k)
    n).coconePointUniqueUpToIso
      (GluingData.isColimitFinsuppCofan k (X.nonDegenerate n))).toLinearEquiv.symm

/-- The normalized chains of a simplicial set with finitely many nondegenerate simplices are
finitely generated. -/
theorem finite_normalizedChains [X.Finite] (n : ℕ) :
    Module.Finite k ((X.normalizedChainComplex (ModuleCat.of k k)).X n) :=
  have : Module.Finite k (Cofan.mk (ModuleCat.of k (X.nonDegenerate n →₀ k)) fun i =>
      ModuleCat.ofHom (Finsupp.lsingle (R := k) i)).pt :=
    inferInstanceAs (Module.Finite k (X.nonDegenerate n →₀ k))
  Module.Finite.equiv ((X.isColimitCofanNormalizedChainComplex (ModuleCat.of k k)
    n).coconePointUniqueUpToIso
      (GluingData.isColimitFinsuppCofan k (X.nonDegenerate n))).toLinearEquiv.symm

/-- The augmented chains with coefficients in `k` are free modules. -/
instance free_augCellChains_X (n : ℕ) : Module.Free k ((augCellChains k k X).X n) := by
  cases n with
  | zero => exact inferInstanceAs (Module.Free k k)
  | succ n => exact free_normalizedChains k X n

end Free

end TopComb
