module

public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
public import TopComb.SpectralSequence.EmbeddingNaturality

/-!
# The spectral sequence of a cell filtration

Let `X` be a simplicial set. Its geometric realization is a CW complex whose `n`-cells are the
nondegenerate `n`-simplices. The cellular cochains of degree `n` with values in a module `M` are the
functions on the `n`-cells, that is, the functions on the `n`-simplices that vanish on the
degenerate simplices, with the alternating sum over the faces as coboundary. Simplicial sets whose
nondegenerate simplices have nondegenerate faces (triangulated spaces) and nerves of categories are
special cases.

* `TopComb.cellCochains`: the complex `C*(X, A)` of the functions on the cells of `X` that take the
  value `0` on the cells of a subcomplex `A`.
* `TopComb.cellFiltration`: for subcomplexes `X_i`, increasing in `i ∈ ℤ`, the filtration of
  `C*(X)` by `F^p = C*(X, X_{p-1})`. If `X_{-1} = ∅` and `X_t = X`, then
  `C*(X) = F⁰ ⊇ ⋯ ⊇ F^t ⊇ F^{t+1} = 0` (`TopComb.isFiniteBetween_cellFiltration`).
* `TopComb.cellPageZeroEquiv` and `TopComb.cellPageOneEquiv`: the first pages of its spectral
  sequence are `E₀^{p,q} ≅ C^{p+q}(X_p, X_{p-1})` and `E₁^{p,q} ≅ H^{p+q}(X_p, X_{p-1})`.
* `TopComb.cellFiltrationSub_skeleta`: for the filtration by skeleta, `F^p Cⁿ = Cⁿ` for `p ≤ n` and
  `F^p Cⁿ = 0` for `p > n`.
* `TopComb.isMap_cellCochainsMap`: a map `f : X → Y` with `f(X_i) ⊆ Y_i` induces a map of filtered
  complexes `C*(Y) → C*(X)`, hence a morphism from the spectral sequence of `Y` to that of `X`. This
  applies to the pullback `X_i = f⁻¹(Y_i)` of a filtration (`TopComb.pullbackFiltration`).

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Sections 16.1–16.3.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex Module Opposite Simplicial SSet

universe u w

namespace TopComb

/-! ### Functions on simplices -/

section Functions

variable (R : Type*) [Ring R] (M : Type w) [AddCommGroup M] [Module R M] (X : SSet.{u})

/-- The functions on the simplices of a simplicial set, as a cosimplicial module. -/
def simplexFunctions : CosimplicialObject (ModuleCat.{max u w} R) where
  obj n := ModuleCat.of R (X.obj (op n) → M)
  map f := ModuleCat.ofHom (LinearMap.funLeft R M (X.map f.op))
  map_id n := by
    refine ModuleCat.hom_ext (LinearMap.ext fun φ ↦ funext fun x ↦ ?_)
    exact congrArg φ (ConcreteCategory.congr_hom (X.map_id (op n)) x)
  map_comp f g := by
    refine ModuleCat.hom_ext (LinearMap.ext fun φ ↦ funext fun x ↦ ?_)
    exact congrArg φ (ConcreteCategory.congr_hom (X.map_comp g.op f.op) x)

/-- The coboundary of a function on the `n`-simplices: the alternating sum over the faces. -/
def cellCobd (n : ℕ) : (X _⦋n⦌ → M) →ₗ[R] (X _⦋n + 1⦌ → M) :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • LinearMap.funLeft R M (X.δ i)

variable {M X}

theorem cellCobd_apply {n : ℕ} (φ : X _⦋n⦌ → M) (σ : X _⦋n + 1⦌) :
    cellCobd R M X n φ σ = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • φ (X.δ i σ) := by
  rw [cellCobd, LinearMap.sum_apply, Finset.sum_apply]
  rfl

theorem cellCobd_cellCobd {n : ℕ} (φ : X _⦋n⦌ → M) :
    cellCobd R M X (n + 1) (cellCobd R M X n φ) = 0 := by
  have h (m : ℕ) :
      (AlgebraicTopology.AlternatingCofaceMapComplex.objD (simplexFunctions R M X) m).hom =
        cellCobd R M X m := by
    rw [AlgebraicTopology.AlternatingCofaceMapComplex.objD, cellCobd, ModuleCat.hom_sum]
    rfl
  rw [← h, ← h]
  exact ConcreteCategory.congr_hom
    (AlgebraicTopology.AlternatingCofaceMapComplex.d_squared (simplexFunctions R M X) n) φ

variable (M X) in
/-- The functions on the `n`-simplices that vanish on the degenerate simplices and on the simplices
of a subcomplex `A`: the functions on the `n`-cells that take the value `0` on the cells of `A`. -/
def cellFunctions (A : X.Subcomplex) (n : ℕ) : Submodule R (X _⦋n⦌ → M) where
  carrier := {φ | (∀ σ ∈ X.degenerate n, φ σ = 0) ∧ ∀ σ ∈ A.obj (op ⦋n⦌), φ σ = 0}
  add_mem' h h' := ⟨fun σ hσ ↦ by rw [Pi.add_apply, h.1 σ hσ, h'.1 σ hσ, add_zero],
    fun σ hσ ↦ by rw [Pi.add_apply, h.2 σ hσ, h'.2 σ hσ, add_zero]⟩
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  smul_mem' a _ h := ⟨fun σ hσ ↦ by rw [Pi.smul_apply, h.1 σ hσ, smul_zero],
    fun σ hσ ↦ by rw [Pi.smul_apply, h.2 σ hσ, smul_zero]⟩

variable {R}

theorem mem_cellFunctions {A : X.Subcomplex} {n : ℕ} {φ : X _⦋n⦌ → M} :
    φ ∈ cellFunctions R M X A n ↔
      (∀ σ ∈ X.degenerate n, φ σ = 0) ∧ ∀ σ ∈ A.obj (op ⦋n⦌), φ σ = 0 := Iff.rfl

theorem cellFunctions_anti {A B : X.Subcomplex} (h : A ≤ B) (n : ℕ) :
    cellFunctions R M X B n ≤ cellFunctions R M X A n :=
  fun _ hφ ↦ ⟨hφ.1, fun σ hσ ↦ hφ.2 σ (h _ hσ)⟩

/-- The coboundary of a function that vanishes on the degenerate simplices vanishes on them. -/
theorem cellCobd_eq_zero_of_mem_degenerate {n : ℕ} {φ : X _⦋n⦌ → M}
    (hφ : ∀ σ ∈ X.degenerate n, φ σ = 0) {σ : X _⦋n + 1⦌} (hσ : σ ∈ X.degenerate (n + 1)) :
    cellCobd R M X n φ σ = 0 := by
  rw [degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hσ
  obtain ⟨j, τ, rfl⟩ := hσ
  rw [cellCobd_apply, Finset.sum_eq_add_of_mem j.castSucc j.succ (Finset.mem_univ _)
    (Finset.mem_univ _) (Fin.castSucc_lt_succ).ne]
  · rw [show X.δ j.castSucc (X.σ j τ) = τ from
        ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_self X (i := j)) τ,
      show X.δ j.succ (X.σ j τ) = τ from
        ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_succ X (i := j)) τ,
      Fin.val_castSucc, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, add_neg_cancel]
  · intro i _ hi
    refine (congrArg _ (hφ _ ?_)).trans (smul_zero _)
    cases n with
    | zero =>
      have h₁ := hi.1
      have h₂ := hi.2
      simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h₁ h₂
      lia
    | succ n =>
      rcases lt_or_ge i j.castSucc with h | h
      · obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero (i := j) (by
          rintro rfl; exact absurd h (Fin.not_lt_zero _))
        obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last (x := i) (by
          rintro rfl; exact absurd h (by simp [Fin.lt_def]; lia))
        rw [show X.δ i.castSucc (X.σ j.succ τ) = X.σ j (X.δ i τ) from
          ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_of_le X (i := i) (j := j)
            (by simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at h ⊢; lia)) τ]
        exact σ_mem_degenerate X _ _
      · have h' : j.succ < i := by
          have h₁ := hi.1
          have h₂ := hi.2
          simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ, ne_eq,
            Fin.ext_iff] at *
          lia
        obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero (i := i) (by
          rintro rfl; exact absurd h' (Fin.not_lt_zero _))
        obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last (x := j) (by
          rintro rfl; exact absurd h' (by simp [Fin.lt_def]; lia))
        rw [show X.δ i.succ (X.σ j.castSucc τ) = X.σ j (X.δ i τ) from
          ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_of_gt X (i := i) (j := j)
            (by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h' ⊢; lia)) τ]
        exact σ_mem_degenerate X _ _

theorem cellCobd_mem {A : X.Subcomplex} {n : ℕ} {φ : X _⦋n⦌ → M}
    (hφ : φ ∈ cellFunctions R M X A n) :
    cellCobd R M X n φ ∈ cellFunctions R M X A (n + 1) := by
  refine ⟨fun σ hσ ↦ cellCobd_eq_zero_of_mem_degenerate hφ.1 hσ, fun σ hσ ↦ ?_⟩
  rw [cellCobd_apply]
  exact Finset.sum_eq_zero fun i _ ↦
    (congrArg _ (hφ.2 _ (A.map (SimplexCategory.δ i).op hσ))).trans (smul_zero _)

end Functions

/-! ### Cellular cochains -/

section Cochains

variable (R : Type*) [Ring R] (M : Type w) [AddCommGroup M] [Module R M]

/-- **Relative cellular cochains**: the cochain complex `C*(X, A)` of a simplicial set `X` and a
subcomplex `A`, whose elements of degree `n` are the functions on the nondegenerate `n`-simplices of
`X` that take the value `0` on those of `A`. For `A = ⊥` this is the complex `C*(X)`. -/
def cellCochains (X : SSet.{u}) (A : X.Subcomplex) : CochainComplex (ModuleCat.{max u w} R) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of R (cellFunctions R M X A n))
    (fun n ↦ ModuleCat.ofHom ((cellCobd R M X n).restrict fun _ ↦ cellCobd_mem))
    fun _ ↦ ModuleCat.hom_ext (LinearMap.ext fun φ ↦ Subtype.ext (cellCobd_cellCobd R φ.1))

variable {M} {X Y : SSet.{u}} {A : X.Subcomplex} {B : Y.Subcomplex}

/-- The coboundary of a cellular cochain is the alternating sum over the faces. -/
theorem cellCochains_d_apply (n : ℕ) (φ : cellFunctions R M X A n) (σ : X _⦋n + 1⦌) :
    ((cellCochains R M X A).d n (n + 1) φ : cellFunctions R M X A (n + 1)).1 σ =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • φ.1 (X.δ i σ) := by
  have h : (cellCochains R M X A).d n (n + 1) =
      ModuleCat.ofHom ((cellCobd R M X n).restrict fun _ ↦ cellCobd_mem) :=
    CochainComplex.of_d (fun n ↦ ModuleCat.of R (cellFunctions R M X A n))
      (fun n ↦ ModuleCat.ofHom ((cellCobd R M X n).restrict fun _ ↦ cellCobd_mem)) n
  rw [h]
  exact cellCobd_apply R φ.1 σ

/-- The differential of the cellular cochains in terms of `TopComb.cellCobd`. -/
theorem cellCochains_d_coe (n : ℕ) (φ : cellFunctions R M X A n) :
    ((cellCochains R M X A).d n (n + 1) φ : cellFunctions R M X A (n + 1)).1 =
      cellCobd R M X n φ.1 :=
  funext fun σ ↦ (cellCochains_d_apply R n φ σ).trans (cellCobd_apply R φ.1 σ).symm

variable (M) in
/-- **The map of cellular cochains** `C*(Y, B) → C*(X, A)`, `φ ↦ φ ∘ f`, induced by a map
`f : X → Y` of simplicial sets with `f(A) ⊆ B`. -/
def cellCochainsMap (f : X ⟶ Y) (h : A ≤ B.preimage f) :
    cellCochains R M Y B ⟶ cellCochains R M X A :=
  CochainComplex.ofHom
    (fun n ↦ ModuleCat.ofHom ((LinearMap.funLeft R M (f.app (op ⦋n⦌))).restrict
      fun _ hφ ↦ ⟨fun _ hσ ↦ hφ.1 _ (degenerate_app_apply hσ f), fun σ hσ ↦ hφ.2 _ (h _ hσ)⟩))
    fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun φ ↦ Subtype.ext (funext fun σ ↦ by
      refine (cellCochains_d_apply R n _ σ).trans (Eq.trans ?_
        (cellCochains_d_apply R n (φ : cellFunctions R M Y B n) (f.app (op ⦋n + 1⦌) σ)).symm)
      exact Finset.sum_congr rfl fun i _ ↦ congrArg (fun x ↦ (-1 : ℤ) ^ (i : ℕ) • φ.1 x)
        (SSet.δ_naturality_apply f i σ)))

theorem cellCochainsMap_f_apply (f : X ⟶ Y) (h : A ≤ B.preimage f) (n : ℕ)
    (φ : cellFunctions R M Y B n) (σ : X _⦋n⦌) :
    ((cellCochainsMap R M f h).f n φ : cellFunctions R M X A n).1 σ =
      φ.1 (f.app (op ⦋n⦌) σ) := rfl

end Cochains

/-! ### Cell filtrations -/

section Filtration

variable (R : Type*) [Ring R] (M : Type w) [AddCommGroup M] [Module R M] {X Y : SSet.{u}}

/-- The cochains `F^p Cⁿ = Cⁿ(X, X_{p-1})` as a submodule of `Cⁿ(X)`. -/
def cellFiltrationSub (F : ℤ →o X.Subcomplex) (p : ℤ) (n : ℕ) :
    Submodule R ((cellCochains R M X ⊥).X n) :=
  (cellFunctions R M X (F (p - 1)) n).submoduleOf (cellFunctions R M X ⊥ n)

variable {M}

theorem mem_cellFiltrationSub {F : ℤ →o X.Subcomplex} {p : ℤ} {n : ℕ}
    (φ : cellFunctions R M X ⊥ n) :
    φ ∈ cellFiltrationSub R M F p n ↔ ∀ σ ∈ (F (p - 1)).obj (op ⦋n⦌), φ.1 σ = 0 :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨φ.2.1, h⟩⟩

theorem cellFiltrationSub_anti (F : ℤ →o X.Subcomplex) {p q : ℤ} (h : p ≤ q) (n : ℕ) :
    cellFiltrationSub R M F q n ≤ cellFiltrationSub R M F p n :=
  fun φ hφ ↦ cellFunctions_anti (R := R) (M := M) (F.monotone (sub_le_sub_right h 1)) n
    (show (φ : cellFunctions R M X ⊥ n).1 ∈ cellFunctions R M X (F (q - 1)) n from hφ)

theorem cellFiltrationSub_d_mem (F : ℤ →o X.Subcomplex) (p : ℤ) (n m : ℕ)
    (φ : (cellCochains R M X ⊥).X n) (hφ : φ ∈ cellFiltrationSub R M F p n) :
    (cellCochains R M X ⊥).d n m φ ∈ cellFiltrationSub R M F p m := by
  by_cases h : n + 1 = m
  · subst h
    change ((cellCochains R M X ⊥).d n (n + 1) φ : cellFunctions R M X ⊥ (n + 1)).1 ∈
      cellFunctions R M X (F (p - 1)) (n + 1)
    exact (cellCochains_d_coe R n (φ : cellFunctions R M X ⊥ n)).symm ▸ cellCobd_mem hφ
  · rw [(cellCochains R M X ⊥).shape n m h]
    exact zero_mem _

variable (M)

/-- **The filtration given by a cell filtration.** For subcomplexes `X_i` of `X`, increasing in
`i ∈ ℤ`, the cellular cochains `C*(X)` have the decreasing filtration `F^p = C*(X, X_{p-1})` by the
functions that vanish on the cells of `X_{p-1}`. The complex `C*(X)` is extended by zero to negative
degrees. -/
def cellFiltration (F : ℤ →o X.Subcomplex) :
    CochainFiltration ((cellCochains R M X ⊥).extend ComplexShape.embeddingUpNat) :=
  CochainFiltration.ofNat (cellFiltrationSub R M F) (fun h ↦ cellFiltrationSub_anti R F h)
    (cellFiltrationSub_d_mem R F)

/-- If `X_{a-1} = ∅` and `X_b = X`, then `C*(X) = F^a ⊇ ⋯ ⊇ F^b ⊇ F^{b+1} = 0`. -/
theorem isFiniteBetween_cellFiltration {F : ℤ →o X.Subcomplex} {a b : ℤ} (ha : F (a - 1) = ⊥)
    (hb : F b = ⊤) : (cellFiltration R M F).IsFiniteBetween a b := by
  refine CochainFiltration.isFiniteBetween_ofEmbedding _ (fun h ↦ cellFiltrationSub_anti R F h)
    (cellFiltrationSub_d_mem R F) (fun n ↦ ?_) fun n ↦ ?_
  · refine eq_top_iff.2 fun φ _ ↦ (mem_cellFiltrationSub R (M := M) φ).2 fun σ hσ ↦ ?_
    rw [ha] at hσ
    exact absurd hσ (Set.notMem_empty σ)
  · refine eq_bot_iff.2 fun φ hφ ↦ (Submodule.mem_bot R).2 (Subtype.ext (funext fun σ ↦ ?_))
    refine (mem_cellFiltrationSub R (M := M) φ).1 hφ σ ?_
    rw [add_sub_cancel_right, hb]
    trivial

/-! ### The first pages -/

section Pages

variable (F : ℤ →o X.Subcomplex) (p : ℤ)

/-- The subcomplex `X_{p-1}` of the simplicial set `X_p`. -/
abbrev cellStage : (F p : SSet.{u}).Subcomplex := (F (p - 1)).preimage (F p).ι

/-- The restriction of a function on the cells of `X` that vanishes on the cells of `X_{p-1}` to the
cells of `X_p`. -/
def cellRestrict (n : ℕ) :
    cellFiltrationSub R M F p n →ₗ[R] (cellCochains R M (F p : SSet.{u}) (cellStage F p)).X n :=
  ((LinearMap.funLeft R M ((F p).ι.app (op ⦋n⦌))) ∘ₗ (cellFunctions R M X ⊥ n).subtype ∘ₗ
    (cellFiltrationSub R M F p n).subtype).codRestrict (cellFunctions R M _ (cellStage F p) n)
      fun φ ↦ ⟨fun _ hσ ↦ φ.2.1 _ (degenerate_app_apply hσ _), fun _ hσ ↦ φ.2.2 _ hσ⟩

theorem cellRestrict_apply (n : ℕ) (φ : cellFiltrationSub R M F p n)
    (σ : (F p : SSet.{u}) _⦋n⦌) :
    (cellRestrict R M F p n φ : cellFunctions R M _ (cellStage F p) n).1 σ =
      (φ.1 : cellFunctions R M X ⊥ n).1 σ.1 := rfl

theorem cellRestrict_d (n m : ℕ) (φ : cellFiltrationSub R M F p n) :
    (cellCochains R M (F p : SSet.{u}) (cellStage F p)).d n m (cellRestrict R M F p n φ) =
      cellRestrict R M F p m
        ⟨(cellCochains R M X ⊥).d n m φ.1, cellFiltrationSub_d_mem R F p n m φ.1 φ.2⟩ := by
  by_cases h : n + 1 = m
  · subst h
    refine Subtype.ext (funext fun σ ↦ ?_)
    refine (cellCochains_d_apply R n (cellRestrict R M F p n φ) σ).trans ?_
    exact (cellCochains_d_apply R n (φ.1 : cellFunctions R M X ⊥ n) σ.1).symm
  · rw [(cellCochains R M _ (cellStage F p)).shape n m h]
    refine Subtype.ext (funext fun σ ↦ ?_)
    refine Eq.symm ((cellRestrict_apply R M F p m _ σ).trans ?_)
    exact congrArg (fun u : (cellCochains R M X ⊥).X n ⟶ (cellCochains R M X ⊥).X m ↦
      (u φ.1 : cellFunctions R M X ⊥ m).1 σ.1) ((cellCochains R M X ⊥).shape n m h)

theorem cellRestrict_eq_zero_iff (n : ℕ) (φ : cellFiltrationSub R M F p n) :
    cellRestrict R M F p n φ = 0 ↔ φ.1 ∈ cellFiltrationSub R M F (p + 1) n := by
  refine Iff.trans ?_ (mem_cellFiltrationSub R (φ.1 : cellFunctions R M X ⊥ n)).symm
  rw [add_sub_cancel_right]
  exact ⟨fun h σ hσ ↦ congrFun (congrArg Subtype.val h) ⟨σ, hσ⟩,
    fun h ↦ Subtype.ext (funext fun σ ↦ h σ.1 σ.2)⟩

open Classical in
theorem surjective_cellRestrict (n : ℕ) : Function.Surjective (cellRestrict R M F p n) := by
  intro ψ
  obtain ⟨ψ, hψ⟩ : cellFunctions R M _ (cellStage F p) n := ψ
  let φ : X _⦋n⦌ → M := fun σ ↦ if h : σ ∈ (F p).obj (op ⦋n⦌) then ψ ⟨σ, h⟩ else 0
  have h₁ : ∀ σ ∈ X.degenerate n, φ σ = 0 := fun σ hσ ↦ by
    by_cases h : σ ∈ (F p).obj (op ⦋n⦌)
    · exact (dite_eq_left h).trans (hψ.1 _ ((Subcomplex.mem_degenerate_iff _ _).2 hσ))
    · exact dite_eq_right h
  have h₂ : ∀ σ ∈ (F (p - 1)).obj (op ⦋n⦌), φ σ = 0 := fun σ hσ ↦ by
    have h : σ ∈ (F p).obj (op ⦋n⦌) := F.monotone (by lia : p - 1 ≤ p) _ hσ
    exact (dite_eq_left h).trans (hψ.2 ⟨σ, h⟩ hσ)
  refine ⟨⟨⟨φ, h₁, fun σ hσ ↦ absurd hσ (Set.notMem_empty σ)⟩, h₁, h₂⟩, ?_⟩
  exact Subtype.ext (funext fun σ ↦ dite_eq_left σ.2)

/-- **The page `E₀` of a cell filtration**: `E₀^{p,q} ≅ C^{p+q}(X_p, X_{p-1})`. -/
def cellPageZeroEquiv {q : ℤ} {n : ℕ} (hn : p + q = n) :
    ((cellFiltration R M F).spectralSequence.page 0).X (p, q) ≃ₗ[R]
      (cellCochains R M (F p : SSet.{u}) (cellStage F p)).X n :=
  CochainFiltration.zerothPageEquivOfEmbedding _ (fun h ↦ cellFiltrationSub_anti R F h)
    (cellFiltrationSub_d_mem R F) (cellRestrict R M F p)
    (cellRestrict_d R M F p) (surjective_cellRestrict R M F p) (cellRestrict_eq_zero_iff R M F p) hn

/-- **The page `E₁` of a cell filtration**: `E₁^{p,q} ≅ H^{p+q}(X_p, X_{p-1})`. -/
def cellPageOneEquiv {q : ℤ} {n : ℕ} (hn : p + q = n) :
    ((cellFiltration R M F).spectralSequence.page 1).X (p, q) ≃ₗ[R]
      (cellCochains R M (F p : SSet.{u}) (cellStage F p)).homology n :=
  CochainFiltration.firstPageEquivOfEmbedding _ (fun h ↦ cellFiltrationSub_anti R F h)
    (cellFiltrationSub_d_mem R F) (cellRestrict R M F p)
    (cellRestrict_d R M F p) (surjective_cellRestrict R M F p) (cellRestrict_eq_zero_iff R M F p) hn

end Pages

/-! ### Skeleta and pullbacks -/

variable (X) in
/-- The filtration of a simplicial set by skeleta: `X_i` is the `i`-skeleton, generated by the
simplices of dimension at most `i`, and `X_i = ∅` for `i < 0`. -/
def skeleta : ℤ →o X.Subcomplex where
  toFun i := X.skeleton (i + 1).toNat
  monotone' i j h := X.skeleton.monotone (Int.toNat_le_toNat (by lia))

theorem skeleta_of_neg {i : ℤ} (hi : i < 0) : skeleta X i = ⊥ := by
  change X.skeleton (i + 1).toNat = ⊥
  rw [Int.toNat_of_nonpos (by lia), skeleton_zero]

/-- **The filtration by skeleta** of the cellular cochains is `F^p Cⁿ = Cⁿ` for `p ≤ n` and
`F^p Cⁿ = 0` for `p > n`. -/
theorem cellFiltrationSub_skeleta (p : ℤ) (n : ℕ) :
    cellFiltrationSub R M (skeleta X) p n = if p ≤ n then ⊤ else ⊥ := by
  split_ifs with h
  · refine eq_top_iff.2 fun φ _ ↦ (mem_cellFiltrationSub R (M := M) φ).2 fun σ hσ ↦ ?_
    refine φ.2.1 σ ?_
    by_contra hd
    have := (mem_skeleton_obj_iff_of_nonDegenerate (X := X) ⟨σ, by
      rwa [mem_nonDegenerate_iff_notMem_degenerate]⟩ (p - 1 + 1).toNat).1 hσ
    lia
  · refine eq_bot_iff.2 fun φ hφ ↦ (Submodule.mem_bot R).2 (Subtype.ext (funext fun σ ↦ ?_))
    exact (mem_cellFiltrationSub R (M := M) φ).1 hφ σ (X.mem_skeleton σ (by lia))

/-- **The pullback of a filtration** `Y_i` of `Y` along a map `f : X → Y`: the subcomplexes
`X_i = f⁻¹(Y_i)`. -/
def pullbackFiltration (f : X ⟶ Y) (F : ℤ →o Y.Subcomplex) : ℤ →o X.Subcomplex where
  toFun i := (F i).preimage f
  monotone' _ _ h _ _ hσ := F.monotone h _ hσ

theorem mem_pullbackFiltration (f : X ⟶ Y) (F : ℤ →o Y.Subcomplex) (i : ℤ) {n : ℕ} (σ : X _⦋n⦌) :
    σ ∈ (pullbackFiltration f F i).obj (op ⦋n⦌) ↔ f.app (op ⦋n⦌) σ ∈ (F i).obj (op ⦋n⦌) := Iff.rfl

/-! ### Maps -/

variable {F : ℤ →o X.Subcomplex} {G : ℤ →o Y.Subcomplex} (f : X ⟶ Y)

/-- The map `C*(Y) → C*(X)`, `φ ↦ φ ∘ f`, of cellular cochains. -/
abbrev cellPull : cellCochains R M Y ⊥ ⟶ cellCochains R M X ⊥ :=
  cellCochainsMap R M f (B := ⊥) bot_le

/-- The map `C*(Y) → C*(X)` of cellular cochains, on the extensions by zero to degrees in `ℤ`. -/
abbrev cellExtendMap :
    (cellCochains R M Y ⊥).extend ComplexShape.embeddingUpNat ⟶
      (cellCochains R M X ⊥).extend ComplexShape.embeddingUpNat :=
  extendMap (cellPull R M f) ComplexShape.embeddingUpNat

/-- **Maps of filtered spaces**: if `f(X_i) ⊆ Y_i` for all `i`, then `f` induces a map of filtered
complexes `C*(Y) → C*(X)`. Its map of spectral sequences is
`TopComb.CochainFiltration.spectralSequenceMap`. -/
theorem isMap_cellCochainsMap (h : ∀ i, F i ≤ (G i).preimage f) :
    CochainFiltration.IsMap (cellFiltration R M G) (cellFiltration R M F)
      (cellExtendMap R M f) :=
  CochainFiltration.isMap_extendMap (hS := fun h ↦ cellFiltrationSub_anti R G h)
    (hd := cellFiltrationSub_d_mem R G) (hS' := fun h ↦ cellFiltrationSub_anti R F h)
    (hd' := cellFiltrationSub_d_mem R F) fun p _ φ hφ ↦
      ⟨fun _ hσ ↦ φ.2.1 _ (degenerate_app_apply hσ f), fun _ hσ ↦ hφ.2 _ (h (p - 1) _ hσ)⟩

/-- **Isomorphisms of the cohomology.** Let `f : X → Y` be a map with `f(X_i) ⊆ Y_i` for finite cell
filtrations. If the map of spectral sequences is bijective on all entries of some page, then `f`
induces bijections `Hⁿ(Y) → Hⁿ(X)`. -/
theorem bijective_homologyMap_cellCochainsMap (h : ∀ i, F i ≤ (G i).preimage f) {a b : ℤ}
    (hFa : F (a - 1) = ⊥) (hFb : F b = ⊤) (hGa : G (a - 1) = ⊥) (hGb : G b = ⊤)
    (r : ℤ) (hr : 0 ≤ r)
    (hb : ∀ i, Function.Bijective
      (((CochainFiltration.spectralSequenceMap (isMap_cellCochainsMap R M f h)).hom r hr).f i))
    (n : ℕ) : Function.Bijective (homologyMap (cellPull R M f) n) :=
  CochainFiltration.bijective_homologyMap_of_embedding
    (hS := fun h ↦ cellFiltrationSub_anti R G h) (hd := cellFiltrationSub_d_mem R G)
    (hS' := fun h ↦ cellFiltrationSub_anti R F h) (hd' := cellFiltrationSub_d_mem R F)
    (isMap_cellCochainsMap R M f h)
    (isFiniteBetween_cellFiltration R M hGa hGb) (isFiniteBetween_cellFiltration R M hFa hFb)
    r hr hb n

end Filtration

end TopComb
