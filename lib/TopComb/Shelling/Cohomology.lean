module

public import Mathlib.LinearAlgebra.StdBasis
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TopComb.Shelling.MatchingCochains
public import TopComb.Shelling.Realization
public import TopComb.SpectralSequence.CellHomology
public import TopComb.Trisp.Cohomology

@[expose] public section

/-!
# The cohomology of a shellable complex

Let `X` be a nonsingular simplicial set, for instance the simplicial set of a simplicial complex
with ordered vertices or the nerve of an acyclic category, whose nondegenerate simplices have a
shelling `F`, not necessarily pure, with a finite nonempty index set. Let `Σ` be the set of the
spanning simplices. The cellular cochains `C*(X; M)` with values in a module `M` are the functions
on the nondegenerate simplices (`TopComb.cellCochains`). A function that vanishes outside `Σ` is a
cocycle, since the simplices in `Σ` are maximal, and:

* `TopComb.FaceLabeling.IsShelling.bijective_spanningClass_succ`,
  `TopComb.FaceLabeling.IsShelling.bijective_spanningClass_zero`: `Hⁿ(X; M)` consists of the classes
  of the functions on the `n`-dimensional simplices in `Σ`, and in degree `0` of the sums of these
  classes and the classes of constant functions, in a unique way.
* `TopComb.FaceLabeling.IsShelling.spanningCohomologyEquiv`: hence the reduced cohomology in degree
  `n` is isomorphic to the module of the functions from the `n`-dimensional simplices in `Σ` to `M`.
* `TopComb.FaceLabeling.IsShelling.spanningCohomologyBasis`: for a ring `R`, for instance `ℤ`, the
  reduced cohomology with coefficients in `R` is free, and the classes of the elementary cochains
  `σ*`, for `σ ∈ Σ` of dimension `n`, are a basis in degree `n`. The cohomology in positive degrees
  and in degree `0` is free as well (`TopComb.FaceLabeling.IsShelling.free_cohomology`).
* `TopComb.FaceLabeling.IsShelling.complexCohomologyBasis`: the same for a generalized simplicial
  complex with ordered vertices.

The reduced cohomology `TopComb.reducedCellCohomology` is the quotient of the cohomology by the
image of the cohomology of a point. It differs from the cohomology only in degree `0`, where the
classes of the constant functions are divided out.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Theorem 12.3(3), p. 213.
-/

noncomputable section

universe u w w' v

open CategoryTheory Opposite SSet HomologicalComplex
open scoped Simplicial

namespace TopComb

/-! ### Classes of cocycles -/

section Classes

variable {R : Type*} [Ring R] {M : Type w} [AddCommGroup M] [Module R M] {X : SSet.{u}}

variable (R M X) in
/-- The cocycles of degree `n`, as functions on the `n`-simplices. -/
def cellCocycles (n : ℕ) : Submodule R (X _⦋n⦌ → M) :=
  cellFunctions R M X ⊥ n ⊓ LinearMap.ker (cellCobd R M X n)

theorem mem_cellCocycles {n : ℕ} {φ : X _⦋n⦌ → M} : φ ∈ cellCocycles R M X n ↔
    (∀ σ ∈ X.degenerate n, φ σ = 0) ∧ cellCobd R M X n φ = 0 := by
  refine and_congr ⟨fun h => h.1, fun h => ⟨h, fun σ hσ => ?_⟩⟩ LinearMap.mem_ker
  exact absurd hσ (Set.notMem_empty σ)

variable (R M X) in
/-- The class of a cocycle in the cohomology of the cellular cochains. -/
def cellClass (n : ℕ) : cellCocycles R M X n →ₗ[R] (cellCochains R M X ⊥).homology n :=
  (cellCochains R M X ⊥).moduleCatHomologyClass (m := n + 1) (by simp)
    (Submodule.inclusion inf_le_left :
      cellCocycles R M X n →ₗ[R] cellFunctions R M X ⊥ n)
    fun φ => Subtype.ext ((cellCochains_d_coe R n _).trans (LinearMap.mem_ker.mp φ.2.2))

theorem surjective_cellClass (n : ℕ) : Function.Surjective (cellClass R M X n) := by
  refine (cellCochains R M X ⊥).moduleCatHomologyClass_surjective _ _ _ fun φ hφ => ?_
  exact ⟨⟨(φ : cellFunctions R M X ⊥ n).1, (φ : cellFunctions R M X ⊥ n).2, LinearMap.mem_ker.mpr
    ((cellCochains_d_coe R n _).symm.trans (congrArg Subtype.val hφ))⟩, rfl⟩

/-- The class of a cocycle of positive degree is zero if and only if it is a coboundary. -/
theorem cellClass_succ_eq_zero_iff {n : ℕ} {φ : cellCocycles R M X (n + 1)} :
    cellClass R M X (n + 1) φ = 0 ↔
      ∃ ψ : X _⦋n⦌ → M, (∀ σ ∈ X.degenerate n, ψ σ = 0) ∧ cellCobd R M X n ψ = φ.1 := by
  refine ((cellCochains R M X ⊥).moduleCatHomologyClass_eq_zero_iff _ _ _ (p := n)
    (by simp) φ).trans ⟨?_, ?_⟩
  · rintro ⟨ψ, h⟩
    exact ⟨(ψ : cellFunctions R M X ⊥ n).1, (ψ : cellFunctions R M X ⊥ n).2.1,
      (cellCochains_d_coe R n _).symm.trans (congrArg Subtype.val h)⟩
  · rintro ⟨ψ, h, h'⟩
    exact ⟨(⟨ψ, h, fun σ hσ => absurd hσ (Set.notMem_empty σ)⟩ : cellFunctions R M X ⊥ n),
      Subtype.ext ((cellCochains_d_coe R n _).trans h')⟩

/-- The class of a cocycle of degree `0` is zero only if the cocycle is zero. -/
theorem injective_cellClass_zero : Function.Injective (cellClass R M X 0) := by
  refine (injective_iff_map_eq_zero _).mpr fun φ h => ?_
  obtain ⟨ψ, h⟩ := ((cellCochains R M X ⊥).moduleCatHomologyClass_eq_zero_iff _ _ _ (p := 0)
    (by simp) φ).mp h
  rw [(cellCochains R M X ⊥).shape 0 0 (by simp)] at h
  exact Subtype.ext (congrArg Subtype.val h).symm

theorem degenerate_zero_notMem (σ : X _⦋0⦌) : σ ∉ X.degenerate 0 := by
  rw [X.degenerate_zero]
  exact Set.notMem_empty σ

variable (R X) in
/-- The constant functions on the vertices, as cocycles. -/
def constCocycle : M →ₗ[R] cellCocycles R M X 0 where
  toFun m := ⟨fun _ => m, mem_cellCocycles.mpr
    ⟨fun σ hσ => (degenerate_zero_notMem σ hσ).elim, funext fun σ => cellCobd_const m σ⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Classes

/-! ### Reduced cohomology -/

section Reduced

variable (R : Type*) [Ring R] (M : Type w) [AddCommGroup M] [Module R M]

variable {R M} in
/-- The pullback of a cocycle along a map of simplicial sets is a cocycle, and its class is the
image of the class. -/
theorem exists_homologyMap_cellClass {X Y : SSet.{u}} (f : X ⟶ Y) {n : ℕ}
    (φ : cellCocycles R M Y n) : ∃ h : φ.1 ∘ f.app (op ⦋n⦌) ∈ cellCocycles R M X n,
      homologyMap (cellPull R M f) n (cellClass R M Y n φ) = cellClass R M X n ⟨_, h⟩ := by
  let g : cellCocycles R M Y n →ₗ[R] cellCocycles R M X n :=
    (LinearMap.funLeft R M (f.app (op ⦋n⦌))).restrict fun ψ hψ => by
      let ψ' : (cellCochains R M Y ⊥).X n := (⟨ψ, hψ.1⟩ : cellFunctions R M Y ⊥ n)
      have h₀ : (cellCochains R M Y ⊥).d n (n + 1) ψ' = 0 :=
        Subtype.ext ((cellCochains_d_coe R n _).trans (LinearMap.mem_ker.mp hψ.2))
      have h := (cellPull R M f).d_apply_eq_zero_of_d_apply_eq_zero n (n + 1) ψ' h₀
      exact ⟨((cellPull R M f).f n ψ' : cellFunctions R M X ⊥ n).2, LinearMap.mem_ker.mpr
        ((cellCochains_d_coe R n _).symm.trans (congrArg Subtype.val h))⟩
  exact ⟨(g φ).2, homologyMap_moduleCatHomologyClass _ _ _ (cellPull R M f) _ _ g
    (fun _ => rfl) φ⟩

variable (X : SSet.{u})

/-- The classes that come from the cohomology of a point. -/
def pointClasses (n : ℕ) : Submodule R ((cellCochains R M X ⊥).homology n) :=
  LinearMap.range (homologyMap (cellPull R M (stdSimplex.isTerminalObj₀.from X)) n).hom

/-- **Reduced cohomology** of a nonempty simplicial set, in terms of cellular cochains: the quotient
of the cohomology by the image of the cohomology of a point. -/
abbrev reducedCellCohomology (n : ℕ) : Type _ :=
  (cellCochains R M X ⊥).homology n ⧸ pointClasses R M X n

/-- In degree `0` the classes from a point are the classes of the constant functions. -/
theorem pointClasses_zero :
    pointClasses R M X 0 = LinearMap.range (cellClass R M X 0 ∘ₗ constCocycle R X) := by
  have hsub : ∀ x y : (Δ[0] : SSet.{u}) _⦋0⦌, x = y := fun x y =>
    stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
  let x₀ : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.objEquiv.symm (𝟙 _)
  refine le_antisymm ?_ ?_
  · rintro _ ⟨ξ, rfl⟩
    obtain ⟨φ, rfl⟩ := surjective_cellClass 0 ξ
    obtain ⟨h, e⟩ := exists_homologyMap_cellClass (stdSimplex.isTerminalObj₀.from X) φ
    refine ⟨φ.1 x₀, Eq.trans ?_ e.symm⟩
    exact congrArg (cellClass R M X 0) (Subtype.ext (funext fun σ => congrArg φ.1 (hsub _ _)))
  · rintro _ ⟨m, rfl⟩
    obtain ⟨h, e⟩ := exists_homologyMap_cellClass (stdSimplex.isTerminalObj₀.from X)
      (constCocycle R _ m)
    exact ⟨_, e⟩

/-- In positive degrees reduced cohomology is cohomology. -/
theorem pointClasses_succ (n : ℕ) : pointClasses R M X (n + 1) = ⊥ := by
  refine eq_bot_iff.mpr ?_
  rintro _ ⟨ξ, rfl⟩
  obtain ⟨φ, rfl⟩ := surjective_cellClass (n + 1) ξ
  have : φ = 0 := by
    refine Subtype.ext (funext fun σ => (mem_cellCocycles.mp φ.2).1 σ ?_)
    rw [SSet.degenerate_eq_univ_of_hasDimensionLT (Δ[0] : SSet.{u}) 1 (n + 1) (by omega)]
    trivial
  rw [this, map_zero, map_zero]
  exact zero_mem _

end Reduced

/-! ### Cochains on the spanning simplices -/

namespace FaceLabeling.IsShelling

variable {R : Type*} [Ring R] {M : Type w} [AddCommGroup M] [Module R M] {X : SSet.{u}}
  [X.Nonsingular] {I : Type v} [LinearOrder I] {F : I → X.N}

variable (F) in
/-- The spanning simplices of dimension `n`. -/
abbrev SpanningSimplex (n : ℕ) : Type u :=
  {σ : X.nonDegenerate n // N.mk σ.1 σ.2 ∈ (nFaceLabeling X).spanning F}

variable (hF : (nFaceLabeling X).IsShelling F)

include hF in
/-- A function on the simplices that vanishes on the degenerate simplices and on those that are not
spanning is a cocycle, since the spanning simplices are maximal. -/
theorem cellCobd_eq_zero {n : ℕ} {φ : X _⦋n⦌ → M} (h : ∀ σ ∈ X.degenerate n, φ σ = 0)
    (h' : ∀ σ hσ, N.mk σ hσ ∉ (nFaceLabeling X).spanning F → φ σ = 0) :
    cellCobd R M X n φ = 0 := by
  funext τ
  by_cases hτ : τ ∈ X.nonDegenerate (n + 1)
  · rw [cellCobd_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    refine (congrArg _ (h' (X.δ j τ) (AcyclicCat.facet τ hτ j).nonDegenerate ?_)).trans
      (smul_zero _)
    rintro ⟨i, -, hi⟩
    have hlt := (AcyclicCat.N_covBy_iff.mpr ⟨n, τ, hτ, j, rfl, rfl⟩).lt
    exact hlt.not_isMax (hF.isMax_iff.mpr ⟨i, hi⟩)
  · exact cellCobd_eq_zero_of_mem_degenerate h (by_contra fun h' => hτ h')

open Classical in
variable (R M F) in
/-- The extension by zero of functions on the spanning simplices of dimension `n`. -/
def spanningExtend (n : ℕ) : (SpanningSimplex F n → M) →ₗ[R] (X _⦋n⦌ → M) where
  toFun f σ := if h : ∃ hσ : σ ∈ X.nonDegenerate n, N.mk σ hσ ∈ (nFaceLabeling X).spanning F then
    f ⟨⟨σ, h.1⟩, h.2⟩ else 0
  map_add' f g := funext fun σ => by
    dsimp only [Pi.add_apply]
    split_ifs
    · rfl
    · rw [add_zero]
  map_smul' r f := funext fun σ => by
    dsimp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs
    · rfl
    · rw [smul_zero]

theorem spanningExtend_apply {n : ℕ} (f : SpanningSimplex F n → M) (σ : SpanningSimplex F n) :
    spanningExtend R M F n f σ.1.1 = f σ :=
  dite_eq_left (α := M) (⟨σ.1.2, σ.2⟩ : ∃ hσ : σ.1.1 ∈ X.nonDegenerate n,
    N.mk σ.1.1 hσ ∈ (nFaceLabeling X).spanning F)

theorem spanningExtend_of_mem_degenerate {n : ℕ} (f : SpanningSimplex F n → M) {σ : X _⦋n⦌}
    (hσ : σ ∈ X.degenerate n) : spanningExtend R M F n f σ = 0 :=
  dite_eq_right (α := M) fun h => h.1 hσ

theorem spanningExtend_of_notMem {n : ℕ} (f : SpanningSimplex F n → M) {σ : X _⦋n⦌}
    {hσ : σ ∈ X.nonDegenerate n} (h : N.mk σ hσ ∉ (nFaceLabeling X).spanning F) :
    spanningExtend R M F n f σ = 0 :=
  dite_eq_right (α := M) fun h' => h h'.2

/-- A function that vanishes on the degenerate simplices and on those that are not spanning is the
extension by zero of its restriction. -/
theorem spanningExtend_restrict {n : ℕ} {φ : X _⦋n⦌ → M} (h : ∀ σ ∈ X.degenerate n, φ σ = 0)
    (h' : ∀ σ hσ, N.mk σ hσ ∉ (nFaceLabeling X).spanning F → φ σ = 0) :
    spanningExtend R M F n (fun σ => φ σ.1.1) = φ := by
  funext σ
  by_cases hσ : σ ∈ X.nonDegenerate n
  · by_cases hs : N.mk σ hσ ∈ (nFaceLabeling X).spanning F
    · exact spanningExtend_apply (R := R) (fun σ : SpanningSimplex F n => φ σ.1.1) ⟨⟨σ, hσ⟩, hs⟩
    · rw [spanningExtend_of_notMem _ hs, h' σ hσ hs]
  · have hσ' : σ ∈ X.degenerate n := by_contra fun h' => hσ h'
    rw [spanningExtend_of_mem_degenerate _ hσ', h σ hσ']

variable (R M) in
/-- The class in the cohomology of the cellular cochains of a function on the spanning simplices of
dimension `n`. -/
def spanningClass (n : ℕ) :
    (SpanningSimplex F n → M) →ₗ[R] (cellCochains R M X ⊥).homology n :=
  cellClass R M X n ∘ₗ (spanningExtend R M F n).codRestrict _ fun f => mem_cellCocycles.mpr
    ⟨fun _ hσ => spanningExtend_of_mem_degenerate f hσ, hF.cellCobd_eq_zero
      (fun _ hσ => spanningExtend_of_mem_degenerate f hσ) fun _ _ h => spanningExtend_of_notMem f h⟩

/-- The class of a function on the spanning simplices is the class of its extension by zero. -/
theorem spanningClass_eq {n : ℕ} {f : SpanningSimplex F n → M} {φ : cellCocycles R M X n}
    (h : spanningExtend R M F n f = φ.1) : hF.spanningClass R M n f = cellClass R M X n φ :=
  congrArg (cellClass R M X n) (Subtype.ext h)

variable [_root_.Finite I] [Nonempty I]

include hF in
/-- The cochains on the subcomplex of the simplices that are not spanning have the cohomology of a
point. -/
theorem exists_vertex_of_isShelling : ∃ (c : X _⦋0⦌) (hc : c ∈ X.nonDegenerate 0),
    N.mk c hc ∉ (nFaceLabeling X).spanning F ∧
    (∀ φ : X _⦋0⦌ → M, (∀ τ hτ, N.mk τ hτ ∉ (nFaceLabeling X).spanning F →
        cellCobd R M X 0 φ τ = 0) →
      ∀ σ hσ, N.mk σ hσ ∉ (nFaceLabeling X).spanning F → φ σ = φ c) ∧
    ∀ (n : ℕ) (φ : X _⦋n + 1⦌ → M), (∀ τ hτ, N.mk τ hτ ∉ (nFaceLabeling X).spanning F →
        cellCobd R M X (n + 1) φ τ = 0) →
      ∃ ψ : X _⦋n⦌ → M, (∀ σ ∈ X.degenerate n, ψ σ = 0) ∧
        ∀ σ hσ, N.mk σ hσ ∉ (nFaceLabeling X).spanning F → cellCobd R M X n ψ σ = φ σ := by
  obtain ⟨j₀, h₀⟩ := Finite.exists_min (id : I → I)
  obtain ⟨v, hv⟩ := (nFaceLabeling X).vert_nonempty (F j₀)
  have hv' := Finset.singleton_subset_iff.mpr hv
  have hne := Finset.singleton_nonempty v
  let x := (nFaceLabeling X).faceOn (F j₀) {v} hne hv'
  have hx : x ≤ F j₀ := faceOn_le hne hv'
  have hx' : ((nFaceLabeling X).vert x).card = 1 := by
    rw [vert_faceOn, Finset.card_singleton]
  have hns := hF.notMem_spanning_of_le h₀ hx
  obtain ⟨A, hA, hcrit⟩ := hF.exists_isAcyclic h₀ hx hx'
  rw [card_vert_nFaceLabeling] at hx'
  generalize x = x at hx' hns hcrit
  obtain ⟨n, ⟨c, hc⟩, rfl⟩ := x.mk_surjective
  obtain rfl : n = 0 := by
    change n + 1 = 1 at hx'
    omega
  have hinv : A.IsInvariant ((nFaceLabeling X).spanning F)ᶜ := fun a ha => by
    refine iff_of_true (fun h => ?_) fun h => ?_
    · exact (hcrit.superset (Set.mem_insert_of_mem _ h)).2 (PosetMatching.up_mem_upper ha)
    · exact (hcrit.superset (Set.mem_insert_of_mem _ h)).1 ha
  have hc' : N.mk c hc ∈ A.critical := hcrit.superset (Set.mem_insert _ _)
  have hS : ((nFaceLabeling X).spanning F)ᶜ ∩ A.critical ⊆ {N.mk c hc} := by
    rintro y ⟨hy, hy'⟩
    exact (hcrit.subset hy').resolve_right hy
  have : _root_.Finite X.N := hF.finite
  exact ⟨c, hc, hns, fun φ hφ σ hσ hσS => eq_const_of_isAcyclic (R := R) hA hc' (Set.toFinite _)
      hF.isLowerSet_compl_spanning hinv hS hns hφ hσ hσS,
    fun n φ hφ => exists_cellCobd_eq_of_isAcyclic hA hc' (Set.toFinite _)
      hF.isLowerSet_compl_spanning hinv hS hns hφ⟩

/-- **Cohomology in positive degrees.** Every class in `Hⁿ⁺¹(X; M)` is the class of exactly one
function on the spanning simplices of dimension `n + 1`. -/
theorem bijective_spanningClass_succ (n : ℕ) :
    Function.Bijective (hF.spanningClass R M (n + 1)) := by
  obtain ⟨c, hc, hcs, h₀, h₁⟩ := hF.exists_vertex_of_isShelling (R := R) (M := M)
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun f hf => ?_
    obtain ⟨ψ, hψ, hψ'⟩ := cellClass_succ_eq_zero_iff.mp hf
    have hψ' : cellCobd R M X n ψ = spanningExtend R M F (n + 1) f := hψ'
    have hclosed : ∀ τ hτ, N.mk τ hτ ∉ (nFaceLabeling X).spanning F →
        cellCobd R M X n ψ τ = 0 := fun τ hτ h => by
      rw [hψ', spanningExtend_of_notMem f h]
    -- the cochain `ψ` differs from a cocycle by a cochain on the spanning simplices
    have hz : cellCobd R M X n ψ = 0 := by
      cases n with
      | zero =>
        have h := hF.cellCobd_eq_zero (R := R) (φ := ψ - fun _ => ψ c)
          (fun σ hσ => (degenerate_zero_notMem σ hσ).elim) fun σ hσ hσS => by
            rw [Pi.sub_apply, h₀ ψ hclosed σ hσ hσS, sub_self]
        rw [map_sub, sub_eq_zero] at h
        rw [h]
        exact funext fun σ => cellCobd_const _ σ
      | succ n =>
        obtain ⟨θ, hθ, hθ'⟩ := h₁ n ψ hclosed
        have h := hF.cellCobd_eq_zero (R := R) (φ := ψ - cellCobd R M X n θ)
          (fun σ hσ => by rw [Pi.sub_apply, hψ σ hσ, cellCobd_eq_zero_of_mem_degenerate hθ hσ,
            sub_zero]) fun σ hσ hσS => by rw [Pi.sub_apply, hθ' σ hσ hσS, sub_self]
        rwa [map_sub, cellCobd_cellCobd, sub_zero] at h
    funext σ
    rw [← spanningExtend_apply (R := R) f σ, ← hψ', hz]
    rfl
  · intro ξ
    obtain ⟨φ, rfl⟩ := surjective_cellClass (n + 1) ξ
    obtain ⟨hφ, hφ'⟩ := mem_cellCocycles.mp φ.2
    obtain ⟨ψ, hψ, hψ'⟩ := h₁ n φ.1 fun τ _ _ => congrFun hφ' τ
    have h := spanningExtend_restrict (R := R) (F := F) (φ := φ.1 - cellCobd R M X n ψ)
      (fun σ hσ => by rw [Pi.sub_apply, hφ σ hσ, cellCobd_eq_zero_of_mem_degenerate hψ hσ,
        sub_zero]) fun σ hσ hσS => by rw [Pi.sub_apply, hψ' σ hσ hσS, sub_self]
    have hd : cellCobd R M X n ψ ∈ cellCocycles R M X (n + 1) := mem_cellCocycles.mpr
      ⟨fun σ hσ => cellCobd_eq_zero_of_mem_degenerate hψ hσ, cellCobd_cellCobd R ψ⟩
    refine ⟨_, (hF.spanningClass_eq (φ := φ - ⟨_, hd⟩) h).trans ?_⟩
    rw [map_sub, (cellClass_succ_eq_zero_iff (φ := ⟨_, hd⟩)).mpr ⟨ψ, hψ, rfl⟩, sub_zero]

/-- **Cohomology in degree zero.** Every class in `H⁰(X; M)` is in exactly one way the sum of the
class of a function on the spanning simplices of dimension `0` and the class of a constant function
on the vertices. -/
theorem bijective_spanningClass_zero : Function.Bijective
    ((hF.spanningClass R M 0).coprod (cellClass R M X 0 ∘ₗ constCocycle R X)) := by
  obtain ⟨c, hc, hcs, h₀, -⟩ := hF.exists_vertex_of_isShelling (R := R) (M := M)
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun ⟨f, m⟩ hf => ?_
    have h := injective_cellClass_zero ((map_add (cellClass R M X 0) _ _).trans
      (hf.trans (map_zero _).symm))
    have h : spanningExtend R M F 0 f + (fun _ => m) = 0 := congrArg Subtype.val h
    obtain rfl : m = 0 := by
      have := congrFun h c
      rwa [Pi.add_apply, spanningExtend_of_notMem f hcs, zero_add] at this
    refine Prod.ext (funext fun σ => ?_) rfl
    have := congrFun h σ.1.1
    rwa [Pi.add_apply, spanningExtend_apply, add_zero] at this
  · intro ξ
    obtain ⟨φ, rfl⟩ := surjective_cellClass 0 ξ
    obtain ⟨hφ, hφ'⟩ := mem_cellCocycles.mp φ.2
    have h := spanningExtend_restrict (R := R) (F := F) (φ := φ.1 - fun _ => φ.1 c)
      (fun σ hσ => (degenerate_zero_notMem σ hσ).elim) fun σ hσ hσS => by
        rw [Pi.sub_apply, h₀ φ.1 (fun τ _ _ => congrFun hφ' τ) σ hσ hσS, sub_self]
    refine ⟨(fun σ => (φ.1 - fun _ => φ.1 c : X _⦋0⦌ → M) σ.1.1, φ.1 c), ?_⟩
    rw [LinearMap.coprod_apply, hF.spanningClass_eq (φ := φ - constCocycle R X (φ.1 c)) h, map_sub]
    exact sub_add_cancel _ _

/-- **The reduced cohomology of a shellable complex**: in degree `n` it is the module of the
functions from the set of the `n`-dimensional spanning simplices to the module of coefficients. -/
def spanningCohomologyEquiv (n : ℕ) :
    (SpanningSimplex F n → M) ≃ₗ[R] reducedCellCohomology R M X n :=
  LinearEquiv.ofBijective ((pointClasses R M X n).mkQ ∘ₗ hF.spanningClass R M n) (by
    cases n with
    | zero =>
      have h := hF.bijective_spanningClass_zero (R := R) (M := M)
      constructor
      · refine (injective_iff_map_eq_zero _).mpr fun f hf => ?_
        have hf := (Submodule.Quotient.mk_eq_zero _).mp hf
        rw [pointClasses_zero] at hf
        obtain ⟨m, hm⟩ := hf
        have := h.1 (a₁ := (f, -m)) (a₂ := 0) (by
          rw [LinearMap.coprod_apply, map_neg, map_zero, hm]
          exact add_neg_cancel _)
        exact congrArg Prod.fst this
      · intro ξ
        obtain ⟨ξ, rfl⟩ := Submodule.mkQ_surjective _ ξ
        obtain ⟨⟨f, m⟩, rfl⟩ := h.2 ξ
        refine ⟨f, (Submodule.Quotient.eq _).mpr ?_⟩
        rw [pointClasses_zero, LinearMap.coprod_apply, sub_add_cancel_left]
        exact neg_mem ⟨m, rfl⟩
    | succ n =>
      have h := hF.bijective_spanningClass_succ (R := R) (M := M) n
      refine Function.Bijective.comp (g := (pointClasses R M X (n + 1)).mkQ)
        ⟨?_, Submodule.mkQ_surjective _⟩ h
      rw [← LinearMap.ker_eq_bot, Submodule.ker_mkQ, pointClasses_succ])

theorem spanningCohomologyEquiv_apply (n : ℕ) (f : SpanningSimplex F n → M) :
    hF.spanningCohomologyEquiv n f = (pointClasses R M X n).mkQ (hF.spanningClass R M n f) := rfl

end FaceLabeling.IsShelling

/-! ### Elementary cochains and bases -/

section Basis

variable (R : Type w) [Ring R] {X : SSet.{u}}

open Classical in
/-- The **elementary cochain** `σ*` of a simplex `σ`: its value is `1` at `σ` and `0` at the other
simplices. -/
def elementaryCochain {n : ℕ} (σ : X _⦋n⦌) : X _⦋n⦌ → R := Pi.single σ 1

namespace FaceLabeling.IsShelling

variable [X.Nonsingular] {I : Type v} [LinearOrder I] {F : I → X.N}

theorem spanningExtend_single {n : ℕ} [DecidableEq (SpanningSimplex F n)]
    (σ : SpanningSimplex F n) :
    spanningExtend R R F n (Pi.single σ 1) = elementaryCochain R σ.1.1 := by
  classical
  funext τ
  by_cases hτ : ∃ hτ : τ ∈ X.nonDegenerate n, N.mk τ hτ ∈ (nFaceLabeling X).spanning F
  · refine (spanningExtend_apply (R := R) _ ⟨⟨τ, hτ.1⟩, hτ.2⟩).trans ?_
    rw [elementaryCochain, Pi.single_apply, Pi.single_apply]
    exact if_congr (Subtype.ext_iff.trans Subtype.ext_iff) rfl rfl
  · refine (dite_eq_right (α := R) hτ).trans (Eq.symm ?_)
    refine Pi.single_eq_of_ne (fun h => hτ ?_) _
    exact h ▸ ⟨σ.1.2, σ.2⟩

variable (hF : (nFaceLabeling X).IsShelling F)

include hF in
/-- The elementary cochain of a spanning simplex is a cocycle. -/
theorem elementaryCochain_mem {n : ℕ} (σ : SpanningSimplex F n) :
    elementaryCochain R σ.1.1 ∈ cellCocycles R R X n := by
  classical
  rw [← spanningExtend_single]
  exact mem_cellCocycles.mpr
    ⟨fun _ hσ => spanningExtend_of_mem_degenerate _ hσ, hF.cellCobd_eq_zero
      (fun _ hσ => spanningExtend_of_mem_degenerate _ hσ) fun _ _ h => spanningExtend_of_notMem _ h⟩

include hF in
theorem finite_spanningSimplex [_root_.Finite I] (n : ℕ) : _root_.Finite (SpanningSimplex F n) :=
  have : _root_.Finite X.N := hF.finite
  .of_injective (fun σ => N.mk σ.1.1 σ.1.2) fun _ _ h =>
    Subtype.ext (Subtype.ext (nMk_eq_nMk_iff.mp h))

variable [_root_.Finite I] [Nonempty I]

/-- **A basis of the reduced cohomology of a shellable complex**: the classes of the elementary
cochains `σ*` of the spanning simplices `σ`. -/
def spanningCohomologyBasis (n : ℕ) :
    Module.Basis (SpanningSimplex F n) R (reducedCellCohomology R R X n) :=
  have := hF.finite_spanningSimplex n
  (Pi.basisFun R (SpanningSimplex F n)).map (hF.spanningCohomologyEquiv n)

theorem spanningCohomologyBasis_apply (n : ℕ) (σ : SpanningSimplex F n) :
    hF.spanningCohomologyBasis R n σ = (pointClasses R R X n).mkQ
      (cellClass R R X n ⟨elementaryCochain R σ.1.1, hF.elementaryCochain_mem R σ⟩) := by
  classical
  have := hF.finite_spanningSimplex n
  rw [spanningCohomologyBasis, Module.Basis.map_apply, Pi.basisFun_apply,
    spanningCohomologyEquiv_apply]
  exact congrArg _ (hF.spanningClass_eq (spanningExtend_single R σ))

include hF in
/-- The rank of the reduced cohomology in degree `n` is the number of the spanning simplices of
dimension `n`. -/
theorem finrank_reducedCellCohomology [StrongRankCondition R] (n : ℕ) :
    Module.finrank R (reducedCellCohomology R R X n) = Nat.card (SpanningSimplex F n) :=
  Module.finrank_eq_nat_card_basis (hF.spanningCohomologyBasis R n)

include hF in
/-- The reduced cohomology vanishes in degree `n` if the complex has no maximal simplex of dimension
`n`. In particular, for a pure shellable complex of dimension `d` it vanishes in all degrees
`n ≠ d`. -/
theorem subsingleton_reducedCellCohomology (M : Type w') [AddCommGroup M] [Module R M] {n : ℕ}
    (hn : ∀ i, (F i).dim ≠ n) : Subsingleton (reducedCellCohomology R M X n) :=
  have : IsEmpty (SpanningSimplex F n) := ⟨fun ⟨_, i, _, hi⟩ =>
    hn i (congrArg (fun x : X.N => x.dim) hi)⟩
  (hF.spanningCohomologyEquiv (M := M) n).symm.toEquiv.subsingleton

include hF in
/-- The cohomology of a shellable complex is free, in all degrees. -/
theorem free_cohomology (n : ℕ) : Module.Free R ((cellCochains R R X ⊥).homology n) := by
  have := hF.finite_spanningSimplex n
  cases n with
  | zero => exact .of_equiv (LinearEquiv.ofBijective _ hF.bijective_spanningClass_zero)
  | succ n => exact .of_equiv (LinearEquiv.ofBijective _ (hF.bijective_spanningClass_succ n))

end FaceLabeling.IsShelling

/-! ### Generalized simplicial complexes -/

open GluingData GeneralizedComplex

variable {V : Type u} [LinearOrder V] {K : GeneralizedComplex V} {I : Type v} [LinearOrder I]
  {F : I → K.Cell}

variable (K) in
/-- The cells of a generalized simplicial complex with ordered vertices are the nondegenerate
simplices of its simplicial set. -/
def GeneralizedComplex.cellOrderIsoN : K.Cell ≃o K.gluing.toSSet.N :=
  K.cellOrderIso.trans K.gluing.simplicesOrderIsoN

theorem GeneralizedComplex.cellOrderIsoN_apply {n : ℕ} (σ : K.CellOfDim n) :
    K.cellOrderIsoN σ.1 = N.mk (ofSimplex (ofCell σ)) (ofSimplex_mem_nonDegenerate _) := by
  obtain ⟨σ, h⟩ := σ
  obtain rfl : n = (K.vert σ).card - 1 := by omega
  rfl

theorem GeneralizedComplex.card_vert_cellOrderIsoN (σ : K.Cell) :
    ((nFaceLabeling K.gluing.toSSet).vert (K.cellOrderIsoN σ)).card =
      (K.faceLabeling.vert σ).card := by
  have h := K.cellOrderIsoN_apply ⟨σ, (Nat.sub_add_cancel
    (Finset.card_pos.mpr (K.vert_nonempty σ))).symm⟩
  rw [h, card_vert_nFaceLabeling]
  exact Nat.sub_add_cancel (Finset.card_pos.mpr (K.vert_nonempty σ))

variable (hF : K.faceLabeling.IsShelling F)

/-- The spanning cells of dimension `n` of a shelling of a generalized simplicial complex, as
simplices of the simplicial set. -/
def FaceLabeling.IsShelling.spanningCellEquiv (n : ℕ) :
    {σ : K.CellOfDim n // σ.1 ∈ K.faceLabeling.spanning F} ≃
      SpanningSimplex (K.cellOrderIsoN ∘ F) n :=
  Equiv.subtypeEquiv (α := K.CellOfDim n) (β := K.gluing.toSSet.nonDegenerate n)
    (nonDegenerateEquiv (S := K.gluing) n) fun σ => (hF.mem_spanning_map_orderIso K.cellOrderIsoN
    K.card_vert_cellOrderIsoN).symm.trans (iff_of_eq (congrArg
      (· ∈ (nFaceLabeling _).spanning (K.cellOrderIsoN ∘ F)) (cellOrderIsoN_apply σ)))

variable [_root_.Finite I] [Nonempty I]

/-- **The cohomology of a shellable generalized complex.** If `F` is a shelling, not necessarily
pure, of a nonempty generalized simplicial complex with ordered vertices, then the classes of the
elementary cochains `σ*`, for the spanning simplices `σ` of dimension `n`, form a basis of the
reduced simplicial cohomology in degree `n`, with coefficients in any ring. -/
def FaceLabeling.IsShelling.complexCohomologyBasis (n : ℕ) :
    Module.Basis {σ : K.CellOfDim n // σ.1 ∈ K.faceLabeling.spanning F} R
      (reducedCellCohomology R R K.gluing.toSSet n) :=
  ((hF.map_orderIso K.cellOrderIsoN K.card_vert_cellOrderIsoN).spanningCohomologyBasis R
    n).reindex (hF.spanningCellEquiv n).symm

theorem FaceLabeling.IsShelling.complexCohomologyBasis_apply (n : ℕ)
    (σ : {σ : K.CellOfDim n // σ.1 ∈ K.faceLabeling.spanning F}) :
    ∃ h, hF.complexCohomologyBasis R n σ = (pointClasses R R K.gluing.toSSet n).mkQ
      (cellClass R R K.gluing.toSSet n ⟨elementaryCochain R (ofSimplex (ofCell σ.1)), h⟩) := by
  refine ⟨(hF.map_orderIso K.cellOrderIsoN K.card_vert_cellOrderIsoN).elementaryCochain_mem R
    (hF.spanningCellEquiv n σ), ?_⟩
  rw [complexCohomologyBasis, Module.Basis.reindex_apply, Equiv.symm_symm,
    spanningCohomologyBasis_apply]
  rfl

include hF in
/-- The simplicial cohomology of a shellable generalized complex is free, in all degrees. -/
theorem FaceLabeling.IsShelling.free_complexCohomology (n : ℕ) :
    Module.Free R ((cellCochains R R K.gluing.toSSet ⊥).homology n) :=
  (hF.map_orderIso K.cellOrderIsoN K.card_vert_cellOrderIsoN).free_cohomology R n

end Basis

section Singular

variable (k : Type u) [CommRing k] (M : Type u) [AddCommGroup M] [Module k M] (X : SSet.{u})

/-- The cohomology of the cellular cochains of a simplicial set is the singular cohomology of its
geometric realization. -/
def cellCochainsHomologySingularEquiv (n : ℕ) : (cellCochains k M X ⊥).homology n ≃ₗ[k]
    |X|.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k M) n :=
  cellCochainsHomologyEquiv k M X n ≪≫ₗ
    (GluingData.singularCohomologyIsoSSet k M X n).symm.toLinearEquiv

variable {X} in
/-- The singular cohomology of the geometric realization of a shellable complex is free, in all
degrees. -/
theorem FaceLabeling.IsShelling.free_singularCohomology [X.Nonsingular] {I : Type v} [LinearOrder I]
    [_root_.Finite I] [Nonempty I] {F : I → X.N} (hF : (nFaceLabeling X).IsShelling F) (n : ℕ) :
    Module.Free k (|X|.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) :=
  have := hF.free_cohomology k n
  .of_equiv (cellCochainsHomologySingularEquiv k k X n)

end Singular

end TopComb
