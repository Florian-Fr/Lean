module

public import TopComb.Shelling.Cohomology

/-!
# Cohomology from an acyclic matching with maximal critical simplices

Let `X` be a nonsingular simplicial set with finitely many nondegenerate simplices, for instance the
nerve of a finite poset, with an acyclic matching whose critical simplices are one vertex and a set
`T` of maximal simplices (`TopComb.IsWedgeMatching`). If all simplices in `T` have the same
dimension, the realization of `X` is a wedge of spheres, one for each element of `T`. This file has
explicit cocycles: a function that vanishes outside of `T` is a cocycle, since the simplices in `T`
are maximal, and:

* `TopComb.IsWedgeMatching.criticalCohomologyEquiv`: the reduced cohomology in degree `n` is
  isomorphic to the module of the functions on the `n`-dimensional simplices in `T`;
* `TopComb.IsWedgeMatching.criticalCohomologyBasis`: for a ring `R`, for instance `ℤ`, the classes
  of the elementary cochains `σ*`, for `σ ∈ T` of dimension `n`, are a basis of the reduced
  cohomology in degree `n` with coefficients in `R`;
* `TopComb.IsWedgeMatching.free_cohomology`: the cohomology is free in all degrees.

For the spanning simplices of a shelling these statements are in `TopComb.Shelling.Cohomology`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: p. 197, where the critical
  simplices of a matching are used as cocycles.
-/

@[expose] public section

noncomputable section

universe u w

open CategoryTheory Opposite SSet HomologicalComplex
open scoped Simplicial

namespace TopComb

section Matching

variable {X : SSet.{u}} [X.Nonsingular]

/-- An acyclic matching on the nondegenerate simplices of `X` whose critical simplices are a vertex
`v` and the elements of a set `T` of maximal simplices that does not contain `v`. -/
structure IsWedgeMatching (A : PosetMatching X.N) (v : X.N) (T : Set X.N) : Prop where
  /-- The matching is acyclic. -/
  isAcyclic : A.IsAcyclic
  /-- The critical simplices are `v` and the elements of `T`. -/
  critical_eq : A.critical = insert v T
  /-- The simplex `v` is a vertex. -/
  dim_eq_zero : v.dim = 0
  /-- The vertex `v` is not in `T`. -/
  notMem : v ∉ T
  /-- The elements of `T` are maximal. -/
  isMax : ∀ σ ∈ T, IsMax σ

/-- The simplices of dimension `n` in a set `T` of nondegenerate simplices. -/
abbrev CriticalSimplex (T : Set X.N) (n : ℕ) : Type u :=
  {σ : X.nonDegenerate n // N.mk σ.1 σ.2 ∈ T}

end Matching

namespace IsWedgeMatching

variable {R : Type*} [Ring R] {M : Type w} [AddCommGroup M] [Module R M] {X : SSet.{u}}
  [X.Nonsingular] {A : PosetMatching X.N} {v : X.N} {T : Set X.N} (hA : IsWedgeMatching A v T)

include hA in
/-- A function on the simplices that vanishes on the degenerate simplices and on those that are not
in `T` is a cocycle, since the simplices in `T` are maximal. -/
theorem cellCobd_eq_zero {n : ℕ} {φ : X _⦋n⦌ → M} (h : ∀ σ ∈ X.degenerate n, φ σ = 0)
    (h' : ∀ σ hσ, N.mk σ hσ ∉ T → φ σ = 0) :
    cellCobd R M X n φ = 0 := by
  funext τ
  by_cases hτ : τ ∈ X.nonDegenerate (n + 1)
  · rw [cellCobd_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    refine (congrArg _ (h' (X.δ j τ) (AcyclicCat.facet τ hτ j).nonDegenerate ?_)).trans
      (smul_zero _)
    intro h
    have hlt := (AcyclicCat.N_covBy_iff.mpr ⟨n, τ, hτ, j, rfl, rfl⟩).lt
    exact hlt.not_isMax (hA.isMax _ h)
  · exact cellCobd_eq_zero_of_mem_degenerate h (by_contra fun h' => hτ h')

open Classical in
variable (R M T) in
/-- The extension by zero of functions on the simplices in `T` of dimension `n`. -/
def criticalExtend (n : ℕ) : (CriticalSimplex T n → M) →ₗ[R] (X _⦋n⦌ → M) where
  toFun f σ := if h : ∃ hσ : σ ∈ X.nonDegenerate n, N.mk σ hσ ∈ T then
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

omit [X.Nonsingular] in
theorem criticalExtend_apply {n : ℕ} (f : CriticalSimplex T n → M) (σ : CriticalSimplex T n) :
    criticalExtend R M T n f σ.1.1 = f σ :=
  dite_eq_left (α := M) (⟨σ.1.2, σ.2⟩ : ∃ hσ : σ.1.1 ∈ X.nonDegenerate n,
    N.mk σ.1.1 hσ ∈ T)

omit [X.Nonsingular] in
theorem criticalExtend_of_mem_degenerate {n : ℕ} (f : CriticalSimplex T n → M) {σ : X _⦋n⦌}
    (hσ : σ ∈ X.degenerate n) : criticalExtend R M T n f σ = 0 :=
  dite_eq_right (α := M) fun h => h.1 hσ

omit [X.Nonsingular] in
theorem criticalExtend_of_notMem {n : ℕ} (f : CriticalSimplex T n → M) {σ : X _⦋n⦌}
    {hσ : σ ∈ X.nonDegenerate n} (h : N.mk σ hσ ∉ T) :
    criticalExtend R M T n f σ = 0 :=
  dite_eq_right (α := M) fun h' => h h'.2

omit [X.Nonsingular] in
/-- A function that vanishes on the degenerate simplices and on those that are not in `T` is the
extension by zero of its restriction. -/
theorem criticalExtend_restrict {n : ℕ} {φ : X _⦋n⦌ → M} (h : ∀ σ ∈ X.degenerate n, φ σ = 0)
    (h' : ∀ σ hσ, N.mk σ hσ ∉ T → φ σ = 0) :
    criticalExtend R M T n (fun σ => φ σ.1.1) = φ := by
  funext σ
  by_cases hσ : σ ∈ X.nonDegenerate n
  · by_cases hs : N.mk σ hσ ∈ T
    · exact criticalExtend_apply (R := R) (fun σ : CriticalSimplex T n => φ σ.1.1) ⟨⟨σ, hσ⟩, hs⟩
    · rw [criticalExtend_of_notMem _ hs, h' σ hσ hs]
  · have hσ' : σ ∈ X.degenerate n := by_contra fun h' => hσ h'
    rw [criticalExtend_of_mem_degenerate _ hσ', h σ hσ']

variable (R M) in
/-- The class in the cohomology of the cellular cochains of a function on the critical simplices of
dimension `n`. -/
def criticalClass (n : ℕ) :
    (CriticalSimplex T n → M) →ₗ[R] (cellCochains R M X ⊥).homology n :=
  cellClass R M X n ∘ₗ (criticalExtend R M T n).codRestrict _ fun f => mem_cellCocycles.mpr
    ⟨fun _ hσ => criticalExtend_of_mem_degenerate f hσ, hA.cellCobd_eq_zero
      (fun _ hσ => criticalExtend_of_mem_degenerate f hσ) fun _ _ h => criticalExtend_of_notMem f h⟩

/-- The class of a function on `T` is the class of its extension by zero. -/
theorem criticalClass_eq {n : ℕ} {f : CriticalSimplex T n → M} {φ : cellCocycles R M X n}
    (h : criticalExtend R M T n f = φ.1) : hA.criticalClass R M n f = cellClass R M X n φ :=
  congrArg (cellClass R M X n) (Subtype.ext h)

variable [_root_.Finite X.N]

include hA in
/-- The cochains on the subcomplex of the simplices that are not in `T` have the cohomology of a
point. -/
theorem exists_vertex : ∃ (c : X _⦋0⦌) (hc : c ∈ X.nonDegenerate 0), N.mk c hc ∉ T ∧
    (∀ φ : X _⦋0⦌ → M, (∀ τ hτ, N.mk τ hτ ∉ T → cellCobd R M X 0 φ τ = 0) →
      ∀ σ hσ, N.mk σ hσ ∉ T → φ σ = φ c) ∧
    ∀ (n : ℕ) (φ : X _⦋n + 1⦌ → M),
      (∀ τ hτ, N.mk τ hτ ∉ T → cellCobd R M X (n + 1) φ τ = 0) →
      ∃ ψ : X _⦋n⦌ → M, (∀ σ ∈ X.degenerate n, ψ σ = 0) ∧
        ∀ σ hσ, N.mk σ hσ ∉ T → cellCobd R M X n ψ σ = φ σ := by
  obtain ⟨hA, hcrit, hv, hvT, hmax⟩ := hA
  obtain ⟨n, ⟨c, hc⟩, rfl⟩ := v.mk_surjective
  obtain rfl : n = 0 := hv
  have hinv : A.IsInvariant Tᶜ := fun a ha => by
    refine iff_of_true (fun h => ?_) fun h => ?_
    · exact (hcrit.superset (Set.mem_insert_of_mem _ h)).2 (PosetMatching.up_mem_upper ha)
    · exact (hcrit.superset (Set.mem_insert_of_mem _ h)).1 ha
  have hc' : N.mk c hc ∈ A.critical := hcrit.superset (Set.mem_insert _ _)
  have hS : Tᶜ ∩ A.critical ⊆ {N.mk c hc} := by
    rintro y ⟨hy, hy'⟩
    exact (hcrit.subset hy').resolve_right hy
  have hlow : IsLowerSet Tᶜ := fun a b hba ha hb => ha ((hmax b hb).eq_of_le hba ▸ hb)
  exact ⟨c, hc, hvT, fun φ hφ σ hσ hσS => eq_const_of_isAcyclic (R := R) hA hc' (Set.toFinite _)
      hlow hinv hS hvT hφ hσ hσS,
    fun n φ hφ => exists_cellCobd_eq_of_isAcyclic hA hc' (Set.toFinite _) hlow hinv hS hvT hφ⟩

/-- **Cohomology in positive degrees.** Every class in `Hⁿ⁺¹(X; M)` is the class of exactly one
function on the simplices in `T` of dimension `n + 1`. -/
theorem bijective_criticalClass_succ (n : ℕ) :
    Function.Bijective (hA.criticalClass R M (n + 1)) := by
  obtain ⟨c, hc, hcs, h₀, h₁⟩ := hA.exists_vertex (R := R) (M := M)
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun f hf => ?_
    obtain ⟨ψ, hψ, hψ'⟩ := cellClass_succ_eq_zero_iff.mp hf
    have hψ' : cellCobd R M X n ψ = criticalExtend R M T (n + 1) f := hψ'
    have hclosed : ∀ τ hτ, N.mk τ hτ ∉ T →
        cellCobd R M X n ψ τ = 0 := fun τ hτ h => by
      rw [hψ', criticalExtend_of_notMem f h]
    -- the cochain `ψ` differs from a cocycle by a cochain on `T`
    have hz : cellCobd R M X n ψ = 0 := by
      cases n with
      | zero =>
        have h := hA.cellCobd_eq_zero (R := R) (φ := ψ - fun _ => ψ c)
          (fun σ hσ => (degenerate_zero_notMem σ hσ).elim) fun σ hσ hσS => by
            rw [Pi.sub_apply, h₀ ψ hclosed σ hσ hσS, sub_self]
        rw [map_sub, sub_eq_zero] at h
        rw [h]
        exact funext fun σ => cellCobd_const _ σ
      | succ n =>
        obtain ⟨θ, hθ, hθ'⟩ := h₁ n ψ hclosed
        have h := hA.cellCobd_eq_zero (R := R) (φ := ψ - cellCobd R M X n θ)
          (fun σ hσ => by rw [Pi.sub_apply, hψ σ hσ, cellCobd_eq_zero_of_mem_degenerate hθ hσ,
            sub_zero]) fun σ hσ hσS => by rw [Pi.sub_apply, hθ' σ hσ hσS, sub_self]
        rwa [map_sub, cellCobd_cellCobd, sub_zero] at h
    funext σ
    rw [← criticalExtend_apply (R := R) f σ, ← hψ', hz]
    rfl
  · intro ξ
    obtain ⟨φ, rfl⟩ := surjective_cellClass (n + 1) ξ
    obtain ⟨hφ, hφ'⟩ := mem_cellCocycles.mp φ.2
    obtain ⟨ψ, hψ, hψ'⟩ := h₁ n φ.1 fun τ _ _ => congrFun hφ' τ
    have h := criticalExtend_restrict (R := R) (T := T) (φ := φ.1 - cellCobd R M X n ψ)
      (fun σ hσ => by rw [Pi.sub_apply, hφ σ hσ, cellCobd_eq_zero_of_mem_degenerate hψ hσ,
        sub_zero]) fun σ hσ hσS => by rw [Pi.sub_apply, hψ' σ hσ hσS, sub_self]
    have hd : cellCobd R M X n ψ ∈ cellCocycles R M X (n + 1) := mem_cellCocycles.mpr
      ⟨fun σ hσ => cellCobd_eq_zero_of_mem_degenerate hψ hσ, cellCobd_cellCobd R ψ⟩
    refine ⟨_, (hA.criticalClass_eq (φ := φ - ⟨_, hd⟩) h).trans ?_⟩
    rw [map_sub, (cellClass_succ_eq_zero_iff (φ := ⟨_, hd⟩)).mpr ⟨ψ, hψ, rfl⟩, sub_zero]

/-- **Cohomology in degree zero.** Every class in `H⁰(X; M)` is in exactly one way the sum of the
class of a function on the simplices in `T` of dimension `0` and the class of a constant function
on the vertices. -/
theorem bijective_criticalClass_zero : Function.Bijective
    ((hA.criticalClass R M 0).coprod (cellClass R M X 0 ∘ₗ constCocycle R X)) := by
  obtain ⟨c, hc, hcs, h₀, -⟩ := hA.exists_vertex (R := R) (M := M)
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun ⟨f, m⟩ hf => ?_
    have h := injective_cellClass_zero ((map_add (cellClass R M X 0) _ _).trans
      (hf.trans (map_zero _).symm))
    have h : criticalExtend R M T 0 f + (fun _ => m) = 0 := congrArg Subtype.val h
    obtain rfl : m = 0 := by
      have := congrFun h c
      rwa [Pi.add_apply, criticalExtend_of_notMem f hcs, zero_add] at this
    refine Prod.ext (funext fun σ => ?_) rfl
    have := congrFun h σ.1.1
    rwa [Pi.add_apply, criticalExtend_apply, add_zero] at this
  · intro ξ
    obtain ⟨φ, rfl⟩ := surjective_cellClass 0 ξ
    obtain ⟨hφ, hφ'⟩ := mem_cellCocycles.mp φ.2
    have h := criticalExtend_restrict (R := R) (T := T) (φ := φ.1 - fun _ => φ.1 c)
      (fun σ hσ => (degenerate_zero_notMem σ hσ).elim) fun σ hσ hσS => by
        rw [Pi.sub_apply, h₀ φ.1 (fun τ _ _ => congrFun hφ' τ) σ hσ hσS, sub_self]
    refine ⟨(fun σ => (φ.1 - fun _ => φ.1 c : X _⦋0⦌ → M) σ.1.1, φ.1 c), ?_⟩
    rw [LinearMap.coprod_apply, hA.criticalClass_eq (φ := φ - constCocycle R X (φ.1 c)) h, map_sub]
    exact sub_add_cancel _ _

/-- **The reduced cohomology**: in degree `n` it is the module of the functions from
the set of the `n`-dimensional simplices in `T` to the module of coefficients. -/
def criticalCohomologyEquiv (n : ℕ) :
    (CriticalSimplex T n → M) ≃ₗ[R] reducedCellCohomology R M X n :=
  LinearEquiv.ofBijective ((pointClasses R M X n).mkQ ∘ₗ hA.criticalClass R M n) (by
    cases n with
    | zero =>
      have h := hA.bijective_criticalClass_zero (R := R) (M := M)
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
      have h := hA.bijective_criticalClass_succ (R := R) (M := M) n
      refine Function.Bijective.comp (g := (pointClasses R M X (n + 1)).mkQ)
        ⟨?_, Submodule.mkQ_surjective _⟩ h
      rw [← LinearMap.ker_eq_bot, Submodule.ker_mkQ, pointClasses_succ])

theorem criticalCohomologyEquiv_apply (n : ℕ) (f : CriticalSimplex T n → M) :
    hA.criticalCohomologyEquiv n f = (pointClasses R M X n).mkQ (hA.criticalClass R M n f) := rfl

/-! ### Elementary cochains and bases -/

section Basis

variable (R : Type w) [Ring R]

omit [X.Nonsingular] [_root_.Finite X.N] in
theorem criticalExtend_single {n : ℕ} [DecidableEq (CriticalSimplex T n)]
    (σ : CriticalSimplex T n) :
    criticalExtend R R T n (Pi.single σ 1) = elementaryCochain R σ.1.1 := by
  classical
  funext τ
  by_cases hτ : ∃ hτ : τ ∈ X.nonDegenerate n, N.mk τ hτ ∈ T
  · refine (criticalExtend_apply (R := R) _ ⟨⟨τ, hτ.1⟩, hτ.2⟩).trans ?_
    rw [elementaryCochain, Pi.single_apply, Pi.single_apply]
    exact if_congr (Subtype.ext_iff.trans Subtype.ext_iff) rfl rfl
  · refine (dite_eq_right (α := R) hτ).trans (Eq.symm ?_)
    refine Pi.single_eq_of_ne (fun h => hτ ?_) _
    exact h ▸ ⟨σ.1.2, σ.2⟩

include hA in
omit [_root_.Finite X.N] in
/-- The elementary cochain of a simplex in `T` is a cocycle. -/
theorem elementaryCochain_mem {n : ℕ} (σ : CriticalSimplex T n) :
    elementaryCochain R σ.1.1 ∈ cellCocycles R R X n := by
  classical
  rw [← criticalExtend_single]
  exact mem_cellCocycles.mpr
    ⟨fun _ hσ => criticalExtend_of_mem_degenerate _ hσ, hA.cellCobd_eq_zero
      (fun _ hσ => criticalExtend_of_mem_degenerate _ hσ) fun _ _ h => criticalExtend_of_notMem _ h⟩

omit [X.Nonsingular] in
variable (T) in
theorem finite_criticalSimplex (n : ℕ) : _root_.Finite (CriticalSimplex T n) :=
  .of_injective (fun σ => N.mk σ.1.1 σ.1.2) fun _ _ h =>
    Subtype.ext (Subtype.ext (nMk_eq_nMk_iff.mp h))

/-- **A basis of the reduced cohomology**: the classes of the elementary cochains `σ*` of the
`n`-dimensional simplices `σ ∈ T`. -/
def criticalCohomologyBasis (n : ℕ) :
    Module.Basis (CriticalSimplex T n) R (reducedCellCohomology R R X n) :=
  have := finite_criticalSimplex T n
  (Pi.basisFun R (CriticalSimplex T n)).map (hA.criticalCohomologyEquiv n)

theorem criticalCohomologyBasis_apply (n : ℕ) (σ : CriticalSimplex T n) :
    hA.criticalCohomologyBasis R n σ = (pointClasses R R X n).mkQ
      (cellClass R R X n ⟨elementaryCochain R σ.1.1, hA.elementaryCochain_mem R σ⟩) := by
  classical
  have := finite_criticalSimplex T n
  rw [criticalCohomologyBasis, Module.Basis.map_apply, Pi.basisFun_apply,
    criticalCohomologyEquiv_apply]
  exact congrArg _ (hA.criticalClass_eq (criticalExtend_single R σ))

include hA in
/-- The rank of the reduced cohomology in degree `n` is the number of the `n`-dimensional simplices
in `T`. -/
theorem finrank_reducedCellCohomology [StrongRankCondition R] (n : ℕ) :
    Module.finrank R (reducedCellCohomology R R X n) = Nat.card (CriticalSimplex T n) :=
  Module.finrank_eq_nat_card_basis (hA.criticalCohomologyBasis R n)

include hA in
/-- The cohomology of a simplicial set with such a matching is free, in all degrees. -/
theorem free_cohomology (n : ℕ) : Module.Free R ((cellCochains R R X ⊥).homology n) := by
  have := finite_criticalSimplex T n
  cases n with
  | zero => exact .of_equiv (LinearEquiv.ofBijective _ hA.bijective_criticalClass_zero)
  | succ n => exact .of_equiv (LinearEquiv.ofBijective _ (hA.bijective_criticalClass_succ n))

end Basis

end IsWedgeMatching

end TopComb
