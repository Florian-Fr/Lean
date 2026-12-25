module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TopComb.TransformationGroups.PlumbingTree.IntersectionMatrix

/-!
# The cohomology of the boundary of a plumbing along a tree

Let `P = P^{2n}(T)` be the plumbing along a finite tree `T`, `n = m + 1 ≥ 2`, and let `N` be its
matrix (`TopComb.plumbingMatrix`). The exact sequence of the pair `(P, ∂P)` gives
`Hⁱ(∂P) = ℤ` for `i = 0, 2n - 1`, `H^{n-1}(∂P) ≅ ker N`, `Hⁿ(∂P) ≅ coker N`, and `0` in the other
degrees. See G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
pp. 270-271, where the exact sequence is stated in homology.

* `TopComb.GraphPlumbingBoundary.cohomology`
* `TopComb.GraphPlumbingBoundary.isIntCohomologySphere_iff`: `∂P` has the integral cohomology of
  `S^{2n-1}` if and only if `det N = ±1`.
-/

@[expose] public section

noncomputable section

open Set Topology Matrix

namespace TopComb

variable {m k : ℕ} {T : SimpleGraph (Fin k)}

/-! ### Exact sequences of abelian groups -/

section Exact

variable {A B C D : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]

/-- In an exact sequence `A → B → C` with `A = 0` the group `B` is the kernel of the next map. -/
theorem nonempty_equiv_ker {f : A →+ B} {g : B →+ C} {h : C →+ D} (h₁ : Function.Exact f g)
    (h₂ : Function.Exact g h) [Subsingleton A] : Nonempty (B ≃+ h.ker) := by
  have hg : Function.Injective g := (injective_iff_map_eq_zero g).2 fun b hb => by
    obtain ⟨a, rfl⟩ := (h₁ b).1 hb
    rw [Subsingleton.elim a 0, map_zero]
  exact ⟨(AddMonoidHom.ofInjective hg).trans
    (AddEquiv.addSubgroupCongr (AddSubgroup.ext fun c => (h₂ c).symm))⟩

/-- In an exact sequence `A → B → C → D` with `D = 0` the group `C` is the cokernel of `A → B`. -/
theorem nonempty_equiv_coker {f : A →+ B} {g : B →+ C} {h : C →+ D} (h₁ : Function.Exact f g)
    (h₂ : Function.Exact g h) [Subsingleton D] : Nonempty (C ≃+ B ⧸ f.range) := by
  have hg : Function.Surjective g := fun c => (h₂ c).1 (Subsingleton.elim _ _)
  exact ⟨((QuotientAddGroup.quotientAddEquivOfEq (AddSubgroup.ext fun b => (h₁ b).symm)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective g hg)).symm⟩

theorem bijective_of_exact {f : A →+ B} {g : B →+ C} {h : C →+ D} (h₁ : Function.Exact f g)
    (h₂ : Function.Exact g h) [Subsingleton A] [Subsingleton D] : Function.Bijective g :=
  ⟨(injective_iff_map_eq_zero g).2 fun b hb => by
    obtain ⟨a, rfl⟩ := (h₁ b).1 hb
    rw [Subsingleton.elim a 0, map_zero], fun c => (h₂ c).1 (Subsingleton.elim _ _)⟩

/-- **Kernel and cokernel in other coordinates.** -/
theorem nonempty_ker_equiv {f : A →+ B} {g : C →+ D} (φ : C ≃+ A) (ψ : D ≃+ B)
    (h : ∀ c, f (φ c) = ψ (g c)) :
    Nonempty (f.ker ≃+ g.ker) ∧ Nonempty (B ⧸ f.range ≃+ D ⧸ g.range) := by
  constructor
  · refine ⟨((φ.addSubgroupMap g.ker).trans (AddEquiv.addSubgroupCongr ?_)).symm⟩
    ext a
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact (h c).trans ((congrArg ψ hc).trans (map_zero ψ))
    · intro ha
      refine ⟨φ.symm a, ψ.injective ?_, φ.apply_symm_apply a⟩
      rw [← h, map_zero]
      exact (congrArg f (φ.apply_symm_apply a)).trans ha
  · refine ⟨(QuotientAddGroup.congr g.range f.range ψ ?_).symm⟩
    ext b
    constructor
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      exact ⟨φ c, h c⟩
    · rintro ⟨a, rfl⟩
      exact ⟨g (φ.symm a), ⟨_, rfl⟩, (h _).symm.trans (congrArg f (φ.apply_symm_apply a))⟩

/-- A group with a generator is free of rank one. -/
theorem IsGen.nonempty_linearEquiv [Module ℤ A] {x : A} (hx : IsGen x) {d : ℕ} (hd : d = 1) :
    Nonempty (A ≃ₗ[ℤ] (Fin d → ℤ)) := by
  subst hd
  exact ⟨(intLinearEquiv hx.equiv.symm).trans (LinearEquiv.funUnique (Fin 1) ℤ ℤ).symm⟩

end Exact

/-- The map `a ↦ a N` of `ℤᵏ`. -/
def rowMap (N : Matrix (Fin k) (Fin k) ℤ) : (Fin k → ℤ) →+ (Fin k → ℤ) where
  toFun a := a ᵥ* N
  map_zero' := zero_vecMul N
  map_add' := add_vecMul N

theorem subsingleton_ker_rowMap {N : Matrix (Fin k) (Fin k) ℤ} (hN : IsUnit N.det) :
    Subsingleton (rowMap N).ker := by
  have h : Function.Injective (rowMap N) :=
    vecMul_injective_of_isUnit ((isUnit_iff_isUnit_det N).2 hN)
  exact ⟨fun a b => Subtype.ext (h (a.2.trans b.2.symm))⟩

theorem subsingleton_coker_rowMap_iff {N : Matrix (Fin k) (Fin k) ℤ} :
    Subsingleton ((Fin k → ℤ) ⧸ (rowMap N).range) ↔ IsUnit N.det := by
  rw [QuotientAddGroup.subsingleton_iff, AddMonoidHom.range_eq_top, ← isUnit_iff_isUnit_det]
  exact vecMul_surjective_iff_isUnit

namespace GraphPlumbingBoundary

variable (m T) in
/-- **The restriction `Hⁱ(P) → Hⁱ(∂P)`.** -/
def res (i : ℕ) : Coh (GraphPlumbing m T) ∅ i →ₗ[ℤ] Coh (GraphPlumbingBoundary m T) ∅ i :=
  pull continuous_val (empty_subset _) i

variable (m T) in
/-- **The exact sequence of the pair `(P, ∂P)`** (Bredon, p. 270, in homology). -/
theorem exact_sequence (i : ℕ) : Function.Exact
      (pull (A := ∅) (B := graphPlumbingBoundary m T) continuous_id (empty_subset _) i)
      (res m T i) ∧
    ∃ δ : Coh (GraphPlumbingBoundary m T) ∅ i →ₗ[ℤ]
      Coh (GraphPlumbing m T) (graphPlumbingBoundary m T) (i + 1), Function.Exact (res m T i) δ ∧
        Function.Exact δ
          (pull (A := ∅) (B := graphPlumbingBoundary m T) continuous_id (empty_subset _)
            (i + 1)) := by
  have hj : IsClosedEmbedding (val : GraphPlumbingBoundary m T → GraphPlumbing m T) :=
    GraphPlumbing.isClosed_boundary.isClosedEmbedding_subtypeVal
  have hB : ∅ ∪ range (val : GraphPlumbingBoundary m T → _) = graphPlumbingBoundary m T :=
    (empty_union _).trans Subtype.range_coe
  exact ⟨exact_pull hj isClosed_empty hB preimage_empty i,
    exists_connecting hj isClosed_empty hB preimage_empty i⟩

/-- **The cohomology of the boundary of a plumbing** along a tree (Bredon, *Introduction to Compact
Transformation Groups*, pp. 270-271), `n = m + 1 ≥ 2`, with the matrix `N` of the plumbing:
`H⁰(∂P) = ℤ`, `H^{n-1}(∂P) ≅ ker N`, `Hⁿ(∂P) ≅ coker N`, `H^{2n-1}(∂P) = ℤ`, and the other groups
vanish. -/
theorem cohomology [DecidableRel T.Adj] (hT : T.IsTree) (hm : 1 ≤ m) :
    (∃ x : Coh (GraphPlumbingBoundary m T) ∅ 0, IsGen x) ∧
    Nonempty (Coh (GraphPlumbingBoundary m T) ∅ m ≃+ (rowMap (plumbingMatrix m T)).ker) ∧
    Nonempty (Coh (GraphPlumbingBoundary m T) ∅ (m + 1) ≃+
      (Fin k → ℤ) ⧸ (rowMap (plumbingMatrix m T)).range) ∧
    (∃ x : Coh (GraphPlumbingBoundary m T) ∅ (m + (m + 1)), IsGen x) ∧
    ∀ i, i ≠ 0 → i ≠ m → i ≠ m + 1 → i ≠ m + (m + 1) →
      Subsingleton (Coh (GraphPlumbingBoundary m T) ∅ i) := by
  obtain ⟨U, V, α, β, Φ, Ψ, hU, -, -, -, -, -, hN⟩ := GraphPlumbing.exists_bases (m := m) hT hm
  obtain ⟨-, ⟨t, ht⟩, hrel⟩ := GraphPlumbing.boundary_classes (T := T) hT hm hU
  have hP {i : ℕ} (hi : i ≠ 0) (hi' : i ≠ m + 1) := GraphPlumbing.subsingleton_coh hT hi hi'
  obtain ⟨hK, hC⟩ := nonempty_ker_equiv (f := (GraphPlumbing.forget m T).toAddMonoidHom)
    (g := rowMap (plumbingMatrix m T)) Φ Ψ hN
  refine ⟨?_, ?_, ?_, ?_, fun i h₀ h₁ h₂ h₃ => ?_⟩
  · obtain ⟨x, hx⟩ := GraphPlumbing.exists_isGen_coh_zero (m := m) hT
    obtain ⟨h₁, δ, h₂, -⟩ := exact_sequence m T 0
    have := hrel 0 (by omega) (by omega)
    have := hrel (0 + 1) (by omega) (by omega)
    exact ⟨_, hx.map (φ := res m T 0) (bijective_of_exact
      (f := (pull (A := ∅) (B := graphPlumbingBoundary m T) continuous_id
        (empty_subset _) 0).toAddMonoidHom) (g := (res m T 0).toAddMonoidHom)
      (h := δ.toAddMonoidHom) h₁ h₂)⟩
  · obtain ⟨-, δ, h₂, h₃⟩ := exact_sequence m T m
    have := hP (i := m) (by omega) (by omega)
    obtain ⟨e⟩ := nonempty_equiv_ker (f := (res m T m).toAddMonoidHom) (g := δ.toAddMonoidHom)
      (h := (GraphPlumbing.forget m T).toAddMonoidHom) h₂ h₃
    exact hK.map e.trans
  · obtain ⟨h₁, δ, h₂, -⟩ := exact_sequence m T (m + 1)
    have := hrel (m + 1 + 1) (by omega) (by omega)
    obtain ⟨e⟩ := nonempty_equiv_coker (f := (GraphPlumbing.forget m T).toAddMonoidHom)
      (g := (res m T (m + 1)).toAddMonoidHom) (h := δ.toAddMonoidHom) h₁ h₂
    exact hC.map e.trans
  · obtain ⟨-, δ, h₂, h₃⟩ := exact_sequence m T (m + (m + 1))
    have := hP (i := m + (m + 1)) (by omega) (by omega)
    have := hP (i := m + (m + 1) + 1) (by omega) (by omega)
    have hδ : Function.Bijective δ := bijective_of_exact (f := (res m T _).toAddMonoidHom)
      (g := δ.toAddMonoidHom) (h := (pull _ _ _).toAddMonoidHom) h₂ h₃
    have hd : m + 1 + (m + 1) = m + (m + 1) + 1 := by omega
    obtain ⟨t', ht'⟩ : ∃ x : Coh (GraphPlumbing m T) (graphPlumbingBoundary m T)
      (m + (m + 1) + 1), IsGen x := hd ▸ ⟨t, ht⟩
    obtain ⟨x, rfl⟩ := hδ.2 t'
    exact ⟨x, ht'.of_map hδ⟩
  · have := hP h₀ h₂
    obtain ⟨-, δ, h₂, -⟩ := exact_sequence m T i
    have := hrel (i + 1) (by omega) (by omega)
    refine ⟨fun x y => ?_⟩
    have key (x : Coh (GraphPlumbingBoundary m T) ∅ i) : x = 0 := by
      obtain ⟨y, rfl⟩ := (h₂ x).1 (Subsingleton.elim _ _)
      rw [Subsingleton.elim y 0, map_zero]
    rw [key x, key y]

/-- **The boundary has the integral cohomology of `S^{2n-1}` if and only if the determinant of the
matrix is `±1`** (Bredon, *Introduction to Compact Transformation Groups*, p. 271), for a plumbing
along a tree, `n = m + 1 ≥ 2`. -/
theorem isIntCohomologySphere_iff [DecidableRel T.Adj] (hT : T.IsTree) (hm : 1 ≤ m) :
    Cech.IsIntCohomologySphere (GraphPlumbingBoundary m T) (m + (m + 1)) ↔
      IsUnit (plumbingMatrix m T).det := by
  obtain ⟨⟨x, hx⟩, ⟨eK⟩, ⟨eC⟩, ⟨y, hy⟩, h⟩ := cohomology (m := m) hT hm
  constructor
  · intro hS
    have := hS.subsingleton (i := m + 1) (by omega) (by omega)
    exact subsingleton_coker_rowMap_iff.1 eC.symm.injective.subsingleton
  · intro hN i
    by_cases h₀ : i = 0
    · subst h₀
      exact hx.nonempty_linearEquiv (by rw [ite_eq_left rfl, ite_eq_right (by omega)])
    by_cases h₃ : i = m + (m + 1)
    · subst h₃
      exact hy.nonempty_linearEquiv (by rw [ite_eq_right h₀, ite_eq_left rfl])
    have : Subsingleton (Coh (GraphPlumbingBoundary m T) ∅ i) := by
      by_cases h₁ : i = m
      · have := subsingleton_ker_rowMap hN
        exact h₁ ▸ eK.injective.subsingleton
      by_cases h₂ : i = m + 1
      · have := subsingleton_coker_rowMap_iff.2 hN
        exact h₂ ▸ eC.injective.subsingleton
      exact h i h₀ h₁ h₂ h₃
    rw [ite_eq_right h₀, ite_eq_right h₃]
    have : Subsingleton (Fin (0 + 0) → ℤ) := ⟨fun _ _ => funext fun j => j.elim0⟩
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩

end GraphPlumbingBoundary

end TopComb
