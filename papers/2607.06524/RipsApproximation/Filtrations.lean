module

public import RipsApproximation.Factorization
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

@[expose] public section

/-!
# The Vietoris–Rips and Čech filtrations are finitely presented

The Vietoris–Rips filtration and the intrinsic Čech filtration of a finite metric space `X` are
finitely presented functors, and the size of each is the number `2^|X| - 1` of simplices. In
particular a finitely presented `c`-approximation exists for every `c ≥ 1`
(`RipsApproximation.isApproximation_refl`).
-/

open CategoryTheory TopComb TopComb.PersistenceModules
open scoped NNReal

namespace RipsApproximation

universe u

variable (k : Type u) [Field k] {P V : Type} [Preorder P] [Finite V]
  {K : P → AbstractSimplicialComplex V} {S : Set (Finset V)} {b : Finset V → P}

/-- A filtration of a finite complex in which every simplex has a birth is finitely presented. -/
theorem isFinitelyPresented_ofMonotone (hK : ∀ p q, p ≤ q → K p ≤ K q)
    (hb : ∀ p σ, σ ∈ K p ↔ σ ∈ S ∧ b σ ≤ p) :
    IsFinitelyPresented k (SimplicialComplexCat.ofMonotone K hK) := by
  refine ⟨SimplicialComplexCat.isFinitelyPresented_ofMonotone k hK hb, Nat.card V, fun i hi p => ?_⟩
  have e := ((SimplicialComplexCat.ofMonotoneChainsIso k hK hb i).app p).toLinearEquiv
  refine e.toEquiv.subsingleton_congr.2 ?_
  have : IsEmpty {σ : {σ : Finset V // σ ∈ S ∧ σ.card = i + 1} // b σ.1 ≤ p} := by
    have := Fintype.ofFinite V
    refine ⟨fun σ => ?_⟩
    have h₁ := σ.1.1.card_le_univ
    rw [σ.1.2.2, ← Nat.card_eq_fintype_card] at h₁
    omega
  exact inferInstanceAs (Subsingleton
    ({σ : {σ : Finset V // σ ∈ S ∧ σ.card = i + 1} // b σ.1 ≤ p} →₀ k))

/-- The size of a filtration of a finite complex in which every simplex has a birth is the number of
simplices. -/
theorem size_ofMonotone (hK : ∀ p q, p ≤ q → K p ≤ K q) (hb : ∀ p σ, σ ∈ K p ↔ σ ∈ S ∧ b σ ≤ p)
    {q : P} (hq : ∀ σ ∈ S, b σ ≤ q) :
    size k (SimplicialComplexCat.ofMonotone K hK) = Nat.card S := by
  classical
  have := Fintype.ofFinite V
  have hS (σ : S) : 0 < σ.1.card :=
    Finset.card_pos.2 ((K q).isRelLowerSet_faces ((hb q _).2 ⟨σ.2, hq _ σ.2⟩)).1
  have h₁ : chains k (SimplicialComplexCat.ofMonotone K hK) 0 =
    SimplicialComplexCat.ofMonotone K hK ⋙ SimplicialComplexCat.chains k 0 := rfl
  rw [size, h₁, SimplicialComplexCat.betti₁_ofMonotone k hK hb, zero_add]
  simp only [SimplicialComplexCat.betti₀_ofMonotone k hK hb hq]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (Fintype.card V + 1))]
  · rw [Nat.card_eq_fintype_card, ← Finset.card_univ (α := S), Finset.card_eq_sum_card_fiberwise
      (f := fun σ : S => σ.1.card - 1) (t := Finset.range (Fintype.card V + 1))]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
      refine Fintype.card_congr ?_
      exact {
        toFun := fun σ => ⟨⟨σ.1, σ.2.1⟩, by simp [σ.2.2]⟩
        invFun := fun σ => ⟨σ.1.1, σ.1.2, by
          have h₂ := (Finset.mem_filter.1 σ.2).2
          have h₃ := hS σ.1
          omega⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    · intro σ _
      have h₂ := σ.1.card_le_univ
      simp only [Finset.coe_range, Set.mem_Iio]
      omega
  · intro i hi
    by_contra h
    refine hi ?_
    have : IsEmpty {σ : Finset V // σ ∈ S ∧ σ.card = i + 1} := ⟨fun σ => h (by
      have h₂ := σ.1.card_le_univ
      rw [σ.2.2] at h₂
      simp only [Finset.coe_range, Set.mem_Iio]
      omega)⟩
    exact Nat.card_of_isEmpty

/-- A functor is a `c`-approximation to itself. -/
theorem isApproximation_refl {c : ℝ≥0} (hc : 1 ≤ c) (F : ℝ≥0 ⥤ SCpx) : IsApproximation k hc F F :=
  fun _ => IsInterleaved.refl _ _

variable (X : FiniteMetricSpace)

/-- The diameter of a set of points, the birth of the simplex in the Vietoris–Rips filtration. -/
noncomputable def ripsBirth (σ : Finset X) : ℝ≥0 := (σ ×ˢ σ).sup fun p => nndist p.1 p.2

/-- The least radius of a ball that contains a set of points, the birth of the simplex in the
intrinsic Čech filtration. -/
noncomputable def cechBirth (σ : Finset X) : ℝ≥0 := ⨅ y : X, σ.sup fun x => nndist y x

theorem mem_ripsComplexAt_iff (r : ℝ≥0) (σ : Finset X) :
    σ ∈ ripsComplexAt X r ↔ σ ∈ {σ : Finset X | σ.Nonempty} ∧ ripsBirth X σ ≤ r := by
  refine and_congr_right fun _ => ?_
  rw [ripsBirth, Finset.sup_le_iff]
  exact ⟨fun h p hp => h _ (Finset.mem_product.1 hp).1 _ (Finset.mem_product.1 hp).2,
    fun h x hx y hy => h (x, y) (Finset.mem_product.2 ⟨hx, hy⟩)⟩

theorem mem_cechComplexAt_iff (r : ℝ≥0) (σ : Finset X) :
    σ ∈ cechComplexAt X r ↔ σ ∈ {σ : Finset X | σ.Nonempty} ∧ cechBirth X σ ≤ r := by
  refine and_congr_right fun hσ => ?_
  have : Nonempty X := ⟨hσ.choose⟩
  have h (y : X) : (∀ x ∈ σ, y ∈ Metric.closedBall x r) ↔ (σ.sup fun x => nndist y x) ≤ r := by
    rw [Finset.sup_le_iff]
    rfl
  simp only [h]
  refine ⟨fun ⟨y, hy⟩ => (ciInf_le (OrderBot.bddBelow _) y).trans hy, fun hr => ?_⟩
  obtain ⟨y, hy⟩ := exists_eq_ciInf_of_finite (f := fun y : X => σ.sup fun x => nndist y x)
  exact ⟨y, hy.trans_le hr⟩

/-- The Vietoris–Rips filtration of a finite metric space is finitely presented. -/
theorem isFinitelyPresented_rips : IsFinitelyPresented k (rips X) :=
  isFinitelyPresented_ofMonotone k _ (mem_ripsComplexAt_iff X)

/-- The intrinsic Čech filtration of a finite metric space is finitely presented. -/
theorem isFinitelyPresented_cech : IsFinitelyPresented k (cech X) :=
  isFinitelyPresented_ofMonotone k _ (mem_cechComplexAt_iff X)

theorem card_nonempty_finset (V : Type) [Fintype V] :
    Nat.card {σ : Finset V | σ.Nonempty} = 2 ^ Fintype.card V - 1 := by
  classical
  have h : {σ : Finset V | σ.Nonempty} = {∅}ᶜ := by
    ext σ
    simp [Finset.nonempty_iff_ne_empty]
  rw [h, Nat.card_eq_fintype_card, Fintype.card_compl_set]
  simp

/-- The size of the Vietoris–Rips filtration is the number of nonempty subsets of `X`. -/
theorem size_rips : size k (rips X) = 2 ^ X.card - 1 := by
  rw [rips, size_ofMonotone k _ (mem_ripsComplexAt_iff X) (q := ripsBirth X Finset.univ)
    fun σ _ => Finset.sup_mono (Finset.product_subset_product (Finset.subset_univ _)
      (Finset.subset_univ _))]
  exact card_nonempty_finset X

/-- The size of the intrinsic Čech filtration is the number of nonempty subsets of `X`. -/
theorem size_cech : size k (cech X) = 2 ^ X.card - 1 := by
  rw [cech, size_ofMonotone k _ (mem_cechComplexAt_iff X) (q := cechBirth X Finset.univ)
    fun σ _ => ciInf_mono (OrderBot.bddBelow _) fun _ => Finset.sup_mono (Finset.subset_univ _)]
  exact card_nonempty_finset X

end RipsApproximation
