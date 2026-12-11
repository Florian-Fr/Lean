module

public import Minkowski.Defs
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# The alternating lattice count and the Minkowski complex

Theorem 1 of Frick and Sanyal computes the combinatorial mixed valuation
of the lattice-point enumerator as a sum of reduced Euler characteristics.
The counting identity only requires finiteness of the lattice points in the
total Minkowski sum. Bounded sets and lattice polytopes both satisfy this condition.
-/

noncomputable section

namespace Minkowski

open Set Finset Classical
open scoped Pointwise

variable {n d : ℕ}

/-- The coordinatewise embedding of the integer lattice in its real ambient space. -/
def latticeCast (z : Fin d → ℤ) : Fin d → ℝ := fun i => z i

/-- The integer lattice points contained in a real set. -/
def latticePts (S : Set (Fin d → ℝ)) : Set (Fin d → ℤ) := latticeCast ⁻¹' S

/-- The lattice-point enumerator on finite lattice-point sets. -/
def latticeCount (S : Set (Fin d → ℝ)) : ℕ := (latticePts S).ncard

/-- The combinatorial mixed valuation of the lattice-point enumerator. The term
indexed by the empty family counts the lattice points of the singleton origin. -/
def cme (P : Fin n → Set (Fin d → ℝ)) : ℤ :=
  ∑ I : Finset (Fin n), (-1 : ℤ) ^ (n-I.card) * (latticeCount (∑ i ∈ I, P i) : ℤ)

/-- Reduced Euler characteristic, including the contribution of the empty face. -/
def redEuler {α : Type*} [Fintype α] [DecidableEq α] (Δ : Set (Finset α)) : ℤ := by
  classical
  exact -∑ I ∈ Finset.univ.filter (· ∈ Δ), (-1 : ℤ) ^ I.card

/-- Bounded real sets meet the integer lattice in finitely many points in every dimension. -/
theorem latticePts_finite_of_bounded {S : Set (Fin d → ℝ)} (h : Bornology.IsBounded S) : (latticePts S).Finite := by
  obtain ⟨r,_,hr⟩ := Bornology.IsBounded.exists_pos_norm_le (E:=Fin d → ℝ) (s:=S) h
  obtain ⟨N,hN⟩ := exists_nat_ge r
  apply (Set.Finite.pi (fun _ : Fin d => Set.finite_Icc (-(N:ℤ)) (N:ℤ))).subset
  intro z hz i _
  have mag : |(z i : ℝ)| ≤ (N:ℝ) := (norm_le_pi_norm (latticeCast z) i).trans ((hr _ hz).trans hN)
  obtain ⟨lower,upper⟩ := abs_le.1 mag
  exact ⟨by exact_mod_cast lower,by exact_mod_cast upper⟩

/-- The alternating sum of the faces whose Minkowski sums contain the point is
the reduced Euler characteristic of the faces whose sums omit it. -/
theorem redEuler_mcx {E : Type*} [AddCommMonoid E] (P : Fin n → Set E) (μ : E) (hn : 0 < n) :
    redEuler (mcx P μ) = ∑ I : Finset (Fin n), if μ ∈ ∑ i ∈ I, P i then (-1 : ℤ) ^ I.card else 0 := by
  classical
  let D := (Finset.univ : Finset (Fin n))
  have nonempty : D.Nonempty := ⟨⟨0,hn⟩,Finset.mem_univ _⟩
  have total : (∑ I : Finset (Fin n), (-1 : ℤ) ^ I.card) = 0 := by
    simpa [D] using Finset.sum_powerset_neg_one_pow_card_of_nonempty nonempty
  have split := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset (Fin n)))
    (fun I => μ ∈ ∑ i ∈ I, P i) (fun I => (-1 : ℤ) ^ I.card)
  rw [total] at split
  rw [← Finset.sum_filter]
  rw [redEuler]
  refine (congrArg Neg.neg (Finset.sum_congr ?_ (fun _ _ => rfl))).trans (eq_neg_of_add_eq_zero_left split).symm
  ext I
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  rfl

private theorem sign_card (I : Finset (Fin n)) : (-1 : ℤ)^n * (-1 : ℤ)^(n-I.card) = (-1 : ℤ)^I.card := by
  have h : I.card ≤ n := by simpa using I.card_le_univ
  have ex : I.card+(n-I.card)=n := by omega
  calc
    _ = ((-1:ℤ)^I.card * (-1:ℤ)^(n-I.card)) * (-1:ℤ)^(n-I.card) :=
      congrArg (fun z : ℤ => z * (-1:ℤ)^(n-I.card)) (by rw [← pow_add,ex])
    _ = (-1:ℤ)^I.card * ((-1:ℤ)*(-1))^(n-I.card) := by rw [mul_assoc,mul_pow]
    _ = _ := by norm_num

/-- The finite-support form of the Euler identity. It permits any sets containing
the origin as long as the total sum has finitely many lattice points. -/
theorem cme_eq_of_finite {P : Fin n → Set (Fin d → ℝ)} (hn : 0<n) (h0 : ∀ i, 0 ∈ P i)
    (hfin : (latticePts (∑ i, P i)).Finite) :
    (-1 : ℤ)^n * cme P = ∑ z ∈ hfin.toFinset, redEuler (mcx P (latticeCast z)) := by
  classical
  let Z := hfin.toFinset
  have count (I : Finset (Fin n)) : (latticeCount (∑ i ∈ I, P i) : ℤ) =
      ∑ z ∈ Z, if latticeCast z ∈ ∑ i ∈ I, P i then (1:ℤ) else 0 := by
    have sub : latticePts (∑ i ∈ I, P i) ⊆ latticePts (∑ i, P i) :=
      Set.preimage_mono (sum_subset_sum_of_zero_mem h0 (Finset.subset_univ I))
    have finite := hfin.subset sub
    have eq : Z.filter (fun z => latticeCast z ∈ ∑ i ∈ I, P i) = finite.toFinset := by
      ext z
      simp only [Finset.mem_filter,Set.Finite.mem_toFinset,Z]
      exact and_iff_right_of_imp (fun h => sub h)
    rw [Finset.sum_boole,eq,latticeCount,Set.ncard_eq_toFinset_card _ finite]
  calc
    _ = ∑ I : Finset (Fin n), (-1:ℤ)^I.card * (latticeCount (∑ i ∈ I, P i) : ℤ) := by
      rw [cme,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun I _ => by rw [← mul_assoc,sign_card])
    _ = ∑ I : Finset (Fin n), ∑ z ∈ Z, if latticeCast z ∈ ∑ i ∈ I, P i then (-1:ℤ)^I.card else 0 := by
      apply Finset.sum_congr rfl
      intro I _
      rw [count,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      split_ifs <;> simp
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun z _ => (redEuler_mcx P _ hn).symm)

/-- The general bounded-set form of Theorem 1. -/
theorem cme_eq {P : Fin n → Set (Fin d → ℝ)} (hn : 0<n) (h0 : ∀ i, 0 ∈ P i)
    (hb : Bornology.IsBounded (∑ i, P i)) :
    (-1 : ℤ)^n * cme P = ∑ z ∈ (latticePts_finite_of_bounded hb).toFinset, redEuler (mcx P (latticeCast z)) :=
  cme_eq_of_finite hn h0 _

/-- A lattice polytope is the convex hull of finitely many integer points. -/
def IsLatticePolytope (P : Set (Fin d → ℝ)) : Prop :=
  ∃ S : Finset (Fin d → ℤ), P = convexHull ℝ (latticeCast '' (S : Set (Fin d → ℤ)))

theorem IsLatticePolytope.isCompact {P : Set (Fin d → ℝ)} (h : IsLatticePolytope P) : IsCompact P := by
  obtain ⟨S,rfl⟩ := h
  exact (S.finite_toSet.image latticeCast).isCompact_convexHull ℝ

theorem latticePolytope_sum_bounded {P : Fin n → Set (Fin d → ℝ)} (poly : ∀ i, IsLatticePolytope (P i)) :
    Bornology.IsBounded (∑ i, P i) := by
  have compact (I : Finset (Fin n)) : IsCompact (∑ i ∈ I, P i) := by
    classical
    induction I using Finset.induction_on with
    | empty => simp
    | @insert i I hi ih => simpa [Finset.sum_insert hi] using (poly i).isCompact.add ih
  exact (compact Finset.univ).isBounded

/-- Theorem 1 for a family of lattice polytopes containing the origin. The origin
may lie anywhere in each hull. -/
theorem cme_eq_latticePolytope {P : Fin n → Set (Fin d → ℝ)} (hn : 0<n)
    (h0 : ∀ i, 0 ∈ P i) (poly : ∀ i, IsLatticePolytope (P i)) :
    (-1 : ℤ)^n * cme P = ∑ z ∈ (latticePts_finite_of_bounded (latticePolytope_sum_bounded poly)).toFinset,
      redEuler (mcx P (latticeCast z)) :=
  cme_eq hn h0 (latticePolytope_sum_bounded poly)

end Minkowski
