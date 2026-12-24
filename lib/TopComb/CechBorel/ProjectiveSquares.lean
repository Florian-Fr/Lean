/-
Copyright (c) 2026 TopComb contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TopComb.Algebra.BorelProjectiveSquareEquation
public import TopComb.CechBorel.ProjectiveDehomogenize
public import TopComb.CechBorel.ProjectiveFixedSet
public import TopComb.CechBorel.SquaresCech

/-!
# Steenrod squares on the Čech–Borel cohomology ring

The Steenrod squares on the graded rings `Ȟ_G^*(X; ℤ₂)` (`CechBorel.borelSquares`) and `Ȟ^*(X; ℤ₂)`
(`Cech.cechSquares`) as `SquareFamily`s, their naturality, and their relation with the map
`D : Ȟ_G^*(F; ℤ₂) → Ȟ^*(F; ℤ₂)`, "set `t = 1`", for a space `F` with trivial action of the group
`G` of order `2`. For `z ∈ Ȟⁿ_G(F; ℤ₂)`:

* `CechBorel.dehomogenize_total`: `D(Sq z) = Sq(D(z)ₙ)` for the total square,
* `CechBorel.dehomogenize_single_one`: `D(Sq¹ z) = Sq¹ D(z) + ∑ⱼ (n - j) D(z)ⱼ`.
-/

@[expose] public section

noncomputable section

open CategoryTheory DirectSum Finset TopComb.Smith

universe u

namespace TopComb

/-- A sum over `Fin (k + 1)` as a sum over the antidiagonal. -/
theorem sum_antidiagonal_eq_sum_univ_fin {M : Type*} [AddCommMonoid M] (k : ℕ) (f : ℕ → ℕ → M) :
    ∑ q ∈ antidiagonal k, f q.1 q.2 = ∑ i : Fin (k + 1), f i (k - i) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ f k]
  exact (Fin.sum_univ_eq_sum_range (fun i => f i (k - i)) (k + 1)).symm

namespace Cech

variable {X : Type u} [TopologicalSpace X]

/-- The squares in equal degrees agree in the cohomology ring. -/
theorem of_sq {i n m : ℕ} (h : i + n = m) (x : CohomologyGroup (ZMod 2) X n) :
    DirectSum.of (CohomologyGroup (ZMod 2) X) m ((sq ∅ i n m h).hom x) =
      DirectSum.of (CohomologyGroup (ZMod 2) X) (i + n) ((sq ∅ i n (i + n) rfl).hom x) := by
  subst h
  rfl

variable (X) in
/-- **The Steenrod squares on the Čech cohomology ring** `Ȟ^*(X; ℤ₂)`. -/
def cechSquares : SquareFamily (CohomologyGroup (ZMod 2) X) where
  sq i n := (sq ∅ i n (i + n) rfl).hom
  sq_zero n x := (of_sq (zero_add n) x).symm.trans
    (congrArg _ (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (sq_zero n)) x))
  sq_self n x := (congrArg _ (sq_self rfl x)).trans (of_mul_of_eq rfl x x).symm
  sq_eq_zero h := congrArg ModuleCat.Hom.hom (sq_eq_zero rfl h)
  cartan k p q x y := by
    refine (congrArg _ (sq_cup (Set.empty_subset _) rfl rfl x y)).trans ?_
    rw [map_sum, sum_antidiagonal_eq_sum_univ_fin k fun i j =>
      DirectSum.of (CohomologyGroup (ZMod 2) X) _ ((sq ∅ i p (i + p) rfl).hom x) *
        DirectSum.of (CohomologyGroup (ZMod 2) X) _ ((sq ∅ j q (j + q) rfl).hom y)]
    exact sum_congr rfl fun i _ => (of_mul_of_eq _ _ _).symm

/-- The total square is natural for the ring maps of continuous maps. -/
theorem cohomologyRingMap_total {Y : Type u} [TopologicalSpace Y] {f : X → Y} (hf : Continuous f)
    (z : CohomologyRing (ZMod 2) Y) : cohomologyRingMap hf ((cechSquares Y).total z) =
      (cechSquares X).total (cohomologyRingMap hf z) :=
  (cechSquares Y).total_map (cechSquares X) (f := (cohomologyRingMap hf).toLinearMap)
    (cohomologyRingMap_of hf) (fun i n x => cohomologyMap_sq hf (Set.empty_subset _) i n _ rfl x) z

/-- The squares are natural for the ring maps of continuous maps. -/
theorem cohomologyRingMap_single {Y : Type u} [TopologicalSpace Y] {f : X → Y}
    (hf : Continuous f) (i : ℕ) (z : CohomologyRing (ZMod 2) Y) :
    cohomologyRingMap hf ((cechSquares Y).single i z) =
      (cechSquares X).single i (cohomologyRingMap hf z) :=
  (cechSquares Y).single_map (cechSquares X) (f := (cohomologyRingMap hf).toLinearMap)
    (cohomologyRingMap_of hf) (fun i n x => cohomologyMap_sq hf (Set.empty_subset _) i n _ rfl x)
    i z

end Cech

namespace CechBorel

section Ring

variable {G : Type} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]

/-- The squares in equal degrees agree in the ring `Ȟ_G^*(X; ℤ₂)`. -/
theorem of_sq {i n m : ℕ} (h : i + n = m) (x : BorelGroup 2 G X n) :
    DirectSum.of (BorelGroup 2 G X) m ((sq Set.univ ∅ i n m h).hom x) =
      DirectSum.of (BorelGroup 2 G X) (i + n) ((sq Set.univ ∅ i n (i + n) rfl).hom x) := by
  subst h
  rfl

variable (G X) in
/-- **The Steenrod squares on the ring** `Ȟ_G^*(X; ℤ₂)`. -/
def borelSquares : SquareFamily (BorelGroup 2 G X) where
  sq i n := (sq Set.univ ∅ i n (i + n) rfl).hom
  sq_zero n x := (of_sq (zero_add n) x).symm.trans
    (congrArg _ (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (sq_zero n)) x))
  sq_self n x := (congrArg _ (sq_self rfl x)).trans (borelOf_mul_of_eq rfl x x).symm
  sq_eq_zero h := congrArg ModuleCat.Hom.hom (sq_eq_zero rfl h)
  cartan k p q x y := by
    refine (congrArg _ (sq_cup (Set.empty_subset _) rfl rfl x y)).trans ?_
    rw [map_sum, sum_antidiagonal_eq_sum_univ_fin k fun i j =>
      DirectSum.of (BorelGroup 2 G X) _ ((sq Set.univ ∅ i p (i + p) rfl).hom x) *
        DirectSum.of (BorelGroup 2 G X) _ ((sq Set.univ ∅ j q (j + q) rfl).hom y)]
    exact sum_congr rfl fun i _ => (borelOf_mul_of_eq _ _ _).symm

variable {Y : Type u} [TopologicalSpace Y] [MulAction G Y] {f : X → Y} (hf : Continuous f)
  (hfe : ∀ (g : G) x, f (g • x) = g • f x)

/-- The total square is natural for the ring maps of equivariant maps. -/
theorem borelRingMap_total (z : BorelRing 2 G Y) : borelRingMap hf hfe
    ((borelSquares G Y).total z) = (borelSquares G X).total (borelRingMap hf hfe z) :=
  (borelSquares G Y).total_map (borelSquares G X) (f := (borelRingMap hf hfe).toLinearMap)
    (borelRingMap_of hf hfe) (fun i n x => cohomologyInMap_sq hf hfe (Set.subset_univ _)
      (Set.empty_subset _) i n _ rfl x) z

/-- The squares are natural for the ring maps of equivariant maps. -/
theorem borelRingMap_single (i : ℕ) (z : BorelRing 2 G Y) : borelRingMap hf hfe
    ((borelSquares G Y).single i z) = (borelSquares G X).single i (borelRingMap hf hfe z) :=
  (borelSquares G Y).single_map (borelSquares G X) (f := (borelRingMap hf hfe).toLinearMap)
    (borelRingMap_of hf hfe) (fun i n x => cohomologyInMap_sq hf hfe (Set.subset_univ _)
      (Set.empty_subset _) i n _ rfl x) i z

/-- For a trivial action the total square commutes with the pullback from `Ȟ^*(X; ℤ₂)`. -/
theorem baseRingMap_total (hX : ∀ (g : G) (x : X), g • x = x) (z : Cech.CohomologyRing (ZMod 2) X) :
    baseRingMap hX ((Cech.cechSquares X).total z) =
      (borelSquares G X).total (baseRingMap hX z) :=
  (Cech.cechSquares X).total_map (borelSquares G X) (f := (baseRingMap hX).toLinearMap)
    (baseRingMap_of hX) (fun i n x => fromBase_sq_apply hX i n _ rfl x) z

/-- For a trivial action the squares commute with the pullback from `Ȟ^*(X; ℤ₂)`. -/
theorem baseRingMap_single (hX : ∀ (g : G) (x : X), g • x = x) (i : ℕ)
    (z : Cech.CohomologyRing (ZMod 2) X) : baseRingMap hX ((Cech.cechSquares X).single i z) =
      (borelSquares G X).single i (baseRingMap hX z) :=
  (Cech.cechSquares X).single_map (borelSquares G X) (f := (baseRingMap hX).toLinearMap)
    (baseRingMap_of hX) (fun i n x => fromBase_sq_apply hX i n _ rfl x) i z

variable (W : ClassifyingGenerators.{u} 2 G)

/-- `Sq¹ t = t²` for the class `t` of degree one of `BG`. -/
theorem single_one_pull_one : (borelSquares G X).single 1 (W.pull X 1) = W.pull X 2 := by
  rw [ClassifyingGenerators.pull, SquareFamily.single_of_self]
  exact pull_mul W (Or.inl rfl)

/-- `Sq t = t + t²` for the class `t` of degree one of `BG`. -/
theorem total_pull_one : (borelSquares G X).total (W.pull X 1) = W.pull X 1 + W.pull X 2 := by
  rw [← single_one_pull_one W]
  refine ((borelSquares G X).total_of one_lt_two _).trans ?_
  exact (sum_range_succ _ 1).trans (congrArg (· + _) ((sum_range_one _).trans
    ((borelSquares G X).single_zero _)))

/-- `Sq¹ tᵃ = a tᵃ⁺¹`. -/
theorem single_one_pull (a : ℕ) :
    (borelSquares G X).single 1 (W.pull X a) = (a : ZMod 2) • W.pull X (a + 1) := by
  induction a with
  | zero =>
    rw [Nat.cast_zero, zero_smul]
    exact (borelSquares G X).single_of_eq_zero one_pos _
  | succ a ih =>
    rw [← pull_mul W (Or.inl rfl), SquareFamily.single_one_mul, ih, single_one_pull_one,
      smul_mul_assoc, pull_mul W (Or.inl rfl), pull_mul W (Or.inl rfl), Nat.cast_succ, add_smul,
      one_smul, add_comm]

end Ring

section Trivial

variable {G : Type} [Group G] (W : ClassifyingGenerators.{u} 2 G) {F : Type u} [TopologicalSpace F]
  [T2Space F] [MulAction G F] (hG : Nat.card G = 2) (hF : ∀ (g : G) (x : F), g • x = x)

/-- **Setting `t = 1` is multiplicative** for `p = 2`. -/
theorem dehomogenize_mul_two (z z' : BorelRing 2 G F) : dehomogenize W hG hF (z * z') =
    dehomogenize W hG hF z * dehomogenize W hG hF z' :=
  (dehomogenize_mul W hG hF (mem_evenPart_two W hG hF z) (mem_evenPart_two W hG hF z')).2

/-- Setting `t = 1` is the identity on `Ȟ^*(F; ℤ₂)`. -/
theorem dehomogenize_base (x : Cech.CohomologyRing (ZMod 2) F) :
    dehomogenize W hG hF (baseRingMap hF x) = x := by
  have h := dehomogenize_pull_mul_base W hG hF 0 x
  rwa [pull_zero, one_mul] at h

/-- The total square of `tᵃ`, `a ≥ 1`, vanishes at `t = 1`. -/
theorem dehomogenize_total_pull {a : ℕ} (ha : a ≠ 0) :
    dehomogenize W hG hF ((borelSquares G F).total (W.pull F a)) = 0 := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
  rw [Nat.succ_eq_add_one, ← pull_mul W (Or.inl rfl), SquareFamily.total_mul, dehomogenize_mul_two,
    total_pull_one, map_add, dehomogenize_pull, dehomogenize_pull, SquareFamily.add_self_ring,
    mul_zero]

/-- **The total square at `t = 1`**: for `z ∈ Ȟⁿ_G(F; ℤ₂)` the value of `Sq z` at `t = 1` is the
total square of the component of degree `n` of the value of `z` at `t = 1`. -/
theorem dehomogenize_total {n : ℕ} (z : BorelGroup 2 G F n) :
    dehomogenize W hG hF ((borelSquares G F).total (DirectSum.of (BorelGroup 2 G F) n z)) =
      (Cech.cechSquares F).total (degreePart (ZMod 2) (Cech.CohomologyGroup (ZMod 2) F) n
        (dehomogenize W hG hF (DirectSum.of (BorelGroup 2 G F) n z))) := by
  obtain ⟨y, rfl⟩ := (trivialEquiv W hG hF ∅ n).surjective z
  rw [dehomogenize_of_trivialEquiv, of_trivialEquiv, map_sum, map_sum, map_sum, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [SquareFamily.total_mul, dehomogenize_mul_two, ← baseRingMap_total, dehomogenize_base]
  by_cases hi : (i : ℕ) = n
  · obtain ⟨i, hi'⟩ := i
    obtain rfl : i = n := hi
    change dehomogenize W hG hF ((borelSquares G F).total (W.pull F (i - i))) * _ = _
    rw [Nat.sub_self, pull_zero, SquareFamily.total_one, dehomogenize_one, one_mul,
      degreePart_of_same]
  · rw [dehomogenize_total_pull W hG hF (by omega), zero_mul, degreePart_of_ne (Ne.symm hi),
      map_zero]

/-- **The square `Sq¹` at `t = 1`**: `D(Sq¹ z) = Sq¹ D(z) + ∑ⱼ (n - j) D(z)ⱼ` for
`z ∈ Ȟⁿ_G(F; ℤ₂)`, where `D` is the map "set `t = 1`". -/
theorem dehomogenize_single_one {n : ℕ} (z : BorelGroup 2 G F n) :
    dehomogenize W hG hF ((borelSquares G F).single 1 (DirectSum.of (BorelGroup 2 G F) n z)) =
      (Cech.cechSquares F).single 1 (dehomogenize W hG hF (DirectSum.of (BorelGroup 2 G F) n z)) +
        ∑ j ∈ range (n + 1), ((n - j : ℕ) : ZMod 2) •
          degreePart (ZMod 2) (Cech.CohomologyGroup (ZMod 2) F) j
            (dehomogenize W hG hF (DirectSum.of (BorelGroup 2 G F) n z)) := by
  obtain ⟨y, rfl⟩ := (trivialEquiv W hG hF ∅ n).surjective z
  have h1 : ∀ j ∈ range (n + 1), ((n - j : ℕ) : ZMod 2) •
      degreePart (ZMod 2) (Cech.CohomologyGroup (ZMod 2) F) j
        (∑ i : Fin (n + 1), DirectSum.of (Cech.CohomologyGroup (ZMod 2) F) i (y i)) =
      ∑ i : Fin (n + 1), ((n - i : ℕ) : ZMod 2) •
        degreePart (ZMod 2) (Cech.CohomologyGroup (ZMod 2) F) j
          (DirectSum.of (Cech.CohomologyGroup (ZMod 2) F) i (y i)) := fun j _ => by
    rw [map_sum, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : j = i
    · rw [h]
    · rw [degreePart_of_ne h, smul_zero, smul_zero]
  rw [dehomogenize_of_trivialEquiv, sum_congr rfl h1, sum_comm, of_trivialEquiv, map_sum, map_sum,
    map_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [SquareFamily.single_one_mul, single_one_pull, map_add, ← baseRingMap_single,
    dehomogenize_pull_mul_base, smul_mul_assoc, map_smul, dehomogenize_pull_mul_base,
    ← smul_sum, sum_eq_single (i : ℕ) (fun j _ hj => degreePart_of_ne hj _)
      fun h => absurd (mem_range.2 i.2) h, degreePart_of_same]

end Trivial

end CechBorel

end TopComb
