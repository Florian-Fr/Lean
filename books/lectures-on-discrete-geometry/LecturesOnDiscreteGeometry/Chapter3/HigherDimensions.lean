module

public import TopComb.ConvexPosition.HortonSpaceExistence
public import TopComb.ConvexPosition.HortonSpacePlane
import TopComb.ConvexPosition.CentralProjections
import TopComb.ConvexPosition.DoubledConfigurations
import TopComb.ConvexPosition.HolesFromPolytopes

/-!
# Chapter 3: Convex position and holes in higher dimensions

J. Matoušek, *Lectures on Discrete Geometry*, Sections 3.1 and 3.2, pp. 33 and 37–38.

A finite set in `ℝ^d` is in general position if any at most `d + 1` of its points are affinely
independent. The number `n_d(k)` is the smallest number such that every set of at least `n_d(k)`
points in general position in `ℝ^d` contains a convex independent set of `k` points; the bounds for
`n_d(k)` are statements on all numbers `N` with this property.

Horton sets in `ℝ^(d+1)` are given by the predicate `IsHortonOfDim d H`, and the relation "high
above" by `LiesHighAbove A B`. The prime numbers are `Nat.nth Nat.Prime 0 = 2`,
`Nat.nth Nat.Prime 1 = 3`, and so on.
-/

public section

open Finset TopComb.ConvexPosition
open scoped RealInnerProductSpace

namespace LecturesOnDiscreteGeometry

variable {d : ℕ}

/-! ### The Erdős–Szekeres theorem in higher dimensions -/

/-- **The upper bound for `n_d(k)`** (p. 33), a theorem of Károlyi. For `k ≥ d + 1` and `d ≥ 2`,
every set of at least `C(2k - 2d - 1, k - d) + d` points in general position in `ℝ^d` contains a
convex independent set of `k` points. -/
theorem page_33_upper_bound {k : ℕ} (hd : 2 ≤ d) (hk : d + 1 ≤ k)
    {X : Finset (EuclideanSpace ℝ (Fin d))}
    (hX : ∀ S ⊆ X, #S ≤ d + 1 → AffineIndependent ℝ ((↑) : S → EuclideanSpace ℝ (Fin d)))
    (h : (2 * k - 2 * d - 1).choose (k - d) + d ≤ #X) :
    ∃ Y ⊆ X, #Y = k ∧ ConvexIndependent ℝ ((↑) : Y → EuclideanSpace ℝ (Fin d)) :=
  exists_convexIndependent_of_choose_add_le hd hk hX h

/-- **The doubling construction** (p. 33) of Károlyi and Valtr. For `d ≥ 1` and every `m` there are
`2^m` points in general position in `ℝ^d` such that every convex independent set of these points has
at most `2 (m + 1)^(d - 1)` points. -/
theorem page_33_doubling (hd : 1 ≤ d) (m : ℕ) : ∃ X : Finset (EuclideanSpace ℝ (Fin d)),
    #X = 2 ^ m ∧
    (∀ S ⊆ X, #S ≤ d + 1 → AffineIndependent ℝ ((↑) : S → EuclideanSpace ℝ (Fin d))) ∧
    ∀ Y ⊆ X, ConvexIndependent ℝ ((↑) : Y → EuclideanSpace ℝ (Fin d)) →
      #Y ≤ 2 * (m + 1) ^ (d - 1) :=
  exists_card_eq_two_pow_forall_card_le hd m

/-- **The lower bound for `n_d(k)`** (p. 33), a theorem of Károlyi and Valtr. For `d ≥ 2` there is a
constant `c > 0`, for example `c = ln 2 / 6`, such that `n_d(k) ≥ exp(c k^(1/(d-1)))` for all
`k ≥ 2`: if every set of at least `N` points in general position in `ℝ^d` contains a convex
independent set of `k` points, then `N ≥ exp(c k^(1/(d-1)))`. -/
theorem page_33_lower_bound (hd : 2 ≤ d) : ∃ c > (0 : ℝ), ∀ k N : ℕ, 2 ≤ k →
    (∀ X : Finset (EuclideanSpace ℝ (Fin d)),
      (∀ S ⊆ X, #S ≤ d + 1 → AffineIndependent ℝ ((↑) : S → EuclideanSpace ℝ (Fin d))) → N ≤ #X →
        ∃ Y ⊆ X, #Y = k ∧ ConvexIndependent ℝ ((↑) : Y → EuclideanSpace ℝ (Fin d))) →
    Real.exp (c * (k : ℝ) ^ (1 / ((d : ℝ) - 1))) ≤ N := by
  refine ⟨Real.log 2 / 6, by positivity, fun k N hk hN => ?_⟩
  have h := two_rpow_le_of_forall_exists_convexIndependent hd hk hN
  rw [Real.rpow_def_of_pos two_pos] at h
  rwa [div_mul_eq_mul_div, mul_div_assoc]

/-! ### Holes in higher dimensions -/

/-- **Holes with `2d + 1` points** (p. 37), a theorem of Valtr. For `d ≥ 2` every set of at least
`C(6d + 1, 3d + 1) + d` points in general position in `ℝ^d` contains a `(2d + 1)`-hole. -/
theorem page_37_large_holes (hd : 2 ≤ d) {X : Finset (EuclideanSpace ℝ (Fin d))}
    (hX : ∀ S ⊆ X, #S ≤ d + 1 → AffineIndependent ℝ ((↑) : S → EuclideanSpace ℝ (Fin d)))
    (h : (6 * d + 1).choose (3 * d + 1) + d ≤ #X) :
    ∃ Y ⊆ X, #Y = 2 * d + 1 ∧ IsHole (X : Set (EuclideanSpace ℝ (Fin d))) Y :=
  exists_isHole_card_two_mul_add_one hd hX h

/-- **Large sets without large holes** (p. 37), a theorem of Valtr. Let `d ≥ 1`, and let `P` be the
product of the first `d - 1` prime numbers. For every `n` there are `n` points in general position
in `ℝ^d` that contain no `k`-hole for any `k > 2^(d - 1) (P + 1)`. -/
theorem page_37_no_large_holes (hd : 1 ≤ d) (n : ℕ) : ∃ X : Finset (EuclideanSpace ℝ (Fin d)),
    #X = n ∧
    (∀ S ⊆ X, #S ≤ d + 1 → AffineIndependent ℝ ((↑) : S → EuclideanSpace ℝ (Fin d))) ∧
    ∀ k > 2 ^ (d - 1) * (∏ i ∈ range (d - 1), Nat.nth Nat.Prime i + 1),
      ¬ ∃ Y : Finset (EuclideanSpace ℝ (Fin d)), #Y = k ∧
        IsHole (X : Set (EuclideanSpace ℝ (Fin d))) Y := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hd
  obtain ⟨X, hn, hX, h⟩ := exists_inGeneralPosition_forall_not_isHole d n
  exact ⟨X, hn, hX, fun k hk ⟨Y, hY, hYX⟩ => h Y (hY ▸ hk) hYX⟩

/-! ### Horton sets in higher dimensions -/

/-- **Sets high above others in `ℝ^d`** (p. 38). Let `A` and `B` be finite sets in `ℝ^(d+1)`. The
set `A` lies high above `B` if and only if every hyperplane `⟪u, x⟫ = c` through `d + 1` points of
`A` lies above all points of `B` and every hyperplane through `d + 1` points of `B` lies below all
points of `A`. The last coordinate of the normal vector `u` is positive. -/
theorem page_38_high_above {A B : Finset (EuclideanSpace ℝ (Fin (d + 1)))} : LiesHighAbove A B ↔
    (∀ T ⊆ A, #T = d + 1 → ∀ (u : EuclideanSpace ℝ (Fin (d + 1))) (c : ℝ), 0 < u (Fin.last d) →
      (∀ t ∈ T, ⟪u, t⟫ = c) → ∀ b ∈ B, ⟪u, b⟫ < c) ∧
    ∀ T ⊆ B, #T = d + 1 → ∀ (u : EuclideanSpace ℝ (Fin (d + 1))) (c : ℝ), 0 < u (Fin.last d) →
      (∀ t ∈ T, ⟪u, t⟫ = c) → ∀ a ∈ A, c < ⟪u, a⟫ :=
  ⟨fun h => ⟨h.above, h.below⟩, fun h => ⟨h.1, h.2⟩⟩

/-- **The residue classes** (p. 38). Let `x 0, …, x (n - 1)` be points in `ℝ^(d+1)` with increasing
first coordinates, and let `H` be the set of these points. Then `residueClass q r H` consists of the
points `x i` with `i` congruent to `r` modulo `q`. -/
theorem page_38_residue_classes [DecidableEq (EuclideanSpace ℝ (Fin (d + 1)))]
    {x : ℕ → EuclideanSpace ℝ (Fin (d + 1))} {n : ℕ} (hx : ∀ i j, i < j → j < n → x i 0 < x j 0)
    (q r : ℕ) :
    residueClass q r ((range n).image x) = ({i ∈ range n | i % q = r} : Finset ℕ).image x :=
  residueClass_image hx q r

open scoped Classical in
/-- **Horton sets in `ℝ^d`** (p. 38). All finite sets in `ℝ^1` are Horton sets. For `d ≥ 0` let `p`
be the prime number with the index `d`, where `2` has the index `0`. A finite set `H` in `ℝ^(d+2)`
is a Horton set if and only if

* it is in general position, and no two of its points have a common coordinate,
* its projection to the first `d + 1` coordinates is a Horton set in `ℝ^(d+1)`, and
* it has at most one point, or the sets `residueClass p r H` of the points whose number in the order
  of the first coordinates is congruent to `r` modulo `p` are Horton sets, and every set `I` of at
  least two residues has a partition into nonempty sets `J` and `K` such that the union of the
  classes for `J` lies high above the union of the classes for `K`. -/
theorem page_38_horton : (∀ H : Finset (EuclideanSpace ℝ (Fin 1)), IsHortonOfDim 0 H) ∧
    ∀ (d : ℕ) (H : Finset (EuclideanSpace ℝ (Fin (d + 2)))) (p : ℕ), p = Nat.nth Nat.Prime d →
      (IsHortonOfDim (d + 1) H ↔
        ((∀ S ⊆ H, #S ≤ d + 3 →
            AffineIndependent ℝ ((↑) : S → EuclideanSpace ℝ (Fin (d + 2)))) ∧
          ∀ i, ∀ x ∈ H, ∀ y ∈ H, x i = y i → x = y) ∧
        IsHortonOfDim d (H.image fun x => WithLp.toLp 2 fun i => x i.castSucc) ∧
        (#H ≤ 1 ∨ (∀ r < p, IsHortonOfDim (d + 1) (residueClass p r H)) ∧
          ∀ I ⊆ range p, 2 ≤ #I → ∃ J K, J ∪ K = I ∧ Disjoint J K ∧ J.Nonempty ∧ K.Nonempty ∧
            LiesHighAbove (J.biUnion fun r => residueClass p r H)
              (K.biUnion fun r => residueClass p r H))) := by
  refine ⟨fun _ => trivial, fun d H p hp => ?_⟩
  subst hp
  rw [isHortonOfDim_succ_iff]
  exact and_congr (and_congr_right fun _ => ⟨fun h i x hx y hy hxy => h i hx hy hxy,
    fun h i x hx y hy hxy => h i x hx y hy hxy⟩) Iff.rfl

/-- **Horton sets in `ℝ^2`** (p. 38). For a set in general position in the plane without common
coordinates the definition for `d = 2` is the definition of Horton sets on p. 36. -/
theorem page_38_plane {H : Finset (EuclideanSpace ℝ (Fin 2))}
    (h : ∀ S ⊆ H, #S ≤ 3 → AffineIndependent ℝ ((↑) : S → EuclideanSpace ℝ (Fin 2)))
    (h' : ∀ i, ∀ x ∈ H, ∀ y ∈ H, x i = y i → x = y) : IsHortonOfDim 1 H ↔ IsHorton H :=
  isHortonOfDim_one_iff ⟨h, fun i x hx y hy hxy => h' i x hx y hy hxy⟩

/-- **Existence of Horton sets in `ℝ^d`** (p. 38). For all `d` and `n` there is a Horton set with
`n` points in `ℝ^(d+1)`. -/
theorem page_38_existence (d n : ℕ) :
    ∃ H : Finset (EuclideanSpace ℝ (Fin (d + 1))), #H = n ∧ IsHortonOfDim d H := by
  obtain ⟨H, hn, -, hH⟩ := exists_isHortonOfDim d n
  exact ⟨H, hn, hH⟩

/-- **Holes in Horton sets in `ℝ^d`** (p. 38), a theorem of Valtr. Let `P` be the product of the
first `d` prime numbers. No Horton set in `ℝ^(d+1)` contains a `k`-hole for any
`k > 2^d (P + 1)`. -/
theorem page_38_holes {H : Finset (EuclideanSpace ℝ (Fin (d + 1)))} (h : IsHortonOfDim d H) {k : ℕ}
    (hk : 2 ^ d * (∏ i ∈ range d, Nat.nth Nat.Prime i + 1) < k) :
    ¬ ∃ Y : Finset (EuclideanSpace ℝ (Fin (d + 1))), #Y = k ∧
      IsHole (H : Set (EuclideanSpace ℝ (Fin (d + 1)))) Y :=
  fun ⟨_, hY, hYH⟩ => h.not_isHole (hY ▸ hk) hYH

end LecturesOnDiscreteGeometry
