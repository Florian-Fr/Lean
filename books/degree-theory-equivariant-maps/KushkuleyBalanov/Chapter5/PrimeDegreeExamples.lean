module

public import KushkuleyBalanov.Chapter5.PrimeDegree
public import TopComb.Index.FixedSetOrientation.DiagonalSpheres

/-!
# Chapter 5, an example for condition (c) of Theorem 5.8

A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*, p. 122. In
`theorem_5_8` condition (c) contains the equality `dim M^H = dim S(V^H)` for each minimal orbit type
`(H)`. This example shows the role of this part of the condition.

The group `G = ℤ/p` acts on the unit sphere `M` of `ℝ² ⊕ ℂ²` and on the unit sphere `S` of
`V = ℝ⁴ ⊕ ℂ` by rotations of the complex coordinates; both spheres have dimension `5`. The only
minimal orbit type of `M` is `(G)`, and `dim M^G = 1 < 3 = dim S^G`. So there is no minimal orbit
type with equal dimensions, and a condition which speaks about the minimal orbit types with equal
dimensions only is satisfied. The degree of each equivariant map from `M` to `S` is divisible by
`p`, so (a) does not hold.

* `PrimeExample.isLocallyLinear`, `PrimeExample.isPreconnected`, `PrimeExample.nonempty_row`,
  `PrimeExample.dim_le`: the assumptions of `theorem_5_8` and the inequalities in (a);
* `PrimeExample.isMinimalOrbitType_iff`, `PrimeExample.dim_ne`: the minimal orbit types;
* `PrimeExample.deg_modEq_zero`: the degrees;
* `PrimeExample.example_5_8`: the conclusion.
-/

@[expose] public section

noncomputable section

open Set Topology Module Metric MulAction TopComb TopComb.OrbitDegree TopComb.HomotopyRep

namespace KushkuleyBalanov.PrimeExample

variable (p : ℕ) [Fact p.Prime]

/-- The cyclic group of order `p`. -/
abbrev CyclicGroup : Type := Multiplicative (ZMod p)

/-- The rotation of `ℂ` by the angles `2πj/p`. -/
def character : CyclicGroup p →* Circle := weightCharacter (.id (ZMod p))

/-- The representation `ℝ² ⊕ ℂ²`, where `ℝ² = ℂ` has the trivial action. -/
def source : CyclicGroup p →* (EuclideanSpace ℂ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 3)) :=
  diagonalRep ![1, character p, character p]

/-- The representation `V = ℝ⁴ ⊕ ℂ`, where `ℝ⁴ = ℂ²` has the trivial action. -/
def target : CyclicGroup p →* (EuclideanSpace ℂ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 3)) :=
  diagonalRep ![1, 1, character p]

instance : MulAction (CyclicGroup p) (sphere (0 : EuclideanSpace ℂ (Fin 3)) 1) :=
  sphereAction (target p)

theorem coe_smul_target (g : CyclicGroup p) (x : sphere (0 : EuclideanSpace ℂ (Fin 3)) 1) :
    ((g • x : sphere (0 : EuclideanSpace ℂ (Fin 3)) 1) : EuclideanSpace ℂ (Fin 3)) =
      target p g x := rfl

theorem isPGroup : IsPGroup p (CyclicGroup p) :=
  IsPGroup.of_card (n := 1) (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, pow_one])

theorem eq_bot_or_eq_top (H : Subgroup (CyclicGroup p)) : H = ⊥ ∨ H = ⊤ :=
  have : Fact (Nat.card (CyclicGroup p)).Prime := ⟨by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    exact Fact.out⟩
  H.eq_bot_or_eq_top_of_prime_card

theorem character_ne_one : ¬ ∀ g ∈ (⊤ : Subgroup (CyclicGroup p)), character p g = 1 := fun h =>
  one_ne_zero (α := ZMod p) ((weightCharacter_eq_one_iff _ _).mp
    (h (Multiplicative.ofAdd 1) (Subgroup.mem_top _)))

/-! ### The dimensions -/

theorem finrank_source_top : finrank ℝ (fixedVec (source p) ⊤) = 2 := by
  refine (finrank_fixedVec_diagonalRep (· = 0) fun i => ?_).trans (by simp)
  fin_cases i
  · simp
  · simpa using character_ne_one p
  · simpa using character_ne_one p

theorem finrank_target_top : finrank ℝ (fixedVec (target p) ⊤) = 4 := by
  refine (finrank_fixedVec_diagonalRep (· ≠ 2) fun i => ?_).trans (by simp)
  fin_cases i
  · simp
  · simp
  · simpa using character_ne_one p

theorem finrank_bot (χ : Fin 3 → CyclicGroup p →* Circle) :
    finrank ℝ (fixedVec (diagonalRep χ) ⊥) = 6 := by
  refine (finrank_fixedVec_diagonalRep (fun _ => True) fun i => ?_).trans (by simp)
  simp

/-- `dim M^G = 1`. -/
theorem dim_source_top : coveringDim (fixedSubMulAction (⊤ : Subgroup (CyclicGroup p))
    (RepSphere (source p))) = (1 : ℕ) :=
  coveringDim_fixed_repSphere _ _ (finrank_source_top p)

/-- `dim S^G = 3`. -/
theorem dim_target_top : coveringDim (fixedSubMulAction (⊤ : Subgroup (CyclicGroup p))
    (sphere (0 : EuclideanSpace ℂ (Fin 3)) 1)) = (3 : ℕ) :=
  coveringDim_fixedSphere (coe_smul_target p) (finrank_target_top p)

theorem dim_source_bot : coveringDim (fixedSubMulAction (⊥ : Subgroup (CyclicGroup p))
    (RepSphere (source p))) = (5 : ℕ) :=
  coveringDim_fixed_repSphere _ _ (finrank_bot p _)

theorem dim_target_bot : coveringDim (fixedSubMulAction (⊥ : Subgroup (CyclicGroup p))
    (sphere (0 : EuclideanSpace ℂ (Fin 3)) 1)) = (5 : ℕ) :=
  coveringDim_fixedSphere (coe_smul_target p) (finrank_bot p _)

/-! ### The assumptions of Theorem 5.8 -/

theorem isLocallyLinear : IsLocallyLinear (CyclicGroup p) (RepSphere (source p)) :=
  isLocallyLinear_repSphere _

/-- All fixed sets are connected. -/
theorem isPreconnected (H : Subgroup (CyclicGroup p)) :
    IsPreconnected (fixedSubMulAction H (RepSphere (source p)) : Set (RepSphere (source p))) := by
  rcases eq_bot_or_eq_top p H with rfl | rfl
  · exact isPreconnected_fixed_repSphere _ _ (finrank_bot p _)
  · exact isPreconnected_fixed_repSphere _ _ (finrank_source_top p)

/-- The spheres have orientations, so the degree is defined. -/
theorem nonempty_row : Nonempty (FixedRow (target p) (RepSphere (source p)) ⊥) :=
  nonempty_fixedRow_repSphere _ _ _ (finrank_bot p _) (finrank_bot p _)

/-- `dim M^H ≤ dim S^H` for all subgroups `H`. -/
theorem dim_le (H : Subgroup (CyclicGroup p)) :
    coveringDim (fixedSubMulAction H (RepSphere (source p))) ≤
      coveringDim (fixedSubMulAction H (sphere (0 : EuclideanSpace ℂ (Fin 3)) 1)) := by
  rcases eq_bot_or_eq_top p H with rfl | rfl
  · rw [dim_source_bot, dim_target_bot]
  · rw [dim_source_top, dim_target_top]
    exact_mod_cast (by norm_num : 1 ≤ 3)

/-! ### The minimal orbit types and the degrees -/

/-- The only minimal orbit type of `M` is `(G)`. -/
theorem isMinimalOrbitType_iff (H : Subgroup (CyclicGroup p)) :
    IsMinimalOrbitType (RepSphere (source p)) H ↔ H = ⊤ := by
  let e : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 1
  let x : RepSphere (source p) := ⟨e, mem_sphere_zero_iff_norm.mpr (by simp [e])⟩
  have hx : stabilizer (CyclicGroup p) x = ⊤ := (Subgroup.eq_top_iff' _).mpr fun g =>
    mem_stabilizer_repSphere.mpr fun i hi => by
      obtain rfl : i = 0 := by
        by_contra h
        exact hi (by simp [x, e, h])
      rfl
  constructor
  · rintro ⟨-, h⟩
    rcases eq_bot_or_eq_top p H with rfl | rfl
    · exact (h x bot_le).symm.trans hx
    · rfl
  · rintro rfl
    exact ⟨⟨x, hx⟩, fun y hy => top_le_iff.mp hy⟩

/-- There is no minimal orbit type `(H)` with `dim M^H = dim S^H`. -/
theorem dim_ne {H : Subgroup (CyclicGroup p)} (hH : IsMinimalOrbitType (RepSphere (source p)) H) :
    coveringDim (fixedSubMulAction H (RepSphere (source p))) ≠
      coveringDim (fixedSubMulAction H (sphere (0 : EuclideanSpace ℂ (Fin 3)) 1)) := by
  obtain rfl := (isMinimalOrbitType_iff p H).mp hH
  rw [dim_source_top, dim_target_top]
  exact_mod_cast (by norm_num : 1 ≠ 3)

/-- **The degrees of the equivariant maps** from `M` to `S` are divisible by `p`, for all
orientations. So condition (a) of `theorem_5_8` does not hold. -/
theorem deg_modEq_zero (r : FixedRow (target p) (RepSphere (source p)) ⊥)
    (f : C(RepSphere (source p), sphere (0 : EuclideanSpace ℂ (Fin 3)) 1))
    (hf : ∀ (g : CyclicGroup p) x, f (g • x) = g • f x) :
    r.deg f (isEquiv_of_smul (coe_smul_target p) hf) ≡ 0 [ZMOD p] := by
  by_contra h
  obtain ⟨⟨y, hy⟩, -⟩ := (isMinimalOrbitType_iff p ⊤).mpr rfl
  have h₁ := theorem_5_8_dim (coe_smul_target p) (isPGroup p) (isLocallyLinear p)
    (fun x => dim_le p _) r hf h (isPreconnected p ⊤) (x := y) fun g _ =>
      mem_stabilizer_iff.mp (hy.ge (Subgroup.mem_top g))
  exact dim_ne p ((isMinimalOrbitType_iff p ⊤).mpr rfl) h₁

/-- Condition (a) of `theorem_5_8` does not hold, although no minimal orbit type `(H)` satisfies
`dim M^H = dim S^H`. -/
theorem example_5_8 (r : FixedRow (target p) (RepSphere (source p)) ⊥) :
    (∀ H : Subgroup (CyclicGroup p), IsMinimalOrbitType (RepSphere (source p)) H →
      coveringDim (fixedSubMulAction H (RepSphere (source p))) =
        coveringDim (fixedSubMulAction H (sphere (0 : EuclideanSpace ℂ (Fin 3)) 1)) →
      PrimeFixedMap (RepSphere (source p)) (target p) p H) ∧
    ¬ ∃ (f : C(RepSphere (source p), sphere (0 : EuclideanSpace ℂ (Fin 3)) 1))
      (hf : ∀ (g : CyclicGroup p) x, f (g • x) = g • f x),
        ¬ r.deg f (isEquiv_of_smul (coe_smul_target p) hf) ≡ 0 [ZMOD p] :=
  ⟨fun _ hH h => (dim_ne p hH h).elim, fun ⟨f, hf, h⟩ => h (deg_modEq_zero p r f hf)⟩

end KushkuleyBalanov.PrimeExample
