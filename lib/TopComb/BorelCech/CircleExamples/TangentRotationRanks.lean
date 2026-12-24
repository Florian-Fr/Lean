module

public import TopComb.BorelCech.CircleExamples.TangentRotation
public import TopComb.BorelCech.CircleExamples.DegreeOneMap
public import TopComb.BorelCech.CircleOddSpheresRational
public import TopComb.Cech.OddSphereProductsSpheres
public import TopComb.Cech.RationalCoefficients

/-!
# A circle action on `S³ × S⁵ × S⁹` whose fixed set is not a product of spheres

Bredon, *Introduction to Compact Transformation Groups*, Section VII.10, p. 425.

Let `f : S³ × S⁵ → S⁸` be a map that induces an isomorphism of `Ȟ⁸( ; ℤ)`, and let the circle act on
`X = (S³ × S⁵) × S⁹` by the rotations of `Cech.RotatedProduct f`. The fixed set `F` is the unit
sphere bundle `Cech.OrthogonalSphereBundle f` of the pullback of the tangent bundle of `S⁸`.

* `Cech.SphereThreeFive.nonempty_equiv_bundle`, `Cech.SphereThreeFive.two_smul_bundle`,
  `Cech.SphereThreeFive.subsingleton_bundle`: `Ȟⁱ(F; ℤ) ≅ ℤ` for `i = 0, 3, 5, 10, 12, 15`,
  `2 Ȟ⁸(F; ℤ) = 0`, and `Ȟⁱ(F; ℤ) = 0` in the other degrees;
* `Cech.SphereThreeFive.rank_bundle`: the ranks of `Ȟⁱ(F; ℚ)`;
* `Cech.SphereThreeFive.not_isOddSphereProduct_bundle`: `F` is not a rational cohomology product of
  odd-dimensional spheres, since the sum of the ranks is `6`.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Metric Module TensorProduct DirectSum TopComb.KTheory

namespace TopComb.Cech

local notation "𝕊" n => sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- The unit sphere of `ℝⁿ⁺¹` is a round `n`-sphere. -/
theorem isRoundSphere_self (n : ℕ) : IsRoundSphere n (𝕊 n) := ⟨Homeomorph.refl _⟩

namespace SphereThreeFive

section Base

/-- The groups of `S³ × S⁵` in the degrees `0`, `3`, `5`, `8` are infinite cyclic. -/
theorem nonempty_equiv_threeFive {i : ℕ} (hi : i = 0 ∨ i = 3 ∨ i = 5 ∨ i = 8) :
    Nonempty (CohomologyGroup ℤ ((𝕊 3) × 𝕊 5) i ≃ₗ[ℤ] ℤ) := by
  have : Nonempty (𝕊 3) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have : Nonempty (𝕊 5) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  exact IsRoundSphere.nonempty_equiv_prod three_ne_zero (by norm_num) (by norm_num)
    (isRoundSphere_self 3) (isRoundSphere_self 5) hi

/-- The other groups of `S³ × S⁵` are zero. -/
theorem subsingleton_threeFive {i : ℕ} (h₀ : i ≠ 0) (h₃ : i ≠ 3) (h₅ : i ≠ 5) (h₈ : i ≠ 8) :
    Subsingleton (CohomologyGroup ℤ ((𝕊 3) × 𝕊 5) i) :=
  IsRoundSphere.subsingleton_prod three_ne_zero (by norm_num) (isRoundSphere_self 3)
    (isRoundSphere_self 5) h₀ h₃ h₅ h₈

instance (i : ℕ) : Module.Free ℤ (RelCohomology ℤ ((𝕊 3) × 𝕊 5) ∅ i) := by
  by_cases h : i = 0 ∨ i = 3 ∨ i = 5 ∨ i = 8
  · exact .of_equiv (nonempty_equiv_threeFive h).some.symm
  · push Not at h
    have := subsingleton_threeFive h.1 h.2.1 h.2.2.1 h.2.2.2
    exact inferInstance

/-- The cross product for `S⁸ × (S³ × S⁵)` is bijective. -/
theorem bijective_crossMap_eight :
    Function.Bijective (crossMap ℤ (𝕊 8) (∅ : Set ((𝕊 3) × 𝕊 5))) :=
  bijective_crossMap_sphere ℤ 9 isClosed_empty

/-- The cross product with a class of degree zero of `S⁸` comes from the second factor. -/
theorem crossClass_zero_mem {j : ℕ} (h : 0 + j = j) (a : CohomologyGroup ℤ (𝕊 8) 0)
    (b : CohomologyGroup ℤ ((𝕊 3) × 𝕊 5) j) : crossClass h a b ∈ LinearMap.range
      (groupMap (R := ℤ)
        (continuous_snd : Continuous (Prod.snd : (𝕊 8) × ((𝕊 3) × 𝕊 5) → _)) j) := by
  obtain ⟨r, rfl⟩ := (isRoundSphere_self 8).surjective_smul_one (by norm_num) a
  exact ⟨_, (crossClass_smul_one_left r b).symm⟩

/-- In the degrees in which `Ȟⁱ⁻⁸(S³ × S⁵; ℤ) = 0`, all classes of `S⁸ × (S³ × S⁵)` come from
`S³ × S⁵`. -/
theorem surjective_snd_eight {i : ℕ}
    (h : ∀ j, 8 + j = i → Subsingleton (CohomologyGroup ℤ ((𝕊 3) × 𝕊 5) j)) :
    Function.Surjective (groupMap (R := ℤ)
      (continuous_snd : Continuous (Prod.snd : (𝕊 8) × ((𝕊 3) × 𝕊 5) → _)) i) := fun y => by
  refine mem_of_surjective_crossMap bijective_crossMap_eight.2 (LinearMap.range _)
    (fun k j hkj a b => ?_) y
  by_cases h0 : k = 0
  · subst h0
    obtain rfl : j = i := by omega
    exact crossClass_zero_mem hkj a b
  · by_cases h8 : k = 8
    · subst h8
      have := h j hkj
      rw [Subsingleton.elim b 0, crossClass_zero_right]
      exact Submodule.zero_mem _
    · have := (isRoundSphere_self 8).subsingleton (by norm_num) h0 h8
      rw [Subsingleton.elim a 0, crossClass_zero_left]
      exact Submodule.zero_mem _

/-- The cross product with a class of degree zero of `S³ × S⁵` comes from the first factor. -/
theorem crossClass_mem_range_fst (a : CohomologyGroup ℤ (𝕊 8) 8)
    (b : CohomologyGroup ℤ ((𝕊 3) × 𝕊 5) 0) : crossClass (rfl : 8 + 0 = 8) a b ∈ LinearMap.range
      (groupMap (R := ℤ)
        (continuous_fst : Continuous (Prod.fst : (𝕊 8) × ((𝕊 3) × 𝕊 5) → _)) 8) := by
  obtain ⟨φ⟩ := nonempty_equiv_threeFive (Or.inl rfl)
  obtain ⟨r, rfl⟩ := (bijective_smul_one (R := ℤ) φ).2 b
  exact ⟨_, (crossClass_smul_one_right r a).symm⟩

/-- Every class of degree `8` of `S⁸ × (S³ × S⁵)` is a sum of a class of `S⁸` and a class of
`S³ × S⁵`. -/
theorem exists_eq_add_eight (y : CohomologyGroup ℤ ((𝕊 8) × ((𝕊 3) × 𝕊 5)) 8) :
    ∃ s x, y = groupMap (R := ℤ) continuous_fst 8 s + groupMap (R := ℤ) continuous_snd 8 x := by
  let P : Submodule ℤ (CohomologyGroup ℤ ((𝕊 8) × ((𝕊 3) × 𝕊 5)) 8) :=
    LinearMap.range (groupMap (R := ℤ)
      (continuous_fst : Continuous (Prod.fst : (𝕊 8) × ((𝕊 3) × 𝕊 5) → _)) 8) ⊔
        LinearMap.range (groupMap (R := ℤ)
          (continuous_snd : Continuous (Prod.snd : (𝕊 8) × ((𝕊 3) × 𝕊 5) → _)) 8)
  suffices h : y ∈ P by
    obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, h⟩ := Submodule.mem_sup.1 h
    exact ⟨a, b, h.symm⟩
  refine mem_of_surjective_crossMap bijective_crossMap_eight.2 P (fun k j hkj a b => ?_) y
  by_cases h0 : k = 0
  · subst h0
    obtain rfl : j = 8 := by omega
    exact Submodule.mem_sup_right (crossClass_zero_mem hkj a b)
  · by_cases h8 : k = 8
    · subst h8
      obtain rfl : j = 0 := by omega
      exact Submodule.mem_sup_left (crossClass_mem_range_fst a b)
    · have := (isRoundSphere_self 8).subsingleton (by norm_num) h0 h8
      rw [Subsingleton.elim a 0, crossClass_zero_left]
      exact Submodule.zero_mem _

/-- The groups of `S⁸ × (S³ × S⁵)` in the degrees `11`, `13`, `16` are infinite cyclic. -/
theorem nonempty_equiv_eight {j : ℕ} (hj : j = 3 ∨ j = 5 ∨ j = 8) :
    Nonempty (CohomologyGroup ℤ ((𝕊 8) × ((𝕊 3) × 𝕊 5)) (8 + j) ≃ₗ[ℤ] ℤ) := by
  obtain ⟨φ⟩ := (isRoundSphere_self 8).nonempty_topEquiv (by norm_num)
  obtain ⟨ψ⟩ := nonempty_equiv_threeFive (Or.inr hj)
  refine nonempty_equiv_int_of_crossMap bijective_crossMap_eight φ ψ fun i' j' h hi => ?_
  by_cases h0 : i' = 0
  · exact Or.inr (subsingleton_threeFive (by omega) (by omega) (by omega) (by omega))
  · exact Or.inl ((isRoundSphere_self 8).subsingleton (by norm_num) h0 hi)

end Base

section Bundle

/-- `a + b = 0 = - a + b` gives `2 a = 0`. -/
theorem two_eq_zero_of_add {A : Type*} [AddCommGroup A] {a b : A} (h : a + b = 0)
    (h' : -a + b = 0) : a + a = 0 := by
  have h₁ : a + a = (a + b) - (-a + b) := by abel
  rw [h₁, h, h', sub_zero]

open OrthogonalSphereBundle

variable (f : C((𝕊 3) × 𝕊 5, 𝕊 8))
  (hf : Function.Bijective (groupMap (R := ℤ) f.continuous 8))

include hf in
/-- Classes of `Ȟⁱ(S⁸ × (S³ × S⁵))`, `i ≠ 11, 13, 16`, are determined by their restrictions to the
graphs of `f` and `- f`. -/
theorem detects {i : ℕ} (h₁ : i ≠ 11) (h₂ : i ≠ 13) (h₃ : i ≠ 16) : Detects f i :=
    fun z hz hz' => by
  by_cases h8 : i = 8
  · subst h8
    obtain ⟨s, x, rfl⟩ := exists_eq_add_eight z
    have key : ∀ g : C((𝕊 3) × 𝕊 5, 𝕊 8), groupMap (R := ℤ) (graph g).continuous 8
        (groupMap (R := ℤ) continuous_fst 8 s + groupMap (R := ℤ) continuous_snd 8 x) =
          groupMap (R := ℤ) g.continuous 8 s + x := fun g => by
      rw [map_add]
      exact congrArg₂ (· + ·)
        (groupMap_groupMap (R := ℤ) (graph g).continuous continuous_fst g.continuous
          (fun _ => rfl) s)
        ((groupMap_groupMap (R := ℤ) (graph g).continuous continuous_snd continuous_id
          (fun _ => rfl) x).trans (groupMap_id _ x))
    rw [key] at hz hz'
    rw [groupMap_opposite f (by norm_num) (by decide)] at hz'
    have h₄ : (2 : ℤ) • groupMap (R := ℤ) f.continuous 8 s = 0 := by
      rw [two_zsmul]
      exact two_eq_zero_of_add hz hz'
    obtain ⟨ψ⟩ := nonempty_equiv_threeFive (i := 8) (by norm_num)
    have h₅ : groupMap (R := ℤ) f.continuous 8 s = 0 := by
      refine ψ.map_eq_zero_iff.1 ((mul_eq_zero.1 ?_).resolve_left (two_ne_zero (α := ℤ)))
      rw [← smul_eq_mul, ← map_zsmul, h₄, map_zero]
    rw [h₅, zero_add] at hz
    rw [hf.1 (h₅.trans (map_zero _).symm), hz, map_zero, map_zero, add_zero]
  · obtain ⟨x, rfl⟩ := surjective_snd_eight (fun j hj =>
      subsingleton_threeFive (by omega) (by omega) (by omega) (by omega)) z
    have h := groupMap_groupMap (R := ℤ) (graph f).continuous continuous_snd continuous_id
      (fun _ => rfl) x
    rw [hz, groupMap_id] at h
    rw [← h, map_zero]

include hf

/-- **The integral cohomology of the fixed set, infinite cyclic groups**: `Ȟⁱ(F; ℤ) ≅ ℤ` in the
degrees `0`, `3`, `5`, `10`, `12`, `15`. -/
theorem nonempty_equiv_bundle {i : ℕ}
    (hi : i = 0 ∨ i = 3 ∨ i = 5 ∨ i = 10 ∨ i = 12 ∨ i = 15) :
    Nonempty (CohomologyGroup ℤ (OrthogonalSphereBundle f) i ≃ₗ[ℤ] ℤ) := by
  have low : (i = 0 ∨ i = 3 ∨ i = 5) →
      Nonempty (CohomologyGroup ℤ (OrthogonalSphereBundle f) i ≃ₗ[ℤ] ℤ) := fun h => by
    obtain ⟨φ⟩ := nonempty_equiv_threeFive (i := i) (by omega)
    have hb := bijective_proj f (surjective_snd_eight fun j hj => absurd hj (by omega))
      (detects f hf (i := i + 1) (by omega) (by omega) (by omega))
    exact ⟨(LinearEquiv.ofBijective _ hb).symm.trans φ⟩
  have high : ∀ j, j = 3 ∨ j = 5 ∨ j = 8 → i + 1 = 8 + j →
      Nonempty (CohomologyGroup ℤ (OrthogonalSphereBundle f) i ≃ₗ[ℤ] ℤ) := fun j hj hij => by
    obtain ⟨φ⟩ := nonempty_equiv_eight hj
    rw [← hij] at φ
    have := subsingleton_threeFive (i := i) (by omega) (by omega) (by omega) (by omega)
    have := subsingleton_threeFive (i := i + 1) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨ψ⟩ := OrthogonalSphereBundle.nonempty_equiv f (i := i)
    exact ⟨ψ.trans φ⟩
  rcases hi with h | h | h | h | h | h
  · exact low (Or.inl h)
  · exact low (Or.inr (Or.inl h))
  · exact low (Or.inr (Or.inr h))
  · exact high 3 (by omega) (by omega)
  · exact high 5 (by omega) (by omega)
  · exact high 8 (by omega) (by omega)

/-- **The integral cohomology of the fixed set, degree `8`**: `2 Ȟ⁸(F; ℤ) = 0`. -/
theorem two_smul_bundle (z : CohomologyGroup ℤ (OrthogonalSphereBundle f) 8) : (2 : ℤ) • z = 0 :=
  OrthogonalSphereBundle.two_smul_eq_zero f (by norm_num) (by decide) hf.2
    (detects f hf (by norm_num) (by norm_num) (by norm_num)) z

/-- **The integral cohomology of the fixed set, zero groups**. -/
theorem subsingleton_bundle {i : ℕ} (h0 : i ≠ 0) (h3 : i ≠ 3) (h5 : i ≠ 5) (h8 : i ≠ 8)
    (h10 : i ≠ 10) (h12 : i ≠ 12) (h15 : i ≠ 15) :
    Subsingleton (CohomologyGroup ℤ (OrthogonalSphereBundle f) i) := by
  have := subsingleton_threeFive h0 h3 h5 h8
  exact (surjective_proj f (detects f hf (by omega) (by omega) (by omega))).subsingleton

/-- **The rational cohomology of the fixed set** (Bredon, *Introduction to Compact Transformation
Groups*, p. 425): `Ȟⁱ(F; ℚ)` has rank `1` for `i = 0, 3, 5, 10, 12, 15` and rank `0` otherwise. -/
theorem rank_bundle (i : ℕ) : Module.rank ℚ (CohomologyGroup ℚ (OrthogonalSphereBundle f) i) =
    if i ∈ ({0, 3, 5, 10, 12, 15} : Finset ℕ) then 1 else 0 := by
  refine (rank_rat_eq_rank_int (OrthogonalSphereBundle f) ∅ i).trans ?_
  split_ifs with hi
  · obtain ⟨φ⟩ := nonempty_equiv_bundle f hf (i := i) (by simpa using hi)
    exact φ.rank_eq.trans (rank_self ℤ)
  · by_cases h8 : i = 8
    · subst h8
      refine rank_eq_zero_iff.2 fun z => ⟨2, two_ne_zero, ?_⟩
      exact (int_smul_eq_zsmul _ 2 z).trans (two_smul_bundle f hf z)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have := subsingleton_bundle f hf hi.1 hi.2.1 hi.2.2.1 h8 hi.2.2.2.1 hi.2.2.2.2.1
        hi.2.2.2.2.2
      exact rank_subsingleton' _ _

/-- The sum of the ranks of the rational cohomology of the fixed set is `6`. -/
theorem tsum_rank_bundle :
    ∑' i, rankENat ℚ (CohomologyGroup ℚ (OrthogonalSphereBundle f) i) = 6 := by
  rw [tsum_eq_sum (s := {0, 3, 5, 10, 12, 15}) fun i hi => by
    rw [rankENat, rank_bundle f hf, ite_eq_right hi, map_zero]]
  rw [Finset.sum_congr rfl fun i hi => by
    rw [rankENat, rank_bundle f hf, ite_eq_left hi, map_one]]
  simp

/-- **The fixed set is not a rational cohomology product of odd-dimensional spheres** (Bredon,
*Introduction to Compact Transformation Groups*, p. 425): the sum of the ranks is not a power
of `2`. -/
theorem not_isOddSphereProduct_bundle {k : ℕ} (r : Fin k → ℕ) :
    ¬IsOddSphereProduct ℚ (OrthogonalSphereBundle f) r := fun h => by
  have h₁ : ((2 ^ k : ℕ) : ℕ∞) = (6 : ℕ) := h.tsum_rank.symm.trans (tsum_rank_bundle f hf)
  have h₂ : 2 ^ k = 6 := by exact_mod_cast h₁
  have h₃ : 3 ∣ 2 ^ k := h₂ ▸ (by norm_num)
  exact absurd (Nat.prime_three.dvd_of_dvd_pow h₃) (by norm_num)

end Bundle

end SphereThreeFive

end TopComb.Cech
