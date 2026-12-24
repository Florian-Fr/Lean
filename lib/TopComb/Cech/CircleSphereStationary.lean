module

public import TopComb.Cech.CircleSphereOrbit
public import TopComb.Cech.FiniteDisjointUnion
public import TopComb.Cech.FloydCircle

/-!
# Orbit spaces of circle actions with fixed points on rational cohomology spheres

Bredon, *Introduction to Compact Transformation Groups*, the remark after Theorem III.10.12
(p. 165), which extends Borel's formula to actions with stationary points. This file has the two
steps that replace those of the proof of Theorem III.10.12.

* Let the circle `T` act with finitely many orbit types on a paracompact Hausdorff space `Y` with
  finitistic orbit space `Y*`, let `Y` be a rational Čech cohomology `r`-sphere and `Y^T` a rational
  Čech cohomology `r₀`-sphere. Then `r₀ ≤ r`, `r − r₀` is even, and `rk Ȟⁱ(Y*, Y^T; ℚ)` is `1` for
  `i = r₀ + 1, r₀ + 3, …, r − 1` and `0` otherwise
  (`TopComb.Cech.rankENat_orbit_fixed_of_sphere`). The upper bound is Theorem III.10.9. The groups
  are not zero by the Smith–Gysin sequence (10.5): `Ȟʳ(Y) → Ȟʳ⁻¹(Y*, Y^T)` is injective for
  `r > r₀`, and `Ȟⁱ(Y*, Y^T) → Ȟⁱ⁺²(Y*, Y^T)` is onto for `r₀ ≤ i`, `i + 2 < r`.
* For finitely many closed sets `F_j` with `F_i ∩ F_j ⊆ A` for `i ≠ j`, which together with the
  closed set `A` cover a paracompact Hausdorff space `Y`, the ranks of `Ȟⁿ(F_j, A ∩ F_j; M)` add up
  to that of `Ȟⁿ(Y, A; M)` (`TopComb.Cech.rankENat_cohomology_eq_sum_of_inter_subset`).
-/

@[expose] public section

noncomputable section

open Set MulAction
open scoped Pointwise

universe u v w

namespace TopComb.Cech

section Union

/-- **Two closed pieces which meet inside `A`**: for closed `C₁`, `C₂` with `C₁ ∪ C₂ = X` and
`C₁ ∩ C₂ ⊆ A`, the restrictions `Ȟⁿ(X, A) → Ȟⁿ(C₁, A ∩ C₁) × Ȟⁿ(C₂, A ∩ C₂)` form a bijection. -/
theorem bijective_mvToProd_of_inter_subset {X : Type u} [TopologicalSpace X] [ParacompactSpace X]
    [T2Space X] {A C₁ C₂ : Set X} (hA : IsClosed A) (hC₁ : IsClosed C₁) (hC₂ : IsClosed C₂)
    (hcov : C₁ ∪ C₂ = univ) {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R)
    (hsub : C₁ ∩ C₂ ⊆ A) (n : ℕ) : Function.Bijective (mvToProd A C₁ C₂ M n) := by
  have h₀ := fun m => subsingleton_cohomology_of_eq_univ (G := PUnit.{1})
    (A := (Subtype.val ⁻¹' A : Set ↥(C₁ ∩ C₂))) (eq_univ_of_forall fun x => hsub x.2) .rel M m
  refine ⟨?_, fun y => (exact_mvToProd_mvFromProd hA hC₁ hC₂ hcov M n y).1
    (Subsingleton.elim _ _)⟩
  cases n with
  | zero => exact injective_mvToProd_zero hA hC₁ hC₂ hcov M
  | succ m =>
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨z, rfl⟩ := (exact_mvConnecting_mvToProd hA hC₁ hC₂ hcov M m x).1 hx
    have := h₀ m
    rw [Subsingleton.elim z 0, map_zero]

variable {K : Type v} [Field K]

/-- **Ranks of Čech cohomology of a finite union of closed sets which meet inside `A`**: if finitely
many closed sets `F_j`, `j ∈ s`, with `F_i ∩ F_j ⊆ A` for `i ≠ j`, cover the paracompact Hausdorff
space `Y` together with the closed set `A`, then over a field
`rk Ȟⁿ(Y, A; M) = ∑_j rk Ȟⁿ(F_j, A ∩ F_j; M)`. -/
theorem rankENat_cohomology_eq_sum_of_inter_subset {ι : Type w} (s : Finset ι) :
    ∀ {Y : Type u} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y]
      (M : ModuleCat.{max u v} K) (F : ι → Set Y) {A : Set Y}, IsClosed A →
      (∀ j ∈ s, IsClosed (F j)) → (∀ i ∈ s, ∀ j ∈ s, i ≠ j → F i ∩ F j ⊆ A) →
      A ∪ (⋃ j ∈ s, F j) = univ →
      ∀ n : ℕ, rankENat K (cohomology PUnit.{1} Y A M n) =
        ∑ j ∈ s, rankENat K (cohomology PUnit.{1} ↥(F j) (Subtype.val ⁻¹' A) M n) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro Y _ _ _ M F A _ _ _ hcov n
    have := subsingleton_cohomology_of_eq_univ (G := PUnit.{1}) (A := A)
      (by simpa using hcov) .rel M n
    rw [Finset.sum_empty]
    exact rankENat_eq_zero
  | insert a s ha ih =>
    intro Y _ _ _ M F A hA hF hinter hcov n
    set C : Set Y := A ∪ ⋃ j ∈ s, F j with hCdef
    have hFa : IsClosed (F a) := hF a (Finset.mem_insert_self a s)
    have hC : IsClosed C := hA.union
      (isClosed_biUnion_finset fun j hj => hF j (Finset.mem_insert_of_mem hj))
    have hcov' : F a ∪ C = univ := by
      rw [← hcov, Finset.set_biUnion_insert, hCdef, union_left_comm]
    have hinter' : F a ∩ C ⊆ A := by
      rintro y ⟨hya, hyA | hyC⟩
      · exact hyA
      · obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hyC
        exact hinter a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj)
          (fun h => ha (h ▸ hj)) ⟨hya, hyj⟩
    have hsplit := rankENat_congr (LinearEquiv.ofBijective _
      (bijective_mvToProd_of_inter_subset hA hFa hC hcov' M hinter' n))
    rw [rankENat_prod] at hsplit
    have : ParacompactSpace ↥C := hC.isClosedEmbedding_subtypeVal.paracompactSpace
    have hrec := ih (Y := ↥C) M (fun j => Subtype.val ⁻¹' F j)
      (hA.preimage continuous_subtype_val)
      (fun j hj => (hF j (Finset.mem_insert_of_mem hj)).preimage continuous_subtype_val)
      (fun i hi j hj hij y hy => hinter i (Finset.mem_insert_of_mem hi) j
        (Finset.mem_insert_of_mem hj) hij hy)
      (by
        refine eq_univ_of_forall fun y => ?_
        rcases y.2 with hy | hy
        · exact Or.inl hy
        · obtain ⟨j, hj, hy⟩ := mem_iUnion₂.1 hy
          exact Or.inr (mem_iUnion₂.2 ⟨j, hj, hy⟩)) n
    rw [hsplit, hrec, Finset.sum_insert ha]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjC : F j ⊆ C := (subset_biUnion_of_mem (u := F) hj).trans subset_union_right
    have hAB : (preimageValHomeomorphOfSubset hjC) ⁻¹' (Subtype.val ⁻¹' A : Set ↥(F j)) =
        (Subtype.val ⁻¹' (Subtype.val ⁻¹' A : Set ↥C) : Set ↥(Subtype.val ⁻¹' F j : Set ↥C)) :=
      rfl
    exact (rankENat_congr (cohomologyIsoOfHomeomorph .rel M n
      (preimageValHomeomorphOfSubset hjC) hAB).toLinearEquiv).symm

end Union

section Counting

/-- `∑_i [m + 2 i = c] = [m ≤ c, c − m even]` in `ℕ∞`. -/
theorem tsum_ite_add_two_mul_eq (m c : ℕ) :
    ∑' i : ℕ, ((if m + 2 * i = c then 1 else 0 : ℕ) : ℕ∞) =
      ((if m ≤ c ∧ Even (c - m) then 1 else 0 : ℕ) : ℕ∞) := by
  by_cases h : m ≤ c ∧ Even (c - m)
  · obtain ⟨hmc, a, ha⟩ := h
    rw [tsum_eq_single a fun i hi => by rw [ite_eq_right (by omega), Nat.cast_zero],
      ite_eq_left (by omega), ite_eq_left ⟨hmc, a, ha⟩]
  · rw [ite_eq_right h, Nat.cast_zero, ← tsum_zero (α := ℕ∞) (β := ℕ)]
    refine tsum_congr fun i => ?_
    rw [ite_eq_right fun h' => h ⟨by omega, i, by omega⟩, Nat.cast_zero]

/-- `#{j < N : j − r₀ odd, j < r} = (r − r₀)/2` for `r₀ ≤ r ≤ N` with `r − r₀` even. -/
theorem sum_range_ite_odd_sub_lt {r₀ r N : ℕ} (h₀ : r₀ ≤ r) (hN : r ≤ N) (he : Even (r - r₀)) :
    2 * ∑ j ∈ Finset.range N, (if Odd (j - r₀) ∧ j < r then 1 else 0) = r - r₀ := by
  have key : ∀ N, 2 * ∑ j ∈ Finset.range N, (if Odd (j - r₀) ∧ j < r then 1 else 0) =
      2 * ((min N r - r₀) / 2) := fun N => by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      obtain ⟨a, ha⟩ := he
      split_ifs with h
      · obtain ⟨⟨m, hm⟩, hNr⟩ := h
        omega
      · by_cases hNr : N < r
        · have hev : Even (N - r₀) := Nat.not_odd_iff_even.1 fun ho => h ⟨ho, hNr⟩
          obtain ⟨m, hm⟩ := hev
          omega
        · omega
  rw [key N]
  obtain ⟨a, ha⟩ := he
  omega

/-- The ranks of `Ȟ*(Y*, Y^T; ℚ)` from the inequality of Theorem III.10.9 and the lower bounds from
the Smith–Gysin sequence. -/
theorem eq_ite_of_shiftRank_le {r₀ r : ℕ} (h₀ : r₀ ≤ r) (he : Even (r - r₀)) {a : ℕ → ℕ∞}
    (hle : ∀ i, a i + ((if i + 1 ≤ r₀ ∧ Even (r₀ - (i + 1)) then 1 else 0 : ℕ) : ℕ∞) ≤
      ((if i + 1 ≤ r ∧ Even (r - (i + 1)) then 1 else 0 : ℕ) : ℕ∞))
    (htop : r₀ < r → 1 ≤ a (r - 1)) (hstep : ∀ i, r₀ ≤ i → i + 2 < r → a (i + 2) ≤ a i) (i : ℕ) :
    a i = ((if Odd (i - r₀) ∧ i < r then 1 else 0 : ℕ) : ℕ∞) := by
  have h := hle i
  by_cases hi : Odd (i - r₀) ∧ i < r
  · rw [ite_eq_left hi]
    refine le_antisymm (le_self_add.trans (h.trans ?_)) ?_
    · exact_mod_cast (by split_ifs <;> omega :
        (if i + 1 ≤ r ∧ Even (r - (i + 1)) then 1 else 0 : ℕ) ≤ 1)
    · obtain ⟨b, hb⟩ : ∃ b, r - 1 = i + 2 * b := by
        obtain ⟨⟨c, hc⟩, hir⟩ := hi
        obtain ⟨d, hd⟩ := he
        exact ⟨d - c - 1, by omega⟩
      have key : ∀ b i, r₀ ≤ i → r - 1 = i + 2 * b → 1 ≤ a i := fun b => by
        induction b with
        | zero => intro i hi hb; rw [show i = r - 1 by omega]; exact htop (by omega)
        | succ b ih => intro i hi hb; exact (ih (i + 2) (by omega) (by omega)).trans
                          (hstep i hi (by omega))
      exact_mod_cast key b i (by obtain ⟨⟨c, hc⟩, -⟩ := hi; omega) hb
  · rw [ite_eq_right hi, Nat.cast_zero]
    by_cases h1 : i + 1 ≤ r₀ ∧ Even (r₀ - (i + 1))
    · rw [ite_eq_left h1] at h
      have h2 : a i + 1 ≤ 0 + 1 := by
        rw [zero_add]
        exact h.trans (by exact_mod_cast (by split_ifs <;> omega :
          (if i + 1 ≤ r ∧ Even (r - (i + 1)) then 1 else 0 : ℕ) ≤ 1))
      exact nonpos_iff_eq_zero.1 ((ENat.add_le_add_iff_right ENat.one_ne_top).1 h2)
    · have h2 : ¬(i + 1 ≤ r ∧ Even (r - (i + 1))) := by
        rw [Nat.odd_iff] at hi
        rw [Nat.even_iff] at h1 he ⊢
        omega
      rw [ite_eq_right h2, Nat.cast_zero] at h
      exact nonpos_iff_eq_zero.1 (le_self_add.trans h)

end Counting

section Circle

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] [MulAction Circle Y]
  [ContinuousSMul Circle Y]

/-- **The orbit space of a circle action with fixed points on a rational cohomology sphere**
(Bredon, *Introduction to Compact Transformation Groups*, for the remark after Theorem III.10.12,
p. 165): let the circle act continuously with finitely many isotropy groups on a paracompact
Hausdorff space `Y` with finitistic orbit space `Y*`, let `Y` be a rational Čech cohomology
`r`-sphere and `Y^T` a rational Čech cohomology `r₀`-sphere. Then `r₀ ≤ r`, `r − r₀` is even, and
`rk Ȟⁱ(Y*, Y^T; ℚ)` is `1` for `i = r₀ + 1, r₀ + 3, …, r − 1` and `0` otherwise. -/
theorem rankENat_orbit_fixed_of_sphere (hfin : (range fun y : Y => stabilizer Circle y).Finite)
    (hB : Finitistic (orbitRel.Quotient Circle Y)) {r r₀ : ℕ} (hY : IsRatCohomologySphere Y r)
    (hF : IsRatCohomologySphere (fixedPoints Circle Y) r₀) :
    r₀ ≤ r ∧ Even (r - r₀) ∧ ∀ i, rankENat ℚ (cohomology PUnit.{1} (orbitRel.Quotient Circle Y)
      (orbitMk Circle Y '' fixedPoints Circle Y) (Smith.fieldCoeff.{0, u} ℚ) i) =
        ((if Odd (i - r₀) ∧ i < r then 1 else 0 : ℕ) : ℕ∞) := by
  have hdim : r₀ ≤ r ∧ Even (r - r₀) := by
    rcases circle_fixed_isRatCohomologySphere hB hfin hY with ⟨he, -⟩ | ⟨s, hs, hS, hev⟩
    · exact absurd he (not_isEmpty_iff.2 (nonempty_of_isRatCohomologySphere hF))
    · rw [hF.eq hS]
      exact ⟨hs, hev⟩
  obtain ⟨h₀, hev⟩ := hdim
  refine ⟨h₀, hev, ?_⟩
  have := t2Space_orbitRel_quotient (G := Circle) (X := Y)
  have := paracompactSpace_orbitRel_quotient (G := Circle) (X := Y)
  set M := Smith.fieldCoeff.{0, u} ℚ
  have hA : ∀ g : Circle, g • (∅ : Set Y) ⊆ ∅ := smul_empty_subset
  have hS : (orbitMk Circle Y '' (∅ : Set Y) ∪ orbitMk Circle Y '' fixedPoints Circle Y) =
      orbitMk Circle Y '' fixedPoints Circle Y := by
    rw [image_empty, empty_union]
  obtain ⟨N, hN, hH⟩ := exists_stabilizer_le_circleRoots hfin
  have : NeZero N := ⟨hN.ne'⟩
  set ψ := rationalThomIso M N hH hB
  have hYr : ∀ j, pairRank M (A := (∅ : Set Y)) j =
      (((if j = 0 then 1 else 0) + (if j = r then 1 else 0) : ℕ) : ℕ∞) := hY
  have hFr : ∀ j, fixedRank M (A := (∅ : Set Y)) j =
      (((if j = 0 then 1 else 0) + (if j = r₀ then 1 else 0) : ℕ) : ℕ∞) := fun j => by
    rw [← hF j, fixedRank, preimage_empty]
  have hY0 : ∀ j, 1 ≤ j → j ≠ r → Subsingleton (cohomology PUnit.{1} Y ∅ M j) := fun j h1 h2 =>
    Smith.subsingleton_of_rankENat_eq_zero (k := ℚ) ((hYr j).trans (by
      rw [ite_eq_right (by omega), ite_eq_right h2]; rfl))
  have hF0 : ∀ j, 1 ≤ j → j ≠ r₀ → Subsingleton (cohomology PUnit.{1} (fixedPoints Circle Y)
      (Subtype.val ⁻¹' (∅ : Set Y)) M j) := fun j h1 h2 =>
    Smith.subsingleton_of_rankENat_eq_zero (k := ℚ) ((hFr j).trans (by
      rw [ite_eq_right (by omega), ite_eq_right h2]; rfl))
  have hle : ∀ i, orbitUnionRank M (A := (∅ : Set Y)) i +
      ((if i + 1 ≤ r₀ ∧ Even (r₀ - (i + 1)) then 1 else 0 : ℕ) : ℕ∞) ≤
        ((if i + 1 ≤ r ∧ Even (r - (i + 1)) then 1 else 0 : ℕ) : ℕ∞) := fun i => by
    have h := shiftRank_add_tsum_fixed_le_of_finite hB hfin hA isClosed_empty M (i + 1)
    rw [shiftRank_succ] at h
    have e : ∀ c j : ℕ, (((if i + 1 + 2 * j = 0 then 1 else 0) +
        (if i + 1 + 2 * j = c then 1 else 0) : ℕ) : ℕ∞) =
          ((if i + 1 + 2 * j = c then 1 else 0 : ℕ) : ℕ∞) := fun c j => by
      rw [ite_eq_right (by omega), zero_add]
    rwa [tsum_congr fun j => (hFr (i + 1 + 2 * j)).trans (e r₀ j),
      tsum_congr fun j => (hYr (i + 1 + 2 * j)).trans (e r j), tsum_ite_add_two_mul_eq,
      tsum_ite_add_two_mul_eq] at h
  have hzero : ∀ i, r ≤ i → Subsingleton (cohomology PUnit.{1} (orbitRel.Quotient Circle Y)
      (orbitMk Circle Y '' (∅ : Set Y) ∪ orbitMk Circle Y '' fixedPoints Circle Y) M i) :=
    fun i hi => by
      have h := hle i
      rw [ite_eq_right (c := i + 1 ≤ r ∧ _) (by omega), Nat.cast_zero] at h
      exact Smith.subsingleton_of_rankENat_eq_zero (k := ℚ)
        (nonpos_iff_eq_zero.1 (le_self_add.trans h))
  have key := eq_ite_of_shiftRank_le h₀ hev hle (fun hr => ?_) (fun i hi hir => ?_)
  · intro i
    rw [← key i, orbitUnionRank, hS]
  · -- `Ȟʳ(Y) → Ȟʳ⁻¹(Y*, Y^T) ⊕ Ȟʳ(Y^T)` is injective, and `Ȟʳ(Y^T) = 0`
    obtain ⟨i, rfl⟩ : ∃ i, r = i + 1 := ⟨r - 1, by omega⟩
    have := hzero (i + 1) le_rfl
    have := hF0 (i + 1) (by omega) (by omega)
    have h := rankENat_le_of_exact (exact_smithGysin₁ M hA isClosed_empty ψ i)
    rw [rankENat_eq_zero (A := cohomology PUnit.{1} (orbitRel.Quotient Circle Y)
      (orbitMk Circle Y '' (∅ : Set Y) ∪ orbitMk Circle Y '' fixedPoints Circle Y) M (i + 1)),
      zero_add, rankENat_prod, rankENat_eq_zero (A := cohomology PUnit.{1}
      (fixedPoints Circle Y) (Subtype.val ⁻¹' (∅ : Set Y)) M (i + 1)), add_zero] at h
    refine le_trans (le_of_eq ?_) h
    rw [hY (i + 1), ite_eq_right (by omega), ite_eq_left rfl]
    rfl
  · -- `Ȟⁱ(Y*, Y^T) ⊕ Ȟⁱ⁺¹(Y^T) → Ȟⁱ⁺²(Y*, Y^T)` is onto, and `Ȟⁱ⁺¹(Y^T) = 0`
    have := hF0 (i + 1) (by omega) (by omega)
    have := hY0 (i + 2) (by omega) (by omega)
    have h := rankENat_le_of_exact (exact_smithGysin₃ M hA isClosed_empty ψ i)
    rwa [rankENat_eq_zero (A := cohomology PUnit.{1} Y ∅ M (i + 2)), add_zero, rankENat_prod,
      rankENat_eq_zero (A := cohomology PUnit.{1} (fixedPoints Circle Y)
        (Subtype.val ⁻¹' (∅ : Set Y)) M (i + 1)), add_zero] at h

end Circle

section Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] {Y : Type u} [TopologicalSpace Y] [T2Space Y]
  [ParacompactSpace Y] [MulAction G Y] [ContinuousSMul G Y]

/-- **The orbit space of a circle subgroup with fixed points acting on a rational cohomology
sphere** (Bredon, *Introduction to Compact Transformation Groups*, for the remark after Theorem
III.10.12, p. 165): let `G` act continuously with finitely many isotropy groups on a paracompact
Hausdorff space `Y`, let `S` be the image of a continuous homomorphism `φ : Circle → G`, and let
`Y/S` be finitistic. If `Y` is a rational Čech cohomology `r`-sphere and `Y^S` a rational Čech
cohomology `r₀`-sphere, then `r₀ ≤ r`, `r − r₀` is even, and `rk Ȟⁱ(Y/S, Y^S; ℚ)` is `1` for
`i = r₀ + 1, r₀ + 3, …, r − 1` and `0` otherwise. -/
theorem rankENat_orbit_fixed_of_sphere_range (φ : Circle →* G) (hφ : Continuous φ)
    (hfin : (range fun y : Y => stabilizer G y).Finite)
    (hB : Finitistic (orbitRel.Quotient φ.range Y)) {r r₀ : ℕ} (hY : IsRatCohomologySphere Y r)
    (hF : IsRatCohomologySphere (fixedPoints φ.range Y) r₀) :
    r₀ ≤ r ∧ Even (r - r₀) ∧ ∀ i, rankENat ℚ (cohomology PUnit.{1} (orbitRel.Quotient φ.range Y)
      (orbitMk φ.range Y '' fixedPoints φ.range Y) (Smith.fieldCoeff.{0, u} ℚ) i) =
        ((if Odd (i - r₀) ∧ i < r then 1 else 0 : ℕ) : ℕ∞) := by
  let : MulAction Circle Y := MulAction.compHom Y φ
  have : ContinuousSMul Circle Y :=
    ⟨(continuous_smul : Continuous fun p : G × Y => p.1 • p.2).comp
      ((hφ.comp continuous_fst).prodMk continuous_snd)⟩
  have hfin' : (range fun y : Y => stabilizer Circle y).Finite := by
    refine (hfin.image (Subgroup.comap φ)).subset ?_
    rintro _ ⟨y, rfl⟩
    exact ⟨stabilizer G y, ⟨y, rfl⟩, Subgroup.ext fun w => Iff.rfl⟩
  have hrel : ∀ x y : Y, orbitRel Circle Y x y ↔ orbitRel φ.range Y x y := fun x y => by
    rw [orbitRel_apply, orbitRel_apply, mem_orbit_iff, mem_orbit_iff]
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨⟨φ w, MonoidHom.mem_range.2 ⟨w, rfl⟩⟩, hw⟩
    · rintro ⟨⟨s, hs⟩, hsy⟩
      obtain ⟨w, rfl⟩ := MonoidHom.mem_range.1 hs
      exact ⟨w, hsy⟩
  let e : orbitRel.Quotient Circle Y ≃ₜ orbitRel.Quotient φ.range Y :=
    { toEquiv := Quotient.congr (Equiv.refl Y) hrel
      continuous_toFun := continuous_coinduced_dom.2 continuous_quotient_mk'
      continuous_invFun := continuous_coinduced_dom.2 continuous_quotient_mk' }
  have he : ∀ y, e (orbitMk Circle Y y) = orbitMk φ.range Y y := fun _ => rfl
  have hfix : fixedPoints Circle Y = fixedPoints φ.range Y := by
    ext y
    constructor
    · rintro hy ⟨s, hs⟩
      obtain ⟨w, rfl⟩ := MonoidHom.mem_range.1 hs
      exact hy w
    · exact fun hy w => hy ⟨φ w, MonoidHom.mem_range.2 ⟨w, rfl⟩⟩
  have hpre : e ⁻¹' (orbitMk φ.range Y '' fixedPoints φ.range Y) =
      orbitMk Circle Y '' fixedPoints Circle Y := by
    rw [← hfix]
    ext ξ
    constructor
    · rintro ⟨y, hy, hξ⟩
      exact ⟨y, hy, e.injective ((he y).trans hξ)⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, (he y).symm⟩
  obtain ⟨h₀, hev, hrk⟩ := rankENat_orbit_fixed_of_sphere hfin' (hB.of_homeomorph e.symm) hY
    (hF.of_homeomorph (Homeomorph.setCongr hfix.symm))
  refine ⟨h₀, hev, fun i => ?_⟩
  rw [← hrk i]
  exact rankENat_congr (cohomologyIsoOfHomeomorph .rel (Smith.fieldCoeff.{0, u} ℚ) i e
    hpre).toLinearEquiv

end Subgroup

end TopComb.Cech
