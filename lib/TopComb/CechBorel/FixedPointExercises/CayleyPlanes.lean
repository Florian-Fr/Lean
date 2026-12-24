module

public import TopComb.CechBorel.FixedPointExercises.PowerEquation
public import TopComb.CechBorel.ProjectivePGroup

/-!
# Fixed sets on cohomology Cayley planes

* Let `G` have order `3` and act on the finitistic space `X ∼₃ P²(8)`, a space with the cohomology
  ring over `ℤ₃` of the Cayley projective plane. If the fixed set `F` is not connected, then it has
  the cohomology over `ℤ₃` of three points or of the disjoint union of a point and `S⁶`
  (`CechBorel.fixedPoints_cayleyPlane_three`; Bredon, *Introduction to Compact Transformation
  Groups*, Exercise VII.10, p. 429).
* Let `G` have order `5` and act on the finitistic space `X ∼₅ P²(8)` such that the reduced power
  `P¹ : Ȟ⁸(X; ℤ₅) → Ȟ¹⁶(X; ℤ₅)` is not zero. Then `F` has at most two components
  (`CechBorel.card_components_cayleyPlane_five`; Bredon, Exercise VII.1, p. 428).
-/

@[expose] public section

noncomputable section

open CategoryTheory DirectSum Finset Polynomial TopComb.Smith

universe u

namespace TopComb.CechBorel

section Types

variable {p : ℕ} [Fact p.Prime] {Y : Type u} [TopologicalSpace Y]

/-- **The ranks of the cohomology of a space `Y ∼_p Pʰ(m)`**, `m ≥ 1`: they are one in the degrees
`0, m, …, h m` and zero in the other degrees. -/
theorem rankENat_of_projective {h m : ℕ} (hm : 1 ≤ m)
    (hY : Cech.IsCohomologyProjectiveSpace (ZMod p) Y h m) (i : ℕ)
    [Decidable (∃ j ≤ h, i = j * m)] :
    rankENat (ZMod p) (Cech.CohomologyGroup (ZMod p) Y i) =
      ((if ∃ j ≤ h, i = j * m then 1 else 0 : ℕ) : ℕ∞) := by
  obtain ⟨b, hb⟩ := hY
  split_ifs with hi
  · obtain ⟨j, hj, rfl⟩ := hi
    have h1 := generator_pow_ne_zero hb hj
    rw [DirectSum.ofPow] at h1
    have h3 : Module.finrank (ZMod p) (Cech.CohomologyGroup (ZMod p) Y (j * m)) = 1 :=
      finrank_eq_one _ (fun h0 => h1 ((congrArg _ h0).trans (map_zero _)))
        fun w => exists_smul_eq_of_generator hm hb rfl
          (fun h0 => h1 ((congrArg _ h0).trans (map_zero _))) w
    have : FiniteDimensional (ZMod p) (Cech.CohomologyGroup (ZMod p) Y (j * m)) :=
      Module.finite_of_finrank_eq_succ h3
    rw [rankENat_eq_finrank, h3]
  · push Not at hi
    have := subsingleton_of_bijective_powers hb.bijective hi
    exact rankENat_eq_zero.trans Nat.cast_zero.symm

/-- A space of type `P⁰` has the cohomology of a point. -/
theorem isModCohomologyDisk_of_projective {m : ℕ}
    (hY : Cech.IsCohomologyProjectiveSpace (ZMod p) Y 0 m) : Cech.IsModCohomologyDisk p Y ∅ 0 := by
  classical
  intro i
  refine (rankENat_of_projective le_rfl (hY.zero_degree 1) i).trans (congrArg Nat.cast ?_)
  exact if_congr ⟨fun ⟨j, hj, h⟩ => by omega, fun h => ⟨0, le_rfl, by omega⟩⟩ rfl rfl

/-- A space of type `P¹(m)`, `m ≥ 1`, has the cohomology of the sphere `Sᵐ`. -/
theorem isModCohomologySphere_of_projective {m : ℕ} (hm : 1 ≤ m)
    (hY : Cech.IsCohomologyProjectiveSpace (ZMod p) Y 1 m) : Cech.IsModCohomologySphere p Y m := by
  classical
  intro i
  refine (rankENat_of_projective hm hY i).trans (congrArg Nat.cast ?_)
  by_cases h0 : i = 0
  · subst h0
    rw [ite_eq_left ⟨0, by omega, (zero_mul m).symm⟩, ite_eq_left rfl, ite_eq_right (by omega)]
  by_cases h1 : i = m
  · subst h1
    rw [ite_eq_left ⟨1, le_rfl, (one_mul i).symm⟩, ite_eq_left rfl, ite_eq_right h0]
  · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right]
    rintro ⟨j, hj, hij⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with rfl | rfl
    · exact h0 (by rw [hij, zero_mul])
    · exact h1 (by rw [hij, one_mul])

end Types

section Planes

variable {G : Type} [Group G] {X : Type u} [TopologicalSpace X] [T2Space X]
  [ParacompactSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- **Groups of order three on cohomology Cayley planes** (Bredon, *Introduction to Compact
Transformation Groups*, Exercise VII.10, p. 429): let `G` have order `3` and act on the finitistic
space `X ∼₃ P²(8)`. If the fixed set `F` is not connected, then either `F` has three components, all
acyclic over `ℤ₃`, or `F` is the disjoint union of an open and closed set with the cohomology of
`S⁶` over `ℤ₃` and of a set that is acyclic over `ℤ₃`. -/
theorem fixedPoints_cayleyPlane_three (hG : Nat.card G = 3) (hX : Cech.Finitistic X)
    (hP : Cech.IsCohomologyProjectiveSpace (ZMod 3) X 2 8)
    (hF : ¬ PreconnectedSpace (MulAction.fixedPoints G X)) :
    (Nat.card (ConnectedComponents (MulAction.fixedPoints G X)) = 3 ∧
      ∀ C : ConnectedComponents (MulAction.fixedPoints G X), IsClopen (Cech.componentSet C) ∧
        Cech.IsModCohomologyDisk 3 (Cech.componentSet C) ∅ 0) ∨
    ∃ D : Set (MulAction.fixedPoints G X), IsClopen D ∧ Cech.IsModCohomologyDisk 3 ↥Dᶜ ∅ 0 ∧
      Cech.IsModCohomologySphere 3 D 6 := by
  classical
  have hne : (MulAction.fixedPoints G X).Nonempty := by
    by_contra h0
    have : IsEmpty (MulAction.fixedPoints G X) :=
      Set.isEmpty_coe_sort.2 (Set.not_nonempty_iff_eq_empty.1 h0)
    exact hF ⟨Set.subsingleton_of_subsingleton.isPreconnected⟩
  obtain ⟨a, f, v, h', n', -, -, hf, -, hfin, hcl, hv, hfv, hC, hsum, hd⟩ :=
    exists_component_equations (p := 3) (by decide) hG hX (by omega) (by decide) hP hne
  have := Fintype.ofFinite (ConnectedComponents (MulAction.fixedPoints G X))
  replace hsum : ∑ C, (h' C + 1) = 3 := (finsum_eq_sum_of_fintype _).symm.trans hsum
  have hnt : Nontrivial (ConnectedComponents (MulAction.fixedPoints G X)) := by
    by_contra h0
    rw [not_nontrivial_iff_subsingleton] at h0
    refine hF (preconnectedSpace_iff_connectedComponent.2 fun x =>
      Set.eq_univ_of_forall fun y => ?_)
    exact ConnectedComponents.coe_eq_coe'.1 (h0.elim _ _)
  have hlin := eval_quadratic (f := f) (natDegree_le_iff_coeff_eq_zero.2 fun j hj =>
    hf j (by omega))
  have hf2 : f.coeff 2 = 0 := hf 2 (by omega)
  have hf1 : f.coeff 1 = 1 := by
    obtain ⟨C, D, hCD⟩ := hnt
    have h1 := (hlin (v C)).1.symm.trans (hfv C)
    have h2 := (hlin (v D)).1.symm.trans (hfv D)
    rw [hf2, zero_mul, add_zero, show ((8 / 2 : ℕ) : ZMod 3) = 1 by decide, one_mul] at h1 h2
    have h3 : (f.coeff 1 - 1) * (v C - v D) = 0 := by linear_combination h1 - h2
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right
      (sub_ne_zero.2 fun h => hCD (hv h)))
  have h6 : ∀ C, 1 ≤ h' C → n' C = 6 := by
    intro C h1
    obtain ⟨h2, h3, h4, h5⟩ := hd C h1
    rw [(hlin (v C)).2, hf1, hf2, zero_mul, add_zero] at h5
    generalize n' C = m at h2 h3 h4 h5
    interval_cases m <;> revert h4 h5 <;> decide
  by_cases h0 : ∀ C, h' C = 0
  · refine Or.inl ⟨?_, fun C => ⟨hcl C, isModCohomologyDisk_of_projective (h0 C ▸ hC C)⟩⟩
    simpa [h0] using hsum
  · push Not at h0
    obtain ⟨C, hC0⟩ := h0
    have hle : ∀ D, D ≠ C → (h' D + 1) + (h' C + 1) ≤ 3 := fun D hD => by
      rw [← hsum, ← sum_pair (f := fun C => h' C + 1) hD]
      exact sum_le_sum_of_subset (subset_univ _)
    obtain ⟨D, hD⟩ := exists_ne C
    have hC1 : h' C = 1 := by have := hle D hD; omega
    have hD0 : h' D = 0 := by have := hle D hD; omega
    have huniv : ∀ E, E ≠ C → E = D := by
      intro E hE
      by_contra hED
      have h3 : ∑ B ∈ {E, D, C}, (h' B + 1) ≤ 3 := by
        rw [← hsum]
        exact sum_le_sum_of_subset (subset_univ _)
      rw [sum_insert (by simp [hE, hED]), sum_pair hD] at h3
      omega
    have hcompl : (Cech.componentSet C)ᶜ = Cech.componentSet D := by
      ext x
      exact ⟨fun h => huniv _ h, fun h h' => hD (h.symm.trans h')⟩
    refine Or.inr ⟨Cech.componentSet C, hcl C, ?_, ?_⟩
    · rw [hcompl]
      exact isModCohomologyDisk_of_projective (hD0 ▸ hC D)
    · have h7 := hC C
      rw [hC1, h6 C hC1.ge] at h7
      exact isModCohomologySphere_of_projective (by omega) h7

/-- The number `5` is a prime number. -/
theorem fact_prime_five : Fact (Nat.Prime 5) := ⟨by decide⟩

attribute [local instance] fact_prime_five in
/-- **Groups of order five on cohomology Cayley planes** (Bredon, *Introduction to Compact
Transformation Groups*, Exercise VII.1, p. 428): let `G` have order `5` and act on the finitistic
space `X ∼₅ P²(8)` such that the reduced power `P¹ : Ȟ⁸(X; ℤ₅) → Ȟ¹⁶(X; ℤ₅)` is not zero. Then the
fixed set has at most two components. -/
theorem card_components_cayleyPlane_five (hG : Nat.card G = 5) (hX : Cech.Finitistic X)
    (hP : Cech.IsCohomologyProjectiveSpace (ZMod 5) X 2 8)
    (hS : ∃ x : Cech.CohomologyGroup (ZMod 5) X 8,
      Cech.ringPower 1 (DirectSum.of (Cech.CohomologyGroup (ZMod 5) X) 8 x) ≠ 0) :
    Finite (ConnectedComponents (MulAction.fixedPoints G X)) ∧
      Nat.card (ConnectedComponents (MulAction.fixedPoints G X)) ≤ 2 := by
  classical
  rcases Set.eq_empty_or_nonempty (MulAction.fixedPoints G X) with hF | hF
  · exact finite_components_of_eq_empty hF _
  obtain ⟨a, f, v, h', n', ha, hf, -, hPa, hfin, -, hv, hfv, -, -, -⟩ :=
    exists_component_equations (p := 5) (by decide) hG hX (by omega) (by decide) hP hF
  have hf2 : f.coeff 2 ≠ 0 := by
    intro h0
    obtain ⟨x, hx⟩ := hS
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact generator_pow_ne_zero ha (j := 1) (by omega) (by rw [map_zero, pow_one])
    obtain ⟨c, rfl⟩ := exists_smul_eq_of_generator (by omega) ha (one_mul 8) ha0 x
    refine hx ?_
    have h1 : DirectSum.of (Cech.CohomologyGroup (ZMod 5) X) 8 (c • a) =
        c • DirectSum.of (Cech.CohomologyGroup (ZMod 5) X) 8 a :=
      (DirectSum.lof (ZMod 5) ℕ _ 8).map_smul _ _
    rw [h1, map_smul, hPa 2 (by omega), h0, zero_smul, smul_zero]
  refine ⟨hfin, ?_⟩
  have := Fintype.ofFinite (ConnectedComponents (MulAction.fixedPoints G X))
  rw [Nat.card_eq_fintype_card, ← card_univ, ← card_image_of_injective _ hv]
  let g : (ZMod 5)[X] := f - C 4 * Polynomial.X
  have hg2 : g.coeff 2 ≠ 0 := by
    simpa [g, coeff_X] using hf2
  have hg : g.natDegree ≤ 2 := natDegree_le_iff_coeff_eq_zero.2 fun j hj => by
    simp [g, coeff_X, hf j (by omega), show 1 ≠ j by omega]
  by_contra hlt
  refine hg2 ?_
  rw [eq_zero_of_natDegree_lt_card_of_eval_eq_zero' g (univ.image v) (fun w hw => ?_) (by omega),
    coeff_zero]
  obtain ⟨C, -, rfl⟩ := mem_image.1 hw
  rw [eval_sub, eval_mul, eval_C, eval_X, hfv]
  exact sub_self _

end Planes

end TopComb.CechBorel
