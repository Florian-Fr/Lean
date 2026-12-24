module

public import TopComb.TransformationGroups.SigmaHomology.TorusMap

/-!
# The integral homology of spheres and of products of two spheres

Integral singular homology `H_q(X; ℤ)` (`TopComb.IntegralHomology`) of the unit sphere `S^{n-1}` of
`ℝⁿ` and of `S^{n-1} × S^{n-1}`, `n ≥ 2`:

* `TopComb.UnitSph.nonempty_addEquiv_int`, `TopComb.UnitSph.subsingleton_homology`:
  `H_{n-1}(S^{n-1}) = ℤ`, and `H_q(S^{n-1}) = 0` for `q ≠ 0, n - 1`.
* `TopComb.SigmaTorus.nonempty_addEquiv_int`, `TopComb.SigmaTorus.subsingleton_homology`:
  `H_{2n-2}(S^{n-1} × S^{n-1}) = ℤ`, and `H_q(S^{n-1} × S^{n-1}) = 0` for `q ≠ 0, n - 1, 2n - 2`, by
  the Künneth theorem.
-/

@[expose] public section

noncomputable section

open Set Metric CategoryTheory MonoidalCategory TopologicalSpace Module TauCeti

namespace TopComb

open IntegralHomology

variable {n : ℕ}

/-! ### Spheres -/

theorem UnitSph.pathConnectedSpace (hn : 2 ≤ n) : PathConnectedSpace (UnitSph n) :=
  ((isConnBelow_one_iff _).1 ((UnitSph.isConnBelow (n := n) (by omega)).mono (by omega))).2

/-- The modules `H_q(S^{n-1}; ℤ)`, `n ≥ 2`: `ℤ` for `q = 0` and `q = n - 1`, and 0 otherwise. -/
theorem UnitSph.nonempty_linearEquiv_int (hn : 2 ≤ n) {q : ℕ} (hq : q = 0 ∨ q = n - 1) :
    Nonempty ((singH q).obj (TopCat.of (UnitSph n)) ≃ₗ[ℤ] ℤ) := by
  have : PathConnectedSpace (UnitSph n) := UnitSph.pathConnectedSpace hn
  rcases q with _ | m
  · obtain ⟨x₀⟩ : Nonempty (UnitSph n) := inferInstance
    have h : IsIso (singularHomology₀Section (ModuleCat.of ℤ ℤ) (X := TopCat.of (UnitSph n)) x₀) :=
      ⟨(TopCat.of (UnitSph n)).singularHomology₀ε _,
        singularHomology₀Section_singularHomology₀ε _ (X := TopCat.of (UnitSph n)) x₀,
        singularHomology₀ε_singularHomology₀Section _ (X := TopCat.of (UnitSph n)) x₀⟩
    exact ⟨(asIso (singularHomology₀Section (ModuleCat.of ℤ ℤ)
      (X := TopCat.of (UnitSph n)) x₀)).toLinearEquiv.symm⟩
  · obtain rfl : n = m + 2 := by omega
    exact ⟨((reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) m).app
      (TopCat.of (UnitSph (m + 2)))).symm.toLinearEquiv.trans
        (reducedSingularHomologySphereIso (ModuleCat.of ℤ ℤ)
          (EuclideanSpace.basisFun (Fin (m + 2)) ℝ)).toLinearEquiv⟩

theorem UnitSph.isZero_singH (hn : 2 ≤ n) {q : ℕ} (h₀ : q ≠ 0) (h₁ : q ≠ n - 1) :
    Limits.IsZero ((singH q).obj (TopCat.of (UnitSph n))) := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  exact (isZero_reducedSingularHomologyFunctor_sphere_of_ne (ModuleCat.of ℤ ℤ)
    (E := EuclideanSpace ℝ (Fin n)) (n := n - 1) (by rw [finrank_euclideanSpace_fin]; omega)
    h₁).of_iso ((reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) m).app
      (TopCat.of (UnitSph n))).symm

/-- **`H_{n-1}(S^{n-1}; ℤ) = ℤ`**, `n ≥ 2`. -/
theorem UnitSph.nonempty_addEquiv_int (hn : 2 ≤ n) :
    Nonempty (IntegralHomology (n - 1) (UnitSph n) ≃+ ℤ) := by
  obtain ⟨e⟩ := UnitSph.nonempty_linearEquiv_int hn (.inr rfl)
  exact ⟨e.toAddEquiv⟩

/-- **`H_q(S^{n-1}; ℤ) = 0`** for `q ≠ 0, n - 1`, `n ≥ 2`. -/
theorem UnitSph.subsingleton_homology (hn : 2 ≤ n) {q : ℕ} (h₀ : q ≠ 0) (h₁ : q ≠ n - 1) :
    Subsingleton (IntegralHomology q (UnitSph n)) :=
  ModuleCat.subsingleton_of_isZero (UnitSph.isZero_singH hn h₀ h₁)

/-- The homology of `S^{n-1}` is free of finite rank, `n ≥ 2`, and the rank. -/
theorem UnitSph.free_finite (hn : 2 ≤ n) (q : ℕ) :
    Module.Free ℤ ((singH q).obj (TopCat.of (UnitSph n))) ∧
      Module.Finite ℤ ((singH q).obj (TopCat.of (UnitSph n))) ∧
      finrank ℤ ((singH q).obj (TopCat.of (UnitSph n))) = if q = 0 ∨ q = n - 1 then 1 else 0 := by
  by_cases h : q = 0 ∨ q = n - 1
  · obtain ⟨e⟩ := UnitSph.nonempty_linearEquiv_int hn h
    exact ⟨.of_equiv e.symm, .equiv e.symm, by rw [ite_eq_left h, e.finrank_eq, finrank_self]⟩
  · have := ModuleCat.subsingleton_of_isZero (UnitSph.isZero_singH hn (fun h' => h (.inl h'))
      (fun h' => h (.inr h')))
    exact ⟨inferInstance, inferInstance, by rw [ite_eq_right h, finrank_zero_of_subsingleton]⟩

/-! ### The product of two spheres -/

/-- The Künneth theorem for `S^{n-1} × S^{n-1}`: the homology is free of finite rank, and the
rank. -/
theorem UnitSph.free_finite_prod (hn : 2 ≤ n) (q : ℕ) :
    Module.Free ℤ ((singH q).obj (TopCat.of (UnitSph n × UnitSph n))) ∧
      Module.Finite ℤ ((singH q).obj (TopCat.of (UnitSph n × UnitSph n))) ∧
      finrank ℤ ((singH q).obj (TopCat.of (UnitSph n × UnitSph n))) =
        ∑ x ∈ Finset.antidiagonal q, (if x.1 = 0 ∨ x.1 = n - 1 then 1 else 0) *
          (if x.2 = 0 ∨ x.2 = n - 1 then 1 else 0) := by
  let R : ModuleCat.{0} ℤ := 𝟙_ (ModuleCat ℤ)
  have : Module.Projective ℤ R := inferInstanceAs (Module.Projective ℤ ℤ)
  have (p : ℕ) : Module.Free ℤ (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ)
      p).obj R).obj (TopCat.of (UnitSph n))) := (UnitSph.free_finite hn p).1
  have (p : ℕ) : Module.Finite ℤ (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ)
      p).obj R).obj (TopCat.of (UnitSph n))) := (UnitSph.free_finite hn p).2.1
  let e := (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).mapIso
    (λ_ R)).app (TopCat.of (UnitSph n) ⊗ TopCat.of (UnitSph n))).toLinearEquiv
  refine ⟨.of_equiv e, .equiv e, e.finrank_eq.symm.trans ?_⟩
  rw [TopCat.finrank_singularHomology_tensor]
  exact Finset.sum_congr rfl fun x _ => congrArg₂ _ (UnitSph.free_finite hn x.1).2.2
    (UnitSph.free_finite hn x.2).2.2

/-- The homology of `S^{n-1} × S^{n-1}` and of the product of two spheres agree. -/
def SigmaTorus.homologyEquivProd (n q : ℕ) :
    IntegralHomology q (SigmaTorus n) ≃+ IntegralHomology q (UnitSph n × UnitSph n) :=
  equivOfHomotopyEquiv q (prodHomeomorph n).toHomotopyEquiv

/-- **`H_{2n-2}(S^{n-1} × S^{n-1}; ℤ) = ℤ`**, `n ≥ 2`. -/
theorem SigmaTorus.nonempty_addEquiv_int (hn : 2 ≤ n) :
    Nonempty (IntegralHomology (2 * n - 2) (SigmaTorus n) ≃+ ℤ) := by
  obtain ⟨h₁, h₂, h₃⟩ := UnitSph.free_finite_prod hn (2 * n - 2)
  obtain ⟨e⟩ := nonempty_addEquiv_int_of_finrank (h₃.trans (by
    rw [Finset.sum_eq_single (n - 1, n - 1)]
    · simp
    · rintro ⟨i, j⟩ hij hne
      have : i + j = 2 * n - 2 := Finset.mem_antidiagonal.1 hij
      have h' : ¬(i = n - 1 ∧ j = n - 1) := fun h => hne (Prod.ext h.1 h.2)
      split_ifs <;> first | rfl | omega
    · intro h
      exact absurd (Finset.mem_antidiagonal.2 (by dsimp only; omega)) h))
  exact ⟨(homologyEquivProd n _).trans e⟩

/-- **`H_q(S^{n-1} × S^{n-1}; ℤ) = 0`** for `q ≠ 0, n - 1, 2n - 2`, `n ≥ 2`. -/
theorem SigmaTorus.subsingleton_homology (hn : 2 ≤ n) {q : ℕ} (h₀ : q ≠ 0) (h₁ : q ≠ n - 1)
    (h₂ : q ≠ 2 * n - 2) : Subsingleton (IntegralHomology q (SigmaTorus n)) := by
  obtain ⟨h₃, h₄, h₅⟩ := UnitSph.free_finite_prod hn q
  have h : finrank ℤ ((singH q).obj (TopCat.of (UnitSph n × UnitSph n))) = 0 := h₅.trans (by
    refine Finset.sum_eq_zero fun x hx => ?_
    have : x.1 + x.2 = q := Finset.mem_antidiagonal.1 hx
    split_ifs <;> first | rfl | omega)
  have h₆ : Subsingleton ((singH q).obj (TopCat.of (UnitSph n × UnitSph n))) :=
    finrank_zero_iff.1 h
  have : Subsingleton (IntegralHomology q (UnitSph n × UnitSph n)) := h₆
  exact (homologyEquivProd n q).toEquiv.subsingleton

/-- `S^{n-1} × S^{n-1}` is path connected, `n ≥ 2`. -/
theorem SigmaTorus.pathConnectedSpace (hn : 2 ≤ n) : PathConnectedSpace (SigmaTorus n) := by
  have : PathConnectedSpace (UnitSph n) := UnitSph.pathConnectedSpace hn
  exact (prodHomeomorph n).symm.surjective.pathConnectedSpace (prodHomeomorph n).symm.continuous

end TopComb
