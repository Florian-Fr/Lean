module

public import TopComb.Cech.FloydCircle
public import TopComb.Cech.ToralIteration
public import TopComb.Cech.ToralSpheres

/-!
# Corollaries III.10.10, III.10.11 and III.10.14 for the torus

Bredon, *Introduction to Compact Transformation Groups*, Corollaries III.10.10 and III.10.11
(p. 164) and Corollary III.10.14 (p. 166). The torus `Tᵏ = Fin k → Circle` acts continuously with
finitely many orbit types on a paracompact Hausdorff `Tᵏ`-finitistic space `X`
(`TopComb.Cech.TorusFinitistic`). The fixed set `X^{Tᵏ}` is reached by fixing the coordinate
circles one at a time (`TopComb.Cech.torus_fixed_induction_of_torusFinitistic`), and each step is
the case of the circle (`Cech/FloydCircle.lean`, Theorem III.10.13).

* `TopComb.Cech.torus_fixed_isRatCohomologySphere`,
  `TopComb.Cech.torus_fixed_isRatCohomologyDisk`: Corollary III.10.10, Theorems III.10.2 and
  III.10.3 with rational coefficients.
* `TopComb.Cech.torus_fixed_odd`, `TopComb.Cech.torus_fixed_even`: Corollary III.10.11 for `Tᵏ`.
* `TopComb.Cech.torus_cohomologyFG_fixed_int`: Theorem III.10.13 iterated over the coordinate
  circles.
* `TopComb.Cech.torus_fixed_isIntCohomologySphere_of_torusFinitistic`,
  `TopComb.Cech.torus_fixed_isIntCohomologyDisk_of_torusFinitistic`: Corollary III.10.14,
  Theorems III.10.2 and III.10.3 without the finite type hypothesis.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction CategoryTheory Pointwise

universe u v

namespace TopComb.Cech

section Integral

variable {X : Type u} [TopologicalSpace X]

/-- **The integral cohomology of an integral Čech cohomology sphere is finitely generated.** -/
theorem IsIntCohomologySphere.cohomologyFG {n : ℕ} (h : IsIntCohomologySphere X n) :
    CohomologyFG X ∅ intCoeff.{u} := by
  refine GradedFG.mk (fun i => ?_) (n := n) fun i hi => ?_
  · obtain ⟨e⟩ := h i
    exact Module.Finite.equiv e.symm
  · obtain ⟨e⟩ := h i
    have h0 : ((if i = 0 then 1 else 0) + (if i = n then 1 else 0) : ℕ) = 0 := by
      split_ifs <;> omega
    rw [h0] at e
    exact e.injective.subsingleton

/-- **The integral cohomology of an integral Čech cohomology disk is finitely generated.** -/
theorem IsIntCohomologyDisk.cohomologyFG {A : Set X} {n : ℕ} (h : IsIntCohomologyDisk X A n) :
    CohomologyFG X A intCoeff.{u} := by
  refine GradedFG.mk (fun i => ?_) (n := n) fun i hi => ?_
  · obtain ⟨e⟩ := h i
    exact Module.Finite.equiv e.symm
  · obtain ⟨e⟩ := h i
    have h0 : (if i = n then 1 else 0 : ℕ) = 0 := by
      split_ifs <;> omega
    rw [h0] at e
    exact e.injective.subsingleton

/-- **Finite generation is invariant under homeomorphisms of pairs.** -/
theorem CohomologyFG.of_homeomorph {Y : Type u} [TopologicalSpace Y] {R : Type v} [CommRing R]
    {M : ModuleCat.{max u v} R} (e : X ≃ₜ Y) {A : Set X} {B : Set Y} (hAB : e ⁻¹' B = A)
    (h : CohomologyFG X A M) : CohomologyFG Y B M :=
  GradedFG.of_linearEquiv h fun i => (cohomologyIsoOfHomeomorph .rel M i e hAB).symm.toLinearEquiv

end Integral

variable {k : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
  [MulAction (Fin k → Circle) X] [ContinuousSMul (Fin k → Circle) X]
  (hX : TorusFinitistic k X) (hfin : (range fun x : X => stabilizer (Fin k → Circle) x).Finite)

/-- **`n` is odd if `r ≤ n` is odd and `n − r` is even.** -/
theorem odd_of_odd_of_even_sub {n r : ℕ} (hr : r ≤ n) (hodd : Odd r) (hev : Even (n - r)) :
    Odd n := by
  obtain ⟨a, ha⟩ := hodd
  obtain ⟨b, hb⟩ := hev
  exact ⟨a + b, by omega⟩

/-- **`n − s` is even if `n − r` and `r − s` are, for `s ≤ r ≤ n`.** -/
theorem even_sub_of_even_sub {n r s : ℕ} (hr : r ≤ n) (hs : s ≤ r) (h₁ : Even (n - r))
    (h₂ : Even (r - s)) : Even (n - s) := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  exact ⟨a + b, by omega⟩

include hX hfin in
/-- **Corollary III.10.10, spheres** (Bredon, *Introduction to Compact Transformation Groups*,
Corollary III.10.10, p. 164, with Theorem III.10.2, p. 159): let `G = Tᵏ` act with finitely many
orbit types on a paracompact Hausdorff `Tᵏ`-finitistic space `X` which is a rational Čech
cohomology `n`-sphere. Then either `X^G` is empty and `n` is odd, or `X^G` is a rational Čech
cohomology `r`-sphere for some `r ≤ n` with `n − r` even. -/
theorem torus_fixed_isRatCohomologySphere {n : ℕ} (hS : IsRatCohomologySphere X n) :
    (IsEmpty (fixedPoints (Fin k → Circle) X) ∧ Odd n) ∨
      ∃ r ≤ n, IsRatCohomologySphere (fixedPoints (Fin k → Circle) X) r ∧ Even (n - r) := by
  refine torus_fixed_induction_of_torusFinitistic
    (fun Y _ _ => (IsEmpty Y ∧ Odd n) ∨ ∃ r ≤ n, IsRatCohomologySphere Y r ∧ Even (n - r))
    (fun Y Z _ _ e B h => ?_) (fun Y _ _ _ _ _ _ hB hYfin B _ _ h => ?_) hX hfin
    (A := ∅) isClosed_empty (fun _ => by simp) (Or.inr ⟨n, le_rfl, hS, by simp⟩)
  · rcases h with ⟨he, hn⟩ | ⟨r, hr, hS', hn⟩
    · exact Or.inl ⟨e.symm.toEquiv.isEmpty, hn⟩
    · exact Or.inr ⟨r, hr, hS'.of_homeomorph e, hn⟩
  · rcases h with ⟨he, hn⟩ | ⟨r, hr, hS', hn⟩
    · exact Or.inl ⟨⟨fun y => he.false y.1⟩, hn⟩
    · rcases circle_fixed_isRatCohomologySphere hB hYfin hS' with
        ⟨he, hr'⟩ | ⟨s, hs, hS'', hrs⟩
      · exact Or.inl ⟨he, odd_of_odd_of_even_sub hr hr' hn⟩
      · exact Or.inr ⟨s, hs.trans hr, hS'', even_sub_of_even_sub hr hs hn hrs⟩

include hX hfin in
/-- **Corollary III.10.10, disks** (Bredon, *Introduction to Compact Transformation Groups*,
Corollary III.10.10, p. 164, with Theorem III.10.3, p. 159): let `G = Tᵏ` act with finitely many
orbit types on a paracompact Hausdorff `Tᵏ`-finitistic space `X`, let `A ⊆ X` be closed and
invariant, and let `(X, A)` be a rational Čech cohomology `n`-disk. Then `(X^G, A^G)` is a
rational Čech cohomology `r`-disk for some `r ≤ n` with `n − r` even. -/
theorem torus_fixed_isRatCohomologyDisk {A : Set X} (hAc : IsClosed A)
    (hA : ∀ g : Fin k → Circle, g • A ⊆ A) {n : ℕ} (hD : IsRatCohomologyDisk X A n) :
    ∃ r ≤ n, IsRatCohomologyDisk (fixedPoints (Fin k → Circle) X) (Subtype.val ⁻¹' A) r ∧
      Even (n - r) := by
  refine torus_fixed_induction_of_torusFinitistic
    (fun Y _ B => ∃ r ≤ n, IsRatCohomologyDisk Y B r ∧ Even (n - r))
    (fun Y Z _ _ e B h => ?_) (fun Y _ _ _ _ _ _ hB hYfin B hBc hB' h => ?_) hX hfin
    hAc hA ⟨n, le_rfl, hD, by simp⟩
  · obtain ⟨r, hr, hD', hn⟩ := h
    exact ⟨r, hr, hD'.of_homeomorph e rfl, hn⟩
  · obtain ⟨r, hr, hD', hn⟩ := h
    obtain ⟨s, hs, hD'', hrs⟩ := circle_fixed_isRatCohomologyDisk hB hYfin hB' hBc hD'
    exact ⟨s, hs.trans hr, hD'', even_sub_of_even_sub hr hs hn hrs⟩

variable {K : Type v} [Field K] [CharZero K] (M : ModuleCat.{max u v} K)

include hX hfin in
/-- **Corollary III.10.11 for `Tᵏ`, odd degrees** (Bredon, *Introduction to Compact
Transformation Groups*, Corollary III.10.11, p. 164, with "an obvious induction", p. 165): let
`Tᵏ` act with finitely many orbit types on a paracompact Hausdorff `Tᵏ`-finitistic space `X`, let
`A ⊆ X` be closed and invariant and let `M` be a module over a field of characteristic `0`. If
`Ȟʲ(X, A; M) = 0` for all odd `j`, then `Ȟʲ(X^{Tᵏ}, A^{Tᵏ}; M) = 0` for all odd `j` and
`∑ rk Ȟʲ(X^{Tᵏ}, A^{Tᵏ}; M) = ∑ rk Ȟʲ(X, A; M)` in `ℕ∞`. -/
theorem torus_fixed_odd {A : Set X} (hAc : IsClosed A) (hA : ∀ g : Fin k → Circle, g • A ⊆ A)
    (hodd : ∀ j, Odd j → Subsingleton (cohomology PUnit.{1} X A M j)) :
    (∀ j, Odd j → Subsingleton (cohomology PUnit.{1} (fixedPoints (Fin k → Circle) X)
      (Subtype.val ⁻¹' A) M j)) ∧
      ∑' j, rankENat K (cohomology PUnit.{1} (fixedPoints (Fin k → Circle) X)
        (Subtype.val ⁻¹' A) M j) = ∑' j, rankENat K (cohomology PUnit.{1} X A M j) := by
  refine torus_fixed_induction_of_torusFinitistic
    (fun Y _ B => (∀ j, Odd j → Subsingleton (cohomology PUnit.{1} Y B M j)) ∧
      ∑' j, rankENat K (cohomology PUnit.{1} Y B M j) =
        ∑' j, rankENat K (cohomology PUnit.{1} X A M j))
    (fun Y Z _ _ e B h => ?_) (fun Y _ _ _ _ _ _ hB hYfin B hBc hB' h => ?_) hX hfin
    hAc hA ⟨hodd, rfl⟩
  · refine ⟨fun j hj => ?_, Eq.trans (tsum_congr fun j => ?_) h.2⟩
    · have := h.1 j hj
      exact (cohomologyIsoOfHomeomorph .rel M j e rfl).toLinearEquiv.injective.subsingleton
    · exact rankENat_congr (cohomologyIsoOfHomeomorph .rel M j e rfl).toLinearEquiv
  · obtain ⟨h₁, h₂⟩ := fixed_odd_of_finite hB hYfin hB' hBc M h.1
    exact ⟨h₁, h₂.trans h.2⟩

include hX hfin in
/-- **Corollary III.10.11 for `Tᵏ`, even degrees** (Bredon, *Introduction to Compact
Transformation Groups*, Corollary III.10.11, p. 164, with "an obvious induction", p. 165): in the
setting of `TopComb.Cech.torus_fixed_odd`, if `Ȟʲ(X, A; M) = 0` for all even `j`, then
`Ȟʲ(X^{Tᵏ}, A^{Tᵏ}; M) = 0` for all even `j` and
`∑ rk Ȟʲ(X^{Tᵏ}, A^{Tᵏ}; M) = ∑ rk Ȟʲ(X, A; M)` in `ℕ∞`. -/
theorem torus_fixed_even {A : Set X} (hAc : IsClosed A) (hA : ∀ g : Fin k → Circle, g • A ⊆ A)
    (heven : ∀ j, Even j → Subsingleton (cohomology PUnit.{1} X A M j)) :
    (∀ j, Even j → Subsingleton (cohomology PUnit.{1} (fixedPoints (Fin k → Circle) X)
      (Subtype.val ⁻¹' A) M j)) ∧
      ∑' j, rankENat K (cohomology PUnit.{1} (fixedPoints (Fin k → Circle) X)
        (Subtype.val ⁻¹' A) M j) = ∑' j, rankENat K (cohomology PUnit.{1} X A M j) := by
  refine torus_fixed_induction_of_torusFinitistic
    (fun Y _ B => (∀ j, Even j → Subsingleton (cohomology PUnit.{1} Y B M j)) ∧
      ∑' j, rankENat K (cohomology PUnit.{1} Y B M j) =
        ∑' j, rankENat K (cohomology PUnit.{1} X A M j))
    (fun Y Z _ _ e B h => ?_) (fun Y _ _ _ _ _ _ hB hYfin B hBc hB' h => ?_) hX hfin
    hAc hA ⟨heven, rfl⟩
  · refine ⟨fun j hj => ?_, Eq.trans (tsum_congr fun j => ?_) h.2⟩
    · have := h.1 j hj
      exact (cohomologyIsoOfHomeomorph .rel M j e rfl).toLinearEquiv.injective.subsingleton
    · exact rankENat_congr (cohomologyIsoOfHomeomorph .rel M j e rfl).toLinearEquiv
  · obtain ⟨h₁, h₂⟩ := fixed_even_of_finite hB hYfin hB' hBc M h.1
    exact ⟨h₁, h₂.trans h.2⟩

include hX hfin in
/-- **Theorem III.10.13 for `Tᵏ`** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem III.10.13, p. 165, over the coordinate circles): let `Tᵏ` act with finitely many orbit
types on a paracompact Hausdorff `Tᵏ`-finitistic space `X` and let `A ⊆ X` be closed and
invariant. If `Ȟ*(X, A; ℤ)` is finitely generated, then so is `Ȟ*(X^{Tᵏ}, A^{Tᵏ}; ℤ)`. -/
theorem torus_cohomologyFG_fixed_int {A : Set X} (hAc : IsClosed A)
    (hA : ∀ g : Fin k → Circle, g • A ⊆ A) (h : CohomologyFG X A intCoeff.{u}) :
    CohomologyFG (fixedPoints (Fin k → Circle) X) (Subtype.val ⁻¹' A) intCoeff.{u} :=
  torus_fixed_induction_of_torusFinitistic (fun Y _ B => CohomologyFG Y B intCoeff.{u})
    (fun _ _ _ _ e _ h => h.of_homeomorph e rfl)
    (fun _ _ _ _ _ _ hY hB hYfin _ hBc hB' h =>
      (cohomologyFG_fixed_orbit_of_intCohomologyFG hB' hBc hB hYfin hY h).1)
    hX hfin hAc hA h

include hX hfin in
/-- **Corollary III.10.14, spheres** (Bredon, *Introduction to Compact Transformation Groups*,
Corollary III.10.14, p. 166, with Theorem III.10.2, p. 159): let `G = Tᵏ` act with finitely many
orbit types on a paracompact Hausdorff `Tᵏ`-finitistic space `X` which is an integral Čech
cohomology `n`-sphere. Then either `X^G` is empty and `n` is odd, or `X^G` is an integral Čech
cohomology `r`-sphere for some `r ≤ n` with `n − r` even. -/
theorem torus_fixed_isIntCohomologySphere_of_torusFinitistic {n : ℕ}
    (hS : IsIntCohomologySphere X n) :
    (IsEmpty (fixedPoints (Fin k → Circle) X) ∧ Odd n) ∨
      ∃ r ≤ n, IsIntCohomologySphere (fixedPoints (Fin k → Circle) X) r ∧ Even (n - r) := by
  have h := torus_cohomologyFG_fixed_int hX hfin isClosed_empty (fun _ => by simp)
    hS.cohomologyFG
  rw [preimage_empty] at h
  exact torus_fixed_isIntCohomologySphere hX.finitistic hfin hS h.1

include hX hfin in
/-- **Corollary III.10.14, disks** (Bredon, *Introduction to Compact Transformation Groups*,
Corollary III.10.14, p. 166, with Theorem III.10.3, p. 159): let `G = Tᵏ` act with finitely many
orbit types on a paracompact Hausdorff `Tᵏ`-finitistic space `X`, let `A ⊆ X` be closed and
invariant, and let `(X, A)` be an integral Čech cohomology `n`-disk. Then `(X^G, A^G)` is an
integral Čech cohomology `r`-disk for some `r ≤ n` with `n − r` even. -/
theorem torus_fixed_isIntCohomologyDisk_of_torusFinitistic {A : Set X} (hAc : IsClosed A)
    (hA : ∀ g : Fin k → Circle, g • A ⊆ A) {n : ℕ} (hD : IsIntCohomologyDisk X A n) :
    ∃ r ≤ n, IsIntCohomologyDisk (fixedPoints (Fin k → Circle) X) (Subtype.val ⁻¹' A) r ∧
      Even (n - r) :=
  torus_fixed_isIntCohomologyDisk hX.finitistic hfin hAc hA hD
    (torus_cohomologyFG_fixed_int hX hfin hAc hA hD.cohomologyFG).1

end TopComb.Cech
