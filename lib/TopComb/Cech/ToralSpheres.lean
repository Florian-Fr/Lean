module

public import TopComb.Cech.IntegralSpheres
public import TopComb.Cech.TorusDensity

@[expose] public section

/-!
# Toral actions on Čech cohomology spheres and disks

Bredon, *Introduction to Compact Transformation Groups*, Theorems III.10.2 and III.10.3 (p. 159).
The torus `Tᵏ = Fin k → Circle` acts continuously on a paracompact Hausdorff finitistic space `X`
with finitely many isotropy groups (finitely many orbit types, `Tᵏ` being commutative).

* **The mod `p` forms** (`Cech.torus_fixed_isModCohomologySphere`,
  `Cech.torus_fixed_isModCohomologyDisk`): for every prime `p`, `X^{Tᵏ} = X^{⟨g⟩}` for an element
  `g` of `p`-power order (`Cech.exists_fixedPoints_eq_zpowers_torus`, Lemma III.10.1), so
  Theorem III.7.11 for the finite `p`-group `⟨g⟩` applies: if `X` is a mod `p` Čech cohomology
  `n`-sphere, `X^{Tᵏ}` is empty or a mod `p` Čech cohomology `r`-sphere, `r ≤ n`, with `n − r`
  even for `p` odd; the same for disks.
* **Theorem III.10.2** (`Cech.torus_fixed_isIntCohomologySphere`): if `X` is an integral Čech
  cohomology `n`-sphere and `Ȟ*(X^{Tᵏ}; ℤ)` has finite type, then `X^{Tᵏ}` is empty with `n` odd,
  or an integral Čech cohomology `r`-sphere with `r ≤ n` and `n − r` even
  (`Cech.isIntCohomologySphere_of_forall_prime`).
* **Theorem III.10.3** (`Cech.torus_fixed_isIntCohomologyDisk`): the same for integral Čech
  cohomology `n`-disks `(X, A)`, `A` closed and invariant, with `0 ≤ r ≤ n`
  (`Cech.isIntCohomologyDisk_of_forall_prime`).
-/

noncomputable section

open Set MulAction
open scoped Pointwise

namespace TopComb.Cech

universe u

variable {k : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
  [MulAction (Fin k → Circle) X] [ContinuousSMul (Fin k → Circle) X]

/-- **Toral actions on mod `p` Čech cohomology spheres** (Bredon, proof of Theorem III.10.2,
p. 159): if `Tᵏ` acts on a paracompact Hausdorff finitistic space `X` with finitely many isotropy
groups and `X` is a mod `p` Čech cohomology `n`-sphere, then either `X^{Tᵏ}` is empty and `n` is
odd if `p` is odd, or `X^{Tᵏ}` is a mod `p` Čech cohomology `r`-sphere for some `r ≤ n`, with
`n − r` even if `p` is odd. -/
theorem torus_fixed_isModCohomologySphere {p : ℕ} [Fact p.Prime] (hX : Finitistic X)
    (hfin : (range fun x : X => stabilizer (Fin k → Circle) x).Finite) {n : ℕ}
    (hS : IsModCohomologySphere p X n) :
    (IsEmpty (fixedPoints (Fin k → Circle) X) ∧ (p ≠ 2 → Odd n)) ∨
      ∃ r ≤ n, IsModCohomologySphere p (fixedPoints (Fin k → Circle) X) r ∧
        (p ≠ 2 → Even (n - r)) := by
  obtain ⟨g, hg, hpg, heq⟩ := exists_fixedPoints_eq_zpowers_torus (X := X) (Fact.out : p.Prime) hfin
  have := hg
  let e := Homeomorph.setCongr heq
  rcases fixed_isModCohomologySphere hpg hX hS with ⟨he, hpar⟩ | ⟨r, hr, hS', hpar⟩
  · exact Or.inl ⟨e.toEquiv.isEmpty, hpar⟩
  · exact Or.inr ⟨r, hr, hS'.of_homeomorph e.symm, hpar⟩

/-- **Toral actions on mod `p` Čech cohomology disks** (Bredon, proof of Theorem III.10.3,
p. 159): if `Tᵏ` acts on a paracompact Hausdorff finitistic space `X` with finitely many isotropy
groups, `A ⊆ X` is closed and invariant and `(X, A)` is a mod `p` Čech cohomology `n`-disk, then
`(X^{Tᵏ}, A^{Tᵏ})` is a mod `p` Čech cohomology `r`-disk for some `r ≤ n`, with `n − r` even if
`p` is odd. -/
theorem torus_fixed_isModCohomologyDisk {p : ℕ} [Fact p.Prime] (hX : Finitistic X)
    (hfin : (range fun x : X => stabilizer (Fin k → Circle) x).Finite) {A : Set X}
    (hAc : IsClosed A) (hA : ∀ g : Fin k → Circle, g • A ⊆ A) {n : ℕ}
    (hD : IsModCohomologyDisk p X A n) :
    ∃ r ≤ n, IsModCohomologyDisk p (fixedPoints (Fin k → Circle) X) (Subtype.val ⁻¹' A) r ∧
      (p ≠ 2 → Even (n - r)) := by
  obtain ⟨g, hg, hpg, heq⟩ := exists_fixedPoints_eq_zpowers_torus (X := X) (Fact.out : p.Prime) hfin
  have := hg
  obtain ⟨r, hr, hD', hpar⟩ := fixed_isModCohomologyDisk hpg hX hAc (fun h => hA h) hD
  exact ⟨r, hr, hD'.of_homeomorph (Homeomorph.setCongr heq).symm rfl, hpar⟩

/-- **Theorem III.10.2** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem III.10.2, p. 159): let `G = Tᵏ` act on a paracompact Hausdorff finitistic space `X` which
is an integral Čech cohomology `n`-sphere, with finitely many orbit types, and assume that
`Ȟ*(X^G; ℤ)` has finite type. Then `X^G` is an integral Čech cohomology `r`-sphere for some
`−1 ≤ r ≤ n` with `n − r` even: either `X^G` is empty (`r = −1`) and `n` is odd, or `X^G` is an
integral Čech cohomology `r`-sphere with `0 ≤ r ≤ n` and `n − r` even. -/
theorem torus_fixed_isIntCohomologySphere (hX : Finitistic X)
    (hfin : (range fun x : X => stabilizer (Fin k → Circle) x).Finite) {n : ℕ}
    (hS : IsIntCohomologySphere X n)
    (hfg : ∀ i, Module.Finite ℤ
      (cohomology PUnit.{1} (fixedPoints (Fin k → Circle) X) ∅ intCoeff.{u} i)) :
    (IsEmpty (fixedPoints (Fin k → Circle) X) ∧ Odd n) ∨
      ∃ r ≤ n, IsIntCohomologySphere (fixedPoints (Fin k → Circle) X) r ∧ Even (n - r) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rcases isEmpty_or_nonempty (fixedPoints (Fin k → Circle) X) with he | hne
  · rcases torus_fixed_isModCohomologySphere (p := 3) hX hfin (hS.isModCohomologySphere 3) with
      ⟨-, hodd⟩ | ⟨r, -, hS', -⟩
    · exact Or.inl ⟨he, hodd (by norm_num)⟩
    · exact absurd (nonempty_of_isModCohomologySphere hS') (not_nonempty_iff.mpr he)
  · have hmod : ∀ p : ℕ, p.Prime → ∃ r ≤ n,
        IsModCohomologySphere p (fixedPoints (Fin k → Circle) X) r ∧
          (p ≠ 2 → Even (n - r)) := fun p hp => by
      have : Fact p.Prime := ⟨hp⟩
      rcases torus_fixed_isModCohomologySphere hX hfin (hS.isModCohomologySphere p) with
        ⟨he, -⟩ | h
      · exact absurd hne (not_nonempty_iff.mpr he)
      · exact h
    obtain ⟨r, hr⟩ := isIntCohomologySphere_of_forall_prime hfg fun p hp =>
      (hmod p hp).imp fun _ h => h.2.1
    obtain ⟨r₃, hr₃, hS₃, hpar₃⟩ := hmod 3 Nat.prime_three
    obtain rfl := (hr.isModCohomologySphere 3).eq hS₃
    exact Or.inr ⟨r, hr₃, hr, hpar₃ (by norm_num)⟩

/-- **Theorem III.10.3** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem III.10.3, p. 159): let `G = Tᵏ` act on a paracompact Hausdorff finitistic space `X` with
finitely many orbit types, let `A ⊆ X` be closed and invariant, and let `(X, A)` be an integral
Čech cohomology `n`-disk. If `Ȟ*(X^G, A^G; ℤ)` has finite type, then `(X^G, A^G)` is an integral
Čech cohomology `r`-disk for some `0 ≤ r ≤ n`, and `n − r` is even. -/
theorem torus_fixed_isIntCohomologyDisk (hX : Finitistic X)
    (hfin : (range fun x : X => stabilizer (Fin k → Circle) x).Finite) {A : Set X}
    (hAc : IsClosed A) (hA : ∀ g : Fin k → Circle, g • A ⊆ A) {n : ℕ}
    (hD : IsIntCohomologyDisk X A n)
    (hfg : ∀ i, Module.Finite ℤ (cohomology PUnit.{1} (fixedPoints (Fin k → Circle) X)
      (Subtype.val ⁻¹' A) intCoeff.{u} i)) :
    ∃ r ≤ n, IsIntCohomologyDisk (fixedPoints (Fin k → Circle) X) (Subtype.val ⁻¹' A) r ∧
      Even (n - r) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨r, hr⟩ := isIntCohomologyDisk_of_forall_prime hfg fun p hp => by
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨r, -, hD', -⟩ :=
      torus_fixed_isModCohomologyDisk hX hfin hAc hA (hD.isModCohomologyDisk p)
    exact ⟨r, hD'⟩
  obtain ⟨r₃, hr₃, hD₃, hpar₃⟩ :=
    torus_fixed_isModCohomologyDisk hX hfin hAc hA (hD.isModCohomologyDisk 3)
  obtain rfl := (hr.isModCohomologyDisk 3).eq hD₃
  exact ⟨r, hr₃, hr, hpar₃ (by norm_num)⟩

end TopComb.Cech
