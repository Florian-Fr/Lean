module

public import TopComb.Cech.Acyclic
public import TopComb.Cech.FreeActions
public import Mathlib.LinearAlgebra.FreeModule.PID

@[expose] public section

/-!
# Integral Čech cohomology spheres and disks from their mod `p` reductions

Bredon, *Introduction to Compact Transformation Groups*, proof of Theorem III.10.2 (p. 159) and
Theorem III.10.3 (p. 159). The integral Čech cohomology of a space is recovered from its mod `p`
Čech cohomology for all primes `p` when it is finitely generated in each degree, by the
coefficient sequences `0 → ℤ → ℤ → ℤ_p → 0` (`Cech/Bockstein.lean`).

* **Algebra of finitely generated abelian groups.** A `p`-torsion element `x ≠ 0` of a finitely
  generated abelian group `A` forces `pA ≠ A` (`Cech.exists_forall_nsmul_ne_of_torsion`, by
  Nakayama's lemma); without `p`-torsion for every prime `p`, `A ≅ ℤᵃ`
  (`Cech.exists_addEquiv_fin_of_prime_torsion`).
* **The coefficient sequence.** A `p`-torsion class `x ≠ 0` of `Ȟʲ⁺¹(X, A; ℤ)` is a Bockstein
  image, so `Ȟʲ(X, A; 𝔽_p) ≠ 0` (`Cech.rankENat_ne_zero_of_prime_torsion`); a class of
  `Ȟʲ(X, A; ℤ)` outside `p Ȟʲ(X, A; ℤ)` has a nonzero reduction
  (`Cech.rankENat_ne_zero_of_forall_nsmul_ne`); and if `Ȟⁱ(X, A; ℤ) ≅ ℤᵃ` and `Ȟⁱ⁺¹(X, A; ℤ)` has
  no `p`-torsion, then `Ȟⁱ(X, A; 𝔽_p)` has rank `a` (`Cech.rankENat_eq_of_addEquiv`).
* **Integral disks** (`Cech.IsIntCohomologyDisk`): `Ȟⁱ(X, A; ℤ)` is free of rank `1` for `i = n`
  and vanishes otherwise. An integral disk is a mod `p` disk for every prime `p`
  (`Cech.IsIntCohomologyDisk.isModCohomologyDisk`); conversely, if `Ȟ*(X, A; ℤ)` has finite type
  and `(X, A)` is a mod `p` disk for every prime `p`, then it is an integral disk
  (`Cech.isIntCohomologyDisk_of_forall_prime`).
* **Integral spheres**: if `Ȟ*(X; ℤ)` has finite type and `X` is a mod `p` sphere for every
  prime `p`, then `X` is an integral sphere (`Cech.isIntCohomologySphere_of_forall_prime`). The
  book argues in cohomology modulo a point; with unreduced groups, degree `0` is torsion-free by
  the coefficient sequence, and a `p`-torsion class in degree `1` of a mod `p` `1`-sphere is
  excluded since `Ȟ⁰(X; 𝔽_p)` has rank `1` but contains both the reduction of the class of
  `X → pt` and a class with nonzero Bockstein image.
-/

noncomputable section

open Set CategoryTheory Limits

namespace TopComb.Cech

universe u

section Algebra

variable {A : Type*} [AddCommGroup A]

/-- **Finitely generated `ℤ`-modules are finitely generated abelian groups**, for any `ℤ`-module
structure on `A`. -/
theorem addGroupFG_of_moduleFinite {inst : Module ℤ A} (h : @Module.Finite ℤ A _ _ inst) :
    AddGroup.FG A :=
  (@Module.Finite.iff_addGroup_fg A _).mp
    (@Module.Finite.equiv ℤ A A _ _ inst _ (AddCommGroup.toIntModule A) h
      (@AddEquiv.toIntLinearEquiv A A _ _ inst (AddCommGroup.toIntModule A) (AddEquiv.refl A)))

/-- **A finitely generated abelian group with `p`-torsion is not `p`-divisible**: if `x ≠ 0` and
`p • x = 0`, some element of `A` is not of the form `p • y`. By Nakayama's lemma, `A = pA` would
give `r ≡ 1 (mod p)` with `r A = 0`, so `x = r • x = 0`. -/
theorem exists_forall_nsmul_ne_of_torsion (hA : AddGroup.FG A) {p : ℕ} {x : A} (hx : x ≠ 0)
    (hpx : p • x = 0) : ∃ z : A, ∀ y : A, p • y ≠ z := by
  have : Module.Finite ℤ A := Module.Finite.iff_addGroup_fg.mpr hA
  by_contra h
  push Not at h
  have hle : (⊤ : Submodule ℤ A) ≤ Ideal.span {(p : ℤ)} • ⊤ := by
    intro z _
    obtain ⟨y, rfl⟩ := h z
    rw [← natCast_zsmul]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top
  obtain ⟨r, hr, hr0⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul _ ⊤
    Module.Finite.fg_top hle
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hr
  refine hx ?_
  calc x = r • x := by
        rw [show r = 1 + s * p by linarith, add_smul, one_smul, mul_smul, natCast_zsmul, hpx,
          smul_zero, add_zero]
    _ = 0 := hr0 x Submodule.mem_top

/-- **A finitely generated abelian group without prime torsion is free**: `A ≅ ℤᵃ`. -/
theorem exists_addEquiv_fin_of_prime_torsion (hA : AddGroup.FG A)
    (h : ∀ p : ℕ, p.Prime → ∀ z : A, p • z = 0 → z = 0) :
    ∃ a : ℕ, Nonempty (A ≃+ (Fin a → ℤ)) := by
  have : Module.Finite ℤ A := Module.Finite.iff_addGroup_fg.mpr hA
  have hN : ∀ {N : ℕ}, N ≠ 0 → ∀ z : A, N • z = 0 → z = 0 := by
    intro N hN
    induction N using induction_on_primes with
    | zero => exact absurd rfl hN
    | one => exact fun z hz => by simpa using hz
    | prime_mul p a hp ih =>
      intro z hz
      rw [mul_smul] at hz
      exact ih (right_ne_zero_of_mul hN) z (h p hp _ hz)
  have : Module.IsTorsionFree ℤ A := .of_smul_eq_zero fun c z hcz => by
    rcases eq_or_ne c 0 with hc | hc
    · exact Or.inl hc
    · refine Or.inr (hN (Int.natAbs_ne_zero.mpr hc) z ?_)
      rw [← natCast_zsmul]
      rcases Int.natAbs_eq c with h' | h'
      · rw [← h']
        exact hcz
      · rw [show ((c.natAbs : ℕ) : ℤ) = -c by omega, neg_smul, hcz, neg_zero]
  exact ⟨_, ⟨(Module.finBasis ℤ A).equivFun.toAddEquiv⟩⟩

end Algebra

section Coefficients

attribute [local instance 2000] ModuleCat.instLinear

variable (p : ℕ) [Fact p.Prime] {X : Type u} [TopologicalSpace X] {A : Set X}

/-- **Ranks of mod `p` Čech cohomology through `ℤ_p`**: `Ȟʲ(X, A; 𝔽_p)` has rank `0` only if
`Ȟʲ(X, A; ℤ_p)` is trivial. -/
theorem rankENat_ne_zero_of_nontrivial (j : ℕ)
    (h : Nontrivial (cohomology PUnit.{1} X A (modCoeff.{u} p) j)) :
    rankENat (ZMod p) (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} (ZMod p)) j) ≠ 0 := by
  intro h0
  have := rank_zero_iff.mp (Cardinal.toENat_eq_zero.mp h0)
  have : Subsingleton (cohomology PUnit.{1} X A (modCoeff.{u} p) j) :=
    @Equiv.subsingleton _ _ (modCohomologyIso p .rel A j).symm.toLinearEquiv.toEquiv this
  exact not_subsingleton _ this

/-- **`p`-torsion is detected mod `p` one degree lower** (the coefficient sequence): if
`x ∈ Ȟʲ⁺¹(X, A; ℤ)` is nonzero with `p • x = 0`, then `x` is the Bockstein image of a nonzero
class, so `Ȟʲ(X, A; 𝔽_p) ≠ 0`. -/
theorem rankENat_ne_zero_of_prime_torsion {j : ℕ}
    {x : cohomology PUnit.{1} X A intCoeff.{u} (j + 1)}
    (hx : x ≠ 0) (hpx : p • x = 0) :
    rankENat (ZMod p) (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} (ZMod p)) j) ≠ 0 := by
  refine rankENat_ne_zero_of_nontrivial p j ?_
  obtain ⟨w, rfl⟩ := (exact_bockstein_coefficientMap_mul p .rel A j x).mp
    ((coefficientMap_mul_apply p .rel A (j + 1) x).trans hpx)
  refine ⟨w, 0, fun hw => hx ?_⟩
  rw [hw, map_zero]

/-- **A class outside `p Ȟʲ(X, A; ℤ)` has a nonzero reduction mod `p`** (the coefficient
sequence), so `Ȟʲ(X, A; 𝔽_p) ≠ 0`. -/
theorem rankENat_ne_zero_of_forall_nsmul_ne {j : ℕ}
    {z : cohomology PUnit.{1} X A intCoeff.{u} j} (hz : ∀ y, p • y ≠ z) :
    rankENat (ZMod p) (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} (ZMod p)) j) ≠ 0 := by
  refine rankENat_ne_zero_of_nontrivial p j
    ⟨(coefficientMap (G := PUnit.{1}) .rel A (reductionCoeff p) j).hom z, 0, fun h0 => ?_⟩
  obtain ⟨y, hy⟩ := (exact_coefficientMap_mul_reduction p .rel A j z).mp h0
  exact hz y ((coefficientMap_mul_apply p .rel A j y).symm.trans hy)

/-- **Universal coefficients for a free group** (the coefficient sequence): if
`Ȟⁱ(X, A; ℤ) ≅ ℤᵃ` and `Ȟⁱ⁺¹(X, A; ℤ)` has no `p`-torsion, then `Ȟⁱ(X, A; 𝔽_p)` has rank `a`. -/
theorem rankENat_eq_of_addEquiv {i a : ℕ}
    (e : cohomology PUnit.{1} X A intCoeff.{u} i ≃+ (Fin a → ℤ))
    (htor : ∀ x : cohomology PUnit.{1} X A intCoeff.{u} (i + 1), p • x = 0 → x = 0) :
    rankENat (ZMod p) (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} (ZMod p)) i) = a := by
  have hp0 := (Fact.out : p.Prime).ne_zero
  have hsurj : Function.Surjective
      (coefficientMap (G := PUnit.{1}) .rel A (reductionCoeff p) i).hom := fun y =>
    (exact_coefficientMap_reduction_bockstein p .rel A i y).mp
      (htor _ (((exact_bockstein_coefficientMap_mul p .rel A i _).mpr ⟨y, rfl⟩).symm.trans
        (coefficientMap_mul_apply p .rel A (i + 1) _)).symm)
  have hker : ∀ z, (coefficientMap (G := PUnit.{1}) .rel A (reductionCoeff p) i).hom z
      = 0 ↔ ∃ x, p • x = z := by
    intro z
    rw [(exact_coefficientMap_mul_reduction p .rel A i) z]
    simp only [Set.mem_range, coefficientMap_mul_apply]
  obtain ⟨E⟩ := Smith.nonempty_addEquiv_of_free hp0 e
    (coefficientMap (G := PUnit.{1}) .rel A (reductionCoeff p) i).hom.toAddMonoidHom
    hsurj hker
  let E₁ : (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} (ZMod p)) i) ≃+ _ :=
    (modCohomologyIso p .rel A i).toLinearEquiv.toAddEquiv.trans E
  let E' := LinearEquiv.ofBijective (E₁.toAddMonoidHom.toZModLinearMap p) E₁.bijective
  have hr := E'.lift_rank_eq
  rw [rank_fin_fun, Cardinal.lift_natCast] at hr
  rw [rankENat, Cardinal.lift_eq_nat_iff.mp hr]
  simp

/-- **No `p`-torsion in degree `0`** (the coefficient sequence starts with `0 →`). -/
theorem eq_zero_of_prime_smul_eq_zero_zero (x : cohomology PUnit.{1} X A intCoeff.{u} 0)
    (hpx : p • x = 0) : x = 0 :=
  injective_coefficientMap_mul_zero p .rel A
    (((coefficientMap_mul_apply p .rel A 0 x).trans hpx).trans (map_zero _).symm)

end Coefficients

section Disks

attribute [local instance 2000] ModuleCat.instLinear

variable {X : Type u} [TopologicalSpace X]

/-- `(X, A)` is an **integral Čech cohomology `n`-disk** (Bredon, Theorem III.10.3, p. 159):
`Ȟⁱ(X, A; ℤ)` is free of rank `1` for `i = n` and vanishes otherwise. -/
def IsIntCohomologyDisk (X : Type u) [TopologicalSpace X] (A : Set X) (n : ℕ) : Prop :=
  ∀ i, Nonempty (cohomology PUnit.{1} X A intCoeff.{u} i ≃ₗ[ℤ] (Fin (if i = n then 1 else 0) → ℤ))

/-- **An integral Čech cohomology disk is a mod `p` Čech cohomology disk for every prime `p`**,
by the coefficient sequence `0 → ℤ → ℤ → ℤ_p → 0`. -/
theorem IsIntCohomologyDisk.isModCohomologyDisk {A : Set X} {n : ℕ}
    (h : IsIntCohomologyDisk X A n) (p : ℕ) [Fact p.Prime] : IsModCohomologyDisk p X A n := by
  intro i
  obtain ⟨e⟩ := h i
  refine rankENat_eq_of_addEquiv p e.toAddEquiv fun x hx => ?_
  obtain ⟨e'⟩ := h (i + 1)
  refine e'.injective (funext fun k => ?_)
  have := congrFun (congrArg e' hx) k
  rw [map_nsmul, map_zero] at this
  simpa [(Fact.out : p.Prime).ne_zero] using this

/-- **The dimension of a mod `p` Čech cohomology disk is unique.** -/
theorem IsModCohomologyDisk.eq {p : ℕ} {A : Set X} {r s : ℕ} (hr : IsModCohomologyDisk p X A r)
    (hs : IsModCohomologyDisk p X A s) : r = s := by
  have h := (hr r).symm.trans (hs r)
  by_contra hne
  simp [hne] at h

/-- **Integral disks from mod `p` disks** (Bredon, proof of Theorem III.10.2, p. 159, for
Theorem III.10.3): if `Ȟⁱ(X, A; ℤ)` is finitely generated for all `i` and `(X, A)` is a mod `p`
Čech cohomology disk for every prime `p`, then `(X, A)` is an integral Čech cohomology disk. A
`p`-torsion class `x ≠ 0` of `Ȟʲ⁺¹(X, A; ℤ)` would make both `Ȟʲ(X, A; 𝔽_p)` and
`Ȟʲ⁺¹(X, A; 𝔽_p)` nonzero; so `Ȟ*(X, A; ℤ)` is free, of the ranks of `Ȟ*(X, A; 𝔽_p)`. -/
theorem isIntCohomologyDisk_of_forall_prime {A : Set X}
    (hfg : ∀ i, Module.Finite ℤ (cohomology PUnit.{1} X A intCoeff.{u} i))
    (h : ∀ p : ℕ, p.Prime → ∃ r, IsModCohomologyDisk p X A r) :
    ∃ r, IsIntCohomologyDisk X A r := by
  have htor : ∀ p : ℕ, p.Prime → ∀ i, ∀ x : cohomology PUnit.{1} X A intCoeff.{u} i,
      p • x = 0 → x = 0 := by
    intro p hp i x hpx
    have : Fact p.Prime := ⟨hp⟩
    rcases i with _ | j
    · exact eq_zero_of_prime_smul_eq_zero_zero p x hpx
    · by_contra hx
      obtain ⟨r, hr⟩ := h p hp
      obtain ⟨z, hz⟩ :=
        exists_forall_nsmul_ne_of_torsion (addGroupFG_of_moduleFinite (hfg (j + 1))) hx hpx
      have h1 := rankENat_ne_zero_of_prime_torsion p hx hpx
      have h2 := rankENat_ne_zero_of_forall_nsmul_ne p hz
      rw [hr] at h1 h2
      split_ifs at h1 h2 <;> simp_all
  have hfree : ∀ i, ∃ a : ℕ, Nonempty (cohomology PUnit.{1} X A intCoeff.{u} i ≃ₗ[ℤ]
      (Fin a → ℤ)) := fun i => by
    obtain ⟨a, ⟨e⟩⟩ := exists_addEquiv_fin_of_prime_torsion (addGroupFG_of_moduleFinite (hfg i))
      (fun p hp => htor p hp i)
    exact ⟨a, ⟨e.toIntLinearEquiv⟩⟩
  obtain ⟨r, hr⟩ := h 2 Nat.prime_two
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨r, fun i => ?_⟩
  obtain ⟨a, ⟨e⟩⟩ := hfree i
  have ha := (rankENat_eq_of_addEquiv 2 e.toAddEquiv (htor 2 Nat.prime_two (i + 1))).symm.trans
    (hr i)
  rw [Nat.cast_inj] at ha
  subst ha
  exact ⟨e⟩

end Disks

section Spheres

attribute [local instance 2000] ModuleCat.instLinear

variable {X : Type u} [TopologicalSpace X]

/-- **The dimension of a mod `p` Čech cohomology sphere is unique.** -/
theorem IsModCohomologySphere.eq {p : ℕ} {r s : ℕ} (hr : IsModCohomologySphere p X r)
    (hs : IsModCohomologySphere p X s) : r = s := by
  have h := (hr r).symm.trans (hs r)
  rw [Nat.cast_inj] at h
  by_contra hne
  split_ifs at h <;> omega

/-- **The class of `X → pt` mod `p`**: on a nonempty space, some class of `Ȟ⁰(X; ℤ)` has a nonzero
reduction mod `p`, namely the image of a generator of `Ȟ⁰(pt; ℤ)`. -/
theorem exists_reduction_ne_zero (p : ℕ) [Fact p.Prime] [Nonempty X] :
    ∃ u : cohomology PUnit.{1} X ∅ intCoeff.{u} 0,
      (coefficientMap (G := PUnit.{1}) .rel (∅ : Set X) (reductionCoeff p) 0).hom u ≠ 0 := by
  have hpt := surjective_reduction_of_subsingleton (X := PUnit.{u + 1}) p 0
    (ModuleCat.subsingleton_of_isZero (isZero_cohomology_point intCoeff.{u} 0))
  have hnt : Nontrivial (cohomology PUnit.{1} PUnit.{u + 1} ∅ (modCoeff.{u} p) 0) := by
    rw [← not_subsingleton_iff_nontrivial]
    intro hs
    have h1 := one_le_rankENat_cohomology_point.{u} p
    rw [rankENat_cohomology_eq_zero_of_subsingleton p 0 hs] at h1
    exact absurd h1 (by norm_num)
  obtain ⟨b, hb⟩ := exists_ne (0 : cohomology PUnit.{1} PUnit.{u + 1} ∅ (modCoeff.{u} p) 0)
  obtain ⟨v, rfl⟩ := hpt b
  refine ⟨(pointCohomologyMap X intCoeff.{u} 0).hom v, fun h0 => hb ?_⟩
  have hsq := cohomologyMap_comp_coefficientMap (G := PUnit.{1}) (k := .rel)
    (g := reductionCoeff p) (n := 0) (B := (∅ : Set PUnit.{u + 1}))
    (continuous_const : Continuous fun _ : X => PUnit.unit.{u + 1}) (fun _ _ => rfl)
    (empty_subset _)
  have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hsq) v
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at h1
  have hinj := (ModuleCat.mono_iff_injective _).mp
    (mono_pointCohomologyMap X (modCoeff.{u} p) 0)
  exact hinj ((h1.symm.trans h0).trans (map_zero _).symm)

/-- **No `p`-torsion in degree `1` of a mod `p` Čech cohomology `1`-sphere** with `Ȟ⁰(X; ℤ)`
finitely generated: `Ȟ⁰(X; 𝔽_p)` has rank `1`, and a `p`-torsion class `x ≠ 0` in degree `1`
would give it a class with nonzero Bockstein image besides the nonzero reduction of a class of
`Ȟ⁰(X; ℤ)`, whose Bockstein image vanishes. -/
theorem eq_zero_of_prime_smul_eq_zero_one (p : ℕ) [Fact p.Prime] [Nonempty X]
    (hS : IsModCohomologySphere p X 1) (x : cohomology PUnit.{1} X ∅ intCoeff.{u} 1)
    (hpx : p • x = 0) : x = 0 := by
  by_contra hx
  obtain ⟨u₀, hu₀⟩ := exists_reduction_ne_zero (X := X) p
  obtain ⟨w, hw⟩ := (exact_bockstein_coefficientMap_mul p .rel (∅ : Set X) 0 x).mp
    ((coefficientMap_mul_apply p .rel ∅ 1 x).trans hpx)
  let E : cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) 0 ≃+
      cohomology PUnit.{1} X ∅ (modCoeff.{u} p) 0 :=
    (modCohomologyIso p .rel ∅ 0).toLinearEquiv.toAddEquiv
  let f : cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) 0 →+
      cohomology PUnit.{1} X ∅ intCoeff.{u} 1 :=
    (bockstein p .rel (∅ : Set X) 0).hom.toAddMonoidHom.comp E.toAddMonoidHom
  have hrank : Module.rank (ZMod p)
      (cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) 0) ≤ 1 := by
    have := hS 0
    simp only [↓reduceIte] at this
    exact (Cardinal.toENat_eq_one.mp this).le
  obtain ⟨v₀, hv₀⟩ := rank_le_one_iff.mp hrank
  have hf : ∀ r : ZMod p, f (r • v₀) = r.val • f v₀ := fun r => by
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  have hfp : p • f v₀ = 0 := by
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul, map_zero]
  have hf0 : f v₀ ≠ 0 := by
    intro h0
    obtain ⟨r, hr⟩ := hv₀ (E.symm w)
    refine hx ?_
    rw [← hw]
    change (bockstein p .rel (∅ : Set X) 0).hom w = 0
    have : f (E.symm w) = (bockstein p .rel (∅ : Set X) 0).hom w := by
      simp [f]
    rw [← this, ← hr, hf, h0, smul_zero]
  have hord := addOrderOf_eq_prime hfp hf0
  obtain ⟨r, hr⟩ := hv₀ (E.symm ((coefficientMap (G := PUnit.{1}) .rel (∅ : Set X)
    (reductionCoeff p) 0).hom u₀))
  have hβ : f (r • v₀) = 0 := by
    rw [hr]
    change (bockstein p .rel (∅ : Set X) 0).hom (E (E.symm _)) = 0
    rw [AddEquiv.apply_symm_apply]
    exact (exact_coefficientMap_reduction_bockstein p .rel (∅ : Set X) 0 _).mpr ⟨u₀, rfl⟩
  rw [hf] at hβ
  have hdvd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hβ
  rw [hord] at hdvd
  have hr0 : r = 0 := (ZMod.val_eq_zero r).mp (Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt r))
  refine hu₀ ?_
  rw [← E.apply_symm_apply ((coefficientMap (G := PUnit.{1}) .rel (∅ : Set X)
    (reductionCoeff p) 0).hom u₀), ← hr, hr0, zero_smul, map_zero]

/-- **Integral spheres from mod `p` spheres** (Bredon, proof of Theorem III.10.2, p. 159): if
`Ȟⁱ(X; ℤ)` is finitely generated for all `i` and `X` is a mod `p` Čech cohomology sphere for
every prime `p`, then `X` is an integral Čech cohomology sphere. A `p`-torsion class `x ≠ 0` of
`Ȟʲ⁺¹(X; ℤ)` would make both `Ȟʲ(X; 𝔽_p)` and `Ȟʲ⁺¹(X; 𝔽_p)` nonzero, so `j = 0` and `X` is a
mod `p` `1`-sphere, which `Cech.eq_zero_of_prime_smul_eq_zero_one` excludes; so `Ȟ*(X; ℤ)` is
free, of the ranks of `Ȟ*(X; 𝔽_p)`. -/
theorem isIntCohomologySphere_of_forall_prime
    (hfg : ∀ i, Module.Finite ℤ (cohomology PUnit.{1} X ∅ intCoeff.{u} i))
    (h : ∀ p : ℕ, p.Prime → ∃ r, IsModCohomologySphere p X r) :
    ∃ r, IsIntCohomologySphere X r := by
  have htor : ∀ p : ℕ, p.Prime → ∀ i, ∀ x : cohomology PUnit.{1} X ∅ intCoeff.{u} i,
      p • x = 0 → x = 0 := by
    intro p hp i x hpx
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨r, hr⟩ := h p hp
    have : Nonempty X := nonempty_of_isModCohomologySphere hr
    rcases i with _ | j
    · exact eq_zero_of_prime_smul_eq_zero_zero p x hpx
    · by_contra hx
      obtain ⟨z, hz⟩ :=
        exists_forall_nsmul_ne_of_torsion (addGroupFG_of_moduleFinite (hfg (j + 1))) hx hpx
      have h1 := rankENat_ne_zero_of_prime_torsion p hx hpx
      have h2 := rankENat_ne_zero_of_forall_nsmul_ne p hz
      rw [hr] at h1 h2
      have hj : j = 0 ∧ r = 1 := by
        split_ifs at h1 h2 <;> simp_all
      obtain ⟨rfl, rfl⟩ := hj
      exact hx (eq_zero_of_prime_smul_eq_zero_one p hr x hpx)
  have hfree : ∀ i, ∃ a : ℕ, Nonempty (cohomology PUnit.{1} X ∅ intCoeff.{u} i ≃ₗ[ℤ]
      (Fin a → ℤ)) := fun i => by
    obtain ⟨a, ⟨e⟩⟩ := exists_addEquiv_fin_of_prime_torsion (addGroupFG_of_moduleFinite (hfg i))
      (fun p hp => htor p hp i)
    exact ⟨a, ⟨e.toIntLinearEquiv⟩⟩
  obtain ⟨r, hr⟩ := h 2 Nat.prime_two
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨r, fun i => ?_⟩
  obtain ⟨a, ⟨e⟩⟩ := hfree i
  have ha := (rankENat_eq_of_addEquiv 2 e.toAddEquiv (htor 2 Nat.prime_two (i + 1))).symm.trans
    (hr i)
  rw [Nat.cast_inj] at ha
  subst ha
  exact ⟨e⟩

end Spheres

end TopComb.Cech
