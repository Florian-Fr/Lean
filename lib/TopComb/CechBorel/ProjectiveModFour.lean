module

public import TopComb.CechBorel.ProjectiveFixedSet
public import TopComb.Cech.InvolutionParity.CoefficientSequence

/-!
# Cohomology projective spaces with coefficients `ℤ₄`

If `X ∼₂ Pʰ(n)` with `h ≥ 1` and `n ≥ 2`, then `Ȟⁿ(X; ℤ₄) ≅ ℤ₄`
(`TopComb.Cech.IsCohomologyProjectiveSpace.nonempty_addEquiv_modFour`). This is the first statement
of Theorem VII.3.3 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic
Press, 1972), p. 384. The proof is the exact sequence of the coefficients `0 → ℤ₂ → ℤ₄ → ℤ₂ → 0`.
-/

@[expose] public section

noncomputable section

open CategoryTheory DirectSum

universe u

namespace TopComb.Cech

attribute [local instance 2000] ModuleCat.instLinear

/-- **The coefficients `ℤ₄`** as an abelian group. -/
abbrev fourCoeff : ModuleCat.{u} ℤ :=
  ModuleCat.of ℤ (ULift.{u} (ZMod 4))

/-- **The inclusion of the coefficients** `ℤ₂ → ℤ₄`, `x ↦ 2x`. -/
def twoToFour : modCoeff.{u} 2 ⟶ fourCoeff.{u} :=
  ModuleCat.ofHom (AddMonoidHom.mk' (fun x : ULift.{u} (ZMod 2) =>
    (⟨2 * (x.down.val : ZMod 4)⟩ : ULift.{u} (ZMod 4))) fun x y => ULift.ext
      ((by decide : ∀ a b : ZMod 2, (2 * ((a + b).val : ZMod 4)) = 2 * a.val + 2 * b.val)
        x.down y.down)).toIntLinearMap

/-- **The reduction of the coefficients** `ℤ₄ → ℤ₂`. -/
def fourToTwo : fourCoeff.{u} ⟶ modCoeff.{u} 2 :=
  ModuleCat.ofHom (AddMonoidHom.mk' (fun x : ULift.{u} (ZMod 4) =>
    (⟨(x.down.val : ZMod 2)⟩ : ULift.{u} (ZMod 2))) fun x y => ULift.ext
      ((by decide : ∀ a b : ZMod 4, (((a + b).val : ℕ) : ZMod 2) = a.val + b.val)
        x.down y.down)).toIntLinearMap

/-- **The coefficient sequence** `0 → ℤ₂ → ℤ₄ → ℤ₂ → 0`. -/
def fourShortComplex : ShortComplex (ModuleCat.{u} ℤ) :=
  ShortComplex.mk twoToFour.{u} fourToTwo.{u} (by
    ext (x : ULift.{u} (ZMod 2))
    exact (by decide : ∀ a : ZMod 2, ((2 * (a.val : ZMod 4)).val : ZMod 2) = 0) x.down)

/-- **The coefficient sequence is short exact.** -/
theorem fourShortComplex_shortExact : fourShortComplex.{u}.ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    intro (x : ULift.{u} (ZMod 4)) hx
    obtain ⟨c, hc⟩ := (by decide : ∀ a : ZMod 4, (a.val : ZMod 2) = 0 →
      ∃ c : ZMod 2, 2 * (c.val : ZMod 4) = a) x.down (congrArg ULift.down hx)
    exact ⟨(⟨c⟩ : ULift.{u} (ZMod 2)), ULift.ext hc⟩
  · rw [ModuleCat.mono_iff_injective]
    intro (x : ULift.{u} (ZMod 2)) (y : ULift.{u} (ZMod 2)) hxy
    exact ULift.ext ((by decide : ∀ a b : ZMod 2,
      2 * (a.val : ZMod 4) = 2 * (b.val : ZMod 4) → a = b) x.down y.down (congrArg ULift.down hxy))
  · rw [ModuleCat.epi_iff_surjective]
    intro (y : ULift.{u} (ZMod 2))
    obtain ⟨c, hc⟩ := (by decide : ∀ b : ZMod 2, ∃ a : ZMod 4, (a.val : ZMod 2) = b) y.down
    exact ⟨(⟨c⟩ : ULift.{u} (ZMod 4)), ULift.ext hc⟩

/-- Reduction followed by the inclusion is multiplication by `2` on `ℤ₄`. -/
theorem fourToTwo_comp_twoToFour : fourToTwo.{u} ≫ twoToFour.{u} = 2 • 𝟙 (fourCoeff.{u}) := by
  ext (x : ULift.{u} (ZMod 4))
  exact (by decide : ∀ a : ZMod 4, 2 * (((a.val : ZMod 2)).val : ZMod 4) = 2 • a) x.down

/-- An extension of a group of order `2` by a group of order `2` in which twice a class is the
image of its reduction is cyclic of order `4`. -/
theorem nonempty_addEquiv_zmod_four {V E W : Type*} [AddCommGroup V] [AddCommGroup E]
    [AddCommGroup W] {f : V →+ E} {g : E →+ W} {f' : W →+ E} (hf : Function.Injective f)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (hf' : Function.Injective f')
    (hgf : ∀ x, f' (g x) = 2 • x) (hV : Nat.card V = 2) (hW : Nat.card W = 2) :
    Nonempty (E ≃+ ZMod 4) := by
  have hcard : Nat.card E = 4 := by
    have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup g.ker
    have h2 : Nat.card (E ⧸ g.ker) = 2 :=
      (Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective g hg).toEquiv).trans hW
    have h3 : g.ker = f.range := by
      ext x
      exact hfg x
    have h4 : Nat.card g.ker = 2 := by
      rw [h3]
      exact (Nat.card_congr (AddMonoidHom.ofInjective hf).toEquiv).symm.trans hV
    rw [h1, h2, h4]
  have : Finite W := Nat.finite_of_card_ne_zero (by omega)
  have hnt : Nontrivial W := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  obtain ⟨y, rfl⟩ := hg w
  have h2y : 2 • y ≠ 0 := fun h => hw (hf' (by rw [hgf, h, map_zero]))
  have hord : addOrderOf y = 4 := by
    have h1 : addOrderOf y ∣ 2 ^ (1 + 1) := by
      have := addOrderOf_dvd_natCard y
      rwa [hcard] at this
    exact addOrderOf_eq_prime_pow (p := 2) (n := 1) h2y (addOrderOf_dvd_iff_nsmul_eq_zero.1 h1)
  have : Finite E := Nat.finite_of_card_ne_zero (by omega)
  have hcyc : IsAddCyclic E := isAddCyclic_of_addOrderOf_eq_card y (hord.trans hcard.symm)
  exact ⟨addEquivOfAddCyclicCardEq (hcard.trans (Nat.card_zmod 4).symm)⟩

/-- **The first statement of Theorem VII.3.3** (Bredon, *Introduction to Compact Transformation
Groups*, p. 384): if `X ∼₂ Pʰ(n)` with `h ≥ 1` and `n ≥ 2`, then `Ȟⁿ(X; ℤ₄) ≅ ℤ₄`. -/
theorem IsCohomologyProjectiveSpace.nonempty_addEquiv_modFour {X : Type u} [TopologicalSpace X]
    {h n : ℕ} (hh : 1 ≤ h) (hn : 2 ≤ n) (hP : IsCohomologyProjectiveSpace (ZMod 2) X h n) :
    Nonempty (cohomology PUnit.{1} X ∅ (fourCoeff.{u}) n ≃+ ZMod 4) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨a, ha⟩ := hP
  have hiso : ∀ i, CohomologyGroup (ZMod 2) X i ≃+ cohomology PUnit.{1} X ∅ (modCoeff.{u} 2) i :=
    fun i => (modCohomologyIso 2 .rel (∅ : Set X) i).toLinearEquiv.toAddEquiv
  have hsub : ∀ i, (∀ j ≤ h, i ≠ j * (m + 1)) →
      Subsingleton (cohomology PUnit.{1} X ∅ (modCoeff.{u} 2) i) := fun i hi =>
    have := CechBorel.subsingleton_of_bijective_powers ha.bijective hi
    (hiso i).symm.toEquiv.subsingleton
  have hcard : Nat.card (cohomology PUnit.{1} X ∅ (modCoeff.{u} 2) (m + 1)) = 2 := by
    have h1 := CechBorel.finrank_cohomologyGroup_eq_one ⟨a, ha⟩ hh (by omega)
    have h2 : Module.Finite (ZMod 2) (CohomologyGroup (ZMod 2) X (m + 1)) :=
      Module.finite_of_finrank_eq_succ h1
    rw [← Nat.card_congr (hiso (m + 1)).toEquiv, Module.natCard_eq_pow_finrank (K := ZMod 2), h1,
      Nat.card_zmod, pow_one]
  have hS := fourShortComplex_shortExact.{u}
  have h0 := hsub m fun j _ hj => by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · omega
    · have := Nat.le_mul_of_pos_left (m + 1) hj0
      omega
  have h1 := hsub (m + 1 + 1) fun j _ hj => by
    rcases Nat.lt_or_ge j 2 with hj2 | hj2
    · interval_cases j <;> omega
    · have := Nat.mul_le_mul_right (m + 1) hj2
      omega
  have hinj : Function.Injective
      (coefficientMap (G := PUnit.{1}) .rel (∅ : Set X) twoToFour.{u} (m + 1)).hom := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨y, rfl⟩ := (exact_connecting_coefficientMap_f (G := PUnit.{1}) hS .rel
      (∅ : Set X) m x).1 hx
    exact (congrArg _ (h0.elim y 0)).trans (map_zero _)
  refine nonempty_addEquiv_zmod_four
    (f := (coefficientMap (G := PUnit.{1}) .rel (∅ : Set X)
      twoToFour.{u} (m + 1)).hom.toAddMonoidHom)
    (g := (coefficientMap (G := PUnit.{1}) .rel (∅ : Set X)
      fourToTwo.{u} (m + 1)).hom.toAddMonoidHom)
    (f' := (coefficientMap (G := PUnit.{1}) .rel (∅ : Set X)
      twoToFour.{u} (m + 1)).hom.toAddMonoidHom)
    hinj (exact_coefficientMap_f_g (G := PUnit.{1}) hS .rel (∅ : Set X) (m + 1))
    (fun y => (exact_coefficientMap_g_connecting (G := PUnit.{1}) hS .rel (∅ : Set X)
      (m + 1) y).1 (h1.elim _ _)) hinj (fun x => ?_) hcard hcard
  have h2 := ConcreteCategory.congr_hom ((coefficientMap_comp (G := PUnit.{1}) .rel (∅ : Set X)
    (m + 1) fourToTwo.{u} twoToFour.{u}).symm.trans ((congrArg (fun g =>
      coefficientMap (G := PUnit.{1}) .rel (∅ : Set X) g (m + 1)) fourToTwo_comp_twoToFour).trans
        (coefficientMap_nsmul_id 2))) x
  exact h2

end TopComb.Cech
