module

public import TopComb.Cech.Orientation
public import TopComb.Cech.Bockstein

@[expose] public section

/-!
# Orientations with coefficients `ℤ` and `𝔽_p`

Bredon, *Introduction to Compact Transformation Groups*, Section IV.2 (p. 176), compares
orientations over different coefficient rings. Let `X` be a Hausdorff space that is locally
Euclidean of dimension `n`.

* `Cech.isOrientable_zmod_two`: `X` is `𝔽₂`-orientable (`Ȟⁿ(X⁺, X⁺ − U; 𝔽₂) ≅ 𝔽₂` has a unique
  generator).
* `Cech.reductionMap`: reduction mod a prime `p`, `Ȟⁱ(Y, A; ℤ) → Ȟⁱ(Y, A; 𝔽_p)`, natural for the
  restrictions (`Cech.reductionMap_restrictMap`); on the top group of a cell it is onto
  (`Cech.surjective_reductionMap_compactCohomology`, the Bockstein sequence and
  `Ȟⁿ⁺¹(X⁺, X⁺ − U; ℤ) = 0`) and sends generators to generators.
* `Cech.IsOrientable.zmod`: a `ℤ`-orientation reduces to an `𝔽_p`-orientation, so a connected
  `ℤ`-orientable `X` has `Ȟⁿ(X⁺, ∞; 𝔽_p) ≅ 𝔽_p` (`Cech.IsOrientable.nonempty_linearEquiv_zmod`).
* `Cech.IsOrientable.of_zmod`: for an odd prime `p`, an `𝔽_p`-orientation lifts to a
  `ℤ`-orientation: of the two generators `±g` of `Ȟⁿ(X⁺, X⁺ − U; ℤ)` exactly one reduces to
  `c • ε U` with `c ∈ {1, …, (p - 1)/2}`, and these choices are compatible.
* For connected `X` and an odd prime `p`: `X` is `ℤ`-orientable if and only if
  `Ȟⁿ(X⁺, ∞; 𝔽_p) ≠ 0` (`Cech.isOrientable_int_iff_nontrivial`); always
  `Ȟⁿ(X⁺, ∞; 𝔽₂) ≅ 𝔽₂` (`Cech.nonempty_linearEquiv_zmod_two`).
-/

noncomputable section

open Set Topology CategoryTheory
open scoped OnePoint

namespace TopComb.Cech

universe u v

/- The `ℤ`-module structure of a Čech cohomology group with integral coefficients is the one of
`ModuleCat`, the structure used by `Cech.IsOrientation`. -/
attribute [local instance 2000] ModuleCat.isModule

section Generators

variable {R : Type v} [CommRing R] {N N' : Type*} [AddCommGroup N] [Module R N]
  [AddCommGroup N'] [Module R N']

/-- **Bijective linear maps send generators to generators.** -/
theorem bijective_toSpanSingleton_map {g : N}
    (hg : Function.Bijective (LinearMap.toSpanSingleton R N g)) {f : N →ₗ[R] N'}
    (hf : Function.Bijective f) : Function.Bijective (LinearMap.toSpanSingleton R N' (f g)) := by
  have e : LinearMap.toSpanSingleton R N' (f g) = f ∘ₗ LinearMap.toSpanSingleton R N g :=
    LinearMap.ext fun r => by simp
  rw [e, LinearMap.coe_comp]
  exact hf.comp hg

/-- **The negative of a generator is a generator.** -/
theorem bijective_toSpanSingleton_neg {g : N}
    (hg : Function.Bijective (LinearMap.toSpanSingleton R N g)) :
    Function.Bijective (LinearMap.toSpanSingleton R N (-g)) := by
  have e : ⇑(LinearMap.toSpanSingleton R N (-g)) = LinearMap.toSpanSingleton R N g ∘ Neg.neg :=
    funext fun r => by simp [smul_neg, neg_smul]
  rw [e]
  exact hg.comp (Equiv.neg R).bijective

/-- **A generator of a module isomorphic to `ℤ`** goes to `±1`. -/
theorem linearEquiv_int_eq_one_or {N : Type*} [AddCommGroup N] [Module ℤ N] {e : N ≃ₗ[ℤ] ℤ}
    {g : N} (hg : Function.Bijective (LinearMap.toSpanSingleton ℤ N g)) : e g = 1 ∨ e g = -1 := by
  obtain ⟨r, hr⟩ := hg.2 (e.symm 1)
  have h := congrArg e hr
  simp only [LinearMap.toSpanSingleton_apply, map_smul, LinearEquiv.apply_symm_apply,
    smul_eq_mul] at h
  exact Int.eq_one_or_neg_one_of_mul_eq_one (mul_comm r (e g) ▸ h)

/-- **Generators of a module isomorphic to `ℤ`** agree up to sign. -/
theorem eq_or_eq_neg_of_bijective_toSpanSingleton {N : Type*} [AddCommGroup N] [Module ℤ N]
    (e : N ≃ₗ[ℤ] ℤ) {g h : N} (hg : Function.Bijective (LinearMap.toSpanSingleton ℤ N g))
    (hh : Function.Bijective (LinearMap.toSpanSingleton ℤ N h)) : h = g ∨ h = -g := by
  rcases linearEquiv_int_eq_one_or (e := e) hg with hg' | hg' <;>
    rcases linearEquiv_int_eq_one_or (e := e) hh with hh' | hh'
  · exact Or.inl (e.injective (hh'.trans hg'.symm))
  · exact Or.inr (e.injective (by rw [map_neg, hh', hg']))
  · exact Or.inr (e.injective (by rw [map_neg, hh', hg', neg_neg]))
  · exact Or.inl (e.injective (hh'.trans hg'.symm))

end Generators

section ModTwo

variable {X : Type u} [TopologicalSpace X] [T2Space X] {n : ℕ}

/-- **Every locally Euclidean space is `𝔽₂`-orientable** (Bredon, p. 176): for a Hausdorff space
`X` that is locally Euclidean of dimension `n`, the nonzero elements of the groups
`Ȟⁿ(X⁺, X⁺ − U; 𝔽₂) ≅ 𝔽₂` form an `𝔽₂`-orientation. -/
theorem isOrientable_zmod_two (hX : IsLocallyEuclidean n X) : IsOrientable (ZMod 2) n X := by
  have := hX.locallyCompactSpace
  let e := fun (U : Set X) (hU : IsOpenCell n U) =>
    (cellEquiv (Smith.fieldCoeff.{0, u} (ZMod 2)) hU).trans ULift.moduleEquiv
  have h2 : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
  refine ⟨fun U hU => (e U hU).symm 1, fun U hU => bijective_smul_linearEquiv_one (e U hU).symm,
    fun U U' hU hU' h => (e U' hU').injective ?_⟩
  rw [LinearEquiv.apply_symm_apply]
  refine h2 _ fun h0 => ?_
  rw [LinearEquiv.map_eq_zero_iff] at h0
  have h1 := (bijective_extendMap_of_isOpenCell _ hU hU' h).1 (h0.trans (map_zero _).symm)
  exact one_ne_zero ((e U hU).symm.map_eq_zero_iff.1 h1)

end ModTwo

section Reduction

variable (p : ℕ) [Fact p.Prime] {Y : Type u} [TopologicalSpace Y]

/-- **Reduction mod `p`** in Čech cohomology, `Ȟⁱ(Y, A; ℤ) → Ȟⁱ(Y, A; 𝔽_p)`, as a `ℤ`-linear map
to the abelian group `Ȟⁱ(Y, A; 𝔽_p)`: the coefficient map of `ℤ → ℤ_p` followed by the
identification of `Ȟⁱ(Y, A; ℤ_p)` with `Ȟⁱ(Y, A; 𝔽_p)` (`Cech.modCohomologyIso`). -/
def reductionLinearMap (A : Set Y) (i : ℕ) :
    cohomology PUnit.{1} Y A intCoeff.{u} i →ₗ[ℤ]
      (Smith.restrictModP p).obj (cohomology PUnit.{1} Y A (Smith.fieldCoeff.{0, u} (ZMod p)) i) :=
  (modCohomologyIso p .rel A i).inv.hom ∘ₗ (coefficientMap .rel A (reductionCoeff p) i).hom

/-- **Reduction mod `p`** in Čech cohomology, `Ȟⁱ(Y, A; ℤ) → Ȟⁱ(Y, A; 𝔽_p)`. -/
def reductionMap (A : Set Y) (i : ℕ) :
    cohomology PUnit.{1} Y A intCoeff.{u} i →+
      cohomology PUnit.{1} Y A (Smith.fieldCoeff.{0, u} (ZMod p)) i :=
  (reductionLinearMap p A i).toAddMonoidHom

theorem reductionMap_toSpanSingleton {A : Set Y} {i : ℕ}
    (x : cohomology PUnit.{1} Y A intCoeff.{u} i) (m : ℤ) :
    reductionMap p A i (LinearMap.toSpanSingleton ℤ _ x m) = (m : ZMod p) • reductionMap p A i x :=
  (reductionLinearMap p A i).map_smul' m x

/-- **Reduction mod `p` commutes with the restrictions.** -/
theorem reductionMap_restrictMap {A B : Set Y} (h : B ⊆ A) (i : ℕ)
    (x : cohomology PUnit.{1} Y A intCoeff.{u} i) :
    reductionMap p B i ((restrictMap intCoeff.{u} i h).hom x) =
      (restrictMap (Smith.fieldCoeff.{0, u} (ZMod p)) i h).hom (reductionMap p A i x) := by
  have h' : B ⊆ id ⁻¹' A := h
  have e₁ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (cohomologyMap_comp_coefficientMap (G := PUnit.{1}) (k := .rel) (g := reductionCoeff p)
      (n := i) continuous_id (punit_equivariant _) h')) x
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at e₁
  have e₂ : (modCohomologyIso p .rel A i).inv ≫ (Smith.restrictModP p).map
      (cohomologyMap .rel (Smith.fieldCoeff.{0, u} (ZMod p)) i continuous_id
        (punit_equivariant _) h') =
      cohomologyMap .rel (modCoeff.{u} p) i continuous_id (punit_equivariant _) h' ≫
        (modCohomologyIso p .rel B i).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact modCohomologyIso_naturality p (G := PUnit.{1}) (k := .rel) (n := i) continuous_id
      (punit_equivariant _) h'
  have e₃ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e₂)
    ((coefficientMap .rel A (reductionCoeff p) i).hom x)
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at e₃
  have e₄ := cohomologyMap_id_eq_cohomologyMapOfSubset intCoeff.{u} i h h'
  have e₅ := cohomologyMap_id_eq_cohomologyMapOfSubset (Smith.fieldCoeff.{0, u} (ZMod p)) i h h'
  simp only [restrictMap, ← e₄, ← e₅]
  exact (congrArg (modCohomologyIso p .rel B i).inv.hom e₁).trans e₃.symm

variable {X : Type u} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] {n : ℕ}

/-- **Reduction mod `p` is onto on the top group of a cell**: for an open `n`-cell `U` of a
locally compact Hausdorff space, `Ȟⁿ(X⁺, X⁺ − U; ℤ) → Ȟⁿ(X⁺, X⁺ − U; 𝔽_p)` is surjective (the
Bockstein sequence and `Ȟⁿ⁺¹(X⁺, X⁺ − U; ℤ) = 0`). -/
theorem surjective_reductionMap_compactCohomology {U : Set X} (hU : IsOpenCell n U) :
    Function.Surjective (reductionMap p (onePointCompl U) n) := by
  have hvan := subsingleton_compactCohomology intCoeff.{u} hU (i := n + 1) (by omega)
  have hsurj : Function.Surjective
      (coefficientMap (G := PUnit.{1}) .rel (onePointCompl U) (reductionCoeff p) n).hom :=
    fun y => (exact_coefficientMap_reduction_bockstein (G := PUnit.{1}) p .rel
      (onePointCompl U) n y).1 (Subsingleton.elim _ _)
  exact (modCohomologyIso p .rel (onePointCompl U) n).toLinearEquiv.symm.surjective.comp hsurj

/-- **Reduction mod `p` sends generators to generators**: a generator of
`Ȟⁿ(X⁺, X⁺ − U; ℤ) ≅ ℤ` reduces to a generator of `Ȟⁿ(X⁺, X⁺ − U; 𝔽_p) ≅ 𝔽_p`. -/
theorem bijective_smul_reductionMap {U : Set X} (hU : IsOpenCell n U)
    {g : compactCohomology X U intCoeff.{u} n}
    (hg : Function.Bijective (LinearMap.toSpanSingleton ℤ _ g)) :
    Function.Bijective fun r : ZMod p => r • reductionMap p (onePointCompl U) n g := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let e : ZMod p ≃ compactCohomology X U (Smith.fieldCoeff.{0, u} (ZMod p)) n :=
    ((cellEquiv (Smith.fieldCoeff.{0, u} (ZMod p)) hU).trans ULift.moduleEquiv).symm.toEquiv
  have hs : Function.Surjective fun r : ZMod p => r • reductionMap p (onePointCompl U) n g :=
    fun t => by
      obtain ⟨y, rfl⟩ := surjective_reductionMap_compactCohomology p hU t
      obtain ⟨m, rfl⟩ := hg.2 y
      exact ⟨(m : ZMod p), (reductionMap_toSpanSingleton p g m).symm⟩
  exact ⟨(Finite.injective_iff_surjective_of_equiv e).2 hs, hs⟩

end Reduction

section Lift

variable {X : Type u} [TopologicalSpace X] [T2Space X] {n : ℕ}

/-- **Reduction of a `ℤ`-orientation mod `p`** (Bredon, p. 176): for a prime `p`, a `ℤ`-orientable
Hausdorff space `X` that is locally Euclidean of dimension `n` is `𝔽_p`-orientable; the
reductions of the generators of a `ℤ`-orientation form an `𝔽_p`-orientation. -/
theorem IsOrientable.zmod (p : ℕ) [Fact p.Prime] (hX : IsLocallyEuclidean n X)
    (h : IsOrientable ℤ n X) : IsOrientable (ZMod p) n X := by
  have := hX.locallyCompactSpace
  obtain ⟨ε, hε⟩ := h
  refine ⟨fun U hU => reductionMap p (onePointCompl U) n (ε U hU),
    fun U hU => bijective_smul_reductionMap p hU (hε.bijective U hU), fun U U' hU hU' h => ?_⟩
  rw [extendMap, ← reductionMap_restrictMap]
  exact congrArg _ (hε.extendMap_eq U U' hU hU' h)

/-- **The top group mod `p` of a connected `ℤ`-orientable space** (Bredon, p. 176): a nonempty
connected Hausdorff, second countable, `ℤ`-orientable space `X` that is locally Euclidean of
dimension `n` has `Ȟⁿ(X⁺, ∞; 𝔽_p) ≅ 𝔽_p` for every prime `p`. -/
theorem IsOrientable.nonempty_linearEquiv_zmod [SecondCountableTopology X] [PreconnectedSpace X]
    [Nonempty X] (p : ℕ) [Fact p.Prime] (hX : IsLocallyEuclidean n X) (h : IsOrientable ℤ n X) :
    Nonempty (cohomology PUnit.{1} (OnePoint X) {∞} (Smith.fieldCoeff.{0, u} (ZMod p)) n ≃ₗ[ZMod p]
      ZMod p) :=
  (h.zmod p hX).nonempty_linearEquiv hX

/-- **The two halves of `𝔽_p`**: for `c ≠ 0`, one of `c`, `-c` has representative at most
`p / 2`. -/
theorem zmod_val_le_half_or_neg {p : ℕ} [NeZero p] (c : ZMod p) (hc : c ≠ 0) :
    c.val ≤ p / 2 ∨ (-c).val ≤ p / 2 := by
  simp only [ZMod.neg_val, hc, ↓reduceIte]
  have := ZMod.val_lt c
  omega

/-- **The two halves of `𝔽_p`**: for odd `p` and `c ≠ 0`, not both `c` and `-c` have
representatives at most `p / 2`. -/
theorem not_zmod_val_le_half_and_neg {p : ℕ} [NeZero p] (hp : p % 2 = 1) (c : ZMod p)
    (hc : c ≠ 0) : ¬ (c.val ≤ p / 2 ∧ (-c).val ≤ p / 2) := by
  simp only [ZMod.neg_val, hc, ↓reduceIte]
  have := ZMod.val_lt c
  omega

/-- **Lifting an `𝔽_p`-orientation to `ℤ`** (Bredon, p. 176): for an odd prime `p`, an
`𝔽_p`-orientable Hausdorff space `X` that is locally Euclidean of dimension `n` is
`ℤ`-orientable. For an `𝔽_p`-orientation `ε'`, of the two generators `±g` of
`Ȟⁿ(X⁺, X⁺ − U; ℤ) ≅ ℤ` exactly one reduces to `c • ε' U` with `c ∈ {1, …, (p - 1)/2}`; the
extensions between nested cells send generators to generators and respect these choices. -/
theorem IsOrientable.of_zmod (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (hX : IsLocallyEuclidean n X)
    (h : IsOrientable (ZMod p) n X) : IsOrientable ℤ n X := by
  have := hX.locallyCompactSpace
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hodd : p % 2 = 1 := ((Fact.out : p.Prime).eq_two_or_odd).resolve_left hp
  obtain ⟨ε', hε'⟩ := h
  let e := fun (U : Set X) (hU : IsOpenCell n U) =>
    (cellEquiv intCoeff.{u} hU).trans (ULift.moduleEquiv (R := ℤ))
  let c := fun (U : Set X) (hU : IsOpenCell n U) (x : compactCohomology X U intCoeff.{u} n) =>
    hε'.coord hU (reductionMap p (onePointCompl U) n x)
  have hc_neg : ∀ U hU x, c U hU (-x) = -c U hU x := fun U hU x => by
    simp only [c, map_neg]
  -- the reduction of a generator has a nonzero coordinate
  have hc_ne : ∀ U hU x, Function.Bijective (LinearMap.toSpanSingleton ℤ _ x) → c U hU x ≠ 0 :=
    fun U hU x hx h0 => by
      have hb := bijective_smul_reductionMap p hU hx
      have h0' := (hε'.coord hU).map_eq_zero_iff.1 h0
      have := hb.1 (a₁ := 0) (a₂ := 1) (by simp only [h0', smul_zero])
      exact zero_ne_one this
  let g₀ := fun (U : Set X) (hU : IsOpenCell n U) => (e U hU).symm 1
  have hg₀ : ∀ U hU, Function.Bijective (LinearMap.toSpanSingleton ℤ _ (g₀ U hU)) :=
    fun U hU => bijective_smul_linearEquiv_one (e U hU).symm
  classical
  let ε := fun (U : Set X) (hU : IsOpenCell n U) =>
    if (c U hU (g₀ U hU)).val ≤ p / 2 then g₀ U hU else -g₀ U hU
  have hε : ∀ U hU, Function.Bijective (LinearMap.toSpanSingleton ℤ _ (ε U hU)) := fun U hU => by
    simp only [ε]
    split_ifs
    · exact hg₀ U hU
    · exact bijective_toSpanSingleton_neg (hg₀ U hU)
  have hεc : ∀ U hU, (c U hU (ε U hU)).val ≤ p / 2 := fun U hU => by
    simp only [ε]
    split_ifs with h₁
    · exact h₁
    · rw [hc_neg]
      exact (zmod_val_le_half_or_neg _ (hc_ne U hU _ (hg₀ U hU))).resolve_left h₁
  refine ⟨ε, hε, fun U U' hU hU' hUU' => ?_⟩
  have hb := bijective_toSpanSingleton_map (hε U hU)
    (bijective_extendMap_of_isOpenCell _ hU hU' hUU')
  rcases eq_or_eq_neg_of_bijective_toSpanSingleton (e U' hU') (hε U' hU') hb with h₁ | h₁
  · exact h₁
  · exfalso
    have hcc : c U' hU' ((extendMap _ n hUU').hom (ε U hU)) = c U hU (ε U hU) := by
      simp only [c]
      rw [← hε'.coord_extendMap hU hU' hUU', extendMap, extendMap,
        ← reductionMap_restrictMap]
    rw [h₁, hc_neg] at hcc
    refine not_zmod_val_le_half_and_neg hodd (c U' hU' (ε U' hU')) (hc_ne U' hU' _ (hε U' hU'))
      ⟨hεc U' hU', ?_⟩
    rw [hcc]
    exact hεc U hU

end Lift

section TopGroup

variable {X : Type u} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [PreconnectedSpace X] {n : ℕ}

/-- **`ℤ`-orientability from the top group mod an odd prime** (Bredon, p. 176): a connected
Hausdorff, second countable space `X` that is locally Euclidean of dimension `n` with
`Ȟⁿ(X⁺, ∞; 𝔽_p) ≠ 0` for an odd prime `p` is `ℤ`-orientable. -/
theorem isOrientable_int_of_nontrivial (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (hX : IsLocallyEuclidean n X)
    [Nontrivial (cohomology PUnit.{1} (OnePoint X) {∞} (Smith.fieldCoeff.{0, u} (ZMod p)) n)] :
    IsOrientable ℤ n X :=
  (isOrientable_of_nontrivial hX).of_zmod p hp hX

/-- **`ℤ`-orientability and the top group mod an odd prime** (Bredon, p. 176): a nonempty
connected Hausdorff, second countable space `X` that is locally Euclidean of dimension `n` is
`ℤ`-orientable if and only if `Ȟⁿ(X⁺, ∞; 𝔽_p) ≠ 0`, for every odd prime `p`. -/
theorem isOrientable_int_iff_nontrivial [Nonempty X] (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (hX : IsLocallyEuclidean n X) :
    IsOrientable ℤ n X ↔
      Nontrivial (cohomology PUnit.{1} (OnePoint X) {∞} (Smith.fieldCoeff.{0, u} (ZMod p)) n) := by
  refine ⟨fun h => ?_, fun h => isOrientable_int_of_nontrivial p hp hX⟩
  obtain ⟨e⟩ := h.nonempty_linearEquiv_zmod p hX
  exact e.symm.injective.nontrivial

/-- **The top group mod `2`** (Bredon, p. 176): a nonempty connected Hausdorff, second countable
space `X` that is locally Euclidean of dimension `n` has `Ȟⁿ(X⁺, ∞; 𝔽₂) ≅ 𝔽₂`. -/
theorem nonempty_linearEquiv_zmod_two [Nonempty X] (hX : IsLocallyEuclidean n X) :
    Nonempty (cohomology PUnit.{1} (OnePoint X) {∞} (Smith.fieldCoeff.{0, u} (ZMod 2)) n ≃ₗ[ZMod 2]
      ZMod 2) :=
  (isOrientable_zmod_two hX).nonempty_linearEquiv hX

end TopGroup

end TopComb.Cech
