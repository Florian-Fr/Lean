module

public import TopComb.SerreGeneralGroups.FilteredPages
public import TopComb.SerreSecondPage.Pages

/-!
# Convergence of the spectral sequence

Let `π : E → B` be a map of simplicial sets and `P = (E, Z)` a pair. The cohomology `Hⁿ(P; k)` has
the decreasing filtration by the submodules `F^p Hⁿ` of the classes of the cocycles that vanish on
the simplices over the simplices of dimension less than `p` in the base
(`TopComb.skeletalFiltration`), with `F⁰ Hⁿ = Hⁿ` and `F^{n + 1} Hⁿ = 0`. For `r ≥ n + 2` the module
`E_r^{p,q}`, `p + q = n`, is isomorphic to `F^p Hⁿ / F^{p + 1} Hⁿ`
(`TopComb.exists_pageEquiv_filtrationQuotient`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex

namespace TopComb

variable {k : Type} [CommRing k] {P : SSetPair.{0}} {B : SSet.{0}} {π : P.right ⟶ B}

variable (k π) in
/-- The submodule `F^p Hⁿ(P; k)` of the classes of the cocycles in `F^p`. -/
def skeletalFiltration (p n : ℕ) : Submodule k ((relCochains k P).homology n) where
  carrier := {w | ∃ z : relCocycles k P n, VanishesOn (stageSub π p) z.1 ∧ relClass k P n z = w}
  add_mem' := by
    rintro _ _ ⟨z, hz, rfl⟩ ⟨z', hz', rfl⟩
    exact ⟨z + z', hz.add hz', map_add _ _ _⟩
  zero_mem' := ⟨0, fun _ _ ↦ rfl, map_zero _⟩
  smul_mem' := by
    rintro r _ ⟨z, hz, rfl⟩
    exact ⟨r • z, hz.smul r, map_smul _ _ _⟩

theorem mem_skeletalFiltration {p n : ℕ} {w : (relCochains k P).homology n} :
    w ∈ skeletalFiltration k π p n ↔
      ∃ z : relCocycles k P n, VanishesOn (stageSub π p) z.1 ∧ relClass k P n z = w := Iff.rfl

theorem skeletalFiltration_anti (n : ℕ) : Antitone fun p ↦ skeletalFiltration k π p n :=
  fun _ _ h _ ⟨z, hz, hw⟩ ↦ ⟨z, hz.mono (stageSub_mono h), hw⟩

theorem skeletalFiltration_zero (n : ℕ) : skeletalFiltration k π 0 n = ⊤ :=
  eq_top_iff.2 fun w _ ↦ by
    obtain ⟨z, rfl⟩ := surjective_relClass w
    exact ⟨z, vanishesOn_stageSub_zero z.2.1, rfl⟩

theorem skeletalFiltration_eq_bot {p n : ℕ} (h : n < p) : skeletalFiltration k π p n = ⊥ :=
  eq_bot_iff.2 fun w ⟨z, hz, hw⟩ ↦ by
    rw [← hw, show z = 0 from Subtype.ext (eq_zero_of_vanishesOn_stageSub h hz), map_zero]
    exact zero_mem _

variable (k π) in
/-- **Convergence.** For `r ≥ n + 2` and `p + q = n` there is an isomorphism of `E_r^{p,q}` with
`F^p Hⁿ / F^{p + 1} Hⁿ`. An element `x ∈ F^p` of degree `n` with `d x ∈ F^{p + r}` is a cocycle, and
the isomorphism maps the element `φ x` of `E_r^{p,q}` that it represents to its class. -/
theorem exists_pageEquiv_filtrationQuotient {p q n r : ℕ} (hn : p + q = n) (hr : n + 2 ≤ r) :
    ∃ (φ : filteredCochains k π r p n →ₗ[k] ((skeletalTower k π).spectralSequence.page r
        (by omega)).X ((p : ℤ), (q : ℤ)))
      (ε : ((skeletalTower k π).spectralSequence.page r (by omega)).X ((p : ℤ), (q : ℤ)) ≃ₗ[k]
        (skeletalFiltration k π p n ⧸
          (skeletalFiltration k π (p + 1) n).submoduleOf (skeletalFiltration k π p n))),
      Function.Surjective φ ∧ ∀ x (z : skeletalFiltration k π p n),
        (∃ hx, relClass k P n ⟨x.1, hx⟩ = z) → ε (φ x) = Submodule.Quotient.mk z := by
  obtain ⟨φ, hφ, hφ₀, -⟩ := exists_filteredPageHom k π r (by omega)
  have hn' : q + p = n := (add_comm q p).trans hn
  have hz (x : filteredCochains k π r p n) : x.1 ∈ relCocycles k P n :=
    ⟨vanishesOn_pairSub x.2.1, eq_zero_of_vanishesOn_stageSub (by omega) x.2.2⟩
  let c : filteredCochains k π r p n →ₗ[k] skeletalFiltration k π p n :=
    { toFun := fun x ↦ ⟨relClass k P n ⟨x.1, hz x⟩, ⟨x.1, hz x⟩, x.2.1, rfl⟩
      map_add' := fun x y ↦ Subtype.ext (map_add (relClass k P n) ⟨x.1, hz x⟩ ⟨y.1, hz y⟩)
      map_smul' := fun a x ↦ Subtype.ext (map_smul (relClass k P n) a ⟨x.1, hz x⟩) }
  have hc : Function.Surjective c := by
    rintro ⟨w, z, hz, rfl⟩
    exact ⟨⟨z.1, hz, by rw [z.2.2]; exact fun _ _ ↦ rfl⟩, rfl⟩
  let N := (skeletalFiltration k π (p + 1) n).submoduleOf (skeletalFiltration k π p n)
  obtain ⟨ε, hε⟩ := exists_linearEquiv_of_ker_eq (φ p q n hn') (N.mkQ ∘ₗ c) (hφ p q n hn')
    (N.mkQ_surjective.comp hc) fun x ↦ by
      rw [hφ₀, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      have h₀ : p + 1 - r = 0 := by omega
      rw [h₀]
      constructor
      · rintro ⟨y, hy, h⟩
        have hy' : simplexCobd _ n y = 0 := by
          have h₁ : simplexCobd _ n (x.1 - y) = 0 := by
            cases n with
            | zero => rw [show x.1 - y = 0 from h, map_zero]
            | succ n =>
              obtain ⟨w, -, h⟩ := h
              rw [← h, simplexCobd_simplexCobd]
          rwa [map_sub, (hz x).2, zero_sub, neg_eq_zero] at h₁
        refine ⟨⟨y, vanishesOn_pairSub hy, hy'⟩, hy, ?_⟩
        refine ((relClass_eq_iff _ _).2 ?_).symm
        cases n with
        | zero => exact h
        | succ n =>
          obtain ⟨w, hw, h⟩ := h
          exact ⟨w, vanishesOn_pairSub hw, h⟩
      · rintro ⟨y, hy, h⟩
        refine ⟨y.1, hy, ?_⟩
        have h₁ := (relClass_eq_iff _ _).1 h.symm
        cases n with
        | zero => exact h₁
        | succ n =>
          obtain ⟨w, hw, h₁⟩ := h₁
          exact ⟨w, vanishesOn_stageSub_zero hw, h₁⟩
  refine ⟨φ p q n hn', ε, hφ p q n hn', fun x z ⟨hx, h⟩ ↦ (hε x).trans ?_⟩
  exact congrArg N.mkQ (show c x = z from Subtype.ext h)

end TopComb
