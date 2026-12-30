module

public import TopComb.GroupTheory.CentralExtensionCommutator
public import TopComb.GroupTheory.CentralExtensionHomology

/-!
# The order of the homology modulo a prime

Let `p` be a prime number.

* `card_groupHomology_zmod`: if `Hⁿ(G; 𝔽_p)` is finite, then `H_n(G; 𝔽_p)` has the same order;
* `nonempty_homology_addEquiv_zmod`: if `H_n(X; ℤ) = 0` and `p` annihilates `H_{n+1}(X; ℤ)`,
  then `H_{n+1}(X; ℤ) ≅ H_{n+1}(X; 𝔽_p)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology TauCeti

namespace TopComb

variable (p : ℕ) [Fact p.Prime]

/-- A vector space over a finite field with a finite dual space has the order of the dual space. -/
theorem card_eq_card_dual (k V : Type*) [Field k] [Finite k] [AddCommGroup V] [Module k V]
    [Finite (Module.Dual k V)] : Nat.card V = Nat.card (Module.Dual k V) := by
  have : Finite (Module.Dual k (Module.Dual k V)) := DFunLike.finite _
  have : Finite V := Finite.of_injective (Module.Dual.eval k V)
    ((injective_iff_map_eq_zero _).2 fun x hx =>
      (Module.forall_dual_apply_eq_zero_iff k x).1 fun f => LinearMap.congr_fun hx f)
  have h1 := Module.natCard_eq_pow_finrank (K := k) (V := V)
  have h2 := Module.natCard_eq_pow_finrank (K := k) (V := Module.Dual k V)
  rw [h1, h2, Subspace.dual_finrank_eq]

/-- Over the field with `p` elements the homology of a group in degree `n` has the order of the
cohomology in degree `n`, if the latter is finite. -/
theorem card_groupHomology_zmod (G : Type) [Group G] (n : ℕ)
    [Finite (groupCohomology (Rep.trivial (ZMod p) G (ZMod p)) n)] :
    Nat.card (groupHomology (Rep.trivial (ZMod p) G (ZMod p)) n) =
      Nat.card (groupCohomology (Rep.trivial (ZMod p) G (ZMod p)) n) := by
  let k := ZMod p
  let B := TopCat.of (classifyingSpace G)
  let H := ((singularHomologyFunctor (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).obj B
  let e1 : B.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n ≃
      groupCohomology (Rep.trivial (ZMod p) G (ZMod p)) n :=
    (classifyingSpaceSingularCohomologyIsoGroupCohomology k G k n).toLinearEquiv.toEquiv
  let e2 : B.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n ≃ Module.Dual k H :=
    (B.singularKroneckerEquivOfProjectiveHomology (ModuleCat.of k k) (ModuleCat.of k k)
      n).toEquiv.trans ModuleCat.homEquiv
  let e3 : H ≃ groupHomology (Rep.trivial (ZMod p) G (ZMod p)) n :=
    (classifyingSpaceSingularHomologyIsoGroupHomology k G n).toLinearEquiv.toEquiv
  have : Finite (Module.Dual k H) := Finite.of_equiv _ (e1.symm.trans e2)
  rw [← Nat.card_congr e3, card_eq_card_dual k H, ← Nat.card_congr (e1.symm.trans e2)]

/-- If `H_n(X; ℤ) = 0` and `p` annihilates `H_{n+1}(X; ℤ)`, then the reduction modulo `p` is
an isomorphism from `H_{n+1}(X; ℤ)` to `H_{n+1}(X; 𝔽_p)`. -/
theorem nonempty_homology_addEquiv_zmod {X : TopCat.{0}} {n : ℕ}
    (h0 : IsZero (((singularChains ℤ).obj X).homology n))
    (hp : ∀ x : ((singularChains ℤ).obj X).homology (n + 1), p • x = 0) :
    Nonempty (((singularChains ℤ).obj X).homology (n + 1) ≃+
      ((singularChains (ZMod p)).obj X).homology (n + 1)) := by
  let G := ModuleCat.restrictScalars.{0} (Int.castRingHom (ZMod p))
  have : ∀ T : Type, PreservesColimitsOfShape (Discrete T) G := fun _ => ⟨inferInstance⟩
  let e := G.singularHomologyFunctorObjCompIso (ModuleCat.of (ZMod p) (ZMod p)) (n + 1)
  let l : G.obj (ModuleCat.of (ZMod p) (ZMod p)) ≅ ModuleCat.of ℤ (ULift.{0} (ZMod p)) :=
    LinearEquiv.toModuleIso (X₁ := G.obj (ModuleCat.of (ZMod p) (ZMod p)))
      (AddEquiv.ulift.symm : ZMod p ≃+ ULift.{0} (ZMod p)).toIntLinearEquiv
  let e' := (e ≪≫ (singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).mapIso l).app X
  let i := (Cohomology.liftIntIso (n + 1)).app X
  have hS := zmodCoefficientSequence_shortExact.{0} p
  let r := ((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).map
    (zmodCoefficientSequence.{0} p).g).app X
  have hsurj : Function.Surjective r.hom := by
    intro y
    refine (ShortComplex.moduleCat_exact_iff _).1
      (X.singularHomology_exact_coefficient₃ hS (n + 1) n) y ?_
    have h1 : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X) :=
      IsZero.of_iso h0 ((Cohomology.liftIntIso n).app X)
    exact (ModuleCat.isZero_iff_subsingleton.1 h1).elim _ _
  have hinj : Function.Injective r.hom := by
    refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
    obtain ⟨x, hx⟩ : ∃ x : Cohomology.homologyWith (ModuleCat.of ℤ (ULift.{0} ℤ)) (n + 1) X,
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).map
          (zmodCoefficientSequence.{0} p).f).app X).hom x = y :=
      (ShortComplex.moduleCat_exact_iff _).1
        (X.singularHomology_exact_coefficient₂ hS (n + 1)) y hy
    have hm := X.singularHomologyFunctor_map_zmodCoefficientSequence_f_app p (n + 1)
    rw [hm, LinearMap.lsmul_apply] at hx
    have h2 : p • x = y :=
      ((natCast_zsmul _ p).symm.trans (int_smul_eq_zsmul _ _ _).symm).trans hx
    rw [← h2]
    apply i.toLinearEquiv.injective
    rw [map_nsmul, map_zero]
    exact hp _
  exact ⟨i.toLinearEquiv.toAddEquiv.symm.trans
    ((LinearEquiv.ofBijective r.hom ⟨hinj, hsurj⟩).toAddEquiv.trans
      e'.toLinearEquiv.toAddEquiv.symm)⟩

end TopComb
