module

public import TopComb.EquivariantGoreskyMacPherson.TopDegree
public import TopComb.Arrangement.OrlikSolomonAlgebra.StableHomology
public import TopComb.Nerve.UpperFiber

/-!
# Intervals of geometric lattices: vanishing and freeness

* `TopComb.EquivariantGM.nonempty_augCellHomology_prod_equiv_dual`: the reduced homology groups of
  the order complexes of a partially ordered set and of its dual are isomorphic, up to a summand.
* `TopComb.EquivariantGM.nonempty_augCellCohomology_equiv_hom`: if the reduced integral homology of
  a simplicial set is free, then its reduced cohomology with coefficients in `N` consists of the
  homomorphisms from the reduced homology to `N`.
* `TopComb.EquivariantGM.upperInterval_homology`: if the dual of `L` is a geometric lattice and the
  interval `[x, ⊤]` has rank `r`, then the reduced integral homology of `Δ(x, ⊤)` is free, finitely
  generated, and zero in the degrees different from `r - 2`.
* `TopComb.EquivariantGM.subsingleton_upperInterval_cohomology`,
  `TopComb.EquivariantGM.free_upperInterval_cohomology`: the consequences for the cohomology.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Limits HomologicalComplex SSet Opposite Module TauCeti
open scoped Simplicial

namespace TopComb.EquivariantGM

section Dual

variable (R : Type) [CommRing R] (N : Type) [AddCommGroup N] [Module R N]

/-- **The order complexes of a partially ordered set and of its dual** have the same reduced
homology, up to a summand `N`. -/
theorem nonempty_augCellHomology_prod_equiv_dual (P : Type) [PartialOrder P] (d : ℤ) :
    Nonempty ((augCellHomology R N (nerve P) d × N) ≃ₗ[R]
      (augCellHomology R N (nerve Pᵒᵈ) d × N)) := by
  classical
  have key : Nonempty (augCellHomology R N (nerve P) d ≃ₗ[R] augCellHomology R N (nerve Pᵒᵈ) d) →
      Nonempty ((augCellHomology R N (nerve P) d × N) ≃ₗ[R]
        (augCellHomology R N (nerve Pᵒᵈ) d × N)) :=
    fun ⟨e⟩ => ⟨e.prodCongr (LinearEquiv.refl R N)⟩
  rcases isEmpty_or_nonempty P with hP | hP
  · have : IsEmpty ((nerve P) _⦋0⦌) := ⟨fun s => hP.elim (s.obj 0)⟩
    have : IsEmpty ((nerve Pᵒᵈ) _⦋0⦌) := ⟨fun s => hP.elim (OrderDual.ofDual (s.obj 0))⟩
    by_cases hd : d = -1
    · subst hd
      obtain ⟨e₁⟩ := nonempty_augCellHomology_neg_one_equiv R N (nerve P)
      obtain ⟨e₂⟩ := nonempty_augCellHomology_neg_one_equiv R N (nerve Pᵒᵈ)
      exact key ⟨e₁.trans e₂.symm⟩
    · have := subsingleton_augCellHomology_of_isEmpty R N (nerve P) hd
      have := subsingleton_augCellHomology_of_isEmpty R N (nerve Pᵒᵈ) hd
      exact key ⟨LinearEquiv.ofSubsingleton _ _⟩
  have h₁ : Nonempty ((nerve P) _⦋0⦌) := ⟨nerveEquiv.symm hP.some⟩
  have h₂ : Nonempty ((nerve Pᵒᵈ) _⦋0⦌) := ⟨nerveEquiv.symm (OrderDual.toDual hP.some)⟩
  by_cases hd : d < -1
  · have := subsingleton_augCellHomology_of_lt R N (nerve P) hd
    have := subsingleton_augCellHomology_of_lt R N (nerve Pᵒᵈ) hd
    exact key ⟨LinearEquiv.ofSubsingleton _ _⟩
  by_cases hd1 : d = -1
  · subst hd1
    have := subsingleton_augCellHomology_neg_one R N (nerve P)
    have := subsingleton_augCellHomology_neg_one R N (nerve Pᵒᵈ)
    exact key ⟨LinearEquiv.ofSubsingleton _ _⟩
  obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le (a := d) (by omega)
  let φ : SSet.toTop.obj (nerve P) ≃ₜ SSet.toTop.obj (nerve Pᵒᵈ) :=
    (posetNerveRealizationHomeomorph P).trans ((Nerve.orderComplexDualHomeomorph P).trans
      (posetNerveRealizationHomeomorph Pᵒᵈ).symm)
  have e := (φ.toHomotopyEquiv.singularHomologyIso (ModuleCat.of R N) q).toLinearEquiv
  cases q with
  | zero =>
    obtain ⟨f₁⟩ := nonempty_augCellHomology_zero_equiv R N (nerve P)
    obtain ⟨f₂⟩ := nonempty_augCellHomology_zero_equiv R N (nerve Pᵒᵈ)
    exact ⟨f₁.symm.trans (e.trans f₂)⟩
  | succ q =>
    obtain ⟨f₁⟩ := nonempty_augCellHomology_succ_equiv R N (nerve P) q
    obtain ⟨f₂⟩ := nonempty_augCellHomology_succ_equiv R N (nerve Pᵒᵈ) q
    exact key ⟨f₁.trans (e.trans f₂.symm)⟩

/-- **Reduced cohomology and reduced homology**: if the reduced integral homology groups are free,
then `H̃ᵈ(X; N) ≅ Hom(H̃_d(X; ℤ), N)`. -/
theorem nonempty_augCellCohomology_equiv_hom (X : SSet.{0})
    (h : ∀ d, Module.Free ℤ (augCellHomology ℤ ℤ X d)) (d : ℤ) :
    Nonempty (augCellCohomology R N X d ≃ₗ[R] (augCellHomology ℤ ℤ X d →+ N)) := by
  by_cases hd : d < -1
  · have := subsingleton_augCellCohomology_of_lt R N X hd
    have := subsingleton_augCellHomology_of_lt ℤ ℤ X hd
    have : Subsingleton (augCellHomology ℤ ℤ X d →+ N) := ⟨fun f g => AddMonoidHom.ext fun x => by
      rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (a := d + 1) (by omega)
  have hP : ∀ i, Module.Projective ℤ ((augCellChains ℤ ℤ X).X i) := fun i =>
    have := free_augCellChains_X (k := ℤ) X i
    Module.Projective.of_free
  have h' : ∀ m : ℕ, Module.Free ℤ ((augCellChains ℤ ℤ X).homology m) := fun m =>
    have := h ((m : ℤ) - 1)
    Module.Free.of_equiv (augCellHomologyNatEquiv ℤ ℤ X (d := (m : ℤ) - 1) (n := m) (by ring))
  have hb : Function.Bijective (homEvaluation R N (augCellChains ℤ ℤ X) n) := by
    cases n with
    | zero => exact ⟨injective_homEvaluation_zero, surjective_homEvaluation⟩
    | succ m =>
      have := h' m
      exact ⟨injective_homEvaluation_succ, surjective_homEvaluation⟩
  let e := augCellHomologyNatEquiv ℤ ℤ X hn
  exact ⟨augCellCohomologyNatEquiv R N X hn ≪≫ₗ
    ((homologyMapIso (homAugCellChainsIso R N X) n).symm.toLinearEquiv ≪≫ₗ
      (LinearEquiv.ofBijective _ hb ≪≫ₗ
        LinearEquiv.ofBijective _ (bijective_precompAdd R N e.toAddEquiv)))⟩

end Dual

/-- A finitely generated summand of a free module over a principal ideal domain: if
`A ⊕ R ≅ Rᵏ ⊕ R`, then `A` is free of rank `k`. -/
theorem free_of_prod_equiv {R A : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [AddCommGroup A] [Module R A] {k : ℕ} (e : (A × R) ≃ₗ[R] (Fin k → R) × R) :
    Module.Free R A ∧ Module.Finite R A ∧ (k = 0 → Subsingleton A) := by
  have hfin : Module.Finite R A := Module.Finite.of_surjective
    (LinearMap.fst R A R ∘ₗ e.symm.toLinearMap)
    (Function.Surjective.comp (g := Prod.fst) Prod.fst_surjective e.symm.surjective)
  let f : A →ₗ[R] (Fin k → R) × R := e.toLinearMap ∘ₗ LinearMap.inl R A R
  have hf : Function.Injective f := e.injective.comp LinearMap.inl_injective
  have hfree : Module.Free R A := Module.Free.of_equiv (LinearEquiv.ofInjective f hf).symm
  refine ⟨hfree, hfin, fun hk => ?_⟩
  have h := e.finrank_eq
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_fin_fun, hk] at h
  exact (Module.finrank_zero_iff (R := R)).1 (Nat.add_right_cancel h)

section Interval

variable {L : Type} [Lattice L] [BoundedOrder L] [Finite L] [IsCoatomistic L]
  [IsLowerModularLattice L]

/-- The open interval above `x`, with the reversed order, is an open interval of the dual. -/
def upperIntervalDual (x : L) : (Ioo x ⊤)ᵒᵈ ≃o Ioo (⊥ : Lᵒᵈ) (OrderDual.toDual x) where
  toFun b := ⟨OrderDual.toDual (OrderDual.ofDual b).1, (OrderDual.ofDual b).2.2,
    (OrderDual.ofDual b).2.1⟩
  invFun b := OrderDual.toDual ⟨OrderDual.ofDual b.1, b.2.2, b.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- **The homology of the upper intervals of the dual of a geometric lattice.** If the interval
`[x, ⊤]` has rank `r > 0`, then the reduced integral homology of the open interval is free and
finitely generated, and it is zero in the degrees different from `r - 2`. -/
theorem upperInterval_homology {x : L} (hx : x < ⊤) {r : ℕ}
    (hr : Order.height (OrderDual.toDual x) = r) (d : ℤ) :
    Module.Free ℤ (augCellHomology ℤ ℤ (nerve (Ioo x ⊤)) d) ∧
      Module.Finite ℤ (augCellHomology ℤ ℤ (nerve (Ioo x ⊤)) d) ∧
      (d ≠ r - 2 → Subsingleton (augCellHomology ℤ ℤ (nerve (Ioo x ⊤)) d)) := by
  classical
  have := Fintype.ofFinite Lᵒᵈ
  let _ : LocallyFiniteOrder Lᵒᵈ := Fintype.toLocallyFiniteOrder
  have hx' : OrderDual.toDual x ≠ ⊥ := fun h => hx.ne (congrArg OrderDual.ofDual h)
  obtain ⟨e₁⟩ := nonempty_augCellHomology_Ioo_prod_equiv ℤ hx' hr d
  obtain ⟨e₂⟩ := nonempty_augCellHomology_prod_equiv_dual ℤ ℤ (Ioo x ⊤) d
  let e₃ := augCellHomologyNerveEquiv ℤ ℤ (upperIntervalDual x) d
  obtain ⟨h₁, h₂, h₃⟩ := free_of_prod_equiv
    (e₂.trans ((e₃.prodCongr (LinearEquiv.refl ℤ ℤ)).trans e₁))
  exact ⟨h₁, h₂, fun hd => h₃ (ite_eq_right hd)⟩

/-- The reduced cohomology of the upper intervals vanishes in the degrees different from `r - 2`. -/
theorem subsingleton_upperInterval_cohomology (R : Type) [CommRing R] (N : Type) [AddCommGroup N]
    [Module R N] {x : L} (hx : x < ⊤) {r : ℕ} (hr : Order.height (OrderDual.toDual x) = r) {d : ℤ}
    (hd : d ≠ r - 2) : Subsingleton (augCellCohomology R N (nerve (Ioo x ⊤)) d) := by
  obtain ⟨e⟩ := nonempty_augCellCohomology_equiv_hom R N (nerve (Ioo x ⊤))
    (fun d => (upperInterval_homology hx hr d).1) d
  have := (upperInterval_homology hx hr d).2.2 hd
  have : Subsingleton (augCellHomology ℤ ℤ (nerve (Ioo x ⊤)) d →+ N) :=
    ⟨fun f g => AddMonoidHom.ext fun z => by rw [Subsingleton.elim z 0, map_zero, map_zero]⟩
  exact e.injective.subsingleton

/-- The reduced integral cohomology of the upper intervals is free. -/
theorem free_upperInterval_cohomology {x : L} (hx : x < ⊤) {r : ℕ}
    (hr : Order.height (OrderDual.toDual x) = r) (d : ℤ) :
    Module.Free ℤ (augCellCohomology ℤ ℤ (nerve (Ioo x ⊤)) d) := by
  obtain ⟨e⟩ := nonempty_augCellCohomology_equiv_hom ℤ ℤ (nerve (Ioo x ⊤))
    (fun d => (upperInterval_homology hx hr d).1) d
  have := (upperInterval_homology hx hr d).1
  have := (upperInterval_homology hx hr d).2.1
  let H := augCellHomology ℤ ℤ (nerve (Ioo x ⊤)) d
  have : Module.Free ℤ (H →ₗ[ℤ] ℤ) :=
    Module.Free.of_basis (Module.finBasis ℤ H).dualBasis
  let f : (H →ₗ[ℤ] ℤ) ≃+ (H →+ ℤ) :=
    { toFun := LinearMap.toAddMonoidHom
      invFun := linearOfAdd
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  exact Module.Free.of_equiv (linearEquivOfAdd (f.trans e.symm.toAddEquiv))

end Interval

end TopComb.EquivariantGM
