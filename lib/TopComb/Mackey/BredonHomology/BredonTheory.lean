module

public import TopComb.Mackey.BredonHomology.PairSequence
public import TopComb.Mackey.BredonHomology.Discrete
public import TopComb.Mackey.BredonHomology.Theory

/-!
# Bredon homology and cohomology are ordinary equivariant theories

For a finite group `G` and a Mackey functor `M`, the Bredon homology groups `H_*(X, A; M)` and the
Bredon cohomology groups `H^*(X, A; M)`, extended by zero to negative degrees, are ordinary
equivariant homology and cohomology theories on pairs of `G`-spaces, in the sense of T. tom Dieck,
*Transformation Groups*, de Gruyter 1987, II (9.1) (p. 163 and Exercise 1 of (9.16)):
`MackeyFunctor.bredonHomologyTheory`, `MackeyFunctor.isOrdinary_bredonHomologyTheory`,
`MackeyFunctor.bredonCohomologyTheory`, `MackeyFunctor.isOrdinary_bredonCohomologyTheory`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MulAction Opposite

namespace TopComb

universe u w

/-- A sequence of functors indexed by `ℕ`, extended by zero to `ℤ`. -/
def extendFunctorsByZero {C : Type*} [Category* C] (F : ℕ → C ⥤ ModuleCat.{w} ℤ) :
    ℤ → C ⥤ ModuleCat.{w} ℤ
  | Int.ofNat n => F n
  | Int.negSucc _ => (Functor.const C).obj (ModuleCat.of ℤ PUnit)

instance {C : Type*} [Category* C] (F : ℕ → C ⥤ ModuleCat.{w} ℤ) (n : ℕ) (X : C) :
    Subsingleton ((extendFunctorsByZero F (Int.negSucc n)).obj X) :=
  inferInstanceAs (Subsingleton PUnit)

theorem subsingleton_punit : Subsingleton PUnit.{w + 1} := inferInstance

theorem exact_of_subsingleton {A B C : Type*} [Zero C] [Nonempty A] (hB : Subsingleton B)
    (hC : Subsingleton C) (f : A → B) (g : B → C) : Function.Exact f g := fun _ =>
  ⟨fun _ => ⟨Classical.arbitrary A, Subsingleton.elim _ _⟩, fun _ => Subsingleton.elim _ _⟩

theorem exact_of_surjective {A B C : Type*} [Zero C] (hC : Subsingleton C) (f : A → B)
    (g : B → C) (h : Function.Surjective f) : Function.Exact f g := fun b =>
  ⟨fun _ => h b, fun _ => Subsingleton.elim _ _⟩

theorem exact_of_injective {A B C : Type*} [AddCommGroup B] [AddCommGroup C] (f : A → B)
    (g : B →+ C) (a₀ : A) (hf : ∀ a, f a = 0) (h : Function.Injective g) :
    Function.Exact f g := fun b =>
  ⟨fun hb => ⟨a₀, (hf _).trans (h (hb.trans (map_zero g).symm)).symm⟩, by
    rintro ⟨a, rfl⟩
    rw [hf, map_zero]⟩

variable {G : Type u} [Group G]

namespace MackeyFunctor

variable (M : MackeyFunctor.{u, u, u} G)

theorem exact_bredonHomology_sub (n : ℕ) (P : GSpacePair G) :
    Function.Exact ((M.bredonδ n).app P)
      ((M.bredonHomology n).map ((GSpacePair.subToSpace G).app P)) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((M.shortExact_bredonSequence P).homology_exact₁ (n + 1) n rfl)

theorem exact_bredonHomology_space (n : ℕ) (P : GSpacePair G) :
    Function.Exact ((M.bredonHomology n).map ((GSpacePair.subToSpace G).app P))
      ((M.bredonHomology n).map ((GSpacePair.spaceToPair G).app P)) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((M.shortExact_bredonSequence P).homology_exact₂ n)

theorem exact_bredonHomology_pair (n : ℕ) (P : GSpacePair G) :
    Function.Exact ((M.bredonHomology (n + 1)).map ((GSpacePair.spaceToPair G).app P))
      ((M.bredonδ n).app P) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((M.shortExact_bredonSequence P).homology_exact₃ (n + 1) n rfl)

theorem surjective_bredonHomology_zero (P : GSpacePair G) :
    Function.Surjective ((M.bredonHomology 0).map ((GSpacePair.spaceToPair G).app P)) := by
  have h : Epi ((M.bredonSequence P).g.f 0) :=
    ((HomologicalComplex.shortExact_iff_degreewise_shortExact _).1
      (M.shortExact_bredonSequence P) 0).epi_g
  exact (ModuleCat.epi_iff_surjective _).1
    (HomologicalComplex.epi_homologyMap_of_epi_of_not_rel (M.bredonSequence P).g 0 (by simp))

theorem exact_bredonCohomology_pair (n : ℕ) (P : GSpacePair G) :
    Function.Exact ((M.bredonCoδ n).app (op P))
      ((M.bredonCohomology (n + 1)).map ((GSpacePair.spaceToPair G).app P).op) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((M.shortExact_bredonCosequence P).homology_exact₁ n (n + 1) rfl)

theorem exact_bredonCohomology_space (n : ℕ) (P : GSpacePair G) :
    Function.Exact ((M.bredonCohomology n).map ((GSpacePair.spaceToPair G).app P).op)
      ((M.bredonCohomology n).map ((GSpacePair.subToSpace G).app P).op) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((M.shortExact_bredonCosequence P).homology_exact₂ n)

theorem exact_bredonCohomology_sub (n : ℕ) (P : GSpacePair G) :
    Function.Exact ((M.bredonCohomology n).map ((GSpacePair.subToSpace G).app P).op)
      ((M.bredonCoδ n).app (op P)) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((M.shortExact_bredonCosequence P).homology_exact₃ n (n + 1) rfl)

theorem injective_bredonCohomology_zero (P : GSpacePair G) :
    Function.Injective ((M.bredonCohomology 0).map ((GSpacePair.spaceToPair G).app P).op) := by
  have h : Mono ((M.bredonCosequence P).f.f 0) :=
    ((HomologicalComplex.shortExact_iff_degreewise_shortExact _).1
      (M.shortExact_bredonCosequence P) 0).mono_f
  exact (ModuleCat.mono_iff_injective _).1
    (HomologicalComplex.mono_homologyMap_of_mono_of_not_rel (M.bredonCosequence P).f 0 (by simp))

/-- The connecting homomorphisms of Bredon homology in all integral degrees. -/
def bredonδInt : ∀ q : ℤ, extendFunctorsByZero M.bredonHomology (q + 1) ⟶
    GSpacePair.absSub G ⋙ extendFunctorsByZero M.bredonHomology q
  | Int.ofNat n => M.bredonδ n
  | Int.negSucc _ => 0

/-- The connecting homomorphisms of Bredon cohomology in all integral degrees. -/
def bredonCoδInt : ∀ q : ℤ, (GSpacePair.absSub G).op ⋙ extendFunctorsByZero M.bredonCohomology q ⟶
    extendFunctorsByZero M.bredonCohomology (q + 1)
  | Int.ofNat n => M.bredonCoδ n
  | Int.negSucc _ => 0

variable [Finite G]

/-- **Bredon homology is an equivariant homology theory** (tom Dieck, *Transformation Groups*, II
p. 163): the groups `H_n(X, A; M)`, extended by zero to negative degrees. -/
def bredonHomologyTheory : EquivariantHomologyTheory.{u, u + 1} G where
  h := extendFunctorsByZero M.bredonHomology
  δ := M.bredonδInt
  exact_sub
    | Int.ofNat n, P => M.exact_bredonHomology_sub n P
    | Int.negSucc _, _ => exact_of_subsingleton subsingleton_punit subsingleton_punit _ _
  exact_space
    | Int.ofNat n, P => M.exact_bredonHomology_space n P
    | Int.negSucc _, _ => exact_of_subsingleton subsingleton_punit subsingleton_punit _ _
  exact_pair
    | Int.ofNat n, P => M.exact_bredonHomology_pair n P
    | Int.negSucc 0, P => exact_of_surjective subsingleton_punit _ _
        (M.surjective_bredonHomology_zero P)
    | Int.negSucc (_ + 1), _ => exact_of_subsingleton subsingleton_punit subsingleton_punit _ _
  homotopy q _ _ _ _ H := match q with
    | Int.ofNat n => M.bredonHomology_map_eq H n
    | Int.negSucc _ => rfl
  excision
    | Int.ofNat n, P, A, hA, h => (ConcreteCategory.isIso_iff_bijective _).1
        (M.isIso_bredonHomology_excision P A hA h n)
    | Int.negSucc _, _, _, _, _ => Function.bijective_id

/-- **Bredon cohomology is an equivariant cohomology theory** (tom Dieck, *Transformation Groups*,
II (9.5)): the groups `H^n(X, A; M)`, extended by zero to negative degrees. -/
def bredonCohomologyTheory : EquivariantCohomologyTheory.{u, u + 1} G where
  h := extendFunctorsByZero M.bredonCohomology
  δ := M.bredonCoδInt
  exact_pair
    | Int.ofNat n, P => M.exact_bredonCohomology_pair n P
    | Int.negSucc 0, P => exact_of_injective _
        ((M.bredonCohomology 0).map ((GSpacePair.spaceToPair G).app P).op).hom.toAddMonoidHom
        PUnit.unit (fun _ => rfl) (M.injective_bredonCohomology_zero P)
    | Int.negSucc (_ + 1), _ => exact_of_subsingleton subsingleton_punit subsingleton_punit _ _
  exact_space
    | Int.ofNat n, P => M.exact_bredonCohomology_space n P
    | Int.negSucc _, _ => exact_of_subsingleton subsingleton_punit subsingleton_punit _ _
  exact_sub
    | Int.ofNat n, P => M.exact_bredonCohomology_sub n P
    | Int.negSucc _, _ => fun _ =>
      ⟨fun _ => ⟨0, Subsingleton.elim (α := PUnit) _ _⟩, fun _ => rfl⟩
  homotopy q _ _ _ _ H := match q with
    | Int.ofNat n => M.bredonCohomology_map_eq H n
    | Int.negSucc _ => rfl
  excision
    | Int.ofNat n, P, A, hA, h => (ConcreteCategory.isIso_iff_bijective _).1
        (M.isIso_bredonCohomology_excision P A hA h n)
    | Int.negSucc _, _, _, _, _ => Function.bijective_id

instance (Y : Type u) [MulAction G Y] :
    DiscreteTopology (GSpacePair.discrete (G := G) Y).carrier :=
  ⟨rfl⟩

/-- **Bredon homology is ordinary**: `H_q(G/H; M) = 0` for `q ≠ 0`. -/
theorem isOrdinary_bredonHomologyTheory : M.bredonHomologyTheory.IsOrdinary
  | Int.ofNat 0, _, hq => absurd rfl hq
  | Int.ofNat (n + 1), H, _ =>
    ModuleCat.subsingleton_of_isZero (M.isZero_bredonHomology_discrete
      (GSpacePair.discrete (G ⧸ H)) n)
  | Int.negSucc _, _, _ => subsingleton_punit

/-- **Bredon cohomology is ordinary**: `H^q(G/H; M) = 0` for `q ≠ 0`. -/
theorem isOrdinary_bredonCohomologyTheory : M.bredonCohomologyTheory.IsOrdinary
  | Int.ofNat 0, _, hq => absurd rfl hq
  | Int.ofNat (n + 1), H, _ =>
    ModuleCat.subsingleton_of_isZero (M.isZero_bredonCohomology_discrete
      (GSpacePair.discrete (G ⧸ H)) n)
  | Int.negSucc _, _, _ => inferInstanceAs (Subsingleton PUnit)

end MackeyFunctor

end TopComb
