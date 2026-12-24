module

public import TopComb.AlexanderSpanier.StageComparison
public import TopComb.Cech.AlexanderSpanierConnecting
public import Mathlib.Algebra.FiveLemma

/-!
# Maps of pairs that induce isomorphisms in Čech cohomology

Consequences of the comparison of Čech with Alexander–Spanier cohomology
(`TopComb.Cech.equivAlexanderSpanier`).

* `TopComb.Cech.bijective_cohomologyMap_iff`: a continuous map induces a bijection in Čech
  cohomology if and only if it does so in Alexander–Spanier cohomology;
* `TopComb.Cech.bijective_cohomologyMap_pair`: **the five lemma for closed pairs**: a map
  `(X, A) → (Y, B)` of closed pairs whose maps `X → Y` and `A → B` induce bijections in the degrees
  `≤ n` induces a bijection `Ȟⁿ(Y, B; M) → Ȟⁿ(X, A; M)`. No separation property is assumed;
* `TopComb.Cech.cohomologyMap_eq_of_homotopy_pair`: homotopic maps of pairs `(X, A) → (Y, B)`, `A`
  closed, induce the same map, for all topological spaces;
* `TopComb.Cech.bijective_cohomologyMap_snd_pair`: products of closed pairs with a space `E` such
  that the projections `E × Z → Z` induce isomorphisms;
* `TopComb.Cech.bijective_cohomologyMap_stage_snd`: **products with the stages of Milnor's
  join**: for the join `E_N` of `N + 1` copies of a topological group `G`, for every topological
  space `Z` and every module `M`, the projection `E_N × Z → Z` induces a bijection
  `Ȟ^q(Z; M) → Ȟ^q(E_N × Z; M)` for `q < N`; `TopComb.Cech.bijective_cohomologyMap_stage_snd_pair`
  is the form for closed pairs.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Function TopComb.CechBorel TopComb.Cech.GCovering

namespace TopComb.Cech

universe u v

attribute [-instance] PUnit.instSMul_mathlib
attribute [local instance 2000] Prod.mulAction Cech.GCovering.instMulActionVertex

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {R : Type v} [CommRing R]
  {A : Set X} {B : Set Y} {M : ModuleCat.{max u v} R} {n : ℕ}

/-- **The map in Čech cohomology** `f^* : Ȟⁿ(Y; M) → Ȟⁿ(X; M)` of a continuous map `f : X → Y`. -/
abbrev cechCohomologyMap (f : C(X, Y)) (M : ModuleCat.{max u v} R) (n : ℕ) :
    Cech.cohomology PUnit.{1} Y ∅ M n ⟶ Cech.cohomology PUnit.{1} X ∅ M n :=
  Cech.cohomologyMap .rel M n f.continuous (fun _ _ => rfl) (empty_subset _)

/-- A continuous map induces a bijection in Čech cohomology if and only if it induces a bijection in
Alexander–Spanier cohomology. -/
theorem bijective_cohomologyMap_iff (f : C(X, Y)) :
    Bijective (cechCohomologyMap f M n).hom ↔
      Bijective (AlexanderSpanier.map (M := M) (n := n) R f) := by
  have h : (equivAlexanderSpanier M n X) ∘ (cechCohomologyMap f M n).hom =
      AlexanderSpanier.map R f ∘ equivAlexanderSpanier M n Y :=
    funext fun y => equivAlexanderSpanier_naturality f y
  rw [← Bijective.of_comp_iff' (equivAlexanderSpanier M n X).bijective, h,
    Bijective.of_comp_iff _ (equivAlexanderSpanier M n Y).bijective]

/-- The map of a map of pairs, in the form of the Čech–Borel cohomology of the trivial group. -/
abbrev tupleMap (f : C(X, Y)) {D : Set X} {D' : Set Y} (M : ModuleCat.{max u v} R) (n : ℕ)
    (hD : D ⊆ f ⁻¹' D') (hAB : A ⊆ f ⁻¹' B) : tupleCech D' B M n ⟶ tupleCech D A M n :=
  CechBorel.cohomologyInMap (MonoidHom.id PUnit.{1}) f.continuous (fun _ _ => rfl) hD hAB
    (CoeffHom.id (trivialCoeff PUnit.{1} M)) n

theorem tupleMap_congr {f g : C(X, Y)} (h : f = g) {D : Set X} {D' : Set Y}
    (hD : D ⊆ f ⁻¹' D') (hAB : A ⊆ f ⁻¹' B) (hD' : D ⊆ g ⁻¹' D') (hAB' : A ⊆ g ⁻¹' B) :
    tupleMap f M n hD hAB = tupleMap g M n hD' hAB' := by
  subst h
  rfl

theorem bijective_tupleMap_iff (f : C(X, Y)) (hAB : A ⊆ f ⁻¹' B) :
    Bijective (tupleMap (D := univ) (D' := univ) f M n (subset_univ _) hAB).hom ↔
      Bijective (Cech.cohomologyMap (G := PUnit.{1}) .rel M n f.continuous (fun _ _ => rfl)
        hAB).hom := by
  have h := congrArg (fun g => ⇑(ModuleCat.Hom.hom g))
    (trivialGroupIso_naturality (M := M) f.continuous hAB n)
  replace h : (trivialGroupIso A M n).toLinearEquiv ∘
      (tupleMap (D := univ) (D' := univ) f M n (subset_univ _) hAB).hom =
      (Cech.cohomologyMap (G := PUnit.{1}) .rel M n f.continuous (fun _ _ => rfl) hAB).hom ∘
        (trivialGroupIso B M n).toLinearEquiv := h
  rw [← Bijective.of_comp_iff' (trivialGroupIso A M n).toLinearEquiv.bijective, h,
    Bijective.of_comp_iff _ (trivialGroupIso B M n).toLinearEquiv.bijective]

/-- **The groups of a closed subset** are those of the subspace, for the maps of maps of pairs. -/
theorem bijective_tupleMap_restrict_iff (hA : IsClosed A) (hB : IsClosed B) (f : C(X, Y))
    (hAB : A ⊆ f ⁻¹' B) (fA : C(A, B)) (hfA : ∀ a, (fA a).1 = f a.1) :
    Bijective (tupleMap (A := ∅) (B := ∅) f M n hAB (empty_subset _)).hom ↔
      Bijective (AlexanderSpanier.map (M := M) (n := n) R fA) := by
  rw [← bijective_cohomologyMap_iff, ← bijective_tupleMap_iff]
  have hfA' : (subspaceIncl B).comp fA = f.comp (subspaceIncl A) := ContinuousMap.ext hfA
  have h₁ := CechBorel.cohomologyInMap_comp (α := MonoidHom.id PUnit.{1})
    (β := MonoidHom.id PUnit.{1})
    (f := (Subtype.val : A → X)) (f' := f) continuous_subtype_val (fun _ _ => rfl) f.continuous
    (fun _ _ => rfl) (f.comp (subspaceIncl A)).continuous
    (fun _ _ => rfl) (A := univ) (B := ∅) (A' := A) (B' := ∅) (A'' := B)
    (B'' := ∅) (fun x _ => x.2) (empty_subset _) hAB (empty_subset _) (fun x _ => hAB x.2)
    (empty_subset _) (CoeffHom.id (trivialCoeff PUnit.{1} M))
    (CoeffHom.id (trivialCoeff PUnit.{1} M)) n
  have h₂ := CechBorel.cohomologyInMap_comp (α := MonoidHom.id PUnit.{1})
    (β := MonoidHom.id PUnit.{1})
    (f := fA) (f' := (Subtype.val : B → Y)) fA.continuous (fun _ _ => rfl) continuous_subtype_val
    (fun _ _ => rfl) ((subspaceIncl B).comp fA).continuous
    (fun _ _ => rfl) (A := univ) (B := ∅) (A' := univ) (B' := ∅)
    (A'' := B) (B'' := ∅) (fun x _ => trivial) (empty_subset _) (fun x _ => x.2) (empty_subset _)
    (fun x _ => (fA x).2) (empty_subset _) (CoeffHom.id (trivialCoeff PUnit.{1} M))
    (CoeffHom.id (trivialCoeff PUnit.{1} M)) n
  have h : (restrictTuple A M n).hom ∘ (tupleMap (A := ∅) (B := ∅) f M n hAB (empty_subset _)).hom =
      (tupleMap (A := ∅) (B := ∅) (D := univ) (D' := univ) fA M n (subset_univ _)
        (empty_subset _)).hom ∘ (restrictTuple B M n).hom := by
    refine (congrArg (fun g => ⇑(ModuleCat.Hom.hom g)) h₁.symm).trans
      (Eq.trans ?_ (congrArg (fun g => ⇑(ModuleCat.Hom.hom g)) h₂))
    exact congrArg (fun g => ⇑(ModuleCat.Hom.hom g))
      (tupleMap_congr hfA'.symm (A := ∅) (B := ∅) (M := M) (n := n) (D := univ) (D' := B)
        (fun x _ => hAB x.2) (empty_subset _) (fun x _ => (fA x).2) (empty_subset _))
  rw [← Bijective.of_comp_iff' (bijective_restrictTuple hA), h,
    Bijective.of_comp_iff _ (bijective_restrictTuple hB)]

/-- **Degree zero**: the map `Ȟ⁰(X, A; M) → Ȟ⁰(X; M)` is injective. -/
theorem injective_restrict_zero (A : Set X) :
    Injective (cohomologyInRestrict (trivialCoeff PUnit.{1} M) 0 (subset_refl univ)
      (empty_subset A)).hom := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨φ, h⟩ := exists_represents (subset_univ A) x
  have h' := h.comap continuous_id (subset_refl univ) (empty_subset A) (subset_univ ∅)
  rw [show (_ : _ ⟶ _) = _ from cohomologyInMap_eq_restrict (ρ := trivialCoeff PUnit.{1} M)
    (n := 0) (subset_refl univ) (empty_subset A), hx] at h'
  obtain ⟨𝒱, ψ, hψ₀, hψ, -⟩ := h'.exists_eq_coboundary
  refine h.eq_zero hψ₀ hψ fun _ _ _ => ?_
  rw [hψ₀ rfl]
  rfl

section FiveLemma

variable (f : C(X, Y)) (hAB : A ⊆ f ⁻¹' B)

/-- The maps of a map of pairs commute with the restrictions. -/
theorem tupleMap_restrict {D₀ A₀ : Set X} {D A : Set X} {D₀' B₀ : Set Y} {D' B : Set Y}
    (hD : D ⊆ f ⁻¹' D') (hAB : A ⊆ f ⁻¹' B) (hD₀ : D₀ ⊆ f ⁻¹' D₀') (hAB₀ : A₀ ⊆ f ⁻¹' B₀)
    (h₁ : D₀ ⊆ D) (h₂ : A₀ ⊆ A) (h₁' : D₀' ⊆ D') (h₂' : B₀ ⊆ B) (x : tupleCech D' B M n) :
    (cohomologyInRestrict (trivialCoeff PUnit.{1} M) n h₁ h₂).hom
        ((tupleMap f M n hD hAB).hom x) =
      (tupleMap f M n hD₀ hAB₀).hom
        ((cohomologyInRestrict (trivialCoeff PUnit.{1} M) n h₁' h₂').hom x) :=
  (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (cohomologyInRestrict_naturality
    (α := MonoidHom.id PUnit.{1}) f.continuous (fun _ _ => rfl) hD hAB hD₀ hAB₀
      (CoeffHom.id (trivialCoeff PUnit.{1} M)) h₁ h₂ h₁' h₂' n)) x).symm

/-- The maps of a map of pairs commute with the connecting maps. -/
theorem tupleMap_connecting (x : tupleCech B ∅ M n) :
    (tupleConnecting A M n).hom ((tupleMap (A := ∅) (B := ∅) f M n hAB (empty_subset _)).hom x) =
      (tupleMap f M (n + 1) (subset_univ _) hAB).hom ((tupleConnecting B M n).hom x) :=
  (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (cohomologyInConnecting_naturality
    (α := MonoidHom.id PUnit.{1}) f.continuous (fun _ _ => rfl) (subset_univ _) hAB
      (empty_subset _) (CoeffHom.id (trivialCoeff PUnit.{1} M)) (subset_univ A) (empty_subset A)
      (smul_subset_of_subsingleton A) (subset_univ B) (empty_subset B)
      (smul_subset_of_subsingleton B) n)) x).symm

/-- **The five lemma for pairs of subsets**: if a map `f : (X, A) → (Y, B)` induces bijections of
the groups of `X, Y` and of `A, B` in the degrees `≤ n`, it induces a bijection of the relative
groups in degree `n`. -/
theorem bijective_tupleMap_pair
    (hX : ∀ k ≤ n, Bijective (tupleMap (A := ∅) (B := ∅) (D := univ) (D' := univ) f M k
      (subset_univ _) (empty_subset _)).hom)
    (hA : ∀ k ≤ n, Bijective (tupleMap (A := ∅) (B := ∅) f M k hAB (empty_subset _)).hom) :
    Bijective (tupleMap (D := univ) (D' := univ) f M n (subset_univ _) hAB).hom := by
  have sq : ∀ k, (cohomologyInRestrict (trivialCoeff PUnit.{1} M) k (subset_univ A)
      (subset_refl ∅)).hom ∘ₗ (tupleMap (A := ∅) (B := ∅) (D := univ) (D' := univ) f M k
        (subset_univ _) (empty_subset _)).hom = (tupleMap (A := ∅) (B := ∅) f M k hAB
          (empty_subset _)).hom ∘ₗ (cohomologyInRestrict (trivialCoeff PUnit.{1} M) k
            (subset_univ B) (subset_refl ∅)).hom := fun k =>
    LinearMap.ext fun x => tupleMap_restrict f _ _ _ _ _ _ _ _ x
  have sq' : (cohomologyInRestrict (trivialCoeff PUnit.{1} M) n (subset_refl univ)
      (empty_subset A)).hom ∘ₗ (tupleMap (D := univ) (D' := univ) f M n (subset_univ _) hAB).hom =
        (tupleMap (A := ∅) (B := ∅) (D := univ) (D' := univ) f M n (subset_univ _)
          (empty_subset _)).hom ∘ₗ (cohomologyInRestrict (trivialCoeff PUnit.{1} M) n
            (subset_refl univ) (empty_subset B)).hom :=
    LinearMap.ext fun x => tupleMap_restrict f _ _ _ _ _ _ _ _ x
  have ex₁ := CechBorel.exact_pair₂ (trivialCoeff PUnit.{1} M) (smul_subset_of_subsingleton A) n
  have ex₂ := CechBorel.exact_pair₂ (trivialCoeff PUnit.{1} M) (smul_subset_of_subsingleton B) n
  cases n with
  | zero =>
    refine ⟨?_, fun y => ?_⟩
    · refine Injective.of_comp (f := (cohomologyInRestrict (trivialCoeff PUnit.{1} M) 0
        (subset_refl univ) (empty_subset A)).hom) ?_
      rw [← LinearMap.coe_comp, sq', LinearMap.coe_comp]
      exact (hX 0 le_rfl).1.comp (injective_restrict_zero B)
    · obtain ⟨z, hz⟩ := (hX 0 le_rfl).2 ((cohomologyInRestrict (trivialCoeff PUnit.{1} M) 0
        (subset_refl univ) (empty_subset A)).hom y)
      have hz' : (cohomologyInRestrict (trivialCoeff PUnit.{1} M) 0 (subset_univ B)
          (subset_refl ∅)).hom z = 0 := by
        refine (hA 0 le_rfl).1 ((LinearMap.congr_fun (sq 0) z).symm.trans ?_)
        rw [map_zero, LinearMap.comp_apply, hz]
        exact ex₁.apply_apply_eq_zero y
      obtain ⟨x, rfl⟩ := (ex₂ z).1 hz'
      exact ⟨x, injective_restrict_zero A ((LinearMap.congr_fun sq' x).trans hz)⟩
  | succ n =>
    exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
      _ _ _ _ _ _ _ _ _ _ _ _ _ (sq n)
      (LinearMap.ext fun x => tupleMap_connecting f hAB x) sq' (sq (n + 1))
      (CechBorel.exact_pair₃ (trivialCoeff PUnit.{1} M) (smul_subset_of_subsingleton B) n)
      (CechBorel.exact_pair₁ (trivialCoeff PUnit.{1} M) (smul_subset_of_subsingleton B) n) ex₂
      (CechBorel.exact_pair₃ (trivialCoeff PUnit.{1} M) (smul_subset_of_subsingleton A) n)
      (CechBorel.exact_pair₁ (trivialCoeff PUnit.{1} M) (smul_subset_of_subsingleton A) n) ex₁
      (hX n n.le_succ).2 (hA n n.le_succ) (hX (n + 1) le_rfl) (hA (n + 1) le_rfl).1

/-- **The five lemma for closed pairs**: let `f : (X, A) → (Y, B)` be a map of closed pairs of
topological spaces with restriction `fA : A → B`. If `f : X → Y` and `fA` induce bijections in
Alexander–Spanier cohomology in the degrees `≤ n`, then `f` induces a bijection
`Ȟⁿ(Y, B; M) → Ȟⁿ(X, A; M)`. -/
theorem bijective_cohomologyMap_pair (hA : IsClosed A) (hB : IsClosed B) (fA : C(A, B))
    (hfA : ∀ a, (fA a).1 = f a.1)
    (h : ∀ k ≤ n, Bijective (AlexanderSpanier.map (M := M) (n := k) R f))
    (h' : ∀ k ≤ n, Bijective (AlexanderSpanier.map (M := M) (n := k) R fA)) :
    Bijective (Cech.cohomologyMap (G := PUnit.{1}) .rel M n f.continuous (fun _ _ => rfl)
      hAB).hom :=
  (bijective_tupleMap_iff f hAB).1 (bijective_tupleMap_pair f hAB
    (fun k hk => (bijective_tupleMap_iff f _).2 ((bijective_cohomologyMap_iff f).2 (h k hk)))
    fun k hk => (bijective_tupleMap_restrict_iff hA hB f hAB fA hfA).2 (h' k hk))

end FiveLemma

section Homotopy

open scoped unitInterval

omit [TopologicalSpace Y] in
/-- The projection of a product with the unit interval induces a bijection in the cohomology of
closed pairs. -/
theorem bijective_cohomologyMap_prod_unitInterval (hA : IsClosed A) :
    Bijective (Cech.cohomologyMap (G := PUnit.{1}) (A := (Prod.fst : X × I → X) ⁻¹' A) (B := A)
      .rel M n (continuous_fst : Continuous (Prod.fst : X × I → X)) (fun _ _ => rfl)
        subset_rfl).hom := by
  have h : ∀ (Z : Type u) [TopologicalSpace Z] (k : ℕ),
      Bijective (AlexanderSpanier.map (M := M) (n := k) R (ContinuousMap.fst : C(Z × I, Z))) :=
    fun Z _ k => AlexanderSpanier.bijective_map R (g := ⟨fun z => (z, 0), by fun_prop⟩)
      ⟨⟨⟨fun p => (p.2.1, p.1 * p.2.2), by fun_prop⟩, fun z => by simp, fun z => by simp⟩⟩
      (.refl _)
  let e : ((Prod.fst : X × I → X) ⁻¹' A) ≃ₜ A × I :=
    { toFun := fun p => (⟨p.1.1, p.2⟩, p.1.2)
      invFun := fun p => ⟨(p.1.1, p.2), p.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine bijective_cohomologyMap_pair (ContinuousMap.fst : C(X × I, X)) subset_rfl
    (hA.preimage continuous_fst) hA ((ContinuousMap.fst : C(A × I, A)).comp
      (e : C((Prod.fst : X × I → X) ⁻¹' A, A × I))) (fun _ => rfl) (fun k _ => h X k)
    fun k _ => ?_
  have hc := AlexanderSpanier.map_comp (M := M) (n := k) R (ContinuousMap.fst : C(A × I, A))
    (e : C((Prod.fst : X × I → X) ⁻¹' A, A × I))
  refine (congrArg (fun g : _ →ₗ[R] _ => Bijective g) hc).mpr ?_
  exact (AlexanderSpanier.mapEquiv R e).bijective.comp (h A k)

/-- **Homotopy invariance for closed pairs**: a homotopy `F` of maps `(X, A) → (Y, B)`, `A` closed,
gives `f₀^* = f₁^*` on `Ȟⁿ(Y, B; M)`. No separation property and no paracompactness is assumed. -/
theorem cohomologyMap_eq_of_homotopy_pair {f₀ f₁ : C(X, Y)} (hA : IsClosed A)
    (F : ContinuousMap.Homotopy f₀ f₁) (hF : ∀ t, ∀ x ∈ A, F (t, x) ∈ B) (h₀ : A ⊆ f₀ ⁻¹' B)
    (h₁ : A ⊆ f₁ ⁻¹' B) :
    Cech.cohomologyMap (G := PUnit.{1}) .rel M n f₀.continuous (fun _ _ => rfl) h₀ =
      Cech.cohomologyMap .rel M n f₁.continuous (fun _ _ => rfl) h₁ := by
  let P : C(X × I, Y) := ⟨fun p => F (p.2, p.1), by fun_prop⟩
  let j : I → C(X, X × I) := fun t => ⟨fun x => (x, t), by fun_prop⟩
  have hP : (Prod.fst : X × I → X) ⁻¹' A ⊆ P ⁻¹' B := fun p hp => hF p.2 p.1 hp
  have hj : ∀ t, A ⊆ j t ⁻¹' ((Prod.fst : X × I → X) ⁻¹' A) := fun t x hx => hx
  have key : ∀ t, Cech.cohomologyMap (G := PUnit.{1}) .rel M n (j t).continuous (fun _ _ => rfl)
      (hj t) = Cech.cohomologyMap .rel M n (j 0).continuous (fun _ _ => rfl) (hj 0) := by
    intro t
    have hs : ∀ t, Cech.cohomologyMap (G := PUnit.{1}) .rel M n
        (continuous_fst : Continuous (Prod.fst : X × I → X)) (fun _ _ => rfl) (subset_refl _) ≫
          Cech.cohomologyMap .rel M n (j t).continuous (fun _ _ => rfl) (hj t) = 𝟙 _ := fun t =>
      (Cech.cohomologyMap_comp (j t).continuous (fun _ _ => rfl) continuous_fst (fun _ _ => rfl)
        continuous_id (fun _ _ => rfl) (hj t) subset_rfl subset_rfl).symm.trans
          (Cech.cohomologyMap_id _ _ _)
    refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
    obtain ⟨x, rfl⟩ := (bijective_cohomologyMap_prod_unitInterval (M := M) (n := n) hA).2 y
    exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hs t)) x).trans
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hs 0)) x).symm
  have hf : ∀ (t : I) (f : C(X, Y)) (hf : P.comp (j t) = f) (h : A ⊆ f ⁻¹' B),
      Cech.cohomologyMap (G := PUnit.{1}) .rel M n f.continuous (fun _ _ => rfl) h =
        Cech.cohomologyMap .rel M n P.continuous (fun _ _ => rfl) hP ≫
          Cech.cohomologyMap .rel M n (j t).continuous (fun _ _ => rfl) (hj t) := by
    rintro t _ rfl h
    exact Cech.cohomologyMap_comp (j t).continuous (fun _ _ => rfl) P.continuous (fun _ _ => rfl)
      (P.comp (j t)).continuous (fun _ _ => rfl) (hj t) hP h
  rw [hf 0 f₀ (ContinuousMap.ext fun x => F.apply_zero x) h₀,
    hf 1 f₁ (ContinuousMap.ext fun x => F.apply_one x) h₁, key 1]

end Homotopy

section Products

variable (E : Type u) [TopologicalSpace E]

omit [TopologicalSpace Y] in
/-- **Products of closed pairs with a fixed space** `E`: if the projections `E × Z → Z` induce
bijections in Alexander–Spanier cohomology for all topological spaces `Z` in the degrees `≤ n`, then
the projection induces a bijection `Ȟⁿ(X, A; M) → Ȟⁿ(E × X, E × A; M)` for every closed `A`. -/
theorem bijective_cohomologyMap_snd_pair (hE : ∀ (Z : Type u) [TopologicalSpace Z], ∀ k ≤ n,
    Bijective (AlexanderSpanier.map (M := M) (n := k) R (ContinuousMap.snd : C(E × Z, Z))))
    (hA : IsClosed A) :
    Bijective (Cech.cohomologyMap (G := PUnit.{1}) (A := (Prod.snd : E × X → X) ⁻¹' A)
      (B := A) .rel M n (continuous_snd : Continuous (Prod.snd : E × X → X))
        (fun _ _ => rfl) subset_rfl).hom := by
  let e : ((Prod.snd : E × X → X) ⁻¹' A) ≃ₜ E × A :=
    { toFun := fun p => (p.1.1, ⟨p.1.2, p.2⟩)
      invFun := fun p => ⟨(p.1, p.2.1), p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine bijective_cohomologyMap_pair (ContinuousMap.snd : C(E × X, X)) subset_rfl
    (hA.preimage continuous_snd) hA ((ContinuousMap.snd : C(E × A, A)).comp
      (e : C((Prod.snd : E × X → X) ⁻¹' A, E × A))) (fun _ => rfl) (fun k hk => hE X k hk)
    fun k hk => ?_
  have hc := AlexanderSpanier.map_comp (M := M) (n := k) R (ContinuousMap.snd : C(E × A, A))
    (e : C((Prod.snd : E × X → X) ⁻¹' A, E × A))
  refine (congrArg (fun g : _ →ₗ[R] _ => Bijective g) hc).mpr ?_
  exact (AlexanderSpanier.mapEquiv R e).bijective.comp (hE A k hk)

omit [TopologicalSpace Y] in
/-- **Products with a contractible space** `E`: the projection `E × X → X` induces a bijection in
Alexander–Spanier cohomology. -/
theorem bijective_map_snd_of_contractible [ContractibleSpace E] :
    Bijective (AlexanderSpanier.map (M := M) (n := n) R (ContinuousMap.snd : C(E × X, X))) := by
  obtain ⟨e, ⟨H⟩⟩ := id_nullhomotopic E
  exact AlexanderSpanier.bijective_map R (g := ⟨fun x => (e, x), by fun_prop⟩)
    (.symm ⟨⟨⟨fun p => (H (p.1, p.2.1), p.2.2), by fun_prop⟩,
      fun p => Prod.ext (H.apply_zero p.1) rfl, fun p => Prod.ext (H.apply_one p.1) rfl⟩⟩)
    (.refl _)

end Products

section Stages

open JoinStages

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {N : ℕ}

theorem bijective_map_stage_snd (Z : Type u) [TopologicalSpace Z] {q : ℕ} (hq : q < N) :
    Bijective (AlexanderSpanier.map (M := M) (n := q) R
      (ContinuousMap.snd : C(stage G N × Z, Z))) :=
  ⟨injective_map_snd G R N q Z, surjective_map_snd G R N Z hq⟩

/-- **Products with the stages of Milnor's join**: let `G` be a topological group and `E_N` the
join of `N + 1` copies of `G`. For every topological space `Z`, every module `M` and `q < N` the
projection `E_N × Z → Z` induces a bijection `Ȟ^q(Z; M) → Ȟ^q(E_N × Z; M)`. -/
theorem bijective_cohomologyMap_stage_snd (Z : Type u) [TopologicalSpace Z] {q : ℕ}
    (hq : q < N) :
    Bijective (cechCohomologyMap (ContinuousMap.snd : C(stage G N × Z, Z)) M q).hom :=
  (bijective_cohomologyMap_iff _).2 (bijective_map_stage_snd G Z hq)

/-- **Products of closed pairs with the stages of Milnor's join**: for a closed subset `A` of a
topological space `Z` and `q < N` the projection induces a bijection
`Ȟ^q(Z, A; M) → Ȟ^q(E_N × Z, E_N × A; M)`. -/
theorem bijective_cohomologyMap_stage_snd_pair {Z : Type u} [TopologicalSpace Z] {A : Set Z}
    (hA : IsClosed A) {q : ℕ} (hq : q < N) :
    Bijective (Cech.cohomologyMap (G := PUnit.{1}) (A := (Prod.snd : stage G N × Z → Z) ⁻¹' A)
      (B := A) .rel M q (continuous_snd : Continuous (Prod.snd : stage G N × Z → Z))
        (fun _ _ => rfl) subset_rfl).hom :=
  bijective_cohomologyMap_snd_pair (stage G N)
    (fun Z _ _ hk => bijective_map_stage_snd G Z (hk.trans_lt hq)) hA

end Stages

end TopComb.Cech
