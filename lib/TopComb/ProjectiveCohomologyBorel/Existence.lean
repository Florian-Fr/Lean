module

public import TopComb.BorelGeneralGroups.BundleCharts
public import TopComb.BorelGeneralGroups.DiscreteComparison
public import TopComb.ProjectiveCohomologyBorel.ProjectiveClasses
public import TopComb.ProjectiveCohomologyBorel.Transgression
public import TopComb.SerreSecondPageNatural.BorelProducts

/-!
# Extension of a projective class to the Borel construction

Let `G` be a topological group, `X` a `G`-space and `u ∈ H²(X; k)` a projective class of height `n`:
the powers `1, u, …, uⁿ` are a basis of `H*(X; k)`. Suppose that `G` acts trivially on `u`, for
example that `G` is path connected.

* `TopComb.JoinBorel.exists_obstruction`: there is a class `t ∈ H³(BG; k)` with `(n + 1) t = 0` that
  is zero if and only if `u` is the restriction of a class `y ∈ H²(X_G; k)`.
* `TopComb.JoinBorel.exists_extension`: such a class `y` exists if multiplication by `n + 1` is
  injective on `H³(BG; k)`, in particular if `H³(BG; k) = 0`;
* `TopComb.JoinBorel.exists_extension_of_isUnit`: such a class `y` exists if `n + 1` is invertible
  in `k`.

References: T. tom Dieck, *Transformation Groups*, III.1, p. 183.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti TopCat Module
open scoped DirectSum

namespace TopComb

/-! ### Maps that preserve a projective class -/

section Maps

universe w

variable {K : Type w} [CommRing K] {X : TopCat.{w}} {n : ℕ} {u : CohomologyGroup K X 2}

/-- A map that preserves a projective class preserves all classes. -/
theorem IsProjectiveClass.cohomologyMap_eq (hu : IsProjectiveClass n u) {f : X ⟶ X}
    (hf : cohomologyMap f 2 u = u) (q : ℕ) (v : CohomologyGroup K X q) :
    cohomologyMap f q v = v := by
  obtain ⟨β, hβ⟩ := hu.exists_basis q
  refine LinearMap.congr_fun (β.ext (f₁ := cohomologyMap f q) (f₂ := LinearMap.id) fun i ↦
    DirectSum.of_injective q ?_) v
  change cohomologyOf q (cohomologyMap f q (β i)) = cohomologyOf q (β i)
  rw [← cohomologyRingMap_of, hβ, map_pow, cohomologyRingMap_of, hf]

end Maps

namespace JoinBorel

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : Type}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {k : Type} [CommRing k]

variable (X) in
/-- The translation `x ↦ g x` of a `G`-space. -/
def translation (g : G) : of X ⟶ of X := ofHom ⟨fun x ↦ g • x, continuous_const_smul g⟩

section Empty

variable (G X) in
/-- The empty invariant subset. -/
abbrev emptySub : SubMulAction G X := ⊥

instance : IsEmpty (pair (emptySub G X)).snd := ⟨fun z ↦ Quotient.inductionOn z fun z ↦ z.2.2⟩

instance : IsEmpty (TopPair.ofSubset (X := of X) (emptySub G X : Set X)).snd := ⟨fun x ↦ x.2⟩

variable (G X k) in
/-- The isomorphism `H^q(X, ∅; k) ≅ H^q(X; k)`. -/
def emptyEquiv (q : ℕ) : pairCohomology (emptySub G X) k q ≃ₗ[k] CohomologyGroup k (of X) q :=
  forgetEquiv k (TopPair.ofSubset (X := of X) (emptySub G X : Set X)) q

omit [IsTopologicalGroup G] in
theorem emptyEquiv_smulPairMap (g : G) (q : ℕ) (v : pairCohomology (emptySub G X) k q) :
    emptyEquiv G X k q (TopPair.singularCohomologyMap (smulPairMap (emptySub G X) g) q v) =
      cohomologyMap (translation X g) q (emptyEquiv G X k q v) := by
  refine (PairLocalization.pull_forget (M := ModuleCat.of k k)
    (smulPairMap (emptySub G X) g) v).symm.trans ?_
  have h : TopPair.Hom.fst (smulPairMap (emptySub G X) g) = translation X g :=
    TopCat.ext fun x ↦ smulPairMap_fst_apply (emptySub G X) g x
  exact congrArg (fun f ↦ cohomologyMap (K := k) f q (emptyEquiv G X k q v)) h

omit [IsTopologicalGroup G] in
/-- The action of `G` is trivial on a class of `X` for a path connected group `G`. -/
theorem cohomologyMap_translation [PathConnectedSpace G] (g : G) (q : ℕ)
    (v : CohomologyGroup k (of X) q) : cohomologyMap (translation X g) q v = v := by
  obtain ⟨v, rfl⟩ := (emptyEquiv G X k q).surjective v
  rw [← emptyEquiv_smulPairMap, singularCohomologyMap_smulPairMap_of_pathConnected]

variable (G X) in
/-- The products of the cochains of `X`. -/
abbrev emptyProduct : PairProduct (singularFibre (emptySub G X)) (singularFibre (emptySub G X))
    (singularFibre (emptySub G X)) :=
  fibreProductMaps (EquivariantMap.id G X) (EquivariantMap.id G X) (.inr fun _ h ↦ h)

omit [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G X] in
/-- The product of the cohomology of the fibre is the cup product. -/
theorem emptyEquiv_relProduct {p q n : ℕ} (h : p + q = n)
    (v : pairCohomology (emptySub G X) k p) (w : pairCohomology (emptySub G X) k q) :
    emptyEquiv G X k n ((emptyProduct G X).relProduct h v w) =
      cohomologyCup h (emptyEquiv G X k p v) (emptyEquiv G X k q w) := by
  refine (congrArg _ (pairCohomologyProduct_eq_pullbackCup (A₁ := emptySub G X)
    (A₂ := emptySub G X) (EquivariantMap.id G X) h v w)).trans ?_
  refine (congrArg _ (pullbackCup_eq_cup _ _ h _ w)).trans ?_
  refine (forget_pairCup _ h _ w).trans ?_
  exact congrArg (fun z ↦ cohomologyCup h z (emptyEquiv G X k q w))
    (cohomologyMap_id p (emptyEquiv G X k p v))

omit [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G X] in
/-- The powers of a class of the fibre correspond to the powers in the cohomology ring. -/
theorem emptyEquiv_classPower (u : CohomologyGroup k (of X) 2) (j : ℕ) :
    emptyEquiv G X k (2 * j) (ChartSystem.classPower (emptyProduct G X)
      ((emptyEquiv G X k 0).symm cohomologyOne) ((emptyEquiv G X k 2).symm u) j) =
        cohomologyPower u j := by
  refine DirectSum.of_injective (2 * j) (Eq.trans ?_ (cohomologyOf_power u j).symm)
  induction j with
  | zero =>
    rw [pow_zero, ← cohomologyOf_one]
    exact congrArg _ ((emptyEquiv G X k 0).apply_symm_apply _)
  | succ j ih =>
    rw [pow_succ', ← ih]
    refine Eq.trans ?_ (cohomologyOf_mul (by omega : 2 + 2 * j = 2 * (j + 1)) _ _).symm
    refine congrArg _ ((emptyEquiv_relProduct _ _ _).trans ?_)
    exact congrArg (fun z ↦ cohomologyCup _ z _) ((emptyEquiv G X k 2).apply_symm_apply u)

omit [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G X] in
theorem bijective_smul_classPower {n : ℕ} {u : CohomologyGroup k (of X) 2}
    (hu : IsProjectiveClass n u) {j : ℕ} (hj : j ≤ n) :
    Function.Bijective fun r : k ↦ r • ChartSystem.classPower (emptyProduct G X)
      ((emptyEquiv G X k 0).symm cohomologyOne) ((emptyEquiv G X k 2).symm u) j := by
  refine (Function.Bijective.of_comp_iff' (emptyEquiv G X k (2 * j)).bijective _).1 ?_
  refine (congrArg Function.Bijective (funext fun r ↦ ?_)).mpr (hu.bijective_smul_power hj)
  rw [Function.comp_apply, map_smul, emptyEquiv_classPower]

omit [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G X] in
theorem subsingleton_pairCohomology {n : ℕ} {u : CohomologyGroup k (of X) 2}
    (hu : IsProjectiveClass n u) {q : ℕ} (hq : ∀ i ≤ n, 2 * i ≠ q) :
    Subsingleton (pairCohomology (emptySub G X) k q) :=
  have := hu.subsingleton hq
  (emptyEquiv G X k q).toEquiv.subsingleton

/-- The restriction to the fibre for a pair with empty subspace. -/
theorem emptyEquiv_fiberAt (e : MilnorJoin G) (q : ℕ)
    (w : PairCohomology.Group k (pair (emptySub G X)) q) :
    emptyEquiv G X k q (TopPair.singularCohomologyMap (fiberAt (emptySub G X) e) q w) =
      cohomologyMap (fiberIncl G X e) q (forgetEquiv k (pair (emptySub G X)) q w) :=
  (PairLocalization.pull_forget (M := ModuleCat.of k k) (fiberAt (emptySub G X) e) w).symm

theorem exists_fiberAt_iff (e : MilnorJoin G) (q : ℕ) (u : CohomologyGroup k (of X) q) :
    (∃ w, TopPair.singularCohomologyMap (fiberAt (emptySub G X) e) q w =
        (emptyEquiv G X k q).symm u) ↔ ∃ y, cohomologyMap (fiberIncl G X e) q y = u := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨_, (emptyEquiv_fiberAt e q w).symm.trans ((LinearEquiv.eq_symm_apply _).1 hw)⟩
  · rintro ⟨y, hy⟩
    refine ⟨(forgetEquiv k (pair (emptySub G X)) q).symm y, (LinearEquiv.eq_symm_apply _).2 ?_⟩
    refine (emptyEquiv_fiberAt e q _).trans (Eq.trans ?_ hy)
    exact congrArg _ ((forgetEquiv k (pair (emptySub G X)) q).apply_symm_apply y)

end Empty

/-! ### The obstruction -/

/-- **The obstruction to the extension of a projective class.** Let `u ∈ H²(X; k)` be a projective
class of height `n` that is fixed by the translations with the elements of `G`. There is a class
`t ∈ H³(BG; k)` with `(n + 1) t = 0` such that `t = 0` if and only if `u` is the restriction of a
class `y ∈ H²(X_G; k)`. -/
theorem exists_obstruction {n : ℕ} {u : CohomologyGroup k (of X) 2} (hu : IsProjectiveClass n u)
    (hG : ∀ g : G, cohomologyMap (translation X g) 2 u = u) (e : MilnorJoin G) :
    ∃ t : CohomologyGroup k (of (MilnorJoin.Base G)) 3, ((n + 1 : ℕ) : k) • t = 0 ∧
      (t = 0 ↔ ∃ y, cohomologyMap (fiberIncl G X e) 2 y = u) := by
  have h₁ (q : ℕ) (v : pairCohomology (emptySub G X) k q) : (emptyProduct G X).relProduct
      (zero_add q) ((emptyEquiv G X k 0).symm cohomologyOne) v = v :=
    (emptyEquiv G X k q).injective (by
      rw [emptyEquiv_relProduct, LinearEquiv.apply_symm_apply, cohomologyCup_one_left])
  have h₁' : (emptyProduct G X).relProduct (add_zero 2) ((emptyEquiv G X k 2).symm u)
      ((emptyEquiv G X k 0).symm cohomologyOne) = (emptyEquiv G X k 2).symm u :=
    (emptyEquiv G X k 2).injective (by
      rw [emptyEquiv_relProduct, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
        cohomologyCup_one_right])
  have hact (q : ℕ) : ChartSystem.invariants (singularSmul (emptySub G X)) k q = ⊤ :=
    eq_top_iff.2 fun v _ g ↦ (emptyEquiv G X k q).injective
      ((emptyEquiv_smulPairMap g q v).trans (hu.cohomologyMap_eq (hG g) q _))
  have hS := chartSystem_isProduct (A₁ := emptySub G X) (A₂ := emptySub G X)
    (A₃ := emptySub G X) k (EquivariantMap.id G X) (EquivariantMap.id G X) (.inr fun _ h ↦ h)
  have hm := borelProductMaps_isOver (A₁ := emptySub G X) (A₂ := emptySub G X)
    (A₃ := emptySub G X) (EquivariantMap.id G X) (EquivariantMap.id G X) (.inr fun _ h ↦ h)
  have hj := isFibre_fiberAt (k := k) (emptySub G X) e
  have h₀ := bijective_smul_classPower (G := G) hu (Nat.zero_le n)
  have h₂ : Subsingleton (pairCohomology (emptySub G X) k 1) :=
    subsingleton_pairCohomology hu fun i _ ↦ by omega
  obtain ⟨t, ht, ht'⟩ := ChartSystem.exists_transgression (chartSystem (emptySub G X) k) hact hS hm
    hj ((emptyEquiv G X k 2).symm u) h₁ h₁' h₀ h₂
  refine ⟨normalizedClass _ _ 3 t, ht' n (bijective_smul_classPower hu le_rfl)
    (subsingleton_pairCohomology hu fun i _ ↦ by omega) ?_, ht.trans (exists_fiberAt_iff e 2 u)⟩
  exact (subsingleton_pairCohomology hu (q := 2 * (n + 1)) fun i hi ↦ by omega).elim _ _

/-- **Existence of an extension.** Let `u ∈ H²(X; k)` be a projective class of height `n` that is
fixed by the translations, and let multiplication by `n + 1` be injective on `H³(BG; k)`. Then `u`
is the restriction of a class `y ∈ H²(X_G; k)`. -/
theorem exists_extension {n : ℕ} {u : CohomologyGroup k (of X) 2} (hu : IsProjectiveClass n u)
    (hG : ∀ g : G, cohomologyMap (translation X g) 2 u = u)
    (hBG : ∀ t : CohomologyGroup k (of (MilnorJoin.Base G)) 3, ((n + 1 : ℕ) : k) • t = 0 → t = 0)
    (e : MilnorJoin G) : ∃ y, cohomologyMap (fiberIncl G X e) 2 y = u := by
  obtain ⟨t, ht, ht'⟩ := exists_obstruction hu hG e
  exact ht'.1 (hBG t ht)

/-- If `n + 1` is invertible in `k`, for example `k = ℚ`, every projective class of height `n` that
is fixed by the translations is the restriction of a class of `H²(X_G; k)`. -/
theorem exists_extension_of_isUnit {n : ℕ} {u : CohomologyGroup k (of X) 2}
    (hu : IsProjectiveClass n u) (hG : ∀ g : G, cohomologyMap (translation X g) 2 u = u)
    (hn : IsUnit ((n + 1 : ℕ) : k)) (e : MilnorJoin G) :
    ∃ y, cohomologyMap (fiberIncl G X e) 2 y = u :=
  exists_extension hu hG (fun _ ht ↦ (hn.smul_eq_zero).1 ht) e

/-- **The basis `1, y, …, yⁿ` for a path connected group.** Let `G` be path connected, let `X` have
a projective class of height `n`, and let multiplication by `n + 1` be injective on `H³(BG; k)`.
Then for every generator `u` of the module `H²(X; k)` there is a class `y ∈ H²(X_G; k)` that
restricts to `u`, and `1, y, …, yⁿ` is a basis of `H*(X_G; k)` over `H*(BG; k)`. -/
theorem exists_extension_basis_powers [PathConnectedSpace G] {n : ℕ}
    {u₀ u : CohomologyGroup k (of X) 2} (hu₀ : IsProjectiveClass n u₀)
    (hu : Submodule.span k {u} = ⊤)
    (hBG : ∀ t : CohomologyGroup k (of (MilnorJoin.Base G)) 3, ((n + 1 : ℕ) : k) • t = 0 → t = 0)
    (e : MilnorJoin G) :
    letI := ringModule G X k
    ∃ y : CohomologyGroup k (of (Space G X)) 2, cohomologyMap (fiberIncl G X e) 2 y = u ∧
      ∃ b : Basis (Fin (n + 1)) (CohomologyRing k (of (MilnorJoin.Base G)))
        (CohomologyRing k (of (Space G X))), ∀ i, b i = cohomologyOf 2 y ^ (i : ℕ) := by
  have hu' := hu₀.of_span_eq_top hu
  obtain ⟨y, hy⟩ := exists_extension hu' (fun g ↦ cohomologyMap_translation g 2 u) hBG e
  exact ⟨y, hy, exists_basis_powers (e := e) (hy.symm ▸ hu')⟩

end JoinBorel

end TopComb
