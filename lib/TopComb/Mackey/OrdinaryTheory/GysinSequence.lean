module

public import TauCeti.AlgebraicTopology.Cohomology.Cup.Pullback
public import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance

/-!
# The exact Gysin sequence of a pair with a Thom class

Let `(E, E₀)` be a pair of spaces, let `q : E → B` be a map with a section `s : B → E` such that
`(s q)^*` is the identity on cohomology, and let `t ∈ H^r(E, E₀; k)` be a class for which the maps
`H^p(B; M) → H^{p+r}(E, E₀; M)`, `a ↦ q^*a ⌣ t`, are isomorphisms. Let `e ∈ H^r(B; k)`, the
**Euler class**, be the restriction of `t` along `B → E → (E, E₀)`. Then the exact sequence of the
pair becomes the exact Gysin sequence

`⋯ → H^p(B; M) --(⌣ e)--> H^{p+r}(B; M) --q^*--> H^{p+r}(E₀; M) → H^{p+1}(B; M) → ⋯`.

No bundle structure is used, so that the sequence applies to the orbit spaces of representation
bundles (T. tom Dieck, *Transformation Groups*, de Gruyter 1987, II (9.15), p. 167).

* `TopPair.eulerClass`, `TopPair.eulerCup`, `TopPair.gysinRestrict`, `TopPair.gysinMap`;
* `TopPair.exact_eulerCup_gysinRestrict`, `TopPair.exact_gysinRestrict_gysinMap`,
  `TopPair.exact_gysinMap_eulerCup`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory

universe w

namespace TopPair

variable {k : Type w} [CommRing k] (M : ModuleCat.{w} k) {E : TopPair.{w}} {B : TopCat.{w}}
  (q : E.fst ⟶ B) (s : B ⟶ E.fst) {r : ℕ}
  (t : E.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) r)

/-- The **Euler class** of a class `t ∈ H^r(E, E₀)` and a section `s : B → E`. -/
def eulerClass : B.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) r :=
  TopCat.singularCohomologyMap s r (E.singularCohomologyπ _ k _ r t)

/-- The cup product with the Euler class, `H^p(B; M) → H^m(B; M)`, `a ↦ a ⌣ e`, `p + r = m`. -/
def eulerCup (p m : ℕ) (h : p + r = m) :
    B.singularCohomology (ModuleCat.of k k) k M p →ₗ[k]
      B.singularCohomology (ModuleCat.of k k) k M m :=
  (B.singularCup k (λ_ (𝟙_ (ModuleCat.{w} k))).inv (ρ_ M).hom p r m h).flip (eulerClass s t)

/-- The homomorphism `H^m(B; M) → H^m(E₀; M)` induced by the restriction of `q`. -/
def gysinRestrict (m : ℕ) : B.singularCohomology (ModuleCat.of k k) k M m →ₗ[k]
    E.snd.singularCohomology (ModuleCat.of k k) k M m :=
  (TopCat.singularCohomologyMap (E.map ≫ q) m).hom

theorem gysinRestrict_apply (m : ℕ) (b : B.singularCohomology (ModuleCat.of k k) k M m) :
    gysinRestrict M q m b =
      TopCat.singularCohomologyMap E.map m (TopCat.singularCohomologyMap q m b) := by
  rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp]
  rfl

variable {q s t}
  (hs : ∀ (N : ModuleCat.{w} k) n (b : B.singularCohomology (ModuleCat.of k k) k N n),
    TopCat.singularCohomologyMap s n (TopCat.singularCohomologyMap q n b) = b)
  (hq : ∀ (N : ModuleCat.{w} k) n (x : E.fst.singularCohomology (ModuleCat.of k k) k N n),
    TopCat.singularCohomologyMap q n (TopCat.singularCohomologyMap s n x) = x)
  (ht : ∀ p m (h : p + r = m), Function.Bijective (E.pullbackCup M q r p m h t))

include hq in
/-- The image of `q^*a ⌣ t` in `H^m(E; M)` is `q^*(a ⌣ e)`. -/
theorem singularCohomologyπ_pullbackCup (p m : ℕ) (h : p + r = m)
    (a : B.singularCohomology (ModuleCat.of k k) k M p) :
    E.singularCohomologyπ _ k M m (E.pullbackCup M q r p m h t a) =
      TopCat.singularCohomologyMap q m (eulerCup M s t p m h a) := by
  have he : TopCat.singularCohomologyMap q r (eulerClass s t) = E.singularCohomologyπ _ k _ r t :=
    hq _ r _
  refine (congrArg (fun x => E.singularCohomologyπ (ModuleCat.of k k) k M m x)
    (E.pullbackCup_apply q h t a)).trans ?_
  refine Eq.trans (E.singularCohomologyπ_singularCup k (λ_ (𝟙_ (ModuleCat.{w} k))).inv
    (ρ_ M).hom p r m h (TopCat.singularCohomologyMap q p a) t) ?_
  refine (congrArg _ he.symm).trans ?_
  exact TopCat.singularCup_naturality ..

/-- The **Gysin map** `H^n(E₀; M) → H^p(B; M)`, `n + 1 = p + r`: the connecting homomorphism of the
pair followed by the inverse of the isomorphism `a ↦ q^*a ⌣ t`. -/
def gysinMap (n p : ℕ) (h : n + 1 = p + r) :
    E.snd.singularCohomology (ModuleCat.of k k) k M n →ₗ[k]
      B.singularCohomology (ModuleCat.of k k) k M p :=
  (LinearEquiv.ofBijective _ (ht p (n + 1) h.symm)).symm.toLinearMap ∘ₗ
    (E.singularCohomologyδ _ k M n (n + 1) rfl).hom

theorem gysinMap_apply (n p : ℕ) (h : n + 1 = p + r)
    (c : E.snd.singularCohomology (ModuleCat.of k k) k M n) :
    gysinMap M ht n p h c = (LinearEquiv.ofBijective _ (ht p (n + 1) h.symm)).symm
      (E.singularCohomologyδ _ k M n (n + 1) rfl c) :=
  rfl

include hs hq ht in
/-- **Exactness of the Gysin sequence** at `H^p(B) --(⌣ e)--> H^m(B) --q^*--> H^m(E₀)`,
`p + r = m`. -/
theorem exact_eulerCup_gysinRestrict (p m : ℕ) (h : p + r = m) :
    Function.Exact (eulerCup M s t p m h) (gysinRestrict M q m) := by
  have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (E.singularCohomology_exact_space (ModuleCat.of k k) k M m)
  intro b
  constructor
  · intro hb
    rw [gysinRestrict_apply] at hb
    obtain ⟨y, hy⟩ := (hex (TopCat.singularCohomologyMap q m b)).1 hb
    obtain ⟨a, rfl⟩ := (ht p m h).2 y
    refine ⟨a, ?_⟩
    have hy' : E.singularCohomologyπ (ModuleCat.of k k) k M m (E.pullbackCup M q r p m h t a) =
      TopCat.singularCohomologyMap q m b := hy
    rw [singularCohomologyπ_pullbackCup M hq] at hy'
    have := congrArg (TopCat.singularCohomologyMap s m) hy'
    rwa [hs, hs] at this
  · rintro ⟨a, rfl⟩
    have := (hex (E.singularCohomologyπ (ModuleCat.of k k) k M m
      (E.pullbackCup M q r p m h t a))).2 ⟨_, rfl⟩
    rw [singularCohomologyπ_pullbackCup M hq] at this
    rw [gysinRestrict_apply]
    exact this

include hq in
/-- **Exactness of the Gysin sequence** at `H^m(B) --q^*--> H^m(E₀) → H^p(B)`, `m + 1 = p + r`. -/
theorem exact_gysinRestrict_gysinMap (m p : ℕ) (h : m + 1 = p + r) :
    Function.Exact (gysinRestrict M q m) (gysinMap M ht m p h) := by
  have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (E.singularCohomology_exact_subspace (ModuleCat.of k k) k M m (m + 1))
  intro c
  rw [gysinMap_apply, LinearEquiv.map_eq_zero_iff]
  refine (hex c).trans ⟨fun ⟨y, hy⟩ => ?_, fun ⟨b, hb⟩ => ⟨TopCat.singularCohomologyMap q m b, ?_⟩⟩
  · refine ⟨TopCat.singularCohomologyMap s m y, ?_⟩
    rw [gysinRestrict_apply, hq]
    exact hy
  · rw [gysinRestrict_apply] at hb
    exact hb

include hs hq in
/-- **Exactness of the Gysin sequence** at `H^n(E₀) → H^p(B) --(⌣ e)--> H^{n+1}(B)`,
`n + 1 = p + r`. -/
theorem exact_gysinMap_eulerCup (n p : ℕ) (hn : n + 1 = p + r) :
    Function.Exact (gysinMap M ht n p hn) (eulerCup M s t p (n + 1) hn.symm) := by
  have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (E.singularCohomology_exact_relative (ModuleCat.of k k) k M n (n + 1))
  intro a
  have hinj : Function.Injective (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := M) q (n + 1)) := fun x y hxy => by
    rw [← hs _ _ x, hxy, hs]
  rw [← (injective_iff_map_eq_zero' _).1 hinj, ← singularCohomologyπ_pullbackCup M hq]
  refine (hex _).trans ⟨fun ⟨c, hc⟩ => ⟨c, ?_⟩, fun ⟨c, hc⟩ => ⟨c, ?_⟩⟩
  · exact (gysinMap_apply M ht n p hn c).trans ((LinearEquiv.symm_apply_eq _).2 hc)
  · exact (LinearEquiv.symm_apply_eq _).1 ((gysinMap_apply M ht n p hn c).symm.trans hc)

end TopPair
