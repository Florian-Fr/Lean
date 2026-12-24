module

public import TopComb.SerreGeneralGroups.ModuleCochains
public import TopComb.SerreGeneralGroups.EvenDegrees
public import TopComb.SerreSecondPage.Pages

/-!
# The second page of the spectral sequence for trivial action

Let `π : E → B` be a map of simplicial sets with a chart system and fibre pair `Q`, and let the
structure group act trivially on `H^q(Q; k)`. A cochain `x ∈ F^p` of degree `p + q` with
`d x ∈ F^{p + 2}` has as values on the `p`-simplices of `B` its classes in `H^q(Q; k)`; these form a
normalized cocycle of `B` with coefficients in `H^q(Q; k)`. This gives an isomorphism
`E₂^{p,q} ≅ Hᵖ(B; H^q(Q; k))` (`TopComb.ChartSystem.exists_secondPageEquiv_module`).

For a topological group `G` that acts trivially on `H^q(F, A; k)`, for example a path connected
group, the Leray–Serre spectral sequence of `(F_G, A_G) → BG` has `E₂^{p,q} ≅ Hᵖ(BG; H^q(F, A; k))`
(`TopComb.JoinBorel.nonempty_secondPageEquiv_serreTower`).

References: T. tom Dieck, *Transformation Groups*, III.1, p. 182.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex

namespace TopComb

variable {k : Type} [CommRing k]

local notation "kk" => ModuleCat.of k k

namespace ChartSystem

variable {P Q : SSetPair.{0}} {B : SSet.{0}} {π : P.right ⟶ B} {G : Type} {act : G → (Q ⟶ Q)}
  (S : ChartSystem k π act)

/-- The classes of a cochain `x ∈ F^p` with `d x ∈ F^{p + 1}`, as a function on the `p`-simplices of
the base with values in `H^q(Q; k)`. -/
def valueFunction {p q n : ℕ} (hn : p + q = n) :
    filteredCochains k π 1 p n →ₗ[k] (B _⦋p⦌ → (relCochains k Q).homology q) where
  toFun x σ := (S.chart (S.lift σ)).valueClass hn x
  map_add' x y := funext fun _ ↦ map_add _ x y
  map_smul' r x := funext fun _ ↦ map_smul _ r x

theorem isNormalizedValue_valueFunction {p q n : ℕ} (hn : p + q = n)
    (x : filteredCochains k π 1 p n) : IsNormalizedValue (S.valueFunction hn x) := fun σ hσ ↦
  SimplexChart.valueClass_eq_zero_of_degenerate _ (by rwa [S.proj_lift]) hn x

section

variable {p q n : ℕ} (hn : p + q = n) (hact : invariants act k q = ⊤)
include hact

theorem valueFunction_proj (x : filteredCochains k π 1 p n) (e : S.total _⦋p⦌) :
    S.valueFunction hn x (S.proj.app _ e) = (S.chart e).valueClass hn x :=
  (S.valueClass_eq_of_invariant hn (S.proj_lift (S.proj.app _ e)) x (by rw [hact]; trivial)).symm

/-- The coboundary of the function of classes is the function of classes of the coboundary. -/
theorem moduleCobd_valueFunction (x : filteredCochains k π 1 p n) :
    moduleCobd B _ p (S.valueFunction hn x) =
      S.valueFunction (by omega : p + 1 + q = n + 1) (SimplexChart.cobdElt x) := by
  funext σ
  obtain ⟨e, rfl⟩ := S.surjective σ
  rw [S.valueFunction_proj _ hact, S.valueClass_cobd e hn, moduleCobd_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← S.valueFunction_proj hn hact, SSet.δ_naturality_apply]

theorem valueFunction_mem_normalizedCocycles (x : filteredCochains k π 2 p n) :
    S.valueFunction hn (toOne one_le_two x) ∈ normalizedCocycles B _ p := by
  refine ⟨S.isNormalizedValue_valueFunction hn _, ?_⟩
  rw [S.moduleCobd_valueFunction hn hact]
  exact funext fun σ ↦ SimplexChart.valueClass_eq_zero_of_vanishesOn _ _ _ x.2.2

omit hact in
theorem exists_valueFunction_eq {u : B _⦋p⦌ → (relCochains k Q).homology q}
    (hu : IsNormalizedValue u) : ∃ x : filteredCochains k π 1 p n, S.valueFunction hn x = u := by
  obtain ⟨x, hx⟩ := S.trivialSystem.exists_valueClass_eq hn fun σ ↦ u σ.1
  refine ⟨x, funext fun σ ↦ ?_⟩
  by_cases hσ : σ ∈ B.degenerate p
  · rw [S.isNormalizedValue_valueFunction hn x σ hσ, hu σ hσ]
  · exact (S.trivialSystem_valueClass σ hn x).symm.trans (hx ⟨σ, hσ⟩)

omit hact in
theorem exists_of_valueFunction_eq_zero {x : filteredCochains k π 1 p n}
    (hx : S.valueFunction hn x = 0) :
    ∃ y, VanishesOn (stageSub π (p + 1)) y ∧ IsRelCobd (stageSub π p) (x.1 - y) :=
  S.trivialSystem.exists_of_valueClass_eq_zero hn x fun σ ↦
    (S.trivialSystem_valueClass σ.1 hn x).trans (congrFun hx σ.1)

/-- Every normalized cocycle of the base with values in `H^q(Q; k)` is the function of classes of a
cochain `x ∈ F^p` with `d x ∈ F^{p + 2}`. -/
theorem exists_valueFunction_eq_of_cocycle
    (u : normalizedCocycles B ((relCochains k Q).homology q) p) :
    ∃ x : filteredCochains k π 2 p n, S.valueFunction hn (toOne one_le_two x) = u.1 := by
  obtain ⟨x, hx⟩ := S.exists_valueFunction_eq hn u.2.1
  obtain ⟨y, hy, w, hw, h⟩ := S.exists_of_valueFunction_eq_zero
    (by omega : p + 1 + q = n + 1) (x := SimplexChart.cobdElt x) (by
      rw [← S.moduleCobd_valueFunction hn hact, hx, u.2.2])
  have h' : simplexCobd _ n (x.1 - w) = y := by
    rw [map_sub, h]
    exact sub_sub_cancel _ _
  let w' : filteredCochains k π 1 p n := ⟨w, mem_filteredCochains_of_vanishesOn hw⟩
  refine ⟨⟨x.1 - w, x.2.1.sub (hw.mono (stageSub_mono (Nat.le_succ p))), h' ▸ hy⟩, ?_⟩
  have h₁ : S.valueFunction hn w' = 0 :=
    funext fun σ ↦ SimplexChart.valueClass_eq_zero_of_vanishesOn _ hn w' hw
  change S.valueFunction hn (x - w') = u.1
  rw [map_sub, h₁, sub_zero, hx]

omit hact in
/-- Two cochains whose difference lies in `F^{p + 1}`, up to the coboundary of an element of `F^p`,
have the same classes. -/
theorem valueFunction_eq_of_isRelCobd (x x' : filteredCochains k π 1 p n) {y : P.right _⦋n⦌ → k}
    (hy : VanishesOn (stageSub π (p + 1)) y) (h : IsRelCobd (stageSub π p) (x.1 - x'.1 - y)) :
    S.valueFunction hn x = S.valueFunction hn x' :=
  funext fun _ ↦ SimplexChart.valueClass_eq_of_isRelCobd _ hn x x' hy h

/-- The kernel of the map from the cochains to `E₂^{p,q}` in terms of the classes. -/
theorem exists_isRelCobd_iff_normalizedClass_eq_zero (x : filteredCochains k π 2 p n) :
    (∃ y, VanishesOn (stageSub π (p + 1)) y ∧ IsRelCobd (stageSub π (p + 1 - 2)) (x.1 - y)) ↔
      normalizedClass B _ p ⟨_, S.valueFunction_mem_normalizedCocycles hn hact x⟩ = 0 := by
  cases p with
  | zero =>
    rw [normalizedClass_zero_eq_zero_iff, Subtype.ext_iff]
    refine ⟨fun ⟨y, hy, h⟩ ↦ ?_, fun h ↦ S.exists_of_valueFunction_eq_zero hn h⟩
    refine (S.valueFunction_eq_of_isRelCobd hn (toOne one_le_two x) 0 hy ?_).trans (map_zero _)
    rw [Submodule.coe_zero, sub_zero]
    exact h
  | succ p =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨p + q, by omega⟩
    have hm : p + q = m := by omega
    rw [normalizedClass_eq_zero_iff]
    constructor
    · rintro ⟨y, hy, w, hw, h⟩
      let W : filteredCochains k π 1 p m :=
        ⟨w, hw, h ▸ x.2.1.sub (hy.mono (stageSub_mono (Nat.le_succ _)))⟩
      refine ⟨S.valueFunction hm W, S.isNormalizedValue_valueFunction hm W, ?_⟩
      rw [S.moduleCobd_valueFunction hm hact]
      refine (S.valueFunction_eq_of_isRelCobd hn (toOne one_le_two x) _ hy ?_).symm
      have h₀ : x.1 - simplexCobd _ m w - y = 0 := by
        rw [h]
        abel
      change IsRelCobd _ (x.1 - simplexCobd _ m w - y)
      rw [h₀]
      exact isRelCobd_zero _
    · rintro ⟨b, hb, hb'⟩
      obtain ⟨W, rfl⟩ := S.exists_valueFunction_eq hm hb
      obtain ⟨y, hy, h⟩ := S.exists_of_valueFunction_eq_zero hn
        (x := toOne one_le_two x - SimplexChart.cobdElt W) (by
          rw [map_sub, ← S.moduleCobd_valueFunction hm hact, hb', sub_self])
      refine ⟨y, hy, ?_⟩
      have h₁ : IsRelCobd (stageSub π p) (simplexCobd _ m W.1) := ⟨W.1, W.2.1, rfl⟩
      have h₂ := (h.mono (stageSub_mono (Nat.le_succ p))).add h₁
      have h₃ : (toOne one_le_two x - SimplexChart.cobdElt W).1 - y + simplexCobd _ m W.1 =
          x.1 - y := by
        change x.1 - simplexCobd _ m W.1 - y + simplexCobd _ m W.1 = x.1 - y
        abel
      exact h₃ ▸ h₂

/-- **The second page for trivial action.** Let the structure group act trivially on `H^q(Q; k)`.
There is an isomorphism `ε : E₂^{p,q} ≅ Hᵖ(B; H^q(Q; k))`. A cochain `x ∈ F^p` of degree `p + q`
with `d x ∈ F^{p + 2}` represents an element `φ x` of `E₂^{p,q}`, every element is of this form, and
`ε (φ x)` is the class of the cocycle whose values are the classes of `x` over the `p`-simplices. -/
theorem exists_secondPageEquiv_module :
    ∃ (φ : filteredCochains k π 2 p n →ₗ[k]
        ((skeletalTower k π).spectralSequence.page 2).X ((p : ℤ), (q : ℤ)))
      (ε : ((skeletalTower k π).spectralSequence.page 2).X ((p : ℤ), (q : ℤ)) ≃ₗ[k]
        (moduleCochains B ((relCochains k Q).homology q)).homology p),
      Function.Surjective φ ∧ ∀ x, ε (φ x) = normalizedClass B _ p
        ⟨_, S.valueFunction_mem_normalizedCocycles hn hact x⟩ := by
  obtain ⟨φ, hφ, hφ₀, -⟩ := exists_filteredPageHom k π 2 one_le_two
  have hn' : q + p = n := (add_comm q p).trans hn
  let v : filteredCochains k π 2 p n →ₗ[k] normalizedCocycles B ((relCochains k Q).homology q) p :=
    (S.valueFunction hn ∘ₗ toOne one_le_two).codRestrict _
      (S.valueFunction_mem_normalizedCocycles hn hact)
  have hv : Function.Surjective v := fun u ↦
    (S.exists_valueFunction_eq_of_cocycle hn hact u).imp fun x hx ↦ Subtype.ext hx
  obtain ⟨ε, hε⟩ := exists_linearEquiv_of_ker_eq (φ p q n hn') (normalizedClass B _ p ∘ₗ v)
    (hφ p q n hn') (surjective_normalizedClass.comp hv) fun x ↦
      (hφ₀ p q n hn' x).trans (S.exists_isRelCobd_iff_normalizedClass_eq_zero hn hact x)
  exact ⟨φ p q n hn', ε, hφ p q n hn', hε⟩

end

end ChartSystem

namespace JoinBorel

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {F : Type}
  [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F] (A : SubMulAction G F)

/-- **The second page of the Leray–Serre spectral sequence for trivial action**:
`E₂^{p,q} ≅ Hᵖ(BG; H^q(F, A; k))`, singular cohomology with coefficients in the module
`H^q(F, A; k)`, if `G` acts trivially on `H^q(F, A; k)`. -/
theorem nonempty_secondPageEquiv_serreTower (p : ℕ) {q : ℕ}
    (h : ∀ (u : pairCohomology A k q) (g : G),
      TopPair.singularCohomologyMap (smulPairMap A g) q u = u) :
    Nonempty (((serreTower A k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ)) ≃ₗ[k]
      (TopCat.of (MilnorJoin.Base G)).singularCohomology (ModuleCat.of k k) k
        (ModuleCat.of k (pairCohomology A k q)) p) := by
  obtain ⟨-, ε, -⟩ := (chartSystem A k).exists_secondPageEquiv_module (p := p) (q := q) rfl
    (eq_top_iff.2 fun u _ g ↦ h u g)
  exact ⟨ε⟩

/-- **The second page for a path connected group**: `E₂^{p,q} ≅ Hᵖ(BG; H^q(F, A; k))`. -/
theorem nonempty_secondPageEquiv_of_pathConnected [PathConnectedSpace G] (p q : ℕ) :
    Nonempty (((serreTower A k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ)) ≃ₗ[k]
      (TopCat.of (MilnorJoin.Base G)).singularCohomology (ModuleCat.of k k) k
        (ModuleCat.of k (pairCohomology A k q)) p) :=
  nonempty_secondPageEquiv_serreTower A p fun u g ↦
    singularCohomologyMap_smulPairMap_of_pathConnected A g q u

end JoinBorel

end TopComb
