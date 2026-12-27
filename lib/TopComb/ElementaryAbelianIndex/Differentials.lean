module

public import TopComb.ElementaryAbelianIndex.NilpotentClasses
public import TopComb.ElementaryAbelianIndex.RowZero

/-!
# Differentials into the row zero

Let `G` be a discrete group, `X` a `G`-space such that `H⁰(X; k)` is free on the unit class, and
`n ≥ 0` such that the representation of `G` on `H^q(X; k)` is filtered induced for `1 ≤ q ≤ n`: it
has a finite filtration whose quotients are finite direct sums of submodules permuted by `G` without
a fixed summand. Suppose that `H^*(BG; k)` contains a class `ξ` such that `u ↦ ξ ∪ u` is injective
and that the image of `ξ` in `H^*(EG ×_G G/H; k)` is zero for every proper subgroup `H`. Then

* `ξ` acts nilpotently on the rows `1, …, n` of all pages of the Leray–Serre spectral sequence
  of `X → X_G → BG` (`TopComb.JoinBorel.exists_isKilledBy_page`);
* the differentials `d_r : E_r^{p, r - 1} → E_r^{p + r, 0}`, `2 ≤ r ≤ n + 1`, are zero
  (`TopComb.JoinBorel.page_d_eq_zero_of_isFilteredInduced`);
* `H^s(BG; k) → E_r^{s,0}(X)` is bijective for `2 ≤ r ≤ n + 2`
  (`TopComb.JoinBorel.bijective_rowZeroMap`);
* `H^j(BG; k) → H^j(X_G; k)` is injective for `j ≤ n + 1`
  (`TopComb.JoinBorel.injective_projHom_of_isFilteredInduced`).

The argument for the differentials: if `d_r u = a · 1`, then a power of `ξ` annihilates `a · 1`,
hence `a`, and therefore `a = 0`.

References: P. V. M. Blagojević, W. Lück, G. M. Ziegler, *Equivariant topology of configuration
spaces*, J. Topology 8 (2015), Section 4.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex
  TauCeti.LocalCoefficientSystem

namespace TopComb.JoinBorel

/-! ### The representation on the cohomology of a space -/

section Representation

variable {G : Type} [Group G] {k : Type} [CommRing k] {X : Type} [TopologicalSpace X]
  [MulAction G X] [ContinuousConstSMul G X]

/-- The homomorphism `(l_g)^*` of `H^q(X; k)`, `l_g x = g x`. -/
def smulCohomology (g : G) (q : ℕ) :
    CohomologyGroup k (TopCat.of X) q →ₗ[k] CohomologyGroup k (TopCat.of X) q :=
  cohomologyMap (TopCat.ofHom ⟨fun x : X ↦ g • x, continuous_const_smul g⟩) q

variable (G k X) in
/-- **The representation of `G` on `H^q(X; k)`**: the element `g` acts as `(l_g⁻¹)^*`,
`l_g x = g x`. -/
def cohomologyRepresentation (q : ℕ) :
    Representation k G (CohomologyGroup k (TopCat.of X) q) where
  toFun g := smulCohomology g⁻¹ q
  map_one' := LinearMap.ext fun u ↦ by
    have h : TopCat.ofHom (⟨fun x : X ↦ (1 : G)⁻¹ • x, continuous_const_smul _⟩ : C(X, X)) =
        𝟙 _ := TopCat.ext fun (x : X) ↦ (congrArg (· • x) inv_one).trans (one_smul G x)
    rw [smulCohomology, h]
    exact cohomologyMap_id q u
  map_mul' g h := LinearMap.ext fun u ↦ by
    have h' : TopCat.ofHom (⟨fun x : X ↦ (g * h)⁻¹ • x, continuous_const_smul _⟩ : C(X, X)) =
        TopCat.ofHom (⟨fun x : X ↦ g⁻¹ • x, continuous_const_smul _⟩ : C(X, X)) ≫
          TopCat.ofHom (⟨fun x : X ↦ h⁻¹ • x, continuous_const_smul _⟩ : C(X, X)) :=
      TopCat.ext fun (x : X) ↦ (congrArg (· • x) (mul_inv_rev g h)).trans (mul_smul h⁻¹ g⁻¹ x)
    rw [smulCohomology, h']
    exact cohomologyMap_comp _ _ q u

theorem cohomologyRepresentation_apply (q : ℕ) (g : G) (u : CohomologyGroup k (TopCat.of X) q) :
    cohomologyRepresentation G k X q g u = cohomologyMap
      (TopCat.ofHom ⟨fun x : X ↦ g⁻¹ • x, continuous_const_smul g⁻¹⟩) q u := rfl

end Representation

section Component

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] {k : Type} [CommRing k]
  {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- For a discrete group the representation of `π₀(G)` on `H^q(X, ∅; k)` is filtered induced if the
representation of `G` on `H^q(X; k)` is. -/
theorem isFilteredInduced_componentRepresentation {q : ℕ}
    (h : IsFilteredInduced (cohomologyRepresentation G k X q)) :
    IsFilteredInduced (componentRepresentation (emptySub G X) k q) := by
  have h₀ : Subgroup.pathComponentOne G = ⊥ := by
    refine (Subgroup.eq_bot_iff_forall _).2 fun g hg ↦ ?_
    obtain ⟨γ⟩ : Joined 1 g := hg
    have h₁ := γ.continuous.isConst_of_preconnectedSpace 0 1
    exact γ.target.symm.trans (h₁.symm.trans γ.source)
  let φ : G ≃* G ⧸ Subgroup.pathComponentOne G :=
    MulEquiv.ofBijective (QuotientGroup.mk' _) ⟨(MonoidHom.ker_eq_bot_iff _).1
      ((QuotientGroup.ker_mk' _).trans h₀), QuotientGroup.mk'_surjective _⟩
  refine IsFilteredInduced.of_comp φ (h.congr (emptyEquiv G X k q).symm fun g u ↦ ?_)
  refine (LinearEquiv.symm_apply_eq _).2 ?_
  refine Eq.trans ?_ (emptyEquiv_smulPairMap g⁻¹ q _).symm
  exact congrArg _ ((emptyEquiv G X k q).apply_symm_apply u).symm

end Component

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {k : Type} [CommRing k]
  {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-! ### The operation of a class on the rows -/

section Rows

variable (A : SubMulAction G X) {t : ℕ} (ξ : CohomologyGroup k (TopCat.of (MilnorJoin.Base G)) t)

/-- The operation of a class `ξ ∈ H^t(BG; k)` on the row `q` of the page `E_r(X, A)`. -/
def rowOperator (r : ℕ) (hr : 2 ≤ r) (q p : ℕ) :
    ((serreTower A k).spectralSequence.page r (one_le_cast hr)).X ((p : ℤ), (q : ℤ)) →ₗ[k]
      ((serreTower A k).spectralSequence.page r (one_le_cast hr)).X
        (((t + p : ℕ) : ℤ), (q : ℤ)) :=
  classifyingAction k A r hr rfl q ξ

variable {A ξ}

/-- If powers of `ξ` annihilate the element of the second page represented by a cochain, they
annihilate the elements of the later pages represented by this cochain. -/
theorem isKilledBy_filteredPageClass {r : ℕ} (hr : 2 ≤ r) {q d p n : ℕ} (h : p + q = n)
    (x : filteredCochains k (singularProj A) r p n)
    (hx : IsKilledBy (rowOperator A ξ 2 le_rfl q) d p (filteredPageClass k (singularProj A) 2
      one_le_two p q n h ⟨x.1, filteredCochains_anti hr x.2⟩)) :
    IsKilledBy (rowOperator A ξ r hr q) d p
      (filteredPageClass k (singularProj A) r (by omega) p q n h x) := by
  obtain ⟨a, rfl⟩ := surjective_normalizedClass ξ
  induction d generalizing p n with
  | zero =>
    obtain ⟨y, hy, h'⟩ := (filteredPageClass_eq_zero_iff k _ 2 one_le_two p q n h _).1 hx
    exact (filteredPageClass_eq_zero_iff k _ r (by omega) p q n h _).2
      ⟨y, hy, h'.mono (stageSub_mono (by omega))⟩
  | succ d ih =>
    have h₁ := baseAction_filteredPageClass (k := k) (π := singularProj A) r hr rfl h rfl
      (by omega : t + p + q = t + n) a x
    have h₂ := baseAction_filteredPageClass (k := k) (π := singularProj A) 2 le_rfl rfl h rfl
      (by omega : t + p + q = t + n) a ⟨x.1, filteredCochains_anti hr x.2⟩
    have h₃ := ih (by omega : t + p + q = t + n) ⟨_, baseProduct_mem rfl rfl a x⟩
      ((congrArg (IsKilledBy (rowOperator A _ 2 le_rfl q) d (t + p)) h₂).mp hx)
    exact (congrArg (IsKilledBy (rowOperator A _ r hr q) d (t + p)) h₁).mpr h₃

variable [DiscreteTopology G]

/-- **Nilpotent operation on the pages.** Let the representation of `π₀(G)` on `H^q(X, A; k)` be
filtered induced and let `ξ ∈ H^t(BG; k)` vanish on all proper orbits. Then a power of `ξ`
annihilates the row `q` of every page `E_r(X, A)`, `r ≥ 2`. -/
theorem exists_isKilledBy_page (hξ : VanishesOnProperOrbits G ξ) {q : ℕ}
    (hq : IsFilteredInduced (componentRepresentation A k q)) :
    ∃ d, ∀ (r : ℕ) (hr : 2 ≤ r) (p : ℕ) (u : ((serreTower A k).spectralSequence.page r
      (one_le_cast hr)).X ((p : ℤ), (q : ℤ))), IsKilledBy (rowOperator A ξ r hr q) d p u := by
  obtain ⟨d, hd⟩ := exists_isKilledBy (componentRepresentation A k q) hq hξ
  refine ⟨d, fun r hr p u ↦ ?_⟩
  obtain ⟨x, rfl⟩ := surjective_filteredPageClass k (singularProj A) r (by omega) p q _ rfl u
  refine isKilledBy_filteredPageClass hr rfl x ?_
  have h := (hd p (localPageEquiv A k p q (filteredPageClass k (singularProj A) 2 one_le_two p q _
    rfl ⟨x.1, filteredCochains_anti hr x.2⟩))).map (t := 0) (m' := rowOperator A ξ 2 le_rfl q)
      (fun p p' h ↦ h ▸ (localPageEquiv A k p q).symm.toLinearMap) (by
        rintro p _ rfl v
        refine Or.inl ((LinearEquiv.symm_apply_eq _).2 ?_)
        refine Eq.trans ?_ (localPageEquiv_classifyingAction rfl ξ _).symm
        exact congrArg _ ((localPageEquiv A k p q).apply_symm_apply v).symm) (add_zero p)
  exact (congrArg (IsKilledBy _ d p) ((localPageEquiv A k p q).symm_apply_apply _)).mp h

end Rows

/-! ### The differentials into the row zero -/

section RowZero

variable [DiscreteTopology G] {t : ℕ} {ξ : CohomologyGroup k (TopCat.of (MilnorJoin.Base G)) t}

/-- **The differentials into the row zero.** Let `ξ ∈ H^t(BG; k)` vanish on all proper orbits and
let the multiplication by `ξ` be injective. Let the representation of `G` on `H^q(X; k)` be filtered
induced and let `H^s(BG; k) → E_r^{s,0}(X)` be bijective for `r = q + 1` and all `s`. Then the
differentials `d_r : E_r^{p,q}(X) → E_r^{p + r, 0}(X)` are zero. -/
theorem page_d_eq_zero (hξ : VanishesOnProperOrbits G ξ)
    (hξ' : ∀ q, Function.Injective (cohomologyCup (rfl : t + q = t + q) ξ)) {r : ℕ} (hr : 2 ≤ r)
    {q : ℕ} (hqr : q + 1 = r) (hq : IsFilteredInduced (cohomologyRepresentation G k X q))
    (hs : ∀ s, Function.Bijective (rowZeroMap k G X r hr s)) {p s : ℕ} (hp : p + r = s)
    (u : ((serreTower (emptySub G X) k).spectralSequence.page r (one_le_cast hr)).X
      ((p : ℤ), (q : ℤ))) :
    ((serreTower (emptySub G X) k).spectralSequence.page r (one_le_cast hr)).d
      ((p : ℤ), (q : ℤ)) ((s : ℤ), ((0 : ℕ) : ℤ)) u = 0 := by
  obtain ⟨d, hd⟩ := exists_isKilledBy_page (A := emptySub G X) hξ
    (isFilteredInduced_componentRepresentation hq)
  let E (s : ℕ) := LinearEquiv.ofBijective _ (hs s)
  have h₁ := (hd r hr p u).map (t := r) (m' := rowOperator (emptySub G X) ξ r hr 0)
    (fun p s _ ↦ (((serreTower (emptySub G X) k).spectralSequence.page r (one_le_cast hr)).d
      ((p : ℤ), (q : ℤ)) ((s : ℤ), ((0 : ℕ) : ℤ))).hom) (fun p s h v ↦ by
        have h₂ := page_d_classifyingAction r hr rfl h (by omega : 0 + r = q + 1) rfl ξ v
        rcases neg_one_pow_eq_or ℤ t with h' | h'
        · rw [h', one_smul] at h₂
          exact Or.inl h₂
        · rw [h', neg_one_zsmul] at h₂
          exact Or.inr h₂) hp
  have h₂ := h₁.map (t := 0)
    (W := fun q ↦ CohomologyGroup k (TopCat.of (MilnorJoin.Base G)) q)
    (m' := fun q ↦ cohomologyCup rfl ξ)
    (fun s s' h ↦ h ▸ (E s).symm.toLinearMap) (by
      rintro s _ rfl v
      refine Or.inl ((LinearEquiv.symm_apply_eq _).2 ?_)
      refine Eq.trans ?_ (rowZeroMap_cup r hr rfl ξ _).symm
      exact congrArg _ ((E s).apply_symm_apply v).symm) (add_zero s)
  exact (LinearEquiv.map_eq_zero_iff (E s).symm).1 (h₂.eq_zero hξ')

variable {n : ℕ} (h₀ : Function.Bijective fun r : k ↦
  r • (cohomologyOne : CohomologyGroup k (TopCat.of X) 0))
  (hX : ∀ q, 1 ≤ q → q ≤ n → IsFilteredInduced (cohomologyRepresentation G k X q))
  (hξ : VanishesOnProperOrbits G ξ)
  (hξ' : ∀ q, Function.Injective (cohomologyCup (rfl : t + q = t + q) ξ))
include h₀ hX hξ hξ'

/-- **The row zero of the pages `E₂, …, E_{n + 2}`.** Let `X` be a `G`-space such that `H⁰(X; k)` is
free on the unit class and the representations of `G` on `H^q(X; k)`, `1 ≤ q ≤ n`, are filtered
induced. Let `ξ ∈ H^*(BG; k)` be a class that vanishes on all proper orbits such that the
multiplication by `ξ` is injective. Then `H^s(BG; k) → E_r^{s,0}(X)` is bijective for
`2 ≤ r ≤ n + 2`. -/
theorem bijective_rowZeroMap (r : ℕ) (hr : 2 ≤ r) (hr' : r ≤ n + 2) (s : ℕ) :
    Function.Bijective (rowZeroMap k G X r hr s) := by
  induction r, hr using Nat.le_induction generalizing s with
  | base => exact bijective_rowZeroMap_two h₀ s
  | succ r hr ih =>
    have h (s : ℕ) := ih (by omega) s
    exact ⟨injective_rowZeroMap_succ r hr (h s).1 fun p hp u ↦
      page_d_eq_zero hξ hξ' hr (by omega : r - 1 + 1 = r) (hX (r - 1) (by omega) (by omega)) h hp u,
        surjective_rowZeroMap_succ r hr (h s).2⟩

/-- **The differentials `d_r : E_r^{p, r - 1}(X) → E_r^{p + r, 0}(X)`, `2 ≤ r ≤ n + 1`, are zero**
under the assumptions of `bijective_rowZeroMap`. -/
theorem page_d_eq_zero_of_isFilteredInduced {r : ℕ} (hr : 2 ≤ r) (hr' : r ≤ n + 1) {p q s : ℕ}
    (hq : q + 1 = r) (hp : p + r = s) (u : ((serreTower (emptySub G X) k).spectralSequence.page r
      (one_le_cast hr)).X ((p : ℤ), (q : ℤ))) :
    ((serreTower (emptySub G X) k).spectralSequence.page r (one_le_cast hr)).d
      ((p : ℤ), (q : ℤ)) ((s : ℤ), ((0 : ℕ) : ℤ)) u = 0 :=
  page_d_eq_zero hξ hξ' hr hq (hX q (by omega) (by omega))
    (bijective_rowZeroMap h₀ hX hξ hξ' r hr (by omega)) hp u

/-- **Injectivity in the degrees `j ≤ n + 1`.** Under the assumptions of `bijective_rowZeroMap` the
projection `X_G → BG` induces an injective homomorphism `H^j(BG; k) → H^j(X_G; k)` for
`j ≤ n + 1`. -/
theorem injective_projHom_of_isFilteredInduced {j : ℕ} (hj : j ≤ n + 1) :
    Function.Injective (cohomologyMap (K := k) (projHom G X) j) :=
  (injective_rowZeroMap_iff (by omega : 2 ≤ n + 2) (by omega : j < n + 2)).1
    (bijective_rowZeroMap h₀ hX hξ hξ' (n + 2) (by omega) le_rfl j).1

end RowZero

end TopComb.JoinBorel
