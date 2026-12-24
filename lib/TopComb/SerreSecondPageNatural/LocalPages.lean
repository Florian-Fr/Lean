module

public import TopComb.SerreSecondPageNatural.FilteredMaps
public import TopComb.SerreSecondPageNatural.LocalCochains

/-!
# The second page with local coefficients

Let `π : E → S(Y)` be a map of simplicial sets over the singular simplicial set of a space `Y`, with
a chart system and fibre pair `Q`. A system of local coefficients `L` on `Y` represents the
cohomology groups `H^q(Q; k)` of the fibres (`TopComb.ChartSystem.LocalValues`) if every chart `e`
over a simplex `σ` gives an isomorphism of the fibre of `L` at the initial vertex of `σ` with
`H^q(Q; k)`, compatible with the passage to the faces, and such that the classes of a cochain for
the charts over `σ` correspond to one element of the fibre of `L`.

Then the classes of a cochain `x ∈ F^p` of degree `p + q` with `d x ∈ F^{p + 2}` form a normalized
cocycle of `Y` with values in `L`, and this gives an isomorphism `E₂^{p,q} ≅ Hᵖ(Y; L)`
(`TopComb.ChartSystem.LocalValues.secondPageEquiv`), without a hypothesis on the operation of the
structure group. It is natural
(`TopComb.ChartSystem.LocalValues.secondPageEquiv_naturality`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex
  TauCeti.LocalCoefficientSystem

namespace TopComb.ChartSystem

variable {k : Type} [CommRing k] {P Q : SSetPair.{0}} {Y : TopCat.{0}}
  {π : P.right ⟶ TopCat.toSSet.obj Y} {G : Type} {act : G → (Q ⟶ Q)}

/-- A system of local coefficients `L` on `Y` that represents the cohomology groups `H^q(Q; k)` of
the fibres: isomorphisms of its fibres with `H^q(Q; k)` for the charts. -/
structure LocalValues (S : ChartSystem k π act) (q : ℕ)
    (L : LocalCoefficientSystem.{0, 0, 0} k Y) where
  /-- The isomorphism of the fibre of `L` at the initial vertex of `σ` with the cohomology of the
  fibre pair for a chart over `σ`. -/
  equiv : ∀ {p : ℕ} (σ : (TopCat.toSSet.obj Y) _⦋p⦌) (e : S.total _⦋p⦌),
    S.proj.app (op ⦋p⦌) e = σ → (L.obj (initialVertex σ) ≃ₗ[k] (relCochains k Q).homology q)
  symm_valueClass : ∀ {p n : ℕ} (hn : p + q = n) (σ : (TopCat.toSSet.obj Y) _⦋p⦌)
    (e e' : S.total _⦋p⦌) (h : S.proj.app (op ⦋p⦌) e = σ) (h' : S.proj.app (op ⦋p⦌) e' = σ)
    (x : filteredCochains k π 1 p n),
    (equiv σ e h).symm ((S.chart e).valueClass hn x) =
      (equiv σ e' h').symm ((S.chart e').valueClass hn x)
  equiv_map : ∀ {m p : ℕ} (α : ⦋m⦌ ⟶ ⦋p⦌) (σ : (TopCat.toSSet.obj Y) _⦋p⦌) (e : S.total _⦋p⦌)
    (h : S.proj.app (op ⦋p⦌) e = σ)
    (h' : S.proj.app (op ⦋m⦌) (S.total.map α.op e) = (TopCat.toSSet.obj Y).map α.op σ)
    (y : L.obj (initialVertex ((TopCat.toSSet.obj Y).map α.op σ))),
    equiv σ e h (L.map (inv (vertexTransport α.op σ)) y) =
      equiv ((TopCat.toSSet.obj Y).map α.op σ) (S.total.map α.op e) h' y

namespace LocalValues

variable {S : ChartSystem k π act} {q : ℕ} {L : LocalCoefficientSystem.{0, 0, 0} k Y}
  (V : S.LocalValues q L)

/-- The classes of a cochain `x ∈ F^p` with `d x ∈ F^{p + 1}`, as a cochain of `Y` with values in
the system of local coefficients. -/
def valueCochain {p n : ℕ} (hn : p + q = n) :
    filteredCochains k π 1 p n →ₗ[k] (cochainComplex L).X p :=
  (cochainComplexXIso L p).inv.hom ∘ₗ LinearMap.pi fun σ ↦
    (V.equiv σ (S.lift σ) (S.proj_lift σ)).symm.toLinearMap ∘ₗ (S.chart (S.lift σ)).valueClass hn

/-- The value on a simplex, in terms of any chart. -/
theorem equiv_valueCochain {p n : ℕ} (hn : p + q = n) (x : filteredCochains k π 1 p n)
    (σ : (TopCat.toSSet.obj Y) _⦋p⦌) (e : S.total _⦋p⦌) (h : S.proj.app (op ⦋p⦌) e = σ) :
    V.equiv σ e h (cochainComplexEval L p σ (V.valueCochain hn x)) =
      (S.chart e).valueClass hn x := by
  have h₁ : cochainComplexEval L p σ (V.valueCochain hn x) =
      (V.equiv σ (S.lift σ) (S.proj_lift σ)).symm ((S.chart (S.lift σ)).valueClass hn x) :=
    cochainComplexXIso_inv_eval L p _ σ
  rw [h₁, V.symm_valueClass hn σ (S.lift σ) e (S.proj_lift σ) h x, LinearEquiv.apply_symm_apply]

theorem isNormalizedLocal_valueCochain {p n : ℕ} (hn : p + q = n)
    (x : filteredCochains k π 1 p n) : IsNormalizedLocal L (V.valueCochain hn x) := fun σ hσ ↦ by
  refine (V.equiv σ (S.lift σ) (S.proj_lift σ)).injective ?_
  rw [V.equiv_valueCochain, map_zero]
  exact SimplexChart.valueClass_eq_zero_of_degenerate _ (by rwa [S.proj_lift]) hn x

/-- The coboundary of the cochain of classes is the cochain of classes of the coboundary. -/
theorem d_valueCochain {p n : ℕ} (hn : p + q = n) (x : filteredCochains k π 1 p n) :
    (cochainComplex L).d p (p + 1) (V.valueCochain hn x) =
      V.valueCochain (by omega : p + 1 + q = n + 1) (SimplexChart.cobdElt x) := by
  refine cochainComplex_ext L fun σ ↦ ?_
  obtain ⟨e, rfl⟩ := S.surjective σ
  refine (V.equiv _ e rfl).injective ?_
  rw [V.equiv_valueCochain, S.valueClass_cobd e hn, cochainComplex_d_eval, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h : S.proj.app (op ⦋p⦌) (S.total.δ j e) =
      (TopCat.toSSet.obj Y).δ j (S.proj.app (op ⦋p + 1⦌) e) := SSet.δ_naturality_apply _ _ _
  rw [map_zsmul]
  refine congrArg _ ((V.equiv_map (SimplexCategory.δ j) _ e rfl h _).trans ?_)
  exact V.equiv_valueCochain hn x _ _ h

/-- The normalized cocycle of the classes of a cochain `x ∈ F^p` with `d x ∈ F^{p + 2}`. -/
def valueCocycle {p n : ℕ} (hn : p + q = n) :
    filteredCochains k π 2 p n →ₗ[k] localCocycles L p :=
  (V.valueCochain hn ∘ₗ toOne one_le_two).codRestrict _ fun x ↦
    ⟨V.isNormalizedLocal_valueCochain hn _, by
      refine (V.d_valueCochain hn _).trans (cochainComplex_ext L fun σ ↦ ?_)
      refine (V.equiv σ (S.lift σ) (S.proj_lift σ)).injective ?_
      rw [V.equiv_valueCochain, map_zero, map_zero]
      exact SimplexChart.valueClass_eq_zero_of_vanishesOn _ _ _ x.2.2⟩

theorem valueCocycle_coe {p n : ℕ} (hn : p + q = n) (x : filteredCochains k π 2 p n) :
    (V.valueCocycle hn x).1 = V.valueCochain hn (toOne one_le_two x) := rfl

theorem exists_valueCochain_eq {p n : ℕ} (hn : p + q = n) {c : (cochainComplex L).X p}
    (hc : IsNormalizedLocal L c) : ∃ x : filteredCochains k π 1 p n, V.valueCochain hn x = c := by
  obtain ⟨x, hx⟩ := S.trivialSystem.exists_valueClass_eq hn fun σ ↦
    V.equiv σ.1 (S.lift σ.1) (S.proj_lift σ.1) (cochainComplexEval L p σ.1 c)
  refine ⟨x, cochainComplex_ext L fun σ ↦ ?_⟩
  by_cases hσ : σ ∈ (TopCat.toSSet.obj Y).degenerate p
  · rw [V.isNormalizedLocal_valueCochain hn x σ hσ, hc σ hσ]
  · refine (V.equiv σ (S.lift σ) (S.proj_lift σ)).injective ((V.equiv_valueCochain hn x σ _ _).trans
      ((S.trivialSystem_valueClass σ hn x).symm.trans (hx ⟨σ, hσ⟩)))

theorem exists_of_valueCochain_eq_zero {p n : ℕ} (hn : p + q = n) {x : filteredCochains k π 1 p n}
    (hx : V.valueCochain hn x = 0) :
    ∃ y, VanishesOn (stageSub π (p + 1)) y ∧ IsRelCobd (stageSub π p) (x.1 - y) :=
  S.trivialSystem.exists_of_valueClass_eq_zero hn x fun σ ↦
    (S.trivialSystem_valueClass σ.1 hn x).trans (by
      rw [← V.equiv_valueCochain hn x σ.1 _ (S.proj_lift σ.1), hx, map_zero, map_zero])

/-- Every normalized cocycle of `Y` with values in `L` is the cochain of classes of a cochain
`x ∈ F^p` with `d x ∈ F^{p + 2}`. -/
theorem surjective_valueCocycle {p n : ℕ} (hn : p + q = n) :
    Function.Surjective (V.valueCocycle (p := p) hn) := by
  intro u
  obtain ⟨x, hx⟩ := V.exists_valueCochain_eq hn u.2.1
  obtain ⟨y, hy, w, hw, h⟩ := V.exists_of_valueCochain_eq_zero
    (by omega : p + 1 + q = n + 1) (x := SimplexChart.cobdElt x) (by
      rw [← V.d_valueCochain hn, hx, u.2.2])
  have h' : simplexCobd _ n (x.1 - w) = y := by
    rw [map_sub, h]
    exact sub_sub_cancel _ _
  let w' : filteredCochains k π 1 p n := ⟨w, mem_filteredCochains_of_vanishesOn hw⟩
  refine ⟨⟨x.1 - w, x.2.1.sub (hw.mono (stageSub_mono (Nat.le_succ p))), h' ▸ hy⟩, ?_⟩
  have h₁ : V.valueCochain hn w' = 0 := cochainComplex_ext L fun σ ↦ by
    refine (V.equiv σ (S.lift σ) (S.proj_lift σ)).injective ?_
    rw [V.equiv_valueCochain, map_zero, map_zero]
    exact SimplexChart.valueClass_eq_zero_of_vanishesOn _ hn w' hw
  refine Subtype.ext ?_
  change V.valueCochain hn (x - w') = u.1
  rw [map_sub, h₁, sub_zero, hx]

theorem valueCochain_eq_of_isRelCobd {p n : ℕ} (hn : p + q = n) (x x' : filteredCochains k π 1 p n)
    {y : P.right _⦋n⦌ → k} (hy : VanishesOn (stageSub π (p + 1)) y)
    (h : IsRelCobd (stageSub π p) (x.1 - x'.1 - y)) :
    V.valueCochain hn x = V.valueCochain hn x' := cochainComplex_ext L fun σ ↦ by
  refine (V.equiv σ (S.lift σ) (S.proj_lift σ)).injective ?_
  rw [V.equiv_valueCochain, V.equiv_valueCochain]
  exact SimplexChart.valueClass_eq_of_isRelCobd _ hn x x' hy h

/-- The kernel of the map from the cochains to `E₂^{p,q}` in terms of the classes. -/
theorem exists_isRelCobd_iff_localClass_eq_zero {p n : ℕ} (hn : p + q = n)
    (x : filteredCochains k π 2 p n) :
    (∃ y, VanishesOn (stageSub π (p + 1)) y ∧ IsRelCobd (stageSub π (p + 1 - 2)) (x.1 - y)) ↔
      localClass L p (V.valueCocycle hn x) = 0 := by
  cases p with
  | zero =>
    rw [localClass_zero_eq_zero_iff, Subtype.ext_iff]
    refine ⟨fun ⟨y, hy, h⟩ ↦ ?_, fun h ↦ V.exists_of_valueCochain_eq_zero hn h⟩
    refine (V.valueCochain_eq_of_isRelCobd hn (toOne one_le_two x) 0 hy ?_).trans (map_zero _)
    rw [Submodule.coe_zero, sub_zero]
    exact h
  | succ p =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨p + q, by omega⟩
    have hm : p + q = m := by omega
    rw [localClass_eq_zero_iff]
    constructor
    · rintro ⟨y, hy, w, hw, h⟩
      let W : filteredCochains k π 1 p m :=
        ⟨w, hw, h ▸ x.2.1.sub (hy.mono (stageSub_mono (Nat.le_succ _)))⟩
      refine ⟨V.valueCochain hm W, V.isNormalizedLocal_valueCochain hm W, ?_⟩
      rw [V.d_valueCochain hm]
      refine (V.valueCochain_eq_of_isRelCobd hn (toOne one_le_two x) _ hy ?_).symm
      have h₀ : x.1 - simplexCobd _ m w - y = 0 := by
        rw [h]
        abel
      change IsRelCobd _ (x.1 - simplexCobd _ m w - y)
      rw [h₀]
      exact isRelCobd_zero _
    · rintro ⟨b, hb, hb'⟩
      obtain ⟨W, rfl⟩ := V.exists_valueCochain_eq hm hb
      obtain ⟨y, hy, h⟩ := V.exists_of_valueCochain_eq_zero hn
        (x := toOne one_le_two x - SimplexChart.cobdElt W) (by
          rw [map_sub, ← V.d_valueCochain hm, hb', valueCocycle_coe, sub_self])
      refine ⟨y, hy, ?_⟩
      have h₁ : IsRelCobd (stageSub π p) (simplexCobd _ m W.1) := ⟨W.1, W.2.1, rfl⟩
      have h₂ := (h.mono (stageSub_mono (Nat.le_succ p))).add h₁
      have h₃ : (toOne one_le_two x - SimplexChart.cobdElt W).1 - y + simplexCobd _ m W.1 =
          x.1 - y := by
        change x.1 - simplexCobd _ m W.1 - y + simplexCobd _ m W.1 = x.1 - y
        abel
      exact h₃ ▸ h₂

theorem exists_secondPageEquiv (p : ℕ) :
    ∃ e : ((skeletalTower k π).spectralSequence.page 2).X ((p : ℤ), (q : ℤ)) ≃ₗ[k]
        cohomology L p,
      ∀ x, e (filteredPageClass k π 2 one_le_two p q _ rfl x) =
        localClass L p (V.valueCocycle rfl x) :=
  exists_linearEquiv_of_ker_eq _ (localClass L p ∘ₗ V.valueCocycle rfl)
    (surjective_filteredPageClass k π 2 one_le_two p q _ rfl)
    ((surjective_localClass L p).comp (V.surjective_valueCocycle rfl))
    fun x ↦ (filteredPageClass_eq_zero_iff k π 2 one_le_two p q _ rfl x).trans
      (V.exists_isRelCobd_iff_localClass_eq_zero rfl x)

/-- **The second page with local coefficients**: the isomorphism `E₂^{p,q} ≅ Hᵖ(Y; L)` that maps the
element represented by a cochain to the class of the cocycle of its classes over the singular
simplices of `Y`. -/
def secondPageEquiv (p : ℕ) :
    ((skeletalTower k π).spectralSequence.page 2).X ((p : ℤ), (q : ℤ)) ≃ₗ[k] cohomology L p :=
  (V.exists_secondPageEquiv p).choose

theorem secondPageEquiv_filteredPageClass (p : ℕ) {n : ℕ} (hn : p + q = n)
    (x : filteredCochains k π 2 p n) :
    V.secondPageEquiv p (filteredPageClass k π 2 one_le_two p q n hn x) =
      localClass L p (V.valueCocycle hn x) := by
  subst hn
  exact (V.exists_secondPageEquiv p).choose_spec x

/-- **Naturality of the second page with local coefficients.** Let `Φ : (E, Z) → (E', Z')` be a map
over `S(Y)` and `φ` a map of the fibre pairs such that every chart `e` for `E` has a chart `e'` for
`E'` over the same simplex with `Φ ∘ T = T' ∘ (id × φ)`, and let `η : L' → L` be a homomorphism of
systems of local coefficients that corresponds to `φ^*` for these charts. Then the map
`E₂^{p,q}(E', Z') → E₂^{p,q}(E, Z)` corresponds to `η : Hᵖ(Y; L') → Hᵖ(Y; L)`. -/
theorem secondPageEquiv_naturality {P' Q' : SSetPair.{0}} {π' : P'.right ⟶ TopCat.toSSet.obj Y}
    {G' : Type} {act' : G' → (Q' ⟶ Q')} {S' : ChartSystem k π' act'}
    {L' : LocalCoefficientSystem.{0, 0, 0} k Y} (V' : S'.LocalValues q L') (Φ : P ⟶ P')
    (hΦ : Φ.right ≫ π' = π) (φ : Q ⟶ Q') (η : L' ⟶ L)
    (hS : ∀ {p : ℕ} (e : S.total _⦋p⦌), ∃ e' : S'.total _⦋p⦌,
      ∃ h' : S'.proj.app (op ⦋p⦌) e' = S.proj.app (op ⦋p⦌) e,
        (S.chart e).toHom ≫ Φ.right = Δ[p] ◁ φ.right ≫ (S'.chart e').toHom ∧
          ∀ y, V.equiv _ e rfl (η.app _ y) = relPullback k φ q (V'.equiv _ e' h' y))
    (p : ℕ) (u : ((skeletalTower k π').spectralSequence.page 2).X ((p : ℤ), (q : ℤ))) :
    V.secondPageEquiv p (((skeletalSequenceMap k Φ hΦ).hom 2 one_le_two).f ((p : ℤ), (q : ℤ)) u) =
      cohomologyCoefficientMap η p (V'.secondPageEquiv p u) := by
  obtain ⟨x, rfl⟩ := surjective_filteredPageClass k π' 2 one_le_two p q _ rfl u
  refine (congrArg _ (skeletalSequenceMap_filteredPageClass Φ hΦ 2 one_le_two p q _ rfl x)).trans ?_
  rw [secondPageEquiv_filteredPageClass, secondPageEquiv_filteredPageClass,
    cohomologyCoefficientMap_localClass]
  refine congrArg _ (Subtype.ext (cochainComplex_ext L fun σ ↦ ?_))
  obtain ⟨e, rfl⟩ := S.surjective σ
  obtain ⟨e', h', h, hη⟩ := hS e
  refine (V.equiv _ e rfl).injective ?_
  refine (V.equiv_valueCochain rfl _ _ e rfl).trans ?_
  refine (SimplexChart.valueClass_filteredPull Φ hΦ (S.chart e) ((S'.chart e').copy h') φ h rfl
    (toOne one_le_two x)).trans ?_
  refine Eq.trans ?_ ((congrArg _ (cochainComplexCoefficientMap_eval η p _ _)).trans (hη _)).symm
  refine congrArg (relPullback k φ q) ((SimplexChart.valueClass_congr rfl rfl _).trans ?_)
  exact (V'.equiv_valueCochain rfl _ _ e' h').symm

end LocalValues

end TopComb.ChartSystem
