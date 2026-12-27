module

public import TopComb.ConfigurationIndex.ChangeOfGroup

/-!
# Transgression from the cohomology of the fibre

Let `G` be a topological group, `X` a `G`-space and `X → X_G → BG` the Borel construction. A class
`u ∈ Hⁿ(X; k)` *transgresses* to a class `a ∈ Hⁿ⁺¹(BG; k)` if there is a cochain `w` of `X_G` whose
coboundary is the pullback of a cocycle for `a` and whose restriction to the fibre is a cocycle for
`u` (`TopComb.JoinBorel.Transgresses`).

* `exists_transgresses`: if `a` is zero in `Hⁿ⁺¹(X_G; k)`, some class `u` transgresses to `a`.
* `Transgresses.exists_cohomologyMap_fiberIncl_eq`: restriction to a `K`-space `Y` for a
  homomorphism `φ : K → G` and a `φ`-equivariant map `f : Y → X`. If `u` transgresses to `a` and
  `(Bφ)^* a` belongs to the partial index `Index^{n + 1}(Y)`, then `f^* u` lies in the image of
  `Hⁿ(Y_K; k) → Hⁿ(Y; k)`.
* `eq_zero_of_transgresses_mem`: let `G` be discrete, let `H^q(X; k)` be filtered induced for
  `1 ≤ q < n`, and let `L ⊆ Hⁿ(X; k)` be an invariant submodule that is filtered induced. If every
  class that transgresses to `a` lies in `L` and `a` is zero in `Hⁿ⁺¹(X_G; k)`, then `a = 0`. This
  is a refinement of the injectivity theorem for filtered induced representations: the row `n`
  itself need not be filtered induced.

References: P. V. M. Blagojević, W. Lück, G. M. Ziegler, *Equivariant topology of configuration
spaces*, J. Topology 8 (2015), Sections 4 and 7; J. McCleary, *A User's Guide to Spectral
Sequences*, Section 6.2.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex
  TauCeti.LocalCoefficientSystem TopComb.ConfigurationIndex

namespace TopComb.JoinBorel

variable {k : Type} [CommRing k]

local notation "kk" => ModuleCat.of k k

/-! ### Transgressive classes -/

section Transgression

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : Type}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- The class `u ∈ Hⁿ(X; k)` of the fibre over the point `e` of `EG` **transgresses** to the class
`a ∈ Hⁿ⁺¹(BG; k)`: there is a cochain `w` of `X_G` whose coboundary is the pullback of a normalized
cocycle for `a` and whose restriction to the fibre is a cocycle for `u`. -/
def Transgresses {n : ℕ} (e : MilnorJoin G) (u : CohomologyGroup k (TopCat.of X) n)
    (a : CohomologyGroup k (TopCat.of (MilnorJoin.Base G)) (n + 1)) : Prop :=
  ∃ (c : normalizedCocycles (TopCat.toSSet.obj (TopCat.of (MilnorJoin.Base G))) kk (n + 1))
    (w : (TopCat.toSSet.obj (TopCat.of (Space G X))) _⦋n⦌ → k),
    normalizedClass _ kk (n + 1) c = a ∧
      simplexCobd _ n w = c.1 ∘ (TopCat.toSSet.map (projHom G X)).app (op ⦋n + 1⦌) ∧
        IsClassOfValues u (w ∘ (TopCat.toSSet.map (fiberIncl G X e)).app (op ⦋n⦌))

omit [IsTopologicalGroup G] [ContinuousSMul G X] in
/-- A simplex of a fibre lies over a constant simplex of the base. -/
theorem singularSimplex_projHom_fiberIncl (e : MilnorJoin G) {m : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌) :
    (TopCat.toSSet.map (projHom G X)).app _ ((TopCat.toSSet.map (fiberIncl G X e)).app _ σ) =
      (TopCat.toSSet.obj (TopCat.of (MilnorJoin.Base G))).map
        (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op ((singularQuotient G).app _ (pointSimplex e)) :=
  singularSimplex.injective (ContinuousMap.ext fun _ ↦ rfl)

omit [IsTopologicalGroup G] [ContinuousSMul G X] in
/-- If `a ∈ Hⁿ⁺¹(BG; k)` is zero in `Hⁿ⁺¹(X_G; k)`, some class of the fibre transgresses to `a`. -/
theorem exists_transgresses {n : ℕ} (e : MilnorJoin G)
    {a : CohomologyGroup k (TopCat.of (MilnorJoin.Base G)) (n + 1)}
    (ha : cohomologyMap (projHom G X) (n + 1) a = 0) :
    ∃ u : CohomologyGroup k (TopCat.of X) n, Transgresses e u a := by
  obtain ⟨c, rfl⟩ := surjective_normalizedClass a
  obtain ⟨w, -, hw⟩ := ((isClassOfValues_normalizedClass c).map (projHom G X)).isRelCobd ha
  have h : simplexCobd _ n (w ∘ (TopCat.toSSet.map (fiberIncl G X e)).app (op ⦋n⦌)) = 0 := by
    refine (simplexCobd_comp (TopCat.toSSet.map (fiberIncl G X e)) w).trans ?_
    rw [hw]
    funext σ
    refine (congrArg c.1 (singularSimplex_projHom_fiberIncl e σ)).trans (c.2.1 _ ?_)
    exact ⟨0, Nat.succ_pos n, _, _, rfl⟩
  obtain ⟨u, hu⟩ := exists_isClassOfValues h
  exact ⟨u, c, w, rfl, hw, hu⟩

end Transgression

/-! ### Restriction along a homomorphism -/

/-- A cochain that vanishes over the vertices of the base vanishes on the simplices of a fibre. -/
theorem comp_fiberIncl_eq_zero {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    {Y : Type} [TopologicalSpace Y] [MulAction K Y] [ContinuousSMul K Y] (e : MilnorJoin K) {n : ℕ}
    {w : (singularPair (emptySub K Y)).right _⦋n⦌ → k}
    (hw : VanishesOn (stageSub (singularProj (emptySub K Y)) 1) w)
    (σ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋n⦌) :
    w ((TopCat.toSSet.map (fiberIncl K Y e)).app (op ⦋n⦌) σ) = 0 := by
  refine hw _ (mem_stageSub.2 (Or.inl ?_))
  have h : (singularProj (emptySub K Y)).app (op ⦋n⦌)
      ((TopCat.toSSet.map (fiberIncl K Y e)).app (op ⦋n⦌) σ) = _ :=
    singularSimplex_projHom_fiberIncl (X := Y) e σ
  rw [h]
  exact (SSet.skeleton _ 1).map _ (SSet.mem_skeleton _ _ Nat.zero_lt_one)

section Restriction

variable {K G : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {Y X : Type} [TopologicalSpace Y] [MulAction K Y]
  [ContinuousSMul K Y] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

omit [IsTopologicalGroup G] [ContinuousSMul G X] in
/-- **Restriction of transgressive classes.** Let `φ : K → G` be a continuous homomorphism and
`f : Y → X` a map with `f (g y) = φ(g) f(y)`. Let `u ∈ Hⁿ(X; k)` transgress to `a ∈ Hⁿ⁺¹(BG; k)`,
and let `(Bφ)^* a` belong to the partial index `Index^{n + 1}(Y)`. Then `f^* u` is the restriction
to the fibre of a class of `Hⁿ(Y_K; k)`. -/
theorem Transgresses.exists_cohomologyMap_fiberIncl_eq {n : ℕ} (hn : 1 ≤ n) (φ : K →ₜ* G)
    (f : C(Y, X)) (hf : ∀ (g : K) y, f (g • y) = φ g • f y) {e : MilnorJoin K}
    {u : CohomologyGroup k (TopCat.of X) n}
    {a : CohomologyGroup k (TopCat.of (MilnorJoin.Base G)) (n + 1)}
    (h : Transgresses (MilnorJoin.mapHom φ e) u a)
    (ha : cohomologyMap (TopCat.ofHom (classifyingMap φ)) (n + 1) a ∈
      partialIndex K k Y (n + 1) (n + 1)) :
    ∃ v : CohomologyGroup k (TopCat.of (Space K Y)) n,
      cohomologyMap (fiberIncl K Y e) n v = cohomologyMap (TopCat.ofHom f) n u := by
  obtain ⟨c, w, rfl, hw, hu⟩ := h
  let β : TopCat.of (MilnorJoin.Base K) ⟶ TopCat.of (MilnorJoin.Base G) :=
    TopCat.ofHom (classifyingMap φ)
  let Φ : TopCat.of (Space K Y) ⟶ TopCat.of (Space G X) := TopCat.ofHom (change φ f hf)
  have hΦ₀ : Φ ≫ projHom G X = projHom K Y ≫ β := congrArg TopCat.ofHom (proj_comp_change φ f hf)
  have hΦ : TopCat.toSSet.map Φ ≫ TopCat.toSSet.map (projHom G X) =
      TopCat.toSSet.map (projHom K Y) ≫ TopCat.toSSet.map β := by
    rw [← Functor.map_comp, hΦ₀, Functor.map_comp]
  rw [cohomologyMap_normalizedClass, mem_partialIndex_iff (by omega : 2 ≤ n + 1),
    rowZeroMap_normalizedClass_eq_zero_iff, show n + 1 + 1 - (n + 1) = 1 by omega] at ha
  obtain ⟨w', hw', hd⟩ : ∃ w' : (TopCat.toSSet.obj (TopCat.of (Space K Y))) _⦋n⦌ → k,
    VanishesOn (stageSub (singularProj (emptySub K Y)) 1) w' ∧
      simplexCobd (TopCat.toSSet.obj (TopCat.of (Space K Y))) n w' = (pullCochain Y (n + 1)
        (pullNormalizedCocycle (TopCat.toSSet.map β) c)).1 := ha
  let w₁ : (TopCat.toSSet.obj (TopCat.of (Space K Y))) _⦋n⦌ → k :=
    w ∘ (TopCat.toSSet.map Φ).app (op ⦋n⦌)
  have h₁ : simplexCobd (TopCat.toSSet.obj (TopCat.of (Space K Y))) n w₁ =
      simplexCobd (TopCat.toSSet.obj (TopCat.of (Space K Y))) n w' := by
    refine (simplexCobd_comp (TopCat.toSSet.map Φ) w).trans (Eq.trans ?_ hd.symm)
    rw [hw]
    exact funext fun σ ↦ congrArg c.1 (congrArg (fun F ↦ F.app (op ⦋n + 1⦌) σ) hΦ)
  obtain ⟨v, hv⟩ := exists_isClassOfValues (Y := TopCat.of (Space K Y)) (p := n) (a := w₁ - w')
    (by rw [map_sub, h₁, sub_self])
  refine ⟨v, (hv.map (fiberIncl K Y e)).eq ?_⟩
  have h₂ : (w₁ - w') ∘ (TopCat.toSSet.map (fiberIncl K Y e)).app (op ⦋n⦌) =
      (w ∘ (TopCat.toSSet.map (fiberIncl G X (MilnorJoin.mapHom φ e))).app (op ⦋n⦌)) ∘
        (TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋n⦌) := by
    funext σ
    have h₃ : w' ((TopCat.toSSet.map (fiberIncl K Y e)).app (op ⦋n⦌) σ) = 0 :=
      comp_fiberIncl_eq_zero e hw' σ
    refine (congrArg (w₁ ((TopCat.toSSet.map (fiberIncl K Y e)).app (op ⦋n⦌) σ) - ·) h₃).trans
      ((sub_zero _).trans (congrArg w ?_))
    exact singularSimplex.injective (ContinuousMap.ext fun _ ↦ rfl)
  rw [h₂]
  exact hu.map (TopCat.ofHom f)

end Restriction

/-! ### Transgression and filtered induced submodules -/

section Criterion

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : Type}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- The class of a cochain for the chart over a point `e` of `EG` is the class of its restriction
to the fibre over `e`. -/
theorem emptyEquiv_valueClass_pointSimplex {n : ℕ} (e : MilnorJoin G)
    (x : filteredCochains k (singularProj (emptySub G X)) 1 0 n)
    {u : CohomologyGroup k (TopCat.of X) n}
    (hu : IsClassOfValues u (x.1 ∘ (TopCat.toSSet.map (fiberIncl G X e)).app (op ⦋n⦌))) :
    emptyEquiv G X k n (((chartSystem (emptySub G X) k).chart (pointSimplex e)).valueClass
      (zero_add n) x) = u := by
  let T := (chartSystem (emptySub G X) k).chart (pointSimplex e)
  let z : relCocycles k (singularFibre (emptySub G X)) n :=
    ⟨_, T.shuffleValue_pull_mem (zero_add n) x.2⟩
  have h : z.1 = x.1 ∘ (TopCat.toSSet.map (fiberIncl G X e)).app (op ⦋n⦌) :=
    funext fun f ↦ (shuffleValue_zero_left n (zero_add n) _ f).trans
      (congrArg x.1 (isFibre_fiberAt (k := k) (emptySub G X) e n f).symm)
  have h₁ := isClassOfValues_singularCohomologyπ
    (P := TopPair.ofSubset (X := TopCat.of X) (emptySub G X : Set X)) z
  rw [h] at h₁
  exact h₁.eq hu

variable [DiscreteTopology G]

/-- The invariant submodule of `Hⁿ(X, ∅; k)` that corresponds to an invariant submodule of
`Hⁿ(X; k)`. -/
def componentSubrepresentation {n : ℕ} (L : Subrepresentation (cohomologyRepresentation G k X n)) :
    Subrepresentation (componentRepresentation (emptySub G X) k n) where
  toSubmodule := L.toSubmodule.comap (emptyEquiv G X k n).toLinearMap
  apply_mem_toSubmodule g v hv := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
    have h := L.apply_mem_toSubmodule g hv
    exact (congrArg (· ∈ L.toSubmodule) (emptyEquiv_smulPairMap g⁻¹ n v)).mpr h

/-- For a discrete group the submodule of `Hⁿ(X, ∅; k)` is filtered induced as a representation of
`π₀(G)` if the submodule of `Hⁿ(X; k)` is. -/
theorem isFilteredInduced_componentSubrepresentation {n : ℕ}
    {L : Subrepresentation (cohomologyRepresentation G k X n)}
    (hL : IsFilteredInduced L.toRepresentation) :
    IsFilteredInduced (componentSubrepresentation L).toRepresentation := by
  have h₀ : Subgroup.pathComponentOne G = ⊥ := by
    refine (Subgroup.eq_bot_iff_forall _).2 fun g hg ↦ ?_
    obtain ⟨γ⟩ : Joined 1 g := hg
    have h₁ := γ.continuous.isConst_of_preconnectedSpace 0 1
    exact γ.target.symm.trans (h₁.symm.trans γ.source)
  let φ : G ≃* G ⧸ Subgroup.pathComponentOne G :=
    MulEquiv.ofBijective (QuotientGroup.mk' _) ⟨(MonoidHom.ker_eq_bot_iff _).1
      ((QuotientGroup.ker_mk' _).trans h₀), QuotientGroup.mk'_surjective _⟩
  let E : L.toSubmodule ≃ₗ[k] (componentSubrepresentation L).toSubmodule :=
    ((emptyEquiv G X k n).ofSubmodule' L.toSubmodule).symm
  refine IsFilteredInduced.of_comp φ (hL.congr E fun g u ↦ ?_)
  refine (LinearEquiv.symm_apply_eq _).2 (Subtype.ext ?_)
  refine Eq.trans ?_ (emptyEquiv_smulPairMap g⁻¹ n _).symm
  exact congrArg _ ((emptyEquiv G X k n).apply_symm_apply u.1).symm

variable {t : ℕ} {ξ : CohomologyGroup k (TopCat.of (MilnorJoin.Base G)) t}

/-- **Transgression and filtered induced submodules.** Let `G` be a discrete group and `X` a
`G`-space such that `H⁰(X; k)` is free on the unit class and the representations of `G` on
`H^q(X; k)`, `1 ≤ q < n`, are filtered induced. Let `ξ ∈ H^*(BG; k)` be a class that vanishes on all
proper orbits such that the multiplication by `ξ` is injective. Let `L ⊆ Hⁿ(X; k)` be an invariant
submodule that is filtered induced as a representation. If `a ∈ Hⁿ⁺¹(BG; k)` is zero in
`Hⁿ⁺¹(X_G; k)` and every class that transgresses to `a` lies in `L`, then `a = 0`. -/
theorem eq_zero_of_transgresses_mem {n : ℕ} (hn : 1 ≤ n)
    (h₀ : Function.Bijective fun r : k ↦ r • (cohomologyOne : CohomologyGroup k (TopCat.of X) 0))
    (hX : ∀ q, 1 ≤ q → q < n → IsFilteredInduced (cohomologyRepresentation G k X q))
    (hξ : VanishesOnProperOrbits G ξ)
    (hξ' : ∀ q, Function.Injective (cohomologyCup (rfl : t + q = t + q) ξ))
    (L : Subrepresentation (cohomologyRepresentation G k X n))
    (hL : IsFilteredInduced L.toRepresentation)
    {a : CohomologyGroup k (TopCat.of (MilnorJoin.Base G)) (n + 1)}
    (ha : cohomologyMap (projHom G X) (n + 1) a = 0) (e₀ : MilnorJoin G)
    (haL : ∀ u : CohomologyGroup k (TopCat.of X) n, Transgresses e₀ u a → u ∈ L.toSubmodule) :
    a = 0 := by
  obtain ⟨u, hu⟩ := exists_transgresses e₀ ha
  have huL := haL u hu
  obtain ⟨c, w, rfl, hw, hu⟩ := hu
  let A := emptySub G X
  let S := chartSystem A k
  let x : filteredCochains k (singularProj A) (n + 1) 0 n :=
    ⟨w, vanishesOn_stageSub_zero fun σ hσ ↦ (notMem_pairSub_emptySub σ hσ).elim, by
      change VanishesOn _ (simplexCobd (TopCat.toSSet.obj (TopCat.of (Space G X))) n w)
      rw [hw, zero_add]
      exact (pullCochain X (n + 1) c).2.1⟩
  let x₂ : filteredCochains k (singularProj A) 2 0 n :=
    ⟨x.1, filteredCochains_anti (by omega) x.2⟩
  let N := componentSubrepresentation L
  let ρ := componentRepresentation A k n
  let ι : N.toSubmodule →ₗ[k] pairCohomology A k n := N.toSubmodule.subtype
  have hι : ∀ g m, ι (N.toRepresentation g m) = ρ g (ι m) := fun _ _ ↦ rfl
  -- the values of the cochain lie in `L`
  let V := pairCohomologyValues A k n
  let y := V.valueCochain (zero_add n) (toOne one_le_two x₂)
  have hy (e : (joinSimplices G) _⦋0⦌) : liftValue ρ e y =
      (S.chart (pointSimplex e₀)).valueClass (zero_add n) (toOne one_le_two x₂) :=
    (V.equiv_valueCochain (zero_add n) _ _ e rfl).trans (S.valueClass_eq_of_mem_two e _ x₂)
  have hv : (S.chart (pointSimplex e₀)).valueClass (zero_add n) (toOne one_le_two x₂) ∈
      N.toSubmodule := by
    change emptyEquiv G X k n _ ∈ L.toSubmodule
    rw [emptyEquiv_valueClass_pointSimplex e₀ (toOne one_le_two x₂) hu]
    exact huL
  obtain ⟨y', hy'⟩ := exists_liftValue N.toRepresentation
    (fun e : (joinSimplices G) _⦋0⦌ ↦ (⟨_, hv⟩ : N.toSubmodule)) fun g e ↦ by
      refine Subtype.ext (Eq.trans ?_ (hι _ _).symm)
      refine (hy ((joinSmul g).app _ e)).symm.trans ((liftValue_joinSmul ρ g e y).trans ?_)
      exact congrArg (ρ _) (hy e)
  have hyy' : (cochainComplexCoefficientMap (componentSystemMap ι hι)).f 0 y' = y :=
    liftValue_ext ρ fun e ↦ (liftValue_coefficientMap ι hι y' e).trans
      ((congrArg ι (hy' e)).trans (hy e).symm)
  have hdy : (cochainComplex (componentSystem ρ)).d 0 1 y = 0 :=
    (V.valueCocycle (zero_add n) x₂).2.2
  have hdy' : (cochainComplex (componentSystem N.toRepresentation)).d 0 1 y' = 0 := by
    refine injective_cochainComplexCoefficientMap ι hι Subtype.val_injective 1 ?_
    refine (ConcreteCategory.congr_hom
      ((cochainComplexCoefficientMap (componentSystemMap ι hι)).comm 0 1) y').symm.trans ?_
    exact ((congrArg _ hyy').trans hdy).trans (map_zero _).symm
  have hv' : cohomologyCoefficientMap (componentSystemMap ι hι) 0 (kerClass y' hdy') =
      localPageEquiv A k 0 n (filteredPageClass k (singularProj A) 2 one_le_two 0 n n
        (zero_add n) x₂) := by
    refine (cohomologyCoefficientMap_kerClass ι hι y' hdy').trans ?_
    refine Eq.trans ?_ (V.secondPageEquiv_filteredPageClass 0 (zero_add n) x₂).symm
    exact kerClass_congr hyy' _
  -- a power of `ξ` annihilates the element of the second page
  obtain ⟨d, hd⟩ := exists_isKilledBy N.toRepresentation
    (isFilteredInduced_componentSubrepresentation hL) hξ
  have h₁ := (hd 0 (kerClass y' hdy')).map (t := 0) (m' := coefficientProduct ρ ξ)
    (fun p p' h ↦ h ▸ (cohomologyCoefficientMap (componentSystemMap ι hι) p).hom) (by
      rintro p _ rfl v
      exact Or.inl (cohomologyCoefficientMap_coefficientProduct ι hι ξ v)) (add_zero 0)
  have h₂ := ((congrArg (IsKilledBy (coefficientProduct ρ ξ) d 0) hv').mp h₁).map (t := 0)
    (m' := rowOperator A ξ 2 le_rfl n)
    (fun p p' h ↦ h ▸ (localPageEquiv A k p n).symm.toLinearMap) (by
      rintro p _ rfl v
      refine Or.inl ((LinearEquiv.symm_apply_eq _).2 ?_)
      refine Eq.trans ?_ (localPageEquiv_classifyingAction rfl ξ _).symm
      exact congrArg _ ((localPageEquiv A k p n).apply_symm_apply v).symm) (add_zero 0)
  have h₃ := (congrArg (IsKilledBy (rowOperator A ξ 2 le_rfl n) d 0)
    ((localPageEquiv A k 0 n).symm_apply_apply _)).mp h₂
  -- hence also the image of the differential
  have hr : 2 ≤ n + 1 := by omega
  have h₄ := isKilledBy_filteredPageClass hr (zero_add n) x h₃
  have hs (s : ℕ) : Function.Bijective (rowZeroMap k G X (n + 1) hr s) :=
    bijective_rowZeroMap (n := n - 1) h₀ (fun q hq hq' ↦ hX q hq (by omega)) hξ hξ' (n + 1) hr
      (by omega) s
  let E (s : ℕ) := LinearEquiv.ofBijective _ (hs s)
  have h₅ := h₄.map (t := n + 1) (m' := rowOperator A ξ (n + 1) hr 0)
    (fun p s _ ↦ (((serreTower A k).spectralSequence.page ((n + 1 : ℕ) : ℤ) (one_le_cast hr)).d
      ((p : ℤ), (n : ℤ)) ((s : ℤ), ((0 : ℕ) : ℤ))).hom) (fun p s h v ↦ by
        have h₂ := page_d_classifyingAction (n + 1) hr rfl h (by omega : 0 + (n + 1) = n + 1)
          rfl ξ v
        rcases neg_one_pow_eq_or ℤ t with h' | h'
        · rw [h', one_smul] at h₂
          exact Or.inl h₂
        · rw [h', neg_one_zsmul] at h₂
          exact Or.inr h₂) (zero_add (n + 1))
  have h₆ := page_d_filteredPageClass k (singularProj A) (n + 1) (by omega) 0 n n (zero_add n) x
    (n + 1) 0 (zero_add _) rfl
  have h₇ : ((serreTower A k).spectralSequence.page ((n + 1 : ℕ) : ℤ) (one_le_cast hr)).d
      (((0 : ℕ) : ℤ), (n : ℤ)) (((n + 1 : ℕ) : ℤ), ((0 : ℕ) : ℤ))
        (filteredPageClass k (singularProj A) (n + 1) (by omega) 0 n n (zero_add n) x) =
      rowZeroMap k G X (n + 1) hr (n + 1) (normalizedClass _ kk (n + 1) c) := by
    have hw₂ : simplexCobd (singularPair A).right n w = (pullCochain X (n + 1) c).1 := hw
    refine h₆.trans (Eq.trans (congrArg _ (Subtype.ext hw₂))
      (rowZeroMap_normalizedClass (n + 1) hr c).symm)
  have h₈ := ((congrArg (IsKilledBy (rowOperator A ξ (n + 1) hr 0) d (n + 1)) h₇).mp h₅).map
    (t := 0) (W := fun q ↦ CohomologyGroup k (TopCat.of (MilnorJoin.Base G)) q)
    (m' := fun q ↦ cohomologyCup rfl ξ)
    (fun s s' h ↦ h ▸ (E s).symm.toLinearMap) (by
      rintro s _ rfl v
      refine Or.inl ((LinearEquiv.symm_apply_eq _).2 ?_)
      refine Eq.trans ?_ (rowZeroMap_cup (n + 1) hr rfl ξ _).symm
      exact congrArg _ ((E s).apply_symm_apply v).symm) (add_zero (n + 1))
  exact ((E (n + 1)).symm_apply_apply _).symm.trans (h₈.eq_zero hξ')

end Criterion

end TopComb.JoinBorel
