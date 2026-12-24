module

public import TopComb.BurnsideRing.FamilyHomology.TorsionBlocks
public import TopComb.EquivariantHomotopy.RationalFamilies.LocalSplitting

/-!
# Restriction to stable elements for Mackey functors which agree after localization

Let `D₀ ⊆ D` be multiplicative subsets of the Burnside ring `A(G)` and let `M` and `N` be Mackey
functors for the finite group `G`.

* `MackeyFunctor.LocalEquiv M N D`: isomorphisms `D⁻¹M(S) ≅ D⁻¹N(S)` which commute with the
  restrictions and transfers. A morphism whose kernels and cokernels are `D`-torsion gives such
  isomorphisms (`Hom.IsTorsionIso.localEquiv`), and they can be composed and inverted. Hence they
  exist for diagrams `M ← P → N` and `M → P ← N` of such morphisms.
* `MackeyFunctor.localRestriction`: suppose moreover that `[G/H] ∈ D` and that `D₀⁻¹N(S)` is the
  localization of `N(S)` at `D` for all `S`. Then restriction to `G/H` defines a map
  `r_H : D₀⁻¹M(pt) → D₀⁻¹N(G/H)^inv` to the stable elements.
* `isLocalizedModule_localRestriction`: **the map `r_H` is the localization at `D`**;
  `localRestriction_eq_iff`: its characterization.
* `localRestrictionProductEquiv`: the product of the maps `r_H` for a complete family of orthogonal
  local blocks is an isomorphism.

Compare T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, IV.(10.7), (10.16), (10.17),
pp. 287–290.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

namespace TopComb

/-! ### Enlarging the set of denominators -/

section Coarsen

variable {R : Type*} [CommRing R] {D₀ D : Submonoid R} (h : D₀ ≤ D) (X : Type*) [AddCommGroup X]
  [Module R X]

/-- The canonical map `D₀⁻¹X → D⁻¹X` for `D₀ ⊆ D`. -/
def coarsen : LocalizedModule D₀ X →ₗ[R] LocalizedModule D X :=
  IsLocalizedModule.liftOfLE D₀ D h (LocalizedModule.mkLinearMap D₀ X)
    (LocalizedModule.mkLinearMap D X)

theorem coarsen_mk (x : X) (d : D₀) :
    coarsen h X (LocalizedModule.mk x d) =
      LocalizedModule.mk x (⟨(d : R), h d.2⟩ : D) := by
  rw [IsLocalizedModule.mk_eq_mk', IsLocalizedModule.mk_eq_mk']
  exact IsLocalizedModule.liftOfLE_mk' _ _ _ _ _ x d

theorem isLocalizedModule_coarsen : IsLocalizedModule D (coarsen h X) :=
  inferInstanceAs (IsLocalizedModule D (IsLocalizedModule.liftOfLE D₀ D h _ _))

variable {X} in
theorem map_coarsen {Y : Type*} [AddCommGroup Y] [Module R Y] (f : X →ₗ[R] Y)
    (x : LocalizedModule D₀ X) : LocalizedModule.map D f (coarsen h X x) =
      coarsen h Y (LocalizedModule.map D₀ f x) := by
  induction x using LocalizedModule.induction_on with
  | h x d => rw [coarsen_mk, LocalizedModule.map_mk, LocalizedModule.map_mk, coarsen_mk]

/-- If `D₀⁻¹X` is the localization at `D`, then `D₀⁻¹X → D⁻¹X` is bijective. -/
theorem bijective_coarsen
    (hX : IsLocalizedModule D (LocalizedModule.mkLinearMap D₀ X)) :
    Function.Bijective (coarsen h X) := by
  have h1 (a : D) := (Module.End.isUnit_iff _).1
    (hX.map_units a)
  have := isLocalizedModule_coarsen h X
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    obtain ⟨a, ha⟩ := (IsLocalizedModule.eq_zero_iff D (coarsen h X)).1 hx
    exact (h1 a).1 (Eq.trans ha (smul_zero (a : R)).symm)
  · intro y
    induction y using LocalizedModule.induction_on with
    | h x d =>
      obtain ⟨z, hz⟩ := (h1 d).2 (LocalizedModule.mk x 1)
      refine ⟨z, IsLocalizedModule.smul_injective (coarsen h X) d ?_⟩
      have hz : (d : R) • z = LocalizedModule.mk x 1 := hz
      change (d : R) • coarsen h X z = (d : R) • LocalizedModule.mk x d
      rw [← map_smul, hz, coarsen_mk, LocalizedModule.smul'_mk]
      exact (LocalizedModule.mk_cancel d x).symm

end Coarsen

namespace MackeyFunctor

open FinGSet BurnsideRing BurnsideCat

universe u

variable {G : Type u} [Group G] [Finite G] {M N P : MackeyFunctor.{u, u, u} G}
  {D₀ D : Submonoid (BurnsideRing G)}

/-! ### Isomorphisms after localization -/

/-- The map `D⁻¹M(S) → D⁻¹N(S)` of a morphism `M → N`. -/
def Hom.locAt (φ : Hom M N) (D : Submonoid (BurnsideRing G)) (S : Action FintypeCat.{u} G) :
    M.locValue D S →ₗ[Localization D] N.locValue D S :=
  LocalizedModule.map D (φ.linear S)

theorem Hom.locAt_mk (φ : Hom M N) (S : Action FintypeCat.{u} G) (x : M.obj S) (d : D) :
    φ.locAt D S (LocalizedModule.mk x d) = LocalizedModule.mk (φ.app S x) d :=
  LocalizedModule.map_mk _ _ _ _

theorem Hom.locAt_pull (φ : Hom M N) {S T : Action FintypeCat.{u} G} (f : S ⟶ T)
    (x : M.locValue D T) : φ.locAt D S (M.locPull D f x) = N.locPull D f (φ.locAt D T x) := by
  induction x using LocalizedModule.induction_on with
  | h x d =>
    simp only [Hom.locAt, locPull, LocalizedModule.map_mk]
    exact congrArg (fun y ↦ LocalizedModule.mk y d) (φ.app_pull f x)

theorem Hom.locAt_push (φ : Hom M N) {S T : Action FintypeCat.{u} G} (f : S ⟶ T)
    (x : M.locValue D S) : φ.locAt D T (M.locPush D f x) = N.locPush D f (φ.locAt D S x) := by
  induction x using LocalizedModule.induction_on with
  | h x d =>
    simp only [Hom.locAt, locPush, LocalizedModule.map_mk]
    exact congrArg (fun y ↦ LocalizedModule.mk y d) (φ.app_push f x)

/-- Commutative squares of morphisms remain commutative after localization. -/
theorem Hom.locAt_square {A B B' E : MackeyFunctor.{u, u, u} G} (f : Hom A B) (g : Hom B E)
    (f' : Hom A B') (g' : Hom B' E) (S : Action FintypeCat.{u} G)
    (h : ∀ x, g.app S (f.app S x) = g'.app S (f'.app S x)) (x : A.locValue D S) :
    g.locAt D S (f.locAt D S x) = g'.locAt D S (f'.locAt D S x) := by
  induction x using LocalizedModule.induction_on with
  | h x d =>
    simp only [Hom.locAt_mk]
    exact congrArg (fun y ↦ LocalizedModule.mk y d) (h x)

/-- A morphism whose kernels and cokernels are `D`-torsion becomes an isomorphism after
localization at `D`. -/
theorem Hom.IsTorsionIso.bijective_locAt {φ : Hom M N} (h : φ.IsTorsionIso D)
    (S : Action FintypeCat.{u} G) : Function.Bijective (φ.locAt D S) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    induction x using LocalizedModule.induction_on with
    | h x d =>
      rw [Hom.locAt_mk, ← LocalizedModule.zero_mk d, LocalizedModule.mk_eq] at hx
      obtain ⟨c, hc⟩ := hx
      have h1 : φ.app S (((c * d : D) : BurnsideRing G) • x) = 0 := by
        refine ((φ.linear S).map_smul _ x).trans ((mul_smul _ _ _).trans ?_)
        exact hc.trans ((congrArg (c • ·) (smul_zero d)).trans (smul_zero c))
      obtain ⟨a, ha, h2⟩ := mem_torsionPart.1 ((h S).1 _ h1)
      rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq]
      refine ⟨⟨a, ha⟩ * (c * d), ?_⟩
      rw [one_smul, smul_zero, smul_zero, mul_smul]
      exact h2
  · intro y
    induction y using LocalizedModule.induction_on with
    | h y d =>
      obtain ⟨a, ha, x, hx⟩ := (h S).2 y
      refine ⟨LocalizedModule.mk x (⟨a, ha⟩ * d), ?_⟩
      rw [Hom.locAt_mk, hx]
      exact LocalizedModule.mk_cancel_common_left ⟨a, ha⟩ d y

variable (M N D) in
/-- Isomorphisms `D⁻¹M(S) ≅ D⁻¹N(S)` which commute with restrictions and transfers. -/
structure LocalEquiv where
  /-- The isomorphisms. -/
  equiv : ∀ S, M.locValue D S ≃ₗ[Localization D] N.locValue D S
  equiv_pull : ∀ {S T : Action FintypeCat.{u} G} (f : S ⟶ T) (x : M.locValue D T),
    equiv S (M.locPull D f x) = N.locPull D f (equiv T x)
  equiv_push : ∀ {S T : Action FintypeCat.{u} G} (f : S ⟶ T) (x : M.locValue D S),
    equiv T (M.locPush D f x) = N.locPush D f (equiv S x)

/-- The isomorphisms given by a morphism with torsion kernels and cokernels. -/
def Hom.IsTorsionIso.localEquiv {φ : Hom M N} (h : φ.IsTorsionIso D) : LocalEquiv M N D where
  equiv S := LinearEquiv.ofBijective (φ.locAt D S) (h.bijective_locAt S)
  equiv_pull := φ.locAt_pull
  equiv_push := φ.locAt_push

namespace LocalEquiv

/-- The inverse isomorphisms. -/
def symm (E : LocalEquiv M N D) : LocalEquiv N M D where
  equiv S := (E.equiv S).symm
  equiv_pull f x := by rw [LinearEquiv.symm_apply_eq, E.equiv_pull, LinearEquiv.apply_symm_apply]
  equiv_push f x := by rw [LinearEquiv.symm_apply_eq, E.equiv_push, LinearEquiv.apply_symm_apply]

/-- The composite isomorphisms. -/
def trans (E : LocalEquiv M N D) (F : LocalEquiv N P D) : LocalEquiv M P D where
  equiv S := (E.equiv S).trans (F.equiv S)
  equiv_pull f x := by
    rw [LinearEquiv.trans_apply, E.equiv_pull, F.equiv_pull, LinearEquiv.trans_apply]
  equiv_push f x := by
    rw [LinearEquiv.trans_apply, E.equiv_push, F.equiv_push, LinearEquiv.trans_apply]

/-- The isomorphisms of the groups of stable elements. -/
def stable (E : LocalEquiv M N D) (T : Action FintypeCat.{u} G) :
    M.stableValues D T ≃ₗ[Localization D] N.stableValues D T :=
  (E.equiv T).ofSubmodules _ _ (by
    ext y
    rw [Submodule.mem_map_equiv, mem_stableValues, mem_stableValues,
      ← (E.equiv _).injective.eq_iff, E.equiv_pull, E.equiv_pull, LinearEquiv.apply_symm_apply])

theorem coe_stable (E : LocalEquiv M N D) (T : Action FintypeCat.{u} G)
    (y : M.stableValues D T) : (E.stable T y).val = E.equiv T y.val := rfl

/-- The isomorphisms given by a diagram `M ← P → N` of morphisms with torsion kernels and cokernels.
-/
def ofSpan {π : Hom P M} {φ : Hom P N} (hπ : π.IsTorsionIso D) (hφ : φ.IsTorsionIso D) :
    LocalEquiv M N D :=
  hπ.localEquiv.symm.trans hφ.localEquiv

theorem ofSpan_apply {π : Hom P M} {φ : Hom P N} (hπ : π.IsTorsionIso D)
    (hφ : φ.IsTorsionIso D) (S : Action FintypeCat.{u} G) (z : P.locValue D S) :
    (ofSpan hπ hφ).equiv S (π.locAt D S z) = φ.locAt D S z :=
  congrArg (φ.locAt D S) ((hπ.localEquiv.equiv S).symm_apply_apply z)

/-- The isomorphisms given by a diagram `M → P ← N` of morphisms with torsion kernels and cokernels.
-/
def ofCospan {π : Hom M P} {φ : Hom N P} (hπ : π.IsTorsionIso D) (hφ : φ.IsTorsionIso D) :
    LocalEquiv M N D :=
  hπ.localEquiv.trans hφ.localEquiv.symm

theorem ofCospan_apply_eq_iff {π : Hom M P} {φ : Hom N P} (hπ : π.IsTorsionIso D)
    (hφ : φ.IsTorsionIso D) (S : Action FintypeCat.{u} G) (x : M.locValue D S)
    (y : N.locValue D S) :
    (ofCospan hπ hφ).equiv S x = y ↔ π.locAt D S x = φ.locAt D S y :=
  (hφ.localEquiv.equiv S).symm_apply_eq

section Naturality

variable {M' N' P' : MackeyFunctor.{u, u, u} G} (α : Hom M M') (β : Hom P P') (γ : Hom N N')

/-- Naturality for diagrams `M ← P → N`. -/
theorem ofSpan_naturality {π : Hom P M} {φ : Hom P N} (hπ : π.IsTorsionIso D)
    (hφ : φ.IsTorsionIso D) {π' : Hom P' M'} {φ' : Hom P' N'} (hπ' : π'.IsTorsionIso D)
    (hφ' : φ'.IsTorsionIso D) (h1 : ∀ S x, π'.app S (β.app S x) = α.app S (π.app S x))
    (h2 : ∀ S x, φ'.app S (β.app S x) = γ.app S (φ.app S x)) (S : Action FintypeCat.{u} G)
    (x : M.locValue D S) :
    (ofSpan hπ' hφ').equiv S (α.locAt D S x) = γ.locAt D S ((ofSpan hπ hφ).equiv S x) := by
  obtain ⟨z, rfl⟩ := (hπ.bijective_locAt S).2 x
  rw [ofSpan_apply, ← Hom.locAt_square β π' π α S (h1 S), ofSpan_apply,
    Hom.locAt_square β φ' φ γ S (h2 S)]

/-- Naturality for diagrams `M → P ← N`. -/
theorem ofCospan_naturality {π : Hom M P} {φ : Hom N P} (hπ : π.IsTorsionIso D)
    (hφ : φ.IsTorsionIso D) {π' : Hom M' P'} {φ' : Hom N' P'} (hπ' : π'.IsTorsionIso D)
    (hφ' : φ'.IsTorsionIso D) (h1 : ∀ S x, π'.app S (α.app S x) = β.app S (π.app S x))
    (h2 : ∀ S x, φ'.app S (γ.app S x) = β.app S (φ.app S x)) (S : Action FintypeCat.{u} G)
    (x : M.locValue D S) :
    (ofCospan hπ' hφ').equiv S (α.locAt D S x) = γ.locAt D S ((ofCospan hπ hφ).equiv S x) := by
  rw [ofCospan_apply_eq_iff, Hom.locAt_square α π' π β S (h1 S),
    Hom.locAt_square γ φ' φ β S (h2 S)]
  exact congrArg (β.locAt D S) ((ofCospan_apply_eq_iff hπ hφ S x _).1 rfl)

end Naturality

end LocalEquiv

/-! ### Stable elements and denominators -/

variable (h : D₀ ≤ D)

theorem locPull_coarsen {S T : Action FintypeCat.{u} G} (f : S ⟶ T) (x : N.locValue D₀ T) :
    N.locPull D f (coarsen h _ x) = coarsen h _ (N.locPull D₀ f x) :=
  map_coarsen h _ x

theorem Hom.locAt_coarsen (φ : Hom M N) (S : Action FintypeCat.{u} G) (x : M.locValue D₀ S) :
    φ.locAt D S (coarsen h _ x) = coarsen h _ (φ.locAt D₀ S x) :=
  map_coarsen h _ x

/-- If the groups `D₀⁻¹N(S)` are local at `D`, then the stable elements over `D₀` and over `D`
agree. -/
def stableCoarsen (hN : ∀ S, IsLocalizedModule D (LocalizedModule.mkLinearMap D₀ (N.obj S)))
    (T : Action FintypeCat.{u} G) : N.stableValues D₀ T ≃ₗ[BurnsideRing G] N.stableValues D T :=
  LinearEquiv.ofBijective ((((coarsen h (N.obj T)).comp
    ((N.stableValues D₀ T).subtype.restrictScalars (BurnsideRing G)))).codRestrict
      ((N.stableValues D T).restrictScalars (BurnsideRing G)) fun y ↦ by
        change coarsen h _ y.val ∈ N.stableValues D T
        rw [mem_stableValues, locPull_coarsen, locPull_coarsen, (N.mem_stableValues D₀).1 y.2]) (by
    constructor
    · intro x y hxy
      exact Subtype.ext ((bijective_coarsen h _ (hN T)).1 (congrArg Subtype.val hxy))
    · rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := (bijective_coarsen h _ (hN T)).2 y
      refine ⟨⟨x, ?_⟩, rfl⟩
      rw [Submodule.restrictScalars_mem, mem_stableValues] at hy
      rw [mem_stableValues]
      rw [locPull_coarsen, locPull_coarsen] at hy
      exact (bijective_coarsen h _ (hN _)).1 hy)

theorem coe_stableCoarsen
    (hN : ∀ S, IsLocalizedModule D (LocalizedModule.mkLinearMap D₀ (N.obj S)))
    (T : Action FintypeCat.{u} G) (y : N.stableValues D₀ T) :
    (stableCoarsen h hN T y).val = coarsen h _ y.val := rfl

/-! ### The restriction -/

section Restriction

variable (E : LocalEquiv M N D)
  (hN : ∀ S, IsLocalizedModule D (LocalizedModule.mkLinearMap D₀ (N.obj S)))
  (S : Action FintypeCat.{u} G) (hS : classOf (G := G) S.V ∈ D)

/-- The isomorphism `D⁻¹M(pt) ≅ D⁻¹M(S)^inv ≅ D⁻¹N(S)^inv ≅ D₀⁻¹N(S)^inv`. -/
def localRestrictionEquiv : M.locValue D (point G) ≃ₗ[BurnsideRing G] N.stableValues D₀ S :=
  (((M.stableValuesEquiv D S hS).trans (E.stable S)).restrictScalars (BurnsideRing G)).trans
    (stableCoarsen h hN S).symm

/-- **The restriction `r : D₀⁻¹M(pt) → D₀⁻¹N(S)^inv`** for an isomorphism of `D⁻¹M` with `D⁻¹N`, if
`[S] ∈ D` and `D₀⁻¹N` is local at `D`. -/
def localRestriction : M.locValue D₀ (point G) →ₗ[Localization D₀] N.stableValues D₀ S :=
  LinearMap.extendScalarsOfIsLocalization D₀ (Localization D₀)
    ((localRestrictionEquiv h E hN S hS).toLinearMap ∘ₗ coarsen h (M.obj (point G)))

/-- The restriction is characterized by its image in `D⁻¹N(S)`. -/
theorem coarsen_localRestriction (x : M.locValue D₀ (point G)) :
    coarsen h _ (localRestriction h E hN S hS x).val =
      E.equiv S (coarsen h _ (M.locPull D₀ (terminal.from S) x)) := by
  have h1 : stableCoarsen h hN S (localRestriction h E hN S hS x) =
      E.stable S (M.stableValuesEquiv D S hS (coarsen h _ x)) :=
    (stableCoarsen h hN S).apply_symm_apply _
  have h2 := congrArg Subtype.val h1
  rw [coe_stableCoarsen, LocalEquiv.coe_stable, stableValuesEquiv_apply, locPull_coarsen] at h2
  exact h2

theorem localRestriction_eq_iff (x : M.locValue D₀ (point G)) (y : N.locValue D₀ S) :
    (localRestriction h E hN S hS x).val = y ↔ E.equiv S (coarsen h _
      (M.locPull D₀ (terminal.from S) x)) = coarsen h _ y := by
  rw [← coarsen_localRestriction h E hN S hS, (bijective_coarsen h _ (hN S)).1.eq_iff]

/-- **The restriction is the localization at `D`.** -/
theorem isLocalizedModule_localRestriction :
    IsLocalizedModule D ((localRestriction h E hN S hS).restrictScalars (BurnsideRing G)) := by
  have := isLocalizedModule_coarsen h (M.obj (point G))
  exact IsLocalizedModule.of_linearEquiv D (coarsen h (M.obj (point G)))
    (localRestrictionEquiv h E hN S hS)

/-- **Naturality.** Morphisms `M → M'`, `N → N'` which commute with the isomorphisms after
localization commute with the restrictions. -/
theorem localRestriction_naturality {M' N' : MackeyFunctor.{u, u, u} G} (E' : LocalEquiv M' N' D)
    (hN' : ∀ S, IsLocalizedModule D (LocalizedModule.mkLinearMap D₀ (N'.obj S))) (α : Hom M M')
    (γ : Hom N N') (hαγ : ∀ x, E'.equiv S (α.locAt D S x) = γ.locAt D S (E.equiv S x))
    (x : M.locValue D₀ (point G)) :
    (localRestriction h E' hN' S hS (α.locAt D₀ _ x)).val =
      γ.locAt D₀ S (localRestriction h E hN S hS x).val := by
  rw [localRestriction_eq_iff, ← Hom.locAt_coarsen, coarsen_localRestriction, ← hαγ,
    Hom.locAt_coarsen, Hom.locAt_pull]

end Restriction

/-- **The product of the restrictions** for a finite complete family of orthogonal local blocks. -/
def localRestrictionProductEquiv {J : Type*} [Fintype J] {D : J → Submonoid (BurnsideRing G)}
    {e : J → Localization D₀} (h : ∀ i, IsLocalBlock D₀ (D i) (e i)) (hsum : ∑ i, e i = 1)
    (horth : ∀ i j, i ≠ j → e i * e j = 0) {N : J → MackeyFunctor.{u, u, u} G}
    (E : ∀ i, LocalEquiv M (N i) (D i))
    (hN : ∀ i S, IsLocalizedModule (D i) (LocalizedModule.mkLinearMap D₀ ((N i).obj S)))
    (S : J → Action FintypeCat.{u} G) (hS : ∀ i, classOf (G := G) (S i).V ∈ D i) :
    M.locValue D₀ (point G) ≃ₗ[Localization D₀] ∀ i, (N i).stableValues D₀ (S i) :=
  localBlockProductEquiv (Y := fun i ↦ ↥((N i).stableValues D₀ (S i))) h hsum horth
    (fun i ↦ localRestriction (h i).le (E i) (hN i) (S i) (hS i))
    fun i ↦ isLocalizedModule_localRestriction (h i).le (E i) (hN i) (S i) (hS i)

end MackeyFunctor

end TopComb
