module

public import TopComb.Cech.ManifoldTopDegree

@[expose] public section

/-!
# Čech orientations of locally Euclidean spaces

Bredon, *Introduction to Compact Transformation Groups*, Section IV.2 (pp. 175–179), orients an
`n`-manifold `M` by generators of the groups `Ȟⁿ(M⁺, M⁺ − U)` of the open `n`-cells `U`,
compatible with the extensions between nested cells. Let `X` be a Hausdorff, second countable
space that is locally Euclidean of dimension `n` and `R` a commutative ring.

* `Cech.IsOrientation R n X ε`: `ε` assigns to every open `n`-cell `U` a generator `ε U` of the
  `R`-module `Ȟⁿ(X⁺, X⁺ − U; R)`, and the extension `Ȟⁿ(X⁺, X⁺ − U; R) → Ȟⁿ(X⁺, X⁺ − U'; R)`
  sends `ε U` to `ε U'` for cells `U ⊆ U'`. `Cech.IsOrientable R n X`: an orientation exists.
* `Cech.exists_linearMap_union`: linear maps on `Ȟⁿ(X⁺, X⁺ − W₁)` and `Ȟⁿ(X⁺, X⁺ − W₂)` that agree
  on `Ȟⁿ(X⁺, X⁺ − W₁ ∩ W₂)` glue to `Ȟⁿ(X⁺, X⁺ − W₁ ∪ W₂)` (the relative Mayer–Vietoris
  sequence and the vanishing of `Ȟⁿ⁺¹`).
* `Cech.IsOrientation.exists_linearMap_biUnion`: an orientation gives, for every finite union `W`
  of cells, a linear map `Ȟⁿ(X⁺, X⁺ − W; R) → R` that is the coordinate of `ε C` on every cell
  `C ⊆ W`.
* `Cech.IsOrientation.injective_toInftyMap`: for an orientation, every extension
  `Ȟⁿ(X⁺, X⁺ − U; R) → Ȟⁿ(X⁺, ∞; R)` from an open `n`-cell is injective; for connected `X` it
  is bijective (`Cech.IsOrientation.bijective_toInftyMap`), and `Ȟⁿ(X⁺, ∞; R) ≅ R`
  (`Cech.IsOrientation.topEquiv`).
* Conversely, for connected `X`, an injective extension from one cell gives an orientation
  (`Cech.isOrientable_of_injective_toInftyMap`), and over a field `k` a nonzero group
  `Ȟⁿ(X⁺, ∞; k)` does (`Cech.isOrientable_of_nontrivial`).
* `Cech.IsOrientation.exists_unit_smul`: two orientations of a connected space differ by a unit
  of `R`.
-/

noncomputable section

open Set Topology CategoryTheory
open scoped OnePoint

namespace TopComb.Cech

universe u v

/-- `X⁺ − (U ∩ V) = (X⁺ − U) ∪ (X⁺ − V)`. -/
theorem onePointCompl_inter {X : Type u} (U V : Set X) :
    onePointCompl (U ∩ V) = onePointCompl U ∪ onePointCompl V := by
  rw [onePointCompl, image_inter OnePoint.coe_injective, compl_inter]
  rfl

section Gluing

variable {X : Type u} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] {n : ℕ}
  {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R)
  {N : Type*} [AddCommGroup N] [Module R N]

/-- **Linear maps on `Ȟⁿ(X⁺, X⁺ − O)` are determined by cells**: for a Hausdorff, second
countable space `X` that is locally Euclidean of dimension `n`, an open set `O` and a property
`P` of cells such that every point of `O` lies in a cell `C ⊆ O` with `P C`, two linear maps on
`Ȟⁿ(X⁺, X⁺ − O; M)` that agree after the extensions from these cells are equal
(`Cech.iSup_range_extendMap_eq_top`). -/
theorem linearMap_ext_of_isOpenCell (hX : IsLocallyEuclidean n X) {O : Set X}
    (P : Set X → Prop) (hP : ∀ x ∈ O, ∃ C, IsOpenCell n C ∧ x ∈ C ∧ C ⊆ O ∧ P C)
    {f g : compactCohomology X O M n →ₗ[R] N}
    (h : ∀ C (_ : IsOpenCell n C) (hCO : C ⊆ O), P C →
      f ∘ₗ (extendMap M n hCO).hom = g ∘ₗ (extendMap M n hCO).hom) : f = g := by
  let ι := {C : Set X // IsOpenCell n C ∧ C ⊆ O ∧ P C}
  have htop := iSup_range_extendMap_eq_top M hX (fun C : ι => C.1) (fun C => C.2.1.isOpen)
    (fun C => C.2.2.1) fun x hx => by
      obtain ⟨C, hC, hxC, hCO, hPC⟩ := hP x hx
      exact mem_iUnion.2 ⟨⟨C, hC, hCO, hPC⟩, hxC⟩
  have hle : (⊤ : Submodule R (compactCohomology X O M n)) ≤ LinearMap.ker (f - g) := by
    rw [← htop]
    refine iSup_le fun C => ?_
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    exact LinearMap.congr_fun (h C.1 C.2.1 C.2.2.1 C.2.2.2) y
  refine LinearMap.ext fun x => ?_
  have hx := LinearMap.mem_ker.1 (hle (Submodule.mem_top (x := x)))
  rwa [LinearMap.sub_apply, sub_eq_zero] at hx

/-- **Gluing along the Mayer–Vietoris sequence** (Bredon, p. 176): for open sets `W₁`, `W₂` of a
Hausdorff, second countable space `X` that is locally Euclidean of dimension `n`, linear maps on
`Ȟⁿ(X⁺, X⁺ − W₁; M)` and `Ȟⁿ(X⁺, X⁺ − W₂; M)` that agree after the extensions from
`Ȟⁿ(X⁺, X⁺ − W₁ ∩ W₂; M)` are the restrictions of a linear map on `Ȟⁿ(X⁺, X⁺ − W₁ ∪ W₂; M)`. -/
theorem exists_linearMap_union (hX : IsLocallyEuclidean n X) {W₁ W₂ : Set X}
    (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂) (Λ₁ : compactCohomology X W₁ M n →ₗ[R] N)
    (Λ₂ : compactCohomology X W₂ M n →ₗ[R] N)
    (h : Λ₁ ∘ₗ (extendMap M n (inter_subset_left : W₁ ∩ W₂ ⊆ W₁)).hom =
      Λ₂ ∘ₗ (extendMap M n (inter_subset_right : W₁ ∩ W₂ ⊆ W₂)).hom) :
    ∃ Λ : compactCohomology X (W₁ ∪ W₂) M n →ₗ[R] N,
      Λ ∘ₗ (extendMap M n (subset_union_left : W₁ ⊆ W₁ ∪ W₂)).hom = Λ₁ ∧
        Λ ∘ₗ (extendMap M n (subset_union_right : W₂ ⊆ W₁ ∪ W₂)).hom = Λ₂ := by
  have := hX.locallyCompactSpace
  have hF₁ : IsClosed (onePointCompl W₁) := isClosed_onePointCompl hW₁
  have hF₂ : IsClosed (onePointCompl W₂) := isClosed_onePointCompl hW₂
  have hvan := subsingleton_cohomology_onePoint_of_isLocallyEuclidean hX
    (onePointCompl W₁ ∪ onePointCompl W₂) M (Nat.lt_succ_self n)
  let Φ := (restrictMap M n (inter_subset_left :
      onePointCompl W₁ ∩ onePointCompl W₂ ⊆ onePointCompl W₁)).hom.coprod
    (restrictMap M n (inter_subset_right :
      onePointCompl W₁ ∩ onePointCompl W₂ ⊆ onePointCompl W₂)).hom
  have hΦ : Function.Surjective Φ := fun z => by
    obtain ⟨a, b, hab⟩ := surjective_restrictMap_inter_add M hF₁ hF₂ n hvan z
    exact ⟨(a, b), hab⟩
  let ψ := Λ₁.coprod Λ₂
  have hker : LinearMap.ker Φ ≤ LinearMap.ker ψ := by
    rintro ⟨a, b⟩ hab
    obtain ⟨c, hca, hcb⟩ :=
      exists_restrictMap_eq_of_add_eq_zero M hF₁ hF₂ n a b (LinearMap.mem_ker.1 hab)
    have hI : onePointCompl (W₁ ∩ W₂) ⊆ onePointCompl W₁ ∪ onePointCompl W₂ :=
      (onePointCompl_inter W₁ W₂).le
    have e := LinearMap.congr_fun h ((restrictMap M n hI).hom c)
    simp only [LinearMap.coe_comp, Function.comp_apply] at e
    rw [extendMap, restrictMap_restrictMap_apply M n _ _ subset_union_left, hca, extendMap,
      restrictMap_restrictMap_apply M n _ _ subset_union_right, hcb, map_neg] at e
    rw [LinearMap.mem_ker, LinearMap.coprod_apply, e, neg_add_cancel]
  let Λ' := (LinearMap.ker Φ).liftQ ψ hker ∘ₗ (Φ.quotKerEquivOfSurjective hΦ).symm.toLinearMap
  have key : ∀ x, Λ' (Φ x) = ψ x := fun x => by
    simp only [Λ', LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
  have hJ : onePointCompl W₁ ∩ onePointCompl W₂ ⊆ onePointCompl (W₁ ∪ W₂) :=
    (onePointCompl_union W₁ W₂).ge
  refine ⟨Λ' ∘ₗ (restrictMap M n hJ).hom, LinearMap.ext fun a => ?_, LinearMap.ext fun b => ?_⟩
  · have e := key (a, 0)
    simp only [Φ, ψ, LinearMap.coprod_apply, map_zero, add_zero] at e
    simp only [LinearMap.coe_comp, Function.comp_apply]
    rw [extendMap, restrictMap_restrictMap_apply M n hJ _ inter_subset_left]
    exact e
  · have e := key (0, b)
    simp only [Φ, ψ, LinearMap.coprod_apply, map_zero, zero_add] at e
    simp only [LinearMap.coe_comp, Function.comp_apply]
    rw [extendMap, restrictMap_restrictMap_apply M n hJ _ inter_subset_right]
    exact e

end Gluing

section Definition

variable (R : Type v) [CommRing R] (n : ℕ) (X : Type u) [TopologicalSpace X]

/-- **An `R`-orientation** (Bredon, p. 176): for every open `n`-cell `U` of `X` a generator
`ε U` of the `R`-module `Ȟⁿ(X⁺, X⁺ − U; R)` (`r ↦ r • ε U` is bijective), such that the
extension `Ȟⁿ(X⁺, X⁺ − U; R) → Ȟⁿ(X⁺, X⁺ − U'; R)` sends `ε U` to `ε U'` for cells `U ⊆ U'`. -/
structure IsOrientation
    (ε : ∀ U : Set X, IsOpenCell n U → compactCohomology X U (Smith.fieldCoeff.{v, u} R) n) :
    Prop where
  /-- Every `ε U` generates. -/
  bijective : ∀ U (hU : IsOpenCell n U), Function.Bijective fun r : R => r • ε U hU
  /-- The extensions between nested cells respect `ε`. -/
  extendMap_eq : ∀ U U' (hU : IsOpenCell n U) (hU' : IsOpenCell n U') (h : U ⊆ U'),
    (extendMap _ n h).hom (ε U hU) = ε U' hU'

/-- **`R`-orientability** (Bredon, p. 176): `X` has an `R`-orientation. -/
def IsOrientable : Prop :=
  ∃ ε, IsOrientation R n X ε

variable {R n X}
  {ε : ∀ U : Set X, IsOpenCell n U → compactCohomology X U (Smith.fieldCoeff.{v, u} R) n}

/-- **The coordinate of an orientation** on a cell: `Ȟⁿ(X⁺, X⁺ − U; R) ≅ R`, `r • ε U ↦ r`. -/
def IsOrientation.coord (hε : IsOrientation R n X ε) {U : Set X} (hU : IsOpenCell n U) :
    compactCohomology X U (Smith.fieldCoeff.{v, u} R) n ≃ₗ[R] R :=
  (LinearEquiv.ofBijective (LinearMap.toSpanSingleton R _ (ε U hU)) (hε.bijective U hU)).symm

theorem IsOrientation.coord_smul (hε : IsOrientation R n X ε) {U : Set X} (hU : IsOpenCell n U)
    (r : R) : hε.coord hU (r • ε U hU) = r :=
  (LinearEquiv.symm_apply_eq _).2 rfl

theorem IsOrientation.coord_self (hε : IsOrientation R n X ε) {U : Set X}
    (hU : IsOpenCell n U) : hε.coord hU (ε U hU) = 1 := by
  simpa using hε.coord_smul hU 1

theorem IsOrientation.coord_symm_apply (hε : IsOrientation R n X ε) {U : Set X}
    (hU : IsOpenCell n U) (r : R) : (hε.coord hU).symm r = r • ε U hU :=
  rfl

/-- **Coordinates and extensions**: for cells `C ⊆ U`, the coordinate of the extension of a
class is its coordinate. -/
theorem IsOrientation.coord_extendMap (hε : IsOrientation R n X ε) {C U : Set X}
    (hC : IsOpenCell n C) (hU : IsOpenCell n U) (h : C ⊆ U)
    (y : compactCohomology X C (Smith.fieldCoeff.{v, u} R) n) :
    hε.coord hU ((extendMap _ n h).hom y) = hε.coord hC y := by
  obtain ⟨r, rfl⟩ := (hε.bijective C hC).2 y
  simp only
  rw [map_smul, hε.extendMap_eq C U hC hU h, hε.coord_smul, hε.coord_smul]

end Definition

section Injectivity

variable {X : Type u} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  {R : Type v} [CommRing R] {n : ℕ}
  {ε : ∀ U : Set X, IsOpenCell n U → compactCohomology X U (Smith.fieldCoeff.{v, u} R) n}

/-- **The coordinates of an orientation on finite unions of cells** (Bredon, p. 176): for an
`R`-orientation `ε` of a Hausdorff, second countable space `X` that is locally Euclidean of
dimension `n` and finitely many open `n`-cells `C i`, `i ∈ s`, there is a linear map
`Ȟⁿ(X⁺, X⁺ − ⋃ C i; R) → R` that restricts to the coordinate of `ε D` on every cell
`D ⊆ ⋃ C i`. By induction on `s`, gluing with `Cech.exists_linearMap_union`. -/
theorem IsOrientation.exists_linearMap_biUnion (hε : IsOrientation R n X ε)
    (hX : IsLocallyEuclidean n X) {ι : Type*} (C : ι → Set X) (hC : ∀ i, IsOpenCell n (C i))
    (s : Finset ι) :
    ∃ Λ : compactCohomology X (⋃ i ∈ s, C i) (Smith.fieldCoeff.{v, u} R) n →ₗ[R] R,
      ∀ D (hD : IsOpenCell n D) (h : D ⊆ ⋃ i ∈ s, C i),
        Λ ∘ₗ (extendMap _ n h).hom = (hε.coord hD).toLinearMap := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, fun D hD h => ?_⟩
    obtain ⟨x, hx⟩ := hD.nonempty
    simpa using h hx
  | insert a s _ ih =>
    obtain ⟨Λ, hΛ⟩ := ih
    rw [Finset.set_biUnion_insert]
    have hW : IsOpen (⋃ i ∈ s, C i) := isOpen_biUnion fun i _ => (hC i).isOpen
    have hcompat : (hε.coord (hC a)).toLinearMap ∘ₗ (extendMap _ n
        (inter_subset_left : C a ∩ ⋃ i ∈ s, C i ⊆ C a)).hom =
        Λ ∘ₗ (extendMap _ n (inter_subset_right : C a ∩ ⋃ i ∈ s, C i ⊆ _)).hom := by
      refine linearMap_ext_of_isOpenCell _ hX (fun _ => True) (fun x hx => ?_)
        fun D hD hDO _ => LinearMap.ext fun y => ?_
      · obtain ⟨D, hD, hxD, hDO⟩ :=
          hX.exists_isOpenCell_subset_inter (hC a).isOpen hW hx
        exact ⟨D, hD, hxD, hDO, trivial⟩
      · simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
        rw [extendMap_extendMap_apply _ n hDO inter_subset_left (hDO.trans inter_subset_left),
          extendMap_extendMap_apply _ n hDO inter_subset_right (hDO.trans inter_subset_right),
          hε.coord_extendMap hD (hC a)]
        have := LinearMap.congr_fun (hΛ D hD (hDO.trans inter_subset_right)) y
        simpa using this.symm
    obtain ⟨Λ', h₁, h₂⟩ := exists_linearMap_union _ hX (hC a).isOpen hW
      (hε.coord (hC a)).toLinearMap Λ hcompat
    refine ⟨Λ', fun D hD h => ?_⟩
    refine linearMap_ext_of_isOpenCell _ hX (fun D' => D' ⊆ C a ∨ D' ⊆ ⋃ i ∈ s, C i)
      (fun x hx => ?_) fun D' hD' hD'D hP => LinearMap.ext fun y => ?_
    · rcases h hx with hxa | hxs
      · obtain ⟨D', hD', hxD', hD'O⟩ := hX.exists_isOpenCell_subset_inter hD.isOpen
          (hC a).isOpen ⟨hx, hxa⟩
        exact ⟨D', hD', hxD', hD'O.trans inter_subset_left, Or.inl (hD'O.trans inter_subset_right)⟩
      · obtain ⟨D', hD', hxD', hD'O⟩ := hX.exists_isOpenCell_subset_inter hD.isOpen hW ⟨hx, hxs⟩
        exact ⟨D', hD', hxD', hD'O.trans inter_subset_left, Or.inr (hD'O.trans inter_subset_right)⟩
    · simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
      rw [extendMap_extendMap_apply _ n hD'D h (hD'D.trans h), hε.coord_extendMap hD' hD hD'D]
      rcases hP with hPa | hPs
      · rw [← extendMap_extendMap_apply _ n hPa subset_union_left (hD'D.trans h)]
        have := LinearMap.congr_fun h₁ ((extendMap _ n hPa).hom y)
        simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply] at this
        rw [this, hε.coord_extendMap hD' (hC a) hPa]
      · rw [← extendMap_extendMap_apply _ n hPs subset_union_right (hD'D.trans h)]
        have := LinearMap.congr_fun h₂ ((extendMap _ n hPs).hom y)
        simp only [LinearMap.coe_comp, Function.comp_apply] at this
        rw [this]
        have := LinearMap.congr_fun (hΛ D' hD' hPs) y
        simpa using this

/-- **An orientation makes the extensions to `X⁺` injective** (Bredon, p. 176): for an
`R`-orientation of a Hausdorff, second countable space `X` that is locally Euclidean of
dimension `n`, the extension `Ȟⁿ(X⁺, X⁺ − U; R) → Ȟⁿ(X⁺, ∞; R)` from every open `n`-cell `U` is
injective. A class `y` of a cell `D ⊆ U` with compact closure that vanishes on `∞` vanishes on a
neighbourhood `X⁺ − W` of `∞` (tautness), `W` a finite union of cells, and the linear map
`Ȟⁿ(X⁺, X⁺ − W; R) → R` of `Cech.IsOrientation.exists_linearMap_biUnion` reads off the coordinate
of `y`. -/
theorem IsOrientation.injective_toInftyMap (hε : IsOrientation R n X ε)
    (hX : IsLocallyEuclidean n X) {U : Set X} (hU : IsOpenCell n U) :
    Function.Injective (toInftyMap (Smith.fieldCoeff.{v, u} R) n U).hom := by
  have := hX.locallyCompactSpace
  obtain ⟨x₀, hx₀⟩ := hU.nonempty
  obtain ⟨D, L, hD, -, hL, hDL, hLU⟩ := hX.exists_isOpenCell_subset (hU.isOpen.mem_nhds hx₀)
  have hDU := hDL.trans hLU
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, rfl⟩ := (bijective_extendMap_of_isOpenCell _ hD hU hDU).2 x
  rw [toInftyMap_extendMap_apply] at hx
  suffices y = 0 by rw [this, map_zero]
  have hN₀ : onePointCompl D ∈ 𝓝ˢ ({∞} : Set (OnePoint X)) := by
    rw [← onePointCompl_univ]
    exact onePointCompl_mem_nhdsSet hL hDL (subset_univ L)
  obtain ⟨N, ⟨_, hN⟩, hNN₀, hy⟩ :=
    (tautSystem_id ({∞} : Set (OnePoint X))).exists_restrictMap_eq_zero _ n
      (isClosed_onePointCompl hD.isOpen) hN₀ y hx
  have hy' : (restrictMap _ n hNN₀).hom y = 0 := hy
  rw [← onePointCompl_univ] at hN
  obtain ⟨D', L', -, hL', hLD', hD'L', -, hD'N⟩ :=
    exists_onePointCompl_subset isOpen_univ hL (subset_univ L) hN
  obtain ⟨s, hs⟩ := hL'.elim_finite_subcover (fun V : {V : Set X // IsOpenCell n V} => V.1)
    (fun V => V.2.isOpen) fun z _ => by
      obtain ⟨V, hV, hz⟩ := hX z
      exact mem_iUnion.2 ⟨⟨V, hV⟩, hz⟩
  obtain ⟨Λ, hΛ⟩ :=
    hε.exists_linearMap_biUnion hX (fun V : {V : Set X // IsOpenCell n V} => V.1) (fun V => V.2) s
  have hDW : D ⊆ ⋃ V ∈ s, V.1 := hDL.trans (hLD'.trans (hD'L'.trans hs))
  have hWN : onePointCompl (⋃ V ∈ s, V.1) ⊆ N := (onePointCompl_mono (hD'L'.trans hs)).trans hD'N
  have h0 : (extendMap _ n hDW).hom y = 0 := by
    rw [extendMap, ← restrictMap_restrictMap_apply _ n hWN hNN₀, hy', map_zero]
  have e := LinearMap.congr_fun (hΛ D hD hDW) y
  simp only [LinearMap.coe_comp, Function.comp_apply, h0, map_zero, LinearEquiv.coe_coe] at e
  exact (hε.coord hD).injective (e.symm.trans (map_zero _).symm)

/-- **An orientation makes the extensions to `X⁺` bijective** (Bredon, p. 176): for an
`R`-orientation of a connected Hausdorff, second countable space `X` that is locally Euclidean
of dimension `n`, the extension `Ȟⁿ(X⁺, X⁺ − U; R) → Ȟⁿ(X⁺, ∞; R)` from every open `n`-cell `U`
is bijective. -/
theorem IsOrientation.bijective_toInftyMap [PreconnectedSpace X] (hε : IsOrientation R n X ε)
    (hX : IsLocallyEuclidean n X) {U : Set X} (hU : IsOpenCell n U) :
    Function.Bijective (toInftyMap (Smith.fieldCoeff.{v, u} R) n U).hom :=
  ⟨hε.injective_toInftyMap hX hU, surjective_toInftyMap _ hX hU⟩

/-- **The top group of an oriented connected space** (Bredon, p. 176): for an `R`-orientation
`ε` of a connected Hausdorff, second countable space `X` that is locally Euclidean of dimension
`n` and an open `n`-cell `U`, `Ȟⁿ(X⁺, ∞; R) ≅ R`, the extension of `ε U` going to `1`. -/
def IsOrientation.topEquiv [PreconnectedSpace X] (hε : IsOrientation R n X ε)
    (hX : IsLocallyEuclidean n X) {U : Set X} (hU : IsOpenCell n U) :
    cohomology PUnit.{1} (OnePoint X) {∞} (Smith.fieldCoeff.{v, u} R) n ≃ₗ[R] R :=
  (LinearEquiv.ofBijective _ (hε.bijective_toInftyMap hX hU)).symm.trans (hε.coord hU)

theorem IsOrientation.topEquiv_toInftyMap [PreconnectedSpace X] (hε : IsOrientation R n X ε)
    (hX : IsLocallyEuclidean n X) {U : Set X} (hU : IsOpenCell n U)
    (y : compactCohomology X U (Smith.fieldCoeff.{v, u} R) n) :
    hε.topEquiv hX hU ((toInftyMap _ n U).hom y) = hε.coord hU y := by
  simp only [IsOrientation.topEquiv, LinearEquiv.trans_apply]
  congr 1
  exact (LinearEquiv.symm_apply_eq _).2 rfl

/-- **The top group of an orientable connected space** (Bredon, p. 176): a nonempty connected
Hausdorff, second countable, `R`-orientable space `X` that is locally Euclidean of dimension `n`
has `Ȟⁿ(X⁺, ∞; R) ≅ R`. -/
theorem IsOrientable.nonempty_linearEquiv [PreconnectedSpace X] [Nonempty X]
    (h : IsOrientable R n X) (hX : IsLocallyEuclidean n X) :
    Nonempty (cohomology PUnit.{1} (OnePoint X) {∞} (Smith.fieldCoeff.{v, u} R) n ≃ₗ[R] R) := by
  obtain ⟨ε, hε⟩ := h
  obtain ⟨U, hU, -⟩ := hX (Classical.arbitrary X)
  exact ⟨hε.topEquiv hX hU⟩

/-- **Orientability makes the extensions to `X⁺` injective** (Bredon, p. 176): for an
`R`-orientable Hausdorff, second countable space `X` that is locally Euclidean of dimension `n`,
the extension `Ȟⁿ(X⁺, X⁺ − U; R) → Ȟⁿ(X⁺, ∞; R)` from every open `n`-cell `U` is injective. -/
theorem IsOrientable.injective_toInftyMap (h : IsOrientable R n X) (hX : IsLocallyEuclidean n X)
    {U : Set X} (hU : IsOpenCell n U) :
    Function.Injective (toInftyMap (Smith.fieldCoeff.{v, u} R) n U).hom :=
  let ⟨_, hε⟩ := h
  hε.injective_toInftyMap hX hU

/-- **Orientability makes the extensions to `X⁺` bijective** (Bredon, p. 176: "an isomorphism
since `M` is orientable"): for a connected Hausdorff, second countable, `R`-orientable space `X`
that is locally Euclidean of dimension `n`, the extension `Ȟⁿ(X⁺, X⁺ − U; R) → Ȟⁿ(X⁺, ∞; R)`
from every open `n`-cell `U` is bijective. -/
theorem IsOrientable.bijective_toInftyMap [PreconnectedSpace X] (h : IsOrientable R n X)
    (hX : IsLocallyEuclidean n X) {U : Set X} (hU : IsOpenCell n U) :
    Function.Bijective (toInftyMap (Smith.fieldCoeff.{v, u} R) n U).hom :=
  let ⟨_, hε⟩ := h
  hε.bijective_toInftyMap hX hU

end Injectivity

section Converse

variable {X : Type u} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  {R : Type v} [CommRing R] {n : ℕ}

/-- **Generators of a module isomorphic to `R`**: for `e : R ≅ N`, `r ↦ r • e 1` is bijective. -/
theorem bijective_smul_linearEquiv_one {N : Type*} [AddCommGroup N] [Module R N]
    (e : R ≃ₗ[R] N) : Function.Bijective fun r : R => r • e 1 := by
  have h : (fun r : R => r • e 1) = e := funext fun r => by rw [← map_smul, smul_eq_mul, mul_one]
  rw [h]
  exact e.bijective

/-- **Orientability from one injective extension** (Bredon, p. 176): for a connected Hausdorff,
second countable space `X` that is locally Euclidean of dimension `n`, if the extension
`Ȟⁿ(X⁺, X⁺ − U₀; R) → Ȟⁿ(X⁺, ∞; R)` from one open `n`-cell `U₀` is injective, then `X` is
`R`-orientable: all extensions are bijective (`Cech.injective_toInftyMap_iff`,
`Cech.surjective_toInftyMap`), and the generator of `Ȟⁿ(X⁺, ∞; R) ≅ R` pulls back to every
cell. -/
theorem isOrientable_of_injective_toInftyMap [PreconnectedSpace X] (hX : IsLocallyEuclidean n X)
    {U₀ : Set X} (hU₀ : IsOpenCell n U₀)
    (hinj : Function.Injective (toInftyMap (Smith.fieldCoeff.{v, u} R) n U₀).hom) :
    IsOrientable R n X := by
  have := hX.locallyCompactSpace
  have hbij : ∀ U (hU : IsOpenCell n U),
      Function.Bijective (toInftyMap (Smith.fieldCoeff.{v, u} R) n U).hom := fun U hU =>
    ⟨(injective_toInftyMap_iff _ hX hU₀ hU).1 hinj, surjective_toInftyMap _ hX hU⟩
  let θ := fun U (hU : IsOpenCell n U) => LinearEquiv.ofBijective _ (hbij U hU)
  let e₀ : R ≃ₗ[R] cohomology PUnit.{1} (OnePoint X) {∞} (Smith.fieldCoeff.{v, u} R) n :=
    ((cellEquiv _ hU₀).trans ULift.moduleEquiv).symm.trans (θ U₀ hU₀)
  refine ⟨fun U hU => (θ U hU).symm (e₀ 1), fun U hU => ?_, fun U U' hU hU' h => ?_⟩
  · have := bijective_smul_linearEquiv_one (e₀.trans (θ U hU).symm)
    simpa only [LinearEquiv.trans_apply] using this
  · refine (θ U' hU').injective ?_
    rw [LinearEquiv.apply_symm_apply]
    change (toInftyMap _ n U').hom ((extendMap _ n h).hom _) = _
    rw [toInftyMap_extendMap_apply]
    exact (θ U hU).apply_symm_apply _

/-- **Orientability over a field** (Bredon, p. 176): a connected Hausdorff, second countable
space `X` that is locally Euclidean of dimension `n` with `Ȟⁿ(X⁺, ∞; k) ≠ 0` for a field `k` is
`k`-orientable: the extension from a cell is a surjection of a one-dimensional space onto a
nonzero space, hence injective. -/
theorem isOrientable_of_nontrivial {k : Type v} [Field k] [PreconnectedSpace X]
    (hX : IsLocallyEuclidean n X)
    [Nontrivial (cohomology PUnit.{1} (OnePoint X) {∞} (Smith.fieldCoeff.{v, u} k) n)] :
    IsOrientable k n X := by
  have := hX.locallyCompactSpace
  have hne : Nonempty X := by
    by_contra hX'
    rw [not_nonempty_iff] at hX'
    have : ({∞} : Set (OnePoint X)) = univ := by
      ext z
      induction z using OnePoint.rec with
      | infty => exact iff_of_true rfl trivial
      | coe x => exact isEmptyElim x
    have := subsingleton_cohomology_of_eq_univ (G := PUnit.{1}) this .rel
      (Smith.fieldCoeff.{v, u} k) n
    exact not_subsingleton _ this
  obtain ⟨U, hU, -⟩ := hX (Classical.arbitrary X)
  refine isOrientable_of_injective_toInftyMap hX hU ?_
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hx0
  let e := (cellEquiv (Smith.fieldCoeff.{v, u} k) hU).trans ULift.moduleEquiv
  have hex : e x ≠ 0 := fun h => hx0 (e.map_eq_zero_iff.1 h)
  have hspan : ∀ y, y = (e y * (e x)⁻¹) • x := fun y => e.injective (by
    rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hex, mul_one])
  obtain ⟨z, hz⟩ := exists_ne (0 : cohomology PUnit.{1} (OnePoint X) {∞}
    (Smith.fieldCoeff.{v, u} k) n)
  obtain ⟨y, rfl⟩ := surjective_toInftyMap _ hX hU z
  rw [hspan y, map_smul, hx, smul_zero] at hz
  exact hz rfl

end Converse

section Uniqueness

variable {X : Type u} [TopologicalSpace X] [T2Space X] {R : Type v} [CommRing R] {n : ℕ}
  {ε ε' : ∀ U : Set X, IsOpenCell n U → compactCohomology X U (Smith.fieldCoeff.{v, u} R) n}

/-- **Orientations of a connected space differ by a unit** (Bredon, p. 176): two `R`-orientations
`ε`, `ε'` of a connected Hausdorff space `X` that is locally Euclidean of dimension `n` satisfy
`ε' = u • ε` for a unit `u` of `R`: the coordinate of `ε' U` with respect to `ε U` is a unit and
is the same for nested cells, hence for all cells. -/
theorem IsOrientation.exists_unit_smul [PreconnectedSpace X] (hε : IsOrientation R n X ε)
    (hε' : IsOrientation R n X ε') (hX : IsLocallyEuclidean n X) :
    ∃ u : Rˣ, ∀ U (hU : IsOpenCell n U), ε' U hU = (u : R) • ε U hU := by
  have := hX.locallyCompactSpace
  let c := fun (U : Set X) (hU : IsOpenCell n U) => hε.coord hU (ε' U hU)
  have hc : ∀ U hU, ε' U hU = c U hU • ε U hU := fun U hU =>
    ((hε.coord hU).symm_apply_apply (ε' U hU)).symm
  have hunit : ∀ U hU, IsUnit (c U hU) := fun U hU => by
    have h3 : hε.coord hU (hε'.coord hU (ε U hU) • ε' U hU) = 1 := by
      rw [← hε'.coord_symm_apply, LinearEquiv.symm_apply_apply, hε.coord_self]
    rw [map_smul, smul_eq_mul] at h3
    exact IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans h3)
  have hconst : ∀ U U' (hU : IsOpenCell n U) (hU' : IsOpenCell n U'), c U hU = c U' hU' :=
    fun U U' hU hU' => hX.eq_of_isPreconnected c (fun C U hC hU h => by
      simp only [c]
      rw [← hε.coord_extendMap hC hU h, hε'.extendMap_eq C U hC hU h]) hU hU'
  by_cases hne : Nonempty X
  · obtain ⟨U₀, hU₀, -⟩ := hX (Classical.arbitrary X)
    refine ⟨(hunit U₀ hU₀).unit, fun U hU => ?_⟩
    rw [IsUnit.unit_spec, hconst U₀ U hU₀ hU]
    exact hc U hU
  · refine ⟨1, fun U hU => absurd ?_ hne⟩
    obtain ⟨x, -⟩ := hU.nonempty
    exact ⟨x⟩

end Uniqueness

end TopComb.Cech
