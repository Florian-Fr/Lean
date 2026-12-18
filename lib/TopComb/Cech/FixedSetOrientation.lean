module

public import TopComb.Cech.FixedSetCells
public import TopComb.Cech.OrientationCoeff
public import TopComb.Cech.OrientationSubspace
public import TopComb.Cech.ManifoldTopDegree
public import TopComb.TransformationGroups.FixedSetComponents

@[expose] public section

/-!
# Orientability of fixed sets of maps of prime period

Bredon, *Introduction to Compact Transformation Groups*, Theorem IV.2.1 (p. 175) for a cyclic
group of odd prime order. The components of a space covered by open cells are locally Euclidean
of constant dimension (`Cech.isLocallyEuclidean_connectedComponent`); a component of the fixed
set of full dimension `n` in a clopen connected `n`-manifold `N` is `N` itself
(`Cech.range_connectedComponent_fixedPoints`); and
`Cech.exists_isOrientable_connectedComponent_fixedPoints`: for `G = ℤ_p`, `p` odd, acting with
linear fixed cells, the component of the fixed set through a point of a clopen connected
`ℤ`-orientable `n`-manifold `N` is a `ℤ`-orientable manifold of dimension `r ≤ n`.
-/

noncomputable section

open Set Topology CategoryTheory MulAction
open scoped OnePoint Pointwise

namespace TopComb.Cech

universe u v

section Dimension

variable {X : Type u} [TopologicalSpace X]

/-- An open `k`-cell is a neighborhood on which the space is locally Euclidean of dimension `k`. -/
theorem IsOpenCell.isLocallyEuclideanAt {k : ℕ} {U : Set X} (hU : IsOpenCell k U) {x : X}
    (hx : x ∈ U) : IsLocallyEuclideanAt x k := by
  obtain ⟨φ, hφ, rfl⟩ := hU.exists_isOpenEmbedding
  exact ⟨φ, hφ, hx⟩

/-- **The dimension of a connected locally Euclidean space is constant**: in a preconnected
space in which every point is locally Euclidean of some dimension, the dimension at one point is
the dimension everywhere (invariance of dimension, `TopComb.IsLocallyEuclideanAt.eq`). -/
theorem IsLocallyEuclidean.of_preconnectedSpace [PreconnectedSpace X]
    (h : ∀ x : X, ∃ k, IsLocallyEuclideanAt x k) {x₀ : X} {r : ℕ}
    (hr : IsLocallyEuclideanAt x₀ r) : IsLocallyEuclidean r X := by
  set O : Set X := {x | IsLocallyEuclideanAt x r}
  have hopen : ∀ k, IsOpen {x : X | IsLocallyEuclideanAt x k} := fun k =>
    isOpen_iff_forall_mem_open.2 fun x ⟨φ, hφ, hx⟩ =>
      ⟨range φ, fun _ hy => ⟨φ, hφ, hy⟩, hφ.isOpen_range, hx⟩
  have hO : IsClopen O := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun x hx => ?_), hopen r⟩
    obtain ⟨k, hk⟩ := h x
    obtain ⟨φ, hφ, hxφ⟩ := hk
    refine ⟨range φ, fun y hy hyO => hx ?_, hφ.isOpen_range, hxφ⟩
    have := (IsLocallyEuclideanAt.eq ⟨φ, hφ, hy⟩ hyO)
    subst this
    exact ⟨φ, hφ, hxφ⟩
  have hOu := hO.eq_univ ⟨x₀, hr⟩
  exact isLocallyEuclidean_iff.2 fun x => (hOu.symm ▸ mem_univ x : x ∈ O)

/-- **Components of spaces covered by cells** (Bredon, p. 175): if every point of `Z` lies in an
open cell, then the component of a point `x` lying in an open `r`-cell is open and locally
Euclidean of dimension `r`. -/
theorem isLocallyEuclidean_connectedComponent {Z : Type u} [TopologicalSpace Z]
    (h : ∀ z : Z, ∃ k V, IsOpenCell k V ∧ z ∈ V) {x : Z} {r : ℕ} {U : Set Z}
    (hU : IsOpenCell r U) (hx : x ∈ U) :
    IsOpen (connectedComponent x) ∧ IsLocallyEuclidean r (connectedComponent x) := by
  have hCo : ∀ y : Z, IsOpen (connectedComponent y) := fun y =>
    isOpen_connectedComponent_of_forall_exists (fun z => by
      obtain ⟨k, V, hV, hzV⟩ := h z
      exact ⟨V, hV.isOpen, hzV, hV.isPreconnected⟩) y
  refine ⟨hCo x, ?_⟩
  have : PreconnectedSpace (connectedComponent x) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_connectedComponent
  have hsub : ∀ {k : ℕ} {V : Set Z} (_ : IsOpenCell k V) (z : connectedComponent x),
      (z : Z) ∈ V → IsLocallyEuclideanAt z k := fun {k V} hV z hzV => by
    have hVC : V ⊆ connectedComponent x := by
      rw [connectedComponent_eq z.2]
      exact hV.isPreconnected.subset_connectedComponent hzV
    exact (hV.preimage_val hVC).isLocallyEuclideanAt hzV
  refine IsLocallyEuclidean.of_preconnectedSpace (fun z => ?_)
    (hsub hU ⟨x, mem_connectedComponent⟩ hx)
  obtain ⟨k, V, hV, hzV⟩ := h z
  exact ⟨k, hsub hV z hzV⟩

end Dimension

section Collapse

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y] {R : Type v}
  [CommRing R] (M : ModuleCat.{max u v} R) (i : ℕ)

omit [LocallyCompactSpace Y] in
/-- **The collapse and the extensions** (Bredon, p. 175): for open sets `D ⊆ W`, the collapse
`Y⁺ → W⁺` carries `Ȟⁱ(W⁺, W⁺ − D) → Ȟⁱ(W⁺, ∞)` to `Ȟⁱ(Y⁺, Y⁺ − D) → Ȟⁱ(Y⁺, Y⁺ − W)`. -/
theorem collapse_toInftyMap_apply {W D : Set Y} (hW : IsOpen W) (hDW : D ⊆ W)
    (x : compactCohomology W (Subtype.val ⁻¹' D : Set W) M i) :
    (cohomologyMap .rel M i (continuous_onePointRestrict hW) (punit_equivariant _)
        (onePointCompl_subset_preimage_onePointRestrict W)).hom
        ((toInftyMap M i (Subtype.val ⁻¹' D : Set W)).hom x) =
      (extendMap M i hDW).hom ((cohomologyMap .rel M i (continuous_onePointRestrict hW)
        (punit_equivariant _) (onePointCompl_subset_preimage_compl_onePointTrace W D)).hom x) :=
  have h₁ : onePointCompl W ⊆ onePointRestrict W ⁻¹' (onePointTrace W D)ᶜ :=
    (onePointCompl_mono hDW).trans (onePointCompl_subset_preimage_compl_onePointTrace W D)
  (cohomologyMap_restrictMap_apply M i (continuous_onePointRestrict hW) _ _ h₁ x).trans
    (restrictMap_cohomologyMap_apply M i (continuous_onePointRestrict hW) _ _ h₁ x).symm

/-- **Bijective extensions of open subsets**: for open sets `D ⊆ W` of a locally compact
Hausdorff space `Y`, if `Ȟⁱ(W⁺, W⁺ − D; M) → Ȟⁱ(W⁺, ∞; M)` is bijective, then so is the extension
`Ȟⁱ(Y⁺, Y⁺ − D; M) → Ȟⁱ(Y⁺, Y⁺ − W; M)`. -/
theorem bijective_extendMap_of_bijective_toInftyMap {W D : Set Y} (hW : IsOpen W)
    (hD : IsOpen D) (hDW : D ⊆ W)
    (h : Function.Bijective (toInftyMap M i (Subtype.val ⁻¹' D : Set W)).hom) :
    Function.Bijective (extendMap M i hDW).hom :=
  bijective_of_comp_eq (fun a => (collapse_toInftyMap_apply M i hW hDW a).symm)
    (bijective_cohomologyMap_onePointRestrict_onePointCompl M i hW hD hDW) h
    (bijective_cohomologyMap_onePointRestrict_infty_compl M i hW)

end Collapse

section Homeomorph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Components along homeomorphisms.** -/
theorem image_connectedComponent_homeomorph (e : X ≃ₜ Y) (x : X) :
    e '' connectedComponent x = connectedComponent (e x) := by
  refine (e.continuous.image_connectedComponent_subset x).antisymm fun z hz => ?_
  have h := e.symm.continuous.image_connectedComponent_subset (e x)
  rw [e.symm_apply_apply] at h
  exact ⟨e.symm z, h ⟨z, hz, rfl⟩, e.apply_symm_apply z⟩

end Homeomorph

section PrimePeriod

variable {G : Type*} [Group G] {Y : Type u} [TopologicalSpace Y] [MulAction G Y]
  [ContinuousConstSMul G Y]

omit [ContinuousConstSMul G Y] in
/-- **A clopen connected set through a fixed point is invariant.** -/
theorem smul_mem_of_isClopen [ContinuousConstSMul G Y] {N : Set Y} (hNc : IsClopen N)
    (hNp : IsPreconnected N) {x : Y} (hx : x ∈ fixedPoints G Y) (hxN : x ∈ N) (c : G) {z : Y}
    (hz : z ∈ N) : c • z ∈ N :=
  (hNp.image _ (continuous_const_smul c).continuousOn).subset_isClopen hNc
    ⟨x, ⟨x, hxN, hx c⟩, hxN⟩ ⟨z, hz, rfl⟩

omit [MulAction G Y] [ContinuousConstSMul G Y] in
/-- **Cells meeting a clopen locally Euclidean set**: an open `m`-cell `U` of `Y` meeting a clopen
set `N` that is locally Euclidean of dimension `n` lies in `N`, and `m = n`. -/
theorem IsOpenCell.subset_and_eq_of_isClopen {N : Set Y} (hNc : IsClopen N) {n : ℕ}
    (hNe : IsLocallyEuclidean n N) {U : Set Y} {m : ℕ} (hU : IsOpenCell m U) {y : Y}
    (hyU : y ∈ U) (hyN : y ∈ N) : U ⊆ N ∧ m = n := by
  have hUN := hU.isPreconnected.subset_isClopen hNc ⟨y, hyU, hyN⟩
  exact ⟨hUN, IsLocallyEuclideanAt.eq ((hU.preimage_val hUN).isLocallyEuclideanAt
    (x := ⟨y, hyN⟩) hyU) (isLocallyEuclidean_iff.1 hNe ⟨y, hyN⟩)⟩

omit [ContinuousConstSMul G Y] in
/-- **A component of the fixed set of full dimension** is the whole clopen connected set: if `N`
is clopen, connected and locally Euclidean of dimension `n` and the component `F` of `Y^G`
through `x ∈ N` is locally Euclidean of dimension `n`, then `F = N` (`F` is open in `Y` by the
linear fixed cells, and closed). -/
theorem range_connectedComponent_fixedPoints [T2Space Y] [ContinuousConstSMul G Y]
    (hY : HasLinearFixedCells G Y) {N : Set Y} (hNc : IsClopen N) (hNp : IsPreconnected N)
    {n : ℕ} (hNe : IsLocallyEuclidean n N) (x : fixedPoints G Y) (hx : (x : Y) ∈ N)
    (hFe : IsLocallyEuclidean n (connectedComponent x)) :
    range (fun z : connectedComponent x => (z : Y)) = N := by
  set F := connectedComponent x
  have hFN : F ⊆ Subtype.val ⁻¹' N := isPreconnected_connectedComponent.subset_isClopen
    (hNc.preimage continuous_subtype_val) ⟨x, mem_connectedComponent, hx⟩
  refine Subset.antisymm (by rintro _ ⟨z, rfl⟩; exact hFN z.2) ?_
  have hcl : IsClosed (range fun z : F => (z : Y)) := by
    rw [range_comp' Subtype.val Subtype.val, Subtype.range_coe]
    exact (TauCeti.isClosed_fixedPoints_of_continuousConstSMul (M := G)
      (X := Y)).isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  have hop : IsOpen (range fun z : F => (z : Y)) := by
    refine isOpen_iff_forall_mem_open.2 ?_
    rintro _ ⟨y, rfl⟩
    obtain ⟨V, k, s, hVo, hyV, -, ⟨eV⟩, hV'o, ⟨eV'⟩, hsk, hskV⟩ := hY.exists_cell y.1.2
    obtain ⟨-, hkn⟩ := IsOpenCell.subset_and_eq_of_isClopen hNc hNe ⟨hVo, ⟨eV⟩⟩ hyV (hFN y.2)
    have hV'c : IsOpenCell s (Subtype.val ⁻¹' V : Set (fixedPoints G Y)) := ⟨hV'o, ⟨eV'⟩⟩
    have hV'F : (Subtype.val ⁻¹' V : Set (fixedPoints G Y)) ⊆ F := by
      change _ ⊆ connectedComponent x
      rw [connectedComponent_eq y.2]
      exact hV'c.isPreconnected.subset_connectedComponent hyV
    have hs : s = n := IsLocallyEuclideanAt.eq
      ((hV'c.preimage_val hV'F).isLocallyEuclideanAt (x := y) hyV)
      (isLocallyEuclidean_iff.1 hFe y)
    have hVfix := hskV (by omega)
    exact ⟨V, fun z hz => ⟨⟨⟨z, hVfix hz⟩, hV'F hz⟩, rfl⟩, hVo, hyV⟩
  exact hNp.subset_isClopen ⟨hcl, hop⟩ ⟨x, hx, ⟨x, mem_connectedComponent⟩, rfl⟩

variable [Finite G] [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] {p : ℕ}
  [Fact p.Prime] {g : G}

/-- **Theorem IV.2.1 for maps of odd prime period** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem IV.2.1, p. 175, for `G = ℤ_p`, `p` odd), in a form local to a
clopen connected set: let `G` be cyclic of odd prime order `p` acting on a locally compact,
Hausdorff, second countable space `Y` with linear fixed cells, and let `N ⊆ Y` be clopen,
connected, locally Euclidean of dimension `n` and `ℤ`-orientable. Then the component `F` of
`Y^G` through a point `x ∈ N ∩ Y^G` is locally Euclidean of some dimension `r ≤ n` and
`ℤ`-orientable. For `r < n` this is the argument of the book: `Ȟʳ(F⁺, F⁺ − U ∩ F; ℤ_p) →
Ȟʳ(F⁺, ∞; ℤ_p)` is injective for the cell `U` at `x` (`Cech.injective_extendMap_fixedPoints`,
`Cech.injective_toInftyMap_subtype`), so that `F` is `ℤ_p`-orientable, hence `ℤ`-orientable as
`p` is odd; for `r = n`, `F` is the component `N`. -/
theorem exists_isOrientable_connectedComponent_fixedPoints (hG : Nat.card G = p)
    (hg : ∀ h : G, h ∈ Subgroup.zpowers g) (hp : p ≠ 2) (hY : HasLinearFixedCells G Y)
    {N : Set Y} (hNc : IsClopen N) (hNp : IsPreconnected N) {n : ℕ}
    (hNe : IsLocallyEuclidean n N) (hNo : IsOrientable ℤ n N) (x : fixedPoints G Y)
    (hx : (x : Y) ∈ N) :
    ∃ r ≤ n, IsLocallyEuclidean r (connectedComponent x) ∧
      IsOrientable ℤ r (connectedComponent x) := by
  set 𝔽 := Smith.fieldCoeff.{0, u} (ZMod p)
  have hNG : ∀ c : G, ∀ z ∈ N, c • z ∈ N := fun c z hz =>
    smul_mem_of_isClopen hNc hNp x.2 hx c hz
  have : PreconnectedSpace N := isPreconnected_iff_preconnectedSpace.1 hNp
  have hcells : ∀ z : fixedPoints G Y, ∃ k V, IsOpenCell k V ∧ z ∈ V := fun z => by
    obtain ⟨U, m, r, -, hzU, -, -, ho, ⟨f⟩, -⟩ := hY.exists_cell z.2
    exact ⟨r, _, ⟨ho, ⟨f⟩⟩, hzU⟩
  obtain ⟨U, m, r, hUo, hxU, hUG, ⟨eU⟩, hU'o, ⟨eU'⟩, hrm, hrmU⟩ := hY.exists_cell x.2
  have hUc : IsOpenCell m U := ⟨hUo, ⟨eU⟩⟩
  obtain ⟨hUN, hmn⟩ := IsOpenCell.subset_and_eq_of_isClopen hNc hNe hUc hxU hx
  rw [← hmn] at hNe hNo ⊢
  set U' : Set (fixedPoints G Y) := Subtype.val ⁻¹' U
  have hU'c : IsOpenCell r U' := ⟨hU'o, ⟨eU'⟩⟩
  obtain ⟨hFo, hFe⟩ := isLocallyEuclidean_connectedComponent hcells hU'c (show x ∈ U' from hxU)
  set F := connectedComponent x
  have : PreconnectedSpace F :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_connectedComponent
  have hU'F : U' ⊆ F := hU'c.isPreconnected.subset_connectedComponent hxU
  have hFN : F ⊆ Subtype.val ⁻¹' N := isPreconnected_connectedComponent.subset_isClopen
    (hNc.preimage continuous_subtype_val) ⟨x, mem_connectedComponent, hx⟩
  refine ⟨r, hrm, hFe, ?_⟩
  rcases hrm.lt_or_eq with hrn | hrn
  · -- the Smith-sequence argument
    have hvan : ∀ k, m < k → Subsingleton (compactCohomology Y N 𝔽 k) := fun k hk => by
      have := subsingleton_cohomology_onePoint_of_isLocallyEuclidean hNe {∞} 𝔽 hk
      exact (collapseEquiv 𝔽 k hNc.isOpen).symm.subsingleton
    obtain ⟨ε, hε⟩ := hNo.zmod p hNe
    have he := bijective_extendMap_of_bijective_toInftyMap 𝔽 m hNc.isOpen hUo hUN
      (hε.bijective_toInftyMap hNe (hUc.preimage_val hUN))
    have hinj := injective_extendMap_fixedPoints hG hg hrn hUc hNc.isOpen hUN hUG hNG hU'c
      hvan he
    have hinjF := injective_toInftyMap_subtype 𝔽 r hFo hU'o hU'F hFN hinj
    exact (isOrientable_of_injective_toInftyMap hFe (hU'c.preimage_val hU'F) hinjF).of_zmod p
      hp hFe
  · -- `U` consists of fixed points, and `F` is homeomorphic to `N`
    subst hrn
    have hFeq : (fun z : F => (z : Y)) '' univ = N := by
      rw [image_univ]
      exact range_connectedComponent_fixedPoints hY hNc hNp hNe x hx hFe
    have hι : IsEmbedding (fun z : F => (z : Y)) :=
      IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
    let φ : F ≃ₜ N := hι.toHomeomorph.trans (Homeomorph.setCongr (by rw [← image_univ, hFeq]))
    have : Nonempty F := ⟨⟨x, mem_connectedComponent⟩⟩
    exact IsOrientable.of_homeomorph φ hNo

end PrimePeriod

end TopComb.Cech
