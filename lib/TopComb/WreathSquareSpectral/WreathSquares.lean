module

public import TopComb.WreathSquareSpectral.SquareBundles
public import TopComb.WreathSquare.InfinitePower
public import TopComb.Index.Products.Spheres

/-!
# The spectral sequences of `(X × X) ×_{ℤ/2} S^k` and `(X × X) ×_{ℤ/2} S^∞`

Let `ℤ/2` act on `X × X` by the exchange of the two factors and on the spheres by the antipodal
map. For every space `X` and `k ≥ 0` the Serre spectral sequences with coefficients in `𝔽₂` of
`(X × X) ×_{ℤ/2} S^k → ℝP^k` and `(X × X) ×_{ℤ/2} S^∞ → ℝP^∞` collapse at `E₂`
(`TopComb.WreathSquareSpectral.degenerates_wreathSquare`,
`TopComb.WreathSquareSpectral.degenerates_infiniteWreathSquare`). The sphere `S^∞` is a contractible
space with a free action of `ℤ/2`. The spectral sequence is the one of the filtration of the
singular cochains of the total space by the preimages of the skeleta of the singular complex of the
base (`TopComb.WreathSquareSpectral.serreTower`).
-/

@[expose] public section

noncomputable section

open CategoryTheory SSet TauCeti Module Topology

namespace TopComb.WreathSquareSpectral

open Height (H Sing cross)

local notation "𝔽" => ZMod 2

/-- The composition of a quotient covering with an equivariant homeomorphism. -/
theorem isQuotientCoveringMap_comp {G E E' B : Type} [Group G] [TopologicalSpace E]
    [TopologicalSpace E'] [TopologicalSpace B] [MulAction G E] [MulAction G E'] {f : E' → B}
    (hf : IsQuotientCoveringMap f G) (φ : E ≃ₜ E') (hφ : ∀ (g : G) e, φ (g • e) = g • φ e) :
    IsQuotientCoveringMap (f ∘ φ) G where
  toIsQuotientMap := hf.toIsQuotientMap.comp φ.isQuotientMap
  continuous_const_smul g := by
    have h : (fun e : E ↦ g • e) = φ.symm ∘ (fun e ↦ g • e) ∘ φ :=
      funext fun e ↦ (φ.symm_apply_eq.2 (hφ g e).symm).symm
    rw [h]
    exact φ.symm.continuous.comp ((hf.continuous_const_smul g).comp φ.continuous)
  apply_eq_iff_mem_orbit {e e'} := by
    refine hf.apply_eq_iff_mem_orbit.trans ⟨?_, ?_⟩
    · rintro ⟨g, hg⟩
      exact ⟨g, φ.injective ((hφ g e').trans hg)⟩
    · rintro ⟨g, hg⟩
      exact ⟨g, (hφ g e').symm.trans (congrArg φ hg)⟩
  disjoint e := by
    obtain ⟨U, hU, h⟩ := hf.disjoint (φ e)
    refine ⟨φ ⁻¹' U, φ.continuous.continuousAt hU, fun g hg ↦ h g ?_⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, hx'⟩ := hg
    exact ⟨g • φ x, ⟨φ x, hx, rfl⟩, (hφ g x) ▸ hx'⟩

variable (X : Type) [TopologicalSpace X]

/-! ### The bundles over the projective spaces -/

/-- The homeomorphism `S^k × (X × X) ≅ X × X × S^k`. -/
def finiteCoverHomeo (k : ℕ) : Examples.Sphere k × Square X ≃ₜ WreathSquare.Cover X k :=
  (Homeomorph.prodComm (Examples.Sphere k) (X × X)).trans (Homeomorph.prodAssoc _ _ _)

/-- The projection `S^k × (X × X) → (X × X) ×_{ℤ/2} S^k`. -/
def finiteTotal (k : ℕ) : C(Examples.Sphere k × Square X, WreathSquare X k) :=
  WreathSquare.mk.comp (finiteCoverHomeo X k)

/-- The space `(X × X) ×_{ℤ/2} S^k` is the bundle with fibre `X × X` associated with the double
cover `S^k → ℝP^k`. -/
theorem isAssociatedBundle_wreathSquare (k : ℕ) : IsAssociatedBundle ℤˣ (Examples.projection k)
    (finiteTotal X k) (WreathSquare.toProjective X k) where
  cover := Geometry.antipodal_principal k
  total := isQuotientCoveringMap_comp WreathSquare.isQuotientCoveringMap_mk (finiteCoverHomeo X k)
    fun g z ↦ by
      rcases Int.units_eq_one_or g with rfl | rfl
      · rw [one_smul, one_smul]
      · exact Prod.ext rfl (Prod.ext rfl (TauCeti.Sphere.neg_one_smul _))
  proj z := WreathSquare.toProjective_mk _ _ _

/-- The homeomorphism `S^∞ × (X × X) ≅ X × X × S^∞`. -/
def infiniteCoverHomeo : InfiniteSphere × Square X ≃ₜ InfiniteWreathSquare.Cover X :=
  (Homeomorph.prodComm InfiniteSphere (X × X)).trans (Homeomorph.prodAssoc _ _ _)

/-- The projection `S^∞ × (X × X) → (X × X) ×_{ℤ/2} S^∞`. -/
def infiniteTotal : C(InfiniteSphere × Square X, InfiniteWreathSquare X) :=
  InfiniteWreathSquare.mk.comp (infiniteCoverHomeo X)

/-- The space `(X × X) ×_{ℤ/2} S^∞` is the bundle with fibre `X × X` associated with the double
cover `S^∞ → ℝP^∞`. -/
theorem isAssociatedBundle_infiniteWreathSquare : IsAssociatedBundle ℤˣ InfiniteSphere.projection
    (infiniteTotal X) (InfiniteWreathSquare.toProjective X) where
  cover := InfiniteSphere.isQuotientCoveringMap_projection
  total := isQuotientCoveringMap_comp InfiniteWreathSquare.isQuotientCoveringMap_mk
    (infiniteCoverHomeo X) fun g z ↦ by
      rcases Int.units_eq_one_or g with rfl | rfl
      · rw [one_smul, one_smul]
      · exact Prod.ext rfl (Prod.ext rfl (InfiniteSphere.neg_one_smul _))
  proj z := InfiniteWreathSquare.toProjective_mk _

/-! ### The cohomology of the spheres -/

/-- The sphere `S^{N+1}` with the antipodal map satisfies the hypotheses on the double cover. -/
theorem isSphereCover_sphere (N : ℕ) :
    IsAssociatedBundle.IsSphereCover (Examples.Sphere (N + 1)) (Examples.RP (N + 1)) N where
  low i hi := Height.subsingleton_sphere_of_ne (Nat.succ_ne_zero i) (by omega)
  top := Height.finrank_sphere N
  high i hi := Height.subsingleton_sphere (by omega)
  base := Height.DoubleCover.subsingleton_base (Geometry.antipodal_principal (N + 1))
    (fun _ hi ↦ Height.subsingleton_sphere hi) (Products.mono_antipodalClass_succ (N + 1))
      (Nat.lt_succ_self _)

/-- The cohomology of `S^∞` vanishes in positive degrees. -/
theorem subsingleton_infiniteSphere (i : ℕ) : Subsingleton (H InfiniteSphere (i + 1)) :=
  ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_of_contractibleSpace _ _ _ _
    (Nat.succ_ne_zero i))

/-! ### The case of a point as the base -/

/-- A homeomorphism is a quotient covering for the trivial group. -/
theorem isQuotientCoveringMap_of_subsingleton {G E B : Type} [Group G] [Subsingleton G]
    [TopologicalSpace E] [TopologicalSpace B] [MulAction G E] (φ : E ≃ₜ B) :
    IsQuotientCoveringMap φ G where
  toIsQuotientMap := φ.isQuotientMap
  continuous_const_smul g := by
    obtain rfl := Subsingleton.elim 1 g
    exact continuous_id.congr fun e ↦ (one_smul G e).symm
  apply_eq_iff_mem_orbit {e e'} := by
    refine φ.injective.eq_iff.trans ⟨fun h ↦ h ▸ ⟨1, one_smul G e⟩, ?_⟩
    rintro ⟨g, rfl⟩
    obtain rfl := Subsingleton.elim 1 g
    exact one_smul G e'
  disjoint e := ⟨Set.univ, Filter.univ_mem, fun g _ ↦ Subsingleton.elim g 1⟩

/-- The Serre spectral sequence of a map to a point whose total space is homeomorphic to `F`
collapses at `E₂`. -/
theorem degenerates_of_unique {F W B : Type} [TopologicalSpace F] [TopologicalSpace W]
    [TopologicalSpace B] [Unique B] (φ : F ≃ₜ W) (π : C(W, B)) : (serreTower 𝔽 π).Degenerates := by
  let : MulAction (⊥ : Subgroup ℤˣ) F :=
    { smul _ y := y, one_smul _ := rfl, mul_smul _ _ _ := rfl }
  have : ContinuousConstSMul (⊥ : Subgroup ℤˣ) F := ⟨fun _ ↦ continuous_id⟩
  have h : IsAssociatedBundle (⊥ : Subgroup ℤˣ) (E := Unit) (F := F)
      (Homeomorph.homeomorphOfUnique Unit B : C(Unit, B))
      ((φ : C(F, W)).comp (Homeomorph.uniqueProd Unit F : C(Unit × F, F))) π :=
    { cover := isQuotientCoveringMap_of_subsingleton (Homeomorph.homeomorphOfUnique Unit B)
      total := isQuotientCoveringMap_of_subsingleton ((Homeomorph.uniqueProd Unit F).trans φ)
      proj _ := Subsingleton.elim _ _ }
  refine degenerates_iff_columnDegenerates.2 fun n ↦ columnDegenerates_of_vanish π n fun m hm s ↦ ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  have := ModuleCat.subsingleton_of_isZero (isZero_groupCohomology_succ_of_subsingleton
    (fibreRep 𝔽 (⊥ : Subgroup ℤˣ) F s) m)
  exact (h.pageEquivGroupCohomology 𝔽 (m + 1) s).toEquiv.subsingleton

/-! ### Collapse -/

/-- **Collapse over `ℝP^k`.** For every space `X` and every `k ≥ 0` all differentials `d_r`,
`r ≥ 2`, of the Serre spectral sequence of `(X × X) ×_{ℤ/2} S^k → ℝP^k` with coefficients in `𝔽₂`
vanish. This is Corollary 3.5 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück,
G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350, for
`d = k + 1`. -/
theorem degenerates_wreathSquare (k : ℕ) :
    (serreTower 𝔽 (WreathSquare.toProjective X k)).Degenerates := by
  cases k with
  | zero =>
    have : Unique (Examples.RP 0) := Unique.mk' _
    obtain ⟨s⟩ := TopComb.sphere_nonempty 0
    exact degenerates_of_unique (WreathSquare.homeomorphZero X s) _
  | succ N =>
    have := WreathSquare.pathConnectedSpace_sphere N
    exact degenerates_square_of_sphere (isAssociatedBundle_wreathSquare X (N + 1))
      (isSphereCover_sphere N)

/-- **Collapse over `ℝP^∞`.** For every space `X` all differentials `d_r`, `r ≥ 2`, of the Serre
spectral sequence of `(X × X) ×_{ℤ/2} S^∞ → ℝP^∞` with coefficients in `𝔽₂` vanish. This is
Theorem 3.4 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück, G. M. Ziegler, *Equivariant
cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350. -/
theorem degenerates_infiniteWreathSquare :
    (serreTower 𝔽 (InfiniteWreathSquare.toProjective X)).Degenerates :=
  degenerates_square_of_acyclic (isAssociatedBundle_infiniteWreathSquare X)
    subsingleton_infiniteSphere

end TopComb.WreathSquareSpectral
