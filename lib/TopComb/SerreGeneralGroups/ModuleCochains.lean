module

public import TopComb.SerreGeneralGroups.NormalizedCochains

/-!
# Normalized cochains with values in a module

Let `B` be a simplicial set, `k` a commutative ring and `M` a `k`-module. The cohomology
`Hᵖ(B; M)` of the cochains with values in `M` is the quotient of the normalized cocycles of degree
`p` by the coboundaries of the normalized cochains (`TopComb.surjective_normalizedClass`,
`TopComb.normalizedClass_eq_zero_iff`). Cochains are functions on the simplices.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex

namespace TopComb

variable {k : Type} [CommRing k] {B : SSet.{0}} {p : ℕ} {M : ModuleCat.{0} k}

local notation "kk" => ModuleCat.of k k

variable (B M) in
/-- The complex of cochains of `B` with values in `M`. -/
abbrev moduleCochains : CochainComplex (ModuleCat.{0} k) ℕ :=
  (B.chainComplex kk).linearYonedaObj k M

/-- The coboundary of a function on the simplices with values in a module. -/
def moduleCobd (B : SSet.{0}) (M : ModuleCat.{0} k) (p : ℕ) :
    (B _⦋p⦌ → M) →ₗ[k] (B _⦋p + 1⦌ → M) where
  toFun a σ := ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • a (B.δ i σ)
  map_add' a b := by
    funext σ
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' r a := by
    funext σ
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _

theorem moduleCobd_apply (a : B _⦋p⦌ → M) (σ : B _⦋p + 1⦌) :
    moduleCobd B M p a σ = ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • a (B.δ i σ) := rfl

/-- The functions of values of the cochains. -/
def moduleValues (B : SSet.{0}) (M : ModuleCat.{0} k) (p : ℕ) :
    (moduleCochains B M).X p ≃ₗ[k] (B _⦋p⦌ → M) :=
  cochainValuesLinearEquiv k M B p

theorem moduleValues_eq (x : (moduleCochains B M).X p) :
    moduleValues B M p x = cochainValuesEquiv k M B p x :=
  congrFun (coe_cochainValuesLinearEquiv k M B p) x

theorem moduleValues_d (x : (moduleCochains B M).X p) :
    moduleValues B M (p + 1) ((moduleCochains B M).d p (p + 1) x) =
      moduleCobd B M p (moduleValues B M p x) := by
  rw [moduleValues_eq, moduleValues_eq]
  exact funext fun σ ↦ cochainValuesEquiv_linearYonedaObj_d k M B p x σ

/-- A function vanishes on the degenerate simplices. -/
def IsNormalizedValue (a : B _⦋p⦌ → M) : Prop := ∀ σ ∈ B.degenerate p, a σ = 0

/-- The normalization of a cochain. -/
def normalizeModuleCochain (x : (B.chainComplex kk).X p ⟶ M) : (moduleCochains B M).X p :=
  (normalizationMap k B).f p ≫ x

theorem isNormalizedValue_normalize (x : (B.chainComplex kk).X p ⟶ M) :
    IsNormalizedValue (moduleValues B M p (normalizeModuleCochain x)) := by
  intro σ hσ
  have h : B.ιChainComplex σ ≫ (normalizationMap k B).f p ≫ x = 0 := by
    rw [normalizationMap, HomologicalComplex.comp_f, Category.assoc,
      ιChainComplex_toNormalizedChainComplex_f_assoc, B.ιNormalizedChainComplex_eq_zero σ hσ,
      zero_comp]
  refine (congrFun (moduleValues_eq _) σ).trans ((cochainValuesEquiv_apply k M B p _ σ).trans ?_)
  exact congrArg (fun u : kk ⟶ M ↦ u (1 : k)) h

/-- A normalized cochain is its own normalization. -/
theorem normalizeModuleCochain_eq {x : (B.chainComplex kk).X p ⟶ M}
    (hx : IsNormalizedValue (moduleValues B M p x)) : normalizeModuleCochain x = x := by
  let g : (B.normalizedChainComplex kk).X p ⟶ M :=
    (B.isColimitCofanNormalizedChainComplex kk p).desc
      (Cofan.mk _ fun σ ↦ B.ιChainComplex σ.1 ≫ x)
  have hg : (B.toNormalizedChainComplex kk).f p ≫ g = x := by
    refine B.chainComplex_hom_ext fun σ ↦ ?_
    rw [ιChainComplex_toNormalizedChainComplex_f_assoc]
    by_cases hσ : σ ∈ B.degenerate p
    · rw [B.ιNormalizedChainComplex_eq_zero σ hσ, zero_comp]
      refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
      exact ((cochainValuesEquiv_apply k M B p x σ).symm.trans
        ((congrFun (moduleValues_eq x) σ).symm.trans (hx σ hσ))).symm
    · exact (B.isColimitCofanNormalizedChainComplex kk p).fac _ ⟨⟨σ, hσ⟩⟩
  change (normalizationMap k B).f p ≫ x = x
  rw [← hg, normalizationMap, HomologicalComplex.comp_f, Category.assoc,
    fromNormalizedChainComplex_f_toNormalizedChainComplex_f_assoc]

theorem d_normalizeModuleCochain (x : (B.chainComplex kk).X p ⟶ M) :
    (moduleCochains B M).d p (p + 1) (normalizeModuleCochain x) =
      normalizeModuleCochain ((B.chainComplex kk).d (p + 1) p ≫ x) := by
  refine (ChainComplex.linearYonedaObj_d_apply _ _ _).trans ?_
  change (B.chainComplex kk).d (p + 1) p ≫ (normalizationMap k B).f p ≫ x =
    (normalizationMap k B).f (p + 1) ≫ (B.chainComplex kk).d (p + 1) p ≫ x
  rw [← Category.assoc, ← Category.assoc, (normalizationMap k B).comm]

/-- The normalization of a cocycle differs from the cocycle by a coboundary. -/
theorem exists_d_eq_normalize_sub {x : (B.chainComplex kk).X p ⟶ M}
    (hx : (B.chainComplex kk).d (p + 1) p ≫ x = 0) :
    ∃ w : (moduleCochains B M).X (p - 1),
      (moduleCochains B M).d (p - 1) p w =
        normalizeModuleCochain x - (show (moduleCochains B M).X p from x) := by
  let H : Homotopy (normalizationMap k B) (𝟙 _) :=
    (B.homotopyEquivNormalizedChainComplex kk).homotopyHomInvId
  have h := H.comm p
  rw [Homotopy.prevD_chainComplex] at h
  have h' : (normalizationMap k B).f p ≫ x = dNext p H.hom ≫ x + x := by
    rw [h, Preadditive.add_comp, Preadditive.add_comp, Category.assoc, hx, comp_zero, add_zero,
      HomologicalComplex.id_f, Category.id_comp]
  cases p with
  | zero =>
    refine ⟨0, ?_⟩
    rw [map_zero]
    rw [Homotopy.dNext_zero_chainComplex, zero_comp, zero_add] at h'
    exact (sub_eq_zero.2 h').symm
  | succ p =>
    refine ⟨H.hom p (p + 1) ≫ x, ?_⟩
    refine (ChainComplex.linearYonedaObj_d_apply _ _ _).trans ?_
    rw [Homotopy.dNext_succ_chainComplex, Category.assoc] at h'
    exact eq_sub_of_add_eq h'.symm

/-! ### Cohomology by normalized cocycles -/

variable (B M) in
/-- The normalized cocycles with values in a module. -/
def normalizedCocycles (p : ℕ) : Submodule k (B _⦋p⦌ → M) where
  carrier := {a | IsNormalizedValue a ∧ moduleCobd B M p a = 0}
  add_mem' h h' := ⟨fun σ hσ ↦ by rw [Pi.add_apply, h.1 σ hσ, h'.1 σ hσ, add_zero],
    by rw [map_add, h.2, h'.2, add_zero]⟩
  zero_mem' := ⟨fun _ _ ↦ rfl, map_zero _⟩
  smul_mem' r a h := ⟨fun σ hσ ↦ by rw [Pi.smul_apply, h.1 σ hσ, smul_zero],
    by rw [map_smul, h.2, smul_zero]⟩

theorem d_moduleValues_symm {a : B _⦋p⦌ → M} (ha : moduleCobd B M p a = 0) :
    (moduleCochains B M).d p (p + 1) ((moduleValues B M p).symm a) = 0 := by
  refine (moduleValues B M (p + 1)).injective ?_
  rw [moduleValues_d, LinearEquiv.apply_symm_apply, ha, map_zero]

variable (B M) in
/-- The cohomology class of a normalized cocycle. -/
def normalizedClass (p : ℕ) : normalizedCocycles B M p →ₗ[k] (moduleCochains B M).homology p where
  toFun a := kerClass ((moduleValues B M p).symm a.1) (d_moduleValues_symm a.2.2)
  map_add' a b := by
    have h : (moduleValues B M p).symm (a + b).1 =
        (moduleValues B M p).symm a.1 + (moduleValues B M p).symm b.1 := map_add _ _ _
    rw [← kerClass_add (d_moduleValues_symm a.2.2) (d_moduleValues_symm b.2.2)
      (h ▸ d_moduleValues_symm (a + b).2.2)]
    exact kerClass_congr h _
  map_smul' r a := by
    have h : (moduleValues B M p).symm (r • a).1 = r • (moduleValues B M p).symm a.1 :=
      map_smul _ _ _
    rw [RingHom.id_apply, ← kerClass_smul r (d_moduleValues_symm a.2.2)
      (h ▸ d_moduleValues_symm (r • a).2.2)]
    exact kerClass_congr h _

/-- Every class is the class of a normalized cocycle. -/
theorem surjective_normalizedClass : Function.Surjective (normalizedClass B M p) := by
  intro u
  obtain ⟨x, hx, rfl⟩ := exists_kerClass u
  have hx' : (B.chainComplex kk).d (p + 1) p ≫ (show (B.chainComplex kk).X p ⟶ M from x) = 0 :=
    (ChainComplex.linearYonedaObj_d_apply _ _ _).symm.trans hx
  obtain ⟨w, hw⟩ := exists_d_eq_normalize_sub hx'
  have hn : (moduleCochains B M).d p (p + 1) (normalizeModuleCochain x) = 0 :=
    (d_normalizeModuleCochain _).trans ((congrArg _ hx').trans comp_zero)
  refine ⟨⟨moduleValues B M p (normalizeModuleCochain x), isNormalizedValue_normalize _, ?_⟩, ?_⟩
  · refine (moduleValues_d _).symm.trans ((congrArg _ hn).trans ?_)
    exact map_zero (moduleValues B M (p + 1))
  · refine (kerClass_congr (LinearEquiv.symm_apply_apply _ _) _).trans ?_
    exact (kerClass_eq_iff _ _).2 ⟨w, hw⟩

/-- The class of a normalized cocycle is zero if and only if the cocycle is the coboundary of a
normalized cochain; in degree zero, if and only if it is zero. -/
theorem normalizedClass_eq_zero_iff (a : normalizedCocycles B M (p + 1)) :
    normalizedClass B M (p + 1) a = 0 ↔
      ∃ b : B _⦋p⦌ → M, IsNormalizedValue b ∧ moduleCobd B M p b = a.1 := by
  refine (kerClass_eq_zero_iff _ _).trans ⟨?_, ?_⟩
  · rintro ⟨w, hw⟩
    refine ⟨_, isNormalizedValue_normalize w, ?_⟩
    have hw' : (B.chainComplex kk).d (p + 1) p ≫ (show (B.chainComplex kk).X p ⟶ M from w) =
        (moduleValues B M (p + 1)).symm a.1 :=
      (ChainComplex.linearYonedaObj_d_apply _ _ _).symm.trans hw
    have hv : moduleValues B M (p + 1) ((moduleValues B M (p + 1)).symm a.1) = a.1 :=
      LinearEquiv.apply_symm_apply _ _
    refine (moduleValues_d _).symm.trans (Eq.trans (congrArg _ ?_) hv)
    refine (d_normalizeModuleCochain _).trans ((congrArg _ hw').trans ?_)
    exact normalizeModuleCochain_eq (hv.symm ▸ a.2.1 : IsNormalizedValue (moduleValues B M _ _))
  · rintro ⟨b, -, hb⟩
    refine ⟨(moduleValues B M p).symm b, (moduleValues B M (p + 1)).injective ?_⟩
    refine (moduleValues_d _).trans ?_
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hb]

theorem normalizedClass_zero_eq_zero_iff (a : normalizedCocycles B M 0) :
    normalizedClass B M 0 a = 0 ↔ a = 0 := by
  refine (kerClass_eq_zero_iff _ _).trans ⟨?_, ?_⟩
  · rintro ⟨w, hw⟩
    rw [(moduleCochains B M).shape _ _ (by simp)] at hw
    exact Subtype.ext ((moduleValues B M 0).symm.injective (hw.symm.trans (map_zero _).symm))
  · rintro rfl
    exact ⟨0, (map_zero _).trans (map_zero _).symm⟩

end TopComb
