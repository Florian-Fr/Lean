module

public import TopComb.MomentAngleTor.OpenPartBasis
public import TopComb.MomentAngleTor.SquarefreeKoszul

/-!
# The comparison of the finite model with singular cochains

The map `modelMap` from the finite Koszul model to the singular cochains of `ℂ^ι` that sends
`∏ u i ∏ v j` to the sorted word in the cochains `u i` and `v j` commutes with the differentials.
For a family `F` of subsets of `ι` that is closed under subsets, it maps the ideal of `F` to the
cochains that vanish on all simplices inside one of the open sets `openPart σ`, `σ ∈ F`. The induced
map of the quotients is a quasi-isomorphism. This is proved by gluing, by induction on the size of
`F`, from the families of all subsets of one set, for which both sides are computed.

## Main definitions and statements

* `TopComb.MomentAngleTor.modelMap`, `TopComb.MomentAngleTor.cochD_modelMap`: the map of complexes.
* `TopComb.MomentAngleTor.famVan F`: the cochains that vanish on the small simplices.
* `TopComb.MomentAngleTor.IsQuasiIsoFor`: the map of the quotients is a quasi-isomorphism, stated
  as the acyclicity of its cone.
* `TopComb.MomentAngleTor.isQuasiIsoFor`: this holds for each family that is closed under subsets.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Finset

namespace TopComb.MomentAngleTor

variable (R : Type) [CommRing R] {ι : Type} [Fintype ι] [LinearOrder ι]

/-- The map from the finite model to the cochains of `ℂ^ι`. -/
def modelMap : KoszulModel ι R →ₗ[R] CochRing R (Affine ι) where
  toFun x := ∑ J : Finset ι, ∑ ρ ∈ J.powerset, strand x J ρ • sortedWord R J ρ
  map_add' x y := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun J _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun ρ _ => add_smul _ _ _
  map_smul' r x := by
    rw [Finset.smul_sum]
    refine sum_congr rfl fun J _ => ?_
    rw [Finset.smul_sum]
    exact sum_congr rfl fun ρ _ => mul_smul _ _ _

theorem modelMap_apply (x : KoszulModel ι R) :
    modelMap R x = ∑ J : Finset ι, ∑ ρ ∈ J.powerset, strand x J ρ • sortedWord R J ρ := rfl

/-- **The map commutes with the differentials.** -/
theorem cochD_modelMap (x : KoszulModel ι R) : cochD (modelMap R x) = modelMap R (modelD x) := by
  rw [modelMap_apply, modelMap_apply, map_sum]
  refine sum_congr rfl fun J _ => ?_
  rw [map_sum]
  have h : ∑ ρ ∈ J.powerset, cochD (strand x J ρ • sortedWord R J ρ) =
      ∑ ρ ∈ J.powerset, strand x J ρ • famDiff R J (sortedWord R J) ρ :=
    sum_congr rfl fun ρ _ => by rw [map_smul, cochD_sortedWord]
  rw [h, sum_smul_famDiff]
  exact sum_congr rfl fun ρ hρ => by rw [modelD_strand x (mem_powerset.mp hρ)]

/-- The cochains of `ℂ^ι` that vanish on the simplices in the sets `openPart σ` for `σ ∈ F`. -/
def famVan (F : Set (Finset ι)) : Submodule R (CochRing R (Affine ι)) :=
  cochVan R (X := Affine ι) fun σ : F => openPart σ.1

variable {R}

omit [Fintype ι] [LinearOrder ι] in
theorem mem_famVan {F : Set (Finset ι)} {a : CochRing R (Affine ι)} :
    a ∈ famVan R F ↔ ∀ σ ∈ F, openRes R σ a = 0 :=
  mem_cochVan.trans Subtype.forall

omit [Fintype ι] [LinearOrder ι] in
theorem cochD_mem_famVan {F : Set (Finset ι)} {a : CochRing R (Affine ι)} (h : a ∈ famVan R F) :
    cochD a ∈ famVan R F := cochD_mem_cochVan h

/-- **The map respects the ideals.** -/
theorem modelMap_mem_famVan {F : Set (Finset ι)} (hF : IsLowerSet F) {x : KoszulModel ι R}
    (hx : x ∈ modelIdeal R F) : modelMap R x ∈ famVan R F := by
  refine mem_famVan.mpr fun σ hσ => ?_
  rw [modelMap_apply, map_sum]
  refine Finset.sum_eq_zero fun J _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun ρ hρ => ?_
  rw [map_smul]
  by_cases h : ρ ⊆ σ
  · rw [strand, hx _ ρ (hF h hσ) sdiff_disjoint, zero_smul]
  · rw [openRes_sortedWord R (mem_powerset.mp hρ) h, smul_zero]

variable (R) in
/-- The map from the quotient of the model by the ideal of `F` to the cochains on the small
simplices is a quasi-isomorphism: its cone is acyclic. -/
def IsQuasiIsoFor (F : Set (Finset ι)) : Prop :=
  ∀ (a : KoszulModel ι R) (b : CochRing R (Affine ι)), modelD a ∈ modelIdeal R F →
    cochD b - modelMap R a ∈ famVan R F → ∃ a' b', modelD a' - a ∈ modelIdeal R F ∧
      b - modelMap R a' - cochD b' ∈ famVan R F

/-! ### Gluing -/

/-- **Gluing.** -/
theorem IsQuasiIsoFor.union {F G : Set (Finset ι)} (hF : IsLowerSet F) (hG : IsLowerSet G)
    (h₁ : IsQuasiIsoFor R F) (h₂ : IsQuasiIsoFor R G) (h₃ : IsQuasiIsoFor R (F ∩ G)) :
    IsQuasiIsoFor R (F ∪ G) := by
  intro a b ha hb
  rw [modelIdeal_union, Submodule.mem_inf] at ha
  have hb' : cochD b - modelMap R a ∈ famVan R F ∧ cochD b - modelMap R a ∈ famVan R G :=
    ⟨mem_famVan.mpr fun σ hσ => mem_famVan.mp hb σ (Or.inl hσ),
      mem_famVan.mpr fun σ hσ => mem_famVan.mp hb σ (Or.inr hσ)⟩
  have hI := modelIdeal_inter (R := R) F G
  have hV : famVan R (F ∩ G) ≤ famVan R F ⊔ famVan R G := by
    refine cochVan_le_sup fun σ τ => ⟨⟨σ.1 ∩ τ.1, ?_⟩, (openPart_inter σ.1 τ.1).subset⟩
    exact ⟨hF inter_subset_left σ.2, hG inter_subset_right τ.2⟩
  have hI₁ : modelIdeal R F ≤ modelIdeal R (F ∩ G) := fun x hx α ρ hρ => hx α ρ hρ.1
  have hI₂ : modelIdeal R G ≤ modelIdeal R (F ∩ G) := fun x hx α ρ hρ => hx α ρ hρ.2
  have hV₁ : famVan R F ≤ famVan R (F ∩ G) := fun x hx =>
    mem_famVan.mpr fun σ hσ => mem_famVan.mp hx σ hσ.1
  have hV₂ : famVan R G ≤ famVan R (F ∩ G) := fun x hx =>
    mem_famVan.mpr fun σ hσ => mem_famVan.mp hx σ hσ.2
  obtain ⟨a₁, b₁, e₁, f₁⟩ := h₁ a b ha.1 hb'.1
  obtain ⟨a₂, b₂, e₂, f₂⟩ := h₂ a b ha.2 hb'.2
  obtain ⟨a₄, b₄, e₄, f₄⟩ := h₃ (a₁ - a₂) (b₂ - b₁)
    (by
      have := Submodule.sub_mem _ (hI₁ e₁) (hI₂ e₂)
      rw [map_sub]
      convert this using 1
      abel)
    (by
      have := Submodule.sub_mem _ (hV₁ f₁) (hV₂ f₂)
      rw [map_sub, map_sub]
      convert this using 1
      abel)
  obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.mp (hI e₄)
  obtain ⟨p', hp', q', hq', hpq'⟩ := Submodule.mem_sup.mp (hV f₄)
  have ea : a₁ + p = a₂ + modelD a₄ - q := by
    rw [← sub_eq_zero]
    have : a₁ + p - (a₂ + modelD a₄ - q) = (p + q) - (modelD a₄ - (a₁ - a₂)) := by abel
    rw [this, hpq, sub_self]
  have eb : b₁ + p' = b₂ - modelMap R a₄ - cochD b₄ - q' := by
    rw [← sub_eq_zero]
    have : b₁ + p' - (b₂ - modelMap R a₄ - cochD b₄ - q') =
        (p' + q') - (b₂ - b₁ - modelMap R a₄ - cochD b₄) := by abel
    rw [this, hpq', sub_self]
  refine ⟨a₁ + p, b₁ + p', ?_, ?_⟩
  · rw [modelIdeal_union, Submodule.mem_inf]
    constructor
    · have := Submodule.add_mem _ e₁ (modelD_mem_modelIdeal hF hp)
      rw [map_add]
      convert this using 1
      abel
    · have := Submodule.sub_mem _ e₂ (modelD_mem_modelIdeal hG hq)
      rw [ea, map_sub, map_add, modelD_modelD, add_zero]
      convert this using 1
      abel
  · refine mem_famVan.mpr fun σ hσ => ?_
    rcases hσ with hσ | hσ
    · refine mem_famVan.mp ?_ σ hσ
      have := Submodule.sub_mem _ (Submodule.sub_mem _ f₁ (modelMap_mem_famVan hF hp))
        (cochD_mem_famVan hp')
      rw [map_add, map_add]
      convert this using 1
      abel
    · refine mem_famVan.mp ?_ σ hσ
      have := Submodule.add_mem _ (Submodule.add_mem _ f₂ (modelMap_mem_famVan hG hq))
        (cochD_mem_famVan hq')
      rw [ea, eb, map_sub, map_add, map_sub, map_sub, map_sub, cochD_cochD, cochD_modelMap]
      convert this using 1
      abel

/-! ### The subsets of one set -/

omit [Fintype ι] [LinearOrder ι] in
theorem mem_famVan_subsets {σ : Finset ι} {a : CochRing R (Affine ι)} :
    a ∈ famVan R {ρ | ρ ⊆ σ} ↔ openRes R σ a = 0 := by
  rw [mem_famVan]
  refine ⟨fun h => h σ (Finset.Subset.refl σ), fun h τ hτ => ?_⟩
  have e : subIncl (X := Affine ι) (openPart τ) = openPartIncl hτ ≫
      subIncl (X := Affine ι) (openPart σ) := rfl
  rw [openRes, e, cochMap_comp]
  exact (congrArg _ h).trans (map_zero _)

omit [Fintype ι] in
/-- The combination of the products of the `u i` for `i ∉ σ` with the coefficients `r`. -/
def modelConst (σ : Finset ι) (r : Finset ι → R) : KoszulModel ι R := fun α ρ =>
  if Disjoint α σ ∧ ρ = ∅ then r α else 0

theorem modelMap_modelConst (σ : Finset ι) (r : Finset ι → R) :
    modelMap R (modelConst σ r) = ∑ α ∈ σᶜ.powerset, r α • sortedWord R α ∅ := by
  rw [modelMap_apply]
  have h (J : Finset ι) : ∑ ρ ∈ J.powerset, strand (modelConst σ r) J ρ • sortedWord R J ρ =
      if J ∈ σᶜ.powerset then r J • sortedWord R J ∅ else 0 := by
    rw [sum_eq_single ∅]
    · rw [strand, sdiff_empty]
      have hJ : J ∈ σᶜ.powerset ↔ Disjoint J σ := by
        rw [mem_powerset, subset_compl_iff_disjoint_right]
      by_cases h : Disjoint J σ
      · rw [ite_eq_left (hJ.mpr h)]
        exact congrArg (· • _) (ite_eq_left ⟨h, rfl⟩)
      · rw [ite_eq_right (mt hJ.mp h)]
        exact (congrArg (· • _) (ite_eq_right fun h' => h h'.1)).trans (zero_smul _ _)
    · intro ρ _ hρ
      exact (congrArg (· • _) (ite_eq_right fun h' => hρ h'.2)).trans (zero_smul _ _)
    · exact fun h => absurd (empty_mem_powerset J) h
  rw [sum_congr rfl fun J _ => h J, sum_ite_mem, univ_inter]

theorem modelD_modelConst_mem (σ : Finset ι) (r : Finset ι → R) :
    modelD (modelConst σ r) ∈ modelIdeal R {ρ | ρ ⊆ σ} := by
  intro α ρ hρ hd
  rw [modelD_apply _ hd]
  refine Finset.sum_eq_zero fun i hi => ?_
  have : modelConst σ r (insert i α) (ρ.erase i) = 0 := ite_eq_right fun h =>
    Finset.disjoint_left.mp h.1 (mem_insert_self i α) (hρ hi)
  rw [this, mul_zero]

/-- The class of the restriction of a combination of words. -/
theorem cohClass_openRes_modelConst (σ : Finset ι) (r : Finset ι → R) :
    cochD (openRes R σ (modelMap R (modelConst σ r))) = 0 ∧
      cohClass (openRes R σ (modelMap R (modelConst σ r))) =
        ∑ α ∈ σᶜ.powerset, r α • wordClass R σ α := by
  have hd {α : Finset ι} (hα : α ∈ σᶜ.powerset) : Disjoint α σ := by
    rwa [mem_powerset, subset_compl_iff_disjoint_right] at hα
  rw [modelMap_modelConst, map_sum]
  let z : σᶜ.powerset → LinearMap.ker (cochD (R := R) (X := TopCat.of (openPart σ))) := fun α =>
    r α.1 • ⟨openRes R σ (sortedWord R α.1 ∅), cochD_openRes_sortedWord R (hd α.2)⟩
  have hz : ∑ α ∈ σᶜ.powerset, openRes R σ (r α • sortedWord R α ∅) = (∑ α, z α).1 := by
    rw [AddSubmonoidClass.coe_finsetSum, ← sum_coe_sort σᶜ.powerset]
    exact sum_congr rfl fun α _ => map_smul _ _ _
  rw [hz]
  refine ⟨(∑ α, z α).2, ?_⟩
  rw [← cohClassHom_apply, map_sum, ← sum_coe_sort σᶜ.powerset]
  exact sum_congr rfl fun α _ => map_smul _ _ _

/-- **The comparison for the subsets of one set.** -/
theorem isQuasiIsoFor_subsets (σ : Finset ι) : IsQuasiIsoFor R {ρ | ρ ⊆ σ} := by
  have hlow : IsLowerSet {ρ : Finset ι | ρ ⊆ σ} := fun ρ ρ' h h' => h.trans h'
  obtain ⟨hB₁, hB₂⟩ := basis_wordClass R σ
  intro a b ha hb
  obtain ⟨y, hy⟩ := exists_modelD_sub_mem σ ha
  have hpart : modelPart σ a = modelConst σ fun α => a α ∅ := rfl
  have hb₁ := mem_famVan_subsets.mp hb
  have hy₁ := mem_famVan_subsets.mp (modelMap_mem_famVan hlow hy)
  rw [map_sub, sub_eq_zero, cochMap_cochD] at hb₁
  rw [map_sub, map_sub, map_sub, map_sub, ← cochD_modelMap, cochMap_cochD, hpart] at hy₁
  -- the part with the letters `u i`, `i ∉ σ`, is a coboundary, hence zero
  obtain ⟨hc, hc'⟩ := cohClass_openRes_modelConst σ fun α => a α ∅
  have hzero : modelPart σ a = 0 := by
    have h₁ : cohClass (openRes R σ (modelMap R (modelConst σ fun α => a α ∅))) = 0 := by
      refine (cohClass_eq_zero_iff hc).mpr
        ⟨openRes R σ b - openRes R σ (modelMap R y), ?_⟩
      rw [map_sub, hb₁, ← sub_eq_zero, ← hy₁]
      abel
    rw [hc'] at h₁
    refine KoszulModel.ext fun α ρ => ?_
    change (if Disjoint α σ ∧ ρ = ∅ then a α ∅ else 0) = 0
    split_ifs with h
    · exact hB₂ _ h₁ α (by rw [mem_powerset, subset_compl_iff_disjoint_right]; exact h.1)
    · rfl
  rw [hzero, sub_zero] at hy
  rw [← hpart, hzero, map_zero, map_zero, sub_zero, sub_eq_zero] at hy₁
  -- the class of `b - y`
  have hd : cochD (openRes R σ (b - modelMap R y)) = 0 := by
    rw [map_sub, map_sub, hb₁, hy₁, sub_self]
  obtain ⟨r, hr⟩ := hB₁ (cohClass (openRes R σ (b - modelMap R y)))
  obtain ⟨hr₁, hr₂⟩ := cohClass_openRes_modelConst σ r
  have h₀ : cohClass (openRes R σ (b - modelMap R y) -
      openRes R σ (modelMap R (modelConst σ r))) = 0 := by
    rw [cohClass_sub hd hr₁, hr₂, hr, sub_self]
  obtain ⟨e, he⟩ := (cohClass_eq_zero_iff (by rw [map_sub, hd, hr₁, sub_zero])).mp h₀
  obtain ⟨e', rfl⟩ := cochMap_subtypeVal_surjective (X := Affine ι) (openPart σ) e
  refine ⟨y + modelConst σ r, e', ?_, ?_⟩
  · have := Submodule.sub_mem _ (modelD_modelConst_mem σ r) hy
    rw [map_add]
    convert this using 1
    abel
  · refine mem_famVan_subsets.mpr ?_
    rw [map_sub, cochMap_cochD, he, map_add, ← map_sub, ← sub_sub, map_sub (openRes R σ) (b - _),
      sub_self]

/-! ### All families -/

/-- **The comparison map is a quasi-isomorphism** for each family of sets that is closed under
subsets, over every commutative ring. -/
theorem isQuasiIsoFor {F : Set (Finset ι)} (hF : IsLowerSet F) : IsQuasiIsoFor R F := by
  induction h : F.ncard using Nat.strong_induction_on generalizing F with
  | _ n ih =>
    rcases F.eq_empty_or_nonempty with rfl | hne
    · exact fun a b _ _ => ⟨0, 0, fun _ _ h => absurd h (Set.notMem_empty _),
        mem_famVan.mpr fun _ h => absurd h (Set.notMem_empty _)⟩
    · obtain ⟨σ, hσ, hmax⟩ := F.toFinite.exists_maximal hne
      have hF' : IsLowerSet (F \ {σ}) := fun ρ ρ' h h' =>
        ⟨hF h h'.1, fun e => h'.2 (le_antisymm (hmax h'.1 (e ▸ h)) (e ▸ h))⟩
      have hG : IsLowerSet {ρ : Finset ι | ρ ⊆ σ} := fun ρ ρ' h h' => h.trans h'
      have e : F = F \ {σ} ∪ {ρ | ρ ⊆ σ} := by
        ext ρ
        refine ⟨fun h => ?_, fun h => h.elim (fun h => h.1) fun h => hF h hσ⟩
        by_cases hρ : ρ = σ
        · exact Or.inr hρ.le
        · exact Or.inl ⟨h, hρ⟩
      have hlt : (F \ {σ}).ncard < n := h ▸ Set.ncard_sdiff_singleton_lt_of_mem hσ F.toFinite
      rw [e]
      refine IsQuasiIsoFor.union hF' hG (ih _ hlt hF' rfl) (isQuasiIsoFor_subsets σ)
        (ih _ (lt_of_le_of_lt (Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)) hlt)
          (hF'.inter hG) rfl)

end TopComb.MomentAngleTor
