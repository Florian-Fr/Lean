module

public import MetricReconstruction.PersistenceBarcode
public import MetricReconstruction.PersistenceMatching

/-!
# Multiplicity inequalities for induced persistence matchings

At a fixed intermediate scale, intersect the image from the birth cutoff
with the kernel of the map to the death cutoff. A pointwise injective
persistence morphism respects these subspaces. When a shifted structure map
of the target factors through the source, the comparison also goes in the
reverse direction with the birth cutoff shifted.
-/

public section

noncomputable section

open CategoryTheory
open scoped NNReal ENNReal

universe u

namespace MetricReconstruction

section Dying

variable {P : Type*} [Preorder P] {k : Type*} [Field k]

/-- Classes born by `a` that survive to `t` and die by `d`. -/
def persistenceDyingSubmodule (M : P ⥤ ModuleCat k) {a t d : P}
    (hat : a ≤ t) (htd : t ≤ d) : Submodule k (M.obj t) :=
  LinearMap.range (M.map (homOfLE hat)).hom ⊓ LinearMap.ker (M.map (homOfLE htd)).hom

private theorem persistence_naturality_apply {M N : P ⥤ ModuleCat k}
    (f : M ⟶ N) {a b : P} (hab : a ≤ b) (x : M.obj a) :
    (f.app b).hom ((M.map (homOfLE hab)).hom x) =
      (N.map (homOfLE hab)).hom ((f.app a).hom x) := by
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (f.naturality (homOfLE hab))) x

private theorem persistence_map_comp_apply (M : P ⥤ ModuleCat k)
    {a b c : P} (hab : a ≤ b) (hbc : b ≤ c) (x : M.obj a) :
    (M.map (homOfLE hbc)).hom ((M.map (homOfLE hab)).hom x) =
      (M.map (homOfLE (hab.trans hbc))).hom x := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← M.map_comp]
  rfl

/-- The dimension of classes dying between two cutoffs is the difference of the
corresponding persistence ranks. -/
theorem finrank_persistenceDyingSubmodule (M : P ⥤ ModuleCat k)
    {a t d : P} [Module.Finite k (M.obj t)] (hat : a ≤ t) (htd : t ≤ d) :
    Module.finrank k (persistenceDyingSubmodule M hat htd) =
      persistenceRank M hat - persistenceRank M (hat.trans htd) := by
  let A := LinearMap.range (M.map (homOfLE hat)).hom
  let f := (M.map (homOfLE htd)).hom
  let g := f.comp A.subtype
  let E := persistenceDyingSubmodule M hat htd
  let e : LinearMap.ker g ≃ₗ[k] E :=
    { toFun := fun x => ⟨x.1, x.1.2, x.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hrange : Module.finrank k (LinearMap.range g) =
      persistenceRank M (hat.trans htd) := by
    rw [persistenceRank, ← homOfLE_comp hat htd, Functor.map_comp, ModuleCat.hom_comp,
      LinearMap.range_comp, A.range_subtype, LinearMap.range_comp]
  have hn := g.finrank_range_add_finrank_ker
  rw [hrange, e.finrank_eq] at hn
  change _ + _ = persistenceRank M hat at hn
  change Module.finrank k E = _
  omega

/-- A monomorphism preserves the subspace with prescribed birth and death cutoffs. -/
theorem finrank_persistenceDyingSubmodule_le_of_injective {M N : P ⥤ ModuleCat k}
    (f : M ⟶ N) {a t d : P} [Module.Finite k (N.obj t)]
    (hat : a ≤ t) (htd : t ≤ d) (hf : Function.Injective (f.app t).hom) :
    Module.finrank k (persistenceDyingSubmodule M hat htd) ≤
      Module.finrank k (persistenceDyingSubmodule N hat htd) := by
  let S := persistenceDyingSubmodule M hat htd
  let T := persistenceDyingSubmodule N hat htd
  have hmap (x : M.obj t) (hx : x ∈ S) : (f.app t).hom x ∈ T := by
    have hx' : x ∈ LinearMap.range (M.map (homOfLE hat)).hom ∧
        (M.map (homOfLE htd)).hom x = 0 := hx
    change (f.app t).hom x ∈ LinearMap.range (N.map (homOfLE hat)).hom ∧
      (N.map (homOfLE htd)).hom ((f.app t).hom x) = 0
    constructor
    · obtain ⟨y, rfl⟩ := hx'.1
      exact ⟨(f.app a).hom y, (persistence_naturality_apply f hat y).symm⟩
    · rw [← persistence_naturality_apply f htd, hx'.2, map_zero]
  let g : S →ₗ[k] T := ((f.app t).hom.comp S.subtype).codRestrict T fun x => hmap x x.property
  apply LinearMap.finrank_le_finrank_of_injective (f := g)
  intro x y hxy
  exact Subtype.ext (hf (congrArg (fun z : T => (z : N.obj t)) hxy))

/-- If transport from `a` to `b` in the target lies in the image of a monomorphism,
a target class born by `a` and dying by `d` lifts to a source class born by `b`
and dying by `d`. -/
theorem finrank_persistenceDyingSubmodule_le_of_shifted_surj {M N : P ⥤ ModuleCat k}
    (f : M ⟶ N) {a b t d : P} [Module.Finite k (M.obj t)] [Module.Finite k (N.obj t)]
    (hab : a ≤ b) (hbt : b ≤ t) (htd : t ≤ d)
    (hf : Function.Injective (f.app d).hom)
    (hlift : ∀ y : N.obj a, ∃ z : M.obj b,
      (f.app b).hom z = (N.map (homOfLE hab)).hom y) :
    Module.finrank k (persistenceDyingSubmodule N (hab.trans hbt) htd) ≤
      Module.finrank k (persistenceDyingSubmodule M hbt htd) := by
  let S := persistenceDyingSubmodule M hbt htd
  let T := persistenceDyingSubmodule N (hab.trans hbt) htd
  have hT : T ≤ S.map (f.app t).hom := by
    intro x hx
    have hx' : x ∈ LinearMap.range (N.map (homOfLE (hab.trans hbt))).hom ∧
        (N.map (homOfLE htd)).hom x = 0 := hx
    obtain ⟨y, hy⟩ := hx'.1
    obtain ⟨z, hz⟩ := hlift y
    let w := (M.map (homOfLE hbt)).hom z
    have hw : (f.app t).hom w = x := by
      rw [show w = (M.map (homOfLE hbt)).hom z from rfl, persistence_naturality_apply f hbt,
        hz, persistence_map_comp_apply N hab hbt, hy]
    refine ⟨w, ⟨⟨z, rfl⟩, ?_⟩, hw⟩
    change (M.map (homOfLE htd)).hom w = 0
    apply hf
    rw [persistence_naturality_apply f htd, hw, hx'.2, map_zero]
  exact (Submodule.finrank_mono hT).trans (Submodule.finrank_map_le _ _)

end Dying

section Barcode

variable {k ι : Type*} [Field k] [Fintype ι]

/-- Just before a finite death, the dimension of the dying subspace counts all bars
with that death born by the prescribed cutoff. -/
theorem finrank_persistenceDyingSubmodule_barModule
    (bars : ι → PersistenceBar) {a t d : ℝ≥0} (hat : a ≤ t) (htd : t < d)
    (hdeath : ∀ i, (t : ℝ≥0∞) < (bars i).death → (bars i).death ≤ d →
      (bars i).death = d) :
    Module.finrank k (persistenceDyingSubmodule (barModule k bars) hat htd.le) =
      persistencePrefixCount (fun i => (bars i).birth)
        (persistenceDeathFiber (fun i => (bars i).death) (d : ℝ≥0∞)) a := by
  classical
  let survivors (r : ℝ≥0) : Finset ι :=
    Finset.univ.filter fun i => (bars i).birth ≤ a ∧ (r : ℝ≥0∞) < (bars i).death
  have hmem {r : ℝ≥0} {i : ι} : i ∈ survivors r ↔
      (bars i).birth ≤ a ∧ (r : ℝ≥0∞) < (bars i).death := by simp [survivors]
  have hrank (r : ℝ≥0) (h : a ≤ r) :
      persistenceRank (barModule k bars) h = (survivors r).card := by
    rw [persistenceRank_barModule k bars h]
    let e : {i : ι // (bars i).birth ≤ a ∧ (r : ℝ≥0∞) < (bars i).death} ≃ survivors r :=
      Equiv.subtypeEquivRight fun _ => hmem.symm
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hsub : survivors d ⊆ survivors t := by
    intro i hi
    rcases hmem.mp hi with ⟨hb, hd⟩
    exact hmem.mpr ⟨hb, (ENNReal.coe_le_coe.mpr htd.le).trans_lt hd⟩
  rw [finrank_persistenceDyingSubmodule, hrank t hat, hrank d (hat.trans htd.le),
    ← Finset.card_sdiff_of_subset hsub]
  unfold persistencePrefixCount
  congr 1
  ext i
  simp only [Finset.mem_sdiff, hmem, Finset.mem_filter, mem_persistenceDeathFiber]
  constructor
  · rintro ⟨⟨hb, hbefore⟩, hnot⟩
    exact ⟨hdeath i hbefore (le_of_not_gt fun h => hnot ⟨hb, h⟩), hb⟩
  · rintro ⟨hd, hb⟩
    exact ⟨⟨hb, hd.symm ▸ ENNReal.coe_lt_coe.mpr htd⟩,
      fun h => (hd ▸ h.2).false⟩

end Barcode

section FiniteBarcodeMatching

variable {k : Type*} {A B : Type u} [Field k] [Fintype A] [Fintype B]

private noncomputable def barEndpointScales {T : Type*} [Fintype T]
    (bars : T → PersistenceBar) : Finset ℝ≥0 :=
  Finset.univ.image (fun i => (bars i).birth) ∪
    Finset.univ.image (fun i => (bars i).death.toNNReal)

private theorem birth_mem_barEndpointScales {T : Type*} [Fintype T]
    (bars : T → PersistenceBar) (i : T) : (bars i).birth ∈ barEndpointScales bars :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

private theorem death_mem_barEndpointScales {T : Type*} [Fintype T]
    (bars : T → PersistenceBar) (i : T) : (bars i).death.toNNReal ∈ barEndpointScales bars :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

private theorem exists_scale_before (D : Finset ℝ≥0) {b d : ℝ≥0} (hbd : b < d) :
    ∃ t, b ≤ t ∧ t < d ∧ ∀ x ∈ D, x < d → x ≤ t := by
  classical
  let S := insert b (D.filter (· < d))
  obtain ⟨t, ht, hmax⟩ := S.exists_max_image id (Finset.insert_nonempty _ _)
  refine ⟨t, hmax b (Finset.mem_insert_self _ _), ?_, fun x hx hxd => ?_⟩
  · rcases Finset.mem_insert.mp ht with rfl | h
    · exact hbd
    · exact (Finset.mem_filter.mp h).2
  · exact hmax x (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hx, hxd⟩))

private theorem barcode_no_death_between {T : Type*} [Fintype T]
    (bars : T → PersistenceBar) {t d : ℝ≥0}
    (hmax : ∀ x ∈ barEndpointScales bars, x < d → x ≤ t) (i : T)
    (hbefore : (t : ℝ≥0∞) < (bars i).death) (hafter : (bars i).death ≤ d) :
    (bars i).death = d := by
  by_contra hne
  have hlt := lt_of_le_of_ne hafter hne
  have hn : (bars i).death ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hafter
  have hto : (bars i).death.toNNReal < d := ENNReal.coe_lt_coe.mp (by
    rw [ENNReal.coe_toNNReal hn]
    exact hlt)
  have hle := hmax _ (death_mem_barEndpointScales bars i) hto
  apply hbefore.not_ge
  rw [← ENNReal.coe_toNNReal hn]
  exact ENNReal.coe_le_coe.mpr hle

private theorem empty_barcode_prefix {T : Type*} [Fintype T]
    (bars : T → PersistenceBar) (d : ℝ≥0∞) (a : ℝ≥0)
    (h : ∀ i, (bars i).death ≠ d) :
    persistencePrefixCount (fun i => (bars i).birth)
      (persistenceDeathFiber (fun i => (bars i).death) d) a = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  exact fun i hi _ => h i
    ((mem_persistenceDeathFiber (fun j : T => (bars j).death) d i).mp hi)

private theorem min_barcode_prefix {T : Type*} [Fintype T] (bars : T → PersistenceBar)
    (d : ℝ≥0) (a t : ℝ≥0)
    (hmax : ∀ x ∈ barEndpointScales bars, x < d → x ≤ t) :
    persistencePrefixCount (fun i => (bars i).birth)
      (persistenceDeathFiber (fun i => (bars i).death) (d : ℝ≥0∞)) (min a t) =
      persistencePrefixCount (fun i => (bars i).birth)
        (persistenceDeathFiber (fun i => (bars i).death) (d : ℝ≥0∞)) a := by
  unfold persistencePrefixCount
  congr 1
  ext i
  simp only [Finset.mem_filter, mem_persistenceDeathFiber, le_min_iff]
  constructor
  · rintro ⟨h, ha, -⟩
    exact ⟨h, ha⟩
  · rintro ⟨h, ha⟩
    have hb : (bars i).birth < d := ENNReal.coe_lt_coe.mp (h ▸ (bars i).birth_lt_death)
    exact ⟨h, ha, hmax _ (birth_mem_barEndpointScales bars i) hb⟩

/-- A pointwise injective map of finite interval sums gives an embedding of labels preserving
death. If every target vector becomes an image after a shift of `ε`, the matched births differ
by at most `ε`, and each unmatched target bar has length at most `ε`. This version takes
all bars to have finite death. -/
theorem exists_inducedMatching_of_injective_barModule
    (barsA : A → PersistenceBar) (barsB : B → PersistenceBar)
    (f : barModule k barsA ⟶ barModule k barsB)
    (hf : ∀ r, Function.Injective (f.app r).hom)
    (hAfinite : ∀ i, (barsA i).death ≠ ⊤) (hBfinite : ∀ j, (barsB j).death ≠ ⊤)
    (ε : ℝ≥0)
    (hlift : ∀ r (y : (barModule k barsB).obj r),
      ∃ z : (barModule k barsA).obj (r + ε),
        (f.app (r + ε)).hom z = (barTransition k barsB r (r + ε)) y) :
    ∃ e : A ↪ B,
      (∀ i, (barsB (e i)).death = (barsA i).death ∧
        (barsB (e i)).birth ≤ (barsA i).birth ∧
        (barsA i).birth ≤ (barsB (e i)).birth + ε) ∧
      (∀ j, j ∉ Set.range e → (barsB j).death ≤ ((barsB j).birth + ε : ℝ≥0)) := by
  let D := barEndpointScales barsA ∪ barEndpointScales barsB
  let pA (d : ℝ≥0∞) := persistencePrefixCount (fun i => (barsA i).birth)
    (persistenceDeathFiber (fun i => (barsA i).death) d)
  let pB (d : ℝ≥0∞) := persistencePrefixCount (fun i => (barsB i).birth)
    (persistenceDeathFiber (fun i => (barsB i).death) d)
  have hforw_coe (d a : ℝ≥0) : pA d a ≤ pB d a := by
    by_cases hd : d = 0
    · have h₀ : ∀ i, (barsA i).death ≠ (d : ℝ≥0∞) := by
        intro i hi
        have hb := (barsA i).birth_lt_death
        rw [hi, hd, ENNReal.coe_zero] at hb
        exact not_lt_zero hb
      have hz : pA d a = 0 := empty_barcode_prefix barsA d a h₀
      rw [hz]
      exact Nat.zero_le _
    have hd' : 0 < d := pos_iff_ne_zero.mpr hd
    obtain ⟨t, -, ht, hmax⟩ := exists_scale_before D hd'
    have hA x hx hxd := hmax x (Finset.mem_union_left _ hx) hxd
    have hB x hx hxd := hmax x (Finset.mem_union_right _ hx) hxd
    let c := min a t
    have hct : c ≤ t := min_le_right _ _
    have hmono := finrank_persistenceDyingSubmodule_le_of_injective f hct ht.le (hf t)
    rw [finrank_persistenceDyingSubmodule_barModule barsA hct ht
      (barcode_no_death_between barsA hA),
      finrank_persistenceDyingSubmodule_barModule barsB hct ht
        (barcode_no_death_between barsB hB)] at hmono
    change pA d (min a t) ≤ pB d (min a t) at hmono
    rw [show pA d (min a t) = pA d a from min_barcode_prefix barsA d a t hA,
      show pB d (min a t) = pB d a from min_barcode_prefix barsB d a t hB] at hmono
    exact hmono
  have hback_coe (d a : ℝ≥0) (ha : a + ε < d) : pB d a ≤ pA d (a + ε) := by
    obtain ⟨t, hat, ht, hmax⟩ := exists_scale_before D ha
    have hA x hx hxd := hmax x (Finset.mem_union_left _ hx) hxd
    have hB x hx hxd := hmax x (Finset.mem_union_right _ hx) hxd
    have haa : a ≤ a + ε := le_add_of_nonneg_right zero_le
    have hmono := finrank_persistenceDyingSubmodule_le_of_shifted_surj f haa hat ht.le (hf d)
      (hlift a)
    rw [finrank_persistenceDyingSubmodule_barModule barsA hat ht
          (barcode_no_death_between barsA hA),
        finrank_persistenceDyingSubmodule_barModule barsB (haa.trans hat) ht
          (barcode_no_death_between barsB hB)] at hmono
    exact hmono
  have hforward (d : ℝ≥0∞) (a : ℝ≥0) : pA d a ≤ pB d a := by
    by_cases hd : d = ⊤
    · subst d
      have hz : pA ⊤ a = 0 := empty_barcode_prefix barsA ⊤ a hAfinite
      rw [hz]
      exact Nat.zero_le _
    · simpa only [ENNReal.coe_toNNReal hd] using hforw_coe d.toNNReal a
  have hback (d : ℝ≥0∞) (a : ℝ≥0) (ha : ((a + ε : ℝ≥0) : ℝ≥0∞) < d) :
      pB d a ≤ pA d (a + ε) := by
    by_cases hd : d = ⊤
    · subst d
      have hz : pB ⊤ a = 0 := empty_barcode_prefix barsB ⊤ a hBfinite
      rw [hz]
      exact Nat.zero_le _
    · have hlt : a + ε < d.toNNReal := ENNReal.coe_lt_coe.mp (by
        simpa only [ENNReal.coe_toNNReal hd] using ha)
      simpa only [ENNReal.coe_toNNReal hd] using hback_coe d.toNNReal a hlt
  obtain ⟨e, he, hunmatched⟩ := exists_deathPreservingEmbedding_of_persistencePrefixCounts
    (fun i => (barsA i).birth) (fun j => (barsB j).birth)
    (fun i => (barsA i).death) (fun j => (barsB j).death)
    (fun d => {a : ℝ≥0 | ((a + ε : ℝ≥0) : ℝ≥0∞) < d}) (fun a => a + ε)
    (fun a b h => add_le_add_left h _) hforward hback (by
      intro i j h hn
      have hb := (barsA i).birth_lt_death
      rw [h] at hb
      exact (ENNReal.coe_lt_coe.mp (hb.trans_le (le_of_not_gt hn))).le)
  exact ⟨e, he, fun j hj => le_of_not_gt (hunmatched j hj)⟩

end FiniteBarcodeMatching

end MetricReconstruction
