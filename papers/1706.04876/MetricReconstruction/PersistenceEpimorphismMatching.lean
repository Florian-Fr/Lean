module

public import MetricReconstruction.PersistenceInterleavingMatching
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Birth quotients for epimorphisms of persistence modules

The rank difference that counts classes of a given birth is the dimension
of a quotient of two image subspaces. An epimorphism acts surjectively on
this quotient. If its kernel dies after a shift, a comparison in the other
direction holds with the observation time shifted.
-/

public section

noncomputable section

open CategoryTheory
open scoped NNReal ENNReal

universe u

namespace MetricReconstruction

section Quotient

variable {P : Type*} [Preorder P] {k : Type*} [Field k]

/-- The image at time `t` of the classes at `a`. -/
abbrev persistenceImageFrom (M : P ⥤ ModuleCat k) {a t : P} (h : a ≤ t) :
    Submodule k (M.obj t) :=
  LinearMap.range (M.map (homOfLE h)).hom

/-- The earlier image, with the zero subspace used for an absent earlier cutoff. -/
@[expose] def persistencePreviousImage (M : P ⥤ ModuleCat k) (b : Option P) (t : P)
    (h : ∀ r, b = some r → r ≤ t) : Submodule k (M.obj t) :=
  match b with
  | none => ⊥
  | some r => persistenceImageFrom M (h r rfl)

private theorem persistencePreviousImage_le_persistenceImageFrom (M : P ⥤ ModuleCat k)
    (b : Option P) {a t : P} (hb : ∀ r, b = some r → r ≤ a) (hat : a ≤ t) :
    persistencePreviousImage M b t (fun r h => (hb r h).trans hat) ≤ persistenceImageFrom M hat := by
  cases b with
  | none => exact bot_le
  | some r =>
    change LinearMap.range (M.map (homOfLE ((hb r rfl).trans hat))).hom ≤ _
    rw [← homOfLE_comp (hb r rfl) hat, Functor.map_comp, ModuleCat.hom_comp]
    exact LinearMap.range_comp_le_range _ _

/-- The quotient of classes born by `a` and alive at `t` by those born by `b`.
When `b = none`, the older subspace is zero. -/
abbrev PersistenceBirthQuotient (M : P ⥤ ModuleCat k) (b : Option P)
    {a t : P} (hb : ∀ r, b = some r → r ≤ a) (hat : a ≤ t) : Type _ :=
  persistenceImageFrom M hat ⧸
    (persistencePreviousImage M b t (fun r h => (hb r h).trans hat)).comap (persistenceImageFrom M hat).subtype

/-- A rank at an optional earlier scale, or zero when that scale is absent. -/
def previousPersistenceRank (M : P ⥤ ModuleCat k) (b : Option P)
    (t : P) (h : ∀ r, b = some r → r ≤ t) : ℕ :=
  match b with
  | none => 0
  | some r => persistenceRank M (h r rfl)

theorem finrank_persistenceBirthQuotient (M : P ⥤ ModuleCat k)
    (b : Option P) {a t : P} [Module.Finite k (M.obj t)]
    (hb : ∀ r, b = some r → r ≤ a) (hat : a ≤ t) :
    Module.finrank k (PersistenceBirthQuotient M b hb hat) =
      persistenceRank M hat - previousPersistenceRank M b t
        (fun r h => (hb r h).trans hat) := by
  let I := persistenceImageFrom M hat
  let S := persistencePreviousImage M b t (fun r h => (hb r h).trans hat)
  have hS : S ≤ I := persistencePreviousImage_le_persistenceImageFrom M b hb hat
  have hOld : Module.finrank k S = previousPersistenceRank M b t
      (fun r h => (hb r h).trans hat) := by
    cases b with
    | none => exact finrank_bot _ _
    | some r => rfl
  have hr := (S.comap I.subtype).finrank_quotient_add_finrank
  rw [(Submodule.comapSubtypeEquivOfLe hS).finrank_eq, hOld] at hr
  change Module.finrank k (PersistenceBirthQuotient M b hb hat) + _ =
    persistenceRank M hat at hr
  omega

private theorem map_structure_persistenceImageFrom (M : P ⥤ ModuleCat k) {a t u : P}
    (hat : a ≤ t) (htu : t ≤ u) :
    (persistenceImageFrom M hat).map (M.map (homOfLE htu)).hom = persistenceImageFrom M (hat.trans htu) := by
  change _ = LinearMap.range (M.map (homOfLE (hat.trans htu))).hom
  rw [← homOfLE_comp hat htu, Functor.map_comp, ModuleCat.hom_comp, LinearMap.range_comp]

private theorem map_app_persistenceImageFrom {M N : P ⥤ ModuleCat k}
    (f : M ⟶ N) (hf : ∀ r, Function.Surjective (f.app r).hom)
    {a t : P} (hat : a ≤ t) :
    (persistenceImageFrom M hat).map (f.app t).hom = persistenceImageFrom N hat := by
  rw [← LinearMap.range_comp]
  have hn :
      (f.app t).hom.comp (M.map (homOfLE hat)).hom =
        (N.map (homOfLE hat)).hom.comp (f.app a).hom := by
    simpa only [ModuleCat.hom_comp] using congrArg ModuleCat.Hom.hom
      (f.naturality (homOfLE hat))
  rw [hn, LinearMap.range_comp, LinearMap.range_eq_top.mpr (hf a), Submodule.map_top]

private theorem map_structure_persistencePreviousImage (M : P ⥤ ModuleCat k) (b : Option P)
    {t u : P} (hbt : ∀ r, b = some r → r ≤ t) (htu : t ≤ u) :
    (persistencePreviousImage M b t hbt).map (M.map (homOfLE htu)).hom =
      persistencePreviousImage M b u (fun r h => (hbt r h).trans htu) := by
  cases b with
  | none => exact Submodule.map_bot _
  | some r => exact map_structure_persistenceImageFrom M (hbt r rfl) htu

private theorem map_app_persistencePreviousImage {M N : P ⥤ ModuleCat k}
    (f : M ⟶ N) (hf : ∀ r, Function.Surjective (f.app r).hom)
    (b : Option P) {t : P} (hbt : ∀ r, b = some r → r ≤ t) :
    (persistencePreviousImage M b t hbt).map (f.app t).hom = persistencePreviousImage N b t hbt := by
  cases b with
  | none => exact Submodule.map_bot _
  | some r => exact map_app_persistenceImageFrom f hf (hbt r rfl)

private def ontoSubmodule {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {A : Submodule k V} {B : Submodule k W}
    (f : V →ₗ[k] W) (hf : A.map f = B) : A →ₗ[k] B :=
  (f.comp A.subtype).codRestrict B fun x => hf ▸ Submodule.mem_map_of_mem x.property

private theorem ontoSubmodule_surjective {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {A : Submodule k V} {B : Submodule k W}
    (f : V →ₗ[k] W) (hf : A.map f = B) : Function.Surjective (ontoSubmodule f hf) := by
  intro b
  have hb : (b : W) ∈ A.map f := hf.symm ▸ b.property
  obtain ⟨a, ha, hab⟩ := hb
  exact ⟨⟨a, ha⟩, Subtype.ext hab⟩

private theorem compare_surjective_quotient_rank {V W Z : Type*}
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    [AddCommGroup W] [Module k W] [AddCommGroup Z] [Module k Z]
    (f : V →ₗ[k] W) (g : V →ₗ[k] Z)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hker : LinearMap.ker f ≤ LinearMap.ker g) :
    Module.finrank k Z ≤ Module.finrank k W := by
  have h₁ := f.finrank_range_add_finrank_ker
  have h₂ := g.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf, finrank_top] at h₁
  rw [LinearMap.range_eq_top.mpr hg, finrank_top] at h₂
  have h₃ := Submodule.finrank_mono hker
  omega

/-- Pointwise surjectivity induces surjectivity on the birth quotients. -/
theorem finrank_persistenceBirthQuotient_le_of_surjective {M N : P ⥤ ModuleCat k}
    (f : M ⟶ N) (hf : ∀ r, Function.Surjective (f.app r).hom) (b : Option P)
    {a t : P} [Module.Finite k (M.obj t)] (hb : ∀ r, b = some r → r ≤ a) (hat : a ≤ t) :
    Module.finrank k (PersistenceBirthQuotient N b hb hat) ≤
      Module.finrank k (PersistenceBirthQuotient M b hb hat) := by
  let S := (persistencePreviousImage M b t (fun r h => (hb r h).trans hat)).comap
    (persistenceImageFrom M hat).subtype
  let T := (persistencePreviousImage N b t (fun r h => (hb r h).trans hat)).comap
    (persistenceImageFrom N hat).subtype
  let p := ontoSubmodule (f.app t).hom (map_app_persistenceImageFrom f hf hat)
  have hp := ontoSubmodule_surjective (f.app t).hom (map_app_persistenceImageFrom f hf hat)
  change Module.finrank k (persistenceImageFrom N hat ⧸ T) ≤
    Module.finrank k (persistenceImageFrom M hat ⧸ S)
  apply compare_surjective_quotient_rank S.mkQ (T.mkQ.comp p) S.mkQ_surjective
    (T.mkQ_surjective.comp hp)
  rw [Submodule.ker_mkQ, LinearMap.ker_comp, Submodule.ker_mkQ]
  intro x hx
  change (f.app t).hom (x : M.obj t) ∈ persistencePreviousImage N b t _
  rw [← map_app_persistencePreviousImage f hf b (fun r h => (hb r h).trans hat)]
  exact Submodule.mem_map_of_mem hx

/-- If the kernel of an epimorphism dies by a later observation time, the source
birth quotient at that later time is no larger than the target birth quotient
at the earlier time. -/
theorem finrank_persistenceBirthQuotient_le_of_shifted_kernel {M N : P ⥤ ModuleCat k}
    (f : M ⟶ N) (hf : ∀ r, Function.Surjective (f.app r).hom) (b : Option P)
    {a t u : P} [Module.Finite k (M.obj t)] (hb : ∀ r, b = some r → r ≤ a)
    (hat : a ≤ t) (htu : t ≤ u)
    (hker : ∀ x : M.obj t, (f.app t).hom x = 0 → (M.map (homOfLE htu)).hom x = 0) :
    Module.finrank k (PersistenceBirthQuotient M b hb (hat.trans htu)) ≤
      Module.finrank k (PersistenceBirthQuotient N b hb hat) := by
  let S := (persistencePreviousImage M b u (fun r h => (hb r h).trans (hat.trans htu))).comap
    (persistenceImageFrom M (hat.trans htu)).subtype
  let T := (persistencePreviousImage N b t (fun r h => (hb r h).trans hat)).comap
    (persistenceImageFrom N hat).subtype
  let p := ontoSubmodule (f.app t).hom (map_app_persistenceImageFrom f hf hat)
  let g := ontoSubmodule (M.map (homOfLE htu)).hom (map_structure_persistenceImageFrom M hat htu)
  have hp := ontoSubmodule_surjective (f.app t).hom (map_app_persistenceImageFrom f hf hat)
  have hg := ontoSubmodule_surjective (M.map (homOfLE htu)).hom
    (map_structure_persistenceImageFrom M hat htu)
  change Module.finrank k (persistenceImageFrom M (hat.trans htu) ⧸ S) ≤
    Module.finrank k (persistenceImageFrom N hat ⧸ T)
  apply compare_surjective_quotient_rank (T.mkQ.comp p) (S.mkQ.comp g)
    (T.mkQ_surjective.comp hp) (S.mkQ_surjective.comp hg)
  rw [LinearMap.ker_comp, Submodule.ker_mkQ, LinearMap.ker_comp, Submodule.ker_mkQ]
  intro x hx
  change (f.app t).hom (x : M.obj t) ∈ persistencePreviousImage N b t _ at hx
  rw [← map_app_persistencePreviousImage f hf b (fun r h => (hb r h).trans hat)] at hx
  obtain ⟨y, hy, hxy⟩ := hx
  have hzero : (f.app t).hom ((x : M.obj t) - y) = 0 := by rw [map_sub, hxy, sub_self]
  have hdiff := hker _ hzero
  rw [map_sub, sub_eq_zero] at hdiff
  change (M.map (homOfLE htu)).hom (x : M.obj t) ∈ persistencePreviousImage M b u _
  rw [hdiff, ← map_structure_persistencePreviousImage M b (fun r h => (hb r h).trans hat) htu]
  exact Submodule.mem_map_of_mem hy

end Quotient

section Surviving

variable {k T : Type*} [Field k] [Fintype T]

/-- Number of intervals born at `a` and surviving at `t`. -/
noncomputable def survivingBirthCount (bars : T → PersistenceBar) (a t : ℝ≥0) : ℕ :=
  ((Finset.univ : Finset T).filter
    fun i => (bars i).birth = a ∧ (t : ℝ≥0∞) < (bars i).death).card

/-- The dimension of a birth quotient counts intervals with precisely the indicated
birth when the earlier cutoff detects all strictly earlier births. -/
theorem finrank_persistenceBirthQuotient_barModule
    (bars : T → PersistenceBar) (b : Option ℝ≥0) {a t : ℝ≥0}
    (hb : ∀ r, b = some r → r ≤ a) (hat : a ≤ t)
    (hprior : ∀ i, (bars i).birth < a ↔ ∃ r, b = some r ∧ (bars i).birth ≤ r) :
    Module.finrank k (PersistenceBirthQuotient (barModule k bars) b hb hat) =
      survivingBirthCount bars a t := by
  classical
  let L := (Finset.univ : Finset T).filter fun i =>
    (bars i).birth ≤ a ∧ (t : ℝ≥0∞) < (bars i).death
  let E := (Finset.univ : Finset T).filter fun i =>
    (bars i).birth < a ∧ (t : ℝ≥0∞) < (bars i).death
  have hL : persistenceRank (barModule k bars) hat = L.card := by
    rw [persistenceRank_barModule k bars hat]
    let e : {i : T // (bars i).birth ≤ a ∧ (t : ℝ≥0∞) < (bars i).death} ≃ L :=
      Equiv.subtypeEquivRight fun i => by simp [L]
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hE : previousPersistenceRank (barModule k bars) b t
      (fun r h => (hb r h).trans hat) = E.card := by
    cases b with
    | none =>
      change 0 = E.card
      symm
      apply Finset.card_eq_zero.mpr
      apply Finset.filter_eq_empty_iff.mpr
      intro i _ hi
      obtain ⟨r, hr, -⟩ := (hprior i).mp hi.1
      cases hr
    | some r =>
      change persistenceRank (barModule k bars) ((hb r rfl).trans hat) = E.card
      rw [persistenceRank_barModule]
      have hlt (i : T) : (bars i).birth < a ↔ (bars i).birth ≤ r := by
        simpa only [Option.some.injEq, exists_eq_left'] using hprior i
      let e : {i : T // (bars i).birth ≤ r ∧ (t : ℝ≥0∞) < (bars i).death} ≃ E :=
        Equiv.subtypeEquivRight fun i => by simp [E, hlt i]
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hsub : E ⊆ L := by
    intro i hi
    have he := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, he.1.le, he.2⟩
  rw [finrank_persistenceBirthQuotient, hL, hE, ← Finset.card_sdiff_of_subset hsub]
  unfold survivingBirthCount
  congr 1
  ext i
  simp only [L, E, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨hb', ht⟩, hn⟩
    exact ⟨le_antisymm hb' (le_of_not_gt fun he => hn ⟨he, ht⟩), ht⟩
  · rintro ⟨rfl, ht⟩
    exact ⟨⟨le_rfl, ht⟩, fun h => (lt_irrefl _ h.1).elim⟩

private theorem exists_previous_birth_cut (b : Finset ℝ≥0) (a : ℝ≥0) :
    ∃ p : Option ℝ≥0, (∀ r, p = some r → r ≤ a) ∧
      (∀ x ∈ b, x < a ↔ ∃ r, p = some r ∧ x ≤ r) := by
  classical
  let old := b.filter (· < a)
  by_cases h : old.Nonempty
  · obtain ⟨r, hr, hmax⟩ := old.exists_max_image id h
    have hra := (Finset.mem_filter.mp hr).2
    refine ⟨some r, fun s hs => ?_, fun x hx => ?_⟩
    · cases hs
      exact hra.le
    · constructor
      · intro hxa
        exact ⟨r, rfl, hmax x (Finset.mem_filter.mpr ⟨hx, hxa⟩)⟩
      · rintro ⟨s, hs, hxs⟩
        cases hs
        exact hxs.trans_lt hra
  · refine ⟨none, fun _ h => ?_, fun x hx => ?_⟩
    · cases h
    · constructor
      · intro hxa
        exact (h ⟨x, Finset.mem_filter.mpr ⟨hx, hxa⟩⟩).elim
      · rintro ⟨_, he, -⟩
        cases he

end Surviving

section FiniteBarcodeMatching

variable {k : Type*} {A B : Type u} [Field k] [Fintype A] [Fintype B] in
private theorem survivingBirthCount_comparisons
    {barsA : A → PersistenceBar} {barsB : B → PersistenceBar}
    (f : barModule k barsA ⟶ barModule k barsB)
    (hf : ∀ t, Function.Surjective (f.app t).hom) (ε : ℝ≥0)
    (hkill : ∀ t (x : (barModule k barsA).obj t), (f.app t).hom x = 0 →
      ((barModule k barsA).map (homOfLE (le_add_right le_rfl : t ≤ t + ε))).hom x = 0)
    {a t : ℝ≥0} (hat : a ≤ t) :
    survivingBirthCount barsB a t ≤ survivingBirthCount barsA a t ∧
    survivingBirthCount barsA a (t + ε) ≤ survivingBirthCount barsB a t := by
  classical
  let S := (Finset.univ.image (fun i : A => (barsA i).birth)) ∪
    (Finset.univ.image (fun i : B => (barsB i).birth))
  obtain ⟨b, hb, hprior⟩ := exists_previous_birth_cut S a
  have hA (i : A) := hprior (barsA i).birth
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hB (i : B) := hprior (barsB i).birth
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have htu : t ≤ t + ε := le_add_right le_rfl
  constructor
  · rw [← finrank_persistenceBirthQuotient_barModule (k := k) barsB b hb hat hB,
      ← finrank_persistenceBirthQuotient_barModule (k := k) barsA b hb hat hA]
    exact finrank_persistenceBirthQuotient_le_of_surjective f hf b hb hat
  · rw [← finrank_persistenceBirthQuotient_barModule (k := k) barsA b hb (hat.trans htu) hA,
      ← finrank_persistenceBirthQuotient_barModule (k := k) barsB b hb hat hB]
    exact finrank_persistenceBirthQuotient_le_of_shifted_kernel f hf b hb hat htu (hkill t)

private theorem exists_observation_before (D : Finset ℝ≥0) {a d : ℝ≥0} (had : a < d) :
    ∃ t, a ≤ t ∧ t < d ∧ ∀ x ∈ D, x < d → x ≤ t := by
  classical
  let S := insert a (D.filter (· < d))
  obtain ⟨t, ht, hmax⟩ := S.exists_max_image id (Finset.insert_nonempty _ _)
  refine ⟨t, hmax a (Finset.mem_insert_self _ _), ?_, fun x hx hxd => ?_⟩
  · rcases Finset.mem_insert.mp ht with rfl | h
    · exact had
    · exact (Finset.mem_filter.mp h).2
  · exact hmax x (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hx, hxd⟩))

private abbrev dualDeaths {T : Type*} (bars : T → PersistenceBar) (i : T) : ℝ≥0ᵒᵈ :=
  OrderDual.toDual (bars i).death.toNNReal

private theorem birth_lt_death_toNNReal (b : PersistenceBar) (h : b.death ≠ ⊤) :
    b.birth < b.death.toNNReal :=
  ENNReal.coe_lt_coe.mp ((ENNReal.coe_toNNReal h).symm ▸ b.birth_lt_death)

private theorem deathPrefixCount_eq_survivingBirthCount {T : Type*} [Fintype T]
    (bars : T → PersistenceBar) (a t d : ℝ≥0)
    (hfin : ∀ i, (bars i).death ≠ ⊤)
    (h : ∀ i, (bars i).birth = a → (d ≤ (bars i).death.toNNReal ↔
      t < (bars i).death.toNNReal)) :
    persistencePrefixCount (dualDeaths bars) (persistenceDeathFiber (fun i => (bars i).birth) a)
      (OrderDual.toDual d) = survivingBirthCount bars a t := by
  classical
  unfold persistencePrefixCount survivingBirthCount
  congr 1
  ext i
  simp only [Finset.mem_filter, mem_persistenceDeathFiber, Finset.mem_univ, true_and,
    dualDeaths, OrderDual.toDual_le_toDual]
  rw [← ENNReal.coe_toNNReal (hfin i), ENNReal.coe_lt_coe, ENNReal.toNNReal_coe]
  exact and_congr_right (h i)

private theorem deathCut_iff {t d x : ℝ≥0} (htd : t < d) (hmax : x < d → x ≤ t) :
    d ≤ x ↔ t < x := by
  exact ⟨htd.trans_le, fun hx => le_of_not_gt fun h => hx.not_ge (hmax h)⟩

variable {k : Type*} {A B : Type u} [Field k] [Fintype A] [Fintype B] in
/-- A pointwise surjection of finite barcode modules matches target intervals to
source intervals with the same birth. If the kernel dies after `ε`, each matched
source death lies at most `ε` after the target death, and each unmatched source
interval has length at most `ε`. -/
theorem exists_inducedMatching_of_surjective_barModule
    {barsA : A → PersistenceBar} {barsB : B → PersistenceBar}
    (f : barModule k barsA ⟶ barModule k barsB)
    (hf : ∀ t, Function.Surjective (f.app t).hom)
    (hfinA : ∀ i, (barsA i).death ≠ ⊤) (hfinB : ∀ j, (barsB j).death ≠ ⊤) (ε : ℝ≥0)
    (hkill : ∀ t (x : (barModule k barsA).obj t), (f.app t).hom x = 0 →
      ((barModule k barsA).map (homOfLE (le_add_right le_rfl : t ≤ t + ε))).hom x = 0) :
    ∃ e : B ↪ A,
      (∀ j, (barsA (e j)).birth = (barsB j).birth ∧
        (barsB j).death ≤ (barsA (e j)).death ∧
        (barsA (e j)).death ≤ (barsB j).death + ε) ∧
      (∀ i, i ∉ Set.range e → (barsA i).death ≤ ↑((barsA i).birth + ε)) := by
  classical
  let deathsA := Finset.univ.image fun i => (barsA i).death.toNNReal
  let deathsB := Finset.univ.image fun j => (barsB j).death.toNNReal
  let Q (a : ℝ≥0) : Set ℝ≥0ᵒᵈ := {d | a + ε < OrderDual.ofDual d}
  let shift (d : ℝ≥0ᵒᵈ) := OrderDual.toDual (OrderDual.ofDual d - ε)
  have hshift : Monotone shift := by
    intro d e h
    change (OrderDual.ofDual e : ℝ≥0) ≤ OrderDual.ofDual d at h
    change (OrderDual.ofDual e : ℝ≥0) - ε ≤ OrderDual.ofDual d - ε
    exact tsub_le_tsub_right h ε
  have hforw (a : ℝ≥0) (d : ℝ≥0ᵒᵈ) :
      persistencePrefixCount (dualDeaths barsB) (persistenceDeathFiber (fun j => (barsB j).birth) a) d ≤
      persistencePrefixCount (dualDeaths barsA) (persistenceDeathFiber (fun i => (barsA i).birth) a) d := by
    obtain ⟨t, hat, hA, hB⟩ : ∃ t, a ≤ t ∧
        (∀ i, (barsA i).birth = a → (OrderDual.ofDual d ≤ (barsA i).death.toNNReal ↔
          t < (barsA i).death.toNNReal)) ∧
        (∀ j, (barsB j).birth = a → (OrderDual.ofDual d ≤ (barsB j).death.toNNReal ↔
          t < (barsB j).death.toNNReal)) := by
      by_cases h : a < OrderDual.ofDual d
      · obtain ⟨t, hat, htd, hmax⟩ := exists_observation_before (deathsA ∪ deathsB) h
        refine ⟨t, hat, fun i _ => deathCut_iff htd (hmax _ ?_),
          fun j _ => deathCut_iff htd (hmax _ ?_)⟩
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      · refine ⟨a, le_rfl, fun i hi => ?_, fun j hj => ?_⟩
        · have hl := hi ▸ birth_lt_death_toNNReal (barsA i) (hfinA i)
          exact ⟨fun _ => hl, fun _ => (le_of_not_gt h).trans hl.le⟩
        · have hl := hj ▸ birth_lt_death_toNNReal (barsB j) (hfinB j)
          exact ⟨fun _ => hl, fun _ => (le_of_not_gt h).trans hl.le⟩
    calc
      _ = survivingBirthCount barsB a t := by
        simpa only [OrderDual.toDual_ofDual] using
          deathPrefixCount_eq_survivingBirthCount barsB a t (OrderDual.ofDual d) hfinB hB
      _ ≤ survivingBirthCount barsA a t := (survivingBirthCount_comparisons f hf ε hkill hat).1
      _ = _ := by
        symm
        simpa only [OrderDual.toDual_ofDual] using
          deathPrefixCount_eq_survivingBirthCount barsA a t (OrderDual.ofDual d) hfinA hA
  have hback (a : ℝ≥0) (d : ℝ≥0ᵒᵈ) (hd : d ∈ Q a) :
      persistencePrefixCount (dualDeaths barsA) (persistenceDeathFiber (fun i => (barsA i).birth) a) d ≤
      persistencePrefixCount (dualDeaths barsB) (persistenceDeathFiber (fun j => (barsB j).birth) a)
        (shift d) := by
    change a + ε < OrderDual.ofDual d at hd
    obtain ⟨t, hat, htd, hmax⟩ := exists_observation_before
      (deathsA.image (· - ε) ∪ deathsB) (lt_tsub_iff_right.mpr hd)
    have hA (i : A) (_ : (barsA i).birth = a) :
        OrderDual.ofDual d ≤ (barsA i).death.toNNReal ↔ t + ε < (barsA i).death.toNNReal := by
      let x := (barsA i).death.toNNReal
      have hx : x - ε ∈ deathsA.image (· - ε) ∪ deathsB :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem _
          (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      refine ⟨fun hx' => (lt_tsub_iff_right.mp htd).trans_le hx', fun hx' => ?_⟩
      have hxε : ε ≤ x := (le_add_left le_rfl).trans hx'.le
      have hcut := (deathCut_iff htd (hmax _ hx)).mpr (lt_tsub_iff_right.mpr hx')
      exact (tsub_le_tsub_iff_right hxε).mp hcut
    have hB (j : B) (_ : (barsB j).birth = a) :
        OrderDual.ofDual d - ε ≤ (barsB j).death.toNNReal ↔ t < (barsB j).death.toNNReal := by
      exact deathCut_iff htd (hmax _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
    calc
      _ = survivingBirthCount barsA a (t + ε) := by
        simpa only [OrderDual.toDual_ofDual] using
          deathPrefixCount_eq_survivingBirthCount barsA a (t + ε) (OrderDual.ofDual d) hfinA hA
      _ ≤ survivingBirthCount barsB a t := (survivingBirthCount_comparisons f hf ε hkill hat).2
      _ = _ := (deathPrefixCount_eq_survivingBirthCount barsB a t
        (OrderDual.ofDual d - ε) hfinB hB).symm
  have hlate (j : B) (i : A) (hbirth : (barsB j).birth = (barsA i).birth)
      (hshort : dualDeaths barsA i ∉ Q (barsA i).birth) :
      dualDeaths barsB j ≤ shift (dualDeaths barsA i) := by
    change ¬ (barsA i).birth + ε < (barsA i).death.toNNReal at hshort
    change (barsA i).death.toNNReal - ε ≤ (barsB j).death.toNNReal
    apply tsub_le_iff_right.mpr
    rw [← hbirth] at hshort
    exact (le_of_not_gt hshort).trans (add_le_add_left
      (birth_lt_death_toNNReal (barsB j) (hfinB j)).le ε)
  obtain ⟨e, hpair, hrest⟩ := exists_deathPreservingEmbedding_of_persistencePrefixCounts
    (dualDeaths barsB) (dualDeaths barsA) (fun j => (barsB j).birth) (fun i => (barsA i).birth)
    Q shift hshift hforw hback hlate
  refine ⟨e, fun j => ?_, fun i hi => ?_⟩
  · obtain ⟨hb, hlow, hhigh⟩ := hpair j
    change (barsB j).death.toNNReal ≤ (barsA (e j)).death.toNNReal at hlow
    change (barsA (e j)).death.toNNReal - ε ≤ (barsB j).death.toNNReal at hhigh
    refine ⟨hb, ?_, ?_⟩
    · simpa only [ENNReal.coe_toNNReal (hfinA _), ENNReal.coe_toNNReal (hfinB _)] using
        (ENNReal.coe_le_coe.mpr hlow)
    · simpa only [ENNReal.coe_add, ENNReal.coe_toNNReal (hfinA _), ENNReal.coe_toNNReal (hfinB _)] using
        (ENNReal.coe_le_coe.mpr (tsub_le_iff_right.mp hhigh))
  · have h := hrest i hi
    change ¬ (barsA i).birth + ε < (barsA i).death.toNNReal at h
    simpa only [ENNReal.coe_toNNReal (hfinA i)] using (ENNReal.coe_le_coe.mpr (le_of_not_gt h))

end FiniteBarcodeMatching

end MetricReconstruction
