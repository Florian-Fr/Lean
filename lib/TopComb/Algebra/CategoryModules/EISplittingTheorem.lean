module

public import TopComb.Algebra.CategoryModules.EISplittingCokernel
public import Mathlib.Data.Set.Card

/-!
# Splitting projective modules of finite type over EI-categories

T. tom Dieck, *Transformation Groups*, I.11.B, Theorem (11.18). We remove a maximal isomorphism
class of generators at each step. The summands of the quotient away from that class agree
with those of the original module, so the final sum contains the original `E_x S_x M`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite Limits

universe u

namespace TopComb

variable {R : Type u} [CommRing R] {Γ : Type u} [SmallCategory Γ]

private theorem zero_sum {C : Type*} [Category* C] [HasZeroMorphisms C]
    {ι : Type u} (F : ι → C) [HasCoproduct F] (h : ∀ i, IsZero (F i)) :
    IsZero (∐ F) :=
  (IsZero.iff_id_eq_zero _).2 (Sigma.hom_ext _ _ fun i => (h i).eq_of_src _ _)

private def sumOptionIso {C : Type*} [Category* C] [HasZeroMorphisms C]
    {ι : Type u} (F : Option ι → C) [HasCoproduct F] [HasCoproduct fun i => F (some i)]
    [HasBinaryBiproduct (F none) (∐ fun i => F (some i))] :
    F none ⊞ (∐ fun i => F (some i)) ≅ ∐ F := by
  let G := fun i => F (some i)
  let p : ∀ i, F i ⟶ F none ⊞ (∐ G) := fun i => match i with
    | none => biprod.inl
    | some i => Sigma.ι G i ≫ biprod.inr
  refine ⟨biprod.desc (Sigma.ι F none) (Sigma.desc (f := G) fun i => Sigma.ι F (some i)),
    Sigma.desc p, ?_, ?_⟩
  · apply biprod.hom_ext'
    · rw [biprod.inl_desc_assoc, Sigma.ι_comp_desc, Category.comp_id]
    · rw [biprod.inr_desc_assoc, Category.comp_id]
      apply Sigma.hom_ext
      intro i
      rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc]
  · apply Sigma.hom_ext
    rintro (_ | i)
    · rw [Sigma.ι_comp_desc_assoc, Category.comp_id]
      exact biprod.inl_desc _ _
    · rw [Sigma.ι_comp_desc_assoc, Category.comp_id]
      change (Sigma.ι G i ≫ biprod.inr) ≫ _ = _
      rw [Category.assoc, biprod.inr_desc, Sigma.ι_comp_desc]

variable {M : Γᵒᵖ ⥤ ModuleCat.{u} R} {x y : Γ} {s : Set Γ} [IsEICategory Γ]

/-- Maximality in the preorder of lower sets gives maximality for EI-categories. -/
theorem exists_isMaximalIn (hs : s.Finite) (hne : s.Nonempty) :
    ∃ x ∈ s, IsMaximalIn x s := by
  let lower : Γ → Set Γ := fun a => {b | Nonempty (b ⟶ a)}
  obtain ⟨x, hx, hm⟩ := hs.exists_maximalFor lower s hne
  refine ⟨x, hx, fun y hy f => ?_⟩
  have h : lower x ⊆ lower y := fun _ hz => ⟨hz.some ≫ f⟩
  have k : Nonempty (y ⟶ x) := hm hy h (show y ∈ lower y from ⟨𝟙 _⟩)
  exact IsEICategory.isIso_of_isIso_comp f k.some (IsEICategory.isIso_of_endo _)

/-- A generator-maximal object is maximal for the support as well. -/
theorem GeneratedIn.maximal (h : GeneratedIn M s) (hx : IsMaximalIn x s) :
    IsModuleMaximal M x := by
  obtain ⟨ι, F, hF, p, hp⟩ := h
  intro y f hf
  let V := (evaluation _ (ModuleCat.{u} R)).obj (op y)
  have he : Epi (V.map p) := (NatTrans.epi_iff_epi_app p).1 hp (op y)
  apply ModuleCat.isZero_iff_subsingleton.1
  apply IsZero.of_epi (V.map p)
  apply IsZero.of_iso _ (PreservesCoproduct.iso V F)
  apply zero_sum
  intro i
  rcases hF i with hz | ⟨z, hz, ⟨e⟩⟩
  · exact (Functor.isZero_iff _).1 hz _
  apply IsZero.of_iso _ (V.mapIso e)
  refine ModuleCat.isZero_iff_subsingleton.2 ⟨fun a b => Finsupp.ext fun g => ?_⟩
  exact (hf (IsEICategory.isIso_of_isIso_comp f g (hx z hz (f ≫ g)))).elim

omit [IsEICategory Γ] in
theorem GeneratedIn.empty (h : GeneratedIn M ∅) : IsZero M := by
  obtain ⟨ι, F, hF, p, hp⟩ := h
  apply IsZero.of_epi p
  apply zero_sum
  intro i
  rcases hF i with hz | ⟨z, hz, _⟩
  · exact hz
  · exact (Set.notMem_empty _ hz).elim

/-- Outside the generating classes the splitting functor vanishes. -/
theorem GeneratedIn.splitting_zero (h : GeneratedIn M s) (hx : ∀ y ∈ s, IsEmpty (x ≅ y)) :
    IsZero ((splitting R x).obj M) := by
  obtain ⟨ι, F, hF, p, hp⟩ := h
  let S := splitting R x
  apply IsZero.of_epi (S.map p)
  apply IsZero.of_iso _ (PreservesCoproduct.iso S F)
  apply zero_sum
  intro i
  rcases hF i with hz | ⟨y, hy, ⟨e⟩⟩
  · exact S.map_isZero hz
  apply IsZero.of_iso _ (S.mapIso e)
  exact (Functor.isZero_iff _).2 fun a =>
    ModuleCat.isZero_iff_subsingleton.2 (splitting_freeYoneda_isZero (hx y hy) a)

private theorem map_quotient_isIso {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] (S : C ⥤ D) [S.Additive] {K : ShortComplex C}
    (u : K.Splitting) (hz : IsZero (S.obj K.X₁)) : IsIso (S.map K.g) := by
  refine ⟨⟨S.map u.s, ?_, ?_⟩⟩
  · have h := congrArg S.map u.id
    rw [S.map_add, S.map_comp, S.map_comp, S.map_id, hz.eq_of_src (S.map K.f) 0, comp_zero,
      zero_add] at h
    exact h
  · rw [← S.map_comp, u.s_g, S.map_id]

/-- Removing the maximal class of `x` leaves every other splitting unchanged. -/
theorem IsModuleMaximal.splitting_pointQuotient (hx : IsModuleMaximal M x)
    (hP : Projective M) (hy : IsEmpty (y ≅ x)) :
    IsIso ((splitting R y).map ((pointQuotient R x).app M)) := by
  obtain ⟨u⟩ := hx.pointCounit_split hP
  let S := splitting R y
  have hz : IsZero (S.obj ((pointER R x).obj M)) :=
    (Functor.isZero_iff _).2 fun a =>
      ModuleCat.isZero_iff_subsingleton.2 (splitting_extension_subsingleton hy _ a)
  exact map_quotient_isIso S u hz

/-- The corresponding summand is unchanged. -/
def IsModuleMaximal.summand_pointCokernel (hx : IsModuleMaximal M x)
    (hP : Projective M) (hy : IsEmpty (y ≅ x)) :
    pointSummand ((pointCokernel R x).obj M) y ≅ pointSummand M y := by
  have := hx.splitting_pointQuotient hP hy
  exact (inductionFunctor R (pointInclusion y)).mapIso
    (asIso ((splitting R y).map ((pointQuotient R x).app M))).symm

/-- A finite system of representatives of the isomorphism classes meeting `s`. -/
structure GeneratingRepresentatives (s : Set Γ) {ι : Type u} (v : ι → Γ) : Prop where
  finite : Finite ι
  mem (i : ι) : v i ∈ s
  unique (i j : ι) : Nonempty (v i ≅ v j) → i = j
  covers (z : Γ) : z ∈ s → ∃ i, Nonempty (v i ≅ z)

omit [IsEICategory Γ] in
private theorem insert_representative {ι : Type u} {v : ι → Γ} (hx : x ∈ s)
    (h : GeneratingRepresentatives {y ∈ s | IsEmpty (x ≅ y)} v) :
    GeneratingRepresentatives s (fun a : Option ι => a.elim x v) where
  finite := by have := h.finite; infer_instance
  mem i := by
    cases i with
    | none => exact hx
    | some i => exact (h.mem i).1
  unique i j e := by
    cases i <;> cases j
    · rfl
    · rename_i j
      exact ((h.mem j).2.false e.some).elim
    · rename_i i
      exact ((h.mem i).2.false e.some.symm).elim
    · rename_i i j
      exact congrArg some (h.unique i j e)
  covers z hz := by
    by_cases e : Nonempty (x ≅ z)
    · exact ⟨none, e⟩
    obtain ⟨i, hi⟩ := h.covers z ⟨hz, ⟨e ∘ Nonempty.intro⟩⟩
    exact ⟨some i, hi⟩

/-- **(11.18)** Given finitely many generating objects, one summand for each of their
isomorphism classes suffices. No finiteness assumption is imposed on the number of copies of
a free generator at any given object. -/
theorem GeneratedIn.decomposition {M : Γᵒᵖ ⥤ ModuleCat.{u} R} {s : Set Γ}
    (h : GeneratedIn M s) (hs : s.Finite) (hP : Projective M) :
    ∃ (ι : Type u) (v : ι → Γ), GeneratingRepresentatives s v ∧
      Nonempty (M ≅ ∐ (fun i => pointSummand M (v i))) := by
  by_cases hne : s.Nonempty
  · obtain ⟨x, hxs, hx⟩ := exists_isMaximalIn hs hne
    let t := {y ∈ s | IsEmpty (x ≅ y)}
    have ht : t ⊂ s :=
      ⟨fun _ hy => hy.1, fun h' => (h' hxs).2.false (Iso.refl x)⟩
    have hm := h.maximal hx
    obtain ⟨ι, v, hv, ⟨e⟩⟩ := GeneratedIn.decomposition
      (h.pointCokernel hx) (hs.subset ht.1) (hm.pointCokernel_projective hP)
    let w := fun a : Option ι => a.elim x v
    refine ⟨Option ι, w, insert_representative hxs hv, ⟨hm.decomposition hP ≪≫
      biprod.mapIso (Iso.refl _) (e ≪≫ ?_) ≪≫ sumOptionIso (fun a => pointSummand M (w a))⟩⟩
    refine Limits.Sigma.mapIso fun i => ?_
    have hy : IsEmpty (v i ≅ x) := ⟨fun d => (hv.mem i).2.false d.symm⟩
    exact hm.summand_pointCokernel hP hy
  · rw [Set.not_nonempty_iff_eq_empty.mp hne] at h ⊢
    let v : PEmpty.{u + 1} → Γ := fun i => i.elim
    exact ⟨_, v, ⟨inferInstance, fun i => i.elim, fun i => i.elim,
      fun _ hz => (Set.notMem_empty _ hz).elim⟩,
      ⟨h.empty.iso (zero_sum _ fun i => i.elim)⟩⟩
termination_by s.ncard
decreasing_by exact Set.ncard_lt_ncard ht hs

/-- **(11.18)** A projective of finite type is a finite direct sum of the extensions of its
splittings. The indices are pairwise nonisomorphic, and all omitted splittings vanish. -/
theorem IsFiniteTypeCategoryModule.decomposition (h : IsFiniteTypeCategoryModule M)
    (hP : Projective M) :
    ∃ (ι : Type u) (v : ι → Γ), Finite ι ∧
      (∀ i j, Nonempty (v i ≅ v j) → i = j) ∧
      (∀ x : Γ, (∀ i, IsEmpty (x ≅ v i)) → IsZero ((splitting R x).obj M)) ∧
      Nonempty (M ≅ ∐ (fun i => pointSummand M (v i))) := by
  obtain ⟨s, hs, hM⟩ := h
  obtain ⟨ι, v, hv, e⟩ := hM.decomposition hs hP
  refine ⟨ι, v, hv.finite, hv.unique, ?_, e⟩
  intro x hx
  apply hM.splitting_zero
  intro y hy
  obtain ⟨i, ⟨d⟩⟩ := hv.covers y hy
  exact ⟨fun g => (hx i).false (g ≪≫ d.symm)⟩

omit [IsEICategory Γ] in
/-- Replacing generating objects by isomorphic ones preserves the presentation. -/
theorem GeneratedIn.replace {t : Set Γ} (h : GeneratedIn M s)
    (ht : ∀ y ∈ s, ∃ z ∈ t, Nonempty (y ≅ z)) : GeneratedIn M t := by
  obtain ⟨ι, F, hF, p, hp⟩ := h
  refine ⟨ι, F, fun i => ?_, p, hp⟩
  rcases hF i with hz | ⟨y, hy, ⟨e⟩⟩
  · exact Or.inl hz
  obtain ⟨z, hz, ⟨d⟩⟩ := ht y hy
  exact Or.inr ⟨z, hz, ⟨e ≪≫ (freeYonedaFunctor R Γ).mapIso d⟩⟩

/-- Inserting zero summands does not change a coproduct. -/
private def addZeroSummandsIso {C : Type*} [Category* C] [HasZeroMorphisms C]
    {ι κ : Type u} (F : ι → C) (j : κ → ι) [HasCoproduct F]
    [HasCoproduct fun k => F (j k)] (hj : Function.Injective j)
    (hz : ∀ i, i ∉ Set.range j → IsZero (F i)) : ∐ (fun k => F (j k)) ≅ ∐ F := by
  classical
  let G := fun k => F (j k)
  let p (i : ι) : F i ⟶ ∐ G :=
    if h : i ∈ Set.range j then eqToHom (congrArg F h.choose_spec.symm) ≫ Sigma.ι G h.choose
    else 0
  have hp (k : κ) : p (j k) = Sigma.ι G k := by
    have h : j k ∈ Set.range j := ⟨k, rfl⟩
    unfold p
    rw [dite_eq_left h]
    have he (l : κ) (hl : j l = j k) :
        eqToHom (congrArg F hl.symm) ≫ Sigma.ι G l = Sigma.ι G k := by
      obtain rfl := hj hl
      simp
    exact he _ h.choose_spec
  refine ⟨Sigma.desc (f := G) fun k => Sigma.ι F (j k), Sigma.desc p, ?_, ?_⟩
  · apply Sigma.hom_ext
    intro k
    rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, hp, Category.comp_id]
  · apply Sigma.hom_ext
    intro i
    by_cases h : i ∈ Set.range j
    · obtain ⟨k, rfl⟩ := h
      rw [Sigma.ι_comp_desc_assoc, hp, Sigma.ι_comp_desc, Category.comp_id]
    · exact (hz i h).eq_of_src _ _

/-- **(11.18), all classes.** The sum can be taken over *any* complete system of
representatives of the isomorphism classes of `Γ`, even if this is infinite. -/
theorem IsFiniteTypeCategoryModule.decomposition_all (h : IsFiniteTypeCategoryModule M)
    (hP : Projective M) {ι : Type u} (v : ι → Γ)
    (unique : ∀ i j, Nonempty (v i ≅ v j) → i = j)
    (covers : ∀ z : Γ, ∃ i, Nonempty (v i ≅ z)) :
    Nonempty (M ≅ ∐ (fun i => pointSummand M (v i))) := by
  obtain ⟨s, hs, hM⟩ := h
  choose w hw using covers
  let t := (v ∘ w) '' s
  have ht : GeneratedIn M t := hM.replace fun y hy =>
    ⟨v (w y), ⟨y, hy, rfl⟩, ⟨(hw y).some.symm⟩⟩
  obtain ⟨κ, b, hb, ⟨e⟩⟩ := ht.decomposition (hs.image _) hP
  have hk (k : κ) : ∃ i, v i = b k := by
    obtain ⟨y, _, he⟩ := hb.mem k
    exact ⟨w y, he⟩
  choose j hj using hk
  have inj : Function.Injective j := fun k l hkl =>
    hb.unique k l ⟨eqToIso ((hj k).symm.trans ((congrArg v hkl).trans (hj l)))⟩
  let F := fun i => pointSummand M (v i)
  have hz (i : ι) (hi : i ∉ Set.range j) : IsZero (F i) := by
    apply (inductionFunctor R (pointInclusion (v i))).map_isZero
    apply ht.splitting_zero
    intro y hy
    obtain ⟨k, ⟨g⟩⟩ := hb.covers y hy
    exact ⟨fun f => hi ⟨k, unique _ _ ⟨eqToIso (hj k) ≪≫ g ≪≫ f.symm⟩⟩⟩
  exact ⟨e ≪≫ Limits.Sigma.mapIso (fun k =>
    eqToIso (congrArg (pointSummand M) (hj k).symm)) ≪≫ addZeroSummandsIso F j inj hz⟩

section FreeSequence

variable {ι : Type u} (p : ι → Γ)

variable (R x) in
/-- The summands of the free family supported on the isomorphism class of `x`. -/
abbrev pointFamily : {i : ι // Nonempty (x ≅ p i)} → Γᵒᵖ ⥤ ModuleCat.{u} R :=
  fun i => freeYoneda R (p i.val)

variable (R x) in
/-- The complementary summands of the free family. -/
abbrev complementFamily : {i : ι // IsEmpty (x ≅ p i)} → Γᵒᵖ ⥤ ModuleCat.{u} R :=
  fun i => freeYoneda R (p i.val)

variable (R x) in
/-- Identifying the two ends of (11.19) with the parts of a basis, compatibly with both
arrows. Each included summand maps to its original position and the quotient projects onto
the complementary summands. -/
def IsPointFreeSumDecomposition : Prop :=
  let F := fun i => freeYoneda R (p i)
  ∃ (u : ∐ (pointFamily R x p) ≅ (pointER R x).obj (∐ F))
    (v : ∐ (complementFamily R x p) ≅ (pointCokernel R x).obj (∐ F)),
    (∀ i, Sigma.ι (pointFamily R x p) i ≫ u.hom ≫ (pointCounit R x).app (∐ F) =
      Sigma.ι F i.val) ∧
    (∀ i, Sigma.ι (complementFamily R x p) i ≫ v.hom =
      Sigma.ι F i.val ≫ (pointQuotient R x).app (∐ F)) ∧
    (∀ i : {i : ι // Nonempty (x ≅ p i)}, Sigma.ι F i.val ≫ (pointQuotient R x).app (∐ F) = 0)

private def sumSubsetIso {C : Type*} [Category* C] [HasZeroMorphisms C]
    [HasCoproducts.{u} C] (F : ι → C) {κ : Type u} (j : κ → ι) (G : κ → C)
    (hj : Function.Injective j) (hz : ∀ i, i ∉ Set.range j → IsZero (F i))
    (e : ∀ k, G k ≅ F (j k)) : ∐ G ≅ ∐ F :=
  Limits.Sigma.mapIso e ≪≫ addZeroSummandsIso F j hj hz

@[reassoc]
private theorem ι_sumSubsetIso {C : Type*} [Category* C] [HasZeroMorphisms C]
    [HasCoproducts.{u} C] (F : ι → C) {κ : Type u} (j : κ → ι) (G : κ → C)
    (hj : Function.Injective j) (hz : ∀ i, i ∉ Set.range j → IsZero (F i))
    (e : ∀ k, G k ≅ F (j k)) (k : κ) :
    Sigma.ι G k ≫ (sumSubsetIso F j G hj hz e).hom =
      (e k).hom ≫ Sigma.ι F (j k) := by
  unfold sumSubsetIso
  rw [Iso.trans_hom, Sigma.ι_mapIso_hom_assoc]
  exact congrArg ((e k).hom ≫ ·) (Sigma.ι_comp_desc (f := fun k => F (j k))
    (fun l => Sigma.ι F (j l)) k)

omit [IsEICategory Γ] in
variable (R) in
/-- **(11.21)** The actual sequence on a free family at a maximal object identifies with
inclusion of the summands of that class and projection onto the complementary summands. -/
theorem point_freeSum_decomposition (hx : IsMaximalIn x (Set.range p)) :
    IsPointFreeSumDecomposition R x p := by
  let F := fun i => freeYoneda R (p i)
  let E := pointER R x
  let C := pointCokernel R x
  let ε := pointCounit R x
  let q := pointQuotient R x
  let I := {i : ι // Nonempty (x ≅ p i)}
  let J := {i : ι // IsEmpty (x ≅ p i)}
  have he (i : I) : IsIso (ε.app (F i.val)) :=
    pointCounit_isIso_of_extended
      ((freeYonedaFunctor R Γ).mapIso i.property.some.symm ≪≫ (extensionGroupRingIso R x).symm)
  have hz (i : J) : IsZero (E.obj (F i.val)) := by
    apply pointER_isZero_of_subsingleton
    refine ⟨fun a b => Finsupp.ext fun f => ?_⟩
    have := hx (p i.val) ⟨i.val, rfl⟩ f
    exact (i.property.false (asIso f)).elim
  have hq (i : J) : IsIso (q.app (F i.val)) := cokernel.π_of_zero ((hz i).eq_of_src _ _)
  have hE (i : ι) (h : i ∉ Set.range (Subtype.val : I → ι)) : IsZero (E.obj (F i)) :=
    hz ⟨i, ⟨fun e => h ⟨⟨i, ⟨e⟩⟩, rfl⟩⟩⟩
  have hC (i : ι) (h : i ∉ Set.range (Subtype.val : J → ι)) : IsZero (C.obj (F i)) := by
    have hi : Nonempty (x ≅ p i) := by_contra fun h' =>
      h ⟨⟨i, ⟨h' ∘ Nonempty.intro⟩⟩, rfl⟩
    have := he ⟨i, hi⟩
    exact isZero_cokernel_of_epi (ε.app (F i))
  let l := sumSubsetIso (fun i => E.obj (F i)) (Subtype.val : I → ι)
    (pointFamily R x p) Subtype.val_injective hE (fun i => (asIso (ε.app (F i.val))).symm)
  let r := sumSubsetIso (fun i => C.obj (F i)) (Subtype.val : J → ι)
    (complementFamily R x p) Subtype.val_injective hC (fun i => asIso (q.app (F i.val)))
  refine ⟨l ≪≫ (PreservesCoproduct.iso E F).symm, r ≪≫ (PreservesCoproduct.iso C F).symm,
    fun i => ?_, fun i => ?_, fun i => ?_⟩
  · unfold l
    rw [Iso.trans_hom, Iso.symm_hom, PreservesCoproduct.inv_hom, Category.assoc,
      ι_sumSubsetIso_assoc, ι_comp_sigmaComparison_assoc, ε.naturality,
      Functor.id_map, Iso.symm_hom, asIso_inv, IsIso.inv_hom_id_assoc]
  · unfold r
    rw [Iso.trans_hom, Iso.symm_hom, PreservesCoproduct.inv_hom, ι_sumSubsetIso_assoc,
      ι_comp_sigmaComparison, asIso_hom, ← q.naturality, Functor.id_map]
  · rw [← cancel_epi (ε.app (F i.val)), ← Category.assoc]
    have e := ε.naturality (Sigma.ι F i.val)
    rw [Functor.id_map] at e
    rw [← e, Category.assoc, pointCounit_quotient, comp_zero, comp_zero]

end FreeSequence

omit [IsEICategory Γ] in
/-- Removing absent generators from a presentation gives a sum of ordinary representables. -/
theorem GeneratedIn.iff_freeYoneda :
    GeneratedIn M s ↔ ∃ (κ : Type u) (v : κ → Γ), Set.range v ⊆ s ∧
      ∃ p : ∐ (fun i => freeYoneda R (v i)) ⟶ M, Epi p := by
  constructor
  · rintro ⟨ι, F, hF, p, hp⟩
    let κ := {i : ι // ¬ IsZero (F i)}
    have hk (k : κ) : ∃ y ∈ s, Nonempty (F k.val ≅ freeYoneda R y) :=
      (hF k.val).resolve_left k.property
    choose v hv he using hk
    have hz (i : ι) (hi : i ∉ Set.range (Subtype.val : κ → ι)) : IsZero (F i) :=
      by_contra fun hn => hi ⟨⟨i, hn⟩, rfl⟩
    let e := sumSubsetIso F (Subtype.val : κ → ι) (fun k => freeYoneda R (v k))
      Subtype.val_injective hz (fun k => (he k).some.symm)
    exact ⟨κ, v, Set.range_subset_iff.mpr hv, e.hom ≫ p, inferInstance⟩
  · rintro ⟨κ, v, hv, p, hp⟩
    exact ⟨κ, fun i => freeYoneda R (v i), fun i =>
      Or.inr ⟨v i, hv ⟨i, rfl⟩, ⟨Iso.refl _⟩⟩, p, hp⟩

omit [IsEICategory Γ] in
/-- **(11.17)** A free presentation indexed by arbitrary copies of finitely many objects. -/
theorem IsFiniteTypeCategoryModule.iff_finite_range :
    IsFiniteTypeCategoryModule M ↔ ∃ (κ : Type u) (v : κ → Γ), (Set.range v).Finite ∧
      ∃ p : ∐ (fun i => freeYoneda R (v i)) ⟶ M, Epi p := by
  constructor
  · rintro ⟨s, hs, h⟩
    obtain ⟨κ, v, hv, p, hp⟩ := GeneratedIn.iff_freeYoneda.mp h
    exact ⟨κ, v, hs.subset hv, p, hp⟩
  · rintro ⟨κ, v, hv, p, hp⟩
    exact ⟨Set.range v, hv, GeneratedIn.iff_freeYoneda.mpr ⟨κ, v, Set.Subset.rfl, p, hp⟩⟩

end TopComb
