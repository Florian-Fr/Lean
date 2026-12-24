module

public import PaperLib.Topology.Homotopy.CofiberGluing
public import TauCeti.Topology.Homotopy.Extension.CWComplex
public import TopComb.Homotopy.CofibrationUnion

/-!
# The gluing lemma for homotopy equivalences

A map between two spaces that are glued from pieces is a homotopy equivalence if it is one on the
pieces and on their intersections, provided that the pieces are cofibrations.

* `TopComb.exists_homotopyEquiv_of_isPushout_of_isPushout`: the general form, for a map between two
  pushout squares each of which has one leg that is a cofibration.
* `TopComb.IsHomotopyEquivOn f S T`: the map `f` restricts to a homotopy equivalence `S → T`.
* `TopComb.IsHomotopyEquivOn.union`: the gluing lemma for `A ∪ B → C ∪ D`, where all four sets are
  closed and the inclusions `A ∩ B → A` and `C ∩ D → C` are cofibrations. If these spaces are the
  whole of `X` and `Y`: `TopComb.exists_homotopyEquiv_of_union_eq_univ`.
* `TopComb.IsHomotopyEquivOn.biUnion`, `TopComb.exists_homotopyEquiv_of_iUnion_eq_univ`: the gluing
  lemma for finitely many closed pieces whose nonempty finite intersections are cofibrations.
* `TopComb.exists_homotopyEquiv_of_subcomplexes`,
  `TopComb.exists_homotopyEquiv_of_two_subcomplexes`:
  the case of CW complexes covered by finitely many, or two, subcomplexes.

No separation property is assumed, except in the statements about CW complexes.

## References

* R. Brown, *Topology and Groupoids*, 2006, 7.4.1 and Section 7.5.
* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Remarks 15.26 and 15.27.
-/

@[expose] public section

open CategoryTheory Set Topology TauCeti unitInterval
open scoped ContinuousMap

universe u v

namespace TopComb

/-! ### Pushout squares -/

section Pushout

variable {A B Z P : TopCat.{u}} {A' B' Z' P' : TopCat.{v}}
  {f : A ⟶ B} {g : A ⟶ Z} {j : B ⟶ P} {k : Z ⟶ P}
  {f' : A' ⟶ B'} {g' : A' ⟶ Z'} {j' : B' ⟶ P'} {k' : Z' ⟶ P'}

/-- Homotopy equivalences that commute with the legs of two spans give a homotopy equivalence of
the double mapping cylinders that covers a given map of the pushouts. -/
private theorem exists_homotopyEquiv_homotopyPushout (hP : IsPushout f g j k)
    (hP' : IsPushout f' g' j' k') (eA : A ≃ₕ A') (eB : B ≃ₕ B') (eZ : Z ≃ₕ Z') (Φ : C(P, P'))
    (hf : eB.toFun.comp f.hom = f'.hom.comp eA.toFun)
    (hg : eZ.toFun.comp g.hom = g'.hom.comp eA.toFun)
    (hj : ∀ b, Φ (j b) = j' (eB b)) (hk : ∀ z, Φ (k z) = k' (eZ z)) :
    ∃ E : HomotopyPushout f.hom g.hom ≃ₕ HomotopyPushout f'.hom g'.hom,
      (HomotopyPushout.toPushout hP').comp E.toFun = Φ.comp (HomotopyPushout.toPushout hP) := by
  -- the span with the legs `eB ∘ f` and `eZ ∘ g`
  have hmid : ∀ (a : C(A, B')) (b : C(A, Z')), a = f'.hom.comp eA.toFun → b = g'.hom.comp eA.toFun →
      ∃ E : HomotopyPushout a b ≃ₕ HomotopyPushout f'.hom g'.hom,
        (∀ p, E (.mkCyl a b p) = .mkCyl _ _ (p.1, eA p.2)) ∧ (∀ x, E (.inl a b x) = .inl _ _ x) ∧
          ∀ y, E (.inr a b y) = .inr _ _ y := by
    rintro _ _ rfl rfl
    exact ⟨HomotopyPushout.homotopyEquivMid _ _ eA, fun _ => HomotopyPushout.homotopyEquivMid_mkCyl
      .., fun _ => HomotopyPushout.homotopyEquivMid_inl .., fun _ =>
        HomotopyPushout.homotopyEquivMid_inr ..⟩
  obtain ⟨E₃, h₃, h₃l, h₃r⟩ := hmid _ _ hf hg
  let E₁ := HomotopyPushout.homotopyEquivLeft f.hom g.hom eB
  let E₂ := (HomotopyPushout.symmHomeomorph (eB.toFun.comp f.hom) g.hom).toHomotopyEquiv.trans
    ((HomotopyPushout.homotopyEquivLeft g.hom (eB.toFun.comp f.hom) eZ).trans
      (HomotopyPushout.symmHomeomorph (eZ.toFun.comp g.hom)
        (eB.toFun.comp f.hom)).toHomotopyEquiv)
  refine ⟨E₁.trans (E₂.trans E₃), HomotopyPushout.hom_ext (fun p => ?_) (fun x => ?_) fun y => ?_⟩
  · change HomotopyPushout.toPushout hP' (E₃ (HomotopyPushout.symmHomeomorph _ _
      (HomotopyPushout.homotopyEquivLeft _ _ eZ (HomotopyPushout.symmHomeomorph _ _
        (HomotopyPushout.homotopyEquivLeft _ _ eB (.mkCyl f.hom g.hom p)))))) =
      Φ (HomotopyPushout.toPushout hP (.mkCyl f.hom g.hom p))
    rw [HomotopyPushout.homotopyEquivLeft_mkCyl, HomotopyPushout.symmHomeomorph_mkCyl,
      HomotopyPushout.homotopyEquivLeft_mkCyl, HomotopyPushout.symmHomeomorph_mkCyl, h₃]
    rw [HomotopyPushout.toPushout_mkCyl, HomotopyPushout.toPushout_mkCyl]
    exact (congrArg j' (ContinuousMap.congr_fun hf p.2)).symm.trans (hj (f p.2)).symm
  · change HomotopyPushout.toPushout hP' (E₃ (HomotopyPushout.symmHomeomorph _ _
      (HomotopyPushout.homotopyEquivLeft _ _ eZ (HomotopyPushout.symmHomeomorph _ _
        (HomotopyPushout.homotopyEquivLeft _ _ eB (.inl f.hom g.hom x)))))) =
      Φ (HomotopyPushout.toPushout hP (.inl f.hom g.hom x))
    rw [HomotopyPushout.homotopyEquivLeft_inl, HomotopyPushout.symmHomeomorph_inl,
      HomotopyPushout.homotopyEquivLeft_inr, HomotopyPushout.symmHomeomorph_inr, h₃l]
    rw [HomotopyPushout.toPushout_inl, HomotopyPushout.toPushout_inl]
    exact (hj x).symm
  · change HomotopyPushout.toPushout hP' (E₃ (HomotopyPushout.symmHomeomorph _ _
      (HomotopyPushout.homotopyEquivLeft _ _ eZ (HomotopyPushout.symmHomeomorph _ _
        (HomotopyPushout.homotopyEquivLeft _ _ eB (.inr f.hom g.hom y)))))) =
      Φ (HomotopyPushout.toPushout hP (.inr f.hom g.hom y))
    rw [HomotopyPushout.homotopyEquivLeft_inr, HomotopyPushout.symmHomeomorph_inr,
      HomotopyPushout.homotopyEquivLeft_inl, HomotopyPushout.symmHomeomorph_inl, h₃r]
    rw [HomotopyPushout.toPushout_inr, HomotopyPushout.toPushout_inr]
    exact (hk y).symm

/-- **The gluing lemma for pushouts.** Let `P = B ∪_A Z` and `P' = B' ∪_{A'} Z'` be pushouts of
spaces along maps `f : A → B` and `f' : A' → B'` that are cofibrations. If `Φ : P → P'` is induced
by homotopy equivalences `A → A'`, `B → B'` and `Z → Z'` that commute with the maps of the two
squares, then `Φ` is a homotopy equivalence. -/
theorem exists_homotopyEquiv_of_isPushout_of_isPushout (hP : IsPushout f g j k)
    (hP' : IsPushout f' g' j' k') (hf_emb : IsEmbedding f)
    (hf_hep : HasHomotopyExtensionProperty (range f)) (hf'_emb : IsEmbedding f')
    (hf'_hep : HasHomotopyExtensionProperty (range f'))
    (eA : A ≃ₕ A') (eB : B ≃ₕ B') (eZ : Z ≃ₕ Z') (Φ : C(P, P'))
    (hf : ∀ a, eB (f a) = f' (eA a)) (hg : ∀ a, eZ (g a) = g' (eA a))
    (hj : ∀ b, Φ (j b) = j' (eB b)) (hk : ∀ z, Φ (k z) = k' (eZ z)) :
    ∃ e : P ≃ₕ P', e.toFun = Φ := by
  obtain ⟨E, hE⟩ := exists_homotopyEquiv_homotopyPushout hP hP' eA eB eZ Φ
    (ContinuousMap.ext hf) (ContinuousMap.ext hg) hj hk
  let e := HomotopyPushout.homotopyEquivPushoutOfLeft hP hf_emb hf_hep
  let e' := HomotopyPushout.homotopyEquivPushoutOfLeft hP' hf'_emb hf'_hep
  let F : P ≃ₕ P' := e.symm.trans (E.trans e')
  have hF : F.toFun.Homotopic Φ := by
    have h : F.toFun = Φ.comp (e.toFun.comp e.invFun) := by
      change (e'.toFun.comp E.toFun).comp e.invFun = _
      rw [← ContinuousMap.comp_assoc, HomotopyPushout.homotopyEquivPushoutOfLeft_toFun,
        HomotopyPushout.homotopyEquivPushoutOfLeft_toFun, hE]
    rw [h]
    simpa only [ContinuousMap.comp_id] using (ContinuousMap.Homotopic.refl Φ).comp e.right_inv
  exact ⟨{ toFun := Φ
           invFun := F.invFun
           left_inv := ((ContinuousMap.Homotopic.refl _).comp hF.symm).trans F.left_inv
           right_inv := (hF.symm.comp (ContinuousMap.Homotopic.refl _)).trans F.right_inv }, rfl⟩

end Pushout

/-! ### Two closed pieces -/

variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]

/-- The map `f` restricts to a homotopy equivalence from `S` to `T`. -/
def IsHomotopyEquivOn (f : X → Y) (S : Set X) (T : Set Y) : Prop :=
  ∃ e : S ≃ₕ T, ∀ x : S, (e x : Y) = f x

theorem IsHomotopyEquivOn.mapsTo {f : X → Y} {S : Set X} {T : Set Y}
    (h : IsHomotopyEquivOn f S T) : MapsTo f S T := by
  obtain ⟨e, he⟩ := h
  exact fun x hx => he ⟨x, hx⟩ ▸ (e ⟨x, hx⟩).2

/-- A restriction between contractible subspaces is a homotopy equivalence. -/
theorem isHomotopyEquivOn_of_contractibleSpace (f : C(X, Y)) {S : Set X} {T : Set Y}
    (h : MapsTo f S T) [ContractibleSpace S] [ContractibleSpace T] :
    IsHomotopyEquivOn f S T := by
  obtain ⟨t⟩ : Nonempty (S ≃ₕ T) := ContractibleSpace.hequiv _ _
  have hs : ∀ g : C(S, T), t.toFun.Homotopic g := fun g => by
    obtain ⟨y, hy⟩ := id_nullhomotopic T
    have h₁ := hy.comp (.refl t.toFun)
    have h₂ := hy.comp (.refl g)
    rw [ContinuousMap.id_comp, ContinuousMap.const_comp] at h₁ h₂
    exact h₁.trans h₂.symm
  let g : C(S, T) := ⟨h.restrict, f.continuous.restrict h⟩
  exact ⟨{ toFun := g
           invFun := t.invFun
           left_inv := ((ContinuousMap.Homotopic.refl _).comp (hs g).symm).trans t.left_inv
           right_inv := ((hs g).symm.comp (.refl _)).trans t.right_inv }, fun _ => rfl⟩

/-- A map that restricts to a homotopy equivalence of the whole spaces is one. -/
theorem IsHomotopyEquivOn.exists_homotopyEquiv {f : C(X, Y)} {S : Set X} {T : Set Y}
    (h : IsHomotopyEquivOn f S T) (hS : S = univ) (hT : T = univ) :
    ∃ e : X ≃ₕ Y, e.toFun = f := by
  subst hS hT
  obtain ⟨e, he⟩ := h
  exact ⟨((Homeomorph.Set.univ X).symm.toHomotopyEquiv.trans e).trans
    (Homeomorph.Set.univ Y).toHomotopyEquiv, ContinuousMap.ext fun x => he ⟨x, mem_univ x⟩⟩

/-- The union of two closed subspaces is their pushout along the intersection. -/
theorem isPushout_union {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) :
    IsPushout (TopCat.ofHom (ContinuousMap.inclusion (inter_subset_left : A ∩ B ⊆ A)))
      (TopCat.ofHom (ContinuousMap.inclusion (inter_subset_right : A ∩ B ⊆ B)))
      (TopCat.ofHom (ContinuousMap.inclusion (subset_union_left : A ⊆ A ∪ B)))
      (TopCat.ofHom (ContinuousMap.inclusion (subset_union_right : B ⊆ A ∪ B))) := by
  classical
  refine ⟨⟨rfl⟩, ⟨Limits.PushoutCocone.IsColimit.mk _ (fun s => TopCat.ofHom
    ⟨fun x => if h : (x : X) ∈ A then s.inl ⟨x, h⟩ else s.inr ⟨x, x.2.resolve_left h⟩, ?_⟩)
    (fun s => ?_) (fun s => ?_) fun s m hl hr => ?_⟩⟩
  · -- continuity of the map glued from two maps that agree on `A ∩ B`
    have hw : ∀ (x : X) (ha : x ∈ A) (hb : x ∈ B), s.inl ⟨x, ha⟩ = s.inr ⟨x, hb⟩ :=
      fun x ha hb => ConcreteCategory.congr_hom s.condition ⟨x, ha, hb⟩
    have hun : (Subtype.val ⁻¹' A ∪ Subtype.val ⁻¹' B : Set ↥(A ∪ B)) = univ :=
      eq_univ_of_forall fun x => x.2
    rw [← continuousOn_univ, ← hun]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hA.preimage continuous_subtype_val)
      (hB.preimage continuous_subtype_val)
    · rw [continuousOn_iff_continuous_domRestrict]
      refine (s.inl.hom.continuous.comp (g := s.inl) (f := fun x : (Subtype.val ⁻¹' A :
        Set ↥(A ∪ B)) => (⟨x.1.1, x.2⟩ : A)) (by fun_prop)).congr fun x => ?_
      change _ = dite _ _ _
      split_ifs with h
      · rfl
      · exact absurd x.2 h
    · rw [continuousOn_iff_continuous_domRestrict]
      refine (s.inr.hom.continuous.comp (g := s.inr) (f := fun x : (Subtype.val ⁻¹' B :
        Set ↥(A ∪ B)) => (⟨x.1.1, x.2⟩ : B)) (by fun_prop)).congr fun x => ?_
      change _ = dite _ _ _
      split_ifs with h
      · exact (hw _ h x.2).symm
      · rfl
  · ext x
    exact dite_eq_left x.2
  · ext x
    by_cases h : (x : X) ∈ A
    · exact (dite_eq_left h).trans (ConcreteCategory.congr_hom s.condition ⟨x, h, x.2⟩)
    · exact dite_eq_right h
  · ext x
    change m x = dite _ _ _
    split_ifs with h
    · exact ConcreteCategory.congr_hom hl ⟨x, h⟩
    · exact ConcreteCategory.congr_hom hr ⟨x, x.2.resolve_left h⟩

private theorem range_inclusion_inter (A B : Set X) :
    range (TopCat.ofHom (ContinuousMap.inclusion (inter_subset_left : A ∩ B ⊆ A))) =
      (Subtype.val ⁻¹' B : Set A) := by
  ext x
  exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2.2, fun h => ⟨⟨x, x.2, h⟩, rfl⟩⟩

/-- **The gluing lemma for two closed pieces.** Let `A`, `B` be closed in `X` and `C`, `D` closed in
`Y`, and let the inclusions `A ∩ B → A` and `C ∩ D → C` be cofibrations. If the map `f` restricts to
homotopy equivalences `A → C`, `B → D` and `A ∩ B → C ∩ D`, then it restricts to a homotopy
equivalence `A ∪ B → C ∪ D`. -/
theorem IsHomotopyEquivOn.union {f : C(X, Y)} {A B : Set X} {C D : Set Y} (hAc : IsClosed A)
    (hBc : IsClosed B) (hCc : IsClosed C) (hDc : IsClosed D)
    (hAB : HasHomotopyExtensionProperty (Subtype.val ⁻¹' B : Set A))
    (hCD : HasHomotopyExtensionProperty (Subtype.val ⁻¹' D : Set C))
    (hA : IsHomotopyEquivOn f A C) (hB : IsHomotopyEquivOn f B D)
    (hI : IsHomotopyEquivOn f (A ∩ B) (C ∩ D)) : IsHomotopyEquivOn f (A ∪ B) (C ∪ D) := by
  have hm : MapsTo f (A ∪ B) (C ∪ D) := hA.mapsTo.union_union hB.mapsTo
  obtain ⟨eA, hA⟩ := hA
  obtain ⟨eB, hB⟩ := hB
  obtain ⟨eI, hI⟩ := hI
  obtain ⟨e, he⟩ := exists_homotopyEquiv_of_isPushout_of_isPushout (isPushout_union hAc hBc)
    (isPushout_union hCc hDc) (.inclusion inter_subset_left)
    ((range_inclusion_inter A B).symm ▸ hAB) (.inclusion inter_subset_left)
    ((range_inclusion_inter C D).symm ▸ hCD) eI eA eB ⟨hm.restrict, f.continuous.restrict hm⟩
    (fun a => Subtype.ext ((hA _).trans (hI a).symm))
    (fun a => Subtype.ext ((hB _).trans (hI a).symm))
    (fun a => Subtype.ext (hA a).symm) fun b => Subtype.ext (hB b).symm
  exact ⟨e, fun x => congrArg Subtype.val (ContinuousMap.congr_fun he x)⟩

/-- **The gluing lemma for two closed pieces**, for the whole spaces: let `X = A ∪ B` and
`Y = C ∪ D` with closed sets, and let the inclusions `A ∩ B → A` and `C ∩ D → C` be cofibrations. If
`f : X → Y` restricts to homotopy equivalences `A → C`, `B → D` and `A ∩ B → C ∩ D`, then `f` is a
homotopy equivalence. -/
theorem exists_homotopyEquiv_of_union_eq_univ {f : C(X, Y)} {A B : Set X} {C D : Set Y}
    (hX : A ∪ B = univ) (hY : C ∪ D = univ) (hAc : IsClosed A) (hBc : IsClosed B)
    (hCc : IsClosed C) (hDc : IsClosed D)
    (hAB : HasHomotopyExtensionProperty (Subtype.val ⁻¹' B : Set A))
    (hCD : HasHomotopyExtensionProperty (Subtype.val ⁻¹' D : Set C))
    (hA : IsHomotopyEquivOn f A C) (hB : IsHomotopyEquivOn f B D)
    (hI : IsHomotopyEquivOn f (A ∩ B) (C ∩ D)) : ∃ e : X ≃ₕ Y, e.toFun = f :=
  (IsHomotopyEquivOn.union hAc hBc hCc hDc hAB hCD hA hB hI).exists_homotopyEquiv hX hY

/-! ### Finitely many closed pieces -/

omit [TopologicalSpace X] in
private theorem biInter_inter_eq {ι : Type*} [DecidableEq ι] (A : ι → Set X) (a : ι)
    {J : Finset ι} (hJ : J.Nonempty) : ⋂ i ∈ J, (A a ∩ A i) = ⋂ i ∈ insert a J, A i := by
  rw [Finset.set_biInter_insert]
  ext x
  simp only [mem_iInter, mem_inter_iff]
  exact ⟨fun h => ⟨(h _ hJ.choose_spec).1, fun i hi => (h i hi).2⟩,
    fun h i hi => ⟨h.1, h.2 i hi⟩⟩

private theorem isClosed_and_cofibration {ι : Type*} [DecidableEq ι] {A : ι → Set X} {a : ι}
    {s : Finset ι} (hc : ∀ i ∈ insert a s, IsClosed (A i))
    (hA : ∀ J ⊆ insert a s, J.Nonempty → HasHomotopyExtensionProperty (⋂ i ∈ J, A i)) :
    IsClosed (⋃ i ∈ s, A i) ∧
      HasHomotopyExtensionProperty (Subtype.val ⁻¹' (⋃ i ∈ s, A i) : Set (A a)) := by
  have hsa := Finset.subset_insert a s
  have ha := Finset.mem_insert_self a s
  refine ⟨s.finite_toSet.isClosed_biUnion fun i hi => hc i (hsa hi), ?_⟩
  have h : HasHomotopyExtensionProperty (⋃ i ∈ s, (A a ∩ A i)) :=
    hasHomotopyExtensionProperty_biUnion s _ (fun i hi => (hc a ha).inter (hc i (hsa hi)))
      fun J hJ hne => by
        rw [biInter_inter_eq A a hne]
        exact hA _ (Finset.insert_subset_insert a hJ) (Finset.insert_nonempty a J)
  have := hasHomotopyExtensionProperty_preimage_val (B := A a)
    (iUnion₂_subset fun i _ => inter_subset_left)
    (s.finite_toSet.isClosed_biUnion fun i hi => (hc a ha).inter (hc i (hsa hi))) h (hc a ha)
    (by simpa using hA {a} (by simp) (Finset.singleton_nonempty a))
  rwa [← inter_iUnion₂, preimage_inter, Subtype.coe_preimage_self, univ_inter] at this

/-- **The gluing lemma for finitely many closed pieces.** Let `A i` and `C i`, for `i` in a finite
set `s`, be closed subsets of `X` and of `Y` all of whose nonempty finite intersections are
cofibrations. If `f` restricts to a homotopy equivalence `⋂ i ∈ J, A i → ⋂ i ∈ J, C i` for every
nonempty `J ⊆ s`, then it restricts to a homotopy equivalence `⋃ i ∈ s, A i → ⋃ i ∈ s, C i`. -/
theorem IsHomotopyEquivOn.biUnion {f : C(X, Y)} {ι : Type*} (s : Finset ι) (A : ι → Set X)
    (C : ι → Set Y) (hAc : ∀ i ∈ s, IsClosed (A i)) (hCc : ∀ i ∈ s, IsClosed (C i))
    (hA : ∀ J ⊆ s, J.Nonempty → HasHomotopyExtensionProperty (⋂ i ∈ J, A i))
    (hC : ∀ J ⊆ s, J.Nonempty → HasHomotopyExtensionProperty (⋂ i ∈ J, C i))
    (hf : ∀ J ⊆ s, J.Nonempty → IsHomotopyEquivOn f (⋂ i ∈ J, A i) (⋂ i ∈ J, C i)) :
    IsHomotopyEquivOn f (⋃ i ∈ s, A i) (⋃ i ∈ s, C i) := by
  classical
  induction s using Finset.induction_on generalizing A C with
  | empty =>
    have : IsEmpty ↥(⋃ i ∈ (∅ : Finset ι), A i) := isEmpty_coe_sort.2 (by simp)
    have : IsEmpty ↥(⋃ i ∈ (∅ : Finset ι), C i) := isEmpty_coe_sort.2 (by simp)
    exact ⟨(Homeomorph.empty (X := ↥(⋃ i ∈ (∅ : Finset ι), A i))
      (Y := ↥(⋃ i ∈ (∅ : Finset ι), C i))).toHomotopyEquiv, fun x => isEmptyElim x⟩
  | insert a s has ih =>
    have hsa := Finset.subset_insert a s
    have ha := Finset.mem_insert_self a s
    rw [Finset.set_biUnion_insert, Finset.set_biUnion_insert]
    refine IsHomotopyEquivOn.union (hAc a ha) (isClosed_and_cofibration hAc hA).1
      (hCc a ha) (isClosed_and_cofibration hCc hC).1 (isClosed_and_cofibration hAc hA).2
      (isClosed_and_cofibration hCc hC).2 (by simpa using hf {a} (by simp) (by simp))
      (ih A C (fun i hi => hAc i (hsa hi)) (fun i hi => hCc i (hsa hi))
        (fun J hJ => hA J (hJ.trans hsa)) (fun J hJ => hC J (hJ.trans hsa))
        fun J hJ => hf J (hJ.trans hsa)) ?_
    rw [inter_iUnion₂, inter_iUnion₂]
    refine ih (fun i => A a ∩ A i) (fun i => C a ∩ C i)
      (fun i hi => (hAc a ha).inter (hAc i (hsa hi)))
      (fun i hi => (hCc a ha).inter (hCc i (hsa hi))) ?_ ?_ ?_ <;> intro J hJ hne
    · rw [biInter_inter_eq A a hne]
      exact hA _ (Finset.insert_subset_insert a hJ) (Finset.insert_nonempty a J)
    · rw [biInter_inter_eq C a hne]
      exact hC _ (Finset.insert_subset_insert a hJ) (Finset.insert_nonempty a J)
    · rw [biInter_inter_eq A a hne, biInter_inter_eq C a hne]
      exact hf _ (Finset.insert_subset_insert a hJ) (Finset.insert_nonempty a J)

/-- **The gluing lemma for finite closed covers.** Let `X` and `Y` be covered by finitely many
closed sets `A i` and `C i` all of whose nonempty finite intersections are cofibrations. If
`f : X → Y` restricts to a homotopy equivalence `⋂ i ∈ J, A i → ⋂ i ∈ J, C i` for every nonempty
`J`, then `f` is a homotopy equivalence. -/
theorem exists_homotopyEquiv_of_iUnion_eq_univ {f : C(X, Y)} {ι : Type*} [Finite ι]
    {A : ι → Set X} {C : ι → Set Y} (hX : ⋃ i, A i = univ) (hY : ⋃ i, C i = univ)
    (hAc : ∀ i, IsClosed (A i)) (hCc : ∀ i, IsClosed (C i))
    (hA : ∀ J : Finset ι, J.Nonempty → HasHomotopyExtensionProperty (⋂ i ∈ J, A i))
    (hC : ∀ J : Finset ι, J.Nonempty → HasHomotopyExtensionProperty (⋂ i ∈ J, C i))
    (hf : ∀ J : Finset ι, J.Nonempty → IsHomotopyEquivOn f (⋂ i ∈ J, A i) (⋂ i ∈ J, C i)) :
    ∃ e : X ≃ₕ Y, e.toFun = f := by
  have := Fintype.ofFinite ι
  exact (IsHomotopyEquivOn.biUnion Finset.univ A C (fun i _ => hAc i) (fun i _ => hCc i)
    (fun J _ => hA J) (fun J _ => hC J) fun J _ => hf J).exists_homotopyEquiv
      (by simpa using hX) (by simpa using hY)

/-! ### CW complexes -/

section CWComplex

open Topology.RelCWComplex

variable [T2Space X] {D : Set X} [RelCWComplex (univ : Set X) D]

/-- A subcomplex of a CW complex is a cofibration. -/
theorem hasHomotopyExtensionProperty_subcomplex (A : Subcomplex (univ : Set X)) :
    HasHomotopyExtensionProperty (A : Set X) := by
  have h := A.hasHomotopyExtensionProperty.image (Homeomorph.Set.univ X)
  convert h using 1
  ext x
  simp

omit [T2Space X] in
/-- The intersection of finitely many subcomplexes, at least one, is a subcomplex. -/
theorem exists_subcomplex_eq_biInter {ι : Type*} (A : ι → Subcomplex (univ : Set X))
    {J : Finset ι} (hJ : J.Nonempty) :
    ∃ E : Subcomplex (univ : Set X), (E : Set X) = ⋂ i ∈ J, (A i : Set X) := by
  classical
  induction hJ using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨A a, by simp⟩
  | cons a J ha hJ ih =>
    obtain ⟨E, hE⟩ := ih
    exact ⟨A a ⊓ E, by rw [Subcomplex.coe_inf, hE, Finset.cons_eq_insert,
      Finset.set_biInter_insert]⟩

/-- The intersection of finitely many subcomplexes, at least one, is a cofibration. -/
theorem hasHomotopyExtensionProperty_biInter_subcomplex {ι : Type*}
    (A : ι → Subcomplex (univ : Set X)) {J : Finset ι} (hJ : J.Nonempty) :
    HasHomotopyExtensionProperty (⋂ i ∈ J, (A i : Set X)) := by
  obtain ⟨E, hE⟩ := exists_subcomplex_eq_biInter A hJ
  exact hE ▸ hasHomotopyExtensionProperty_subcomplex E

/-- The intersection of two subcomplexes is a cofibration in each of them. -/
theorem hasHomotopyExtensionProperty_preimage_subcomplex (A B : Subcomplex (univ : Set X)) :
    HasHomotopyExtensionProperty (Subtype.val ⁻¹' (B : Set X) : Set (A : Set X)) := by
  have h := hasHomotopyExtensionProperty_preimage_val (B := (A : Set X)) (inter_subset_left)
    (A.closed.inter B.closed) (Subcomplex.coe_inf A B ▸
      hasHomotopyExtensionProperty_subcomplex (A ⊓ B)) A.closed
    (hasHomotopyExtensionProperty_subcomplex A)
  rwa [preimage_inter, Subtype.coe_preimage_self, univ_inter] at h

variable [T2Space Y] {D' : Set Y} [RelCWComplex (univ : Set Y) D']

/-- **The gluing lemma for CW complexes covered by finitely many subcomplexes.** If `f : X → Y`
restricts to a homotopy equivalence `⋂ i ∈ J, A i → ⋂ i ∈ J, C i` for every nonempty `J`, then `f`
is a homotopy equivalence. The map need not be cellular. -/
theorem exists_homotopyEquiv_of_subcomplexes {f : C(X, Y)} {ι : Type*} [Finite ι]
    {A : ι → Subcomplex (univ : Set X)} {C : ι → Subcomplex (univ : Set Y)}
    (hX : ⋃ i, (A i : Set X) = univ) (hY : ⋃ i, (C i : Set Y) = univ)
    (hf : ∀ J : Finset ι, J.Nonempty →
      IsHomotopyEquivOn f (⋂ i ∈ J, (A i : Set X)) (⋂ i ∈ J, (C i : Set Y))) :
    ∃ e : X ≃ₕ Y, e.toFun = f :=
  exists_homotopyEquiv_of_iUnion_eq_univ hX hY (fun i => (A i).closed) (fun i => (C i).closed)
    (fun _ hJ => hasHomotopyExtensionProperty_biInter_subcomplex A hJ)
    (fun _ hJ => hasHomotopyExtensionProperty_biInter_subcomplex C hJ) hf

/-- **The gluing lemma for CW complexes covered by two subcomplexes.** If `f : X → Y` restricts to
homotopy equivalences `A → C`, `B → E` and `A ∩ B → C ∩ E`, then `f` is a homotopy equivalence. -/
theorem exists_homotopyEquiv_of_two_subcomplexes {f : C(X, Y)}
    {A B : Subcomplex (univ : Set X)} {C E : Subcomplex (univ : Set Y)}
    (hX : (A : Set X) ∪ B = univ) (hY : (C : Set Y) ∪ E = univ)
    (hA : IsHomotopyEquivOn f A C) (hB : IsHomotopyEquivOn f B E)
    (hI : IsHomotopyEquivOn f (A ∩ B : Set X) (C ∩ E : Set Y)) : ∃ e : X ≃ₕ Y, e.toFun = f :=
  exists_homotopyEquiv_of_union_eq_univ hX hY A.closed B.closed C.closed E.closed
    (hasHomotopyExtensionProperty_preimage_subcomplex A B)
    (hasHomotopyExtensionProperty_preimage_subcomplex C E) hA hB hI

end CWComplex

end TopComb
