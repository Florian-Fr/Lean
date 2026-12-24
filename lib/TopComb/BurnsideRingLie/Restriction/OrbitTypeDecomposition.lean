module

public import TopComb.BurnsideRingLie.Restriction.OrbitTypeParts
public import TopComb.AdditiveInvariant.GComplex.Free
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# The universal additive invariant and orbit types

T. tom Dieck, *Transformation Groups*, IV(1.34), Exercise 8. Let `G` be a compact group and let `C`
be a class of pointed `G`-complexes with finitely many orbit types which with `X` contains the
parts `X_U` and the quotients `X/X_U` for all upper sets `U` of orbit types
(`PointedGSpace.IsOrbitTypeClass C`). For a conjugacy class `(H)` let `C(H)` be the class of the
objects of `C` which apart from the base point have only orbits of type `G/H`
(`PointedGSpace.ofType C (H)`).

* `X ↦ k_H(ρ_H(X))` is an additive invariant for `C`, where `ρ_H(X) = GX^H/GX^{>H}` and `k_H` is an
  additive invariant for `C(H)` (`MappingConeInvariant.orbitPart`).
* `X ↦ k(X) = (k_H(ρ_H(X)) | (H))` with values in `⨁_(H) K(C(H))` is a universal additive invariant
  for `C` (`MappingConeInvariant.total`, `MappingConeInvariant.existsUnique_total`); hence
  `⨁_(H) K(C(H)) ≅ K(C)` (`ConeGroup.orbitTypeEquiv`).
* The pointed finite `G`-complexes form such a class (`PointedGSpace.isOrbitTypeClass_finite`).
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory unitInterval DirectSum

universe u v w

namespace TopComb

open PointedGSpace

/-! ### Invariants along functors -/

namespace MappingConeInvariant

variable {G : Type v} [Group G] {C : ObjectProperty (PointedGSpace.{u} G)} {A : Type w}
  [AddCommGroup A]

/-- The invariant `X ↦ k(Φ(X))` for a functor `Φ` which preserves homotopies and the sequences
`X → Y → C(f)`. -/
def precomp {G' : Type*} [Group G'] {C' : ObjectProperty (PointedGSpace G')}
    (K : MappingConeInvariant C' A) (Φ : PointedGSpace.{u} G ⥤ PointedGSpace G')
    (hΦ : ∀ X, C X → C' (Φ.obj X))
    (hh : ∀ {X Y : PointedGSpace.{u} G} {f f' : X ⟶ Y}, Homotopic f f' →
      Homotopic (Φ.map f) (Φ.map f'))
    (hs : ∀ {X Y : PointedGSpace.{u} G} (f : X ⟶ Y), C X → C Y →
      IsCofibrationSequence (Φ.map f) (Φ.map (coneIncl f))) : MappingConeInvariant C A :=
  have he : ∀ {X Y : PointedGSpace.{u} G} {e : X ⟶ Y}, IsHomotopyEquivalence e →
      IsHomotopyEquivalence (Φ.map e) := by
    rintro X Y e ⟨e', h₁, h₂⟩
    refine ⟨Φ.map e', ?_, ?_⟩
    · rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
      exact hh h₁
    · rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
      exact hh h₂
  { k := fun X => K.k ⟨Φ.obj X.obj, hΦ _ X.property⟩
    k_congr := by
      rintro X Y ⟨e, h⟩
      exact K.k_congr ⟨_, he h⟩
    k_sequence := by
      rintro X Y Z f p ⟨e, h, hp⟩
      obtain ⟨e', h', hp'⟩ := hs f X.property Y.property
      refine K.k_sequence (Φ.map f) (Φ.map p) ⟨e' ≫ Φ.map e, h'.comp (he h), ?_⟩
      rw [← Category.assoc]
      refine (hp'.comp (Homotopic.rfl' (f := Φ.map e))).trans ?_
      rw [← Functor.map_comp]
      exact hh hp }

/-- The difference of two invariants. -/
def sub (K K' : MappingConeInvariant C A) : MappingConeInvariant C A where
  k X := K.k X - K'.k X
  k_congr h := by rw [K.k_congr h, K'.k_congr h]
  k_sequence f p h := by
    have := congrArg₂ (· - ·) (K.k_sequence f p h) (K'.k_sequence f p h)
    rw [sub_self] at this
    rw [← this]
    abel

/-- The sum of a family of invariants which for every object has finitely many nonzero values. -/
def sum {ι : Type*} (K : ι → MappingConeInvariant C A)
    (hK : ∀ X, (Function.support fun i => (K i).k X).Finite) : MappingConeInvariant C A where
  k X := ∑ᶠ i, (K i).k X
  k_congr h := finsum_congr fun i => (K i).k_congr h
  k_sequence {X Y Z} f p h := by
    have hXY : (Function.support fun i => (K i).k X - (K i).k Y).Finite :=
      ((hK X).union (hK Y)).subset (Function.support_sub _ _)
    rw [← finsum_sub_distrib (hK X) (hK Y), ← finsum_add_distrib hXY (hK Z)]
    exact finsum_eq_zero_of_forall_eq_zero fun i => (K i).k_sequence f p h

end MappingConeInvariant

/-! ### The classes -/

namespace PointedGSpace

variable {G : Type v} [Group G] {X : PointedGSpace.{u} G}

/-- The types of the orbits of `X` apart from the base point. -/
def orbitTypes (X : PointedGSpace.{u} G) : Set (OrbitType G) :=
  {c | ∃ x : X, x ≠ X.pt ∧ orbitTypeOf G x = c}

/-- **The class `C(H)`** of the objects of `C` which, apart from the base point, have only orbits of
the type `c = (H)`. -/
def ofType (C : ObjectProperty (PointedGSpace.{u} G)) (c : OrbitType G) :
    ObjectProperty (PointedGSpace.{u} G) :=
  fun X => C X ∧ ∀ x : X, x ≠ X.pt → orbitTypeOf G x = c

/-- **A class of pointed `G`-complexes with finitely many orbit types** which with `X` contains the
parts `X_U` and `X/X_U`. -/
structure IsOrbitTypeClass [TopologicalSpace G] (C : ObjectProperty (PointedGSpace.{u} G)) :
    Prop where
  continuousSMul : ∀ {X : PointedGSpace.{u} G}, C X → ContinuousSMul G X
  isGComplex : ∀ {X : PointedGSpace.{u} G}, C X → isGComplex G X
  finite : ∀ {X : PointedGSpace.{u} G}, C X → (orbitTypes X).Finite
  part : ∀ (U : UpperSet (OrbitType G)) {X : PointedGSpace.{u} G}, C X → C (part U X)
  cut : ∀ (U : UpperSet (OrbitType G)) {X : PointedGSpace.{u} G}, C X → C (cut U X)

variable {U : UpperSet (OrbitType G)}

theorem orbitTypeOf_part (x : part U X) : orbitTypeOf G x = orbitTypeOf G x.1 :=
  congrArg OrbitType.mk (Subgroup.ext fun _ => Subtype.ext_iff)

theorem orbitTypeOf_cutMk {x : X} (hx : x ∉ partSet U X) :
    orbitTypeOf G ((map (cutMk U X)).1 x) = orbitTypeOf G x :=
  congrArg OrbitType.mk (Subgroup.ext fun _ =>
    ⟨fun h => ((Collapse.mk_eq_mk_iff hx).1 (Eq.symm h)).symm,
      fun h => congrArg (map (cutMk U X)).1 h⟩)

theorem orbitTypes_part : orbitTypes (part U X) = orbitTypes X ∩ U := by
  ext c
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : x.1 ≠ X.pt := fun h => hx (Subtype.ext h)
    rw [orbitTypeOf_part]
    exact ⟨⟨x.1, hx', rfl⟩, x.2.resolve_left hx'⟩
  · rintro ⟨⟨x, hx, rfl⟩, hU⟩
    exact ⟨⟨x, .inr hU⟩, fun h => hx (congrArg Subtype.val h), orbitTypeOf_part _⟩

theorem orbitTypes_cut : orbitTypes (cut U X) = orbitTypes X \ U := by
  ext c
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, rfl⟩ := cutMk_surjective z
    have hx : x ∉ partSet U X := fun h => hz (cutMk_eq_pt h)
    rw [orbitTypeOf_cutMk hx]
    exact ⟨⟨x, fun h => hx (.inl h), rfl⟩, fun h => hx (.inr h)⟩
  · rintro ⟨⟨x, hx, rfl⟩, hU⟩
    have hx' : x ∉ partSet U X := fun h => h.elim hx hU
    exact ⟨_, fun h => hx' (Collapse.mk_eq_pt_iff.1 h), orbitTypeOf_cutMk hx'⟩

theorem subsingleton_of_orbitTypes (h : orbitTypes X = ∅) : Subsingleton X := by
  have h' : ∀ x : X, x = X.pt := fun x => by
    by_contra hx
    exact h.subset ⟨x, hx, rfl⟩
  exact ⟨fun x y => (h' x).trans (h' y).symm⟩

theorem ofType_iff {C : ObjectProperty (PointedGSpace.{u} G)} {c : OrbitType G} :
    ofType C c X ↔ C X ∧ orbitTypes X ⊆ {c} :=
  and_congr_right fun _ => ⟨by
    rintro h _ ⟨x, hx, rfl⟩
    exact h x hx, fun h x hx => h ⟨x, hx, rfl⟩⟩

theorem orbitTypes_orbitPart (c : OrbitType G) :
    orbitTypes ((orbitPart c).obj X) = {d ∈ orbitTypes X | c ≤ d ∧ d ≤ c} := by
  refine orbitTypes_cut.trans ((congrArg (· \ _) orbitTypes_part).trans ?_)
  ext d
  exact ⟨fun h => ⟨h.1.1, h.1.2, not_not.1 fun h' => h.2 (lt_of_le_not_ge h.1.2 h')⟩,
    fun h => ⟨⟨h.1, h.2.1⟩, fun h' => (lt_iff_le_not_ge.1 h').2 h.2.2⟩⟩

/-- `X_U ≅ X` if all types of `X` belong to `U`. -/
def partIsoSelf (h : orbitTypes X ⊆ U) : part U X ≅ X :=
  have h' : ∀ x, x ∈ partSet U X := fun x => or_iff_not_imp_left.2 fun hx => h ⟨x, hx, rfl⟩
  { hom := partIncl U X
    inv := ⟨⟨⟨fun x => ⟨x, h' x⟩, continuous_id.subtype_mk _⟩, fun _ _ => rfl⟩, rfl⟩
    hom_inv_id := rfl
    inv_hom_id := rfl }

/-- `X ≅ X/X_U` if no type of `X` belongs to `U`. -/
def cutIsoSelf (h : Disjoint (orbitTypes X) (U : Set (OrbitType G))) : X ≅ cut U X where
  hom := cutMk U X
  inv := cutDesc (𝟙 X) fun x hx => by
    by_contra hx'
    exact disjoint_left.1 h ⟨x, hx', rfl⟩ (hx.resolve_left hx')
  hom_inv_id := rfl
  inv_hom_id := cut_hom_ext rfl

/-! ### Complexes -/

section Complexes

variable [TopologicalSpace G] [ContinuousSMul G X]

omit [ContinuousSMul G X] in
variable (U) in
/-- For a pointed `G`-complex `X` the part `X_U` is a subcomplex. -/
theorem isSubcomplex_partSet (K : RelGCWComplex G (univ : Set X) {X.pt}) :
    K.IsSubcomplex (partSet U X : Set X) {X.pt} := by
  have hpt : MulAction.stabilizer G X.pt = ⊤ := eq_top_iff.2 fun g _ => X.smul_pt g
  by_cases hU : OrbitType.mk (⊤ : Subgroup G) ∈ U
  · have hc : ({X.pt} ∩ RelGCWComplex.isotropyIn {L | OrbitType.mk L ∈ U} : Set X) = {X.pt} := by
      refine inter_eq_left.2 (singleton_subset_iff.2 ?_)
      change OrbitType.mk (MulAction.stabilizer G X.pt) ∈ U
      rwa [hpt]
    have h := K.isSubcomplex_isotropyIn (𝔉 := {L | OrbitType.mk L ∈ U})
      (fun H hH g => (congrArg (· ∈ U) (orbitType_mk_eq_mk_iff.2 ⟨g, rfl⟩)).mp hH)
      (fun H hH H' h => U.upper (orbitType_mk_le_mk_iff.2 ⟨1, by
        rintro _ ⟨x, hx, rfl⟩
        simpa using h hx⟩) hH) (hc.symm ▸ K.isClosed_base)
    rw [hc, univ_inter] at h
    convert h using 1
    ext x
    exact ⟨fun hx => hx.elim (fun h' => h' ▸ (inter_eq_left.1 hc) rfl) id, .inr⟩
  · have h : (partSet U X : Set X) = {X.pt} := by
      refine Subset.antisymm (fun x hx => hx.resolve_right fun h' => hU ?_)
        (singleton_subset_iff.2 (.inl rfl))
      exact U.upper (orbitType_mk_le_mk_iff.2 ⟨1, le_top⟩) h'
    rw [h]
    exact K.isSubcomplex_base

variable (U) in
/-- For a pointed `G`-complex `X` the inclusion `X_U ⊆ X` is a `G`-cofibration. -/
theorem isGCofibration_partSet (h : isGComplex G X) :
    IsGCofibration G (partSet U X : Set X) :=
  (isSubcomplex_partSet U h.some).rel.isGCofibration

omit [ContinuousSMul G X] in
/-- The isotropy groups of a pointed `G`-complex are closed. -/
theorem isClosed_orbitTypeOf [IsTopologicalGroup G] (h : isGComplex G X) {c : OrbitType G}
    (hc : c ∈ orbitTypes X) : ∃ o : ClosedOrbitType G, o.1 = c := by
  obtain ⟨x, hx, rfl⟩ := hc
  obtain ⟨K⟩ := h
  obtain ⟨n, hn⟩ := mem_iUnion.1 (K.iUnion_skeletonLT.symm ▸ mem_univ x)
  obtain h | ⟨m, -, j, hj⟩ := K.mem_base_or_exists_mem_openCell hn
  · exact (hx h).elim
  · exact ⟨.mk _ ((K.cells m).isClosed_isotropy j),
      (RelGCWComplex.Cells.type_eq_of_mem (p := ⟨m, j⟩) hj)⟩

end Complexes

end PointedGSpace

/-! ### The decomposition -/

section Decomposition

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {C : ObjectProperty (PointedGSpace.{u} G)} (hC : IsOrbitTypeClass C)
  {A : Type w} [AddCommGroup A]

include hC in
/-- `ρ_H(X)` belongs to `C(H)`. -/
theorem PointedGSpace.IsOrbitTypeClass.orbitPart (c : ClosedOrbitType G) {X : PointedGSpace.{u} G}
    (hX : C X) : ofType C c.1 ((PointedGSpace.orbitPart c.1).obj X) := by
  refine ofType_iff.2 ⟨hC.cut _ (hC.part _ hX), ?_⟩
  rw [orbitTypes_orbitPart]
  rintro d ⟨hd, h₁, h₂⟩
  have := hC.continuousSMul hX
  obtain ⟨o, rfl⟩ := isClosed_orbitTypeOf (hC.isGComplex hX) hd
  exact congrArg Subtype.val (ClosedOrbitType.antisymm h₂ h₁)

namespace MappingConeInvariant

/-- **The additive invariant `X ↦ k(ρ_H(X))`** for `C`, for an additive invariant `k` for
`C(H)`. -/
def orbitPart (c : ClosedOrbitType G) (K : MappingConeInvariant (ofType C c.1) A) :
    MappingConeInvariant C A :=
  (K.precomp (C := fun X => C X ∧ ofType C c.1 (cut (.Ioi c.1) X)) (cutFunctor (.Ioi c.1))
    (fun _ h => h.2) (Homotopic.cut _) fun f _ _ => isCofibrationSequence_cutFunctor f).precomp
      (partFunctor (.Ici c.1)) (fun _ h => ⟨hC.part _ h, hC.orbitPart c h⟩) (Homotopic.part _)
      fun f hX hY =>
        have := hC.continuousSMul hX
        have := hC.continuousSMul hY
        isCofibrationSequence_partFunctor f (isGCofibration_partSet _ (hC.isGComplex hX)).1
          (isGCofibration_partSet _ (hC.isGComplex hY)).1

theorem orbitPart_k (c : ClosedOrbitType G) (K : MappingConeInvariant (ofType C c.1) A)
    (X : C.FullSubcategory) : (K.orbitPart hC c).k X =
      K.k ⟨(PointedGSpace.orbitPart c.1).obj X.obj, hC.orbitPart c X.property⟩ := rfl

/-- `k(ρ_H(X)) = 0` if `X` has no orbits of type `G/H` apart from the base point. -/
theorem orbitPart_k_eq_zero (c : ClosedOrbitType G) (K : MappingConeInvariant (ofType C c.1) A)
    (X : C.FullSubcategory) (h : c.1 ∉ orbitTypes X.obj) : (K.orbitPart hC c).k X = 0 := by
  have : Subsingleton ((PointedGSpace.orbitPart c.1).obj X.obj) := by
    refine subsingleton_of_orbitTypes (subset_empty_iff.1 fun d hd => ?_)
    have h₁ := (ofType_iff.1 (hC.orbitPart c X.property)).2 hd
    rw [orbitTypes_orbitPart] at hd
    exact h ((mem_singleton_iff.1 h₁) ▸ hd.1)
  exact K.k_of_subsingleton ⟨(PointedGSpace.orbitPart c.1).obj X.obj, hC.orbitPart c X.property⟩

/-- `k(ρ_H(X)) = k(X)` for an object `X` of `C(H)`. -/
theorem orbitPart_k_ofType (c : ClosedOrbitType G) (K : MappingConeInvariant (ofType C c.1) A)
    (X : (ofType C c.1).FullSubcategory) :
    (K.orbitPart hC c).k ⟨X.obj, X.property.1⟩ = K.k X := by
  have hX := (ofType_iff.1 X.property).2
  have h₁ := partIsoSelf (U := .Ici c.1) (X := X.obj) fun d hd =>
    (mem_singleton_iff.1 (hX hd)).ge
  have h₂ := cutIsoSelf (U := .Ioi c.1) (X := part (.Ici c.1) X.obj) (by
    rw [orbitTypes_part]
    refine disjoint_left.2 fun d hd hd' => ?_
    exact lt_irrefl _ ((mem_singleton_iff.1 (hX hd.1)) ▸ hd' : c.1 < c.1))
  exact K.k_congr ((HomotopyEquivalent.of_iso h₂).symm.trans (.of_iso h₁))

include hC in
/-- **An additive invariant which vanishes on the classes `C(H)` is zero.** The proof is by
induction on the number of orbit types: for a minimal type `c` of `X`, the space `X/X_U` for the set
`U` of the types not below `c` has only orbits of type `c`, and `X_U` has fewer types than `X`. -/
theorem eq_zero_of_ofType (K : MappingConeInvariant C A)
    (hK : ∀ (c : ClosedOrbitType G) (X : (ofType C c.1).FullSubcategory),
      K.k ⟨X.obj, X.property.1⟩ = 0) (X : C.FullSubcategory) : K.k X = 0 := by
  induction hn : (orbitTypes X.obj).ncard using Nat.strong_induction_on generalizing X with
  | _ n ih =>
    have hf := hC.finite X.property
    have := hC.continuousSMul X.property
    have hG := hC.isGComplex X.property
    obtain he | hne := (orbitTypes X.obj).eq_empty_or_nonempty
    · have := subsingleton_of_orbitTypes he
      exact K.k_of_subsingleton X
    obtain ⟨c, hc⟩ := hf.exists_minimal hne
    obtain ⟨o, rfl⟩ := isClosed_orbitTypeOf hG hc.1
    let U : UpperSet (OrbitType G) := ⟨{d | ¬ d ≤ o.1}, fun d d' h hd hd' => hd (h.trans hd')⟩
    have h₁ : K.k ⟨part U X.obj, hC.part U X.property⟩ = 0 := by
      refine ih _ ?_ _ rfl
      rw [← hn]
      refine ncard_lt_ncard ?_ hf
      change orbitTypes (part U X.obj) ⊂ _
      rw [orbitTypes_part]
      exact ⟨inter_subset_left, fun h => (h hc.1).2 le_rfl⟩
    have h₂ : K.k ⟨cut U X.obj, hC.cut U X.property⟩ = 0 := by
      refine hK o ⟨cut U X.obj, ofType_iff.2 ⟨hC.cut U X.property, ?_⟩⟩
      rw [orbitTypes_cut]
      rintro d ⟨hd, hd'⟩
      have hd' : d ≤ o.1 := not_not.1 hd'
      obtain ⟨p, rfl⟩ := isClosed_orbitTypeOf hG hd
      exact congrArg Subtype.val (ClosedOrbitType.antisymm hd' (hc.2 hd hd'))
    have h := K.k_sequence (X := ⟨part U X.obj, hC.part U X.property⟩) (Y := X)
      (Z := ⟨cut U X.obj, hC.cut U X.property⟩) _ _
        (isCofibrationSequence_part (isGCofibration_partSet U hG))
    rwa [h₁, h₂, zero_sub, add_zero, neg_eq_zero] at h

open scoped Classical in
/-- **The additive invariant `k(X) = (k_H(ρ_H(X)) | (H))`** with values in the direct sum of the
groups `K(C(H))` over the conjugacy classes of closed subgroups. -/
def total : MappingConeInvariant C (⨁ c : ClosedOrbitType G, ConeGroup (ofType C c.1)) :=
  sum (fun c => ((ConeGroup.univ (ofType C c.1)).orbitPart hC c).comp
    (DirectSum.of (fun c : ClosedOrbitType G => ConeGroup (ofType C c.1)) c)) fun X => by
      refine ((hC.finite X.property).preimage (Subtype.val_injective.injOn)).subset fun c hc => ?_
      by_contra h
      refine hc ?_
      change DirectSum.of (fun c : ClosedOrbitType G => ConeGroup (ofType C c.1)) c
        (((ConeGroup.univ (ofType C c.1)).orbitPart hC c).k X) = 0
      rw [orbitPart_k_eq_zero hC c _ X h, map_zero]

/-- The component of `k(X)` in `K(C(H))` is `k_H(ρ_H(X))`. -/
theorem total_k_apply (X : C.FullSubcategory) (c : ClosedOrbitType G) :
    (total hC).k X c = (ConeGroup.univ (ofType C c.1)).k
      ⟨(PointedGSpace.orbitPart c.1).obj X.obj, hC.orbitPart c X.property⟩ := by
  classical
  have hfin : (Function.support fun c : ClosedOrbitType G =>
      DirectSum.of (fun c : ClosedOrbitType G => ConeGroup (ofType C c.1)) c
        (((ConeGroup.univ (ofType C c.1)).orbitPart hC c).k X)).Finite := by
    refine ((hC.finite X.property).preimage (Subtype.val_injective.injOn)).subset fun d hd => ?_
    by_contra h
    exact hd ((congrArg _ (orbitPart_k_eq_zero hC d _ X h)).trans (map_zero _))
  have h : (total hC).k X = ∑ᶠ d : ClosedOrbitType G,
      DirectSum.of (fun c : ClosedOrbitType G => ConeGroup (ofType C c.1)) d
        (((ConeGroup.univ (ofType C d.1)).orbitPart hC d).k X) := rfl
  let π : (⨁ c : ClosedOrbitType G, ConeGroup (ofType C c.1)) →+ ConeGroup (ofType C c.1) :=
    DFinsupp.evalAddMonoidHom c
  change π ((total hC).k X) = _
  rw [h, π.map_finsum hfin, finsum_eq_single _ c fun d hd => ?_]
  · exact DirectSum.of_eq_same _ _
  · exact DirectSum.of_eq_of_ne _ _ _ hd.symm

open scoped Classical in
/-- For an object `X` of `C(H)`, `k(X)` is the class `k_H(X)` in the summand `K(C(H))`. -/
theorem total_k_ofType (c : ClosedOrbitType G) (X : (ofType C c.1).FullSubcategory) :
    (total hC).k ⟨X.obj, X.property.1⟩ =
      DirectSum.of (fun c : ClosedOrbitType G => ConeGroup (ofType C c.1)) c
        ((ConeGroup.univ (ofType C c.1)).k X) := by
  let ι := DirectSum.of (fun c : ClosedOrbitType G => ConeGroup (ofType C c.1))
  refine (finsum_eq_single _ c fun d hd => ?_).trans
    (congrArg (ι c) (orbitPart_k_ofType hC c (ConeGroup.univ _) X))
  refine (congrArg (ι d) (orbitPart_k_eq_zero hC d (ConeGroup.univ _) _ fun h => hd ?_)).trans
    (map_zero _)
  exact Subtype.ext ((ofType_iff.1 X.property).2 h)

open scoped Classical in
/-- An additive invariant `b` for `C` is `∑ b(ρ_H(X))`. -/
theorem toAddMonoid_total (K : MappingConeInvariant C A) (X : C.FullSubcategory) :
    DirectSum.toAddMonoid (fun c : ClosedOrbitType G =>
      ConeGroup.lift (K.restrict fun X (h : ofType C c.1 X) => h.1)) ((total hC).k X) = K.k X := by
  refine sub_eq_zero.1 ?_
  refine eq_zero_of_ofType hC (((total hC).comp _).sub K) (fun c Y => sub_eq_zero.2 ?_) X
  change DirectSum.toAddMonoid _ ((total hC).k ⟨Y.obj, Y.property.1⟩) = _
  rw [total_k_ofType hC c Y]
  rw [DirectSum.toAddMonoid_of, ConeGroup.lift_univ]
  rfl

/-- **The universal property of `(⨁ K(C(H)), k)`** (tom Dieck IV(1.34), Exercise 8): every additive
invariant for `C` is `φ ∘ k` for a unique homomorphism `φ`. -/
theorem existsUnique_total (K : MappingConeInvariant C A) :
    ∃! φ : (⨁ c : ClosedOrbitType G, ConeGroup (ofType C c.1)) →+ A,
      ∀ X, φ ((total hC).k X) = K.k X := by
  classical
  refine ⟨_, toAddMonoid_total hC K, fun ψ hψ => ?_⟩
  refine DirectSum.addHom_ext' fun c => ConeGroup.hom_ext fun X => ?_
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, ← total_k_ofType hC c X, hψ,
    toAddMonoid_total]

end MappingConeInvariant

open scoped Classical in
/-- **`⨁_(H) K(C(H)) ≅ K(C)`**, induced by the inclusions of the classes `C(H)`; the inverse is
`k(X) ↦ (k_H(ρ_H(X)) | (H))`. -/
def ConeGroup.orbitTypeEquiv :
    (⨁ c : ClosedOrbitType G, ConeGroup (ofType C c.1)) ≃+ ConeGroup C :=
  AddMonoidHom.toAddEquiv
    (DirectSum.toAddMonoid fun c => ConeGroup.inclusion fun _ h => h.1)
    (ConeGroup.lift (MappingConeInvariant.total hC))
    (DirectSum.addHom_ext' fun c => ConeGroup.hom_ext fun X => by
      rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, DirectSum.toAddMonoid_of,
        ConeGroup.inclusion_univ, ConeGroup.lift_univ, MappingConeInvariant.total_k_ofType]
      rfl)
    (ConeGroup.hom_ext fun X => by
      rw [AddMonoidHom.comp_apply, ConeGroup.lift_univ]
      exact MappingConeInvariant.toAddMonoid_total hC (ConeGroup.univ C) X)

end Decomposition

/-! ### Finite complexes -/

section Finite

variable {G : Type u} [Group G] [TopologicalSpace G]

variable (G) in
/-- **The pointed finite `G`-complexes**: the pointed `G`-spaces which admit the structure of a
pointed `G`-complex with finitely many cells. -/
def PointedGSpace.isFiniteGComplex : ObjectProperty (PointedGSpace.{u} G) :=
  fun X => ∃ X' : PointedFiniteGComplex G, X = ⟨X'.space, X'.pt, X'.smul_pt⟩

/-- The pointed finite `G`-complexes are closed under the parts `X_U` and `X/X_U`. -/
theorem PointedGSpace.isOrbitTypeClass_finite [LocallyCompactSpace G] :
    IsOrbitTypeClass (isFiniteGComplex G) where
  continuousSMul := by
    rintro _ ⟨X, rfl⟩
    exact X.space.cont
  isGComplex := by
    rintro _ ⟨X, rfl⟩
    exact ⟨X.complex⟩
  finite := by
    rintro _ ⟨X, rfl⟩
    refine (finite_range fun p : X.complex.Cells => p.type).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨n, hn⟩ := mem_iUnion.1 (X.complex.iUnion_skeletonLT.symm ▸ mem_univ x)
    obtain h | ⟨m, -, j, hj⟩ := X.complex.mem_base_or_exists_mem_openCell hn
    · exact (hx h).elim
    · exact ⟨⟨m, j⟩, RelGCWComplex.Cells.type_eq_of_mem (p := ⟨m, j⟩) hj⟩
  part := by
    rintro U _ ⟨X, rfl⟩
    have : ContinuousSMul G (⟨X.space, X.pt, X.smul_pt⟩ : PointedGSpace G) := X.space.cont
    exact ⟨PointedFiniteGComplex.sub (isSubcomplex_partSet U
      (X := ⟨X.space, X.pt, X.smul_pt⟩) X.complex), rfl⟩
  cut := by
    rintro U _ ⟨X, rfl⟩
    have : ContinuousSMul G (⟨X.space, X.pt, X.smul_pt⟩ : PointedGSpace G) := X.space.cont
    exact ⟨PointedFiniteGComplex.quot (isSubcomplex_partSet U
      (X := ⟨X.space, X.pt, X.smul_pt⟩) X.complex), rfl⟩

end Finite

end TopComb
