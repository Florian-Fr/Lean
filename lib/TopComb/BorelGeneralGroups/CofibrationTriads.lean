module

public import TopComb.BorelGeneralGroups.Excision
public import TopComb.EquivariantHomotopy.RelativeHomotopySets.CofibrationDeformation
public import TopComb.EquivariantHomotopy.RepresentationHomotopyGroups.RepresentationExcision
public import TopComb.InvolutionPairs.Subcomplexes

/-!
# Excisive triads of closed subsets and of subcomplexes

Let `A` and `B` be invariant subsets of a `G`-space `X`, closed in `D = A ∪ B`, such that
`A ∩ B ⊆ A` is a `G`-cofibration. Then the pair `A_G`, `B_G` is excisive for `D_G`, and the relative
products `H*_G(X, A) × H*_G(X, B) → H*_G(X, A ∪ B)` of `TopComb.JoinBorel.relativeCup` are defined.
In particular this holds for subcomplexes of a `G`-complex, as stated in T. tom Dieck,
*Transformation Groups*, de Gruyter 1987, III.(1.5).

* `TopComb.JoinBorel.isExcisive_of_isGCofibration`: the criterion for closed subsets;
* `TopComb.JoinBorel.isExcisive_of_isSubcomplex`: subcomplexes of a `G`-complex;
* `TopComb.JoinBorel.isExcisiveTriple_of_isSubcomplex`: the condition for associativity.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology MulAction TauCeti TopCat unitInterval

namespace TopComb.JoinBorel

variable {G : Type} [Group G] [TopologicalSpace G] {X : Type} [TopologicalSpace X] [MulAction G X]

section Topology

variable [IsTopologicalGroup G] [ContinuousSMul G X]

omit [IsTopologicalGroup G] [ContinuousSMul G X] in
/-- The factorization of `A_G → X_G` through `D_G` for `A ⊆ D`. -/
theorem incl_comp_induced_inclOfLE {A D : SubMulAction G X} (h : A ≤ D) (z : Space G A) :
    incl D (induced (subMulActionInclOfLE h) z) = incl A z :=
  Quotient.inductionOn z fun _ ↦ rfl

omit [IsTopologicalGroup G] [ContinuousSMul G X] in
/-- The image of `A_G` in `D_G` for `A ⊆ D`. -/
theorem range_induced_inclOfLE {A D : SubMulAction G X} (h : A ≤ D) :
    range (induced (subMulActionInclOfLE h)) = incl D ⁻¹' subspaceRange A := by
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, (incl_comp_induced_inclOfLE h y).symm⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, injective_incl D ((incl_comp_induced_inclOfLE h y).trans hy)⟩

/-- For `A ⊆ D` the space `A_G` is a subspace of `D_G`. -/
theorem isEmbedding_induced_inclOfLE {A D : SubMulAction G X} (h : A ≤ D) :
    IsEmbedding (induced (subMulActionInclOfLE h)) := by
  refine IsEmbedding.of_comp (map_continuous _) (map_continuous (incl D)) ?_
  convert isEmbedding_incl A using 1
  exact funext (incl_comp_induced_inclOfLE h)

end Topology

section Deformation

variable {A B D : SubMulAction G X} {k : Type} [CommRing k]

omit [TopologicalSpace G] in
/-- The extension to `D = A ∪ B` of a homotopy of the identity of `A` relative to `A ∩ B` by the
identity of `B`. -/
theorem exists_homotopy_extend (hD : (D : Set X) = (A : Set X) ∪ B)
    (hA : IsClosed (Subtype.val ⁻¹' (A : Set X) : Set D))
    (hB : IsClosed (Subtype.val ⁻¹' (B : Set X) : Set D)) (H : C(I × A, A))
    (hH : ∀ t (x : A), x.1 ∈ B → H (t, x) = x) :
    ∃ K : C(I × D, D), (∀ t (x : D) (hx : x.1 ∈ A), (K (t, x)).1 = H (t, ⟨x.1, hx⟩)) ∧
      ∀ t (x : D), x.1 ∈ B → K (t, x) = x := by
  classical
  have hAD : ∀ x : A, x.1 ∈ D := fun x ↦ (Set.ext_iff.1 hD x.1).2 (.inl x.2)
  let K : I × D → D := fun p ↦ if hx : p.2.1 ∈ A then ⟨H (p.1, ⟨p.2.1, hx⟩), hAD _⟩ else p.2
  have hKA (t : I) (x : D) (hx : x.1 ∈ A) : K (t, x) = ⟨H (t, ⟨x.1, hx⟩), hAD _⟩ := dite_eq_left hx
  have hKB (t : I) (x : D) (hx : x.1 ∈ B) : K (t, x) = x := by
    by_cases h : x.1 ∈ A
    · rw [hKA t x h]
      exact Subtype.ext (show (H (t, ⟨x.1, h⟩)).1 = x.1 from congrArg Subtype.val (hH t _ hx))
    · exact dite_eq_right h
  let SA : Set (I × D) := Prod.snd ⁻¹' (Subtype.val ⁻¹' (A : Set X))
  let SB : Set (I × D) := Prod.snd ⁻¹' (Subtype.val ⁻¹' (B : Set X))
  have h₁ : ContinuousOn K SA := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.congr (f := fun p : SA ↦ (⟨H (p.1.1, ⟨p.1.2.1, p.2⟩), hAD _⟩ : D))
      (by fun_prop) fun p ↦ (hKA p.1.1 p.1.2 p.2).symm
  have h₂ : ContinuousOn K SB := continuous_snd.continuousOn.congr fun p hp ↦ hKB p.1 p.2 hp
  have hc : ContinuousOn K (SA ∪ SB) :=
    h₁.union_of_isClosed h₂ (hA.preimage continuous_snd) (hB.preimage continuous_snd)
  have hu : SA ∪ SB = univ := eq_univ_of_forall fun p ↦ (Set.ext_iff.1 hD p.2.1).1 p.2.2
  rw [hu] at hc
  exact ⟨⟨K, continuousOn_univ.1 hc⟩, fun t x hx ↦ congrArg Subtype.val (hKA t x hx), hKB⟩

variable [IsTopologicalGroup G] [ContinuousSMul G X]

/-- **Closed triads**: let `D = A ∪ B` with `A` and `B` closed in `D`, and let `A ∩ B ⊆ A` be a
`G`-cofibration. Then the triad is excisive. -/
theorem isExcisive_of_isGCofibration (hD : (D : Set X) = (A : Set X) ∪ B)
    (hA : IsClosed (Subtype.val ⁻¹' (A : Set X) : Set D))
    (hB : IsClosed (Subtype.val ⁻¹' (B : Set X) : Set D))
    (h : IsGCofibration G (Subtype.val ⁻¹' (B : Set X) : Set A)) : IsExcisive k A B D := by
  obtain ⟨H, w, hHG, hw, h0, hfix, hw0, h1⟩ := h.exists_invariant_deformation
  obtain ⟨K, hKA, hKB⟩ := exists_homotopy_extend hD hA hB H fun t x hx ↦ hfix t x hx
  have hAD : A ≤ D := fun x hx ↦ (Set.ext_iff.1 hD x).2 (.inl hx)
  have hBD : B ≤ D := fun x hx ↦ (Set.ext_iff.1 hD x).2 (.inr hx)
  have hm (x : D) : x.1 ∈ A ∨ x.1 ∈ B := (Set.ext_iff.1 hD x.1).1 x.2
  have hKG (t : I) (g : G) (x : D) : K (t, g • x) = g • K (t, x) := by
    rcases hm x with hx | hx
    · refine Subtype.ext ((hKA t (g • x) (A.smul_mem g hx)).trans (Eq.trans ?_
        (congrArg (g • ·) (hKA t x hx).symm)))
      exact congrArg Subtype.val (hHG g t ⟨x.1, hx⟩)
    · rw [hKB t (g • x) (B.smul_mem g hx), hKB t x hx]
  have hK0 (x : D) : K (0, x) = x := by
    rcases hm x with hx | hx
    · exact Subtype.ext ((hKA 0 x hx).trans (congrArg Subtype.val (h0 ⟨x.1, hx⟩)))
    · exact hKB 0 x hx
  -- The neighbourhood of `B`.
  let N : SubMulAction G D :=
    { carrier := {x | ∀ hx : x.1 ∈ A, w ⟨x.1, hx⟩ < 1}
      smul_mem' := fun g x hx hgx ↦ by
        have hx' : x.1 ∈ A := by
          have := A.smul_mem g⁻¹ hgx
          rwa [SetLike.val_smul, inv_smul_smul] at this
        exact lt_of_eq_of_lt (hw g ⟨x.1, hx'⟩) (hx hx') }
  have hN : IsOpen (N : Set D) := by
    have hc : IsClosed {x : A | w x = 1} := isClosed_eq w.continuous continuous_const
    have hi : IsClosedEmbedding (fun x : A ↦ (⟨x.1, hAD x.2⟩ : D)) :=
      ⟨IsEmbedding.inclusion (s := (A : Set X)) (t := (D : Set X)) hAD, by
        convert hA using 1
        ext x
        exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x.1, hx⟩, rfl⟩⟩⟩
    convert (hi.isClosedMap _ hc).isOpen_compl using 1
    ext x
    refine ⟨fun hx ⟨y, hy, hyx⟩ ↦ ?_, fun hx hxA ↦ lt_of_le_of_ne unitInterval.le_one' fun he ↦
      hx ⟨⟨x.1, hxA⟩, he, rfl⟩⟩
    subst hyx
    exact (hx y.2).ne hy
  have hBN : traceIn D B ≤ N := fun x hx hxA ↦
    lt_of_eq_of_lt ((hw0 ⟨x.1, hxA⟩).2 hx) zero_lt_one
  -- The end of the homotopy.
  let r : C(D, D) := ⟨fun x ↦ K (1, x), by fun_prop⟩
  let H' : (ContinuousMap.id D).Homotopy r := ⟨K, hK0, fun _ ↦ rfl⟩
  obtain ⟨F, hF, -⟩ := exists_homotopy_change (ContinuousMonoidHom.id G) (X := D) (Y := D)
    (fun _ _ ↦ rfl) (fun g x ↦ hKG 1 g x) H' hKG
  let f : of (Space G A) ⟶ of (Space G D) := ofHom (induced (subMulActionInclOfLE hAD))
  have hfr (z : MilnorJoin G × D) : (Quotient.mk _ z : Space G D) ∈ range f ↔ z.2.1 ∈ A := by
    refine (Set.ext_iff.1 (range_induced_inclOfLE hAD) _).trans ?_
    rw [preimage_incl_subspaceRange]
    exact mk_mem_range_incl (traceIn D A) z
  have hid : change (ContinuousMonoidHom.id G) (ContinuousMap.id D) (fun _ _ ↦ rfl) =
      (𝟙 (of (Space G D)) : _ ⟶ _).hom :=
    ContinuousMap.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl
  let ρ : of (Space G D) ⟶ of (Space G D) :=
    ofHom (change (ContinuousMonoidHom.id G) r fun g x ↦ hKG 1 g x)
  let F' : (𝟙 (of (Space G D)) : _ ⟶ _).hom.Homotopy ρ.hom := F.cast hid rfl
  refine isExcisiveFamily_pair_of_embeddings (ModuleCat.of k k) f (ofHom (incl D))
    (isEmbedding_induced_inclOfLE hAD) (isEmbedding_incl D) (B := subspaceRange (traceIn D B))
    ?_ ?_ rfl fun n ↦ ?_
  · exact congrArg range (funext fun z ↦ (incl_comp_induced_inclOfLE hAD z).symm)
  · rw [← preimage_incl_subspaceRange]
    exact (image_preimage_eq_of_subset (subspaceRange_mono hBD)).symm
  · refine isIso_singularHomologyMap_of_deformation f (isEmbedding_induced_inclOfLE hAD)
      (isClosed_subspaceRange (A := traceIn D B) hB) (isOpen_subspaceRange hN)
      (subspaceRange_mono hBN) (eq_univ_of_forall fun z ↦ ?_) F' (fun t z hz ↦ ?_) (fun t y ↦ ?_)
      (fun z hz ↦ ?_) (ModuleCat.of k k) n
    · induction z using Quotient.inductionOn with | _ z
      exact (hm z.2).imp (hfr z).2 (mk_mem_range_incl (traceIn D B) z).2
    · induction z using Quotient.inductionOn with | _ z
      have hz' : z.2.1 ∈ B := (mk_mem_range_incl (traceIn D B) z).1 hz
      refine mem_of_eq_of_mem (hF t z) ((mk_mem_range_incl (traceIn D B) _).2 ?_)
      exact show (K (t, z.2)).1 ∈ B from mem_of_eq_of_mem (congrArg Subtype.val (hKB t z.2 hz')) hz'
    · induction y using Quotient.inductionOn with | _ y
      refine mem_of_eq_of_mem (hF t (y.1, ⟨y.2.1, hAD y.2.2⟩)) ((hfr _).2 ?_)
      exact mem_of_eq_of_mem (hKA t ⟨y.2.1, hAD y.2.2⟩ y.2.2) (H (t, _)).2
    · induction z using Quotient.inductionOn with | _ z
      have hz' : z.2 ∈ N := (mk_mem_range_incl N z).1 hz
      refine (mk_mem_range_incl (traceIn D B) _).2 ?_
      rcases hm z.2 with hx | hx
      · exact show (K (1, z.2)).1 ∈ B from mem_of_eq_of_mem (hKA 1 z.2 hx)
          (h1 1 _ unitInterval.le_one' (hz' hx))
      · exact show (K (1, z.2)).1 ∈ B from mem_of_eq_of_mem (congrArg Subtype.val (hKB 1 z.2 hx)) hx

end Deformation

/-! ### Three subsets -/

section Triple

variable [IsTopologicalGroup G] [ContinuousSMul G X] {A B C D E : SubMulAction G X} {k : Type}
  [CommRing k]

/-- **Three subsets**: let `(A, B)` be excisive for `E`, let `(E, C)` be excisive for `D`, and let
the traces of `A` and `B` on the `G`-space `C` be excisive for the trace of `E`. Then `A`, `B`, `C`
satisfy the condition of `TopComb.JoinBorel.relativeCup_assoc`. -/
theorem isExcisiveTriple_of_isExcisive (h₁ : IsExcisive k A B E) (h₂ : IsExcisive k E C D)
    (h₃ : IsExcisive k (traceIn C A) (traceIn C B) (traceIn C E)) :
    IsExcisiveTriple k A B C D := by
  refine isExcisiveFamily_triple h₁ h₂ ?_
  let e : of (Space G C) ≃ₜ of (subspaceRange C) := (isEmbedding_incl C).toHomeomorph
  have he (F : SubMulAction G X) :
      (e ⁻¹' (Subtype.val ⁻¹' subspaceRange F) : Set (of (Space G C))) =
        subspaceRange (traceIn C F) := preimage_incl_subspaceRange C F
  refine IsExcisiveFamily.of_homeomorph e ?_
  rw [he E]
  exact IsExcisiveFamily.reindex h₃ _ id
    (Fin.forall_fin_two.2 ⟨(he A).symm.subset, (he B).symm.subset⟩) id
    (Fin.forall_fin_two.2 ⟨(he A).subset, (he B).subset⟩)

end Triple

section Homeomorph

variable {Y : Type} [TopologicalSpace Y] [MulAction G Y]

/-- The preimage of a `G`-cofibration under an equivariant homeomorphism is a `G`-cofibration. -/
theorem isGCofibration_preimage_homeomorph (e : X ≃ₜ Y) (he : ∀ (g : G) x, e (g • x) = g • e x)
    {A : Set Y} (h : IsGCofibration G A) : IsGCofibration G (e ⁻¹' A) := by
  have he' (g : G) (y : Y) : e.symm (g • y) = g • e.symm y :=
    e.injective (by rw [e.apply_symm_apply, he, e.apply_symm_apply])
  refine ⟨h.1.preimage e.continuous, fun g x hx ↦ ?_, fun Z _ _ _ f φ hf hφ hG h0 ↦ ?_⟩
  · rw [mem_preimage, he]
    exact h.2.1 g _ hx
  · have hs {a : Y} (ha : a ∈ A) : e.symm a ∈ e ⁻¹' A := by rwa [mem_preimage, e.apply_symm_apply]
    obtain ⟨Φ, h₁, h₂, h₃⟩ := h.2.2 Z (f.comp (e.symm : C(Y, X))) (fun p ↦ φ (p.1, e.symm p.2))
      (fun g y ↦ (congrArg f (he' g y)).trans (hf g _))
      (hφ.comp (by fun_prop) fun p hp ↦ ⟨mem_univ _, hs hp.2⟩)
      (fun g t a ha ↦ (congrArg (fun x ↦ φ (t, x)) (he' g a)).trans (hG g t _ (hs ha)))
      fun a ha ↦ h0 _ (hs ha)
    refine ⟨Φ.comp ((ContinuousMap.id I).prodMap (e : C(X, Y))), fun g t x ↦ ?_, fun x ↦ ?_,
      fun t a ha ↦ ?_⟩
    · exact (congrArg (fun y ↦ Φ (t, y)) (he g x)).trans (h₁ g t _)
    · exact (h₂ (e x)).trans (congrArg f (e.symm_apply_apply x))
    · exact (h₃ t (e a) ha).trans (congrArg (fun x ↦ φ (t, x)) (e.symm_apply_apply a))

end Homeomorph

/-! ### Subcomplexes -/

section Complexes

variable [IsTopologicalGroup G] [ContinuousSMul G X] {A B C : SubMulAction G X} {k : Type}
  [CommRing k]

/-- **Subcomplexes**: for subcomplexes `A` and `B` of a `G`-complex `X` the triad `(X; A, B)` is
excisive for Borel cohomology (T. tom Dieck, *Transformation Groups*, III.(1.5)). -/
theorem isExcisive_of_isSubcomplex (K : GCWComplex G (univ : Set X))
    (hA : K.IsSubcomplex (A : Set X) ∅) (hB : K.IsSubcomplex (B : Set X) ∅) :
    IsExcisive k A B (A ⊔ B) := by
  refine isExcisive_of_isGCofibration rfl (hA.isClosed.preimage continuous_subtype_val)
    (hB.isClosed.preimage continuous_subtype_val) ?_
  convert (hA.relInter hB).isGCofibration_subtype using 1
  ext x
  exact ⟨fun hx ↦ ⟨x.2, hx⟩, fun hx ↦ hx.2⟩

/-- **Three subcomplexes** of a `G`-complex satisfy the condition for the associativity of the
relative products. -/
theorem isExcisiveTriple_of_isSubcomplex (K : GCWComplex G (univ : Set X))
    (hA : K.IsSubcomplex (A : Set X) ∅) (hB : K.IsSubcomplex (B : Set X) ∅)
    (hC : K.IsSubcomplex (C : Set X) ∅) : IsExcisiveTriple k A B C (A ⊔ B ⊔ C) := by
  refine isExcisiveTriple_of_isExcisive (isExcisive_of_isSubcomplex K hA hB)
    (isExcisive_of_isSubcomplex K (hA.union hB) hC) ?_
  refine isExcisive_of_isGCofibration rfl
    ((hA.isClosed.preimage continuous_subtype_val).preimage continuous_subtype_val)
    ((hB.isClosed.preimage continuous_subtype_val).preimage continuous_subtype_val) ?_
  -- The cofibration `A ∩ C ∩ B ⊆ A ∩ C`.
  let F : SubMulAction G X := A ⊓ C
  have hF : K.IsSubcomplex (F : Set X) ∅ := hA.inter hC
  let e : traceIn C A ≃ₜ F :=
    { toFun := fun x ↦ ⟨x.1.1, x.2, x.1.2⟩
      invFun := fun x ↦ ⟨⟨x.1, x.2.2⟩, x.2.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  convert isGCofibration_preimage_homeomorph e (fun _ _ ↦ rfl)
    (hF.relInter hB).isGCofibration_subtype using 1
  ext x
  exact ⟨fun hx ↦ ⟨⟨x.2, x.1.2⟩, hx⟩, fun hx ↦ hx.2⟩

end Complexes

end TopComb.JoinBorel
