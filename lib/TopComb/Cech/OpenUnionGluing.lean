module

public import TopComb.Cech.CupProduct
public import TopComb.Cech.OpenUnionAdditivity

/-!
# Gluing of Čech classes on disjoint unions of open sets

Let a space `Z` be the union of a family of pairwise disjoint open sets `U s`, of any cardinality.
For every family of classes `y s ∈ Ȟⁿ(U s, Q ∩ U s; M)` there is a class of `Ȟⁿ(Z, Q; M)` with
these restrictions (`TopComb.Cech.exists_forall_restrict_open_eq`). With
`TopComb.Cech.eq_zero_of_forall_restrict_open` this is the additivity of Čech cohomology,
`Ȟⁿ(Z, Q; M) ≅ ∏ Ȟⁿ(U s, Q ∩ U s; M)`.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory AbstractSimplicialComplex Finsupp
open TauCeti TauCeti.ChainComplex

-- the decidable equality of a subtype is the one of its linear order
attribute [-instance] Subtype.instDecidableEq

namespace TopComb.Smith

universe u v

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {R : Type v} [CommRing R] {n : ℕ}
  {J : Type*} {W : J → Set ι} (hW : ∀ s ∈ K, s ∉ L → ∃ j, (↑s : Set ι) ⊆ W j)
  (hWW : ∀ j j', j ≠ j' → ∀ s ∈ K, (↑s : Set ι) ⊆ W j → (↑s : Set ι) ⊆ W j' → s ∈ L)
  {M : ModuleCat.{max u v} R}

include hW hWW in
/-- **Gluing in the cohomology of simplicial pairs**: if every simplex of `K` outside `L` has its
vertices in one of the sets `W j`, and a simplex with vertices in two of them lies in `L`, then
every family of classes of the pairs `(K|W j, L|W j)` is the family of restrictions of a class of
`(K, L)`. -/
theorem exists_forall_restrict_family_eq
    (y : ∀ j, relCohomology (K.restrict (W j)) (L.restrict (W j)) R M n) :
    ∃ x : relCohomology K L R M n, ∀ j, (cohomologyMap (relChainComplexMap R
      (restrictIncl K (W j)) (restrictIncl_mapsTo (W j))) M n).hom x = y j := by
  choose a ha using fun j => HomologicalComplex.moduleCat_homologyπ_surjective _ n (y j)
  let c : ∀ j, (relChainComplex (K.restrict (W j)) (L.restrict (W j)) R).X n ⟶ M := fun j =>
    (relCochainComplex (K.restrict (W j)) (L.restrict (W j)) R M).iCycles n (a j)
  have hc : ∀ j, cochainHom (c j) ∘ₗ RelChain.boundary R n = 0 := fun j =>
    (cochainHom_d_comp (c j)).symm.trans
      (congrArg cochainHom (d_comp_linearYonedaObj_iCycles _ _ _))
  let g : (relChainComplex K L R).X n ⟶ M :=
    ModuleCat.ofHom (glueCochain hW fun j => cochainHom (c j))
  have hg : ∀ j, (relChainComplexMap R (restrictIncl K (W j)) (restrictIncl_mapsTo (W j))).f n ≫ g =
      c j := fun j => by
    have h₁ := cochainHom_map_comp (R := R) (restrictIncl K (W j)) (restrictIncl_mapsTo (W j)) g
    refine ModuleCat.hom_ext (h₁.trans (LinearMap.ext fun x => ?_))
    exact glueCochain_restrictChainMap hW hWW (fun j => cochainHom (c j)) j x
  have hdg : (relChainComplex K L R).d (n + 1) n ≫ g = 0 := by
    refine ModuleCat.hom_ext (relChain_hom_ext (fun j x => ?_) hW)
    refine (LinearMap.congr_fun (cochainHom_d_comp (K := K) (L := L) g) _).trans ?_
    rw [LinearMap.comp_apply, boundary_restrictChainMap]
    refine (glueCochain_restrictChainMap hW hWW _ j _).trans ?_
    exact LinearMap.congr_fun (hc j) x
  refine ⟨(relCochainComplex K L R M).homologyπ n
    ((relCochainComplex K L R M).cyclesMk g (n + 1) (by simp) hdg), fun j => ?_⟩
  refine (homologyMap_linearYonedaFunctor_map_homologyπ_apply _ _ _).trans ?_
  refine (congrArg _ ?_).trans (ha j)
  refine (relCochainComplex _ _ R M).moduleCat_iCycles_injective n ?_
  refine (iCycles_cyclesMap_linearYonedaFunctor_map_apply _ _ _).trans ?_
  exact (congrArg (_ ≫ ·) ((relCochainComplex K L R M).i_cyclesMk g (n + 1) (by simp) hdg)).trans
    (hg j)

/-- **Classes and retractions of full subcomplexes**: let `i : (K₁, L₁) → (K|S, L|S)` have a left
inverse `r`, and let `p : (K₁, L₁) → (K, L)` be the composite of `i` with the inclusion. If the
restriction of `b` to `(K|S, L|S)` is `r^* a`, then `p^* b = a`. -/
theorem cohomologyMap_eq_of_restrict {ι₁ : Type u} [LinearOrder ι₁]
    {K₁ : AbstractSimplicialComplex ι₁} {L₁ : PreAbstractSimplicialComplex ι₁} (S : Set ι)
    (i : PreAbstractSimplicialComplex.SimplicialMap K₁.toPreAbstractSimplicialComplex
      (K.restrict S).toPreAbstractSimplicialComplex)
    (hi : ∀ ⦃s : Finset ι₁⦄, s ∈ L₁ →
      s.image i ∈ L.restrict S)
    (r : PreAbstractSimplicialComplex.SimplicialMap (K.restrict S).toPreAbstractSimplicialComplex
      K₁.toPreAbstractSimplicialComplex)
    (hr : ∀ ⦃s : Finset S⦄, s ∈ L.restrict S → s.image r ∈ L₁)
    (p : PreAbstractSimplicialComplex.SimplicialMap K₁.toPreAbstractSimplicialComplex
      K.toPreAbstractSimplicialComplex) (hp : ∀ ⦃s : Finset ι₁⦄, s ∈ L₁ → s.image p ∈ L)
    (hri : ∀ v, r (i v) = v) (hip : ∀ v, restrictIncl K S (i v) = p v) (b : relCohomology K L R M n)
    (a : relCohomology K₁ L₁ R M n)
    (h : (cohomologyMap (relChainComplexMap R (restrictIncl K S) (restrictIncl_mapsTo S)) M n).hom
      b = (cohomologyMap (relChainComplexMap R r hr) M n).hom a) :
    (cohomologyMap (relChainComplexMap R p hp) M n).hom b = a := by
  have h₁ := congrArg (cohomologyMap (relChainComplexMap (K := K₁) (L := L₁)
    (K' := K.restrict S) (L' := L.restrict S) R i hi) M n).hom h
  rw [cohomologyMap_comp_apply, cohomologyMap_comp_apply,
    relChainComplexMap_comp_eq (K₂ := K.restrict S) (L₂ := L.restrict S) R i hi (restrictIncl K S)
      (restrictIncl_mapsTo S) p hp hip] at h₁
  refine h₁.trans ?_
  have h₂ : relChainComplexMap (K := K₁) (L := L₁) (K' := K.restrict S)
      (L' := L.restrict S) R i hi ≫
      relChainComplexMap R r hr = 𝟙 _ := by
    have hh : ∀ ⦃s : Finset ι₁⦄, s ∈ L₁ → s.image (r.comp i) ∈ L₁ := fun s hs => by
      rw [PreAbstractSimplicialComplex.SimplicialMap.coe_comp, ← Finset.image_image]
      exact hr (hi hs)
    rw [relChainComplexMap_comp_eq (K₂ := K.restrict S) (L₂ := L.restrict S) R i hi r hr (r.comp i)
      hh fun _ => by
      rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply]]
    exact relChainComplexMap_id R (r.comp i) (fun v => by
      rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply, hri]) hh
  rw [h₂, cohomologyMap_id]
  rfl

end TopComb.Smith

namespace TopComb.Cech

open GCovering AbstractSimplicialComplex

universe u v

variable {Z : Type u} [TopologicalSpace Z] {S : Type*} {U : S → Set Z}
  (hU : ∀ s, IsOpen (U s)) (hcov : ⋃ s, U s = univ)
  (hd : Pairwise fun s t => Disjoint (U s) (U t)) {R : Type v} [CommRing R]
  {M : ModuleCat.{max u v} R} {n : ℕ} {Q : Set Z}

section Trace

variable (𝒱 : ∀ s, Covering ↥(U s)) (s : S)

theorem nonempty_iInter_trace (hd : Pairwise fun s t => Disjoint (U s) (U t))
    (t : Finset {W : (sigmaCovering hU hcov 𝒱).Vertex | W.val ⊆ U s}) (B : Set Z)
    (ht : t.Nonempty) (h : ((⋂ W ∈ t.image Subtype.val, W.val) ∩ B).Nonempty) :
    ((⋂ V ∈ t.image (fun W => openTraceVertex hU hcov 𝒱 (sigmaIndex_eq hU hcov hd 𝒱 W.2)),
      V.val) ∩ (Subtype.val ⁻¹' B : Set (U s))).Nonempty := by
  obtain ⟨W₀, hW₀⟩ := ht
  obtain ⟨z, hz, hzB⟩ := h
  have hz' : ∀ W ∈ t, z ∈ W.1.val := fun W hW =>
    mem_iInter₂.1 hz W.1 (Finset.mem_image_of_mem _ hW)
  refine ⟨⟨z, W₀.2 (hz' W₀ hW₀)⟩, mem_iInter₂.2 fun V hV => ?_, hzB⟩
  obtain ⟨W, hW, rfl⟩ := Finset.mem_image.1 hV
  exact hz' W hW

/-- **The trace on** `U s` as a simplicial map from the part of the nerve of `sigmaCovering` over
`U s` to the nerve of the covering of `U s`. -/
def sigmaTrace (hd : Pairwise fun s t => Disjoint (U s) (U t)) :
    PreAbstractSimplicialComplex.SimplicialMap
      ((sigmaCovering hU hcov 𝒱).nerve.restrict {W | W.val ⊆ U s}).toPreAbstractSimplicialComplex
      (𝒱 s).nerve.toPreAbstractSimplicialComplex :=
  ⟨fun W => openTraceVertex hU hcov 𝒱 (sigmaIndex_eq hU hcov hd 𝒱 W.2), fun t ht => by
    rw [mem_toPreAbstractSimplicialComplex, Smith.mem_restrict_iff_image] at ht
    obtain ⟨hne, z, hz⟩ := ht
    have hne' : t.Nonempty := Finset.image_nonempty.1 hne
    obtain ⟨y, hy, -⟩ := nonempty_iInter_trace hU hcov 𝒱 s hd t univ hne' ⟨z, hz, trivial⟩
    exact ⟨hne'.image _, y, hy⟩⟩

theorem sigmaTrace_mapsTo (hd : Pairwise fun s t => Disjoint (U s) (U t)) (Q : Set Z)
    ⦃t : Finset {W : (sigmaCovering hU hcov 𝒱).Vertex | W.val ⊆ U s}⦄
    (ht : t ∈ ((sigmaCovering hU hcov 𝒱).subnerve .rel Q).restrict {W | W.val ⊆ U s}) :
    t.image (sigmaTrace hU hcov 𝒱 s hd) ∈ (𝒱 s).subnerve .rel (Subtype.val ⁻¹' Q) := by
  rw [PreAbstractSimplicialComplex.mem_restrict_iff] at ht
  obtain ⟨hne, hz⟩ := ht
  have hne' : t.Nonempty := Finset.image_nonempty.1 hne
  exact ⟨hne'.image _, nonempty_iInter_trace hU hcov 𝒱 s hd t Q hne' hz⟩

/-- The members of the covering of `U s` as members of `sigmaCovering`. -/
def sigmaVertex (V : (𝒱 s).Vertex) : {W : (sigmaCovering hU hcov 𝒱).Vertex | W.val ⊆ U s} :=
  ⟨⟨Subtype.val '' V.val, ⟨V.nonempty.image _, s, V.val, V.mem, rfl⟩, V.nonempty.image _⟩, by
    rintro _ ⟨y, -, rfl⟩
    exact y.2⟩

theorem isProjectionAlong_sigmaVertex : IsProjectionAlong (Subtype.val : U s → Z) (𝒱 s)
    (sigmaCovering hU hcov 𝒱) fun V => (sigmaVertex hU hcov 𝒱 s V).1 :=
  fun _ y hy => ⟨y, hy, rfl⟩

theorem nonempty_iInter_sigmaVertex (t : Finset (𝒱 s).Vertex) (B : Set Z)
    (h : ((⋂ V ∈ t, V.val) ∩ Subtype.val ⁻¹' B).Nonempty) :
    ((⋂ W ∈ (t.image (sigmaVertex hU hcov 𝒱 s)).image Subtype.val, W.val) ∩ B).Nonempty := by
  obtain ⟨y, hy, hyB⟩ := h
  refine ⟨y, mem_iInter₂.2 fun W hW => ?_, hyB⟩
  obtain ⟨W', hW', rfl⟩ := Finset.mem_image.1 hW
  obtain ⟨V, hV, rfl⟩ := Finset.mem_image.1 hW'
  exact ⟨y, mem_iInter₂.1 hy V hV, rfl⟩

/-- **The nerve of the covering of** `U s` as a part of the nerve of `sigmaCovering`. -/
def sigmaIncl : PreAbstractSimplicialComplex.SimplicialMap
    (𝒱 s).nerve.toPreAbstractSimplicialComplex
    ((sigmaCovering hU hcov 𝒱).nerve.restrict {W | W.val ⊆ U s}).toPreAbstractSimplicialComplex :=
  ⟨sigmaVertex hU hcov 𝒱 s, fun t ht => by
    rw [mem_toPreAbstractSimplicialComplex, Smith.mem_restrict_iff_image]
    obtain ⟨h₀, y, hy⟩ := ht
    obtain ⟨z, hz, -⟩ := nonempty_iInter_sigmaVertex hU hcov 𝒱 s t univ ⟨y, hy, trivial⟩
    exact ⟨(h₀.image _).image _, z, hz⟩⟩

theorem sigmaIncl_mapsTo (Q : Set Z) ⦃t : Finset (𝒱 s).Vertex⦄
    (ht : t ∈ (𝒱 s).subnerve .rel (Subtype.val ⁻¹' Q)) : t.image (sigmaIncl hU hcov 𝒱 s) ∈
      ((sigmaCovering hU hcov 𝒱).subnerve .rel Q).restrict {W | W.val ⊆ U s} := by
  rw [PreAbstractSimplicialComplex.mem_restrict_iff]
  exact ⟨(ht.1.image _).image _, nonempty_iInter_sigmaVertex hU hcov 𝒱 s t Q ht.2⟩

theorem sigmaTrace_sigmaIncl (hd : Pairwise fun s t => Disjoint (U s) (U t)) (V : (𝒱 s).Vertex) :
    sigmaTrace hU hcov 𝒱 s hd (sigmaIncl hU hcov 𝒱 s V) = V :=
  Vertex.ext (preimage_image_eq V.val Subtype.val_injective)

/-- A class of the nerve of `sigmaCovering` whose restriction to the part over `U s` comes from a
class of the covering of `U s` restricts to this class. -/
theorem cohomologyMap_sigmaVertex (hd : Pairwise fun s t => Disjoint (U s) (U t))
    (b : Smith.relCohomology (sigmaCovering hU hcov 𝒱).nerve
      ((sigmaCovering hU hcov 𝒱).subnerve .rel Q) R M n)
    (a : Smith.relCohomology (𝒱 s).nerve ((𝒱 s).subnerve .rel (Subtype.val ⁻¹' Q)) R M n)
    (hb : (Smith.cohomologyMap (Smith.relChainComplexMap R (Smith.restrictIncl _ _)
      (Smith.restrictIncl_mapsTo {W | W.val ⊆ U s})) M n).hom b =
        (Smith.cohomologyMap (Smith.relChainComplexMap R (sigmaTrace hU hcov 𝒱 s hd)
          (sigmaTrace_mapsTo hU hcov 𝒱 s hd Q)) M n).hom a) :
    ((isProjectionAlong_sigmaVertex hU hcov 𝒱 s).cohomologyMap .rel
      (subset_refl (Subtype.val ⁻¹' Q)) M n).hom b = a := by
  have hq := isProjectionAlong_sigmaVertex hU hcov 𝒱 s
  refine Smith.cohomologyMap_eq_of_restrict (K := (sigmaCovering hU hcov 𝒱).nerve)
    (L := (sigmaCovering hU hcov 𝒱).subnerve .rel Q) {W | W.val ⊆ U s}
    (sigmaIncl hU hcov 𝒱 s) (sigmaIncl_mapsTo hU hcov 𝒱 s Q) (sigmaTrace hU hcov 𝒱 s hd)
    (sigmaTrace_mapsTo hU hcov 𝒱 s hd Q) hq.simplicialMap _ ?_ ?_ b a hb
  · exact sigmaTrace_sigmaIncl hU hcov 𝒱 s hd
  · exact fun _ => rfl

end Trace

include hU hcov hd in
/-- **Gluing of Čech classes**: if `Z` is the union of pairwise disjoint open sets `U s`, every
family of classes of `Ȟⁿ(U s, Q ∩ U s; M)` is the family of restrictions of a class of
`Ȟⁿ(Z, Q; M)`. -/
theorem exists_forall_restrict_open_eq
    (y : ∀ s, cohomology PUnit.{1} (U s) (Subtype.val ⁻¹' Q) M n) :
    ∃ x : cohomology PUnit.{1} Z Q M n, ∀ s, (cohomologyMap .rel M n
      (continuous_subtype_val : Continuous (Subtype.val : U s → Z)) (punit_equivariant _)
        (subset_refl (Subtype.val ⁻¹' Q))).hom x = y s := by
  choose 𝒱 a ha using fun s => exists_rep_toCohomology (y s)
  let 𝒲 := sigmaCovering hU hcov 𝒱
  have hsub : ∀ W : 𝒲.Vertex, W.val ⊆ U (sigmaIndex hU hcov 𝒱 W) := fun W z hz => by
    obtain ⟨V, -, hV⟩ := sigmaIndex_spec hU hcov 𝒱 W
    obtain ⟨y, -, rfl⟩ := hV.ge hz
    exact y.2
  obtain ⟨b, hb⟩ := Smith.exists_forall_restrict_family_eq (K := 𝒲.nerve) (L := 𝒲.subnerve .rel Q)
    (J := S) (W := fun s => {W | W.val ⊆ U s}) (R := R) (M := M) (n := n) (fun t ht _ => by
      obtain ⟨⟨W₀, hW₀⟩, z, hz⟩ := ht
      refine ⟨sigmaIndex hU hcov 𝒱 W₀, fun W hW => ?_⟩
      have h₁ := hsub W (mem_iInter₂.1 hz W hW)
      have h₂ := hsub W₀ (mem_iInter₂.1 hz W₀ hW₀)
      have h₃ : sigmaIndex hU hcov 𝒱 W = sigmaIndex hU hcov 𝒱 W₀ := by
        by_contra hne
        exact disjoint_left.1 (hd hne) h₁ h₂
      exact h₃ ▸ hsub W) (fun s s' hss t ht hts hts' => by
      obtain ⟨⟨W₀, hW₀⟩, z, hz⟩ := ht
      have hz₀ := mem_iInter₂.1 hz W₀ hW₀
      exact absurd (hts' hW₀ hz₀) (disjoint_left.1 (hd hss) (hts hW₀ hz₀)))
    fun s => (Smith.cohomologyMap (Smith.relChainComplexMap R (sigmaTrace hU hcov 𝒱 s hd)
      (sigmaTrace_mapsTo hU hcov 𝒱 s hd Q)) M n).hom (a s)
  refine ⟨(toCohomology .rel Q M n 𝒲).hom b, fun s => ?_⟩
  have e := congrArg (fun φ => φ.hom b) (toCohomology_comp_cohomologyMap (k := .rel) (M := M)
    (n := n) (continuous_subtype_val : Continuous (Subtype.val : U s → Z)) (punit_equivariant _)
    (isProjectionAlong_sigmaVertex hU hcov 𝒱 s) (subset_refl (Subtype.val ⁻¹' Q)))
  exact e.trans ((congrArg (toCohomology .rel _ M n (𝒱 s)).hom
    (cohomologyMap_sigmaVertex hU hcov 𝒱 s hd b (a s) (hb s))).trans (ha s))

end TopComb.Cech
