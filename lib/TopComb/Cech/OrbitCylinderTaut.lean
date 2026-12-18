module

public import TopComb.Cech.OrbitCylinderCohomology

/-!
# Tautness at the fixed set and excision in the mapping cylinder of an orbit map

Bredon, *Introduction to Compact Transformation Groups*, proof of Lemma III.10.4 (pp. 160–161):
if `N*` ranges over the closed neighbourhoods of `X^T` in `X*` and `N` is the part of `M_π` over
`N*`, then `Ȟ*(M_π, X') = lim Ȟ*(M_π, N ∪ X')`; then a neighbourhood of `F` in `N` may be
excised.

* `Cech.TautSystem.isIso_desc_comap`: a taut system of pairs `(Y, S N)` over the closed
  neighbourhoods `N` of `F = p⁻¹(K)` in `Y` may be indexed by the closed neighbourhoods `N*` of
  `K` in `Z`, through `N = p⁻¹(N*)`, as soon as every neighbourhood of `F` contains such a
  preimage (`Cech.TautSystem.comapColimitIso`).
* `Cech.exists_closed_nhdsSet_proj_preimage_subset`: in the mapping cylinder of an orbit map that
  is closed (a compact group, for instance), every neighbourhood of `F = proj⁻¹(π X^G)` contains
  `proj⁻¹(N*)` for a closed neighbourhood `N*` of `π(X^G)`, the orbit space being normal.
* `Cech.orbitCylTautIso`: `colim_{N*} Ȟⁿ(M_π, T ∪ M_π|N*) ≅ Ȟⁿ(M_π, T)` for every `T ⊇ F`, for
  instance `T = X' ∪ M_A` (Bredon: `Ȟ*(M_π, X') ≈ lim Ȟ*(M_π, N ∪ X')`).
* `Cech.orbitCylExcisionEquiv`, `Cech.orbitCylAugExcisionEquiv`: for a closed neighbourhood `N*`
  of `π(X^G)` and `B_N = X* ∖ int N*`, `Ȟⁿ(M_π, X' ∪ M_A ∪ M_π|N*) ≅ Ȟⁿ(M_π|B_N, X|B_N ∪ M_A|B_N ∪ M_π|∂)`
  with `∂ = N* ∖ int N*`: over `B_N` the action is free in the semifree case, and the right side
  is the pair of the disk bundle of the free part over `B_N` relative to its boundary circle
  bundle and to the part over `∂`.
-/

@[expose] public section

noncomputable section

open Set Topology Filter MulAction CategoryTheory Limits TauCeti TauCeti.MappingCylinder Pointwise

universe u v

namespace TopComb.Cech

open TopComb.MappingCylinder

section Comap

variable {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] {p : Y → Z}
  {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ) {K : Set Z}
  {S : Set Y → Set Y} {T : Set Y} (h : TautSystem (p ⁻¹' K) S T)

/-- **The direct system of a taut system indexed downstairs**: `N* ↦ Ȟⁿ(Y, S(p⁻¹ N*); M)` over
the closed neighbourhoods `N*` of `K` in `Z`, with the restrictions. -/
def comapTautDiagram : ClosedNbhd K ⥤ ModuleCat.{max u v} R where
  obj N := cohomology PUnit.{1} Y (S (p ⁻¹' (OrderDual.ofDual N).1)) M n
  map f := restrictMap M n (h.mono (preimage_mono (leOfHom f)))
  map_id _ := restrictMap_id M n _
  map_comp _ _ := (restrictMap_comp M n _ _ _).symm

/-- The restrictions `Ȟⁿ(Y, S(p⁻¹ N*); M) → Ȟⁿ(Y, T; M)`. -/
def comapTautCocone : Cocone (comapTautDiagram M n h) where
  pt := cohomology PUnit.{1} Y T M n
  ι :=
    { app N := restrictMap M n (h.le (preimage_mono (subset_of_mem_nhdsSet
        (OrderDual.ofDual N).2.2)))
      naturality _ _ _ := (restrictMap_comp M n _ _ _).trans (Category.comp_id _).symm }

variable (hp : Continuous p)
  (hcof : ∀ N ∈ 𝓝ˢ (p ⁻¹' K), ∃ N' : Set Z, IsClosed N' ∧ N' ∈ 𝓝ˢ K ∧ p ⁻¹' N' ⊆ N)

include hp hcof in
/-- **Tautness indexed downstairs**: for a taut system `(Y, S N)` over the closed neighbourhoods
of `p⁻¹(K)`, `p` continuous, such that every neighbourhood of `p⁻¹(K)` contains `p⁻¹(N*)` for a
closed neighbourhood `N*` of `K`, the restrictions identify `Ȟⁿ(Y, T; M)` with the direct limit
of `Ȟⁿ(Y, S(p⁻¹ N*); M)` over the closed neighbourhoods `N*` of `K`. -/
theorem TautSystem.isIso_desc_comap :
    IsIso (colimit.desc (comapTautDiagram M n h) (comapTautCocone M n h)) := by
  have hnb : ∀ N : ClosedNbhd K, IsClosed (p ⁻¹' (OrderDual.ofDual N).1) ∧
      p ⁻¹' (OrderDual.ofDual N).1 ∈ 𝓝ˢ (p ⁻¹' K) := fun N =>
    ⟨(OrderDual.ofDual N).2.1.preimage hp,
      hp.tendsto_nhdsSet (mapsTo_preimage p K) (OrderDual.ofDual N).2.2⟩
  refine (ConcreteCategory.isIso_iff_bijective _).2
    ⟨(injective_iff_map_eq_zero (colimit.desc (comapTautDiagram M n h)
      (comapTautCocone M n h)).hom).2 fun z hz => ?_, fun x => ?_⟩
  · obtain ⟨N, y, rfl⟩ := exists_ι_eq_of_isFiltered (comapTautDiagram M n h) z
    have hy : (restrictMap M n (h.le (subset_of_mem_nhdsSet (hnb N).2))).hom y = 0 :=
      (congrArg (fun φ => φ.hom y) (colimit.ι_desc (comapTautCocone M n h) N)).symm.trans hz
    obtain ⟨N₁, hN₁, hN₁N, hy₁⟩ := h.exists_restrictMap_eq_zero M n (hnb N).1 (hnb N).2 y hy
    obtain ⟨N', hN'c, hN'K, hN'N₁⟩ := hcof N₁ hN₁.2
    let N'' : ClosedNbhd K := OrderDual.toDual ⟨N' ∩ (OrderDual.ofDual N).1,
      hN'c.inter (OrderDual.ofDual N).2.1, inter_mem hN'K (OrderDual.ofDual N).2.2⟩
    have f : N ⟶ N'' := homOfLE (inter_subset_right : N' ∩ (OrderDual.ofDual N).1 ⊆ _)
    refine (congrArg (fun φ => φ.hom y) (colimit.w (comapTautDiagram M n h) f)).symm.trans ?_
    have hsub : S (p ⁻¹' (N' ∩ (OrderDual.ofDual N).1)) ⊆ S N₁ :=
      h.mono ((preimage_mono inter_subset_left).trans hN'N₁)
    have e : (comapTautDiagram M n h).map f =
        restrictMap M n (h.mono hN₁N) ≫ restrictMap M n hsub :=
      (restrictMap_comp M n hsub (h.mono hN₁N) _).symm
    have hfy : ((comapTautDiagram M n h).map f).hom y = 0 := by
      rw [e]
      exact (congrArg (restrictMap M n hsub).hom hy₁).trans (map_zero _)
    show (colimit.ι (comapTautDiagram M n h) N'').hom (((comapTautDiagram M n h).map f).hom y) = 0
    rw [hfy, map_zero]
  · obtain ⟨N₁, hN₁, y, hy⟩ := h.exists_restrictMap_eq M n x
    obtain ⟨N', hN'c, hN'K, hN'N₁⟩ := hcof N₁ hN₁.2
    let N'' : ClosedNbhd K := OrderDual.toDual ⟨N', hN'c, hN'K⟩
    refine ⟨(colimit.ι (comapTautDiagram M n h) N'').hom
      ((restrictMap M n (h.mono hN'N₁)).hom y), ?_⟩
    have e := restrictMap_comp M n (h.le (preimage_mono (subset_of_mem_nhdsSet hN'K)))
      (h.mono hN'N₁) (h.le (subset_of_mem_nhdsSet hN₁.2))
    refine (congrArg (fun φ => φ.hom ((restrictMap M n (h.mono hN'N₁)).hom y))
      (colimit.ι_desc (comapTautCocone M n h) N'')).trans ?_
    exact (congrArg (fun φ => φ.hom y) e).trans hy

/-- **Tautness indexed downstairs**: `colim_{N*} Ȟⁿ(Y, S(p⁻¹ N*); M) ≅ Ȟⁿ(Y, T; M)`, by the
restrictions (`Cech.TautSystem.isIso_desc_comap`). -/
def TautSystem.comapColimitIso :
    colimit (comapTautDiagram M n h) ≅ cohomology PUnit.{1} Y T M n :=
  @asIso _ _ _ _ (colimit.desc (comapTautDiagram M n h) (comapTautCocone M n h))
    (h.isIso_desc_comap M n hp hcof)

@[reassoc (attr := simp)]
theorem TautSystem.ι_comapColimitIso_hom (N : ClosedNbhd K) :
    colimit.ι (comapTautDiagram M n h) N ≫ (h.comapColimitIso M n hp hcof).hom =
      restrictMap M n (h.le (preimage_mono (subset_of_mem_nhdsSet (OrderDual.ofDual N).2.2))) :=
  colimit.ι_desc (comapTautCocone M n h) N

end Comap

section Union

variable {Y : Type u} [TopologicalSpace Y] [ParacompactSpace Y] [T2Space Y]

/-- **The pairs `(Y, T ∪ N)` form a taut system over `(Y, T)`** for `F ⊆ T`, `N` ranging over the
closed neighbourhoods of `F`. -/
theorem tautSystem_union_of_subset {T F : Set Y} (hFT : F ⊆ T) : TautSystem F (T ∪ ·) T where
  mono _ _ h := union_subset_union_right T h
  le _ _ := subset_union_left
  exists_proj 𝒰 := by
    obtain ⟨𝒱, p, N, h₁, h₂, h₃, h₄, h₅⟩ := GCovering.exists_tautProjection T F 𝒰
    refine ⟨𝒱, p, N, h₁, h₂, h₃, h₄, fun s hs => ?_⟩
    have := h₅ s hs
    rwa [union_eq_left.2 hFT] at this

end Union

section Cyl

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]

/-- **`F` is the preimage of `π(X^G)`** under the projection `M_π → X*`. -/
theorem orbitCylFixed_eq_preimage :
    orbitCylFixed G X = proj (orbitMk G X) ⁻¹' (orbitMk G X '' fixedPoints G X) :=
  orbitCylOver_eq_preimage smul_fixedPoints_subset

/-- **Neighbourhoods of a preimage in the mapping cylinder of a closed orbit map**: if `π` is
closed and `X*` is normal, every neighbourhood of `proj⁻¹(K)`, `K ⊆ X*` closed, contains
`proj⁻¹(N*)` for a closed neighbourhood `N*` of `K`. -/
theorem exists_closed_nhdsSet_proj_preimage_subset [NormalSpace (orbitRel.Quotient G X)]
    (hπ : IsClosedMap (orbitMk G X)) {K : Set (orbitRel.Quotient G X)} (hK : IsClosed K)
    {N : Set (OrbitCyl G X)} (hN : N ∈ 𝓝ˢ (proj (orbitMk G X) ⁻¹' K)) :
    ∃ N' : Set (orbitRel.Quotient G X), IsClosed N' ∧ N' ∈ 𝓝ˢ K ∧
      proj (orbitMk G X) ⁻¹' N' ⊆ N := by
  obtain ⟨U, hUo, hKU, hUN⟩ := mem_nhdsSet_iff_exists.1 hN
  have hVo : IsOpen (proj (orbitMk G X) '' Uᶜ)ᶜ :=
    (isClosedMap_proj hπ _ hUo.isClosed_compl).isOpen_compl
  have hKV : K ⊆ (proj (orbitMk G X) '' Uᶜ)ᶜ := by
    rintro _ hy ⟨m, hm, rfl⟩
    exact hm (hKU hy)
  obtain ⟨W, hWo, hKW, hWV⟩ := normal_exists_closure_subset hK hVo hKV
  refine ⟨closure W, isClosed_closure, mem_of_superset (hWo.mem_nhdsSet.2 hKW) subset_closure,
    fun m hm => ?_⟩
  by_contra hmN
  exact hWV hm ⟨m, fun hmU => hmN (hUN hmU), rfl⟩

/-- **The part of `M_π` outside the interior of `N*`**: `M_π|B_N = proj⁻¹(B_N)` with
`B_N = X* ∖ int N*`. -/
abbrev orbitCylOutside (N : Set (orbitRel.Quotient G X)) : Set (OrbitCyl G X) :=
  proj (orbitMk G X) ⁻¹' (interior N)ᶜ

/-- **The relative part of the excised pair** (Bredon, p. 161): over `B_N = X* ∖ int N*`, for
`N*` a neighbourhood of `X^G`, the set `X' ∪ M_A ∪ M_π|N*` meets `M_π|B_N` in
`X ∪ M_A ∪ M_π|∂`, `∂ = N* ∖ int N*`: the face `X`, the part over `A` and the part over the
boundary of `N*`. -/
theorem preimage_orbitCylAug_union_eq {A : Set X} {N : Set (orbitRel.Quotient G X)}
    (hFN : orbitMk G X '' fixedPoints G X ⊆ interior N) :
    (Subtype.val ⁻¹' (orbitCylAug G X ∪ orbitCylOver G X A ∪ proj (orbitMk G X) ⁻¹' N) :
        Set (orbitCylOutside N)) =
      Subtype.val ⁻¹' (orbitCylBottom G X ∪ orbitCylOver G X A ∪
        proj (orbitMk G X) ⁻¹' (N \ interior N)) := by
  ext ⟨m, hm⟩
  have hm' : proj (orbitMk G X) m ∉ interior N := hm
  have hF : m ∉ orbitCylFixed G X := fun h => hm' (hFN (by
    rw [orbitCylFixed_eq_preimage] at h
    exact h))
  simp only [mem_preimage, orbitCylAug, mem_union, Set.mem_sdiff]
  tauto

variable [ContinuousConstSMul G X] [T2Space X] [ParacompactSpace X]
  [T2Space (orbitRel.Quotient G X)] [ParacompactSpace (orbitRel.Quotient G X)]
  {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ)

omit [ParacompactSpace X] [T2Space (orbitRel.Quotient G X)]
  [ParacompactSpace (orbitRel.Quotient G X)] in
/-- `π(X^G)` is closed in `X*`. -/
theorem isClosed_orbitMk_fixedPoints : IsClosed (orbitMk G X '' fixedPoints G X) :=
  isClosed_orbitMk_image smul_fixedPoints_subset isClosed_fixedPoints_of_continuousConstSMul

omit [ContinuousConstSMul G X] in
/-- The pairs `(M_π, T ∪ M_π|N)` over the closed neighbourhoods `N` of `F`. -/
theorem orbitCylTautSystem {T : Set (OrbitCyl G X)} (hFT : orbitCylFixed G X ⊆ T) :
    TautSystem (proj (orbitMk G X) ⁻¹' (orbitMk G X '' fixedPoints G X)) (T ∪ ·) T :=
  tautSystem_union_of_subset (by rw [← orbitCylFixed_eq_preimage]; exact hFT)

/-- **Tautness at the fixed set** (Bredon, p. 160: `Ȟ*(M_π, X') ≈ lim Ȟ*(M_π, N ∪ X')`): for a
closed orbit map `π` and `T ⊇ F` (for instance `T = X'` or `T = X' ∪ M_A`), the restrictions
identify `Ȟⁿ(M_π, T; M)` with the direct limit of `Ȟⁿ(M_π, T ∪ M_π|N*; M)` over the closed
neighbourhoods `N*` of `X^G` in `X*`, where `M_π|N* = proj⁻¹(N*)` is the part of `M_π` over `N*`. -/
def orbitCylTautIso (hπ : IsClosedMap (orbitMk G X)) {T : Set (OrbitCyl G X)}
    (hFT : orbitCylFixed G X ⊆ T) :
    colimit (comapTautDiagram M n (orbitCylTautSystem hFT)) ≅
      cohomology PUnit.{1} (OrbitCyl G X) T M n :=
  (orbitCylTautSystem hFT).comapColimitIso M n (proj _).continuous fun _ hN =>
    exists_closed_nhdsSet_proj_preimage_subset hπ isClosed_orbitMk_fixedPoints hN

theorem ι_orbitCylTautIso_hom (hπ : IsClosedMap (orbitMk G X)) {T : Set (OrbitCyl G X)}
    (hFT : orbitCylFixed G X ⊆ T) (N : ClosedNbhd (orbitMk G X '' fixedPoints G X)) :
    colimit.ι (comapTautDiagram M n (orbitCylTautSystem hFT)) N ≫
        (orbitCylTautIso M n hπ hFT).hom =
      restrictMap M n (subset_union_left :
        T ⊆ T ∪ proj (orbitMk G X) ⁻¹' (OrderDual.ofDual N).1) :=
  TautSystem.ι_comapColimitIso_hom _ _ _ _ _ _

/-- **Excision of a neighbourhood of `F`** (Bredon, p. 161, "we may excise a neighbourhood of
`X^T` in `N*` and of `F` in `N`"): for a closed set `T ⊆ M_π` and a closed `N* ⊆ X*`, the
restriction `Ȟⁿ(M_π, T ∪ M_π|N*) → Ȟⁿ(M_π|B_N, (T ∪ M_π|N*) ∩ M_π|B_N)` is an isomorphism,
`B_N = X* ∖ int N*`. -/
def orbitCylExcisionEquiv {T : Set (OrbitCyl G X)} (hT : IsClosed T)
    {N : Set (orbitRel.Quotient G X)} (hN : IsClosed N) :
    cohomology PUnit.{1} (OrbitCyl G X) (T ∪ proj (orbitMk G X) ⁻¹' N) M n ≃ₗ[R]
      cohomology PUnit.{1} (orbitCylOutside N)
        (Subtype.val ⁻¹' (T ∪ proj (orbitMk G X) ⁻¹' N)) M n :=
  excisionEquiv (hT.union (hN.preimage (proj _).continuous))
    (isOpen_interior.isClosed_compl.preimage (proj _).continuous)
    (hN.preimage (proj _).continuous)
    (eq_univ_of_forall fun m => (em (proj (orbitMk G X) m ∈ interior N)).elim
      (fun h => Or.inr (interior_subset h : proj (orbitMk G X) m ∈ N)) Or.inl)
    subset_union_right M n

/-- **Excision of a neighbourhood of `F`, the pair of Lemma III.10.4** (Bredon, p. 161): for a
closed invariant `A ⊆ X` and a closed neighbourhood `N*` of `X^G` in `X*`,
`Ȟⁿ(M_π, X' ∪ M_A ∪ M_π|N*) ≅ Ȟⁿ(M_π|B_N, X|B_N ∪ M_A|B_N ∪ M_π|∂)` by the restriction,
`B_N = X* ∖ int N*`, `∂ = N* ∖ int N*`. -/
def orbitCylAugExcisionEquiv {A : Set X} (hA : ∀ g : G, g • A ⊆ A) (hAc : IsClosed A)
    {N : Set (orbitRel.Quotient G X)} (hN : IsClosed N)
    (hFN : orbitMk G X '' fixedPoints G X ⊆ interior N) :
    cohomology PUnit.{1} (OrbitCyl G X)
        (orbitCylAug G X ∪ orbitCylOver G X A ∪ proj (orbitMk G X) ⁻¹' N) M n ≃ₗ[R]
      cohomology PUnit.{1} (orbitCylOutside N)
        (Subtype.val ⁻¹' (orbitCylBottom G X ∪ orbitCylOver G X A ∪
          proj (orbitMk G X) ⁻¹' (N \ interior N))) M n :=
  (orbitCylExcisionEquiv M n (isClosed_orbitCylAug.union (isClosed_orbitCylOver hA hAc))
    hN).trans
    (cohomologyIsoOfHomeomorph .rel M n (Homeomorph.refl _)
      (preimage_orbitCylAug_union_eq hFN)).toLinearEquiv

theorem orbitCylAugExcisionEquiv_apply {A : Set X} (hA : ∀ g : G, g • A ⊆ A) (hAc : IsClosed A)
    {N : Set (orbitRel.Quotient G X)} (hN : IsClosed N)
    (hFN : orbitMk G X '' fixedPoints G X ⊆ interior N)
    (x : cohomology PUnit.{1} (OrbitCyl G X)
        (orbitCylAug G X ∪ orbitCylOver G X A ∪ proj (orbitMk G X) ⁻¹' N) M n) :
    orbitCylAugExcisionEquiv M n hA hAc hN hFN x =
      (cohomologyMap (G := PUnit.{1}) .rel M n continuous_subtype_val (fun _ _ => rfl)
        (fun _ h => (preimage_orbitCylAug_union_eq hFN).ge h :
          (Subtype.val ⁻¹' (orbitCylBottom G X ∪ orbitCylOver G X A ∪
            proj (orbitMk G X) ⁻¹' (N \ interior N)) : Set (orbitCylOutside N)) ⊆
          Subtype.val ⁻¹' (orbitCylAug G X ∪ orbitCylOver G X A ∪
            proj (orbitMk G X) ⁻¹' N))).hom x :=
  (congrArg (fun φ => φ.hom x) (cohomologyMap_comp (G := PUnit.{1}) (k := .rel) (M := M) (n := n)
    (f := ⇑(Homeomorph.refl (orbitCylOutside N))) (Homeomorph.refl _).continuous
    (fun _ _ => rfl) continuous_subtype_val (fun _ _ => rfl) continuous_subtype_val
    (fun _ _ => rfl) (preimage_orbitCylAug_union_eq hFN).ge (fun _ h => h)
    (fun _ h => (preimage_orbitCylAug_union_eq hFN).ge h))).symm

end Cyl

end TopComb.Cech
