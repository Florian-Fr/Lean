module

public import TopComb.Cech.DoubleCoverCohomology
public import TopComb.Cech.ProVanishing

/-!
# Vanishing of Čech cohomology and homeomorphisms between universes

`TopComb.Cech.subsingleton_cohomology_succ_of_homeomorph`: if `X ≃ₜ Y`, where `X` and `Y` may lie in
different universes, and `Ȟⁿ(Y; N) = 0`, `n ≥ 1`, then `Ȟⁿ(X; M) = 0` for the corresponding
coefficient module. A cocycle of the nerve of a covering of `X` is carried to the nerve of the
covering of `Y` by the images; a cochain that it bounds on a refinement is carried back.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Limits TauCeti PreAbstractSimplicialComplex

namespace TopComb.Smith

universe u w v

namespace RelChain

variable {ι κ τ : Type*} [LinearOrder ι] [LinearOrder κ] [LinearOrder τ]
  {K : AbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex ι}
  {K' : AbstractSimplicialComplex κ} {L' : PreAbstractSimplicialComplex κ}
  {K'' : AbstractSimplicialComplex τ} {L'' : PreAbstractSimplicialComplex τ}
  (R : Type v) [Ring R] (n : ℕ)

/-- **The chain map of a simplicial map**, for complexes in any two universes: on a cell
`[v₀, …, vₙ]` it is the chain of `[f v₀, …, f vₙ]`, projected. -/
def crossMap (L : PreAbstractSimplicialComplex ι) (L' : PreAbstractSimplicialComplex κ)
    (f : SimplicialMap K.toPreAbstractSimplicialComplex K'.toPreAbstractSimplicialComplex) :
    RelChain K L R n →ₗ[R] RelChain K' L' R n :=
  proj R L' n ∘ₗ OrderedSimplicialChain.map R f n ∘ₗ incl R n

omit [LinearOrder ι] in
/-- If `L` has no faces, a relative chain is an absolute chain. -/
theorem incl_proj_of_forall_notMem (hL : ∀ s, s ∉ L)
    (x : AbstractSimplicialComplex.RealizationCell K n →₀ R) :
    incl R n (proj R L n x) = x :=
  LinearMap.congr_fun (comp_incl_proj (L := L) (LinearMap.id (R := R))
    fun _ hc _ => (hL _ hc).elim) x

/-- The maps `crossMap` are functorial. -/
theorem crossMap_crossMap (hL' : ∀ s, s ∉ L')
    (f : SimplicialMap K.toPreAbstractSimplicialComplex K'.toPreAbstractSimplicialComplex)
    (g : SimplicialMap K'.toPreAbstractSimplicialComplex K''.toPreAbstractSimplicialComplex)
    (x : RelChain K L R n) :
    crossMap R n L' L'' g (crossMap R n L L' f x) = crossMap R n L L'' (g.comp f) x := by
  simp only [crossMap, LinearMap.comp_apply, incl_proj_of_forall_notMem R n hL',
    OrderedSimplicialChain.map_comp]

/-- The maps `crossMap` commute with the boundaries. -/
theorem boundary_crossMap (hL : ∀ s, s ∉ L) (hL' : ∀ s, s ∉ L')
    (f : SimplicialMap K.toPreAbstractSimplicialComplex K'.toPreAbstractSimplicialComplex)
    (x : RelChain K L R (n + 1)) :
    boundary R n (crossMap R (n + 1) L L' f x) = crossMap R n L L' f (boundary R n x) := by
  simp only [crossMap, boundary, LinearMap.comp_apply, incl_proj_of_forall_notMem R _ hL,
    incl_proj_of_forall_notMem R _ hL']
  exact congrArg _ (LinearMap.congr_fun (OrderedSimplicialChain.boundary_comp_map f n) _)

end RelChain

open TauCeti.ChainComplex in
/-- **Vanishing of a pulled back class**: the pullback of the class of a cocycle `a` vanishes
exactly when the pulled back cocycle is a coboundary. -/
theorem cohomologyMap_homologyπ_succ_eq_zero_iff {R : Type v} [CommRing R] {ι κ : Type u}
    [LinearOrder ι] [LinearOrder κ] {K : AbstractSimplicialComplex ι}
    {L : PreAbstractSimplicialComplex ι} {K' : AbstractSimplicialComplex κ}
    {L' : PreAbstractSimplicialComplex κ} {M : ModuleCat.{max u v} R} {n : ℕ}
    (f : SimplicialMap K.toPreAbstractSimplicialComplex K'.toPreAbstractSimplicialComplex)
    (hf : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∈ L')
    (a : (relCochainComplex K' L' R M).cycles (n + 1)) :
    (cohomologyMap (relChainComplexMap R f hf) M (n + 1)).hom
        ((relCochainComplex K' L' R M).homologyπ (n + 1) a) = 0 ↔
      ∃ β : (relChainComplex K L R).X n ⟶ M,
        (relChainComplexMap R f hf).f (n + 1) ≫
            (relCochainComplex K' L' R M).iCycles (n + 1) a =
          (relChainComplex K L R).d (n + 1) n ≫ β := by
  rw [homologyMap_linearYonedaFunctor_map_homologyπ_apply,
    (relCochainComplex K L R M).moduleCat_homologyπ_eq_zero_iff (CochainComplex.prev_nat_succ n)]
  refine exists_congr fun β => ?_
  rw [← (HomologicalComplex.moduleCat_iCycles_injective
    (relCochainComplex K L R M) (n + 1)).eq_iff,
    HomologicalComplex.moduleCat_iCycles_toCycles_apply,
    iCycles_cyclesMap_linearYonedaFunctor_map_apply]
  exact eq_comm

end TopComb.Smith

namespace TopComb.Cech

open GCovering

universe u w v

section Vertices

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **The covering of `Y` by the images** of the members of a covering of `X` under a
homeomorphism `e : X ≃ₜ Y`. -/
def imageCovering (e : X ≃ₜ Y) (𝒰 : Covering X) : Covering Y :=
  ofSets {V | e ⁻¹' V ∈ 𝒰.sets} (fun _ hV => e.isOpen_preimage.1 (𝒰.isOpen _ hV))
    (eq_univ_of_forall fun y => by
      obtain ⟨U, hU, hy⟩ := 𝒰.exists_mem (e.symm y)
      refine mem_sUnion.2 ⟨e.symm ⁻¹' U, ?_, hy⟩
      rwa [mem_ofPred_eq, ← preimage_comp, e.symm_comp_self, preimage_id])

/-- The member of a covering of `X` corresponding to a member of `imageCovering e 𝒰`. -/
def imageCoveringVertex (e : X ≃ₜ Y) (𝒰 : Covering X) (V : (imageCovering e 𝒰).Vertex) :
    𝒰.Vertex :=
  ⟨e ⁻¹' V.val, V.mem, V.nonempty.preimage e.surjective⟩

/-- A map of vertices along `f : Y → X` is simplicial on the nerves. -/
def nerveMapAlong {𝒱 : Covering Y} {𝒰 : Covering X} (f : Y → X) (p : 𝒱.Vertex → 𝒰.Vertex)
    (hp : ∀ V, V.val ⊆ f ⁻¹' (p V).val) :
    SimplicialMap 𝒱.nerve.toPreAbstractSimplicialComplex 𝒰.nerve.toPreAbstractSimplicialComplex :=
  ⟨p, fun s hs => by
    obtain ⟨hne, y, hy⟩ := mem_nerve.1 hs
    refine mem_nerve.2 ⟨hne.image _, f y, mem_iInter₂.2 fun U hU => ?_⟩
    obtain ⟨V, hV, rfl⟩ := Finset.mem_image.1 hU
    exact hp V (mem_iInter₂.1 hy V hV)⟩

end Vertices

variable {R : Type v} [CommRing R]

/-- **Vanishing of Čech cohomology is invariant under homeomorphisms between universes**: if
`e : X ≃ₜ Y`, `M ≅ N` and `Ȟᵐ⁺¹(Y; N) = 0`, then `Ȟᵐ⁺¹(X; M) = 0`. -/
theorem subsingleton_cohomology_succ_of_homeomorph {X : Type u} {Y : Type w} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) {M : ModuleCat.{max u v} R} {N : ModuleCat.{max w v} R}
    (ε : M ≃ₗ[R] N) {m : ℕ} (hY : Subsingleton (cohomology PUnit.{1} Y ∅ N (m + 1))) :
    Subsingleton (cohomology PUnit.{1} X ∅ M (m + 1)) := by
  refine subsingleton_of_forall_eq 0 fun z => ?_
  obtain ⟨𝒰, y, rfl⟩ := exists_rep_toCohomology z
  obtain ⟨a, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ _ y
  let φ : (Smith.relChainComplex 𝒰.nerve (𝒰.subnerve .rel ∅) R).X (m + 1) ⟶ M :=
    (Smith.relCochainComplex 𝒰.nerve (𝒰.subnerve .rel ∅) R M).iCycles (m + 1) a
  have hdφ : ∀ x, φ.hom (Smith.RelChain.boundary R (m + 1) x) = 0 := fun x => by
    have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      ((Smith.relCochainComplex 𝒰.nerve (𝒰.subnerve .rel ∅) R M).moduleCat_d_iCycles_apply
        (m + 1) (m + 2) a)) x
    change φ.hom (((Smith.relChainComplex 𝒰.nerve (𝒰.subnerve .rel ∅) R).d (m + 2)
      (m + 1)).hom x) = 0 at h
    rwa [Smith.relChainComplex_d] at h
  -- the cocycle on the covering of `Y`
  let 𝒰' := imageCovering e 𝒰
  let b := nerveMapAlong (𝒱 := 𝒰') (𝒰 := 𝒰) e.symm (imageCoveringVertex e 𝒰)
    fun V y hy => by simpa [imageCoveringVertex] using hy
  let φ' : (Smith.relChainComplex 𝒰'.nerve (𝒰'.subnerve .rel ∅) R).X (m + 1) ⟶ N :=
    ModuleCat.ofHom (ε.toLinearMap ∘ₗ φ.hom ∘ₗ Smith.RelChain.crossMap R (m + 1) _ _ b)
  have hdφ' : ((Smith.relCochainComplex 𝒰'.nerve (𝒰'.subnerve .rel ∅) R N).d (m + 1)
      (m + 2)).hom φ' = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    change φ'.hom (((Smith.relChainComplex 𝒰'.nerve (𝒰'.subnerve .rel ∅) R).d (m + 2)
      (m + 1)).hom x) = 0
    rw [Smith.relChainComplex_d]
    exact (congrArg (fun t => ε (φ.hom t)) (Smith.RelChain.boundary_crossMap R (m + 1)
      (notMem_subnerve_empty 𝒰') (notMem_subnerve_empty 𝒰) b x).symm).trans
      ((congrArg ε (hdφ _)).trans (map_zero ε))
  -- it bounds a cochain on a refinement
  let a' := (Smith.relCochainComplex 𝒰'.nerve (𝒰'.subnerve .rel ∅) R N).moduleCatCyclesMk φ'
    (m + 2) (CochainComplex.next ℕ _) hdφ'
  obtain ⟨𝒲', f, hf⟩ := exists_map_eq_zero_of_ι_eq_zero (cohomologyDiagram PUnit.{1} Y .rel ∅ N
    (m + 1)) (j := 𝒰') (x := (Smith.relCochainComplex 𝒰'.nerve (𝒰'.subnerve .rel ∅) R N).homologyπ
      (m + 1) a') (Subsingleton.elim (α := cohomology PUnit.{1} Y ∅ N (m + 1)) _ _)
  obtain ⟨p', hp'⟩ := Refines.exists_isProjection (leOfHom f)
  rw [cohomologyDiagram_map f hp'] at hf
  obtain ⟨β, hβ⟩ := (Smith.cohomologyMap_homologyπ_succ_eq_zero_iff _ _ a').1 hf
  have hiC : (Smith.relCochainComplex 𝒰'.nerve (𝒰'.subnerve .rel ∅) R N).iCycles (m + 1) a' = φ' :=
    HomologicalComplex.iCycles_moduleCatCyclesMk ..
  have hβ' : ∀ t, φ'.hom (Smith.RelChain.crossMap R (m + 1) _ _ hp'.simplicialMap t) =
      β.hom (Smith.RelChain.boundary R m t) := fun t => by
    have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hβ) t
    rw [hiC, Smith.relChainComplex_d] at h
    exact h
  -- carry the cochain back
  let 𝒲 := imageCovering e.symm 𝒲'
  let c := nerveMapAlong (𝒱 := 𝒲) (𝒰 := 𝒲') e (imageCoveringVertex e.symm 𝒲')
    fun V y hy => by simpa [imageCoveringVertex] using hy
  have hp : IsProjection 𝒲 𝒰 (imageCoveringVertex e 𝒰 ∘ p' ∘ imageCoveringVertex e.symm 𝒲') :=
    fun V y hy => hp' (imageCoveringVertex e.symm 𝒲' V)
      (show e.symm (e y) ∈ V.val by rwa [e.symm_apply_apply])
  have href : 𝒲.Refines 𝒰 := fun V hV => by
    obtain ⟨U, hU, hVU⟩ := leOfHom f _ hV
    exact ⟨_, hU, fun y hy => hVU (show e.symm (e y) ∈ V by rwa [e.symm_apply_apply])⟩
  rw [← toCohomology_projection_apply href hp]
  refine (congrArg _ ?_).trans (map_zero (toCohomology .rel ∅ M (m + 1) 𝒲).hom)
  refine (Smith.cohomologyMap_homologyπ_succ_eq_zero_iff _ _ a).2
    ⟨ModuleCat.ofHom (ε.symm.toLinearMap ∘ₗ β.hom ∘ₗ Smith.RelChain.crossMap R m _ _ c), ?_⟩
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  rw [Smith.relChainComplex_d]
  change φ.hom (Smith.RelChain.crossMap R (m + 1) _ _ hp.simplicialMap x) =
    ε.symm (β.hom (Smith.RelChain.crossMap R m _ _ c (Smith.RelChain.boundary R m x)))
  rw [← Smith.RelChain.boundary_crossMap R m (notMem_subnerve_empty 𝒲)
    (notMem_subnerve_empty 𝒲') c x, ← hβ']
  change _ = ε.symm (ε (φ.hom (Smith.RelChain.crossMap R (m + 1) _ _ b _)))
  rw [ε.symm_apply_apply]
  have h₁ := Smith.RelChain.crossMap_crossMap R (m + 1) (L := 𝒲.subnerve .rel ∅)
    (L'' := 𝒰'.subnerve .rel ∅) (notMem_subnerve_empty 𝒲') c hp'.simplicialMap x
  have h₂ := Smith.RelChain.crossMap_crossMap R (m + 1) (L := 𝒲.subnerve .rel ∅)
    (L'' := 𝒰.subnerve .rel ∅) (notMem_subnerve_empty 𝒰') (hp'.simplicialMap.comp c) b x
  have h₃ : b.comp (hp'.simplicialMap.comp c) = hp.simplicialMap :=
    DFunLike.coe_injective (by rw [SimplicialMap.coe_comp, SimplicialMap.coe_comp]; rfl)
  rw [h₃] at h₂
  exact congrArg φ.hom ((congrArg _ h₁).trans h₂).symm

end TopComb.Cech
