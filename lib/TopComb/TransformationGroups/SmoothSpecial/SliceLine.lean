module

public import TopComb.TransformationGroups.SmoothSpecial.SmoothingOver

/-!
# Slices of `M × ℝ`

Let `G` act on `M × ℝ` by `g (p, t) = (g p, t)`. This file gives the slices of `M × ℝ` that belong
to the product slices of `M`, and the local smoothing of equivariant maps over `X` and over `X × ℝ`.
The second case is used for homotopies of equivariant maps over `X` (Section VI.6 of G. E. Bredon,
*Introduction to Compact Transformation Groups*, Academic Press, 1972).
-/

@[expose] public section

noncomputable section

open Set Function MulAction Manifold Topology Filter

open scoped ContDiff Manifold

namespace TopComb

/-- The trivial action on the parameter space `ℝ`. It is a definition, to be used as a local
instance. -/
@[instance_reducible]
def trivialMulActionReal (G : Type*) [Group G] : MulAction G ℝ where
  smul _ t := t
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

attribute [local instance] trivialMulActionReal

variable {G : Type*} [Group G] {X : Type*} [TopologicalSpace X]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [MulAction G M]
  {φ : M → X}

omit [TopologicalSpace M] in
/-- The action of `G` on `M × ℝ`. -/
theorem smul_prod_real (g : G) (p : M) (t : ℝ) : g • (p, t) = (g • p, t) := rfl

theorem IsOrbitMap.prod_real (hφ : IsOrbitMap G φ) :
    IsOrbitMap G (Prod.map φ (id : ℝ → ℝ)) where
  isOpenQuotientMap := hφ.isOpenQuotientMap.prodMap IsOpenQuotientMap.id
  eq_iff := by
    rintro ⟨p, t⟩ ⟨q, t'⟩
    rw [Prod.map_apply, Prod.map_apply, Prod.mk.injEq, hφ.eq_iff, orbitRel_apply, orbitRel_apply,
      mem_orbit_iff, mem_orbit_iff]
    constructor
    · rintro ⟨⟨g, hg⟩, h⟩
      exact ⟨g, Prod.ext hg h.symm⟩
    · rintro ⟨g, hg⟩
      exact ⟨⟨g, congrArg Prod.fst hg⟩, (congrArg Prod.snd hg).symm⟩

variable [TopologicalSpace G] {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {I : ModelWithCorners ℝ EG HG} [ChartedSpace HG G]

theorem contMDiffSMul_prod_real [ContMDiffSMul I IM ∞ G M] :
    ContMDiffSMul I (IM.prod 𝓘(ℝ, ℝ)) ∞ G (M × ℝ) where
  contMDiff_smul := by
    have h1 : ContMDiff (I.prod (IM.prod 𝓘(ℝ, ℝ))) IM ∞ fun p : G × (M × ℝ) ↦ p.1 • p.2.1 :=
      contMDiff_fst.smul (contMDiff_fst.comp contMDiff_snd)
    exact h1.prodMk (contMDiff_snd.comp contMDiff_snd)

variable {K : Subgroup G} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [DistribMulAction K V] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {σ : V × E → M}

/-- **The slice `σ × ℝ`.** -/
def sliceLine (σ : V × E → M) (q : V × (E × ℝ)) : M × ℝ := (σ (q.1, q.2.1), q.2.2)

theorem IsProductSlice.sliceLine (hσ : IsProductSlice I IM K σ) :
    IsProductSlice I (IM.prod 𝓘(ℝ, ℝ)) K (sliceLine σ) where
  contMDiff := by
    have h1 : ContDiff ℝ ∞ fun q : V × (E × ℝ) ↦ (q.1, q.2.1) := by fun_prop
    have h2 : ContDiff ℝ ∞ fun q : V × (E × ℝ) ↦ q.2.2 := by fun_prop
    exact (hσ.contMDiff.comp h1.contMDiff).prodMk h2.contMDiff
  smul k v y := Prod.ext (hσ.smul k v y.1) rfl
  inj := by
    rintro g ⟨v, y, t⟩ ⟨v', y', t'⟩ h
    obtain ⟨k, hk, hq⟩ := hσ.inj g (v, y) (v', y') (congrArg Prod.fst h)
    have h1 : t = t' := congrArg Prod.snd h
    rw [Prod.mk.injEq] at hq
    exact ⟨k, hk, Prod.ext hq.1 (Prod.ext hq.2 h1)⟩
  exists_section := by
    rintro ⟨v, y, t⟩
    obtain ⟨U, hU, s, hs, hsU, hs'⟩ := hσ.exists_section (v, y)
    refine ⟨U ×ˢ univ, prod_mem_nhds hU univ_mem,
      fun p ↦ ((s p.1).1, ((s p.1).2.1, ((s p.1).2.2, p.2))), ?_, ?_, ?_⟩
    · change ((s (σ (v, y))).1, ((s (σ (v, y))).2.1, ((s (σ (v, y))).2.2, t))) = _
      rw [hs]
    · have h1 : ContMDiffOn (IM.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, V × E)) ∞ (fun p : M × ℝ ↦ s p.1)
          (U ×ˢ univ) := hsU.comp contMDiffOn_fst fun p hp ↦ hp.1
      have h2 : ContMDiffOn (IM.prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, V × E).prod 𝓘(ℝ, ℝ)) ∞
          (fun p : M × ℝ ↦ ((s p.1).2, p.2)) (U ×ˢ univ) :=
        (contMDiff_snd.comp_contMDiffOn h1).prodMk contMDiffOn_snd
      have h3 : ContMDiff (𝓘(ℝ, V × E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, V × (E × ℝ)) ∞
          fun q : (V × E) × ℝ ↦ (q.1.1, (q.1.2, q.2)) := by
        have h4 : ContMDiff (𝓘(ℝ, V × E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, V × E) ∞
            (Prod.fst : (V × E) × ℝ → V × E) := contMDiff_fst
        exact (contDiff_fst.contMDiff.comp h4).prodMk_space
          ((contDiff_snd.contMDiff.comp h4).prodMk_space contMDiff_snd)
      exact (contMDiff_fst.comp_contMDiffOn h1).prodMk (h3.comp_contMDiffOn h2)
    · rintro ⟨p, t'⟩ ⟨hp, -⟩
      exact Prod.ext (hs' p hp) rfl

/-! ### Local smoothing over `X` and over `X × ℝ` -/

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*} [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [MulAction G N] {ψ : N → X}
  [LieGroup I ∞ G] [ContMDiffSMul I IM ∞ G M] [ContMDiffSMul I IN ∞ G N] [T2Space N]
  [FiniteDimensional ℝ EG] [I.Boundaryless] [T2Space G] [IsTopologicalGroup G] [CompactSpace G]
  [FiniteDimensional ℝ V] [SMulCommClass K ℝ V] [ContinuousSMul K V] [ContinuousSMul G N]
  [FiniteDimensional ℝ E] [T2Space X] {σ' : V × E → N}

/-- **Local smoothing over `X` and over `X × ℝ`, from slices.** Let `σ` and `σ'` be slices of `M`
and `N` with the same coordinates in `X`, where `V = 0`, or `K` acts transitively on the unit sphere
of `V` with linear conjugations. Then equivariant maps over `X`, and over `X × ℝ`, can be smoothed
near the image of `σ(0, y₀)`, relative to a set `T` that contains no images of points `σ(v, y)` with
`v ≠ 0`. -/
theorem IsProductSlice.isLocallySmoothable_and_line (hK : IsClosed (K : Set G))
    (hσ : IsProductSlice I IM K σ) (hσ' : IsProductSlice I IN K σ') (hφ : IsOrbitMap G φ)
    (hψ : IsOrbitMap G ψ) (hσσ' : ∀ q, ψ (σ' q) = φ (σ q))
    (hV : Subsingleton V ∨ ∃ (H : Subgroup G) (v₀ : V), IsSphereRep K H v₀ ∧
      HasLinearConjugations K H v₀) {T : Set X} (hT : ∀ v y, φ (σ (v, y)) ∈ T → v = 0) (y₀ : E) :
    IsLocallySmoothable G IM IN φ ψ T (φ (σ (0, y₀))) ∧
      ∀ t : ℝ, IsLocallySmoothable G (IM.prod 𝓘(ℝ, ℝ)) (IN.prod 𝓘(ℝ, ℝ)) (Prod.map φ (id : ℝ → ℝ))
        (Prod.map ψ (id : ℝ → ℝ)) (T ×ˢ univ) (φ (σ (0, y₀)), t) := by
  have := contMDiffSMul_prod_real (G := G) (I := I) (IM := IM) (M := M)
  have := contMDiffSMul_prod_real (G := G) (I := I) (IM := IN) (M := N)
  have : ContinuousSMul G (N × ℝ) := ContMDiffSMul.continuousSMul (I := I) (I' := IN.prod 𝓘(ℝ, ℝ)) ∞
  have hsm : IsSmoothableSlice IN K σ' ∧
      IsSmoothableSlice (IN.prod 𝓘(ℝ, ℝ)) K (TopComb.sliceLine σ') := by
    rcases hV with hV | ⟨H, v₀, h, hlin⟩
    · exact ⟨hσ'.isSmoothableSlice_of_subsingleton hK,
        hσ'.sliceLine.isSmoothableSlice_of_subsingleton hK⟩
    · exact ⟨h.isSmoothableSlice hσ' hlin, h.isSmoothableSlice hσ'.sliceLine hlin⟩
  refine ⟨hσ.isLocallySmoothable hφ hψ hσσ' hsm.1 hT y₀, fun t ↦ ?_⟩
  have h1 : ∀ q : V × (E × ℝ), Prod.map ψ (id : ℝ → ℝ) (TopComb.sliceLine σ' q) =
      Prod.map φ (id : ℝ → ℝ) (TopComb.sliceLine σ q) := fun q ↦
    Prod.ext (hσσ' (q.1, q.2.1)) rfl
  have h2 : ∀ (v : V) (y : E × ℝ), Prod.map φ (id : ℝ → ℝ) (TopComb.sliceLine σ (v, y)) ∈
      T ×ˢ univ → v = 0 := fun v y h ↦ hT v y.1 h.1
  exact hσ.sliceLine.isLocallySmoothable hφ.prod_real hψ.prod_real h1 hsm.2 h2 (y₀, t)

end TopComb
