module

public import TopComb.AlgebraicHelly.ShatterCechCoordinates
public import TopComb.AlgebraicHelly.ShatterDiagramCochains
public import TopComb.AlgebraicHelly.ShatterSingularChains

/-! # Natural comparison to the ambient-supported chain diagram

A finite open cover is restricted to its union. The chains of every
nonempty-index intersection in this union are naturally equivalent to
the supported chains in the original ambient space.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicTopology Limits Opposite TopologicalSpace Convexity

namespace TopComb.AlgebraicHelly
universe u

variable (X : TopCat.{u}) (K : Type u) [Field K]
variable {ι : Type u} [LinearOrder ι]
variable (A : ι → Opens X) (W : Opens X)

/-- Restrict each open to a fixed open ambient union. -/
def relativeCechOpen (i : ι) : Opens (TopCat.of W) :=
  ⟨Subtype.val ⁻¹' (A i : Set X), (A i).isOpen.preimage continuous_subtype_val⟩

omit [LinearOrder ι] in
theorem mem_relativeCech_inf (s : Finset ι) (z : W) :
    z ∈ s.inf (relativeCechOpen X A W) ↔ ∀ i ∈ s, z.val ∈ A i := by
  change z ∈ (↑(s.inf (relativeCechOpen X A W)) : Set W) ↔ _
  rw [Opens.coe_finset_inf, Finset.inf_eq_iInf]
  simp only [Function.comp_apply, Set.iInf_eq_iInter, Set.mem_iInter]
  rfl

/-- The intersection in the relative cover is included into original
ambient space by the composite of the two subtype inclusions. -/
def relativeCechInclusion (s : Finset ι) :
    (Opens.toTopCat (TopCat.of W)).obj (s.inf (relativeCechOpen X A W)) ⟶ X :=
  Opens.inclusion' (s.inf (relativeCechOpen X A W)) ≫ Opens.inclusion' W

omit [LinearOrder ι] in
theorem relativeCechInclusion_injective (s : Finset ι) :
    Function.Injective (relativeCechInclusion X A W s) := by
  intro x y h
  exact Subtype.ext (Subtype.ext h)

omit [LinearOrder ι] in
theorem relativeCechInclusion_range (hAW : ∀ i, A i ≤ W) (s : Finset ι) (hs : s.Nonempty) :
    Set.range (relativeCechInclusion X A W s) =
      familyIntersection X (fun i => (A i : Set X)) s := by
  ext z
  constructor
  · rintro ⟨y,rfl⟩
    exact Set.mem_iInter₂.mpr ((mem_relativeCech_inf X A W s y.val).mp y.property)
  · intro hz
    obtain ⟨i,hi⟩ := hs
    have hzW : z ∈ W := hAW i (Set.mem_iInter₂.mp hz i hi)
    let y : W := ⟨z,hzW⟩
    exact ⟨⟨y,(mem_relativeCech_inf X A W s y).mpr (Set.mem_iInter₂.mp hz)⟩,rfl⟩

/-- Pushforward of singular chains of the relative intersection. -/
def relativeCechPush (s : Finset ι) (q : ℕ) :=
  singularPushforward K (relativeCechInclusion X A W s) q

omit [LinearOrder ι] in
theorem relativeCechPush_injective (s : Finset ι) (q : ℕ) :
    Function.Injective (relativeCechPush X K A W s q) := by
  apply Finsupp.mapDomain_injective
  intro σ τ h
  ext z
  exact relativeCechInclusion_injective X A W s (ContinuousMap.congr_fun h z)

omit [LinearOrder ι] in
theorem relativeCechPush_range (hAW : ∀ i, A i ≤ W) (s : Finset ι) (hs : s.Nonempty) (q : ℕ) :
    LinearMap.range (relativeCechPush X K A W s q) =
      supportedSingularChains X K (familyIntersection X (fun i => (A i : Set X)) s) q := by
  classical
  rw [relativeCechPush, singularPushforward, Finsupp.range_lmapDomain,
    supportedSingularChains, Finsupp.supported_eq_span_single]
  congr 1
  ext z
  constructor
  · rintro ⟨σ,rfl⟩
    refine ⟨(relativeCechInclusion X A W s).hom.comp σ, ?_, rfl⟩
    rintro _ ⟨y,rfl⟩
    rw [← relativeCechInclusion_range X A W hAW s hs]
    exact ⟨σ y,rfl⟩
  · rintro ⟨σ,hσ,rfl⟩
    have hσ' (y : StdSimplex ℝ (Fin (q+1))) :
        ∀ i ∈ s, σ y ∈ A i :=
      Set.mem_iInter₂.mp (hσ ⟨y,rfl⟩)
    obtain ⟨i,hi⟩ := hs
    let τ : C(StdSimplex ℝ (Fin (q+1)), W) :=
      ⟨fun y => ⟨σ y,hAW i (hσ' y i hi)⟩,σ.continuous.subtype_mk _⟩
    let ρ : C(StdSimplex ℝ (Fin (q+1)),
      (Opens.toTopCat (TopCat.of W)).obj (s.inf (relativeCechOpen X A W))) :=
      ⟨fun y => ⟨τ y,(mem_relativeCech_inf X A W s (τ y)).mpr (hσ' y)⟩,
        τ.continuous.subtype_mk _⟩
    refine ⟨ρ,?_⟩
    congr 1

/-- Relative intersection chains and ambient supported chains are
linearly equivalent, not just equal-rank on homology. -/
def relativeCechChainEquiv (hAW : ∀ i, A i ≤ W) (s : Finset ι) (hs : s.Nonempty) (q : ℕ) :
    ((CechSingular (K := K) (relativeCechOpen X A W)).obj (op s)).X q ≃ₗ[K]
      (singularIntersectionDiagram X K (fun i => (A i : Set X))).effectiveSpace s q := by
  let f := (relativeCechPush X K A W s q).comp
    (singularChainXIso ((Opens.toTopCat (TopCat.of W)).obj
      (s.inf (relativeCechOpen X A W))) K q).hom.hom
  have hr : LinearMap.range f =
      (singularIntersectionDiagram X K (fun i => (A i : Set X))).effectiveSpace s q := by
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr
      (ConcreteCategory.bijective_of_isIso (singularChainXIso _ K q).hom).2)]
    simp [SubchainDiagram.effectiveSpace, hs.ne_empty, singularIntersectionDiagram,
      relativeCechPush_range X K A W hAW s hs q]
  refine LinearEquiv.ofBijective (f.codRestrict _ (fun z => hr ▸ LinearMap.mem_range_self f z)) ⟨?_,?_⟩
  · intro x y hh
    exact (ConcreteCategory.bijective_of_isIso (singularChainXIso _ K q).hom).1
      (relativeCechPush_injective X K A W s q (congrArg Subtype.val hh))
  · intro y
    have hy : y.val ∈ LinearMap.range f := by rw [hr]; exact y.property
    obtain ⟨x,hx⟩ := hy
    exact ⟨x,Subtype.ext hx⟩

theorem relativeCechChainEquiv_val (hAW : ∀ i, A i ≤ W) (s : Finset ι)
    (hs : s.Nonempty) (q : ℕ) (z : ((CechSingular (K := K) (relativeCechOpen X A W)).obj (op s)).X q) :
    (relativeCechChainEquiv X K A W hAW s hs q z).val =
      relativeCechPush X K A W s q ((singularChainXIso _ K q).hom z) := rfl


/-- The equivalence commutes with the singular boundary. -/
theorem relativeCechChainEquiv_boundary (hAW : ∀ i, A i ≤ W) (s : Finset ι)
    (hs : s.Nonempty) (q : ℕ)
    (z : ((CechSingular (K := K) (relativeCechOpen X A W)).obj (op s)).X (q+1)) :
    relativeCechChainEquiv X K A W hAW s hs q
      (((CechSingular (K := K) (relativeCechOpen X A W)).obj (op s)).d (q+1) q z) =
    (singularIntersectionDiagram X K (fun i => (A i : Set X))).effectiveBoundary s q
      (relativeCechChainEquiv X K A W hAW s hs (q+1) z) := by
  apply Subtype.ext
  change relativeCechPush X K A W s q ((singularChainXIso _ K q).hom
      (((CechSingular (K := K) (relativeCechOpen X A W)).obj (op s)).d (q+1) q z)) =
    singularBoundary X K q (relativeCechPush X K A W s (q+1)
      ((singularChainXIso _ K (q+1)).hom z))
  have h := ConcreteCategory.congr_hom
    (singularChainXIso_hom_boundary ((Opens.toTopCat (TopCat.of W)).obj
      (s.inf (relativeCechOpen X A W))) K q) z
  change singularBoundary _ K q ((singularChainXIso _ K (q+1)).hom z) =
    (singularChainXIso _ K q).hom
      (((CechSingular (K := K) (relativeCechOpen X A W)).obj (op s)).d (q+1) q z) at h
  rw [← h]
  exact (LinearMap.congr_fun (singularBoundary_comp_pushforward K
    (relativeCechInclusion X A W s) q) _).symm

/-- The equivalence commutes with inclusions of a larger-index
intersection into a smaller nonempty-index intersection. -/
theorem relativeCechChainEquiv_restriction (hAW : ∀ i, A i ≤ W) {s t : Finset ι}
    (h : s ⊆ t) (hs : s.Nonempty) (ht : t.Nonempty) (q : ℕ)
    (z : ((CechSingular (K := K) (relativeCechOpen X A W)).obj (op t)).X q) :
    relativeCechChainEquiv X K A W hAW s hs q
      (((CechSingular (K := K) (relativeCechOpen X A W)).map (homOfLE h).op).f q z) =
    (singularIntersectionDiagram X K (fun i => (A i : Set X))).effectiveRestriction h q
      (relativeCechChainEquiv X K A W hAW t ht q z) := by
  apply Subtype.ext
  rw [SubchainDiagram.effectiveRestriction_nonempty _ _ _ hs.ne_empty]
  change relativeCechPush X K A W s q ((singularChainXIso _ K q).hom
      (((CechSingular (K := K) (relativeCechOpen X A W)).map (homOfLE h).op).f q z)) =
    relativeCechPush X K A W t q ((singularChainXIso _ K q).hom z)
  let f := (Opens.toTopCat (TopCat.of W)).map
    (homOfLE (Finset.inf_mono h : t.inf (relativeCechOpen X A W) ≤ s.inf (relativeCechOpen X A W)))
  have hf := ConcreteCategory.congr_hom (singularChainXIso_hom_pushforward K f q) z
  change singularPushforward K f q ((singularChainXIso _ K q).hom z) =
    (singularChainXIso _ K q).hom
      (((CechSingular (K := K) (relativeCechOpen X A W)).map (homOfLE h).op).f q z) at hf
  rw [← hf]
  change ((relativeCechPush X K A W s q).comp (singularPushforward K f q))
      ((singularChainXIso _ K q).hom z) = _
  have hh : (relativeCechPush X K A W s q).comp (singularPushforward K f q) =
      relativeCechPush X K A W t q := by
    apply Finsupp.lhom_ext'
    intro σ
    apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply,Finsupp.lsingle_apply,relativeCechPush,
      singularPushforward_single]
    rfl
  rw [hh]

end TopComb.AlgebraicHelly
