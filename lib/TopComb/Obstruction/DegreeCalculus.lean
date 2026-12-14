module

public import PaperLib.Analysis.BrouwerDegree.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex

@[expose] public section

/-!
# Brouwer degree calculus

General rules for the Brouwer degree `TauCeti.brouwerDegree`:

* `TopComb.HomologicalOrientation.localDegree_eq_add`: the local degree of a map of manifolds is
  additive over two open embeddings whose images cover the fibre and do not overlap on it;
* `TopComb.OrientationCalculus.localDegree_comp_of_fiber`: the local degree of `h ∘ g` at `h y`
  is the product of the local degrees, for `h` injective over `y` (three manifolds, modelled on
  possibly different spaces); `TopComb.HomologicalOrientation.localDegree_comp_of_fiber` is the
  case of a self-map `h`;
* `TopComb.brouwerDegree_eq_add`: additivity of the Brouwer degree over two open subsets that
  contain the zeros and do not overlap on them.
-/

noncomputable section

open CategoryTheory Module Set Topology TopologicalSpace

namespace TopComb

namespace OrientationCalculus

open TauCeti TauCeti.HomologicalOrientation

section Composition

variable {M N P E F G : Type} [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
  [TopologicalSpace P] [T2Space P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] [ChartedSpace G P]
  {n : ℕ} (o : HomologicalOrientation M E n) (o' : HomologicalOrientation N F n)
  (o'' : HomologicalOrientation P G n) (hE : finrank ℝ E = n) (hF : finrank ℝ F = n)
  (hG : finrank ℝ G = n)

include hG in
/-- **Composition with a map injective over a point.** For `h : N → P` with `h⁻¹(h y) = {y}` and
a compact fibre `g⁻¹(y)`, the local degree of `h ∘ g` at `h y` is the local degree of `g` at `y`
times the local degree of `h` at `h y`. -/
theorem localDegree_comp_of_fiber (g : C(M, N)) (h : C(N, P)) {y : N}
    (hfib : h ⁻¹' {h y} = {y}) (hK : IsCompact (g ⁻¹' {y})) :
    o.localDegree o'' hE (h.comp g) (h y) =
      o.localDegree o' hE g y * o'.localDegree o'' hF h (h y) := by
  set T := h ⁻¹' {h y} with hTdef
  have hT : IsCompact T := hfib ▸ isCompact_singleton
  have hgT : IsCompact (g ⁻¹' T) := by rw [hfib]; exact hK
  have hcls : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) g subset_rfl n
      (o.fundamentalClassOn hE hgT) = o.localDegree o' hE g y • o'.fundamentalClassOn hF hT := by
    rw [← sub_eq_zero]
    refine eq_zero_of_forall_localHomologyRestriction_eq_zero _ hF hT _ fun x hx => ?_
    have hxy : x = y := by
      have : x ∈ ({y} : Set N) := hfib ▸ hx
      exact this
    subst hxy
    rw [map_sub, map_zsmul, o.localHomologyRestriction_localHomologyMap_fundamentalClassOn o' hE
      g hgT hx, o'.localHomologyRestriction_fundamentalClassOn hF hT hx, sub_self]
  have hK' : IsCompact ((h.comp g) ⁻¹' {h y}) := hgT
  rw [localDegree_eq_iff o o'' hE hG _ hK', mul_zsmul,
    ← localHomologyMap_fundamentalClassOn_preimage_singleton o' o'' hF h hT, ← map_zsmul,
    ← hcls, ← ConcreteCategory.comp_apply, localHomologyMap_comp]

end Composition

end OrientationCalculus

namespace HomologicalOrientation

open TauCeti TauCeti.HomologicalOrientation

variable {M N E F : Type} [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
  {n : ℕ} (o : HomologicalOrientation M E n) (o' : HomologicalOrientation N F n)
  (hE : finrank ℝ E = n)

/-- The fundamental class along `j⁻¹(K)`, pushed forward along an open embedding `j`, restricts
to the local orientation at a point of `K` in the image of `j`. -/
private theorem localHomologyRestriction_push_of_mem {M₁ : Type} [TopologicalSpace M₁]
    [T2Space M₁] [ChartedSpace E M₁] {j : C(M₁, M)} (hj : IsOpenEmbedding j) {K : Set M}
    (hK : IsCompact (j ⁻¹' K)) {x : M} (hx : x ∈ K) (hr : x ∈ range j) :
    localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) (singleton_subset_iff.2 hx) n
      (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) j subset_rfl n
        ((o.comap hj).fundamentalClassOn hE hK)) = (o x).val := by
  have hsub : j ⁻¹' {x} ⊆ j ⁻¹' K := preimage_mono (singleton_subset_iff.2 hx)
  rw [← ConcreteCategory.comp_apply, localHomologyMap_comp_localHomologyRestriction,
    ← localHomologyRestriction_comp_localHomologyMap _ j hsub subset_rfl n,
    ConcreteCategory.comp_apply,
    (o.comap hj).localHomologyRestriction_fundamentalClassOn_of_subset hE hK
      (hK.of_isClosed_subset (isClosed_singleton.preimage j.continuous) hsub) hsub]
  obtain ⟨x', rfl⟩ := hr
  have hc : IsCompact ({j x'} : Set M) := isCompact_singleton
  rw [TauCeti.localHomologyMap_fundamentalClassOn_comap hE o j hj hc
    (singleton_subset_iff.2 ⟨x', rfl⟩), fundamentalClassOn_singleton]

/-- The fundamental class along `j⁻¹(K)`, pushed forward along an open embedding `j`, restricts
to `0` at a point of `K` outside the image of `j`. -/
private theorem localHomologyRestriction_push_of_notMem {M₁ : Type} [TopologicalSpace M₁]
    [T2Space M₁] [ChartedSpace E M₁] {j : C(M₁, M)} (hj : IsOpenEmbedding j) {K : Set M}
    (hK : IsCompact (j ⁻¹' K)) {x : M} (hx : x ∈ K) (hr : x ∉ range j) :
    localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) (singleton_subset_iff.2 hx) n
      (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) j subset_rfl n
        ((o.comap hj).fundamentalClassOn hE hK)) = 0 := by
  have hsub' : j ⁻¹' {x} ⊆ ∅ := fun z (hz : j z = x) ↦ hr ⟨z, hz⟩
  rw [← ConcreteCategory.comp_apply, localHomologyMap_comp_localHomologyRestriction,
    ← localHomologyRestriction_comp_localHomologyMap _ j (empty_subset _) hsub' n,
    ConcreteCategory.comp_apply,
    (isZero_localHomology_empty (A := ModuleCat.{0} ℤ) _ n).eq_of_tgt
      (localHomologyRestriction _ (empty_subset _) n) 0]
  simp

/-- **Additivity of the local degree.** Let `j₁ : M₁ → M` and `j₂ : M₂ → M` be open embeddings
whose images cover the compact fibre `f⁻¹(y)` and do not overlap on it. Then the local degree of
`f` at `y` is the sum of the local degrees of `f ∘ j₁` and `f ∘ j₂`, for the pulled-back
orientations. -/
theorem localDegree_eq_add (hF : finrank ℝ F = n) (f : C(M, N)) {y : N}
    {M₁ M₂ : Type} [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace E M₁]
    [TopologicalSpace M₂] [T2Space M₂] [ChartedSpace E M₂]
    {j₁ : C(M₁, M)} (hj₁ : IsOpenEmbedding j₁) {j₂ : C(M₂, M)} (hj₂ : IsOpenEmbedding j₂)
    (hK : IsCompact (f ⁻¹' {y})) (hcov : f ⁻¹' {y} ⊆ range j₁ ∪ range j₂)
    (hdisj : ∀ x ∈ f ⁻¹' {y}, x ∈ range j₁ → x ∉ range j₂) :
    o.localDegree o' hE f y =
      (o.comap hj₁).localDegree o' hE (f.comp j₁) y +
        (o.comap hj₂).localDegree o' hE (f.comp j₂) y := by
  set K := f ⁻¹' {y} with hKdef
  -- The parts of the fibre in the two images are compact.
  have hK₁ : IsCompact (K ∩ (range j₂)ᶜ) :=
    hK.inter_right (hj₂.isOpen_range.isClosed_compl)
  have hK₂ : IsCompact (K ∩ (range j₁)ᶜ) :=
    hK.inter_right (hj₁.isOpen_range.isClosed_compl)
  have hpre₁ : j₁ ⁻¹' K = j₁ ⁻¹' (K ∩ (range j₂)ᶜ) := by
    ext z
    simp only [mem_preimage, mem_inter_iff, mem_compl_iff]
    exact ⟨fun h ↦ ⟨h, hdisj _ h ⟨z, rfl⟩⟩, fun h ↦ h.1⟩
  have hpre₂ : j₂ ⁻¹' K = j₂ ⁻¹' (K ∩ (range j₁)ᶜ) := by
    ext z
    simp only [mem_preimage, mem_inter_iff, mem_compl_iff]
    exact ⟨fun h ↦ ⟨h, fun h₁ ↦ hdisj _ h h₁ ⟨z, rfl⟩⟩, fun h ↦ h.1⟩
  have hc₁ : IsCompact (j₁ ⁻¹' K) := hpre₁ ▸
    isCompact_preimage_of_isOpenEmbedding_subset_range hj₁ hK₁ fun x hx ↦
      (hcov hx.1).resolve_right hx.2
  have hc₂ : IsCompact (j₂ ⁻¹' K) := hpre₂ ▸
    isCompact_preimage_of_isOpenEmbedding_subset_range hj₂ hK₂ fun x hx ↦
      (hcov hx.1).resolve_left hx.2
  -- The fundamental class along `K` is the sum of the two pushed-forward classes.
  have hsum : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) j₁ subset_rfl n
        ((o.comap hj₁).fundamentalClassOn hE hc₁) +
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) j₂ subset_rfl n
        ((o.comap hj₂).fundamentalClassOn hE hc₂) = o.fundamentalClassOn hE hK := by
    refine o.eq_fundamentalClassOn hE hK fun x hx ↦ ?_
    rw [map_add]
    rcases hcov hx with h₁ | h₂
    · rw [localHomologyRestriction_push_of_mem o hE hj₁ hc₁ hx h₁,
        localHomologyRestriction_push_of_notMem o hE hj₂ hc₂ hx (hdisj x hx h₁), add_zero]
    · rw [localHomologyRestriction_push_of_notMem o hE hj₁ hc₁ hx fun h₁ ↦ hdisj x hx h₁ h₂,
        localHomologyRestriction_push_of_mem o hE hj₂ hc₂ hx h₂, zero_add]
  rw [localDegree_eq_iff o o' hE hF f hK, ← hsum, map_add,
    ← ConcreteCategory.comp_apply, localHomologyMap_comp,
    ← ConcreteCategory.comp_apply, localHomologyMap_comp,
    localHomologyMap_fundamentalClassOn_preimage_singleton (o.comap hj₁) o' hE _ hc₁,
    localHomologyMap_fundamentalClassOn_preimage_singleton (o.comap hj₂) o' hE _ hc₂]
  exact (add_zsmul _ _ _).symm

/-- **Composition with a map of the target that is injective over a point.** For `h : N → N`
with `h⁻¹(h y) = {y}` and a compact fibre `g⁻¹(y)`, the local degree of `h ∘ g` at `h y` is the
local degree of `g` at `y` times the local degree of `h` at `h y`. -/
theorem localDegree_comp_of_fiber (hF : finrank ℝ F = n) (g : C(M, N)) (h : C(N, N)) {y : N}
    (hfib : h ⁻¹' {h y} = {y}) (hK : IsCompact (g ⁻¹' {y})) :
    o.localDegree o' hE (h.comp g) (h y) =
      o.localDegree o' hE g y * o'.localDegree o' hF h (h y) :=
  OrientationCalculus.localDegree_comp_of_fiber o o' o' hE hF hF g h hfib hK

end HomologicalOrientation

end TopComb

namespace TopComb

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A fixed coordinate equivalence of `E` with the Euclidean space of its dimension. -/
def euclidCoord (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
  ((Module.finBasis ℝ E).equivFun.trans
    (EuclideanSpace.equiv (Fin (finrank ℝ E)) ℝ).symm.toLinearEquiv).toContinuousLinearEquiv

/-- A fixed homological orientation of `ℝ^d`. -/
def euclidOrientation (d : ℕ) :
    HomologicalOrientation (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) d :=
  (HomologicalOrientation.nonempty_of_simplyConnectedSpace
    (M := EuclideanSpace ℝ (Fin d)) (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d))).some

/-- The Brouwer degree as a local degree on the image of `Ω` in coordinates. -/
private theorem brouwerDegree_eq_localDegree_coord {f : E → E} {Ω : Set E} {p : E}
    (hΩ : IsOpen Ω) (hf : ContinuousOn f Ω) :
    brouwerDegree f Ω p =
      ((euclidOrientation (finrank ℝ E)).comap
          (⟨euclidCoord E '' Ω, (euclidCoord E).toHomeomorph.isOpen_image.2 hΩ⟩ :
            Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))).isOpenEmbedding').localDegree
        (euclidOrientation (finrank ℝ E)) (finrank_euclideanSpace_fin (𝕜 := ℝ))
        ⟨fun y ↦ euclidCoord E (f ((euclidCoord E).symm y.1)),
          (euclidCoord E).continuous.comp <| hf.comp_continuous
            ((euclidCoord E).symm.continuous.comp continuous_subtype_val) fun y ↦ by
              rcases y.2 with ⟨x, hx, hxy⟩
              rw [← hxy, ContinuousLinearEquiv.symm_apply_apply]; exact hx⟩
        (euclidCoord E p) := by
  rw [brouwerDegree_def f Ω p (euclidCoord E) (euclidOrientation _), dite_eq_left_of_eq_true
    (eq_true ⟨hΩ, hf⟩)]

/-- **Additivity of the Brouwer degree.** If the zeros of `f - p` in the open set `Ω` form a
compact set contained in `Ω₁ ∪ Ω₂` for open `Ω₁, Ω₂ ⊆ Ω`, and none lies in `Ω₁ ∩ Ω₂`, then
`deg(f, Ω, p) = deg(f, Ω₁, p) + deg(f, Ω₂, p)`. -/
theorem brouwerDegree_eq_add {f : E → E} {Ω Ω₁ Ω₂ : Set E} {p : E} (hΩ : IsOpen Ω)
    (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂) (h₁ : Ω₁ ⊆ Ω) (h₂ : Ω₂ ⊆ Ω) (hf : ContinuousOn f Ω)
    (hK : IsCompact {x ∈ Ω | f x = p}) (hcov : ∀ x ∈ Ω, f x = p → x ∈ Ω₁ ∪ Ω₂)
    (hdisj : ∀ x ∈ Ω₁, x ∈ Ω₂ → f x ≠ p) :
    brouwerDegree f Ω p = brouwerDegree f Ω₁ p + brouwerDegree f Ω₂ p := by
  set L := euclidCoord E
  set o := euclidOrientation (finrank ℝ E)
  have hLL : ∀ x, (euclidCoord E).symm (L x) = x := fun x ↦ (euclidCoord E).symm_apply_apply x
  rw [brouwerDegree_eq_localDegree_coord hΩ hf, brouwerDegree_eq_localDegree_coord hΩ₁ (hf.mono h₁),
    brouwerDegree_eq_localDegree_coord hΩ₂ (hf.mono h₂)]
  set U : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E))) := ⟨L '' Ω, L.toHomeomorph.isOpen_image.2 hΩ⟩
  set U₁ : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E))) :=
    ⟨L '' Ω₁, L.toHomeomorph.isOpen_image.2 hΩ₁⟩
  set U₂ : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E))) :=
    ⟨L '' Ω₂, L.toHomeomorph.isOpen_image.2 hΩ₂⟩
  have hU₁ : U₁ ≤ U := image_mono h₁
  have hU₂ : U₂ ≤ U := image_mono h₂
  let ι₁ : C(U₁, U) := ⟨Set.inclusion hU₁, continuous_inclusion hU₁⟩
  let ι₂ : C(U₂, U) := ⟨Set.inclusion hU₂, continuous_inclusion hU₂⟩
  have hι₁ : IsOpenEmbedding ι₁ := Opens.isOpenEmbedding_of_le hU₁
  have hι₂ : IsOpenEmbedding ι₂ := Opens.isOpenEmbedding_of_le hU₂
  have hcomap₁ : (o.comap U.isOpenEmbedding').comap hι₁ = o.comap U₁.isOpenEmbedding' := by
    rw [HomologicalOrientation.comap_comap]
  have hcomap₂ : (o.comap U.isOpenEmbedding').comap hι₂ = o.comap U₂.isOpenEmbedding' := by
    rw [HomologicalOrientation.comap_comap]
  rw [← hcomap₁, ← hcomap₂]
  refine HomologicalOrientation.localDegree_eq_add _ _ _ (finrank_euclideanSpace_fin (𝕜 := ℝ))
    _ hι₁ hι₂ ?_ ?_ ?_
  · rw [U.isOpenEmbedding'.isEmbedding.isCompact_iff]
    convert hK.image L.continuous using 1
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      rcases z.2 with ⟨x, hx, hxy⟩
      simp only [mem_preimage, ContinuousMap.coe_mk, mem_singleton_iff, ← hxy,
        EmbeddingLike.apply_eq_iff_eq, hLL] at hz
      exact ⟨x, ⟨hx, hz⟩, hxy⟩
    · rintro ⟨x, ⟨hx, hfx⟩, rfl⟩
      exact ⟨⟨L x, ⟨x, hx, rfl⟩⟩, by simp [hLL, hfx], rfl⟩
  · rintro ⟨_, x, hx, rfl⟩ hz
    simp only [mem_preimage, ContinuousMap.coe_mk, mem_singleton_iff,
      EmbeddingLike.apply_eq_iff_eq, hLL] at hz
    rcases hcov x hx hz with hx₁ | hx₂
    · exact Or.inl ⟨⟨L x, x, hx₁, rfl⟩, rfl⟩
    · exact Or.inr ⟨⟨L x, x, hx₂, rfl⟩, rfl⟩
  · rintro ⟨_, x, hx, rfl⟩ hz ⟨⟨_, x₁, hx₁, h₁e⟩, he₁⟩ ⟨⟨_, x₂, hx₂, h₂e⟩, he₂⟩
    simp only [mem_preimage, ContinuousMap.coe_mk, mem_singleton_iff,
      EmbeddingLike.apply_eq_iff_eq, hLL] at hz
    have e₁ : x₁ = x := L.injective (h₁e.trans (congrArg Subtype.val he₁))
    have e₂ : x₂ = x := L.injective (h₂e.trans (congrArg Subtype.val he₂))
    exact hdisj x (e₁ ▸ hx₁) (e₂ ▸ hx₂) hz

end TopComb

namespace TopComb

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Composition with a homeomorphism of the target**: for a homeomorphism `h` of `E`,
`deg(h ∘ f, Ω, h p) = deg(f, Ω, p) · deg(h, E, h p)`. -/
theorem brouwerDegree_comp_homeomorph (h : E ≃ₜ E) (f : E → E) (Ω : Set E) (p : E) :
    brouwerDegree (h ∘ f) Ω (h p) = brouwerDegree f Ω p * brouwerDegree h univ (h p) := by
  by_cases hc : IsOpen Ω ∧ ContinuousOn f Ω
  · obtain ⟨hΩ, hf⟩ := hc
    have hhf : ContinuousOn (h ∘ f) Ω := h.continuous.comp_continuousOn hf
    rw [brouwerDegree_eq_localDegree_coord hΩ hhf, brouwerDegree_eq_localDegree_coord hΩ hf,
      brouwerDegree_eq_localDegree_coord isOpen_univ h.continuous.continuousOn]
    set L := euclidCoord E
    set o := euclidOrientation (finrank ℝ E)
    have hd := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := finrank ℝ E)
    let h' : C(EuclideanSpace ℝ (Fin (finrank ℝ E)), EuclideanSpace ℝ (Fin (finrank ℝ E))) :=
      ⟨fun y => L (h (L.symm y)), by fun_prop⟩
    have hfib : h' ⁻¹' {h' (L p)} = {L p} := by
      ext y
      simp only [mem_preimage, mem_singleton_iff, h', ContinuousMap.coe_mk,
        EmbeddingLike.apply_eq_iff_eq, ContinuousLinearEquiv.symm_apply_apply]
      constructor
      · intro hy; rw [← hy]; exact (L.apply_symm_apply y).symm
      · rintro rfl; exact L.symm_apply_apply p
    have hhp : L (h p) = h' (L p) := by simp [h']
    set U : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E))) :=
      ⟨L '' Ω, L.toHomeomorph.isOpen_image.2 hΩ⟩
    set g : C(U, EuclideanSpace ℝ (Fin (finrank ℝ E))) :=
      ⟨fun y ↦ L (f (L.symm y.1)), L.continuous.comp <| hf.comp_continuous
        (L.symm.continuous.comp continuous_subtype_val) fun y ↦ by
          rcases y.2 with ⟨x, hx, hxy⟩
          rw [← hxy, ContinuousLinearEquiv.symm_apply_apply]; exact hx⟩
    have hcomp : (⟨fun y ↦ L ((h ∘ f) (L.symm y.1)), L.continuous.comp <| hhf.comp_continuous
        (L.symm.continuous.comp continuous_subtype_val) fun y ↦ by
          rcases y.2 with ⟨x, hx, hxy⟩
          rw [← hxy, ContinuousLinearEquiv.symm_apply_apply]; exact hx⟩ :
          C(U, EuclideanSpace ℝ (Fin (finrank ℝ E)))) = h'.comp g := by
      ext y; simp [h', g]
    rw [hcomp, hhp]
    by_cases hK : IsCompact (g ⁻¹' {L p})
    · rw [HomologicalOrientation.localDegree_comp_of_fiber _ o hd hd g h' hfib hK]
      congr 1
      set Uu : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E))) :=
        ⟨L '' univ, L.toHomeomorph.isOpen_image.2 isOpen_univ⟩
      have hj : IsOpenEmbedding (⟨Subtype.val, continuous_subtype_val⟩ :
          C(Uu, EuclideanSpace ℝ (Fin (finrank ℝ E)))) := Uu.isOpenEmbedding'
      rw [← HomologicalOrientation.localDegree_comap_comp o o hd hd hj h']
      · rfl
      · intro y _; exact ⟨⟨y, L.symm y, mem_univ _, L.apply_symm_apply y⟩, rfl⟩
    · have hK' : ¬IsCompact ((h'.comp g) ⁻¹' {h' (L p)}) := by
        rwa [ContinuousMap.coe_comp, Set.preimage_comp, hfib]
      rw [HomologicalOrientation.localDegree_of_not_isCompact _ _ _ _ hK',
        HomologicalOrientation.localDegree_of_not_isCompact _ _ _ _ hK, zero_mul]
  · rcases not_and_or.1 hc with hΩ | hf
    · rw [brouwerDegree_of_not_isOpen hΩ, brouwerDegree_of_not_isOpen hΩ, zero_mul]
    · have : ¬ContinuousOn (h ∘ f) Ω := fun h' => hf <| by
        have := h.symm.continuous.comp_continuousOn h'
        simpa [Function.comp_def] using this
      rw [brouwerDegree_of_not_continuousOn this, brouwerDegree_of_not_continuousOn hf, zero_mul]

/-- **Excision**: if the zeros of `f - p` in the open set `Ω` form a compact set contained in the
open set `Ω₁ ⊆ Ω`, then `deg(f, Ω₁, p) = deg(f, Ω, p)`. -/
theorem brouwerDegree_eq_of_zeros_subset {f : E → E} {Ω Ω₁ : Set E} {p : E} (hΩ : IsOpen Ω)
    (hΩ₁ : IsOpen Ω₁) (h₁ : Ω₁ ⊆ Ω) (hf : ContinuousOn f Ω) (hK : IsCompact {x ∈ Ω | f x = p})
    (hzero : ∀ x ∈ Ω, f x = p → x ∈ Ω₁) :
    brouwerDegree f Ω₁ p = brouwerDegree f Ω p := by
  rw [brouwerDegree_eq_add hΩ hΩ₁ isOpen_empty h₁ (empty_subset _) hf hK
    (fun x hx hfx => Or.inl (hzero x hx hfx)) (fun x _ hx => absurd hx (notMem_empty x)),
    brouwerDegree_empty, add_zero]

/-- The degree of a linear automorphism `T` at `0` is the sign of its determinant. -/
theorem brouwerDegree_continuousLinearEquiv (T : E ≃L[ℝ] E) :
    brouwerDegree T univ 0 = SignType.sign (T : E →L[ℝ] E).det := by
  have hK : IsCompact {x ∈ (univ : Set E) | T x = 0} := by
    convert (isCompact_singleton (x := (0 : E))) using 1
    ext x; simp
  rw [← brouwerDegree_eq_of_zeros_subset isOpen_univ (Metric.isOpen_ball (x := (0 : E))
    (ε := 1)) (subset_univ _) T.continuous.continuousOn hK
    (fun x _ hx => by simp [(T.map_eq_zero_iff).1 hx])]
  refine brouwerDegree_eq_sign_det_of_unique Metric.isOpen_ball Metric.isBounded_ball
    T.continuous.continuousOn (Metric.mem_ball_self one_pos) (map_zero T)
    (fun x _ hx => (T.map_eq_zero_iff).1 hx) (T : E →L[ℝ] E).hasFDerivAt ?_
  exact (LinearEquiv.isUnit_det' T.toLinearEquiv).ne_zero

omit [FiniteDimensional ℝ E] in
theorem sign_det_continuousLinearEquiv_eq (T : E ≃L[ℝ] E) :
    SignType.sign (T : E →L[ℝ] E).det = 1 ∨ SignType.sign (T : E →L[ℝ] E).det = -1 := by
  have h : (T : E →L[ℝ] E).det ≠ 0 := (LinearEquiv.isUnit_det' T.toLinearEquiv).ne_zero
  rcases h.lt_or_gt with h | h
  · right; simp [h]
  · left; simp [h]

/-- **Composition with a linear automorphism of the target**:
`deg(T ∘ f, Ω, 0) = sign (det T) · deg(f, Ω, 0)`. -/
theorem brouwerDegree_linear_comp (T : E ≃L[ℝ] E) (f : E → E) (Ω : Set E) :
    brouwerDegree (T ∘ f) Ω 0 = SignType.sign (T : E →L[ℝ] E).det * brouwerDegree f Ω 0 := by
  have := brouwerDegree_comp_homeomorph T.toHomeomorph f Ω 0
  simp only [ContinuousLinearEquiv.coe_toHomeomorph, map_zero] at this
  rw [this, brouwerDegree_continuousLinearEquiv, mul_comm]

omit [FiniteDimensional ℝ E] in
theorem det_comp_clm (f g : E →L[ℝ] E) : (f.comp g).det = f.det * g.det :=
  LinearMap.det_comp (f : E →ₗ[ℝ] E) (g : E →ₗ[ℝ] E)

omit [FiniteDimensional ℝ E] in
/-- The sign of `det (σ⁻¹ ∘ T)` is the product of the signs of `det T` and `det σ`. -/
theorem sign_det_trans_symm (σ T : E ≃L[ℝ] E) :
    (SignType.sign ((T.trans σ.symm : E ≃L[ℝ] E) : E →L[ℝ] E).det : ℤ) =
      SignType.sign (T : E →L[ℝ] E).det * SignType.sign (σ : E →L[ℝ] E).det := by
  have hc : ((T.trans σ.symm : E ≃L[ℝ] E) : E →L[ℝ] E) =
      (σ.symm : E →L[ℝ] E).comp (T : E →L[ℝ] E) := rfl
  have hσ : (σ.symm : E →L[ℝ] E).det * (σ : E →L[ℝ] E).det = 1 := by
    rw [← det_comp_clm]
    simp only [ContinuousLinearEquiv.coe_symm_comp_coe]
    exact LinearMap.det_id
  have hs : SignType.sign (σ.symm : E →L[ℝ] E).det = SignType.sign (σ : E →L[ℝ] E).det := by
    have h0 : (σ : E →L[ℝ] E).det ≠ 0 := fun h => by simp [h] at hσ
    rcases h0.lt_or_gt with h | h
    · have : (σ.symm : E →L[ℝ] E).det < 0 := by nlinarith
      rw [sign_neg h, sign_neg this]
    · have : 0 < (σ.symm : E →L[ℝ] E).det := by nlinarith
      rw [sign_pos h, sign_pos this]
  rw [hc, det_comp_clm, sign_mul, hs, mul_comm]
  push_cast; ring

/-- **Pairing by an affine symmetry.** If `A (σ u + c) = T (A u)` on `P` for linear automorphisms
`σ`, `T` and a vector `c`, then `deg(A, σ P + c, 0) = sign det T · sign det σ · deg(A, P, 0)`. -/
theorem brouwerDegree_image_of_equivariant_affine (σ T : E ≃L[ℝ] E) (c : E) {A : E → E}
    {P : Set E} (hA : ∀ u ∈ P, A (σ u + c) = T (A u)) :
    brouwerDegree A ((fun u => σ u + c) '' P) 0 =
      SignType.sign (T : E →L[ℝ] E).det * SignType.sign (σ : E →L[ℝ] E).det *
        brouwerDegree A P 0 := by
  let h : E ≃ₜ E := σ.toHomeomorph.trans (Homeomorph.addRight c)
  have hh : ∀ u, h u = σ u + c := fun u => rfl
  have hhs : ∀ v, h.symm v = σ.symm (v - c) := by
    intro v
    apply h.injective
    rw [Homeomorph.apply_symm_apply, hh, ContinuousLinearEquiv.apply_symm_apply, sub_add_cancel]
  let f : E → E := fun u => h.symm (T (A u))
  have himg : (fun u => σ u + c) '' P = h '' P := by simp only [hh]
  have key := brouwerDegree_conj_homeomorph h f P (h.symm 0)
  rw [Homeomorph.apply_symm_apply] at key
  rw [← sign_det_trans_symm, ← brouwerDegree_linear_comp]
  calc brouwerDegree A ((fun u => σ u + c) '' P) 0
      = brouwerDegree (h ∘ f ∘ h.symm) (h '' P) 0 := by
        rw [himg]
        refine brouwerDegree_congr_on fun v hv => ?_
        obtain ⟨u, hu, rfl⟩ := hv
        simp only [Function.comp_apply, Homeomorph.symm_apply_apply, f,
          Homeomorph.apply_symm_apply]
        rw [hh, hA u hu]
    _ = brouwerDegree (fun u => f u - h.symm 0) P 0 := by
        rw [key, brouwerDegree_sub_const]
    _ = brouwerDegree ((T.trans σ.symm : E ≃L[ℝ] E) ∘ A) P 0 := by
        refine brouwerDegree_congr_on fun u _ => ?_
        simp only [f, hhs, Function.comp_apply, ContinuousLinearEquiv.trans_apply]
        rw [← map_sub]
        congr 1
        abel

/-- **Pairing by a symmetry.** If linear automorphisms `σ` of the source and `T` of the target
satisfy `A (σ u) = T (A u)` on `P`, then `deg(A, σ P, 0) = ± deg(A, P, 0)`, the sign being
`sign det T · sign det σ`. -/
theorem brouwerDegree_image_of_equivariant (σ T : E ≃L[ℝ] E) {A : E → E} {P : Set E}
    (hA : ∀ u ∈ P, A (σ u) = T (A u)) :
    brouwerDegree A (σ '' P) 0 =
      SignType.sign ((T.trans σ.symm : E ≃L[ℝ] E) : E →L[ℝ] E).det * brouwerDegree A P 0 := by
  have hconj := brouwerDegree_conj_continuousLinearEquiv σ ((T.trans σ.symm) ∘ A) P 0
  rw [map_zero] at hconj
  rw [← brouwerDegree_linear_comp, ← hconj]
  refine brouwerDegree_congr_on fun v hv => ?_
  obtain ⟨u, hu, rfl⟩ := hv
  simp [hA u hu]

/-- The sign of a pairing is `±1`. -/
theorem brouwerDegree_image_of_equivariant_eq (σ T : E ≃L[ℝ] E) {A : E → E} {P : Set E}
    (hA : ∀ u ∈ P, A (σ u) = T (A u)) :
    brouwerDegree A (σ '' P) 0 = brouwerDegree A P 0 ∨
      brouwerDegree A (σ '' P) 0 = -brouwerDegree A P 0 := by
  rw [brouwerDegree_image_of_equivariant σ T hA]
  rcases sign_det_continuousLinearEquiv_eq (T.trans σ.symm) with h | h <;> rw [h] <;> simp

end TopComb

namespace TopComb

open TauCeti

/-- A sum of signs `±1` is odd iff the number of terms is odd. -/
theorem odd_sum_iff_of_eq_one_or_eq_neg_one {α : Type*} (s : Finset α) (a : α → ℤ)
    (ha : ∀ x ∈ s, a x = 1 ∨ a x = -1) : Odd (∑ x ∈ s, a x) ↔ Odd s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hodd : Odd (a x) := by
      rcases ha x (Finset.mem_insert_self x s) with h | h <;> rw [h] <;> decide
    rw [Finset.sum_insert hx, Finset.card_insert_of_notMem hx, Int.odd_add, Nat.odd_add_one,
      ← ih fun y hy => ha y (Finset.mem_insert_of_mem hy), ← Int.not_odd_iff_even]
    tauto

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Parity of the degree by counting.** If the solutions of `f x = p` in the open set `Ω` are
finitely many and `f` is a local homeomorphism at each of them, then `deg(f, Ω, p)` is odd iff
their number is odd: each has local index `±1`
(`TauCeti.HomologicalOrientation.localIndex_eq_one_or_eq_neg_one_of_isLocalHomeomorphOn`), and
the local degree is the sum of the local indices
(`TauCeti.HomologicalOrientation.localDegree_eq_sum_localIndex`). -/
theorem odd_brouwerDegree_iff {f : E → E} {Ω : Set E} {p : E} (hΩ : IsOpen Ω)
    (hf : ContinuousOn f Ω) (hfin : {x ∈ Ω | f x = p}.Finite)
    (hloc : IsLocalHomeomorphOn f {x ∈ Ω | f x = p}) :
    Odd (brouwerDegree f Ω p) ↔ Odd {x ∈ Ω | f x = p}.ncard := by
  set L := euclidCoord E
  set o := euclidOrientation (finrank ℝ E)
  have hLL : ∀ x, (euclidCoord E).symm (L x) = x := fun x ↦ (euclidCoord E).symm_apply_apply x
  have hLL' : ∀ x, L.symm (L x) = x := fun x ↦ L.symm_apply_apply x
  rw [brouwerDegree_eq_localDegree_coord hΩ hf]
  set U : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E))) := ⟨L '' Ω, L.toHomeomorph.isOpen_image.2 hΩ⟩
  set Z := {x ∈ Ω | f x = p}
  -- the fibre in coordinates
  have hfib : ∀ y : U, L (f (L.symm y.1)) = L p ↔ y.1 ∈ L '' Z := by
    rintro ⟨_, x, hx, rfl⟩
    simp only [hLL', EmbeddingLike.apply_eq_iff_eq]
    constructor
    · intro h; exact ⟨x, ⟨hx, h⟩, rfl⟩
    · rintro ⟨x', ⟨_, hx'⟩, hxx'⟩
      rw [← L.injective hxx']; exact hx'
  set g : C(U, EuclideanSpace ℝ (Fin (finrank ℝ E))) :=
    ⟨fun y ↦ euclidCoord E (f ((euclidCoord E).symm y.1)),
      (euclidCoord E).continuous.comp <| hf.comp_continuous
        ((euclidCoord E).symm.continuous.comp continuous_subtype_val) fun y ↦ by
          rcases y.2 with ⟨x, hx, hxy⟩
          rw [← hxy, ContinuousLinearEquiv.symm_apply_apply]; exact hx⟩ with hg
  have hpre : g ⁻¹' {L p} = Subtype.val ⁻¹' (L '' Z) := by
    ext y; exact hfib y
  have hLZ : L '' Z ⊆ range (Subtype.val : U → _) := by
    rintro _ ⟨x, hx, rfl⟩; exact ⟨⟨L x, x, hx.1, rfl⟩, rfl⟩
  have hfin' : (g ⁻¹' {L p}).Finite := by
    rw [hpre]; exact (hfin.image L).preimage Subtype.val_injective.injOn
  have hcard : (g ⁻¹' {L p}).ncard = Z.ncard := by
    rw [hpre, Set.ncard_preimage_of_injective_subset_range Subtype.val_injective hLZ,
      Set.ncard_image_of_injective _ L.injective]
  have hloc' : IsLocalHomeomorphOn g (g ⁻¹' {L p}) := by
    have h1 : IsLocalHomeomorphOn (Subtype.val : U → _) univ :=
      U.isOpenEmbedding'.isLocalHomeomorph.isLocalHomeomorphOn
    have h2 : IsLocalHomeomorphOn L.symm univ :=
      L.symm.toHomeomorph.isLocalHomeomorph.isLocalHomeomorphOn
    have h4 : IsLocalHomeomorphOn L univ := L.toHomeomorph.isLocalHomeomorph.isLocalHomeomorphOn
    have h43 : IsLocalHomeomorphOn (L ∘ f) Z := h4.comp hloc (mapsTo_univ _ _)
    have h21 : IsLocalHomeomorphOn (L.symm ∘ Subtype.val : U → E) univ :=
      h2.comp h1 (mapsTo_univ _ _)
    refine (h43.comp (h21.mono (subset_univ _)) fun y hy ↦ ?_ : IsLocalHomeomorphOn _ _)
    rw [hpre] at hy
    obtain ⟨x, hx, hxy⟩ := hy
    simp only [Function.comp_apply, ← hxy, hLL']; exact hx
  have ho := (o.comap U.isOpenEmbedding').localDegree_eq_sum_localIndex o
    (finrank_euclideanSpace_fin (𝕜 := ℝ)) (finrank_euclideanSpace_fin (𝕜 := ℝ)) g hfin'
  rw [ho, odd_sum_iff_of_eq_one_or_eq_neg_one _ _ fun y hy ↦
    (o.comap U.isOpenEmbedding').localIndex_eq_one_or_eq_neg_one_of_isLocalHomeomorphOn o
      (finrank_euclideanSpace_fin (𝕜 := ℝ)) hloc' (hfin'.mem_toFinset.1 hy),
    ← Set.ncard_eq_toFinset_card _ hfin', hcard]

end TopComb
