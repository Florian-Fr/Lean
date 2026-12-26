module

public import TopComb.FramedSurgery.FillingReplacement

@[expose] public section

/-!
# Families of maps of a replacement

Let `Z` be the replacement of a tube in a manifold `X`. A family of maps `Ψ : A × X → X` that is
constant on the tube and preserves its complement gives a family of maps of `Z` that is constant on
the inserted part (`TopComb.MiddleDimension.glue`). It is continuous, or smooth, if `Ψ` is.
-/

noncomputable section

open Set Function Topology Manifold Module TauCeti Metric
open TopComb.FramedSurgery

open scoped ContDiff Manifold

namespace TopComb.MiddleDimension

variable {E X Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [TopologicalSpace Z]
  [ChartedSpace E Z] {i l : ℕ}
  {φ : UnitSphere i × EuclideanSpace ℝ (Fin (l + 1)) → X}
  {h : IsSphereTube (E := E) φ} {s₁ : h.compl → Z}
  {s₂ : EuclideanSpace ℝ (Fin (i + 1)) × UnitSphere l → Z} {A : Type}

/-- The family `Ψ` is constant on the tube and preserves its complement. -/
structure IsConstantOnTube (φ : UnitSphere i × EuclideanSpace ℝ (Fin (l + 1)) → X)
    (Ψ : A × X → X) : Prop where
  apply_tube : ∀ a p, Ψ (a, φ p) = φ p
  notMem : ∀ a, ∀ x ∉ range φ, Ψ (a, x) ∉ range φ

omit [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem IsConstantOnTube.apply_of_mem {Ψ : A × X → X} (hΨ : IsConstantOnTube φ Ψ) (a : A) {x : X}
    (hx : x ∈ range φ) : Ψ (a, x) = x := by
  obtain ⟨p, rfl⟩ := hx
  exact hΨ.apply_tube a p

theorem IsConstantOnTube.mem_compl {Ψ : A × X → X} (hΨ : IsConstantOnTube φ Ψ) (a : A)
    (x : h.compl) : Ψ (a, x) ∈ h.compl := by
  by_cases hx : (x : X) ∈ range φ
  · rw [hΨ.apply_of_mem a hx]
    exact x.2
  · exact h.mem_compl_of_notMem_range (hΨ.notMem a _ hx)

open Classical in
/-- The family of maps of the replacement `Z` given by `Ψ`. -/
def glue (h : IsSphereTube (E := E) φ) (s₁ : h.compl → Z) {Ψ : A × X → X}
    (hΨ : IsConstantOnTube φ Ψ) (q : A × Z) : Z :=
  if hz : ∃ x, s₁ x = q.2 then s₁ ⟨Ψ (q.1, hz.choose), hΨ.mem_compl q.1 _⟩ else q.2

variable {Ψ : A × X → X} (hΨ : IsConstantOnTube φ Ψ)

theorem glue_left (r : IsReplacement h s₁ s₂) (a : A) (x : h.compl) :
    glue h s₁ hΨ (a, s₁ x) = s₁ ⟨Ψ (a, x), hΨ.mem_compl a x⟩ := by
  have hz : ∃ y, s₁ y = s₁ x := ⟨x, rfl⟩
  refine (dite_eq_left hz).trans (congrArg s₁ (Subtype.ext ?_))
  exact congrArg (fun y : h.compl ↦ Ψ (a, y)) (r.isOpenEmbedding_left.injective hz.choose_spec)

theorem glue_right (r : IsReplacement h s₁ s₂) (a : A) (q) :
    glue h s₁ hΨ (a, s₂ q) = s₂ q := by
  by_cases hz : ∃ y, s₁ y = s₂ q
  · obtain ⟨y, hy⟩ := hz
    obtain ⟨p, -, hp, -⟩ := (r.eq_iff y q).1 hy
    rw [← hy, glue_left hΨ r]
    exact congrArg s₁ (Subtype.ext (hΨ.apply_of_mem a ⟨p, hp⟩))
  · exact dite_eq_right hz

theorem continuous_glue [TopologicalSpace A] (r : IsReplacement h s₁ s₂) (hc : Continuous Ψ) :
    Continuous (glue h s₁ hΨ) := by
  refine continuous_iff_continuousAt.2 fun ⟨a, z⟩ ↦ ?_
  rcases r.mem_range_or z with ⟨x, rfl⟩ | ⟨q, rfl⟩
  · have h1 : IsOpenEmbedding (Prod.map (id : A → A) s₁) := .prodMap .id r.isOpenEmbedding_left
    refine (h1.continuousAt_iff (x := (a, x))).1 (Continuous.continuousAt ?_)
    have h2 : glue h s₁ hΨ ∘ Prod.map id s₁ = fun q ↦ s₁ ⟨Ψ (q.1, q.2), hΨ.mem_compl q.1 q.2⟩ :=
      funext fun q ↦ glue_left hΨ r q.1 q.2
    rw [h2]
    exact r.isOpenEmbedding_left.continuous.comp ((hc.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _)
  · have h1 : IsOpenEmbedding (Prod.map (id : A → A) s₂) := .prodMap .id r.isOpenEmbedding_right
    refine (h1.continuousAt_iff (x := (a, q))).1 (Continuous.continuousAt ?_)
    have h2 : glue h s₁ hΨ ∘ Prod.map id s₂ = fun q ↦ s₂ q.2 :=
      funext fun q ↦ glue_right hΨ r q.1 q.2
    rw [h2]
    exact r.isOpenEmbedding_right.continuous.comp continuous_snd

theorem contMDiff_glue {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    {I : ModelWithCorners ℝ F H} [TopologicalSpace A] [ChartedSpace H A]
    (r : IsReplacement h s₁ s₂) (hc : ContMDiff (I.prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ Ψ) :
    ContMDiff (I.prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (glue h s₁ hΨ) := by
  rintro ⟨a, z⟩
  rcases r.mem_range_or z with ⟨x, rfl⟩ | ⟨q, rfl⟩
  · have : Nonempty h.compl := ⟨x⟩
    let κ : Z → h.compl := invFun s₁
    have hκ (y) : κ (s₁ y) = y := leftInverse_invFun r.isOpenEmbedding_left.injective y
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ κ (s₁ x) :=
      ((r.isLocalDiffeomorph_left x).contMDiffAt_comp_iff (g := κ) le_rfl).1
        (contMDiffAt_id.congr_of_eventuallyEq (.of_forall hκ))
    have h2 : ContMDiffAt (I.prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
        (fun q : A × Z ↦ Ψ (q.1, κ q.2)) (a, s₁ x) :=
      hc.contMDiffAt.comp (a, s₁ x) (contMDiffAt_fst.prodMk (contMDiff_subtype_val.contMDiffAt.comp
        (a, s₁ x) (h1.comp (a, s₁ x) contMDiffAt_snd)))
    have h3 : ContMDiffAt (I.prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
        (fun q : A × Z ↦ (⟨Ψ (q.1, κ q.2), hΨ.mem_compl q.1 _⟩ : h.compl)) (a, s₁ x) :=
      (ContMDiffAt.subtypeVal_comp_iff h.compl _ _).1 h2
    refine ((r.isLocalDiffeomorph_left.contMDiff _).comp (a, s₁ x) h3).congr_of_eventuallyEq ?_
    have h4 : IsOpen (range s₁) := r.isOpenEmbedding_left.isOpen_range
    filter_upwards [(h4.preimage (continuous_snd (X := A))).mem_nhds (mem_range_self x)]
      with ⟨b, w⟩ ⟨y, hy⟩
    obtain rfl : s₁ y = w := hy
    refine (glue_left hΨ r b y).trans (congrArg s₁ (Subtype.ext ?_))
    exact congrArg (fun y : h.compl ↦ Ψ (b, y)) (hκ y).symm
  · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    have h4 : IsOpen (range s₂) := r.isOpenEmbedding_right.isOpen_range
    filter_upwards [(h4.preimage (continuous_snd (X := A))).mem_nhds (mem_range_self q)]
      with ⟨b, w⟩ ⟨y, hy⟩
    obtain rfl : s₂ y = w := hy
    exact glue_right hΨ r b y

end TopComb.MiddleDimension
