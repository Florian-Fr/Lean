module

public import TopComb.Embedding.Spaces
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section

/-!
# Spaces of immersions

For a `C¹` manifold `M` modelled on `ℝⁿ`, `Imm n M d` is the space of `C¹` immersions `M → ℝ^d`
of arXiv:2010.11996, Section 5: `C¹` maps whose differential is injective at every point. It
carries the `C¹` compact-open topology, induced by `f ↦ (f, df)` from
`C(M, ℝ^d) × C(TM, ℝ^d)`, where `df : TM → ℝ^d` is the differential (`differential f`).
`immFlip n M d ℓ` reflects the first `ℓ` coordinates, as for embeddings.

* `exists_skewLinear_of_coindexGE_imm`: an equivariant family of immersions `S^q → Imm n M d`
  gives a nonsingular skew-linear map `ℝⁿ × S^q → ℝ^d`, the differentials at a fixed point
  (Lemma 5.4 of arXiv:2010.11996).
* `coindexGE_imm_of_skewLinear`: a nonsingular skew-linear map `ℝⁿ × S^q → ℝ^d` is an
  equivariant family of linear immersions `S^q → Imm ℝⁿ d`.
-/

noncomputable section

open Topology Manifold Bundle

namespace TopComb.Embedding

open Examples

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]

/-- A `C¹` immersion: a `C¹` map whose differential is injective at every point. -/
def IsImm (d : ℕ) (f : M → E d) : Prop :=
  ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E d) 1 f ∧
    ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E d) f x)

/-- The differential of `f : M → ℝ^d` as a map `TM → ℝ^d`. -/
def differential {d : ℕ} (f : M → E d) (v : TangentBundle 𝓘(ℝ, E n) M) : E d :=
  mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E d) f v.1 v.2

/-- The fibre coordinate of the tangent bundle of `ℝ^d` is continuous. -/
theorem continuous_tangentBundle_snd (d : ℕ) :
    Continuous (fun w : TangentBundle 𝓘(ℝ, E d) (E d) => (w.2 : E d)) := by
  have h := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E d)).continuous
  rw [tangentBundleModelSpaceHomeomorph_coe] at h
  exact continuous_snd.comp h

variable [IsManifold 𝓘(ℝ, E n) 1 M]

theorem continuous_differential {d : ℕ} {f : M → E d}
    (hf : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E d) 1 f) : Continuous (differential (n := n) f) :=
  (continuous_tangentBundle_snd d).comp (hf.continuous_tangentMap le_rfl)

variable (n M) in
/-- The space of `C¹` immersions `M → ℝ^d` of a manifold modelled on `ℝⁿ`. -/
def Imm (d : ℕ) : Type _ := {f : C(M, E d) // IsImm (n := n) d f}

/-- The map `f ↦ (f, df)` that defines the `C¹` compact-open topology. -/
def immJet {d : ℕ} (f : Imm n M d) :
    C(M, E d) × C(TangentBundle 𝓘(ℝ, E n) M, E d) :=
  (f.val, ⟨differential f.val, continuous_differential f.property.1⟩)

/-- The `C¹` compact-open topology: `f` and its differential vary continuously in the
compact-open topologies. -/
instance {d : ℕ} : TopologicalSpace (Imm n M d) := TopologicalSpace.induced immJet inferInstance

theorem continuous_immJet {d : ℕ} : Continuous (immJet (n := n) (M := M) (d := d)) :=
  continuous_induced_dom

omit [IsManifold 𝓘(ℝ, E n) 1 M] in
/-- The differential of a composition with a continuous linear map. -/
theorem mfderiv_clm_comp {d e : ℕ} (L : E d →L[ℝ] E e) {f : M → E d}
    (hf : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E d) 1 f) (x : M) :
    mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E e) (L ∘ f) x = L.comp (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E d) f x) := by
  rw [mfderiv_comp x L.mdifferentiableAt ((hf x).mdifferentiableAt one_ne_zero), L.mfderiv_eq]
  rfl

variable (n M) in
/-- The reflection of the first `ℓ` coordinates on the space of immersions. -/
def immFlip (d ℓ : ℕ) (f : Imm n M d) : Imm n M d :=
  ⟨(⟨flipFirst d ℓ, (flipFirst d ℓ).continuous⟩ : C(E d, E d)).comp f.val,
    ((flipFirst d ℓ : E d →L[ℝ] E d).contMDiff.comp f.property.1), fun x => by
      change Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E d)
        ((flipFirst d ℓ : E d →L[ℝ] E d) ∘ f.val) x)
      rw [mfderiv_clm_comp _ f.property.1]
      exact (flipFirst d ℓ).injective.comp (f.property.2 x)⟩

omit [IsManifold 𝓘(ℝ, E n) 1 M] in
theorem differential_immFlip {d ℓ : ℕ} (f : Imm n M d) (v : TangentBundle 𝓘(ℝ, E n) M) :
    differential (immFlip n M d ℓ f).val v = flipFirst d ℓ (differential f.val v) := by
  change mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E d) ((flipFirst d ℓ : E d →L[ℝ] E d) ∘ f.val) v.1 v.2 = _
  rw [mfderiv_clm_comp _ f.property.1]
  rfl

theorem continuous_immFlip (d ℓ : ℕ) : Continuous (immFlip n M d ℓ) := by
  let L : C(E d, E d) := ⟨flipFirst d ℓ, (flipFirst d ℓ).continuous⟩
  refine continuous_induced_rng.2 ?_
  have h : immJet ∘ immFlip n M d ℓ = (fun w => (L.comp w.1, L.comp w.2)) ∘ immJet := by
    funext f
    refine Prod.ext rfl (ContinuousMap.ext fun v => differential_immFlip f v)
  rw [h]
  exact (((ContinuousMap.continuous_postcomp L).comp continuous_fst).prodMk
    ((ContinuousMap.continuous_postcomp L).comp continuous_snd)).comp continuous_immJet

omit [IsManifold 𝓘(ℝ, E n) 1 M] in
theorem immFlip_involutive (d ℓ : ℕ) : Function.Involutive (immFlip n M d ℓ) := by
  intro f
  apply Subtype.ext
  ext x
  simp [immFlip]

/-- **Lemma 5.4 of arXiv:2010.11996.** An equivariant family of immersions `S^q → Imm n M d` of a
nonempty `C¹` manifold `M` modelled on `ℝⁿ` gives a nonsingular skew-linear map
`ℝⁿ × S^q → ℝ^d`: the differentials of the family at a fixed point. -/
theorem exists_skewLinear_of_coindexGE_imm [Nonempty M] {d q : ℕ}
    (h : CoindexGE (immFlip n M d d) q) :
    ∃ S : Sphere q → E n →ₗ[ℝ] E d,
      Continuous (fun z : Sphere q × E n => S z.1 z.2) ∧ (∀ y v, S (-y) v = -S y v) ∧
      ∀ y, Function.Injective (S y) := by
  obtain ⟨g, hg⟩ := h
  let x₀ : M := Classical.arbitrary M
  let ι : C(E n, TangentBundle 𝓘(ℝ, E n) M) :=
    ⟨fun v => ⟨x₀, v⟩, FiberBundle.continuous_totalSpaceMk (E n) _ x₀⟩
  refine ⟨fun y => (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E d) (g y).val x₀ : E n →L[ℝ] E d).toLinearMap,
    ?_, fun y v => ?_, fun y => (g y).property.2 x₀⟩
  · let D : C(Sphere q, C(E n, E d)) :=
      ⟨fun y => (immJet (g y)).2.comp ι, (ContinuousMap.continuous_precomp ι).comp
        (continuous_snd.comp (continuous_immJet.comp g.continuous))⟩
    exact continuous_eval.comp ((D.continuous.comp continuous_fst).prodMk continuous_snd)
  · change differential (g (-y)).val ⟨x₀, v⟩ = -differential (g y).val ⟨x₀, v⟩
    rw [hg, differential_immFlip, flipFirst_all]

/-- A nonsingular skew-linear map `ℝⁿ × S^q → ℝ^d` is an equivariant family of linear
immersions `S^q → Imm ℝⁿ d`. The converse of Lemma 5.4 of arXiv:2010.11996 for `M = ℝⁿ`. -/
theorem coindexGE_imm_of_skewLinear {d q : ℕ} (S : Sphere q → E n →ₗ[ℝ] E d)
    (hS : Continuous (fun z : Sphere q × E n => S z.1 z.2))
    (hodd : ∀ y v, S (-y) v = -S y v) (hns : ∀ y, Function.Injective (S y)) :
    CoindexGE (immFlip n (E n) d d) q := by
  let L (y : Sphere q) : E n →L[ℝ] E d := LinearMap.toContinuousLinearMap (S y)
  have hL (y : Sphere q) (x : E n) :
      mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E d) (L y) x = L y := (L y).mfderiv_eq
  let G (y : Sphere q) : Imm n (E n) d :=
    ⟨⟨L y, (L y).continuous⟩, (L y).contMDiff, fun x => by
      change Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E d) (L y) x)
      rw [hL]
      exact hns y⟩
  have hD (y : Sphere q) (w : TangentBundle 𝓘(ℝ, E n) (E n)) :
      differential (G y).val w = S y w.2 := by
    change mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E d) (L y) w.1 w.2 = _
    rw [hL]
    rfl
  have hG : Continuous G := by
    refine continuous_induced_rng.2 ?_
    let A : C(Sphere q × E n, E d) := ⟨fun z => S z.1 z.2, hS⟩
    let B : C(Sphere q × TangentBundle 𝓘(ℝ, E n) (E n), E d) :=
      ⟨fun z => S z.1 z.2.2, hS.comp (continuous_fst.prodMk
        ((continuous_tangentBundle_snd n).comp continuous_snd))⟩
    have h : immJet ∘ G = fun y => (A.curry y, B.curry y) := by
      funext y
      exact Prod.ext rfl (ContinuousMap.ext fun w => hD y w)
    rw [h]
    exact A.curry.continuous.prodMk B.curry.continuous
  refine ⟨⟨G, hG⟩, fun y => Subtype.ext (ContinuousMap.ext fun x => ?_)⟩
  change S (-y) x = flipFirst d d (S y x)
  rw [hodd, flipFirst_all]

end TopComb.Embedding
