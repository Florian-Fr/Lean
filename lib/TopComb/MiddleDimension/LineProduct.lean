module

public import TopComb.MiddleDimension.LevelFilling

@[expose] public section

/-!
# The product of a manifold with a line

Let `X` be a manifold modelled on `E`. The product `X × ℝ` is a manifold modelled on `E × ℝ`
(`TopComb.MiddleDimension.lineCharts`). This differs from the product of the models only in the form
of the model, and smooth maps are the same.

* `TopComb.MiddleDimension.contMDiffAt_line_iff`, `TopComb.MiddleDimension.contMDiffAt_to_line_iff`:
  smooth maps from and to `X × ℝ`;
* `TopComb.MiddleDimension.isFraming_line`: a framing `TX ⊕ V ≅ W` gives a framing
  `T(X × ℝ) ⊕ V ≅ W ⊕ ℝ`.
-/

noncomputable section

open Set Function Topology Manifold Module TauCeti

open scoped ContDiff Manifold

namespace TopComb.MiddleDimension

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X]

/-- The charts of `X × ℝ` with values in `E × ℝ`. -/
@[instance_reducible]
def lineCharts (E X : Type) [NormedAddCommGroup E] [TopologicalSpace X] [ChartedSpace E X] :
    ChartedSpace (E × ℝ) (X × ℝ) := inferInstanceAs (ChartedSpace (ModelProd E ℝ) (X × ℝ))

attribute [local instance] lineCharts

theorem isManifold_line [IsManifold 𝓘(ℝ, E) ∞ X] : IsManifold 𝓘(ℝ, E × ℝ) ∞ (X × ℝ) := by
  have h : IsManifold (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) ∞ (X × ℝ) := inferInstance
  rw [← modelWithCornersSelf_prod] at h
  exact h

section Maps

variable {E' H' M : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E' H'} [TopologicalSpace M] [ChartedSpace H' M]

theorem contMDiffAt_line_iff {f : X × ℝ → M} {z : X × ℝ} :
    ContMDiffAt 𝓘(ℝ, E × ℝ) I ∞ f z ↔ ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) I ∞ f z := by
  rw [← modelWithCornersSelf_prod]

theorem contMDiffAt_to_line_iff {f : M → X × ℝ} {z : M} :
    ContMDiffAt I 𝓘(ℝ, E × ℝ) ∞ f z ↔ ContMDiffAt I 𝓘(ℝ, E) ∞ (fun y ↦ (f y).1) z ∧
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ (f y).2) z := by
  refine Iff.trans ?_ (contMDiffAt_prod_iff f)
  rw [← modelWithCornersSelf_prod]

theorem contMDiff_line_fst : ContMDiff 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E) ∞ (Prod.fst : X × ℝ → X) :=
  fun _ ↦ contMDiffAt_line_iff.2 contMDiffAt_fst

theorem contMDiff_line_snd : ContMDiff 𝓘(ℝ, E × ℝ) 𝓘(ℝ, ℝ) ∞ (Prod.snd : X × ℝ → ℝ) :=
  fun _ ↦ contMDiffAt_line_iff.2 contMDiffAt_snd

theorem mfderiv_line_fst (z : X × ℝ) (ζ : E × ℝ) :
    (mfderiv 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E) (Prod.fst : X × ℝ → X) z ζ : E) = ζ.1 := by
  have h : ∀ ζ : E × ℝ, (mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) (Prod.fst : X × ℝ → X) z ζ : E) =
      ζ.1 := fun ζ ↦ by
    rw [mfderiv_fst]
    rfl
  rw [← modelWithCornersSelf_prod] at h
  exact h ζ

theorem mfderiv_line_snd (z : X × ℝ) (ζ : E × ℝ) :
    (mfderiv 𝓘(ℝ, E × ℝ) 𝓘(ℝ, ℝ) (Prod.snd : X × ℝ → ℝ) z ζ : ℝ) = ζ.2 := by
  have h : ∀ ζ : E × ℝ, (mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (Prod.snd : X × ℝ → ℝ) z ζ : ℝ) =
      ζ.2 := fun ζ ↦ by
    rw [mfderiv_snd]
    rfl
  rw [← modelWithCornersSelf_prod] at h
  exact h ζ

end Maps

theorem contMDiff_line_slice (c : ℝ) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E × ℝ) ∞ (fun x : X ↦ (x, c)) := fun _ ↦
  contMDiffAt_to_line_iff.2 ⟨contMDiffAt_id, contMDiffAt_const⟩

/-- The differential of `x ↦ (x, c)`. -/
theorem mfderiv_line_slice (c : ℝ) (x : X) (ξ : E) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E × ℝ) (fun x : X ↦ (x, c)) x ξ : E × ℝ) = (ξ, 0) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E × ℝ) (fun x : X ↦ (x, c)) x :=
    (contMDiff_line_slice c x).mdifferentiableAt (by simp)
  have h2 := mfderiv_comp x ((contMDiff_line_fst (E := E) (x, c)).mdifferentiableAt (by simp)) h1
  have h3 := mfderiv_comp x ((contMDiff_line_snd (E := E) (x, c)).mdifferentiableAt (by simp)) h1
  refine Prod.ext ?_ ?_
  · refine (mfderiv_line_fst (x, c) _).symm.trans ((DFunLike.congr_fun h2 ξ).symm.trans ?_)
    exact DFunLike.congr_fun (mfderiv_id (I := 𝓘(ℝ, E)) (x := x)) ξ
  · refine (mfderiv_line_snd (x, c) _).symm.trans ((DFunLike.congr_fun h3 ξ).symm.trans ?_)
    exact DFunLike.congr_fun (mfderiv_const (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, ℝ)) (x := x) (c := c)) ξ

section Framing

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The framing `T(X × ℝ) ⊕ V ≅ W ⊕ ℝ` given by a framing `TX ⊕ V ≅ W`. -/
def lineFraming (θ : ∀ x : X, TangentSpace 𝓘(ℝ, E) x × V →ₗ[ℝ] W) (z : X × ℝ) :
    TangentSpace 𝓘(ℝ, E × ℝ) z × V →ₗ[ℝ] W × ℝ :=
  ((θ z.1).comp (LinearMap.prodMap (LinearMap.fst ℝ E ℝ) .id)).prod
    ((LinearMap.snd ℝ E ℝ).comp (LinearMap.fst ℝ (E × ℝ) V))

theorem lineFraming_apply (θ : ∀ x : X, TangentSpace 𝓘(ℝ, E) x × V →ₗ[ℝ] W) (z : X × ℝ)
    (ζ : E × ℝ) (v : V) : lineFraming θ z (ζ, v) = (θ z.1 (ζ.1, v), ζ.2) := rfl

theorem isFraming_line [IsManifold 𝓘(ℝ, E) ∞ X]
    [IsManifold 𝓘(ℝ, E × ℝ) ∞ (X × ℝ)] {θ : ∀ x : X, TangentSpace 𝓘(ℝ, E) x × V →ₗ[ℝ] W}
    (hθ : IsFraming θ) : IsFraming (I := 𝓘(ℝ, E × ℝ)) (lineFraming θ) := by
  have m₁ : IsManifold 𝓘(ℝ, E) 1 X := .of_le (n := ∞) (by simp)
  have m₂ : IsManifold 𝓘(ℝ, E × ℝ) 1 (X × ℝ) := .of_le (n := ∞) (by simp)
  refine ⟨fun z ↦ ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨⟨ξ, τ⟩, v⟩ ⟨⟨ξ', τ'⟩, v'⟩ h
    have h1 := (hθ.1 z.1).1 (congrArg Prod.fst h)
    have h2 : τ = τ' := congrArg Prod.snd h
    have h3 : ξ = ξ' := congrArg Prod.fst h1
    have h4 : v = v' := congrArg Prod.snd h1
    rw [h2, h3, h4]
  · rintro ⟨w, τ⟩
    obtain ⟨⟨ξ, v⟩, h⟩ := (hθ.1 z.1).2 w
    exact ⟨⟨(ξ, τ), v⟩, Prod.ext h rfl⟩
  · have h1 := (contMDiff_line_fst (E := E) (X := X)).continuous_tangentMap (by simp)
    have h2 := (contMDiff_line_snd (E := E) (X := X)).continuous_tangentMap (by simp)
    have h3 : Continuous fun q : TangentBundle 𝓘(ℝ, E × ℝ) (X × ℝ) × V ↦
        ((tangentMap 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E) (Prod.fst : X × ℝ → X) q.1, q.2) :
          TangentBundle 𝓘(ℝ, E) X × V) := (h1.comp continuous_fst).prodMk continuous_snd
    refine ((hθ.2.comp h3).prodMk
      (continuous_realTangent.comp (h2.comp continuous_fst))).congr fun q ↦ ?_
    refine Prod.ext ?_ (mfderiv_line_snd q.1.proj q.1.2)
    exact congrArg (fun ξ : E ↦ θ q.1.proj.1 (ξ, q.2)) (mfderiv_line_fst q.1.proj q.1.2)

end Framing

end TopComb.MiddleDimension
