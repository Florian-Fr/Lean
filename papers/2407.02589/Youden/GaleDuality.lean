module

public import Youden.GaleGeometry
public import Youden.GaleCoupling
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

/-! # Gaussian Gale duals in every complementary pair of dimensions -/

noncomputable section

namespace Youden

open MeasureTheory ProbabilityTheory Set Submodule

/-- A probability measure with the two stated marginals under which the specified relation holds almost surely. -/
def Coupled {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] (μ : Measure A) (ν : Measure B) (R : A → B → Prop) : Prop :=
  ∃ π : Measure (A × B), IsProbabilityMeasure π ∧ π.map Prod.fst = μ ∧ π.map Prod.snd = ν ∧ ∀ᵐ z ∂π, R z.1 z.2

private theorem Coupled.mono {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A} {ν : Measure B}
    {R S : A → B → Prop} (h : Coupled μ ν R) (f : ∀ a b, R a b → S a b) : Coupled μ ν S := by
  obtain ⟨π,prob,m₁,m₂,rel⟩ := h
  exact ⟨π,prob,m₁,m₂,rel.mono fun z hz => f z.1 z.2 hz⟩

private theorem Coupled.map {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    {μ : Measure A} {ν : Measure B} {R : A → B → Prop} {S : C → D → Prop} (h : Coupled μ ν R)
    {f : A → C} {g : B → D} (hf : MeasurableEmbedding f) (hg : MeasurableEmbedding g)
    (forward : ∀ a b, R a b → S (f a) (g b)) : Coupled (μ.map f) (ν.map g) S := by
  obtain ⟨π,prob,m₁,m₂,rel⟩ := h
  let : IsProbabilityMeasure π := prob
  have e := hf.prodMap hg
  refine ⟨π.map (Prod.map f g), inferInstance, ?_, ?_, ?_⟩
  · rw [← m₁, Measure.map_map measurable_fst e.measurable, Measure.map_map hf.measurable measurable_fst]
    rfl
  · rw [← m₂, Measure.map_map measurable_snd e.measurable, Measure.map_map hg.measurable measurable_snd]
    rfl
  · exact e.ae_map_iff.mpr (rel.mono fun z hz => forward z.1 z.2 hz)

private def liftColumns {k m : ℕ} (w : Fin k → Pt m) := galeLift m ∘ w

private theorem liftColumns_embedding (k m : ℕ) : MeasurableEmbedding (@liftColumns k m) := by
  apply Continuous.measurableEmbedding (continuous_pi fun i => (galeLift m).continuous.comp (continuous_apply i))
  intro a b h
  exact funext fun i => (galeLift m).injective (congrFun h i)

private theorem map_liftColumns (k m : ℕ) : (gaussPts k m).map liftColumns = nu k (m+1) := by
  let H := sumZero (m+1)
  let c := (galeIsometry m) ∘ H.orthogonalProjectionOnto
  have one : MeasurePreserving c (stdGaussian (Pt (m+1))) (stdGaussian (Pt m)) := by
    refine ⟨(galeIsometry m).continuous.measurable.comp H.orthogonalProjectionOnto.continuous.measurable, ?_⟩
    dsimp only [c]
    rw [← Measure.map_map (galeIsometry m).continuous.measurable H.orthogonalProjectionOnto.continuous.measurable,
      H.map_orthogonalProjectionOnto_stdGaussian, stdGaussian_map]
  have many : MeasurePreserving (fun w i => c (w i)) (gaussPts k (m+1)) (gaussPts k m) := measurePreserving_pi _ _ fun _ => one
  rw [← many.map_eq, Measure.map_map (liftColumns_embedding k m).measurable many.measurable]
  apply congrArg (Measure.map · (gaussPts k (m+1)))
  funext w i
  exact congrArg Subtype.val ((galeIsometry m).symm_apply_apply (H.orthogonalProjectionOnto (w i)))

private def GaleColumns {n p q : ℕ} (X : Fin p → Pt n) (Y : Fin q → Pt n) : Prop :=
  (∀ i j, inner ℝ (X i) (Y j) = 0) ∧ IsGaleDual (coordinateRows X) (coordinateRows Y) ∧
    IsGaleDual (coordinateRows Y) (coordinateRows X)

private theorem coupled_centered_columns (p q : ℕ) :
    Coupled (nu p (p+q+1)) (nu q (p+q+1)) GaleColumns := by
  have raw : Coupled (gaussPts p (p+q)) (gaussPts q (p+q)) (fun x y =>
      (∀ i j, inner ℝ (x i) (y j) = 0) ∧ LinearIndependent ℝ x ∧ LinearIndependent ℝ y) :=
    exists_orthogonal_gaussian_coupling p q
  rw [← map_liftColumns, ← map_liftColumns]
  apply raw.map (liftColumns_embedding p (p+q)) (liftColumns_embedding q (p+q))
  rintro x y ⟨orth, hx, hy⟩
  have span := complementary_row_spans orth hx hy
  refine ⟨fun i j => ((galeLift _).inner_map_map _ _).trans (orth i j), gale_from_complement _ _ hy span,
    gale_from_complement _ _ hx ?_⟩
  rw [span, Submodule.orthogonal_orthogonal]

/-- Lemma 12. Complete families of `p` and `q` projected Gaussian columns in `ℝ^(p+q+1)`
can be coupled orthogonally. Each marginal is the law from Definition 10. -/
theorem lemma12 (p q : ℕ) : Coupled (nu p (p+q+1)) (nu q (p+q+1)) (fun X Y =>
    ∀ i j, inner ℝ (X i) (Y j) = 0) := (coupled_centered_columns p q).mono fun _ _ h => h.1

private theorem transpose_embedding (k n : ℕ) : MeasurableEmbedding (@coordinateRows k n) :=
  (continuous_coordinateRows k n).measurableEmbedding (fun a b h => by
    simpa only [coordinateRows_coordinateRows] using congrArg (@coordinateRows n k) h)

/-- Lemma 9. For `n = p+q+1` labeled points, the barycentrically centered Gaussian laws
in dimensions `p` and `q` admit a joint probability with mutually Gale-dual configurations. -/
theorem lemma9 (p q : ℕ) : Coupled (rho (p+q+1) p) (rho (p+q+1) q) (fun x y =>
    IsGaleDual x y ∧ IsGaleDual y x) := by
  rw [← map_coordinateRows_nu p (p+q+1), ← map_coordinateRows_nu q (p+q+1)]
  exact (coupled_centered_columns p q).map (transpose_embedding p _) (transpose_embedding q _) fun _ _ h => h.2

/-- The Gale coupling in the paper's parameters, for `n` points in dimension `d < n`. -/
theorem lemma9_of_lt {n d : ℕ} (hd : d < n) :
    Coupled (rho n d) (rho n (n-d-1)) (fun x y => IsGaleDual x y ∧ IsGaleDual y x) := by
  obtain ⟨q, rfl⟩ : ∃ q, n = d+q+1 := ⟨n-d-1, by omega⟩
  rw [show d+q+1-d-1 = q by omega]
  exact lemma9 d q

/-- The projected column coupling in an ambient sample space of dimension `n`. -/
theorem lemma12_of_lt {n d : ℕ} (hd : d < n) :
    Coupled (nu d n) (nu (n-d-1) n) (fun X Y => ∀ i j, inner ℝ (X i) (Y j) = 0) := by
  obtain ⟨q, rfl⟩ : ∃ q, n = d+q+1 := ⟨n-d-1, by omega⟩
  rw [show d+q+1-d-1 = q by omega]
  exact lemma12 d q

end Youden
