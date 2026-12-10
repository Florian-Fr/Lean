module

public import AdmissiblePrescribable.CoreLemma.Dilworth
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# The witness matrix (Core Lemma, upper bound at one configuration)

Let `A : ι → Finset σ` and let `δ` be feasible (`Feasible A D δ`, see `Dilworth.lean`) with
`∑ δ ≤ D`. `exists_witness` produces vectors `X₀ : σ → ℝ^D` such that

* each block `(X₀ u)_{u ∈ A j}` is linearly independent, and
* `dim ⋂ⱼ span X₀(A j) + ∑ δ ≤ D`.

Construction. Give each `j` exactly `δ j` coordinates ("owned rows", via an embedding `e` of the
slots `Σ j, Fin (δ j)` into `Fin D`). Entry `(r, u)` is *allowed* unless `r` is owned by some `j`
with `u ∈ A j`; non-allowed entries are `0`. Every vector of `⋂ⱼ span X₀(A j)` then vanishes on the
owned rows, which gives the dimension bound. For independence, Hall's theorem (with the
feasibility of `δ` as Hall's condition) matches `A j` into allowed rows; the corresponding minor of
the generic matrix with this zero pattern is a nonzero polynomial (it is `1` at the 0/1 matrix of
the matching), and a common non-root of the product of these minors is the witness.

This is the role of the generic zero patterns of Brakensiek–Gopi–Makam (arXiv:2206.05256, §2–3).
-/

noncomputable section

open Finset Module Matrix

namespace AdmissiblePrescribable

namespace CoreLemma

variable {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq σ]

/-- `r` is allowed in column `u`: it is not owned by a `j` with `u ∈ A j`. -/
def Allowed (A : ι → Finset σ) {D : ℕ} {δ : ι → ℕ} (e : (Σ j, Fin (δ j)) ↪ Fin D) (r : Fin D)
    (u : σ) : Prop :=
  ∀ s, e s = r → u ∉ A s.1

instance (A : ι → Finset σ) {D : ℕ} {δ : ι → ℕ} (e : (Σ j, Fin (δ j)) ↪ Fin D) (r : Fin D)
    (u : σ) : Decidable (Allowed A e r u) := by
  unfold Allowed
  infer_instance

/-- Hall's condition for matching `A j` into allowed rows. -/
theorem hall_allowed (A : ι → Finset σ) {D : ℕ} {δ : ι → ℕ} (hδ : Feasible A D δ)
    (e : (Σ j, Fin (δ j)) ↪ Fin D) (j : ι) (T : Finset ↥(A j)) :
    #T ≤ #(T.biUnion fun u => univ.filter fun r => Allowed A e r u) := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · simp
  set B := T.biUnion fun u => univ.filter fun r => Allowed A e r u with hB
  let T' : Finset σ := T.map (Function.Embedding.subtype _)
  let I : Finset ι := univ.filter fun j' => T' ⊆ A j'
  have hjI : j ∈ I := mem_filter.2 ⟨mem_univ _, fun x hx => by
    obtain ⟨u, -, rfl⟩ := mem_map.1 hx
    exact u.2⟩
  have hfeas := hδ I ⟨j, hjI⟩
  have hT' : T' ⊆ interS A I := Finset.le_inf fun j' hj' => (mem_filter.1 hj').2
  have hcT : #T' = #T := card_map _
  have hcompl : Bᶜ ⊆ (I.sigma fun j' => (univ : Finset (Fin (δ j')))).map e := by
    intro r hr
    have hna : ∀ u ∈ T, ¬ Allowed A e r u := by
      intro u hu ha
      exact (mem_compl.1 hr) (mem_biUnion.2 ⟨u, hu, mem_filter.2 ⟨mem_univ _, ha⟩⟩)
    have hex : ∀ u ∈ T, ∃ s, e s = r ∧ (u : σ) ∈ A s.1 := by
      intro u hu
      have := hna u hu
      simp only [Allowed, not_forall, not_not] at this
      obtain ⟨s, hs, h⟩ := this
      exact ⟨s, hs, h⟩
    obtain ⟨s, hs, -⟩ := hex u₀ hu₀
    refine mem_map.2 ⟨s, mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, fun x hx => ?_⟩, mem_univ _⟩, hs⟩
    obtain ⟨u, hu, rfl⟩ := mem_map.1 hx
    obtain ⟨s', hs', hus'⟩ := hex u hu
    rwa [e.injective (hs'.trans hs.symm)] at hus'
  have h1 := card_le_card hcompl
  rw [card_compl, card_map, card_sigma, Fintype.card_fin] at h1
  simp only [card_univ, Fintype.card_fin] at h1
  have h2 : #B ≤ D := by
    simpa using card_le_univ B
  have h3 := card_le_card hT'
  omega

/-- **The witness.** -/
theorem exists_witness (A : ι → Finset σ) {D : ℕ} (δ : ι → ℕ) (hδ : Feasible A D δ)
    (hsum : ∑ j, δ j ≤ D) :
    ∃ X₀ : σ → Fin D → ℝ, (∀ j, LinearIndependent ℝ fun u : ↥(A j) => X₀ u) ∧
      finrank ℝ ↥(⨅ j, Submodule.span ℝ (X₀ '' (A j : Set σ))) + ∑ j, δ j ≤ D := by
  classical
  have hcard : Fintype.card (Σ j, Fin (δ j)) ≤ Fintype.card (Fin D) := by
    simpa [Fintype.card_sigma] using hsum
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  -- matchings
  have hmatch : ∀ j, ∃ f : ↥(A j) → Fin D, Function.Injective f ∧ ∀ u, Allowed A e (f u) u := by
    intro j
    obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
      fun u : ↥(A j) => univ.filter fun r => Allowed A e r u).1 (hall_allowed A hδ e j)
    exact ⟨f, hf, fun u => (mem_filter.1 (hft u)).2⟩
  choose f hfinj hfall using hmatch
  -- the generic matrix with the zero pattern
  let Q : Fin D → σ → MvPolynomial (Fin D × σ) ℝ := fun r u =>
    if Allowed A e r u then MvPolynomial.X (r, u) else 0
  let N : ∀ j, Matrix ↥(A j) ↥(A j) (MvPolynomial (Fin D × σ) ℝ) := fun j =>
    Matrix.of fun u v => Q (f j u) v
  have hN : ∀ j, (N j).det ≠ 0 := by
    intro j h0
    let ε : Fin D × σ → ℝ := fun rw =>
      if ∃ v : ↥(A j), (v : σ) = rw.2 ∧ f j v = rw.1 then 1 else 0
    have hev : (MvPolynomial.eval ε).mapMatrix (N j) = 1 := by
      ext u v
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, N, Q, Matrix.of_apply,
        Matrix.one_apply]
      by_cases ha : Allowed A e (f j u) v
      · simp only [ha, ↓reduceIte, MvPolynomial.eval_X, ε]
        have : (∃ v' : ↥(A j), (v' : σ) = v ∧ f j v' = f j u) ↔ u = v := by
          constructor
          · rintro ⟨v', hv', hf⟩
            rw [Subtype.ext hv'] at hf
            exact (hfinj j hf).symm
          · rintro rfl
            exact ⟨u, rfl, rfl⟩
        simp only [this]
      · have huv : u ≠ v := by
          rintro rfl
          exact ha (hfall j u)
        simp [ha, huv]
    have := congrArg (MvPolynomial.eval ε) h0
    rw [RingHom.map_det, hev, Matrix.det_one, map_zero] at this
    exact one_ne_zero this
  let P := ∏ j, (N j).det
  have hP : P ≠ 0 := prod_ne_zero_iff.2 fun j _ => hN j
  obtain ⟨ξ, hξ⟩ : ∃ ξ, MvPolynomial.eval ξ P ≠ 0 := by
    by_contra h
    push Not at h
    exact hP (MvPolynomial.funext fun x => by simp [h x])
  let X₀ : σ → Fin D → ℝ := fun u r => MvPolynomial.eval ξ (Q r u)
  have hX₀ : ∀ u r, ¬ Allowed A e r u → X₀ u r = 0 := by
    intro u r h
    simp [X₀, Q, h]
  refine ⟨X₀, fun j => ?_, ?_⟩
  · -- independence of the block `j`
    have hdet : ((MvPolynomial.eval ξ).mapMatrix (N j)).det ≠ 0 := by
      rw [← RingHom.map_det]
      intro h0
      apply hξ
      rw [map_prod]
      exact prod_eq_zero (mem_univ j) h0
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hM : (MvPolynomial.eval ξ).mapMatrix (N j) *ᵥ g = 0 := by
      funext u
      have := congrFun hg (f j u)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, N,
        Matrix.of_apply, Pi.zero_apply]
      rw [← this]
      exact sum_congr rfl fun v _ => by simp [X₀, mul_comm]
    exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet hM)
  · -- the dimension bound
    let π : (Fin D → ℝ) →ₗ[ℝ] ((Σ j, Fin (δ j)) → ℝ) := LinearMap.funLeft ℝ ℝ e
    have hπ : Function.Surjective π := LinearMap.funLeft_surjective_of_injective _ _ _ e.injective
    have hle : (⨅ j, Submodule.span ℝ (X₀ '' (A j : Set σ))) ≤ LinearMap.ker π := by
      intro z hz
      rw [LinearMap.mem_ker]
      funext s
      have hzs : z ∈ Submodule.span ℝ (X₀ '' (A s.1 : Set σ)) :=
        (Submodule.mem_iInf _).1 hz s.1
      have hspan : Submodule.span ℝ (X₀ '' (A s.1 : Set σ)) ≤
          LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin D => ℝ) (e s)) := by
        rw [Submodule.span_le]
        rintro _ ⟨u, hu, rfl⟩
        simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.coe_proj,
          Function.eval]
        exact hX₀ u (e s) fun h => h s rfl hu
      exact hspan hzs
    have h1 := Submodule.finrank_mono hle
    have h2 := LinearMap.finrank_range_add_finrank_ker π
    rw [LinearMap.range_eq_top.2 hπ, finrank_top, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Fintype.card_sigma, Fintype.card_fin] at h2
    simp only [Fintype.card_fin] at h2
    omega

end CoreLemma

end AdmissiblePrescribable
