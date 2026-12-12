module

public import FanCovering.Defs
public import FanCovering.Radon
public import TopComb.Index.Crosspolytope
public import TopComb.Prescribable.Exact

@[expose] public section

/-!
# The main results: Theorems 1.2, 2.5 and 7.1

Theorem 2.5 of arXiv:2509.07247 (continuous maps of the simplex), Theorem 1.2 (the case of a
linear map, Radon pairs) and Theorem 7.1 (zero sets of odd maps on the boundary of the
crosspolytope), all from the covering theorem `TopComb.exists_pattern_of_odd`.
-/

noncomputable section

open Set TopComb TopComb.Examples

namespace FanCovering

/-- Appending a last coordinate: `(v, s) ↦ (v₀, …, v_{e−1}, s)`. -/
def snocMap {e : ℕ} (p : (Fin e → ℝ) × ℝ) : Fin (e + 1) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) p.1 p.2

theorem continuous_snocMap {e : ℕ} : Continuous (snocMap (e := e)) := by
  refine continuous_pi fun i => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [snocMap, Fin.snoc_last]; fun_prop
  · simp only [snocMap, Fin.snoc_castSucc]; fun_prop

theorem snocMap_neg {e : ℕ} (p : (Fin e → ℝ) × ℝ) : snocMap (-p) = -snocMap p := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [snocMap]

theorem snocMap_eq_zero {e : ℕ} {p : (Fin e → ℝ) × ℝ} (h : snocMap p = 0) : p = 0 := by
  refine Prod.ext (funext fun j => ?_) ?_
  · simpa [snocMap] using congrFun h (Fin.castSucc j)
  · simpa [snocMap] using congrFun h (Fin.last e)

/-- **Theorem 2.5.** Let `A₀, …, A_M ⊆ S^{e+1}` be closed with `Aᵢ ∩ −Aᵢ = ∅` whose copies `±Aᵢ`
cover the sphere, and let `h : Δ_M → ℝᵉ` be continuous. Then there are disjoint nonempty faces
`σ`, `τ` of `Δ_M` with `h(σ) ∩ h(τ) ≠ ∅` and `⋂_{i ∈ σ} Aᵢ ∩ ⋂_{i ∈ τ} (−Aᵢ) ≠ ∅`.
Theorem 2.5 of arXiv:2509.07247. -/
theorem theorem_2_5 {e M : ℕ} (C : AntipodalCover (e + 1) M)
    (h : (Fin (M + 1) → ℝ) → Fin e → ℝ) (hh : ContinuousOn h (Simplex M)) :
    ∃ σ τ : Finset (Fin (M + 1)), σ.Nonempty ∧ τ.Nonempty ∧ Disjoint σ τ ∧
      (h '' face σ ∩ h '' face τ).Nonempty ∧
      ∃ y, (∀ i ∈ σ, y ∈ C.A i) ∧ ∀ i ∈ τ, -y ∈ C.A i := by
  have hc : Continuous fun z => snocMap (simplexJoinMap h z) := continuous_snocMap.comp
    (continuous_simplexJoinMap hh)
  obtain ⟨S, T, ⟨hS, hT, hST, hmeet⟩, y, hy⟩ := exists_pattern_of_odd C.A C.closed C.disj C.cover
    (fun z => snocMap (simplexJoinMap h z)) hc.continuousOn
    (fun z _ => by simp only [simplexJoinMap_neg, snocMap_neg])
    (fun S T => S.Nonempty ∧ T.Nonempty ∧ Disjoint S T ∧ (h '' face S ∩ h '' face T).Nonempty)
    (fun z hz h0 => by
      obtain ⟨h₁, h₂, h₃⟩ := simplexJoinMap_eq_zero hz (snocMap_eq_zero h0)
      exact ⟨h₁, h₂, disjoint_posSupp_negSupp z, h₃⟩)
  exact ⟨S, T, hS, hT, hST, hmeet, y, hy⟩

/-- **Theorem 1.2.** Let `A₀, …, A_M ⊆ S^{e+1}` be closed with `Aᵢ ∩ −Aᵢ = ∅` whose copies `±Aᵢ`
cover the sphere, and let `x₀, …, x_M ∈ ℝᵉ`. Then there are disjoint `S`, `T` with
`conv{xᵢ | i ∈ S} ∩ conv{xᵢ | i ∈ T} ≠ ∅` and `⋂_{i ∈ S} Aᵢ ∩ ⋂_{i ∈ T} (−Aᵢ) ≠ ∅`.
Theorem 1.2 of arXiv:2509.07247. -/
theorem theorem_1_2 {e M : ℕ} (C : AntipodalCover (e + 1) M) (x : Fin (M + 1) → Fin e → ℝ) :
    ∃ S T : Finset (Fin (M + 1)), Disjoint S T ∧
      (convexHull ℝ (x '' S) ∩ convexHull ℝ (x '' T)).Nonempty ∧
      ∃ y, (∀ i ∈ S, y ∈ C.A i) ∧ ∀ i ∈ T, -y ∈ C.A i := by
  obtain ⟨S, T, -, -, hST, hmeet, hy⟩ :=
    theorem_2_5 C (affMap x) (continuous_affMap x).continuousOn
  rw [affMap_image_face, affMap_image_face] at hmeet
  exact ⟨S, T, hST, hmeet, hy⟩

/-- Theorem 1.2 with nonempty `S` and `T`, which the proof gives. Theorem 1.2 of
arXiv:2509.07247. -/
theorem theorem_1_2_nonempty {e M : ℕ} (C : AntipodalCover (e + 1) M)
    (x : Fin (M + 1) → Fin e → ℝ) :
    ∃ S T : Finset (Fin (M + 1)), S.Nonempty ∧ T.Nonempty ∧ Disjoint S T ∧
      (convexHull ℝ (x '' S) ∩ convexHull ℝ (x '' T)).Nonempty ∧
      ∃ y, (∀ i ∈ S, y ∈ C.A i) ∧ ∀ i ∈ T, -y ∈ C.A i := by
  obtain ⟨S, T, hS, hT, hST, hmeet, hy⟩ :=
    theorem_2_5 C (affMap x) (continuous_affMap x).continuousOn
  rw [affMap_image_face, affMap_image_face] at hmeet
  exact ⟨S, T, hS, hT, hST, hmeet, hy⟩

/-! ### Theorem 7.1 -/

/-- **Theorem 7.1.** Let `f` be a continuous odd map from the boundary
`{z | ∑ |zᵢ| = 1}` of the crosspolytope to `ℝᵈ`, and let `K` be a family of pairs `(σ, τ)` (the
face `σ ∪ −τ`) containing the sign pattern of every zero of `f`. Then for every closed
`A₀, …, A_M ⊆ Sᵈ` with `Aᵢ ∩ −Aᵢ = ∅` whose copies `±Aᵢ` cover `Sᵈ`, some `(σ, τ) ∈ K`, with `σ`
and `τ` disjoint, has `⋂_{i ∈ σ} Aᵢ ∩ ⋂_{i ∈ τ} (−Aᵢ) ≠ ∅`. Theorem 7.1 of arXiv:2509.07247. -/
theorem theorem_7_1 {d M : ℕ} (K : Set (Finset (Fin (M + 1)) × Finset (Fin (M + 1))))
    (f : (Fin (M + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (CrosspolytopeBoundary M))
    (hodd : ∀ z ∈ CrosspolytopeBoundary M, f (-z) = -f z)
    (hK : ∀ z ∈ CrosspolytopeBoundary M, f z = 0 → (posSupp z, negSupp z) ∈ K)
    (C : AntipodalCover d M) :
    ∃ σ τ, Disjoint σ τ ∧ (σ, τ) ∈ K ∧ ∃ y, (∀ i ∈ σ, y ∈ C.A i) ∧ ∀ i ∈ τ, -y ∈ C.A i := by
  obtain ⟨S, T, ⟨hST, hK'⟩, hy⟩ := exists_pattern_of_odd C.A C.closed C.disj C.cover
    (fun z => f (crossNormalize z))
    (hf.comp continuousOn_crossNormalize fun _ hz => crossNormalize_mem hz)
    (fun z hz => by rw [crossNormalize_neg, hodd _ (crossNormalize_mem hz)])
    (fun S T => Disjoint S T ∧ (S, T) ∈ K)
    (fun z hz h0 => by
      have := hK _ (crossNormalize_mem hz) h0
      rw [posSupp_crossNormalize hz, negSupp_crossNormalize hz] at this
      exact ⟨disjoint_posSupp_negSupp z, this⟩)
  exact ⟨S, T, hST, hK', hy⟩

end FanCovering
