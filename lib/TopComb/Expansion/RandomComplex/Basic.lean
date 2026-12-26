module

public import TopComb.Expansion.Simplex
public import Mathlib.Probability.Distributions.SetBernoulli

/-!
# Random complexes in the model of Linial and Meshulam

Let `α` be a set of `n` vertices. A random complex of dimension `k` has all faces with at most `k`
vertices, and contains each of the sets with `k + 1` vertices independently with probability `p`.
This is the model `Y_k(n, p)` of N. Linial and R. Meshulam (`k = 2`) and of R. Meshulam and
N. Wallach, *Homological connectivity of random k-dimensional complexes* (arXiv:math/0609773).

* `linialMeshulam α k p`: the law of the random set of faces with `k + 1` vertices;
  `lmComplex k Y`: the complex with full skeleton and the faces of `Y`;
* `linialMeshulam_real_avoid`: a given set of `b` faces is avoided with probability `(1 - p)^b`;
* `not_cohomologyVanishes_of_isolated`: a face with `k` vertices that lies in no face with `k + 1`
  vertices gives a nontrivial class in degree `k - 1`;
* `exists_minimal_of_not_cohomologyVanishes`: if the cohomology in degree `k - 1` does not vanish,
  then `Y` avoids the coboundary of a nonempty set `F` of faces that satisfies the expansion
  inequality `n |F| ≤ (k + 1) |δF|`;
* `linialMeshulam_real_not_vanishes_le`: the resulting union bound.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory

namespace TopComb.Expansion

variable {α : Type*} [DecidableEq α] [Fintype α] {k : ℕ}

variable (α) in
/-- The law of the random set of faces in the model of Linial and Meshulam: each set with `k + 1`
elements is chosen independently with probability `p`. -/
def linialMeshulam (k : ℕ) (p : unitInterval) : Measure (Set (Finset α)) :=
  setBernoulli {s : Finset α | #s = k + 1} p

omit [DecidableEq α] in
instance (p : unitInterval) : IsProbabilityMeasure (linialMeshulam α k p) := by
  unfold linialMeshulam; infer_instance

/-- The complex with all faces with at most `k` vertices whose faces with `k + 1` vertices are those
of `Y`. -/
def lmComplex (k : ℕ) (Y : Set (Finset α)) : Set (Finset α) := {s | #s ≤ k ∨ #s = k + 1 ∧ s ∈ Y}

omit [DecidableEq α] [Fintype α] in
theorem mem_lmComplex {Y : Set (Finset α)} {s : Finset α} :
    s ∈ lmComplex k Y ↔ #s ≤ k ∨ #s = k + 1 ∧ s ∈ Y := Iff.rfl

omit [DecidableEq α] [Fintype α] in
theorem lmComplex_down (Y : Set (Finset α)) :
    ∀ s ∈ lmComplex k Y, ∀ t ⊆ s, t ∈ lmComplex k Y := by
  intro s hs t hts
  rcases hs with hs | hs
  · exact Or.inl ((Finset.card_le_card hts).trans hs)
  · rcases hts.eq_or_ssubset with rfl | h
    · exact Or.inr hs
    · have := Finset.card_lt_card h
      exact Or.inl (by omega)

omit [DecidableEq α] [Fintype α] in
/-- A set of `b` faces is avoided with probability `(1 - p)^b`. -/
theorem linialMeshulam_real_avoid (p : unitInterval) {B : Finset (Finset α)}
    (hB : ∀ s ∈ B, #s = k + 1) :
    (linialMeshulam α k p).real {Y | ∀ s ∈ B, s ∉ Y} = (1 - p : ℝ) ^ #B := by
  rw [linialMeshulam, measureReal_def, setBernoulli_apply']
  have h1 : (fun q : Finset α → Prop => {i | q i}) ⁻¹' {Y : Set (Finset α) | ∀ s ∈ B, s ∉ Y} =
      Set.pi (B : Set (Finset α)) fun _ => {False} := by
    ext q
    simp [Set.mem_pi]
  rw [h1, Measure.infinitePi_pi _ fun _ _ => MeasurableSet.singleton _, ENNReal.toReal_prod,
    ← Finset.prod_const]
  refine Finset.prod_congr rfl fun s hs => ?_
  rw [← measureReal_def, bernoulliMeasure_real_apply_of_notMem_of_mem _
    (MeasurableSet.singleton _) (by simp [hB s hs]) (by simp)]

/-- The indicator function of a set of faces. -/
def indicatorTwo (F : Finset (Finset α)) : Finset α → ZMod 2 := fun s => if s ∈ F then 1 else 0

/-- The faces with `k + 1` vertices in the support of the coboundary of `F`. -/
def cobdSupport (k : ℕ) (F : Finset (Finset α)) : Finset (Finset α) :=
  (univ.powersetCard (k + 1)).filter fun s => cobdTwo (indicatorTwo F) s ≠ 0

theorem card_of_mem_cobdSupport {F : Finset (Finset α)} {s : Finset α} (hs : s ∈ cobdSupport k F) :
    #s = k + 1 := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hs).1).2

/-- **Isolated faces.** If some set with `k` vertices lies in no face of `Y`, then the cohomology in
degree `k - 1` does not vanish. -/
theorem not_cohomologyVanishes_of_isolated (hk : k < Fintype.card α) {Y : Set (Finset α)}
    {σ : Finset α} (hσ : #σ = k) (hY : ∀ τ ∈ Y, #τ = k + 1 → ¬ σ ⊆ τ) :
    ¬ CohomologyVanishes (lmComplex k Y) k := by
  have key : ∀ τ : Finset α, #τ = k + 1 → ¬ σ ⊆ τ → cobdTwo (indicatorTwo {σ}) τ = 0 := by
    intro τ _ h
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [indicatorTwo, ite_eq_right]
    rw [Finset.mem_singleton]
    rintro rfl
    exact h (Finset.erase_subset v τ)
  intro hvan
  obtain ⟨ψ, hψ⟩ := hvan (indicatorTwo {σ}) fun τ hτ hc => by
    rcases hτ with hτ | hτ
    · omega
    · exact key τ hc (hY τ hτ.2 hc)
  obtain ⟨v, hv⟩ : ∃ v, v ∉ σ := by
    by_contra! h
    rw [← hσ, Finset.eq_univ_iff_forall.2 h, Finset.card_univ] at hk
    exact lt_irrefl _ hk
  have h1 : cobdTwo (indicatorTwo {σ}) (insert v σ) = cobdTwo (cobdTwo ψ) (insert v σ) :=
    Finset.sum_congr rfl fun u hu => hψ _ (Or.inl (by
      rw [Finset.card_erase_of_mem hu, Finset.card_insert_of_notMem hv, hσ, Nat.add_sub_cancel]))
      (by rw [Finset.card_erase_of_mem hu, Finset.card_insert_of_notMem hv, hσ, Nat.add_sub_cancel])
  rw [cobdTwo_cobdTwo, Pi.zero_apply, cobdTwo_apply, Finset.sum_insert hv, Finset.erase_insert hv,
    Finset.sum_eq_zero, add_zero] at h1
  · simp [indicatorTwo] at h1
  · intro u hu
    rw [indicatorTwo, ite_eq_right]
    rw [Finset.mem_singleton]
    intro h
    have : v ∈ (insert v σ).erase u :=
      Finset.mem_erase.2 ⟨fun h2 => hv (h2 ▸ hu), Finset.mem_insert_self v σ⟩
    exact hv (h ▸ this)

/-- **Minimal cocycles.** If the cohomology of the complex with the faces `Y` does not vanish in
degree `k - 1`, then `Y` avoids the coboundary of some nonempty set `F` of faces with `k` vertices
for which `n |F| ≤ (k + 1) |δF|`, where `n` is the number of vertices. -/
theorem exists_minimal_of_not_cohomologyVanishes {Y : Set (Finset α)}
    (h : ¬ CohomologyVanishes (lmComplex k Y) k) :
    ∃ F ⊆ (univ : Finset α).powersetCard k, F.Nonempty ∧
      Fintype.card α * #F ≤ (k + 1) * #(cobdSupport k F) ∧ ∀ s ∈ cobdSupport k F, s ∉ Y := by
  unfold CohomologyVanishes at h
  push Not at h
  obtain ⟨φ, hφ, hnot⟩ := h
  obtain ⟨ψ, hψ⟩ := exists_classNorm_eq (N := hammingNorm α) (S := Set.univ) (n := k) φ
  set F := (SetChain.facesFin (Set.univ : Set (Finset α)) k).filter
    fun s => (φ + cobdTwo ψ) s ≠ 0 with hF
  have hFmem : ∀ s, s ∈ F ↔ #s = k ∧ (φ + cobdTwo ψ) s ≠ 0 := fun s => by
    rw [hF, Finset.mem_filter, SetChain.mem_facesFin]; simp
  have hind : ∀ s, #s = k → indicatorTwo F s = (φ + cobdTwo ψ) s := fun s hs => by
    unfold indicatorTwo
    split_ifs with h1
    · have h2 := ((hFmem s).1 h1).2
      revert h2
      generalize (φ + cobdTwo ψ) s = a
      revert a
      decide
    · by_contra h2
      exact h1 ((hFmem s).2 ⟨hs, fun h3 => h2 h3.symm⟩)
  have hcob : ∀ s, #s = k + 1 → cobdTwo (indicatorTwo F) s = cobdTwo φ s := fun s hs => by
    rw [cobdTwo_congr (S := Set.univ) (fun _ _ _ _ => trivial) (fun s _ hs => hind s hs) trivial hs,
      map_add, cobdTwo_cobdTwo, add_zero]
  have hsupp : cobdSupport k F =
      (SetChain.facesFin (Set.univ : Set (Finset α)) (k + 1)).filter fun s => cobdTwo φ s ≠ 0 := by
    ext s
    rw [cobdSupport, Finset.mem_filter, Finset.mem_filter, SetChain.mem_facesFin,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩
      exact ⟨⟨trivial, h1⟩, hcob s h1 ▸ h2⟩
    · rintro ⟨⟨-, h1⟩, h2⟩
      exact ⟨⟨Finset.subset_univ _, h1⟩, by rw [hcob s h1]; exact h2⟩
  refine ⟨F, fun s hs => Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, ((hFmem s).1 hs).1⟩,
    ?_, ?_, fun s hs hsY => ?_⟩
  · rw [Finset.nonempty_iff_ne_empty]
    intro h0
    refine hnot ⟨ψ, fun s _ hs => ?_⟩
    have h1 := hind s hs
    rw [h0] at h1
    have h2 : φ s + cobdTwo ψ s = 0 := by simpa [indicatorTwo] using h1.symm
    rwa [CharTwo.add_eq_zero] at h2
  · have h1 := isExpanding_complete (S := (Set.univ : Set (Finset α))) (n := k)
      (fun _ _ => trivial) φ
    rw [hψ, hammingNorm_norm, hammingNorm_norm, ← hsupp, ← hF, div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)] at h1
    rw [mul_comm (k + 1)]
    exact_mod_cast h1
  · have h1 := card_of_mem_cobdSupport hs
    rw [cobdSupport, Finset.mem_filter, hcob s h1] at hs
    exact hs.2 (hφ s (Or.inr ⟨h1, hsY⟩) h1)

/-- **The union bound** over minimal cocycles. -/
theorem linialMeshulam_real_not_vanishes_le (p : unitInterval) :
    (linialMeshulam α k p).real {Y | ¬ CohomologyVanishes (lmComplex k Y) k} ≤
      ∑ F ∈ ((univ : Finset α).powersetCard k).powerset.filter
        (fun F => F.Nonempty ∧ Fintype.card α * #F ≤ (k + 1) * #(cobdSupport k F)),
          (1 - p : ℝ) ^ #(cobdSupport k F) := by
  calc _ ≤ (linialMeshulam α k p).real (⋃ F ∈ ((univ : Finset α).powersetCard k).powerset.filter
        (fun F => F.Nonempty ∧ Fintype.card α * #F ≤ (k + 1) * #(cobdSupport k F)),
          {Y | ∀ s ∈ cobdSupport k F, s ∉ Y}) := by
        refine measureReal_mono (fun Y hY => ?_) (measure_ne_top _ _)
        obtain ⟨F, h1, h2, h3, h4⟩ := exists_minimal_of_not_cohomologyVanishes hY
        exact Set.mem_biUnion (x := F)
          (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 h1, h2, h3⟩)) h4
    _ ≤ _ := measureReal_biUnion_finset_le _ _
    _ = _ := Finset.sum_congr rfl fun F _ =>
        linialMeshulam_real_avoid p fun s hs => card_of_mem_cobdSupport hs

end TopComb.Expansion
