module

public import TopComb.PLTop.Codim
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-!
# Vertical general position: Zeeman's Lemma 22

Zeeman's Lemma 22 (*Seminar on combinatorial topology*, Ch. IV) puts a ball pair `(B^q, B^m)`,
`q - m ≥ 3`, into the cube `I^q = I^{q-1} × I` so that
* (i) `X ∩ base = ∅`;
* (ii) every vertical line meets `X` in finitely many points;
* (iii) `dim X* ≤ m - 2`, where `X*` is the closure of the points of `X` that share a vertical line
  with another point of `X`.

This file proves the general-position part.

**Setting.** The ambient space is `F × ℝ`, where `F` is finite-dimensional with `dim F = q - 1`,
and "vertical" means the `ℝ` factor (the convention of `GraphPiece`). The vertices of `X` are
`p : ι → F × ℝ`, and its simplices are a finite family `S` of vertex sets, each of at most `m + 1`
vertices. `X` is realized as `realize p S = ⋃ s ∈ S, conv (p s)`.

**The generic condition.** The projected vertices `P i = (p i).1 ∈ F` are in **general
position** (`GenPosOn`): every family of at most `dim F + 1` of them is affinely independent.
* It is reached by moving **one vertex at a time** (`exists_genPosOn_insert`). The bad positions
  for the moving vertex are the affine spans of at most `dim F` of the others: finitely many proper
  affine subspaces.
* The moves are **horizontal**: heights are kept. Vertices in the open top facet stay there, so
  (i) and the placement of `∂X` in the open top facet (U3) are automatic.

**Double points (adjacent case included).** For simplices `σ`, `τ` (possibly sharing a face
`ρ`), the points `x ∈ σ` with a vertical partner `y ∈ τ`, `y ≠ x`, are empty when
`#(σ ∪ τ) ≤ dim F + 1`. Otherwise they lie in one affine subspace of dimension
`≤ #σ + #τ - dim F - 2 = dσ + dτ - q + 1` (`dimLE_pairPts`).

Proof: the weight pairs `(a, b)` with equal mass and equal projection form a space that injects
into `ℝ^{(σ ∪ τ) \ B} × ℝ^{σ ∩ τ}` for any `B ⊆ σ ∪ τ` of `dim F + 1` points. The injection is
`(a, b) ↦ (a - b, a)`. The barycentres `x` are the image of the slice `∑ a = 1`.

With `#σ, #τ ≤ m + 1` and `q ≥ m + 3`, this gives `dim X* ≤ 2m - q + 1 ≤ m - 2`.

## Main definitions

* `TopComb.VerticalGP.GenPosOn T P`: general position of the points `P i`, `i ∈ T`.
* `TopComb.VerticalGP.simplexSet p s`, `TopComb.VerticalGP.realize p S`: simplices and their union.
* `TopComb.VerticalGP.doublePts p S`: the points of `X` sharing a vertical line with another point of
  `X`.

## Main results

* `TopComb.VerticalGP.exists_genPosOn_insert` (one vertex at a time) and
  `TopComb.VerticalGP.exists_genPos`.
* `TopComb.VerticalGP.finite_vertical` (ii) and `TopComb.VerticalGP.dimLE_closure_doublePts` (iii).
* `TopComb.VerticalGP.exists_verticalGP` (**Lemma 22 (ii), (iii)**, horizontal moves) and
  `TopComb.VerticalGP.exists_verticalGP_cube` (with (i) and U3: `X` stays in
  `Ω × (0, 1]`, and the boundary subcomplex stays in the open top facet `Ω × {1}`).

## References

* E. C. Zeeman, *Seminar on combinatorial topology*, IHES (1963), Ch. IV, Lemma 22.
-/

noncomputable section

open Set Module
open TopComb (DimLE dimLE_of_subset dimLE_empty DimLE.biUnion)

namespace TopComb

namespace VerticalGP

/-! ### `DimLE` facts -/

/-- The closure of a set covered by finitely many affine subspaces is covered by the same
subspaces. -/
theorem dimLE_closure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} {k : ℤ} (h : DimLE S k) : DimLE (closure S) k := by
  obtain ⟨n, P, hSP, hP⟩ := h
  exact ⟨n, P, closure_minimal hSP
    (isClosed_iUnion_of_finite fun i => (P i).isClosed_of_finiteDimensional), hP⟩

/-- The image of the slice `φ = 1` of a submodule `M` under a linear map has dimension
`≤ dim M - 1`: the slice is empty or a translate of the proper submodule `M ∩ ker φ`. -/
theorem dimLE_image_level {V E : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup E] [Module ℝ E] (M : Submodule ℝ V) (φ : V →ₗ[ℝ] ℝ) (f : V →ₗ[ℝ] E) :
    DimLE (f '' {v | v ∈ M ∧ φ v = 1}) ((finrank ℝ M : ℤ) - 1) := by
  by_cases h : ∃ v₀ ∈ M, φ v₀ = 1
  · obtain ⟨v₀, hv₀M, hv₀⟩ := h
    have hKM : M ⊓ LinearMap.ker φ < M := by
      refine lt_of_le_of_ne inf_le_left fun hKM => ?_
      have h₀ : v₀ ∈ M ⊓ LinearMap.ker φ := by rw [hKM]; exact hv₀M
      have h₁ := (Submodule.mem_inf.1 h₀).2
      rw [LinearMap.mem_ker, hv₀] at h₁
      exact one_ne_zero h₁
    have hlt := Submodule.finrank_lt_finrank_of_lt hKM
    have hmap := Submodule.finrank_map_le f (M ⊓ LinearMap.ker φ)
    refine dimLE_of_subset (P := AffineSubspace.mk' (f v₀) ((M ⊓ LinearMap.ker φ).map f)) ?_ ?_
    · rintro _ ⟨v, ⟨hvM, hv⟩, rfl⟩
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, ← map_sub]
      exact Submodule.mem_map_of_mem
        (Submodule.mem_inf.2 ⟨M.sub_mem hvM hv₀M, by simp [hv, hv₀]⟩)
    · rw [AffineSubspace.direction_mk']
      omega
  · have he : f '' {v | v ∈ M ∧ φ v = 1} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun _ ⟨v, hv, _⟩ => h ⟨v, hv⟩
    rw [he]
    exact dimLE_empty _

variable {ι : Type*} [Fintype ι]

/-- A sum over all indices of terms vanishing off `s` is the sum over `s`. -/
theorem sum_eq_of_support {M : Type*} [AddCommMonoid M] {s : Finset ι} {w : ι → ℝ}
    (hws : ∀ i ∉ s, w i = 0) (g : ι → ℝ → M) (hg : ∀ i, g i 0 = 0) :
    ∑ i ∈ s, g i (w i) = ∑ i, g i (w i) :=
  Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by rw [hws i hi, hg]

/-! ### General position of the projected vertices -/

section GenPos

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **General position on `T`**: every family of at most `dim F + 1` of the points `P i`,
`i ∈ T`, is affinely independent. It is stated with dependencies: an affine dependency
(`∑ cᵢ = 0`, `∑ cᵢ • Pᵢ = 0`) supported on such a family vanishes. -/
def GenPosOn (T : Finset ι) (P : ι → F) : Prop :=
  ∀ s ⊆ T, s.card ≤ finrank ℝ F + 1 → ∀ c : ι → ℝ, (∀ i ∉ s, c i = 0) →
    ∑ i, c i = 0 → ∑ i, c i • P i = 0 → ∀ i, c i = 0

theorem GenPosOn.mono {T T' : Finset ι} {P : ι → F} (h : GenPosOn T P) (hT : T' ⊆ T) :
    GenPosOn T' P :=
  fun s hs => h s (hs.trans hT)

theorem genPosOn_empty (P : ι → F) : GenPosOn ∅ P := by
  intro s hs _ c hc _ _ i
  exact hc i (by simp [Finset.subset_empty.1 hs])

/-- Points of a general-position family on the vertices of `s ⊆ T`, `#s ≤ dim F + 1`, are
affinely independent. -/
theorem GenPosOn.affineIndependent {T : Finset ι} {P : ι → F} (h : GenPosOn T P) {s : Finset ι}
    (hs : s ⊆ T) (hcard : s.card ≤ finrank ℝ F + 1) :
    AffineIndependent ℝ fun i : (s : Set ι) => P i := by
  classical
  rw [affineIndependent_iff]
  intro t w hw hwP e he
  let c : ι → ℝ := fun i => if hi : i ∈ s then (if (⟨i, hi⟩ : (s : Set ι)) ∈ t then
    w ⟨i, hi⟩ else 0) else 0
  have hsum : ∑ i, c i • (P i, (1 : ℝ)) = ∑ j ∈ t, w j • (P j, (1 : ℝ)) := by
    rw [← Finset.sum_subset (Finset.subset_univ (t.map (Function.Embedding.subtype _)))
      fun i _ hi => ?_, Finset.sum_map]
    · refine Finset.sum_congr rfl fun j hj => ?_
      simp [c, hj]
    · by_cases his : i ∈ s
      · have : (⟨i, his⟩ : (s : Set ι)) ∉ t := fun ht =>
          hi (Finset.mem_map.2 ⟨_, ht, rfl⟩)
        simp [c, his, this]
      · simp [c, his]
  have h1 := congrArg Prod.snd hsum
  have h2 := congrArg Prod.fst hsum
  simp only [Prod.snd_sum, Prod.fst_sum, Prod.smul_mk, smul_eq_mul, mul_one] at h1 h2
  have hc := h s hs hcard c (fun i hi => by simp [c, hi]) (h1.trans hw) (h2.trans hwP) e
  simpa [c, e.2, he] using hc

/-- **One vertex at a time.** If the points `P j`, `j ∈ T`, are in general position, the
vertex `i` can be moved by less than `ε` so that the points on `insert i T` are in general
position. The bad positions are the affine spans of at most `dim F` points of `T`: finitely many
proper affine subspaces. -/
theorem exists_genPosOn_insert [DecidableEq ι] {T : Finset ι} {P : ι → F} (hP : GenPosOn T P)
    (i : ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ w ∈ Metric.ball (P i) ε, GenPosOn (insert i T) (Function.update P i w) := by
  classical
  set n := finrank ℝ F
  let bad : Finset (Finset ι) := T.powerset.filter fun s => s.Nonempty ∧ s.card ≤ n
  let Q : Fin bad.card → AffineSubspace ℝ F := fun j =>
    affineSpan ℝ (P '' ((bad.equivFin.symm j).1 : Set ι))
  have hQ : ∀ j, ¬ (⊤ : Submodule ℝ F) ≤ (Q j).direction := by
    intro j htop
    simp only [Q] at htop
    generalize bad.equivFin.symm j = S at htop
    obtain ⟨s, hs⟩ := S
    change ⊤ ≤ (affineSpan ℝ (P '' (s : Set ι))).direction at htop
    obtain ⟨-, hne, hsn⟩ := Finset.mem_filter.1 hs
    obtain ⟨k, hk⟩ : ∃ k, s.card = k + 1 := Nat.exists_eq_add_one.2 hne.card_pos
    have h₁ := finrank_vectorSpan_image_finset_le ℝ P s hk
    rw [Finset.coe_image] at h₁
    have h₂ := Submodule.finrank_mono htop
    rw [finrank_top, direction_affineSpan] at h₂
    omega
  have hO : ∀ v ∈ (⊤ : Submodule ℝ F), ∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ,
      P i + t • v ∈ Metric.ball (P i) ε := by
    intro v _
    refine ⟨ε / (‖v‖ + 1), div_pos hε (by positivity), fun t ht => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
    calc t * ‖v‖ ≤ ε / (‖v‖ + 1) * ‖v‖ := by gcongr; exact ht.2.le
      _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg v]
  obtain ⟨w, hwO, hwQ⟩ := TopComb.exists_mem_forall_not_mem hO Q hQ
  refine ⟨w, hwO, ?_⟩
  intro s hs hcard c hcs hc0 hcP
  set P' := Function.update P i w
  have hP'j : ∀ j, j ≠ i → P' j = P j := fun j hj => Function.update_of_ne hj _ _
  -- if `c i = 0`, the dependency lives on `s.erase i ⊆ T`
  have hzero : c i = 0 → ∀ j, c j = 0 := by
    intro hci
    refine hP (s.erase i) (fun j hj => ?_) ((Finset.card_erase_le).trans hcard) c
      (fun j hj => ?_) hc0 ?_
    · obtain ⟨hji, hjs⟩ := Finset.mem_erase.1 hj
      exact (Finset.mem_insert.1 (hs hjs)).resolve_left hji
    · by_cases hji : j = i
      · exact hji ▸ hci
      · exact hcs j fun h => hj (Finset.mem_erase.2 ⟨hji, h⟩)
    · rw [← hcP]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hji : j = i
      · simp [hji, hci]
      · rw [hP'j j hji]
  by_cases hci : c i = 0
  · exact hzero hci
  exfalso
  -- otherwise `w` is an affine combination of the other points of `s`
  let a : ι → ℝ := fun j => -(c j / c i) + if j = i then 1 else 0
  have ha1 : ∑ j, a j = 1 := by
    simp only [a]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_neg_distrib, ← Finset.sum_div,
      hc0]
    simp
  have hai : a i = 0 := by simp [a, hci]
  have haw : ∑ j, a j • P j = w := by
    have h₁ : ∑ j, a j • P j = ∑ j, a j • P' j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hji : j = i
      · simp [hji, hai]
      · rw [hP'j j hji]
    rw [h₁]
    have e1 : ∀ j, a j • P' j = -(c i)⁻¹ • (c j • P' j) + (if j = i then P' j else 0) := by
      intro j
      rw [show a j = -(c i)⁻¹ * c j + (if j = i then 1 else 0) by simp only [a]; ring,
        add_smul, mul_smul, ite_smul, one_smul, zero_smul]
    simp only [e1, Finset.sum_add_distrib, ← Finset.smul_sum, hcP, smul_zero, zero_add,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp [P']
  set s' := s.erase i
  have hs'T : s' ⊆ T := fun j hj => by
    obtain ⟨hji, hjs⟩ := Finset.mem_erase.1 hj
    exact (Finset.mem_insert.1 (hs hjs)).resolve_left hji
  have hs'ne : s'.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hj : ∀ j, j ≠ i → c j = 0 := fun j hji => hcs j fun hjs => by
      have : j ∈ s' := Finset.mem_erase.2 ⟨hji, hjs⟩
      rw [hne] at this
      exact Finset.notMem_empty j this
    rw [Finset.sum_eq_single i (fun j _ hji => hj j hji) (by simp)] at hc0
    exact hci hc0
  have hs'card : s'.card ≤ n := by
    have his : i ∈ s := by
      by_contra his
      exact hci (hcs i his)
    have := Finset.card_erase_of_mem his
    show (s.erase i).card ≤ n
    omega
  have hs'bad : s' ∈ bad := Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hs'T, hs'ne, hs'card⟩
  have hwmem : w ∈ Q (bad.equivFin ⟨s', hs'bad⟩) := by
    simp only [Q, Equiv.symm_apply_apply]
    have := affineCombination_mem_affineSpan_image (k := ℝ) (s := Finset.univ) ha1
      (s' := (s' : Set ι)) (fun j _ hj => ?_) P
    · rwa [Finset.affineCombination_eq_linear_combination _ _ _ ha1, haw] at this
    · by_cases hji : j = i
      · exact hji ▸ hai
      · have hjs : j ∉ s := fun hjs => hj (Finset.mem_erase.2 ⟨hji, hjs⟩)
        simp [a, hcs j hjs, hji]
  exact hwQ _ hwmem

/-- **Generic vertex moves.** The vertices `i ∈ T` can be moved, one vertex at a time and each by
less than `ε`, into general position, keeping the other vertices fixed. -/
theorem exists_genPosOn [DecidableEq ι] (P : ι → F) (T : Finset ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ P' : ι → F, (∀ i, dist (P' i) (P i) < ε) ∧ (∀ i ∉ T, P' i = P i) ∧ GenPosOn T P' := by
  induction T using Finset.induction_on with
  | empty => exact ⟨P, fun i => by simpa using hε, fun _ _ => rfl, genPosOn_empty P⟩
  | @insert i T hi ih =>
    obtain ⟨P', hd, hout, hg⟩ := ih
    obtain ⟨w, hw, hgw⟩ := exists_genPosOn_insert hg i hε
    rw [hout i hi] at hw
    refine ⟨Function.update P' i w, fun j => ?_, fun j hj => ?_, hgw⟩
    · by_cases hji : j = i
      · subst hji
        simpa using hw
      · rw [Function.update_of_ne hji]
        exact hd j
    · have hji : j ≠ i := fun h => hj (h ▸ Finset.mem_insert_self _ _)
      rw [Function.update_of_ne hji]
      exact hout j fun h => hj (Finset.mem_insert_of_mem h)

/-- **Generic vertex moves.** Every vertex family can be moved, one vertex at a time and each by
less than `ε`, into general position. -/
theorem exists_genPos [DecidableEq ι] (P : ι → F) {ε : ℝ} (hε : 0 < ε) :
    ∃ P' : ι → F, (∀ i, dist (P' i) (P i) < ε) ∧ GenPosOn Finset.univ P' := by
  obtain ⟨P', hd, -, hg⟩ := exists_genPosOn P Finset.univ hε
  exact ⟨P', hd, hg⟩

end GenPos

/-! ### Simplices and their union -/

section Simplex

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The simplex spanned by the points `p i`, `i ∈ s`: their barycentric combinations. -/
def simplexSet (p : ι → E) (s : Finset ι) : Set E :=
  {x | ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ i ∉ s, w i = 0) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • p i = x}

/-- The realization of a finite family `S` of simplices. -/
def realize (p : ι → E) (S : Finset (Finset ι)) : Set E :=
  ⋃ s ∈ S, simplexSet p s

theorem mem_realize {p : ι → E} {S : Finset (Finset ι)} {x : E} :
    x ∈ realize p S ↔ ∃ s ∈ S, x ∈ simplexSet p s := by
  simp [realize]

theorem convex_simplexSet (p : ι → E) (s : Finset ι) : Convex ℝ (simplexSet p s) := by
  rintro _ ⟨a, ha0, has, ha1, rfl⟩ _ ⟨b, hb0, hbs, hb1, rfl⟩ t u ht hu htu
  refine ⟨fun i => t * a i + u * b i, fun i => by have := ha0 i; have := hb0 i; positivity,
    fun i hi => by simp [has i hi, hbs i hi], ?_, ?_⟩
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ha1, hb1, mul_one, htu]
  · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]

theorem mem_simplexSet_of_mem {p : ι → E} {s : Finset ι} {i : ι} (hi : i ∈ s) :
    p i ∈ simplexSet p s := by
  classical
  refine ⟨Pi.single i 1, fun j => ?_, fun j hj => ?_, by simp, by simp⟩
  · by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  · have hji : j ≠ i := fun h => hj (h ▸ hi)
    simp [hji]

/-- The barycentric simplex is the convex hull of the vertices. -/
theorem simplexSet_eq_convexHull (p : ι → E) (s : Finset ι) :
    simplexSet p s = convexHull ℝ (p '' s) := by
  refine Subset.antisymm ?_ (convexHull_min ?_ (convex_simplexSet p s))
  · rintro _ ⟨w, hw0, hws, hw1, rfl⟩
    rw [← sum_eq_of_support hws (fun i a => a • p i) fun _ => zero_smul _ _]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => hw0 i)
      ((sum_eq_of_support hws (fun _ a => a) fun _ => rfl).trans hw1)
      fun i hi => subset_convexHull ℝ _ (Set.mem_image_of_mem p hi)
  · rintro _ ⟨i, hi, rfl⟩
    exact mem_simplexSet_of_mem hi

theorem simplexSet_subset {p : ι → E} {s : Finset ι} {C : Set E} (hC : Convex ℝ C)
    (hp : ∀ i ∈ s, p i ∈ C) : simplexSet p s ⊆ C := by
  rw [simplexSet_eq_convexHull]
  exact convexHull_min (by rintro _ ⟨i, hi, rfl⟩; exact hp i hi) hC

theorem realize_subset {p : ι → E} {S : Finset (Finset ι)} {C : Set E} (hC : Convex ℝ C)
    (hp : ∀ s ∈ S, ∀ i ∈ s, p i ∈ C) : realize p S ⊆ C :=
  Set.iUnion₂_subset fun s hs => simplexSet_subset hC (hp s hs)

end Simplex

/-! ### Vertical lines and double points -/

section Vertical

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The points of `X = realize p S` that share a vertical line with another point of `X`.
Zeeman's `X*` is its closure. -/
def doublePts (p : ι → F × ℝ) (S : Finset (Finset ι)) : Set (F × ℝ) :=
  {x | x ∈ realize p S ∧ ∃ y ∈ realize p S, y ≠ x ∧ y.1 = x.1}

/-- A point of `X` strictly below or above another point of `X` is a double point. -/
theorem mem_doublePts_of_vertical {p : ι → F × ℝ} {S : Finset (Finset ι)} {x y : F × ℝ}
    (hx : x ∈ realize p S) (hy : y ∈ realize p S) {t : ℝ} (ht : t ≠ 0)
    (hxy : y = x + t • ((0 : F), (1 : ℝ))) : x ∈ doublePts p S := by
  refine ⟨hx, y, hy, fun h => ht ?_, by simp [hxy]⟩
  have := congrArg Prod.snd hxy
  simp only [h, Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one] at this
  linarith

theorem fst_sum_smul (w : ι → ℝ) (p : ι → F × ℝ) :
    (∑ i, w i • p i).1 = ∑ i, w i • (p i).1 := by
  simp [Prod.fst_sum]

/-- **(ii) on one simplex.** If the projected vertices are in general position, every vertical
line meets a simplex of at most `dim F + 1` vertices at most once. -/
theorem injOn_fst_simplexSet {T : Finset ι} {p : ι → F × ℝ}
    (hP : GenPosOn T fun i => (p i).1) {s : Finset ι} (hs : s ⊆ T)
    (hcard : s.card ≤ finrank ℝ F + 1) : Set.InjOn Prod.fst (simplexSet p s) := by
  rintro _ ⟨a, -, has, ha1, rfl⟩ _ ⟨b, -, hbs, hb1, rfl⟩ hab
  have hc := hP s hs hcard (a - b) (fun i hi => by simp [has i hi, hbs i hi])
    (by simp [Finset.sum_sub_distrib, ha1, hb1])
    (by
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
      rw [← fst_sum_smul, ← fst_sum_smul, hab, sub_self])
  have hab' : a = b := funext fun i => sub_eq_zero.1 (hc i)
  rw [hab']

/-- **Lemma 22 (ii).** If the projected vertices are in general position and every simplex has at
most `dim F + 1` vertices, every vertical line meets `X` in finitely many points. -/
theorem finite_vertical {T : Finset ι} {p : ι → F × ℝ} (hP : GenPosOn T fun i => (p i).1)
    {S : Finset (Finset ι)} (hS : ∀ s ∈ S, s ⊆ T ∧ s.card ≤ finrank ℝ F + 1) (z : F) :
    {x | x ∈ realize p S ∧ x.1 = z}.Finite := by
  have hsub : {x | x ∈ realize p S ∧ x.1 = z} ⊆
      ⋃ s ∈ (S : Set (Finset ι)), (simplexSet p s ∩ {x | x.1 = z}) := by
    rintro x ⟨hx, hxz⟩
    obtain ⟨s, hs, hxs⟩ := mem_realize.1 hx
    exact Set.mem_biUnion (Finset.mem_coe.2 hs) ⟨hxs, hxz⟩
  refine Set.Finite.subset (S.finite_toSet.biUnion fun s hs => ?_) hsub
  refine Set.Subsingleton.finite fun x hx y hy => ?_
  exact injOn_fst_simplexSet hP (hS s hs).1 (hS s hs).2 hx.1 hy.1 (hx.2.trans hy.2.symm)

/-- Weight pairs `(a, b)` supported on `σ`, `τ`, with equal masses and equal projected
combinations. -/
def pairSpace (P : ι → F) (σ τ : Finset ι) : Submodule ℝ ((ι → ℝ) × (ι → ℝ)) where
  carrier := {ab | (∀ i ∉ σ, ab.1 i = 0) ∧ (∀ i ∉ τ, ab.2 i = 0) ∧
    ∑ i, ab.1 i = ∑ i, ab.2 i ∧ ∑ i, ab.1 i • P i = ∑ i, ab.2 i • P i}
  add_mem' := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨ha, hb, hs, hP⟩ ⟨ha', hb', hs', hP'⟩
    simp only at ha hb hs hP ha' hb' hs' hP'
    refine ⟨fun i hi => ?_, fun i hi => ?_, ?_, ?_⟩
    · simp [ha i hi, ha' i hi]
    · simp [hb i hi, hb' i hi]
    · simp only [Prod.mk_add_mk, Pi.add_apply, Finset.sum_add_distrib, hs, hs']
    · simp only [Prod.mk_add_mk, Pi.add_apply, add_smul, Finset.sum_add_distrib, hP, hP']
  zero_mem' := by
    refine ⟨fun i _ => rfl, fun i _ => rfl, ?_, ?_⟩ <;> simp
  smul_mem' := by
    rintro t ⟨a, b⟩ ⟨ha, hb, hs, hP⟩
    simp only at ha hb hs hP
    refine ⟨fun i hi => by simp [ha i hi], fun i hi => by simp [hb i hi], ?_, ?_⟩
    · simp only [Prod.smul_mk, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hs]
    · simp only [Prod.smul_mk, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, hP]

/-- **Dimension of the weight pairs.** If the points on `σ ∪ τ` are in general position and
`#(σ ∪ τ) ≥ dim F + 1`, then `dim (pairSpace P σ τ) ≤ #σ + #τ - dim F - 1`. -/
theorem finrank_pairSpace_le [DecidableEq ι] {T : Finset ι} {P : ι → F} (hP : GenPosOn T P) {σ τ : Finset ι}
    (hσ : σ ⊆ T) (hτ : τ ⊆ T) (hcard : finrank ℝ F + 1 ≤ (σ ∪ τ).card) :
    finrank ℝ (pairSpace P σ τ) + (finrank ℝ F + 1) ≤ σ.card + τ.card := by
  obtain ⟨B, hBU, hB⟩ := Finset.exists_subset_card_eq hcard
  let g : pairSpace P σ τ →ₗ[ℝ] (((σ ∪ τ) \ B : Finset ι) → ℝ) × ((σ ∩ τ : Finset ι) → ℝ) :=
    { toFun := fun ab => (fun i => ab.1.1 i - ab.1.2 i, fun i => ab.1.1 i)
      map_add' := by
        intro x y
        refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
        · simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add, Pi.add_apply,
            Prod.mk_add_mk]
          ring
        · simp
      map_smul' := by
        intro t x
        refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
        · simp only [SetLike.val_smul, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
            smul_eq_mul, RingHom.id_apply, Prod.smul_mk]
          ring
        · simp }
  have hg : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨a, b⟩, ha, hb, hs, hPab⟩ h0
    simp only at ha hb hs hPab
    have h₁ : ∀ i ∈ (σ ∪ τ) \ B, a i - b i = 0 := fun i hi =>
      congrFun (congrArg Prod.fst h0) ⟨i, hi⟩
    have h₂ : ∀ i ∈ σ ∩ τ, a i = 0 := fun i hi => congrFun (congrArg Prod.snd h0) ⟨i, hi⟩
    have hc := hP B (hBU.trans (Finset.union_subset hσ hτ)) hB.le (a - b) (fun i hiB => ?_)
      (by simp [Finset.sum_sub_distrib, hs]) (by simp [sub_smul, Finset.sum_sub_distrib, hPab])
    · have hab : ∀ i, a i = b i := fun i => sub_eq_zero.1 (hc i)
      have ha0 : ∀ i, a i = 0 := by
        intro i
        by_cases hiσ : i ∈ σ
        · by_cases hiτ : i ∈ τ
          · exact h₂ i (Finset.mem_inter.2 ⟨hiσ, hiτ⟩)
          · rw [hab i]; exact hb i hiτ
        · exact ha i hiσ
      have hb0 : ∀ i, b i = 0 := fun i => (hab i).symm.trans (ha0 i)
      ext i
      · exact ha0 i
      · exact hb0 i
    · by_cases hiU : i ∈ σ ∪ τ
      · exact h₁ i (Finset.mem_sdiff.2 ⟨hiU, hiB⟩)
      · obtain ⟨hiσ, hiτ⟩ : i ∉ σ ∧ i ∉ τ := by simpa using hiU
        simp [ha i hiσ, hb i hiτ]
  have hle := LinearMap.finrank_le_finrank_of_injective hg
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_coe,
    Finset.card_sdiff_of_subset hBU, hB] at hle
  have hu := Finset.card_union_add_card_inter σ τ
  have hBc := Finset.card_le_card hBU
  omega

/-- The points of the simplex `σ` with a vertical partner in the simplex `τ`. -/
def pairPts (p : ι → F × ℝ) (σ τ : Finset ι) : Set (F × ℝ) :=
  {x | x ∈ simplexSet p σ ∧ ∃ y ∈ simplexSet p τ, y ≠ x ∧ y.1 = x.1}

/-- **Double points of two simplices (adjacent case included).** If the projected vertices
are in general position, the points of `σ` with a vertical partner in `τ` lie in one affine
subspace of dimension `≤ #σ + #τ - dim F - 2` (and there are none if
`#(σ ∪ τ) ≤ dim F + 1`). -/
theorem dimLE_pairPts {T : Finset ι} {p : ι → F × ℝ} (hP : GenPosOn T fun i => (p i).1)
    {σ τ : Finset ι} (hσ : σ ⊆ T) (hτ : τ ⊆ T) :
    DimLE (pairPts p σ τ) ((σ.card : ℤ) + τ.card - finrank ℝ F - 2) := by
  classical
  by_cases hcard : (σ ∪ τ).card ≤ finrank ℝ F + 1
  · -- no double points at all
    have he : pairPts p σ τ = ∅ := by
      refine Set.eq_empty_of_forall_notMem ?_
      rintro _ ⟨⟨a, -, has, ha1, rfl⟩, _, ⟨b, -, hbs, hb1, rfl⟩, hne, heq⟩
      have hc := hP (σ ∪ τ) (Finset.union_subset hσ hτ) hcard (a - b) (fun i hi => ?_)
        (by simp [Finset.sum_sub_distrib, ha1, hb1]) ?_
      · exact hne (by rw [funext fun i => (sub_eq_zero.1 (hc i)).symm])
      · obtain ⟨hiσ, hiτ⟩ : i ∉ σ ∧ i ∉ τ := by simpa using hi
        simp [has i hiσ, hbs i hiτ]
      · simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
        rw [← fst_sum_smul, ← fst_sum_smul, heq, sub_self]
    rw [he]
    exact dimLE_empty _
  · push Not at hcard
    have hrank := finrank_pairSpace_le hP hσ hτ hcard.le
    let φ : ((ι → ℝ) × (ι → ℝ)) →ₗ[ℝ] ℝ :=
      Fintype.linearCombination ℝ (fun _ => (1 : ℝ)) ∘ₗ LinearMap.fst ℝ _ _
    let f : ((ι → ℝ) × (ι → ℝ)) →ₗ[ℝ] F × ℝ :=
      Fintype.linearCombination ℝ p ∘ₗ LinearMap.fst ℝ _ _
    refine (dimLE_image_level (pairSpace (fun i => (p i).1) σ τ) φ f).mono ?_ (by omega)
    rintro _ ⟨⟨a, -, has, ha1, rfl⟩, _, ⟨b, -, hbs, hb1, rfl⟩, -, heq⟩
    refine ⟨(a, b), ⟨⟨has, hbs, by rw [ha1, hb1], ?_⟩, ?_⟩, ?_⟩
    · rw [← fst_sum_smul, ← fst_sum_smul, heq]
    · simp [φ, Fintype.linearCombination_apply, ha1]
    · simp [f, Fintype.linearCombination_apply]

/-- **Lemma 22 (iii).** If the projected vertices are in general position, every simplex has at
most `m + 1` vertices, and `q = dim F + 1 ≥ m + 3`, then `X*` (the closure of the double points)
is covered by finitely many affine subspaces of dimension `≤ m - 2`. -/
theorem dimLE_closure_doublePts [FiniteDimensional ℝ F] {T : Finset ι} {p : ι → F × ℝ}
    (hP : GenPosOn T fun i => (p i).1) {S : Finset (Finset ι)} {m : ℕ}
    (hS : ∀ s ∈ S, s ⊆ T ∧ s.card ≤ m + 1) (hm : m + 3 ≤ finrank ℝ F + 1) :
    DimLE (closure (doublePts p S)) ((m : ℤ) - 2) := by
  apply dimLE_closure
  have hsub : doublePts p S ⊆
      ⋃ σ ∈ (S : Set (Finset ι)), ⋃ τ ∈ (S : Set (Finset ι)), pairPts p σ τ := by
    rintro x ⟨hx, y, hy, hne, heq⟩
    obtain ⟨σ, hσ, hxσ⟩ := mem_realize.1 hx
    obtain ⟨τ, hτ, hyτ⟩ := mem_realize.1 hy
    exact Set.mem_biUnion (Finset.mem_coe.2 hσ)
      (Set.mem_biUnion (Finset.mem_coe.2 hτ) ⟨hxσ, y, hyτ, hne, heq⟩)
  refine (DimLE.biUnion S.finite_toSet fun σ hσ => DimLE.biUnion S.finite_toSet
    fun τ hτ => (dimLE_pairPts hP (hS σ hσ).1 (hS τ hτ).1).mono subset_rfl ?_).mono hsub le_rfl
  have h₁ := (hS σ hσ).2
  have h₂ := (hS τ hτ).2
  omega

end Vertical

/-! ### Lemma 22 -/

section Lemma22

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Zeeman's Lemma 22 (ii), (iii), by horizontal vertex moves.** Let `X` have simplices of at
most `m + 1` vertices, with `q = dim F + 1 ≥ m + 3`. Moving each vertex horizontally by less than
`ε` (one vertex at a time, `exists_genPosOn_insert`) makes every vertical line meet `X` finitely
often and gives `dim X* ≤ m - 2`. -/
theorem exists_verticalGP [FiniteDimensional ℝ F] (p : ι → F × ℝ) {S : Finset (Finset ι)} {m : ℕ}
    (hS : ∀ s ∈ S, s.card ≤ m + 1) (hm : m + 3 ≤ finrank ℝ F + 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ p' : ι → F × ℝ, (∀ i, (p' i).2 = (p i).2) ∧ (∀ i, dist (p' i) (p i) < ε) ∧
      GenPosOn Finset.univ (fun i => (p' i).1) ∧
      (∀ z : F, {x | x ∈ realize p' S ∧ x.1 = z}.Finite) ∧
      DimLE (closure (doublePts p' S)) ((m : ℤ) - 2) := by
  classical
  obtain ⟨P', hd, hg⟩ := exists_genPos (fun i => (p i).1) hε
  refine ⟨fun i => (P' i, (p i).2), fun i => rfl, fun i => ?_, hg,
    finite_vertical hg fun s hs => ⟨Finset.subset_univ s, (hS s hs).trans (by omega)⟩,
    dimLE_closure_doublePts hg (fun s hs => ⟨Finset.subset_univ s, hS s hs⟩) hm⟩
  rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
  exact hd i

/-- Small moves keep finitely many vertices in given open sets. -/
theorem exists_pos_forall_mem {E : Type*} [PseudoMetricSpace E] (p : ι → E) {U : ι → Set E}
    (hU : ∀ i, IsOpen (U i)) (hp : ∀ i, p i ∈ U i) :
    ∃ δ > 0, ∀ p' : ι → E, (∀ i, dist (p' i) (p i) < δ) → ∀ i, p' i ∈ U i := by
  choose r hr hrU using fun i => Metric.isOpen_iff.1 (hU i) (p i) (hp i)
  obtain ⟨δ, hδ, hδr⟩ : ∃ δ > 0, ∀ i, δ ≤ r i := by
    by_cases hι : Nonempty ι
    · obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
      exact ⟨r i₀, hr i₀, fun i => hi₀ i (Finset.mem_univ i)⟩
    · exact ⟨1, one_pos, fun i => (hι ⟨i⟩).elim⟩
  exact ⟨δ, hδ, fun p' hp' i => hrU i (Metric.mem_ball.2 ((hp' i).trans_le (hδr i)))⟩

/-- **Zeeman's Lemma 22 in the cube, with U3.** Let `Ω ⊆ F` be open and convex (the open base
cube), let the vertices of `X` lie in `Ω × (0, 1]`, and let the simplices of `S∂` (the boundary
of `X`) have all their vertices at height `1`, in the open top facet `Ω × {1}`. Then arbitrarily
small horizontal vertex moves give:
* (i) `X ⊆ Ω × (0, 1]` (so `X` misses the base `F × {0}`), and `∂X ⊆ Ω × {1}`;
* (ii) every vertical line meets `X` in finitely many points;
* (iii) `X*` is covered by finitely many affine subspaces of dimension `≤ m - 2`. -/
theorem exists_verticalGP_cube [FiniteDimensional ℝ F] {Ω : Set F} (hΩ : IsOpen Ω) (hΩc : Convex ℝ Ω) (p : ι → F × ℝ)
    (hp : ∀ i, (p i).1 ∈ Ω ∧ 0 < (p i).2 ∧ (p i).2 ≤ 1) {S Sb : Finset (Finset ι)} {m : ℕ}
    (hS : ∀ s ∈ S, s.card ≤ m + 1) (hb : ∀ s ∈ Sb, ∀ i ∈ s, (p i).2 = 1)
    (hm : m + 3 ≤ finrank ℝ F + 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ p' : ι → F × ℝ, (∀ i, (p' i).2 = (p i).2) ∧ (∀ i, dist (p' i) (p i) < ε) ∧
      realize p' S ⊆ Ω ×ˢ Set.Ioc 0 1 ∧ realize p' Sb ⊆ Ω ×ˢ {1} ∧
      (∀ z : F, {x | x ∈ realize p' S ∧ x.1 = z}.Finite) ∧
      DimLE (closure (doublePts p' S)) ((m : ℤ) - 2) := by
  obtain ⟨δ, hδ, hδΩ⟩ := exists_pos_forall_mem (fun i => (p i).1) (fun _ => hΩ)
    fun i => (hp i).1
  obtain ⟨p', hh, hd, -, hfin, hdim⟩ := exists_verticalGP p hS hm (lt_min hε hδ)
  have hΩ' : ∀ i, (p' i).1 ∈ Ω := hδΩ (fun i => (p' i).1) fun i =>
    lt_of_le_of_lt (by rw [Prod.dist_eq]; exact le_max_left _ _) ((hd i).trans_le (min_le_right _ _))
  refine ⟨p', hh, fun i => (hd i).trans_le (min_le_left _ _), ?_, ?_, hfin, hdim⟩
  · refine realize_subset (hΩc.prod (convex_Ioc 0 1)) fun s _ i _ => ⟨hΩ' i, ?_⟩
    rw [hh i]
    exact ⟨(hp i).2.1, (hp i).2.2⟩
  · refine realize_subset (hΩc.prod (convex_singleton 1)) fun s hs i hi => ⟨hΩ' i, ?_⟩
    rw [Set.mem_singleton_iff, hh i]
    exact hb s hs i hi

end Lemma22

end VerticalGP

end TopComb
