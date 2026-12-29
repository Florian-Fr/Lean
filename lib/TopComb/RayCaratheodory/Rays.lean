module

public import TopComb.RayCaratheodory.Unused
public import TopComb.RayCaratheodory.Search

@[expose] public section

/-!
# Ray and half-space theorems

A nearest point of a colourful hull has a positive representation on
an affinely independent set. If the point is nonzero, this set is
linearly independent and lies in a supporting hyperplane. The argument
with unused colours forces a full transversal, so that the generic ray
search applies even in degenerate position.
-/

noncomputable section

namespace TopComb.RayCaratheodory

open Module Finset
open scoped Classical RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι κ : Type} {A : ι → Finset E}

variable [Fintype κ]

lemma supporting {b : κ → E} {l : κ → ℝ} {z : E}
    (hl : ∀ i, 0 < l i) (one : ∑ i, l i = 1) (eq : ∑ i, l i • b i = z)
    (far : ∀ i, ‖z‖ ^ 2 ≤ ⟪z, b i⟫) :
    ∀ i, ⟪z, b i⟫ = ‖z‖ ^ 2 := by
  have h : ∑ i, l i * ⟪z, b i⟫ = ‖z‖ ^ 2 := by
    calc
      _ = ⟪z, ∑ i, l i • b i⟫ := by simp [inner_sum, real_inner_smul_right]
      _ = _ := by rw [eq, real_inner_self_eq_norm_sq]
  have zero : ∑ i, l i * (⟪z, b i⟫ - ‖z‖ ^ 2) = 0 := by
    simp only [mul_sub, sum_sub_distrib, h, ← sum_mul, one, one_mul, sub_self]
  intro i
  have e := (sum_eq_zero_iff_of_nonneg (fun k _ =>
    mul_nonneg (hl k).le (sub_nonneg.mpr (far k)))).mp zero i (mem_univ i)
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (hl i).ne')

lemma independent_on_support {b : κ → E} {z : E} (nz : z ≠ 0)
    (aff : AffineIndependent ℝ b) (eq : ∀ i, ⟪z, b i⟫ = ‖z‖ ^ 2) :
    LinearIndependent ℝ b := by
  refine Fintype.linearIndependent_iff.mpr fun g h k => ?_
  have x := congrArg (fun y => ⟪z, y⟫) h
  simp only [inner_sum, real_inner_smul_right, eq, inner_zero_right, ← sum_mul] at x
  have total := (mul_eq_zero.mp x).resolve_right (by positivity)
  exact aff univ g total (by rw [weightedVSub_eq_linear_combination _ total, h]) k (mem_univ k)

variable [Fintype ι] [FiniteDimensional ℝ E]

/-- Theorem 1.3. No general position assumption is required. -/
theorem ray_theorem (count : Fintype.card ι = finrank ℝ E + 1)
    (ne : ∀ i, (A i).Nonempty) (h : Rays A) : ∃ f, Covers A f := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨z, f, mf, m, minimal⟩ := closest ne
  by_cases nz : z = 0
  · exact ⟨f, mf, nz ▸ m⟩
  obtain ⟨K, _, b, l, sub, aff, pos, one, eq⟩ := eq_pos_convex_span_of_mem_convexHull m
  choose c col using fun k => sub (Set.mem_range_self k)
  have inj : Function.Injective c := fun i j e => aff.injective (by rw [← col, ← col, e])
  have used : ∀ k, ⟪z, b k⟫ = ‖z‖ ^ 2 := by
    refine supporting pos one eq fun k => VeryColorful.sq_le_inner_of_forall_norm_le
      (convex_convexHull ℝ _) m (minimal f mf) (subset_convexHull ℝ _ (sub ⟨k, rfl⟩))
  have li := independent_on_support nz aff used
  have member (k) : b k ∈ A (c k) := col k ▸ mf (c k)
  have far (j) (miss : ∀ k, c k ≠ j) (y) (my : y ∈ A j) : ‖z‖ ^ 2 ≤ ⟪z, y⟫ := by
    let g := Function.update f j y
    have mg (i) : g i ∈ A i := by
      by_cases e : i = j
      · simp [g, e, my]
      · simpa [g, e] using mf i
    have mz : z ∈ convexHull ℝ (Set.range g) := by
      rw [← eq]
      refine (convex_convexHull ℝ _).sum_mem (fun k _ => (pos k).le) one
        fun k _ => subset_convexHull ℝ _ ⟨c k, ?_⟩
      unfold g
      rw [Function.update_of_ne (miss k), col]
    exact VeryColorful.sq_le_inner_of_forall_norm_le (convex_convexHull ℝ _)
      mz (minimal g mg) (subset_convexHull ℝ _ ⟨j, Function.update_self ..⟩)
  have le := li.fintype_card_le_finrank
  obtain ⟨j, miss⟩ : ∃ j, ∀ k, c k ≠ j := by
    by_contra! sur
    have := Fintype.card_le_of_surjective c sur
    omega
  have all (i : ι) (ni : i ≠ j) : ∃ k, c k = i := by
    by_contra! u
    exact ni (one_missing ne h (innerₗ E z) (r := ‖z‖ ^ 2) (by positivity) c
      (fun k => ⟨_, member k, used k⟩) far miss u)
  have size : Fintype.card K = finrank ℝ E := by
    have large : Fintype.card {i // i ≠ j} ≤ Fintype.card K :=
      Fintype.card_le_of_surjective (fun k => (⟨c k, miss k⟩ : {i // i ≠ j}))
        fun i => (all _ i.2).imp fun _ e => Subtype.ext e
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq] at large
    omega
  have : Nonempty K := by
    by_contra! em
    simp at one
  let B := basisOfLinearIndependentOfCardEqFinrank li size
  have T : Face A K := ⟨c, inj, B, fun i => by
    rw [show ⇑B = b from coe_basisOfLinearIndependentOfCardEqFinrank li size]
    exact member i⟩
  rw [← size] at count
  exact half_space ne count T (h.halfSpace count)

/-- Theorem 1.4. Only independence of the colourful transversals is used
from the general position hypothesis. -/
theorem transversal_theorem (count : Fintype.card ι = finrank ℝ E + 1)
    (ne : ∀ i, (A i).Nonempty)
    (gp : ∀ (c : Fin (finrank ℝ E) ↪ ι) (v : Fin (finrank ℝ E) → E),
      (∀ i, v i ∈ A (c i)) → LinearIndependent ℝ v)
    (h : HalfSpace A (Fin (finrank ℝ E))) : ∃ f, Covers A f := by
  choose f mf using ne
  obtain ⟨c⟩ : Nonempty (Fin (finrank ℝ E) ↪ ι) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; omega)
  have li := gp c (f ∘ c) fun i => mf _
  by_cases z : finrank ℝ E = 0
  · have : Subsingleton E := (Module.finrank_zero_iff (R := ℝ)).mp z
    obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    exact ⟨f, mf, subset_convexHull ℝ _ ⟨i, Subsingleton.elim _ _⟩⟩
  have : Nonempty (Fin (finrank ℝ E)) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero z)
  let B := basisOfLinearIndependentOfCardEqFinrank li (Fintype.card_fin _)
  refine half_space (A := A) (fun i => ⟨_, mf i⟩) (by rw [Fintype.card_fin]; exact count)
    ⟨c, c.injective, B, fun i => ?_⟩ h
  rw [show ⇑B = f ∘ c from coe_basisOfLinearIndependentOfCardEqFinrank li _]
  exact mf _

end TopComb.RayCaratheodory
