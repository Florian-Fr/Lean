module

public import TopComb.KSets.PlanarLines
import TopComb.Convex.GenericConfigurations

/-!
# Perturbation of lines that preserves vertices of the middle level

If two of finitely many lines meet in the middle level, and no other line contains their common
point, then the same holds for all lines that are sufficiently close to the given lines. Lines in
general position are dense. So a family of lines, which may contain parallel lines, can be replaced
by lines in general position without a loss of such vertices.

## Main definitions

* `TopComb.KSets.IsMiddleVertex l i j`: the lines `l i` and `l j` meet in the middle level, and no
  other line contains their common point.

## Main results

* `TopComb.KSets.IsMiddleVertex.eventually_meetInMiddle`: the property is preserved for close lines.
* `TopComb.KSets.exists_linesInGeneralPosition_mem`: lines in general position are dense.
* `TopComb.KSets.exists_linesInGeneralPosition_of_isMiddleVertex`: **a perturbation into general
  position that preserves vertices of the middle level**.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 11.2.
-/

@[expose] public section

open Finset EuclideanSpace Filter Topology

namespace TopComb.KSets

variable {ι : Type*} {l : ι → ℝ × ℝ} {i j : ι}

/-- **A simple vertex of the middle level**: the lines `l i` and `l j` have different slopes, their
common point has as many of the lines above it as below it, and it lies on no other line. -/
def IsMiddleVertex [Fintype ι] (l : ι → ℝ × ℝ) (i j : ι) : Prop :=
  (l i).1 ≠ (l j).1 ∧ ∃ x, lineHeight (l i) x = lineHeight (l j) x ∧
    lineBalance l x (lineHeight (l i) x) = 0 ∧
      ∀ k, lineHeight (l k) x = lineHeight (l i) x → k = i ∨ k = j

theorem IsMiddleVertex.meetInMiddle [Fintype ι] (h : IsMiddleVertex l i j) : MeetInMiddle l i j :=
  ⟨h.1, h.2.imp fun _ hx => ⟨hx.1, hx.2.1⟩⟩

theorem MeetInMiddle.isMiddleVertex [Fintype ι] (hl : LinesInGeneralPosition l)
    (h : MeetInMiddle l i j) : IsMiddleVertex l i j := by
  obtain ⟨h1, x, h2, h3⟩ := h
  refine ⟨h1, x, h2, h3, fun k hk => ?_⟩
  by_contra! hne
  exact hl.2 i j k (fun h => h1 (by rw [h])) hne.1.symm hne.2.symm x h2 hk.symm

/-- **Vertices of the middle level are preserved** for lines that are close to the given lines. -/
theorem IsMiddleVertex.eventually_meetInMiddle [Fintype ι] (h : IsMiddleVertex l i j) :
    ∀ᶠ l' in 𝓝 l, MeetInMiddle l' i j := by
  obtain ⟨h1, x, h2, h3, h4⟩ := h
  have hx := (lineHeight_eq_iff h1).1 h2
  have ht : ∀ k, Tendsto (fun l' : ι → ℝ × ℝ => l' k) (𝓝 l) (𝓝 (l k)) := fun k =>
    (continuous_apply k).tendsto l
  have ha := fun k => (continuous_fst.tendsto _).comp (ht k)
  have hb := fun k => (continuous_snd.tendsto _).comp (ht k)
  have hX : Tendsto (fun l' : ι → ℝ × ℝ => crossingAbscissa (l' i) (l' j)) (𝓝 l) (𝓝 x) := by
    rw [hx]
    exact ((hb j).sub (hb i)).div ((ha i).sub (ha j)) (sub_ne_zero.2 h1)
  have h5 : ∀ᶠ l' in 𝓝 l, ∀ k, k ≠ i → k ≠ j →
      SignType.sign (lineHeight (l' k) (crossingAbscissa (l' i) (l' j)) -
        lineHeight (l' i) (crossingAbscissa (l' i) (l' j))) =
          SignType.sign (lineHeight (l k) x - lineHeight (l i) x) := by
    refine eventually_all.2 fun k => ?_
    by_cases hk : k = i ∨ k = j
    · exact .of_forall fun _ h h' => (hk.elim h h').elim
    · filter_upwards [eventually_sign_eq ((tendsto_lineHeight (ht k) hX).sub
        (tendsto_lineHeight (ht i) hX)) (sub_ne_zero.2 (mt (h4 k) hk))] with l' hl' _ _ using hl'
  filter_upwards [h5, ((ha i).sub (ha j)).eventually_ne (sub_ne_zero.2 h1)] with l' h6 h7
  have h7 : (l' i).1 ≠ (l' j).1 := sub_ne_zero.1 h7
  have h8 := (lineHeight_eq_iff h7).2 rfl
  refine ⟨h7, _, h8, ?_⟩
  rw [← h3, lineBalance, lineBalance]
  refine sum_congr rfl fun k _ => ?_
  by_cases hki : k = i
  · rw [hki, sub_self, sub_self]
  by_cases hkj : k = j
  · rw [hkj, h8, sub_self, ← h2, sub_self]
  rw [h6 k hki hkj]

/-- **Lines in general position are dense**: every neighborhood of a finite family of lines contains
a family in general position. -/
theorem exists_linesInGeneralPosition_mem [Finite ι] {U : Set (ι → ℝ × ℝ)} (hU : U ∈ 𝓝 l) :
    ∃ l' ∈ U, LinesInGeneralPosition l' := by
  have := Fintype.ofFinite ι
  -- lines with different slopes
  let e := Finite.equivFin ι
  let s : ℝ → ι → ℝ × ℝ := fun θ k => ((l k).1 + θ * (e k : ℕ), (l k).2)
  have hs : Tendsto s (𝓝[>] 0) (𝓝 l) := by
    have h : Continuous s := by
      unfold s
      fun_prop
    have h1 := h.tendsto 0
    have h2 : s 0 = l := by simp [s]
    rw [h2] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have h1 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → (s θ i).1 ≠ (s θ j).1 := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : (l i).1 = (l j).1
    · filter_upwards [self_mem_nhdsWithin] with θ hθ hne h
      have hθ : 0 < θ := hθ
      have h2 : θ * ((e i : ℕ) : ℝ) = θ * ((e j : ℕ) : ℝ) := by
        have : (l i).1 + θ * ((e i : ℕ) : ℝ) = (l j).1 + θ * ((e j : ℕ) : ℝ) := h
        linarith
      have h3 := mul_left_cancel₀ hθ.ne' h2
      exact hne (e.injective (Fin.ext (Nat.cast_injective h3)))
    · have h2 := fun k => (continuous_fst.tendsto _).comp ((tendsto_pi_nhds.1 hs) k)
      filter_upwards [((h2 i).sub (h2 j)).eventually_ne (sub_ne_zero.2 hij)] with θ hθ _
      exact sub_ne_zero.1 hθ
  obtain ⟨θ, hθ, hθU⟩ := (h1.and (hs.eventually (eventually_mem_nhds_iff.2 hU))).exists
  -- general position of the dual points
  let Φ : (ι → EuclideanSpace ℝ (Fin 2)) → ι → ℝ × ℝ := fun p k => (p k 0, -p k 1)
  have hΦ : Continuous Φ := by
    unfold Φ
    fun_prop
  have hΦ' : ∀ l' : ι → ℝ × ℝ, Φ (fun k => pointOfLine (l' k)) = l' := fun l' => by
    funext k
    simp [Φ, pointOfLine]
  have hΦ'' : ∀ p, (fun k => pointOfLine (Φ p k)) = p := fun p => by
    funext k
    ext a
    fin_cases a <;> simp [Φ, pointOfLine]
  have hopen : ∀ᶠ l' in 𝓝 (s θ), l' ∈ U ∧ ∀ i j, i ≠ j → (l' i).1 ≠ (l' j).1 := by
    refine Filter.Eventually.and hθU (eventually_all.2 fun i => eventually_all.2 fun j => ?_)
    by_cases hij : i = j
    · exact .of_forall fun _ h => absurd hij h
    · have h2 : Continuous fun l' : ι → ℝ × ℝ => (l' i).1 - (l' j).1 := by fun_prop
      filter_upwards [h2.continuousAt.eventually_ne (sub_ne_zero.2 (hθ i j hij))] with l' h3 _
      exact sub_ne_zero.1 h3
  rw [← hΦ' (s θ)] at hopen
  obtain ⟨p, hp, h2, h3⟩ := (dense_inGeneralPosition ι 2).inter_nhds_nonempty
    (hΦ.continuousAt.eventually hopen)
  refine ⟨Φ p, h2, linesInGeneralPosition_iff.2 ⟨fun i j hij => ?_, ?_⟩⟩
  · by_contra hne
    exact h3 i j hne hij
  · rw [hΦ'']
    exact hp

/-- **A perturbation into general position** that preserves all simple vertices of the middle
level. -/
theorem exists_linesInGeneralPosition_of_isMiddleVertex [Fintype ι] (l : ι → ℝ × ℝ) :
    ∃ l', LinesInGeneralPosition l' ∧ ∀ i j, IsMiddleVertex l i j → MeetInMiddle l' i j := by
  have h : ∀ᶠ l' in 𝓝 l, ∀ i j, IsMiddleVertex l i j → MeetInMiddle l' i j := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : IsMiddleVertex l i j
    · filter_upwards [hij.eventually_meetInMiddle] with l' h _ using h
    · exact .of_forall fun _ h => absurd h hij
  obtain ⟨l', h1, h2⟩ := exists_linesInGeneralPosition_mem h
  exact ⟨l', h2, h1⟩

end TopComb.KSets
