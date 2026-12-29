module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.Connected.Clopen

@[expose] public section

/-!
# Homeomorphisms that move a point inside an open set

* `TopComb.exists_homeomorph_eq_of_isPreconnected`: for two points `p`, `q` of a connected open set
  `G` of a Banach space there is a homeomorphism of the space that maps `p` to `q` and fixes all
  points outside `G`.
* `TopComb.isPreconnected_diff_biUnion`: a connected open set stays connected when finitely many
  pieces `X i` are removed, if each piece lies in an open set `H i` for which `H i \ X i` is
  connected and not empty, and `H i` does not meet the other pieces.

**Proof.** A small move is `x ↦ x + φ x • (q - p)` with a function `φ` that is `1` at `p`, vanishes
outside a ball and has a small Lipschitz constant. The points that can be reached from `p` form an
open set, and so do the points that cannot be reached.
-/

open Set Metric Topology

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **A small move.** Any point `q` with `‖q - p‖ < r` is the image of `p` under a homeomorphism
that fixes all points outside the open ball with centre `p` and radius `r`. -/
theorem exists_homeomorph_eq_of_mem_ball {p q : E} {r : ℝ} (hq : q ∈ ball p r) :
    ∃ h : E ≃ₜ E, (∀ x ∉ ball p r, h x = x) ∧ h p = q := by
  have hr : 0 < r := pos_of_mem_ball hq
  have hv : ‖q - p‖ < r := by rwa [← dist_eq_norm]
  set φ : E → ℝ := fun x => max 0 (1 - dist x p / r) with hφ
  let c : NNReal := ⟨‖q - p‖ / r, by positivity⟩
  have hc : c < 1 := by
    rw [← NNReal.coe_lt_coe]
    exact (div_lt_one hr).2 hv
  have hlip (x y : E) : |φ x - φ y| ≤ dist x y / r := by
    have h1 : |φ x - φ y| ≤ |(1 - dist x p / r) - (1 - dist y p / r)| := by
      simpa only [hφ, max_comm (0 : ℝ)] using abs_max_sub_max_le_abs _ _ (0 : ℝ)
    refine h1.trans ?_
    rw [show (1 - dist x p / r) - (1 - dist y p / r) = (dist y p - dist x p) / r by ring, abs_div,
      abs_of_pos hr, dist_comm x y]
    exact div_le_div_of_nonneg_right (abs_dist_sub_le y x p) hr.le
  have hf : ApproximatesLinearOn (fun x => x + φ x • (q - p))
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) univ c := by
    intro x _ y _
    have h1 : x + φ x • (q - p) - (y + φ y • (q - p)) -
        ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) (x - y) =
          (φ x - φ y) • (q - p) := by
      simp only [ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.coe_id', id_eq, sub_smul]
      abel
    rw [h1, norm_smul, Real.norm_eq_abs]
    calc |φ x - φ y| * ‖q - p‖ ≤ dist x y / r * ‖q - p‖ :=
          mul_le_mul_of_nonneg_right (hlip x y) (norm_nonneg _)
      _ = ‖q - p‖ / r * ‖x - y‖ := by rw [dist_eq_norm]; ring
  have hc' : Subsingleton E ∨
      c < ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with h | h
    · exact Or.inl h
    · right
      simpa using hc
  refine ⟨hf.toHomeomorph _ hc', fun x hx => ?_, ?_⟩
  · have : φ x = 0 := by
      rw [mem_ball, not_lt] at hx
      exact max_eq_left (sub_nonpos.2 ((one_le_div hr).2 hx))
    change x + φ x • (q - p) = x
    rw [this, zero_smul, add_zero]
  · change p + φ p • (q - p) = q
    simp [hφ]

/-- **Moving a point.** For two points `p` and `q` of a connected open set `G` there is a
homeomorphism of the space that maps `p` to `q` and fixes all points outside `G`. -/
theorem exists_homeomorph_eq_of_isPreconnected {G : Set E} (hG : IsOpen G) (hc : IsPreconnected G)
    {p q : E} (hp : p ∈ G) (hq : q ∈ G) : ∃ h : E ≃ₜ E, (∀ x ∉ G, h x = x) ∧ h p = q := by
  let A : Set E := {x ∈ G | ∃ h : E ≃ₜ E, (∀ x ∉ G, h x = x) ∧ h p = x}
  -- a point `x` of a small ball around `y` is reached if and only if `y` is reached
  have key {x y : E} (hy : y ∈ G) {r : ℝ} (hr : ball y r ⊆ G) (hx : x ∈ ball y r) :
      x ∈ A ↔ y ∈ A := by
    obtain ⟨f, hf, hfy⟩ := exists_homeomorph_eq_of_mem_ball hx
    have hf' (z : E) (hz : z ∉ G) : f z = z := hf z fun h => hz (hr h)
    constructor
    · rintro ⟨-, h, hh, hhp⟩
      refine ⟨hy, h.trans f.symm, fun z hz => ?_, ?_⟩
      · rw [Homeomorph.trans_apply, hh z hz, Homeomorph.symm_apply_eq, hf' z hz]
      · rw [Homeomorph.trans_apply, hhp, Homeomorph.symm_apply_eq, hfy]
    · rintro ⟨-, h, hh, hhp⟩
      refine ⟨hr hx, h.trans f, fun z hz => ?_, ?_⟩
      · rw [Homeomorph.trans_apply, hh z hz, hf' z hz]
      · rw [Homeomorph.trans_apply, hhp, hfy]
  have h1 : IsOpen A := isOpen_iff.2 fun y hy => by
    obtain ⟨r, hr, hrG⟩ := isOpen_iff.1 hG y hy.1
    exact ⟨r, hr, fun x hx => (key hy.1 hrG hx).2 hy⟩
  have h2 : IsOpen (G \ A) := isOpen_iff.2 fun y hy => by
    obtain ⟨r, hr, hrG⟩ := isOpen_iff.1 hG y hy.1
    exact ⟨r, hr, fun x hx => ⟨hrG hx, fun h => hy.2 ((key hy.1 hrG hx).1 h)⟩⟩
  have hpA : p ∈ A := ⟨hp, Homeomorph.refl E, fun _ _ => rfl, rfl⟩
  have h3 : G ⊆ A := hc.subset_left_of_subset_union h1 h2 disjoint_sdiff_right
    (fun x hx => (em (x ∈ A)).imp id fun h => ⟨hx, h⟩) ⟨p, hp, hpA⟩
  exact (h3 hq).2

/-- A connected open set `G` stays connected when a piece `X` is removed, if `X` lies in an open
subset `H` of `G` for which `H \ X` is connected and not empty. -/
theorem isPreconnected_diff_of_isPreconnected {Y : Type*} [TopologicalSpace Y] {G H X : Set Y}
    (hG : IsPreconnected G) (hH : IsOpen H) (hHG : H ⊆ G) (hXH : X ⊆ H) (hGX : IsOpen (G \ X))
    (hc : IsPreconnected (H \ X)) (hne : (H \ X).Nonempty) : IsPreconnected (G \ X) := by
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv huv hd
  -- one of the two sets contains `H \ X`
  have key {u v : Set Y} (hu : IsOpen u) (hv : IsOpen v) (huv : G \ X ⊆ u ∪ v)
      (hd : (G \ X) ∩ (u ∩ v) = ∅) (h : H \ X ⊆ u) : G \ X ⊆ u := by
    have h1 : G ⊆ (G \ X) ∩ u ∪ H := by
      refine hG.subset_left_of_subset_union (v := (G \ X) ∩ v) ((hGX.inter hu).union hH)
        (hGX.inter hv) ?_ ?_ ?_
      · rw [disjoint_left]
        rintro x (hx | hx) hx'
        · exact (hd ▸ ⟨hx.1, hx.2, hx'.2⟩ : x ∈ (∅ : Set Y)).elim
        · exact (hd ▸ ⟨hx'.1, h ⟨hx, hx'.1.2⟩, hx'.2⟩ : x ∈ (∅ : Set Y)).elim
      · intro x hx
        by_cases hxX : x ∈ X
        · exact Or.inl (Or.inr (hXH hxX))
        · exact (huv ⟨hx, hxX⟩).imp (fun h => Or.inl ⟨⟨hx, hxX⟩, h⟩) fun h => ⟨⟨hx, hxX⟩, h⟩
      · obtain ⟨x, hx⟩ := hne
        exact ⟨x, hHG hx.1, Or.inr hx.1⟩
    intro x hx
    rcases h1 hx.1 with h2 | h2
    exacts [h2.2, h ⟨h2, hx.2⟩]
  have hsub : H \ X ⊆ G \ X := sdiff_subset_sdiff_left hHG
  rcases isPreconnected_iff_subset_of_disjoint.1 hc u v hu hv (hsub.trans huv)
    (subset_empty_iff.1 fun x hx => hd ▸ ⟨hsub hx.1, hx.2⟩) with h | h
  · exact Or.inl (key hu hv huv hd h)
  · exact Or.inr (key hv hu (by rwa [union_comm]) (by rwa [inter_comm v u]) h)

/-- **Removing finitely many pieces.** A connected open set `G` stays connected when finitely many
sets `X i` are removed, if every `X i` lies in an open subset `H i` of `G` for which `H i \ X i` is
connected and not empty, and `H i` does not meet the other sets `X j`. -/
theorem isPreconnected_diff_biUnion {Y ι : Type*} [TopologicalSpace Y] {G : Set Y} {H X : ι → Set Y}
    (hG : IsPreconnected G) (hH : ∀ i, IsOpen (H i)) (hHG : ∀ i, H i ⊆ G) (hXH : ∀ i, X i ⊆ H i)
    (hGX : ∀ s : Finset ι, IsOpen (G \ ⋃ i ∈ s, X i)) (hc : ∀ i, IsPreconnected (H i \ X i))
    (hne : ∀ i, (H i \ X i).Nonempty) (hd : ∀ i j, i ≠ j → Disjoint (H i) (X j)) (s : Finset ι) :
    IsPreconnected (G \ ⋃ i ∈ s, X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hG
  | insert i s hi ih =>
    have h1 : G \ ⋃ j ∈ insert i s, X j = (G \ ⋃ j ∈ s, X j) \ X i := by
      rw [Finset.set_biUnion_insert, sdiff_sdiff, union_comm]
    rw [h1]
    refine isPreconnected_diff_of_isPreconnected ih (hH i) (fun x hx => ⟨hHG i hx, ?_⟩) (hXH i)
      (h1 ▸ hGX _) (hc i) (hne i)
    simp only [mem_iUnion, not_exists]
    exact fun j hj hx' => disjoint_left.1 (hd i j fun h => hi (h ▸ hj)) hx hx'

end TopComb
