module

public import TopComb.ColoredTverberg.Main
public import TopComb.PLApprox.Unconditional

@[expose] public section

/-!
# The optimal colored Tverberg theorem on the `d`-skeleton

A Tverberg-type statement for maps to `ℝ^d` on a complex with `(r - 1)(d + 1) + 1` vertices holds
for maps that are defined and continuous only on the `d`-skeleton of the complex.

* `exists_imagesMeet_of_approx`: the limiting argument. If maps arbitrarily close to `F` have
  coincidences on tuples of faces with a property `P`, then so does `F`.
* `card_le_of_isStrongGP`: a map in strong general position has no coincidence of `r` pairwise
  disjoint faces of a complex with at most `(r - 1)(d + 1) + 1` vertices, one of which has more than
  `d + 1` vertices.
* `exists_partition_skel`: the passage to the `d`-skeleton, for every complex.
* `optimal_colored_tverberg_skel`: the theorem of Blagojević, Matschke and Ziegler for maps on the
  `d`-skeleton of the rainbow complex (Lemma 1 of arXiv:2609.37876).

The proof follows P. Soberón, *The topological Bárány–Larman conjecture for prime numbers*,
arXiv:2609.37876. The approximation in general position is `exists_isGP_isStrongGP_approx`.
-/

noncomputable section

open Finset

namespace TopComb

variable {N r d : ℕ}

/-- **Limits of coincidences.** Let `F` be continuous on `|K|` and let `P` be a property of
`r`-tuples of faces of `K`. If for every `ε > 0` a map `ε`-close to `F` on `|K|` has a coincidence
on a tuple with the property `P`, then `F` has a coincidence on a tuple with the property `P`. -/
theorem exists_imagesMeet_of_approx (hr : 0 < r) (K : Cx N)
    {F : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hF : ContinuousOn F K.space)
    (P : (Fin r → Finset (Fin (N + 1))) → Prop) (hP : ∀ σ, P σ → ∀ i, σ i ∈ K.faces)
    (h : ∀ ε : ℝ, 0 < ε → ∃ g : (Fin (N + 1) → ℝ) → Fin d → ℝ,
      (∀ x ∈ K.space, ‖g x - F x‖ < ε) ∧ ∃ σ, P σ ∧ ImagesMeet g σ) :
    ∃ σ, P σ ∧ ImagesMeet F σ := by
  by_contra hne
  push Not at hne
  let i₀ : Fin r := ⟨0, hr⟩
  let φ : (Fin r → Fin (N + 1) → ℝ) → ℝ := fun x => ‖fun i => F (x i) - F (x i₀)‖
  have hδ (σ : Fin r → Finset (Fin (N + 1))) : ∃ δ : ℝ, 0 < δ ∧
      (P σ → ∀ x ∈ Set.pi Set.univ fun i => face (σ i), δ ≤ φ x) := by
    by_cases hσ : P σ
    · have hc (i : Fin r) : ContinuousOn (fun x : Fin r → Fin (N + 1) → ℝ => F (x i))
          (Set.pi Set.univ fun i => face (σ i)) :=
        hF.comp (continuous_apply i).continuousOn
          fun x hx => K.face_subset_space (hP σ hσ i) (hx i (Set.mem_univ i))
      obtain ⟨δ, h0, hδ⟩ := (isCompact_univ_pi fun i => isCompact_face (σ i)).exists_forall_le'
        (f := φ) (a := 0) (continuousOn_pi.2 fun i => (hc i).sub (hc i₀)).norm (by
          intro x hx
          refine norm_pos_iff.2 fun h0 => hne σ hσ ?_
          have h1 (i) : F (x i) = F (x i₀) := sub_eq_zero.1 (congrFun h0 i)
          exact ImagesMeet.of_points hr (fun i => hx i (Set.mem_univ i))
            fun i j => (h1 i).trans (h1 j).symm)
      exact ⟨δ, h0, fun _ => hδ⟩
    · exact ⟨1, one_pos, fun h => absurd h hσ⟩
  choose δ hδ0 hδ using hδ
  obtain ⟨σ₀, hσ₀⟩ := Finite.exists_min δ
  obtain ⟨g, hg, σ, hσ, hmeet⟩ := h (δ σ₀ / 3) (by linarith [hδ0 σ₀])
  obtain ⟨x, hx, heq⟩ := hmeet.exists_points
  have hxK (i) : x i ∈ K.space := K.face_subset_space (hP σ hσ i) (hx i)
  have hle : φ x ≤ δ σ₀ / 3 + δ σ₀ / 3 := by
    refine (pi_norm_le_iff_of_nonneg (by linarith [hδ0 σ₀])).2 fun i => ?_
    have he : F (x i) - F (x i₀) = (g (x i₀) - F (x i₀)) - (g (x i) - F (x i)) := by
      rw [heq i i₀]; abel
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add (hg _ (hxK i₀)).le (hg _ (hxK i)).le)
  have := hδ σ hσ x fun i _ => hx i
  linarith [hσ₀ σ, hδ0 σ₀]

/-- **Dimension count.** Let `f` be in strong general position on a complex `K` with at most
`(r - 1)(d + 1) + 1` vertices. If the images of `r` pairwise disjoint faces of `K` have a common
point, every one of the faces has at most `d + 1` vertices. -/
theorem card_le_of_isStrongGP (hr : 2 ≤ r) (hN : N ≤ (r - 1) * (d + 1)) {K : Cx N}
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hf : IsStrongGP K f)
    {σ : Fin r → Finset (Fin (N + 1))} (hσ : ∀ i, σ i ∈ K.faces)
    (hdisj : ∀ i j, i ≠ j → Disjoint (σ i) (σ j)) (hmeet : ImagesMeet f σ) (i : Fin r) :
    #(σ i) ≤ d + 1 := by
  by_contra hi
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
  let ρ : Fin (m + 1) → Finset (Fin (N + 1)) := fun j => σ (i.succAbove j)
  have hsum : #(σ i) + ∑ j, #(ρ j) ≤ N + 1 := by
    have h := card_biUnion (s := univ) (t := σ) fun i _ j _ hij => hdisj i j hij
    rw [Fin.sum_univ_succAbove _ i] at h
    rw [← h]
    simpa using card_le_univ (univ.biUnion σ)
  have hN' : N ≤ (m + 1) * (d + 1) := by simpa using hN
  have hsum' : ∑ j, #(ρ j) ≤ m * (d + 1) := by nlinarith
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : #(ρ 0) ≤ 0 := by simpa using hsum'
    exact (K.nonempty_of_mem _ (hσ _)).card_pos.not_ge h0
  · obtain ⟨x, hx, heq⟩ := hmeet.exists_points
    have hmem : (fun j => x (i.succAbove j)) ∈ coinSet f ρ := by
      refine ⟨fun j => hx _, fun j k hjk => ?_, fun j k => heq _ _⟩
      by_contra hne
      exact ne_of_mem_face_of_disjoint
        (hdisj _ _ (Fin.succAbove_right_injective.ne hne)) (hx _) (hx _) hjk
    have h := (hf (m + 1) ρ (by omega) fun j => hσ _).eq_empty (by
      have h1 : (∑ j, (#(ρ j) : ℤ)) ≤ m * (d + 1) := by exact_mod_cast hsum'
      rw [sum_sub_distrib]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      push_cast
      nlinarith)
    exact Set.notMem_empty _ (h ▸ hmem)

/-- **Passage to the `d`-skeleton.** Let `K` be a complex with at most `(r - 1)(d + 1) + 1`
vertices such that every continuous map `|K| → ℝ^d` has `r` pairwise disjoint faces whose images
have a common point. Then the same holds for every continuous map on the `d`-skeleton of `K`. -/
theorem exists_partition_skel (hr : 2 ≤ r) (hN : N ≤ (r - 1) * (d + 1)) (K : Cx N)
    (hK : ∀ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space →
      ∃ σ : Fin r → Finset (Fin (N + 1)), (∀ i, σ i ∈ K.faces) ∧
        (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ ImagesMeet f σ)
    (h : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hh : ContinuousOn h (K.skel d).space) :
    ∃ σ : Fin r → Finset (Fin (N + 1)), (∀ i, σ i ∈ (K.skel d).faces) ∧
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ ImagesMeet h σ := by
  obtain ⟨F, hF, hFh⟩ := exists_continuous_extension (Cx.isClosed_space _) hh
  obtain ⟨σ, ⟨hσ, hdisj⟩, hmeet⟩ := exists_imagesMeet_of_approx (r := r) (by omega) K
    hF.continuousOn
    (fun σ => (∀ i, σ i ∈ (K.skel d).faces) ∧ ∀ i j, i ≠ j → Disjoint (σ i) (σ j))
    (fun σ hσ i => (hσ.1 i).1) (by
      intro ε hε
      obtain ⟨g, hGP, hSGP, hclose⟩ := exists_isGP_isStrongGP_approx 2 d (fun _ => d) le_rfl
        (fun _ => le_rfl) N K F hF.continuousOn ε hε
      obtain ⟨σ, hσ, hdisj, hmeet⟩ := hK g hGP.2.1
      exact ⟨g, hclose, σ, ⟨fun i => ⟨hσ i, card_le_of_isStrongGP hr hN hSGP hσ hdisj hmeet i⟩,
        hdisj⟩, hmeet⟩)
  refine ⟨σ, hσ, hdisj, ?_⟩
  obtain ⟨y, hy⟩ := hmeet
  refine ⟨y, fun i => ?_⟩
  obtain ⟨x, hx, rfl⟩ := hy i
  exact ⟨x, hx, (hFh (Cx.face_subset_space _ (hσ i) hx)).symm⟩

/-- **The optimal colored Tverberg theorem on the `d`-skeleton** (Lemma 1 of arXiv:2609.37876).
Let `r` be a prime and let `N + 1 ≥ (r - 1)(d + 1) + 1` vertices be colored with at most `r - 1`
vertices of each color. Every map to `ℝ^d` that is continuous on the `d`-skeleton of the rainbow
complex has `r` pairwise disjoint rainbow faces with at most `d + 1` vertices whose images have a
common point. In the paper the colors have `r - 1, …, r - 1, 1` vertices. -/
theorem optimal_colored_tverberg_skel (hr : r.Prime) (hN : (r - 1) * (d + 1) ≤ N)
    {ι : Type*} [DecidableEq ι] (col : Fin (N + 1) → ι)
    (hcol : ∀ c, (univ.filter fun v => col v = c).card ≤ r - 1)
    (h : (Fin (N + 1) → ℝ) → Fin d → ℝ)
    (hh : ContinuousOn h ((Cx.rainbow col).skel d).space) :
    ∃ σ : Fin r → Finset (Fin (N + 1)),
      (∀ i, σ i ∈ ((Cx.rainbow col).skel d).faces) ∧
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ ImagesMeet h σ := by
  classical
  let e : Fin ((r - 1) * (d + 1) + 1) ↪ Fin (N + 1) := Fin.castLEEmb (Nat.succ_le_succ hN)
  have hcol' (c : ι) : (univ.filter fun v => (col ∘ e) v = c).card ≤ r - 1 :=
    (card_le_card_of_injOn e (fun v hv => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩)
      (fun _ _ _ _ h => e.injective h)).trans (hcol c)
  have hface {σ : Finset (Fin ((r - 1) * (d + 1) + 1))}
      (hσ : σ ∈ ((Cx.rainbow (col ∘ e)).skel d).faces) :
      σ.map e ∈ ((Cx.rainbow col).skel d).faces :=
    ⟨ColoredTverberg.rainbow_map_mem e col hσ.1, by rw [card_map]; exact hσ.2⟩
  obtain ⟨σ, hσ, hdisj, hmeet⟩ := exists_partition_skel (d := d) hr.two_le le_rfl
    (Cx.rainbow (col ∘ e))
    (fun f hf => optimal_colored_tverberg hr le_rfl (col ∘ e) hcol' f hf) (h ∘ pushVert e)
    (hh.comp (continuous_pushVert e).continuousOn fun x hx =>
      Cx.face_subset_space _ (hface hx.2.2)
        (pushVert_mem_face e (mem_face_supp ⟨hx.1, hx.2.1⟩)))
  exact ⟨fun i => (σ i).map e, fun i => hface (hσ i),
    fun i j hij => (disjoint_map e).2 (hdisj i j hij), ImagesMeet.push e hmeet⟩

end TopComb
