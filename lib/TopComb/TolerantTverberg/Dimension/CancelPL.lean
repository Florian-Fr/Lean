module

public import TopComb.TolerantTverberg.Dimension.CollarPL

/-!
# Piecewise linear approximation of a half-space map relative to `L`

Let `f₀` be a piecewise linear half-space map on the `s`-skeleton, and let `f` be a half-space map
that agrees with `f₀` on `L`. Then `f` can be replaced by a piecewise linear half-space map that
agrees with `f₀` on `L`, such that no balanced tuple without `r`-fold points gets one
(`exists_isPLOn_isHalfSpaceMap_eqOn`).

The difference `f - f₀` vanishes on `L`, so its interpolation on a fine subdivision vanishes there
too. The sum of `f₀` and this interpolation is piecewise linear and close to `f`, but its height may
be negative close to `L`. The height is replaced by its maximum with `min (f₀)_d δ`.

This gives the piecewise linear map in Lemma B.7 of arXiv:2612.30206.
-/

@[expose] public section

noncomputable section

open Finset TopComb Topology

namespace TopComb.TolerantTverberg.Dimension

variable {r N e s : ℕ}

/-- **Piecewise linear approximation relative to `L`.** Let `f₀` and `f` be half-space maps on the
`s`-skeleton that agree on `L`, and let `f₀` be piecewise linear. Then there is a piecewise linear
half-space map `f'` that agrees with `f₀` on `L`, such that the images of the faces of a balanced
tuple under `f'` have no common point if this holds for `f`. -/
theorem exists_isPLOn_isHalfSpaceMap_eqOn {f₀ f : (Fin (N + 1) → ℝ) → Fin (e + 1) → ℝ}
    (hPL : IsPLOn (skelCard N (s + 1)) f₀) (hf₀ : IsHalfSpaceMap r s (skelCard N (s + 1)) f₀)
    (hf : IsHalfSpaceMap r s (skelCard N (s + 1)) f) (hL : Set.EqOn f f₀ (skelCard N s).space) :
    ∃ f' : (Fin (N + 1) → ℝ) → Fin (e + 1) → ℝ, IsPLOn (skelCard N (s + 1)) f' ∧
      IsHalfSpaceMap r s (skelCard N (s + 1)) f' ∧ Set.EqOn f' f₀ (skelCard N s).space ∧
      ∀ A : Fin r → Finset (Fin (N + 1)), IsTuple (s + 1) A → interPts f A = ∅ →
        interPts f' A = ∅ := by
  set K := skelCard N (s + 1) with hK
  have hKS : ∀ {x}, x ∈ K.space → x ∈ Simplex N := fun hx => ⟨hx.1, hx.2.1⟩
  -- the margin on the balanced tuples without `r`-fold points
  obtain ⟨c, hc, hmar⟩ := exists_pos_forall
    (ι := {A : Fin r → Finset (Fin (N + 1)) // IsTuple (s + 1) A ∧ interPts f A = ∅})
    (P := fun A c => ∀ x : Fin r → Fin (N + 1) → ℝ, (∀ i, x i ∈ TopComb.face (A.1 i)) →
      ∃ i j, c ≤ dist (f (x i)) (f (x j)))
    fun ⟨A, hA, h0⟩ => by
      obtain ⟨c, hc, h⟩ := exists_margin_off hf.continuousOn (A := A)
        (fun i => ⟨card_pos.1 (by rw [hA.1 i]; omega), (hA.1 i).le⟩) one_pos
      refine ⟨c, hc, fun c' _ hc' x h1 => ?_⟩
      obtain ⟨i, j, h3⟩ := h x h1 (by simp [h0])
      exact ⟨i, j, hc'.trans h3⟩
  set δ := c / 6 with hδ
  have hδ0 : 0 < δ := by positivity
  -- the interpolation of the difference
  let D : (Fin (N + 1) → ℝ) → Fin (e + 1) → ℝ := fun x => f x - f₀ x
  obtain ⟨m, hm, hclose, -⟩ := exists_fine_interp K (f := D)
    (hf.continuousOn.sub hf₀.continuousOn) hδ0 one_pos
  let a : (Fin (N + 1) → ℝ) → Fin (e + 1) → ℝ := fun x => f₀ x + meshMap m D x
  let b : (Fin (N + 1) → ℝ) → ℝ := fun x =>
    max 0 (min (f₀ x (Fin.last e)) δ - a x (Fin.last e))
  let f' : (Fin (N + 1) → ℝ) → Fin (e + 1) → ℝ := fun x => a x + lift 0 (b x)
  have ha : ∀ x ∈ K.space, ‖a x - f x‖ < δ := fun x hx => by
    have := hclose x hx
    rwa [show a x - f x = meshMap m D x - D x by simp only [a, D]; abel]
  have hnn : ∀ x ∈ K.space, 0 ≤ f x (Fin.last e) := fun x hx => by
    rcases le_or_gt #(supp x) s with h | h
    · exact (hf.height_eq_zero x hx h).ge
    · exact (hf.height_pos x hx h).le
  have hb0 : ∀ x, 0 ≤ b x := fun x => le_max_left _ _
  have hb : ∀ x ∈ K.space, b x ≤ 2 * δ := fun x hx => by
    have h1 := (abs_lt.1 ((norm_le_pi_norm _ (Fin.last e)).trans_lt (ha x hx))).1
    rw [Pi.sub_apply] at h1
    refine max_le (by positivity) ?_
    linarith [hnn x hx, min_le_right (f₀ x (Fin.last e)) δ]
  -- `f'` is close to `f`
  have hdist : ∀ x ∈ K.space, dist (f' x) (f x) < 3 * δ := fun x hx => by
    have h2 : ‖(lift 0 (b x) : Fin (e + 1) → ℝ)‖ ≤ 2 * δ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
      refine Fin.lastCases ?_ (fun k => ?_) k
      · rw [lift_last, Real.norm_of_nonneg (hb0 x)]
        exact hb x hx
      · rw [lift_castSucc, Pi.zero_apply, norm_zero]
        positivity
    rw [dist_eq_norm, show f' x - f x = (a x - f x) + lift 0 (b x) by simp only [f']; abel]
    linarith [norm_add_le (a x - f x) (lift 0 (b x)), ha x hx]
  -- `f' = f₀` on `L`
  have hfL : ∀ x ∈ K.space, #(supp x) ≤ s → f' x = f₀ x := fun x hx h => by
    have h1 : meshMap m D x = 0 := by
      rw [meshMap_eq_sum]
      refine sum_eq_zero fun b hb => ?_
      have h2 := PLApprox.pt_mem_face_of_carrierL hm (mem_face_supp (hKS hx)) hb
      have h3 : D (PLApprox.pt m b) = 0 := sub_eq_zero.2
        (hL (mem_space_skelCard.2 ⟨h2.1, (card_le_card h2.2).trans h⟩))
      rw [h3, smul_zero]
    have h2 : a x = f₀ x := by simp only [a, h1, add_zero]
    have h3 : b x = 0 := by
      simp only [b, h2, hf₀.height_eq_zero x hx h, min_eq_left hδ0.le, sub_zero, max_self]
    have h4 : (lift 0 0 : Fin (e + 1) → ℝ) = 0 := (liftLin e).map_zero
    simp only [f', h2, h3, h4, add_zero]
  have hfL' : Set.EqOn f' f₀ (skelCard N s).space := fun x hx => by
    have h := mem_space_skelCard.1 hx
    exact hfL x (mem_space_skelCard.2 ⟨h.1, h.2.trans (Nat.le_succ s)⟩) h.2
  -- `f'` is piecewise linear
  have hPL₀ := (Cx.isPLOn_iff K _).1 hPL
  have haPL : TauCeti.IsPLOn a K.space := MW.LinearFrame.Cap.isPLOn_add hPL₀
    ((Cx.isPLOn_iff K _).1 (PLApprox.isPLOn_interp hm K _))
  have hlast : ∀ {g : (Fin (N + 1) → ℝ) → Fin (e + 1) → ℝ}, TauCeti.IsPLOn g K.space →
      TauCeti.IsPLOn (fun x => g x (Fin.last e)) K.space := fun hg =>
    (MW.LinearFrame.Cap.isPLOn_linearMap
      (LinearMap.proj (Fin.last e) : (Fin (e + 1) → ℝ) →ₗ[ℝ] ℝ) Set.univ).comp hg
      fun _ _ => Set.mem_univ _
  have hbPL : TauCeti.IsPLOn b K.space := by
    refine isPLOn_max (MW.LinearFrame.Cap.isPLOn_const 0 _) ?_
    exact (isPLOn_add (isPLOn_min (hlast hPL₀) (MW.LinearFrame.Cap.isPLOn_const δ _))
      (isPLOn_neg (hlast haPL))).congr fun x _ => sub_eq_add_neg _ _
  have hf'PL : TauCeti.IsPLOn f' K.space := MW.LinearFrame.Cap.isPLOn_add haPL
    (((MW.LinearFrame.Cap.isPLOn_linearMap (liftLin e ∘ₗ LinearMap.inr ℝ _ ℝ) Set.univ).comp
      hbPL fun _ _ => Set.mem_univ _).congr fun x _ => rfl)
  refine ⟨f', (Cx.isPLOn_iff K _).2 hf'PL, ⟨hf'PL.continuousOn, fun x hx h => ?_,
    fun x hx h => ?_, fun τ hτ hd => ?_⟩, hfL', fun A hA h0 => ?_⟩
  · rw [hfL x hx h, hf₀.height_eq_zero x hx h]
  · have h1 : 0 < min (f₀ x (Fin.last e)) δ := lt_min (hf₀.height_pos x hx h) hδ0
    have h2 : min (f₀ x (Fin.last e)) δ - a x (Fin.last e) ≤ b x := le_max_right _ _
    simp only [f', Pi.add_apply, lift_last]
    linarith
  · rw [← hf₀.interPts_eq_empty τ hτ hd]
    have hτf : ∀ i, ∀ p ∈ TopComb.face (τ i), f' p = f₀ p := fun i p hp =>
      hfL' (mem_space_skelCard.2 ⟨hp.1, (card_le_card hp.2).trans (hτ i)⟩)
    ext x
    refine and_congr_right fun hx => forall₂_congr fun i j => ?_
    rw [hτf i _ (hx i), hτf j _ (hx j)]
  · rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨hx, hxf⟩
    obtain ⟨i, j, hij⟩ := hmar ⟨A, hA, h0⟩ x hx
    have hAK : ∀ i, x i ∈ K.space := fun i =>
      face_subset_space (mem_faces_skelCard.2 ⟨card_pos.1 (by rw [hA.1 i]; omega), (hA.1 i).le⟩)
        (hx i)
    have h1 := hdist _ (hAK i)
    have h2 := hdist _ (hAK j)
    rw [hxf i j, dist_comm] at h1
    have h3 := dist_triangle (f (x i)) (f' (x j)) (f (x j))
    have h4 : 6 * δ = c := by rw [hδ]; ring
    linarith

end TopComb.TolerantTverberg.Dimension
