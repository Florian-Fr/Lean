module

public import PaperLib.Analysis.BrouwerDegree.Basic
import TopComb.Index.EquivHopf.ManifoldLocalDegree
import TopComb.LeraySchauder.SubspaceReduction
import TopComb.Obstruction.DegreeCalculus
import Mathlib.RingTheory.IntegralDomain

/-!
# Brouwer degree of an equivariant map with free zeros on an open set

Let a finite group `Γ` act on a finite-dimensional Euclidean space `F` in two ways by linear
isometries, `τ` on the source and `ρ` on the target. Let `U` be a bounded open set invariant under
`τ`, and let `Θ` be an equivariant map without zeros on the frontier of `U`. If every zero of `Θ`
in `U` has trivial stabilizer, the order of `Γ` divides the Brouwer degree of `Θ` on `U`
(`TopComb.LeraySchauder.card_dvd_brouwerDegree_of_free_zeros`). The set `U` need not be connected,
and the two orientation characters need not agree.

A regular equivariant perturbation has finitely many zeros in `U`, still with trivial stabilizers.
The local degrees along an orbit differ by a character with values `±1`, and the sum of such a
character over the group is `|Γ|` or `0`.
-/

@[expose] public section

noncomputable section

open Set Metric Module TauCeti
open scoped Topology ContDiff Manifold

namespace TopComb.LeraySchauder

section Counting

/-- Let `Γ` act freely on a finite set, and let the values of `d` along an orbit differ by a
character of `Γ`. The order of `Γ` divides the sum of `d`. -/
theorem card_dvd_sum_of_character {Γ X : Type*} [Group Γ] [Fintype Γ] (τ : Γ →* Equiv.Perm X)
    (χ : Γ →* ℤ) (d : X → ℤ) (Z : Finset X) (hZ : ∀ g, ∀ x ∈ Z, τ g x ∈ Z)
    (hfree : ∀ x ∈ Z, ∀ g, τ g x = x → g = 1) (hd : ∀ g, ∀ x ∈ Z, d (τ g x) = χ g * d x) :
    (Fintype.card Γ : ℤ) ∣ ∑ x ∈ Z, d x := by
  classical
  induction Z using Finset.strongInduction with
  | H Z ih =>
    rcases Z.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · let O : Finset X := Finset.univ.image fun g => τ g x
      have hO : O ⊆ Z := fun y hy => by
        obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hy
        exact hZ g x hx
      have hOi (g : Γ) (y : X) (hy : τ g y ∈ O) : y ∈ O := by
        obtain ⟨h, -, hh⟩ := Finset.mem_image.1 hy
        refine Finset.mem_image.2 ⟨g⁻¹ * h, Finset.mem_univ _, ?_⟩
        rw [map_mul, Equiv.Perm.mul_apply, hh, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel,
          map_one, Equiv.Perm.one_apply]
      rw [← Finset.sum_sdiff hO]
      refine dvd_add (ih (Z \ O) (Finset.sdiff_ssubset hO ⟨x, Finset.mem_image.2
        ⟨1, Finset.mem_univ _, by simp⟩⟩) (fun g y hy => ?_) (fun y hy => hfree y ?_)
        fun g y hy => hd g y ?_) ?_
      · rw [Finset.mem_sdiff] at hy ⊢
        exact ⟨hZ g y hy.1, fun h => hy.2 (hOi g y h)⟩
      · exact (Finset.mem_sdiff.1 hy).1
      · exact (Finset.mem_sdiff.1 hy).1
      · have hinj : Function.Injective fun g => τ g x := fun g h hgh => by
          have h1 : τ (h⁻¹ * g) x = x := by
            rw [map_mul, Equiv.Perm.mul_apply, show τ g x = τ h x from hgh,
              ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]
          exact (inv_mul_eq_one.1 (hfree x hx _ h1)).symm
        rw [Finset.sum_image fun g _ h _ hgh => hinj hgh, Finset.sum_congr rfl fun g _ => hd g x hx,
          ← Finset.sum_mul, sum_hom_units]
        split_ifs <;> simp

end Counting

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The Brouwer degree of a map with finitely many zeros is the sum of the degrees on disjoint
balls around the zeros. -/
theorem brouwerDegree_eq_sum_balls {H : F → F} {r : ℝ} (hr : 0 < r) (Z : Finset F) (U : Set F)
    (hU : IsOpen U) (hH : ContinuousOn H U) (hZ : ∀ x ∈ U, H x = 0 → x ∈ Z)
    (hZ0 : ∀ z ∈ Z, H z = 0) (hball : ∀ z ∈ Z, ball z r ⊆ U)
    (hsep : ∀ z ∈ Z, ∀ w ∈ Z, z ≠ w → 2 * r < dist z w) :
    brouwerDegree H U 0 = ∑ z ∈ Z, brouwerDegree H (ball z r) 0 := by
  classical
  induction Z using Finset.induction_on generalizing U with
  | empty =>
    rw [Finset.sum_empty]
    exact brouwerDegree_eq_zero_of_forall_ne fun x hx h => by simpa using hZ x hx h
  | insert z Z hz ih =>
    have hzU : ball z r ⊆ U := hball z (Finset.mem_insert_self _ _)
    have hfin : {x ∈ U | H x = 0} = ((insert z Z : Finset F) : Set F) := by
      ext x
      refine ⟨fun h => hZ x h.1 h.2, fun h => ⟨hball x h (mem_ball_self hr), hZ0 x h⟩⟩
    have hK : IsCompact {x ∈ U | H x = 0} := hfin ▸ (Finset.finite_toSet _).isCompact
    have hfar (w : F) (hw : w ∈ Z) : 2 * r < dist w z :=
      hsep w (Finset.mem_insert_of_mem hw) z (Finset.mem_insert_self _ _)
        fun h => hz (h ▸ hw)
    rw [Finset.sum_insert hz, TopComb.brouwerDegree_eq_add (Ω₁ := ball z r)
      (Ω₂ := U \ closedBall z r) hU isOpen_ball (hU.sdiff isClosed_closedBall) hzU sdiff_subset hH
      hK ?_ fun x hx hx' => absurd (ball_subset_closedBall hx) hx'.2]
    · congr 1
      refine ih _ (hU.sdiff isClosed_closedBall) (hH.mono sdiff_subset) (fun x hx h => ?_)
        (fun w hw => hZ0 w (Finset.mem_insert_of_mem hw)) (fun w hw x hx => ?_)
        fun w hw v hv => hsep w (Finset.mem_insert_of_mem hw) v (Finset.mem_insert_of_mem hv)
      · rcases Finset.mem_insert.1 (hZ x hx.1 h) with rfl | h1
        · exact absurd (mem_closedBall_self hr.le) hx.2
        · exact h1
      · refine ⟨hball w (Finset.mem_insert_of_mem hw) hx, fun h => ?_⟩
        have h1 := hfar w hw
        have h2 := dist_triangle w x z
        rw [mem_ball, dist_comm] at hx
        rw [mem_closedBall] at h
        linarith
    · intro x hx h
      rcases Finset.mem_insert.1 (hZ x hx h) with rfl | h1
      · exact Or.inl (mem_ball_self hr)
      · refine Or.inr ⟨hx, fun h2 => ?_⟩
        have := hfar x h1
        rw [mem_closedBall] at h2
        linarith

/-- The character `g ↦ sign (det (ρ g)) · sign (det (τ g))` of two linear representations. -/
def orientationCharacter {Γ : Type*} [Group Γ] (τ ρ : Γ →* (F ≃ₗᵢ[ℝ] F)) : Γ →* ℤ where
  toFun g := SignType.sign ((ρ g).toContinuousLinearEquiv : F →L[ℝ] F).det *
    SignType.sign ((τ g).toContinuousLinearEquiv : F →L[ℝ] F).det
  map_one' := by
    have h : (((1 : F ≃ₗᵢ[ℝ] F).toContinuousLinearEquiv : F ≃L[ℝ] F) : F →L[ℝ] F) =
        ContinuousLinearMap.id ℝ F := rfl
    rw [map_one, map_one, h]
    simp [ContinuousLinearMap.det]
  map_mul' g h := by
    have key (σ : Γ →* (F ≃ₗᵢ[ℝ] F)) : ((σ (g * h)).toContinuousLinearEquiv : F →L[ℝ] F).det =
        ((σ g).toContinuousLinearEquiv : F →L[ℝ] F).det *
          ((σ h).toContinuousLinearEquiv : F →L[ℝ] F).det := by
      rw [← TopComb.det_comp_clm, map_mul]
      rfl
    rw [key, key, sign_mul, sign_mul]
    push_cast
    ring

section Free

variable {Γ : Type*} [Group Γ] [Fintype Γ] (τ ρ : Γ →* (F ≃ₗᵢ[ℝ] F))

/-- If an equivariant map has finitely many zeros in an invariant open set, all with trivial
stabilizer, the group order divides its degree. -/
theorem card_dvd_brouwerDegree_of_finite_zeros {U : Set F} (hU : IsOpen U)
    (hUi : ∀ g, ∀ x ∈ U, τ g x ∈ U) {H : F → F} (hH : ContinuousOn H U)
    (he : ∀ g, ∀ x ∈ U, H (τ g x) = ρ g (H x)) (hfin : {x ∈ U | H x = 0}.Finite)
    (hfree : ∀ x ∈ U, H x = 0 → ∀ g, τ g x = x → g = 1) :
    (Fintype.card Γ : ℤ) ∣ brouwerDegree H U 0 := by
  classical
  let Z := hfin.toFinset
  have hZ (x : F) : x ∈ Z ↔ x ∈ U ∧ H x = 0 := by simp [Z]
  -- A common radius for disjoint balls inside `U`.
  obtain ⟨r, hr, hball, hsep⟩ : ∃ r > 0, (∀ z ∈ Z, ball z r ⊆ U) ∧
      ∀ z ∈ Z, ∀ w ∈ Z, z ≠ w → 2 * r < dist z w := by
    have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z ∈ Z, ball z r ⊆ U := by
      rw [Filter.eventually_all_finset]
      intro z hz
      obtain ⟨s, hs, h⟩ := Metric.isOpen_iff.1 hU z ((hZ z).1 hz).1
      filter_upwards [Ioo_mem_nhdsGT hs] with r hr'
      exact (ball_subset_ball hr'.2.le).trans h
    have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z ∈ Z, ∀ w ∈ Z, z ≠ w → 2 * r < dist z w := by
      rw [Filter.eventually_all_finset]
      intro z _
      rw [Filter.eventually_all_finset]
      intro w _
      by_cases h : z = w
      · exact Filter.Eventually.of_forall fun _ h' => absurd h h'
      · filter_upwards [Ioo_mem_nhdsGT (half_pos (dist_pos.2 h))] with r hr' _
        linarith [hr'.2]
    obtain ⟨r, ⟨h3, h4⟩, h5⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
    exact ⟨r, h5, h3, h4⟩
  rw [brouwerDegree_eq_sum_balls hr Z U hU hH (fun x hx h => (hZ x).2 ⟨hx, h⟩)
    (fun z hz => ((hZ z).1 hz).2) hball hsep]
  let τ' : Γ →* Equiv.Perm F :=
    { toFun := fun g => (τ g).toEquiv
      map_one' := by rw [map_one]; rfl
      map_mul' := fun g h => by rw [map_mul]; rfl }
  refine card_dvd_sum_of_character τ' (orientationCharacter τ ρ) _ Z (fun g x hx => ?_)
    (fun x hx => hfree x ((hZ x).1 hx).1 ((hZ x).1 hx).2) fun g x hx => ?_
  · obtain ⟨h1, h2⟩ := (hZ x).1 hx
    exact (hZ _).2 ⟨hUi g x h1, (he g x h1).trans (by rw [h2, map_zero])⟩
  · have h1 : ball (τ g x) r = (τ g).toContinuousLinearEquiv '' ball x r :=
      ((τ g).image_ball x r).symm
    change brouwerDegree H (ball (τ g x) r) 0 = _
    rw [h1, TopComb.brouwerDegree_image_of_equivariant (τ g).toContinuousLinearEquiv
      (ρ g).toContinuousLinearEquiv fun u hu => he g u (hball x hx hu),
      TopComb.sign_det_trans_symm]
    rfl

/-- **Divisibility for free zeros.** Let `Θ` be a continuous equivariant map without zeros on the
frontier of the bounded invariant open set `U`. If every zero in `U` has trivial stabilizer, the
order of the group divides the degree of `Θ` on `U`. -/
theorem card_dvd_brouwerDegree_of_free_zeros {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (τ ρ : Γ →* (F ≃ₗᵢ[ℝ] F)) {U : Set F} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (hUi : ∀ g, ∀ x ∈ U, τ g x ∈ U) (Θ : C(F, F))
    (he : ∀ g x, Θ (τ g x) = ρ g (Θ x)) (h0 : ∀ x ∈ frontier U, Θ x ≠ 0)
    (hfree : ∀ x ∈ U, Θ x = 0 → ∀ g, τ g x = x → g = 1) :
    (Fintype.card Γ : ℤ) ∣ brouwerDegree Θ U 0 := by
  -- The nonfree points and the frontier form a closed set on which `Θ` is bounded below.
  let B : Set F := frontier U ∪ closure U ∩ ⋃ g : {g : Γ // g ≠ 1}, {x | τ g x = x}
  have hB : IsCompact B := by
    have : ProperSpace F := FiniteDimensional.proper ℝ F
    refine isCompact_of_isClosed_isBounded (isClosed_frontier.union (isClosed_closure.inter
      (isClosed_iUnion_of_finite fun g => isClosed_eq (τ g).continuous continuous_id)))
      (hb.closure.subset ?_)
    exact union_subset frontier_subset_closure inter_subset_left
  have hB0 : ∀ x ∈ B, Θ x ≠ 0 := by
    rintro x (hx | ⟨hx, hx'⟩) h
    · exact h0 x hx h
    · obtain ⟨⟨g, hg⟩, hgx⟩ := mem_iUnion.1 hx'
      by_cases hxU : x ∈ U
      · exact hg (hfree x hxU h g hgx)
      · exact h0 x (hU.frontier_eq ▸ ⟨hx, hxU⟩) h
  obtain ⟨m, hm, hle⟩ := exists_pos_forall_le_norm hB Θ.continuous.continuousOn hB0
  let C : Set F := {x ∈ closure U | ‖Θ x‖ ≤ m / 2}
  have hC : IsCompact C := hb.isCompact_closure.inter_right
    (isClosed_le Θ.continuous.norm continuous_const)
  have hCfree : ∀ x ∈ C, ∀ g, τ g x = x → g = 1 := by
    intro x hx g hg
    by_contra h
    have := hle x (Or.inr ⟨hx.1, mem_iUnion.2 ⟨⟨g, h⟩, hg⟩⟩)
    linarith [hx.2]
  let τ' : Γ →* Equiv.Perm F :=
    { toFun := fun g => (τ g).toEquiv
      map_one' := by rw [map_one]; rfl
      map_mul' := fun g h => by rw [map_mul]; rfl }
  let ρ' : Γ →* (F ≃L[ℝ] F) :=
    { toFun := fun g => (ρ g).toContinuousLinearEquiv
      map_one' := by rw [map_one]; rfl
      map_mul' := fun g h => by rw [map_mul]; rfl }
  obtain ⟨H, -, hHe, hHd, hfin⟩ := TopComb.EquivHopf.exists_equivariant_finite_zeros rfl τ'
    (fun g => (τ g).toContinuousLinearEquiv.contDiff.contMDiff) ρ' (fun g v => (ρ g).norm_map v) Θ
    he hC hCfree (half_pos hm)
  have hz (x : F) (hx : x ∈ U) (h : H x = 0) : x ∈ C := by
    refine ⟨subset_closure hx, ?_⟩
    simpa [h] using (hHd x).le
  rw [brouwerDegree_eq_of_norm_sub_lt hU hb Θ.continuous.continuousOn H.continuous.continuousOn
    fun x hx => ?_]
  · exact card_dvd_brouwerDegree_of_finite_zeros τ ρ hU hUi H.continuous.continuousOn
      (fun g x _ => hHe g x) (hfin.subset fun x hx => ⟨hz x hx.1 hx.2, hx.2⟩)
      fun x hx h => hCfree x (hz x hx h)
  · rw [sub_zero]
    linarith [hHd x, hle x (Or.inl hx)]

end Free

end TopComb.LeraySchauder
