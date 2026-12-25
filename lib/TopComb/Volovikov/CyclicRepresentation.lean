module

public import TopComb.GCW.FreeExtension
public import TopComb.Homotopy.Sphere
public import TopComb.LensSpace.WeightSphere
public import TopComb.Volovikov.GroupJoinMaps
public import TopComb.Volovikov.JoinRepresentation

/-!
# Complex representations of cyclic groups with the Borsuk–Ulam property

Let `ℤ/q` act on `ℂⁿ`, `n ≥ 1`, by `a • (zᵢ) = (ω^{ℓᵢ a} zᵢ)`, `ω = exp(2πi/q)`. Every complex
representation of `ℤ/q` of dimension `n` has this form.

* `hasBorsukUlamProperty_rep_iff`: Theorem 2 of K. S. Sarkaria, *Tverberg partitions and Borsuk–Ulam
  theorems*, Pacific J. Math. 196 (2000), 231–241: every continuous `ℤ/q`-map from the join of `2n +
  1` copies of `ℤ/q` to this representation has a zero if and only if `q` does not divide `ℓ₁ ⋯ ℓₙ`.

The paper computes the Euler class of the representation. The proof here uses the degree of maps
from the free sphere `S(1, …, 1)` to the unit sphere of the representation
(`WeightSphere.degree_eq_prod`, `WeightSphere.exists_degree_eq`). A map without zeros from a `(2n -
1)`-connected space gives such a map of degree `0`, and a map of degree `0` extends to the join.
-/

@[expose] public section

noncomputable section

open Finset Module Metric TauCeti

namespace TopComb

namespace WeightSphere

variable {m k : ℕ} [NeZero m] {ℓ : Fin (k + 1) → ZMod m}

local notation "Γ" => Multiplicative (ZMod m)

local notation "S₁" => LensSphere m (1 : Fin (k + 1) → (ZMod m)ˣ)

theorem finrank_eq (k : ℕ) : finrank ℝ (EuclideanSpace ℂ (Fin (k + 1))) = 2 * k + 1 + 1 := by
  rw [finrank_real_euclideanSpace_complex]; ring

/-- A `ℤ/m`-map without zeros from a `2k + 1`-connected space to the representation with weights
`ℓ₀, …, ℓ_k` exists only if `ℓ₀ ⋯ ℓ_k = 0`. -/
theorem prod_eq_zero_of_map {X : Type} [TopologicalSpace X] [MulAction Γ X]
    [ContinuousConstSMul Γ X]
    (hX : TopologicalSpace.IsNConnected (2 * k + 1) X) {Φ : X → EuclideanSpace ℂ (Fin (k + 1))}
    (hΦ : Continuous Φ) (hΦe : ∀ (g : Γ) (x : X), Φ (g • x) = rep ℓ g (Φ x)) (h0 : ∀ x, Φ x ≠ 0) :
    ∏ i, ℓ i = 0 := by
  have hX' := (TopologicalSpace.isNConnected_iff).1 hX
  have := hX'.1
  have : ContinuousSMul Γ X := ⟨continuous_prod_of_discrete_left.2 fun a => continuous_const_smul a⟩
  obtain ⟨g, hgc, hge, -⟩ :=
    (LensSphere.gcwComplex (1 : Fin (k + 1) → (ZMod m)ˣ)).exists_extend_of_free
    (Y := X) (fun x _ _ => LensSphere.stabilizer_eq_bot x) (m := 2 * k + 1)
    LensSphere.gcwComplex_skeletonLT_eq_univ (fun i hi y => hX'.2 i (by omega) y)
    (fun _ => Classical.arbitrary X) (continuousOn_empty _) (fun _ a ha => ha.elim)
  rw [continuousOn_univ] at hgc
  let F₀ : S₁ → WeightSphere m ℓ := fun x =>
    ofCoord (‖Φ (g x)‖⁻¹ • Φ (g x)) (norm_smul_inv_norm (𝕜 := ℝ) (h0 _))
  have hF₀ : Continuous F₀ := by
    refine (toSphere ℓ).isInducing.continuous_iff.2 (continuous_induced_rng.2 ?_)
    exact ((hΦ.comp hgc).norm.inv₀ fun x => norm_ne_zero_iff.2 (h0 _)).smul (hΦ.comp hgc)
  let F : GMap Γ S₁ (WeightSphere m ℓ) := ⟨⟨F₀, hF₀⟩, fun a x => ext_coord fun i => by
    change (‖Φ (g (a • x))‖⁻¹ • Φ (g (a • x))) i = rep ℓ a (‖Φ (g x)‖⁻¹ • Φ (g x)) i
    rw [hge a x (Set.mem_univ _), hΦe, norm_rep, map_smul]⟩
  have hnull : ContinuousMap.Nullhomotopic (⟨F₀, hF₀⟩ : C(S₁, WeightSphere m ℓ)) := by
    have : NeZero (2 * k + 1) := ⟨by omega⟩
    have h1 : ContinuousMap.Nullhomotopic (⟨g, hgc⟩ : C(S₁, X)) :=
      nullhomotopic_of_subsingleton_homotopyGroup (E := EuclideanSpace ℂ (Fin (k + 1)))
        (n := 2 * k + 1) (finrank_eq k) ⟨g, hgc⟩ fun y => hX'.2 _ le_rfl y
    let R : C(X, WeightSphere m ℓ) := ⟨fun x =>
      ofCoord (‖Φ x‖⁻¹ • Φ x) (norm_smul_inv_norm (𝕜 := ℝ) (h0 _)), by
        refine (toSphere ℓ).isInducing.continuous_iff.2 (continuous_induced_rng.2 ?_)
        exact (hΦ.norm.inv₀ fun x => norm_ne_zero_iff.2 (h0 _)).smul hΦ⟩
    exact h1.comp_right R
  have hdeg : degree F.1 = 0 :=
    (ContinuousMap.nullhomotopic_iff_sphereDegree_eq_zero
      (E := EuclideanSpace ℂ (Fin (k + 1))) (by rw [finrank_eq]; omega)).1 hnull
  rw [← degree_eq_prod F, hdeg, Int.cast_zero]

/-- If `ℓ₀ ⋯ ℓ_k = 0`, there is a `ℤ/m`-map without zeros from the join of `2k + 3` copies of `ℤ/m`
to the representation with weights `ℓ₀, …, ℓ_k`. -/
theorem exists_map_of_prod_eq_zero (h : ∏ i, ℓ i = 0) :
    ∃ f : (Γ → Fin (2 * k + 3) → ℝ) → EuclideanSpace ℂ (Fin (k + 1)),
      ContinuousOn f (groupDeletedJoin Γ (Fin (2 * k + 3))) ∧
      (∀ x ∈ groupDeletedJoin Γ (Fin (2 * k + 3)), f x ≠ 0) ∧
      ∀ g, ∀ x ∈ groupDeletedJoin Γ (Fin (2 * k + 3)), f (partShift g x) = rep ℓ g (f x) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Fin.prod_univ_one] at h
    refine ⟨fun _ => EuclideanSpace.single 0 1, continuousOn_const, fun _ _ h1 => ?_,
      fun g _ _ => ?_⟩
    · simpa using congrArg (fun v : EuclideanSpace ℂ (Fin (0 + 1)) => v 0) h1
    · ext i
      obtain rfl : i = 0 := by omega
      simp [h]
  · let P := powGMap ℓ (fun i => ((ℓ i).val : ℤ)) fun i => by simp
    obtain ⟨F, hF⟩ := exists_degree_eq hk P (d := 0) (by
      rw [← ZMod.intCast_eq_intCast_iff, degree_eq_prod P, h, Int.cast_zero])
    obtain ⟨c, ⟨H⟩⟩ := (ContinuousMap.nullhomotopic_iff_sphereDegree_eq_zero
      (E := EuclideanSpace ℂ (Fin (k + 1))) (by rw [finrank_eq]; omega)).2 hF
    let H' : C(unitInterval × S₁, WeightSphere m ℓ) := H.toContinuousMap
    have hH0 : ∀ x, H' (0, x) = F.1 x := H.apply_zero
    have hH1 : ∀ x, H' (1, x) = c := H.apply_one
    have hconn : TopologicalSpace.IsConnBelow (2 * k + 1) S₁ :=
      isConnBelow_sphere_of_finrank (V := EuclideanSpace ℂ (Fin (k + 1)))
        (by rw [finrank_eq]; omega)
    obtain ⟨u, huc, hue⟩ := exists_map_groupDeletedJoin (G := Γ) hconn
    have hne : ∀ y : WeightSphere m ℓ, y.coord ≠ 0 := fun y hy => by
      have h1 := y.norm_coord
      rw [hy, norm_zero] at h1
      exact zero_ne_one h1
    refine exists_extension_groupDeletedJoin (rep ℓ)
      (fun p => (H' (Set.projIcc 0 1 zero_le_one p.1, u p.2)).coord) ?_ (fun g x hx => ?_)
      (c := coord (ℓ := ℓ) c) (fun x _ => ?_) (fun p _ => hne _) (hne _)
    · refine (continuous_coord.comp H'.continuous).comp_continuousOn ?_
      exact (continuous_projIcc.comp continuous_fst).continuousOn.prodMk
        (huc.comp continuousOn_snd fun p hp => hp.2)
    · simp only [Set.projIcc_left]
      rw [hue g x hx]
      refine (congrArg coord (hH0 _)).trans ?_
      rw [F.2 g (u x)]
      exact congrArg (fun y => rep ℓ g (coord y)) (hH0 (u x)).symm
    · simp only [Set.projIcc_right]
      exact congrArg coord (hH1 _)

/-- **Theorem 2** of K. S. Sarkaria, *Tverberg partitions and Borsuk–Ulam theorems*, Pacific J.
Math. 196 (2000): the representation of `ℤ/m` on `ℂⁿ`, `n ≥ 1`, with weights `ℓ₁, …, ℓₙ` has the
Borsuk–Ulam property if and only if `m` does not divide `ℓ₁ ⋯ ℓₙ`. -/
theorem hasBorsukUlamProperty_rep_iff (l : Fin (k + 1) → ℕ) :
    HasBorsukUlamProperty (rep (m := m) fun i => (l i : ZMod m)) ↔ ¬ m ∣ ∏ i, l i := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_prod]
  constructor
  · intro H h
    obtain ⟨f, hf, h0, hfe⟩ := exists_map_of_prod_eq_zero h
    unfold HasBorsukUlamProperty at H
    rw [finrank_eq] at H
    obtain ⟨x, hx, hx0⟩ := H f hf hfe
    exact h0 x hx hx0
  · intro h
    refine hasBorsukUlamProperty_of_connected _ fun _ X _ _ _ hX Φ hΦ hΦe => ?_
    by_contra! h0
    exact h (prod_eq_zero_of_map (by rwa [finrank_eq, Nat.add_sub_cancel] at hX) hΦ hΦe h0)

end WeightSphere

end TopComb
