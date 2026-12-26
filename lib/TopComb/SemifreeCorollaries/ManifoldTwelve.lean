module

public import TopComb.SemifreeCorollaries.FibreWedge
public import TopComb.SemifreeCorollaries.FilledManifolds
public import TopComb.SemifreeCorollaries.FixedSpheres
public import TopComb.SemifreeCorollaries.SphereActions
public import TopComb.SemifreeCorollaries.TrivialActions

@[expose] public section

/-!
# A smoothable manifold of dimension twelve without smooth circle actions

* `TopComb.SemifreeCorollaries.exists_orthogonal_family`: if the boundary of a fibre of the family
  and its fixed point set are diffeomorphic to standard spheres, then the circle action on the
  boundary is topologically equivalent to an orthogonal action;
* `TopComb.SemifreeCorollaries.exists_manifold_without_smooth_actions`: the manifold of Bredon,
  *Introduction to Compact Transformation Groups*, Corollary VI.9.6 (p. 352), under the hypotheses
  `HasStandardIndexMultiple 3` and `HasStandardIndexMultiple 2`.
-/

noncomputable section

open Metric Set Module TauCeti Manifold MulAction TopologicalSpace ContinuousMap
open TopComb.FramedManifolds TopComb.BrieskornFibres TopComb.SemifreeSpheres

open scoped ContDiff Manifold

namespace TopComb.SemifreeCorollaries

variable {k r j d d' : ℕ} [hj : NeZero j]

/-- **The circle actions of the family are topologically orthogonal.** Let `n = k + r` with `r ≥ 1`
and `k ≥ 1`, and let the boundary `∂V` of dimension `d = 4n - 1` of the fibre and its fixed point
set of dimension `d'` be diffeomorphic to standard spheres. Then an equivariant homeomorphism
carries `∂V` onto the unit sphere of `ℝᵈ⁺¹` with an orthogonal action. -/
theorem exists_orthogonal_family
    [hd : Fact (2 * Fintype.card (Fin (2 * k + 1) ⊕ Fin r × Fin 2) = d + 3)]
    [hd' : Fact (2 * Fintype.card (Fin (2 * k + 1) ⊕ Fin 0 × Fin 2) = d' + 3)]
    (h7 : 7 ≤ d) (hr : 0 < r)
    (Ψ : CircleBoundary (familyExp k j) r ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯
      sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (Ψ' : CircleBoundary (familyExp k j) 0 ≃ₘ^∞⟮𝓡 d', 𝓡 d'⟯
      sphere (0 : EuclideanSpace ℝ (Fin (d' + 1))) 1) :
    ∃ (q p : ℕ) (e : StandardRep q p ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
      (F : CircleBoundary (familyExp k j) r ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1),
      ∀ (g : Circle) x, (F (g • x) : EuclideanSpace ℝ (Fin (d + 1))) = e (g • e.symm (F x)) := by
  have : NeZero d := ⟨by omega⟩
  have h1 : range (CircleBoundary.fixedIncl (a := familyExp k j) r ∘ Ψ'.symm) =
      fixedPoints Circle (CircleBoundary (familyExp k j) r) :=
    (Ψ'.symm.surjective.range_comp _).trans CircleBoundary.range_fixedIncl
  obtain ⟨d₀, d₁, h⟩ := exists_isTwistedSphere_of_sphere (J := 𝓡 d)
    (isSmoothEmbedding_comp_diffeomorph Ψ'.symm CircleBoundary.isSmoothEmbedding_fixedIncl) h1
  have h2 (x : CircleBoundary (familyExp k j) r) :
      (∀ g : Circle, g • x = x) ∨ ∀ g : Circle, g • x = x → g = 1 := by
    by_cases hx : x ∈ fixedPoints Circle (CircleBoundary (familyExp k j) r)
    · exact .inl hx
    · exact .inr fun g hg => (CircleBoundary.eq_one_or_mem_fixedPoints hg).resolve_right hx
  obtain ⟨q, e, F, -, -, hF, -⟩ := h.exists_homeomorph_orthogonal h7
    ⟨Ψ.toHomeomorph.toHomotopyEquiv⟩ h2 (CircleBoundary.exists_smul_ne (fun i => NeZero.ne _) hr)
  exact ⟨q, _, e, F, hF⟩

/-- **A manifold of dimension twelve without smooth circle actions** (Bredon, *Introduction to
Compact Transformation Groups*, Corollary VI.9.6 (p. 352)). If the numbers `3` and `2` satisfy
`HasStandardIndexMultiple`, then there are a closed connected topological manifold `M` of dimension
twelve and an effective, locally smooth and semifree circle action on `M` such that `M` has a smooth
structure, and such that, for every smooth structure on `M`, every smooth circle action on `M` is
trivial. -/
theorem exists_manifold_without_smooth_actions (h₃ : HasStandardIndexMultiple 3)
    (h₂ : HasStandardIndexMultiple 2) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : MulAction Circle M),
      T2Space M ∧ CompactSpace M ∧ ConnectedSpace M ∧
      (∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin 12)) M, IsManifold (𝓡 12) ∞ M) ∧
      ContinuousSMul Circle M ∧ FaithfulSMul Circle M ∧ IsLocallySmooth Circle M ∧
      (∀ (c : Circle) (y : M), c • y = y → c = 1 ∨ y ∈ fixedPoints Circle M) ∧
      ∀ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 12)) M) (A : MulAction Circle M),
        IsManifold (𝓡 12) ∞ M → ContMDiffSMul (𝓡 1) (𝓡 12) ∞ Circle M →
          ∀ (c : Circle) (y : M), A.smul c y = y := by
  have hd := fact_family (k := 2) (r := 1) (d := 11) rfl
  have hd' := fact_family (k := 2) (r := 0) (d := 7) rfl
  obtain ⟨s, hs, H⟩ := nonempty_diffeomorph_sphere_family (k := 2) (r := 1) (d := 11) h₃ one_le_two
    rfl (by norm_num)
  obtain ⟨s', hs', H'⟩ := nonempty_diffeomorph_sphere_family (k := 2) (r := 0) (d := 7) h₂
    one_le_two rfl le_rfl
  have hj : NeZero (s * s') := ⟨(Nat.mul_pos hs hs').ne'⟩
  obtain ⟨Ψ⟩ := H (s * s') (dvd_mul_right _ _)
  obtain ⟨Ψ'⟩ := H' (s * s') (dvd_mul_left _ _)
  obtain ⟨o, w, hw, hi⟩ := exists_isCircleFilling_family (k := 2) (j := s * s') (r := 1) (d := 11)
    (n := 3) one_le_two rfl
  have hne : Nonempty (CircleBoundary (familyExp 2 (s * s')) 1) :=
    (CircleBoundary.exists_smul_ne (fun i => NeZero.ne _) one_pos).elim fun _ ⟨x, _⟩ => ⟨x⟩
  obtain ⟨u, v, huv, -, -, h2⟩ := exists_familyExp 2 (s * s') one_le_two hj.ne
  have hne' : Nonempty (Brieskorn (pairExp 1 (familyExp 2 (s * s')))) := hne
  obtain ⟨J, ⟨e⟩⟩ := exists_fibre_homotopyEquiv_sphereWedge (n := 11)
    (a := pairExp 1 (familyExp 2 (s * s'))) (m := 5) (by norm_num) rfl
    (u := .inl u) (v := .inl v) (fun h => huv (Sum.inl_injective h)) fun i hu hv => by
      rcases i with i | i
      · exact h2 i (fun h => hu (h ▸ rfl)) fun h => hv (h ▸ rfl)
      · rfl
  have : PathConnectedSpace (CircleFibre (familyExp 2 (s * s')) 1) :=
    isNConnected_zero_iff_pathConnectedSpace.1
      ((isNConnected_family (k := 2) (j := s * s') (r := 1) one_le_two).mono (Nat.zero_le _))
  obtain ⟨M, _, C, _, y₀, μ, hT, hK, hN, hM, hS, ⟨e'⟩, hμ, hsemi, hmove, hloc⟩ :=
    exists_manifold_of_filling (n := 3) (by norm_num) rfl hw Ψ
  have hsemi' := hsemi fun _ _ => CircleFibre.eq_one_or_mem_fixedPoints
  obtain ⟨c, y, hy⟩ := hmove (CircleBoundary.exists_smul_ne (fun i => NeZero.ne _) one_pos)
  refine ⟨M, _, _, hT, hK, hN, ⟨C, hM⟩, hS, ⟨fun {c₁ c₂} h => ?_⟩,
    hloc (exists_orthogonal_family (by norm_num) one_pos Ψ Ψ'), hsemi', fun _ A hM' hA c y => ?_⟩
  · have h1 : (c₂⁻¹ * c₁) • y = y := by rw [mul_smul, h y, inv_smul_smul]
    refine (inv_mul_eq_one.1 ((hsemi' _ y h1).resolve_right fun h2 => hy (h2 c))).symm
  · refine smul_eq_of_homotopyEquiv y₀ (e'.trans e) (hm := rfl) (μ := μ) (fun h => ?_) c y
    have h1 : (0 : ℤ) = 8 * (s * s' : ℕ) := h.symm.trans (hμ.trans hi)
    have := hj.ne
    omega

end TopComb.SemifreeCorollaries
