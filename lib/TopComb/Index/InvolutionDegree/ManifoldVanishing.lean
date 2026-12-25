module

public import TopComb.Index.InvolutionDegree.Vanishing
public import TopComb.Index.EquivHopf.ManifoldRetraction
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Noncompact

/-!
# Smooth involutions of closed manifolds

For a smooth involution `t` of a closed smooth manifold `M` of dimension `n`, the complex `s C(M)`
of singular chains modulo two, `s = 1 + t`, has no homology in degree `n + 1`
(`TopComb.InvolutionDegree.vanishes_of_contMDiff`). The neighborhood of the fixed set that is
deformed equivariantly into the fixed set comes from an equivariant embedding into a Euclidean space
and the nearest-point projection of a tube: a point `x` with image `v` is moved along the segment
from `v` to the midpoint of `v` and its translate.
-/

@[expose] public section

open CategoryTheory Limits Set TauCeti Metric Module
open scoped Manifold ContDiff

namespace TopComb.InvolutionDegree

noncomputable section

/-- The action of the group `{1, -1}` given by an involution. -/
def involutionHom {X : Type*} (t : X → X) (ht : ∀ x, t (t x) = x) : ℤˣ →* Equiv.Perm X where
  toFun u := if u = 1 then 1 else ⟨t, t, ht, ht⟩
  map_one' := by simp
  map_mul' u v := by
    ext x
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      simp [ht]

theorem involutionHom_neg_one {X : Type*} (t : X → X) (ht : ∀ x, t (t x) = x) (x : X) :
    involutionHom t ht (-1) x = t x := by
  simp [involutionHom]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] {t : C(M, M)} (ht : ∀ x, t (t x) = x)

include ht in
/-- An open invariant neighborhood of the fixed set of a smooth involution that is deformed by
equivariant maps into the fixed set. -/
theorem exists_nhds_fix_van [Nonempty M] (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ t) :
    ∃ U : Set M, IsOpen U ∧ Fix t ⊆ U ∧ MapsTo t U U ∧ ∀ n, Van t U univ n := by
  obtain ⟨N, f, δ, r, he, heq, hr, hinv, hreq⟩ :=
    EquivHopf.exists_equivariant_smooth_embedding_retraction (I := 𝓘(ℝ, E)) (involutionHom t ht)
      (fun u => by
        rcases Int.units_eq_one_or u with rfl | rfl
        · rw [map_one]
          exact contMDiff_id
        · exact hs.congr fun x => involutionHom_neg_one t ht x)
  let V := EquivHopf.OrbitSum ℤˣ (EuclideanSpace ℝ (Fin N))
  let ρ : V ≃L[ℝ] V := EquivHopf.shiftRepresentation ℤˣ (EuclideanSpace ℝ (Fin N)) (-1)
  have hf : Continuous f := he.contMDiff.continuous
  have h1 : ∀ x, f (t x) = ρ (f x) := fun x => by
    rw [← heq, involutionHom_neg_one]
  have h2 : ∀ x, ρ (ρ (f x)) = f x := fun x => by rw [← h1, ← h1, ht]
  have h3 : ∀ z ∈ thickening δ (range f), r (ρ z) = t (r z) := fun z hz => by
    rw [hreq _ z hz, involutionHom_neg_one]
  have hρ : ∀ v, ‖ρ v‖ = ‖v‖ := EquivHopf.norm_shiftRepresentation _
  let U : Set M := {x | ‖ρ (f x) - f x‖ < δ}
  have hU : IsOpen U := isOpen_lt (((ρ.continuous.comp hf).sub hf).norm) continuous_const
  have htU : MapsTo t U U := fun x hx => by
    change ‖ρ (f (t x)) - f (t x)‖ < δ
    rw [h1, ← map_sub, hρ]
    exact hx
  let p : unitInterval × U → V := fun q => f q.2 + ((q.1 : ℝ) / 2) • (ρ (f q.2) - f q.2)
  have hp : Continuous p := by
    have h4 : Continuous fun q : unitInterval × U => f q.2 :=
      hf.comp (continuous_subtype_val.comp continuous_snd)
    exact h4.add (((continuous_subtype_val.comp continuous_fst).div_const 2).smul
      ((ρ.continuous.comp h4).sub h4))
  have hpm : ∀ q, p q ∈ thickening δ (range f) := by
    rintro ⟨s, x⟩
    refine mem_thickening_iff.2 ⟨f x, mem_range_self _, ?_⟩
    rw [dist_eq_norm]
    change ‖f x + ((s : ℝ) / 2) • (ρ (f x) - f x) - f x‖ < δ
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by linarith [s.2.1])]
    have h5 : ‖ρ (f x) - f x‖ < δ := x.2
    nlinarith [norm_nonneg (ρ (f x) - f x), s.2.1, s.2.2]
  have hrp : Continuous (r ∘ p) := hr.smooth.continuousOn.comp_continuous hp hpm
  let g : C(U, M) := ⟨fun x => r (p (1, x)), hrp.comp (by fun_prop)⟩
  let F : (incl U).Homotopy g :=
    { toFun := r ∘ p
      continuous_toFun := hrp
      map_zero_left := fun x => by
        change r (f x + (((0 : unitInterval) : ℝ) / 2) • (ρ (f x) - f x)) = x
        rw [Icc.coe_zero, zero_div, zero_smul, add_zero, hr.leftInverse]
      map_one_left := fun x => rfl }
  refine ⟨U, hU, fun x hx => ?_, htU, van_of_homotopy htU F (fun s x => ?_) fun x => ?_⟩
  · change ‖ρ (f x) - f x‖ < δ
    rw [← h1, show t x = x from hx, sub_self, norm_zero]
    exact hr.pos
  · change r (p (s, ⟨t x, htU x.2⟩)) = t (r (p (s, x)))
    rw [← h3 _ (hpm _)]
    congr 1
    change f (t x) + ((s : ℝ) / 2) • (ρ (f (t x)) - f (t x)) =
      ρ (f x + ((s : ℝ) / 2) • (ρ (f x) - f x))
    rw [h1, map_add, map_smul, map_sub]
  · change t (r (p (1, x))) = r (p (1, x))
    rw [← h3 _ (hpm _)]
    congr 1
    change ρ (f x + (((1 : unitInterval) : ℝ) / 2) • (ρ (f x) - f x)) =
      f x + (((1 : unitInterval) : ℝ) / 2) • (ρ (f x) - f x)
    rw [map_add, map_smul, map_sub, h2, Icc.coe_one]
    module

omit [CompactSpace M] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Open subsets of a manifold have no homology above the dimension. -/
theorem isZero_H_of_isOpen {n : ℕ} (hn : finrank ℝ E = n) {O : Set M} (hO : IsOpen O) {k : ℕ}
    (hk : n < k) : IsZero (H O k) := by
  let O' : TopologicalSpace.Opens M := ⟨O, hO⟩
  exact isZero_singularHomology_of_lt (M := O') (E := E) coeffTwo hn hk

/-- **For a smooth involution of a closed manifold of dimension `n`**, every cycle of `s Cₙ₊₁`
is the boundary of an element of `s Cₙ₊₂`. -/
theorem vanishes_of_contMDiff [Nonempty M] (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ t) {n : ℕ}
    (hn : finrank ℝ E = n) : (smith t ht).Vanishes (n + 1) := by
  obtain ⟨U, hU, h1, h2, h3⟩ := exists_nhds_fix_van ht hs
  exact vanishes_of_dimension ht (fun O hO k hk => isZero_H_of_isOpen hn hO hk) hU h1 h2 h3

end

end TopComb.InvolutionDegree
