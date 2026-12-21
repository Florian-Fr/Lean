module

public import TopComb.PLTop.RelRegNbhd
public import TopComb.Simplicial.AffineExtension
public import TauCeti.Analysis.Convex.SimplicialComplex.Interpolation

@[expose] public section

/-!
# PL collars from projective maps

The radial structure around a point `c` (the cone neighbourhoods of Weber's Step B, `HW/FKTW12`)
is not PL: the map `(y, t) ↦ c + t (y - c)` is bilinear. It is **projective** after the change of
parameter `t ↦ (1 - θ t)⁻¹`: `projR c θ (y, t) = c + (1 - θ t)⁻¹ • (y - c)` has a common
denominator, so it carries convex hulls of point sets with `1 - θ t > 0` onto convex hulls
(`projR_sum`). Hence its vertex interpolation `κ` on any triangulation of a compact polyhedron `X`
agrees with `projR` setwise on every closed simplex, and `κ` is an injective PL map with
`κ '' Y = projR '' Y` for every subcomplex `Y` (`exists_projCollar`).

* `ProjCollar.projR c θ`: the projective map; `ProjCollar.projR_sum`: the convex-combination
  identity; `ProjCollar.image_convexHull`: an affine map agreeing with `projR` on the vertices of a
  simplex has the same image of the simplex.
* `ProjCollar.exists_projCollar`: for a compact polyhedron `X` on which `projR` is injective and
  `1 - θ t > 0`, and finitely many subpolyhedra `Yᵢ`, an injective PL `κ` on `X` with
  `κ '' X = projR '' X`, `κ '' Yᵢ = projR '' Yᵢ`, and `κ (y, 0) = y`.
-/

noncomputable section

open Set Finset

namespace TopComb.ProjCollar

variable {d : ℕ} (c : Fin d → ℝ) (θ : ℝ)

/-- The projective map `(y, t) ↦ c + (1 - θ t)⁻¹ • (y - c)`. -/
def projR (p : (Fin d → ℝ) × ℝ) : Fin d → ℝ := c + (1 - θ * p.2)⁻¹ • (p.1 - c)

variable {c θ}

theorem projR_zero (y : Fin d → ℝ) : projR c θ (y, 0) = y := by
  simp [projR]

/-- An affine map is compatible with convex combinations. -/
theorem affine_sum {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (A : E →ᴬ[ℝ] F) (s : Finset E) (w : E → ℝ) (hw1 : ∑ v ∈ s, w v = 1) :
    A (∑ v ∈ s, w v • v) = ∑ v ∈ s, w v • A v := by
  have hm := s.map_affineCombination id w hw1 A.toAffineMap
  simpa only [affineCombination_eq_centerMass hw1, Finset.centerMass_eq_of_sum_1 _ _ hw1,
    Function.comp_apply, id_eq, ContinuousAffineMap.coe_toAffineMap] using hm

/-- **The convex-combination identity.** If `μₚ (1 - θ t̄) = wₚ (1 - θ tₚ)`, where `t̄` is the
`t`-coordinate of `∑ wₚ p`, then `projR (∑ wₚ p) = ∑ μₚ projR p`. -/
theorem projR_sum {s : Finset ((Fin d → ℝ) × ℝ)} {w μ : (Fin d → ℝ) × ℝ → ℝ}
    (hw1 : ∑ p ∈ s, w p = 1) (hD : 1 - θ * (∑ p ∈ s, w p • p).2 ≠ 0)
    (hpos : ∀ p ∈ s, 1 - θ * p.2 ≠ 0)
    (hμ : ∀ p ∈ s, μ p * (1 - θ * (∑ q ∈ s, w q • q).2) = w p * (1 - θ * p.2)) :
    projR c θ (∑ p ∈ s, w p • p) = ∑ p ∈ s, μ p • projR c θ p := by
  set D := 1 - θ * (∑ p ∈ s, w p • p).2 with hD_def
  have hsnd : (∑ p ∈ s, w p • p).2 = ∑ p ∈ s, w p * p.2 := by
    rw [Prod.snd_sum]; simp
  have hμsum : ∑ p ∈ s, μ p = 1 := by
    have h1 : (∑ p ∈ s, μ p) * D = D := by
      rw [Finset.sum_mul, Finset.sum_congr rfl hμ]
      simp only [mul_sub, mul_one]
      rw [Finset.sum_sub_distrib, hw1, hD_def, hsnd, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun p _ => by ring
    have h2 := mul_right_cancel₀ hD (h1.trans (one_mul D).symm)
    exact h2
  have hμ' : ∀ p ∈ s, μ p * (1 - θ * p.2)⁻¹ = D⁻¹ * w p := by
    intro p hp
    have h1 := hpos p hp
    field_simp
    linear_combination hμ p hp
  ext i
  simp only [projR, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Finset.sum_apply]
  have hfst : (∑ p ∈ s, w p • p).1 i = ∑ p ∈ s, w p * p.1 i := by
    rw [Prod.fst_sum, Finset.sum_apply]; simp
  rw [hfst]
  have key : ∀ p ∈ s, μ p * (c i + (1 - θ * p.2)⁻¹ * (p.1 i - c i)) =
      μ p * c i + D⁻¹ * (w p * (p.1 i - c i)) := by
    intro p hp
    rw [mul_add, ← mul_assoc, hμ' p hp, mul_assoc]
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, ← Finset.sum_mul, hμsum, one_mul,
    ← Finset.mul_sum]
  congr 2
  simp only [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]

/-- The reweighting `w ↦ ŵ`, `ŵₚ ∝ wₚ / (1 - θ tₚ)`. -/
def rew (θ : ℝ) (s : Finset ((Fin d → ℝ) × ℝ)) (w : (Fin d → ℝ) × ℝ → ℝ)
    (p : (Fin d → ℝ) × ℝ) : ℝ :=
  w p / (1 - θ * p.2) / ∑ q ∈ s, w q / (1 - θ * q.2)

theorem sum_rew_pos {s : Finset ((Fin d → ℝ) × ℝ)} {w : (Fin d → ℝ) × ℝ → ℝ}
    (hw0 : ∀ p ∈ s, 0 ≤ w p) (hw1 : ∑ p ∈ s, w p = 1) (hpos : ∀ p ∈ s, 0 < 1 - θ * p.2) :
    0 < ∑ q ∈ s, w q / (1 - θ * q.2) := by
  obtain ⟨q, hq, hwq⟩ : ∃ q ∈ s, 0 < w q := by
    by_contra h
    push Not at h
    have : ∑ p ∈ s, w p ≤ 0 := Finset.sum_nonpos fun p hp => h p hp
    linarith
  exact Finset.sum_pos' (fun p hp => div_nonneg (hw0 p hp) (hpos p hp).le)
    ⟨q, hq, div_pos hwq (hpos q hq)⟩

theorem rew_nonneg {s : Finset ((Fin d → ℝ) × ℝ)} {w : (Fin d → ℝ) × ℝ → ℝ}
    (hw0 : ∀ p ∈ s, 0 ≤ w p) (hw1 : ∑ p ∈ s, w p = 1) (hpos : ∀ p ∈ s, 0 < 1 - θ * p.2) :
    ∀ p ∈ s, 0 ≤ rew θ s w p := fun p hp =>
  div_nonneg (div_nonneg (hw0 p hp) (hpos p hp).le) (sum_rew_pos hw0 hw1 hpos).le

theorem sum_rew {s : Finset ((Fin d → ℝ) × ℝ)} {w : (Fin d → ℝ) × ℝ → ℝ}
    (hw0 : ∀ p ∈ s, 0 ≤ w p) (hw1 : ∑ p ∈ s, w p = 1) (hpos : ∀ p ∈ s, 0 < 1 - θ * p.2) :
    ∑ p ∈ s, rew θ s w p = 1 := by
  unfold rew
  rw [← Finset.sum_div, div_self (sum_rew_pos hw0 hw1 hpos).ne']

/-- The `t`-weight of the reweighting: `1 - θ t̂ = 1 / ∑ wₚ / (1 - θ tₚ)`. -/
theorem one_sub_rew {s : Finset ((Fin d → ℝ) × ℝ)} {w : (Fin d → ℝ) × ℝ → ℝ}
    (hw0 : ∀ p ∈ s, 0 ≤ w p) (hw1 : ∑ p ∈ s, w p = 1) (hpos : ∀ p ∈ s, 0 < 1 - θ * p.2) :
    1 - θ * (∑ p ∈ s, rew θ s w p • p).2 = (∑ q ∈ s, w q / (1 - θ * q.2))⁻¹ := by
  have hS := sum_rew_pos hw0 hw1 hpos
  have hsnd : (∑ p ∈ s, rew θ s w p • p).2 = ∑ p ∈ s, rew θ s w p * p.2 := by
    rw [Prod.snd_sum]; simp
  have h1 : 1 - θ * (∑ p ∈ s, rew θ s w p * p.2) = ∑ p ∈ s, rew θ s w p * (1 - θ * p.2) := by
    simp only [mul_sub, mul_one]
    rw [Finset.sum_sub_distrib, sum_rew hw0 hw1 hpos, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [hsnd, h1]
  unfold rew
  rw [Finset.sum_congr rfl fun p hp => show w p / (1 - θ * p.2) / (∑ q ∈ s, w q / (1 - θ * q.2)) *
      (1 - θ * p.2) = w p / (∑ q ∈ s, w q / (1 - θ * q.2)) by
    field_simp [(hpos p hp).ne']]
  rw [← Finset.sum_div, hw1, one_div]

/-- `projR` of the reweighted combination is the combination of the `projR`-images. -/
theorem projR_rew {s : Finset ((Fin d → ℝ) × ℝ)} {w : (Fin d → ℝ) × ℝ → ℝ}
    (hw0 : ∀ p ∈ s, 0 ≤ w p) (hw1 : ∑ p ∈ s, w p = 1) (hpos : ∀ p ∈ s, 0 < 1 - θ * p.2) :
    projR c θ (∑ p ∈ s, rew θ s w p • p) = ∑ p ∈ s, w p • projR c θ p := by
  have hS := sum_rew_pos hw0 hw1 hpos
  have h1 := one_sub_rew hw0 hw1 hpos
  refine projR_sum (sum_rew hw0 hw1 hpos) (by rw [h1]; exact (inv_pos.2 hS).ne')
    (fun p hp => (hpos p hp).ne') fun p hp => ?_
  rw [h1]
  unfold rew
  field_simp [(hpos p hp).ne', hS.ne']

/-- The weights `μₚ = wₚ (1 - θ tₚ) / (1 - θ t̄)` of the forward identity. -/
theorem projR_fwd {s : Finset ((Fin d → ℝ) × ℝ)} {w : (Fin d → ℝ) × ℝ → ℝ}
    (hw0 : ∀ p ∈ s, 0 ≤ w p) (hw1 : ∑ p ∈ s, w p = 1) (hpos : ∀ p ∈ s, 0 < 1 - θ * p.2) :
    (∀ p ∈ s, 0 ≤ w p * (1 - θ * p.2) / (1 - θ * (∑ q ∈ s, w q • q).2)) ∧
      ∑ p ∈ s, w p * (1 - θ * p.2) / (1 - θ * (∑ q ∈ s, w q • q).2) = 1 ∧
      projR c θ (∑ p ∈ s, w p • p) =
        ∑ p ∈ s, (w p * (1 - θ * p.2) / (1 - θ * (∑ q ∈ s, w q • q).2)) • projR c θ p := by
  have hsnd : (∑ p ∈ s, w p • p).2 = ∑ p ∈ s, w p * p.2 := by
    rw [Prod.snd_sum]; simp
  have hD : 1 - θ * (∑ q ∈ s, w q • q).2 = ∑ p ∈ s, w p * (1 - θ * p.2) := by
    rw [hsnd]
    simp only [mul_sub, mul_one]
    rw [Finset.sum_sub_distrib, hw1, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun p _ => by ring
  have hDpos : 0 < 1 - θ * (∑ q ∈ s, w q • q).2 := by
    rw [hD]
    obtain ⟨q, hq, hwq⟩ : ∃ q ∈ s, 0 < w q := by
      by_contra h
      push Not at h
      have : ∑ p ∈ s, w p ≤ 0 := Finset.sum_nonpos fun p hp => h p hp
      linarith
    exact Finset.sum_pos' (fun p hp => mul_nonneg (hw0 p hp) (hpos p hp).le)
      ⟨q, hq, mul_pos hwq (hpos q hq)⟩
  refine ⟨fun p hp => div_nonneg (mul_nonneg (hw0 p hp) (hpos p hp).le) hDpos.le, ?_, ?_⟩
  · rw [← Finset.sum_div, ← hD, div_self hDpos.ne']
  · refine projR_sum hw1 hDpos.ne' (fun p hp => (hpos p hp).ne') fun p _ => ?_
    field_simp [hDpos.ne']

/-- **Simplices.** If an affine map `A` agrees with `projR` on the vertices of a simplex (a finite
set with `1 - θ t > 0` on its convex hull), it has the same image of the simplex. -/
theorem image_convexHull {s : Finset ((Fin d → ℝ) × ℝ)}
    (hpos : ∀ p ∈ convexHull ℝ (s : Set ((Fin d → ℝ) × ℝ)), 0 < 1 - θ * p.2)
    {A : ((Fin d → ℝ) × ℝ) →ᴬ[ℝ] (Fin d → ℝ)} (hA : ∀ p ∈ s, A p = projR c θ p) :
    A '' convexHull ℝ (s : Set ((Fin d → ℝ) × ℝ)) =
      projR c θ '' convexHull ℝ (s : Set ((Fin d → ℝ) × ℝ)) := by
  have hpos' : ∀ p ∈ s, 0 < 1 - θ * p.2 := fun p hp => hpos p (subset_convexHull ℝ _ hp)
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.1 hy
    refine ⟨∑ p ∈ s, rew θ s w p • p, Finset.mem_convexHull'.2 ⟨_, rew_nonneg hw0 hw1 hpos',
      sum_rew hw0 hw1 hpos', rfl⟩, ?_⟩
    rw [projR_rew hw0 hw1 hpos', affine_sum A s w hw1]
    exact Finset.sum_congr rfl fun p hp => by rw [hA p hp]
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.1 hy
    obtain ⟨hμ0, hμ1, hμ⟩ := projR_fwd (c := c) hw0 hw1 hpos'
    refine ⟨_, Finset.mem_convexHull'.2 ⟨_, hμ0, hμ1, rfl⟩, ?_⟩
    rw [affine_sum A s _ hμ1, hμ]
    exact Finset.sum_congr rfl fun p hp => by rw [hA p hp]

/-- **Injectivity on a simplex.** If `projR` is injective on the convex hull of an affinely
independent finite set, an affine map agreeing with `projR` on the vertices is injective there. -/
theorem injOn_convexHull {s : Finset ((Fin d → ℝ) × ℝ)}
    (hs : AffineIndependent ℝ ((↑) : s → (Fin d → ℝ) × ℝ))
    (hpos : ∀ p ∈ convexHull ℝ (s : Set ((Fin d → ℝ) × ℝ)), 0 < 1 - θ * p.2)
    (hinj : InjOn (projR c θ) (convexHull ℝ (s : Set ((Fin d → ℝ) × ℝ))))
    {A : ((Fin d → ℝ) × ℝ) →ᴬ[ℝ] (Fin d → ℝ)} (hA : ∀ p ∈ s, A p = projR c θ p) :
    InjOn A (convexHull ℝ (s : Set ((Fin d → ℝ) × ℝ))) := by
  have hpos' : ∀ p ∈ s, 0 < 1 - θ * p.2 := fun p hp => hpos p (subset_convexHull ℝ _ hp)
  intro x hx x' hx' hxx
  obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.1 hx
  obtain ⟨w', hw0', hw1', rfl⟩ := Finset.mem_convexHull'.1 hx'
  have hAw : ∀ u : (Fin d → ℝ) × ℝ → ℝ, ∑ p ∈ s, u p = 1 →
      A (∑ p ∈ s, u p • p) = ∑ p ∈ s, u p • projR c θ p := fun u hu => by
    rw [affine_sum A s u hu]
    exact Finset.sum_congr rfl fun p hp => by rw [hA p hp]
  rw [hAw w hw1, hAw w' hw1', ← projR_rew hw0 hw1 hpos', ← projR_rew hw0' hw1' hpos'] at hxx
  have hz := hinj (Finset.mem_convexHull'.2 ⟨_, rew_nonneg hw0 hw1 hpos', sum_rew hw0 hw1 hpos',
    rfl⟩) (Finset.mem_convexHull'.2 ⟨_, rew_nonneg hw0' hw1' hpos', sum_rew hw0' hw1' hpos', rfl⟩)
    hxx
  have heq := Simplicial.IsBaryWeights.eq_on hs
    ⟨rew_nonneg hw0 hw1 hpos', sum_rew hw0 hw1 hpos', rfl⟩
    ⟨rew_nonneg hw0' hw1' hpos', sum_rew hw0' hw1' hpos', hz.symm⟩
  -- recover the weights
  have hS := sum_rew_pos hw0 hw1 hpos'
  have hS' := sum_rew_pos hw0' hw1' hpos'
  have hrec : ∀ (u : (Fin d → ℝ) × ℝ → ℝ), (∀ p ∈ s, 0 ≤ u p) → ∑ p ∈ s, u p = 1 →
      ∀ p ∈ s, u p = rew θ s u p * (1 - θ * p.2) / (1 - θ * (∑ q ∈ s, rew θ s u q • q).2) := by
    intro u hu0 hu1 p hp
    rw [one_sub_rew hu0 hu1 hpos']
    have := sum_rew_pos hu0 hu1 hpos'
    unfold rew
    field_simp [(hpos' p hp).ne']
  have hww : ∀ p ∈ s, w p = w' p := by
    intro p hp
    rw [hrec w hw0 hw1 p hp, hrec w' hw0' hw1' p hp, heq p hp]
    rw [hz]
  exact Finset.sum_congr rfl fun p hp => by rw [hww p hp]

/-! ### The collar -/

/-- The hyperplane `t = 0`. -/
theorem isConvexPolyhedron_snd_eq_zero :
    TauCeti.IsConvexPolyhedron {p : (Fin d → ℝ) × ℝ | p.2 = 0} := by
  have h1 := TauCeti.isConvexPolyhedron_setOf_le
    (ContinuousLinearMap.snd ℝ (Fin d → ℝ) ℝ).toContinuousAffineMap
  have h2 := TauCeti.isConvexPolyhedron_setOf_le
    (-ContinuousLinearMap.snd ℝ (Fin d → ℝ) ℝ).toContinuousAffineMap
  convert h1.inter h2 using 1
  ext p
  simp only [mem_ofPred_eq, mem_inter_iff]
  constructor
  · intro h
    refine ⟨?_, ?_⟩ <;> simp [h]
  · rintro ⟨h1, h2⟩
    simp at h1 h2
    linarith

/-- **The projective collar.** Let `X ⊆ ℝᵈ × ℝ` be a compact polyhedron with `1 - θ t > 0` on `X`
and `projR` injective on `X`, and `Yᵢ ⊆ X` finitely many compact polyhedra. Then some injective
PL map `κ` on `X` has `κ '' X = projR '' X`, `κ '' Yᵢ = projR '' Yᵢ` for every `i`, and
`κ (y, 0) = y` on `X`. -/
theorem exists_projCollar {X : Set ((Fin d → ℝ) × ℝ)} (hX : IsCompactPolyhedron X)
    (hpos : ∀ p ∈ X, 0 < 1 - θ * p.2) (hinj : InjOn (projR c θ) X) {ι : Type*} [Finite ι]
    {Y : ι → Set ((Fin d → ℝ) × ℝ)} (hY : ∀ i, IsCompactPolyhedron (Y i)) (hYX : ∀ i, Y i ⊆ X) :
    ∃ κ : (Fin d → ℝ) × ℝ → Fin d → ℝ, TauCeti.IsPiecewiseAffineOn κ X ∧ InjOn κ X ∧
      κ '' X = projR c θ '' X ∧ (∀ i, κ '' Y i = projR c θ '' Y i) ∧
      ∀ p ∈ X, p.2 = 0 → κ p = p.1 := by
  classical
  set Y' : ι ⊕ Unit → Set ((Fin d → ℝ) × ℝ) :=
    Sum.elim Y fun _ => X ∩ {p : (Fin d → ℝ) × ℝ | p.2 = 0} with hY'_def
  have hY' : ∀ j, IsCompactPolyhedron (Y' j) := by
    rintro (i | -)
    · exact hY i
    · exact hX.inter_convexPolyhedron isConvexPolyhedron_snd_eq_zero
  have hY'X : ∀ j, Y' j ⊆ X := by
    rintro (i | -)
    · exact hYX i
    · exact inter_subset_left
  obtain ⟨K, hK, hKY, -⟩ := hX.exists_triangulation (M := Empty) (F := ℝ) hY' hY'X
    (f := Empty.elim) (fun m => m.elim)
  have : Finite K.faces := hK.1.to_subtype
  obtain ⟨κ, -, -, hκA⟩ := K.exists_continuousOn_simplexwise_affine (locallyFinite_of_finite _)
    (projR c θ)
  choose A hAv hAeq using hκA
  have hcX : ∀ s ∈ K.faces, convexHull ℝ (s : Set ((Fin d → ℝ) × ℝ)) ⊆ X := fun s hs => by
    rw [← hK.2]; exact K.convexHull_subset_space hs
  -- images of simplices
  have hsimp : ∀ s (hs : s ∈ K.faces), κ '' convexHull ℝ (s : Set ((Fin d → ℝ) × ℝ)) =
      projR c θ '' convexHull ℝ (s : Set ((Fin d → ℝ) × ℝ)) := fun s hs => by
    rw [(hAeq s hs).image_eq]
    exact image_convexHull (fun p hp => hpos p (hcX s hs hp)) fun p hp => hAv s hs hp
  -- images of subcomplexes
  have hsub : ∀ Z : Set ((Fin d → ℝ) × ℝ), Triangulates (subcomplexIn K Z) Z →
      κ '' Z = projR c θ '' Z := fun Z hZ => by
    rw [← hZ.2, Geometry.SimplicialComplex.space, image_iUnion₂, image_iUnion₂]
    exact iUnion₂_congr fun s hs => hsimp s hs.1
  have hXsub : Triangulates (subcomplexIn K X) X := by
    refine ⟨(hK.1.subset fun s hs => hs.1), ?_⟩
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
      exact hs.2 hxs
    · intro x hx
      rw [← hK.2] at hx
      obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
      exact Geometry.SimplicialComplex.mem_space_iff.2 ⟨s, ⟨hs, hcX s hs⟩, hxs⟩
  refine ⟨κ, ?_, ?_, hsub X hXsub, fun i => hsub (Y i) (hKY (.inl i)), ?_⟩
  · -- PL
    rw [hK.eq_sUnion_cells]
    refine (isPiecewiseAffineOn_sUnion_cells (hK.1.image _) ?_ ?_)
    · rintro C ⟨s, hs, rfl⟩
      exact isCell_of_mem_faces hs
    · rintro C ⟨s, hs, rfl⟩
      exact (TauCeti.isPLOn_continuousAffineMap (A s hs) _).congr fun x hx => hAeq s hs hx
  · -- injective
    intro x hx x' hx' hxx
    rw [← hK.2] at hx hx'
    obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
    obtain ⟨s', hs', hxs'⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx'
    have hm : κ x ∈ projR c θ '' convexHull ℝ (s : Set ((Fin d → ℝ) × ℝ)) :=
      hsimp s hs ▸ ⟨x, hxs, rfl⟩
    have hm' : κ x ∈ projR c θ '' convexHull ℝ (s' : Set ((Fin d → ℝ) × ℝ)) :=
      hsimp s' hs' ▸ ⟨x', hxs', hxx.symm⟩
    obtain ⟨z, hz, hzx⟩ := hm
    obtain ⟨z', hz', hzx'⟩ := hm'
    have hzz : z = z' := hinj (hcX s hs hz) (hcX s' hs' hz') (hzx.trans hzx'.symm)
    subst hzz
    have hzI : z ∈ convexHull ℝ ((s ∩ s' : Finset _) : Set ((Fin d → ℝ) × ℝ)) := by
      rw [Finset.coe_inter]; exact K.inter_subset_convexHull hs hs' ⟨hz, hz'⟩
    have hne : (s ∩ s').Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      rw [hem, Finset.coe_empty, convexHull_empty] at hzI
      exact hzI
    have hI := K.down_closed hs Finset.inter_subset_left hne
    obtain ⟨y, hy, hyz⟩ : projR c θ z ∈
        κ '' convexHull ℝ ((s ∩ s' : Finset _) : Set ((Fin d → ℝ) × ℝ)) := by
      rw [hsimp _ hI]; exact ⟨z, hzI, rfl⟩
    have hys : y ∈ convexHull ℝ (s : Set ((Fin d → ℝ) × ℝ)) :=
      convexHull_mono (by simp) hy
    have hys' : y ∈ convexHull ℝ (s' : Set ((Fin d → ℝ) × ℝ)) :=
      convexHull_mono (by simp) hy
    have hinjs : ∀ t (ht : t ∈ K.faces), InjOn κ (convexHull ℝ (t : Set ((Fin d → ℝ) × ℝ))) :=
      fun t ht => by
        have h := injOn_convexHull (K.indep ht) (fun p hp => hpos p (hcX t ht hp))
          (hinj.mono (hcX t ht)) fun p hp => hAv t ht hp
        exact fun a ha b hb hab => h ha hb (by rw [← hAeq t ht ha, ← hAeq t ht hb]; exact hab)
    have h1 : y = x := hinjs s hs hys hxs (hyz.trans hzx)
    have h2 : y = x' := hinjs s' hs' hys' hxs' ((hyz.trans hzx).trans hxx)
    exact h1.symm.trans h2
  · -- the level `t = 0`
    intro p hp hp0
    have hpY : p ∈ Y' (.inr ()) := ⟨hp, hp0⟩
    rw [← (hKY (.inr ())).2] at hpY
    obtain ⟨s, hs, hps⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hpY
    rw [hAeq s hs.1 hps]
    have hfst : ∀ q ∈ s, A s hs.1 q = q.1 := fun q hq => by
      rw [hAv s hs.1 hq]
      have hq0 : q.2 = 0 := (hs.2 (subset_convexHull ℝ _ hq)).2
      rw [show q = (q.1, 0) from Prod.ext rfl hq0, projR_zero]
    obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.1 hps
    rw [affine_sum _ s w hw1, Prod.fst_sum]
    exact Finset.sum_congr rfl fun q hq => by rw [hfst q hq]; rfl

/-! ### The collar of a gauge sphere -/

section Gauge

variable {G : (Fin d → ℝ) → ℝ}

theorem projR_eq_smul (y : Fin d → ℝ) (t : ℝ) :
    projR c θ (y, t) = c + (1 - θ * t)⁻¹ • (y - c) := rfl

theorem gauge_projR (hhom : ∀ y : Fin d → ℝ, ∀ t : ℝ, 0 ≤ t → G (c + t • (y - c)) = t * G y)
    {y : Fin d → ℝ} (hy : G y = 1) {t : ℝ} (ht : 0 < 1 - θ * t) :
    G (projR c θ (y, t)) = (1 - θ * t)⁻¹ := by
  rw [projR_eq_smul, hhom y _ (inv_nonneg.2 ht.le), hy, mul_one]

/-- **The collar of a gauge sphere.** Let `G` be PL on a compact polyhedron `Q`, positively
homogeneous about `c`, with compact polyhedral unit sphere `L = {G = 1}`, `0 < θ < 1`, and suppose
`Q` contains the shell `{(1+θ)⁻¹ ≤ G ≤ (1-θ)⁻¹}`. For finitely many compact polyhedra
`Yᵢ ⊆ L × [-1,1]`, there is a two-sided product collar `(κ, ρ, g)` of `L` in `Q` with
`κ '' Yᵢ = projR '' Yᵢ` (so cones from `c` over subpolyhedra of `L` become products), outer side
`{g ≥ 0} = {G ≥ 1}`, and top `{g ≥ 1} = {G ≥ (1-θ)⁻¹}`, `{g ≤ 1} = {G ≤ (1-θ)⁻¹}`. -/
theorem exists_gaugeCollar {Q : Set (Fin d → ℝ)} (hQ : IsCompactPolyhedron Q)
    (hGpl : TauCeti.IsPiecewiseAffineOn G Q)
    (hhom : ∀ y : Fin d → ℝ, ∀ t : ℝ, 0 ≤ t → G (c + t • (y - c)) = t * G y)
    (hL : IsCompactPolyhedron {y | G y = 1}) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hshell : {x | (1 + θ)⁻¹ ≤ G x ∧ G x ≤ (1 - θ)⁻¹} ⊆ Q) {ι : Type*} [Finite ι]
    {Y : ι → Set ((Fin d → ℝ) × ℝ)} (hY : ∀ i, IsCompactPolyhedron (Y i))
    (hYX : ∀ i, Y i ⊆ {y | G y = 1} ×ˢ Icc (-1 : ℝ) 1) :
    ∃ (κ : (Fin d → ℝ) × ℝ → Fin d → ℝ) (ρ : (Fin d → ℝ) → (Fin d → ℝ) × ℝ)
      (g : (Fin d → ℝ) → ℝ), RelRegNbhd.IsTwoSidedCollar Q {y | G y = 1} κ ρ g ∧
      (∀ i, κ '' Y i = projR c θ '' Y i) ∧ (∀ x ∈ Q, (0 ≤ g x ↔ 1 ≤ G x)) ∧
      ∀ x ∈ Q, (1 ≤ g x ↔ (1 - θ)⁻¹ ≤ G x) ∧ (g x ≤ 1 ↔ G x ≤ (1 - θ)⁻¹) := by
  classical
  set L := {y | G y = 1} with hL_def
  set a := (1 + θ)⁻¹ with ha_def
  set b := (1 - θ)⁻¹ with hb_def
  set X := L ×ˢ Icc (-1 : ℝ) 1 with hX_def
  have hX : IsCompactPolyhedron X :=
    UKCollar.isCompactPolyhedron_prod hL (UKCollar.isCompactPolyhedron_Icc _ _)
  have hposX : ∀ p ∈ X, 0 < 1 - θ * p.2 := fun p hp => by
    have := hp.2.2; nlinarith
  have hGc : G c = 0 := by simpa using hhom c 0 le_rfl
  have hGX : ∀ p ∈ X, G (projR c θ p) = (1 - θ * p.2)⁻¹ := fun p hp =>
    gauge_projR hhom hp.1 (hposX p hp)
  have hinjX : InjOn (projR c θ) X := by
    rintro ⟨y, t⟩ hp ⟨y', t'⟩ hp' h
    have h1 := hGX _ hp
    have h2 := hGX _ hp'
    rw [h, h2] at h1
    have h3 := hposX _ hp
    have h4 := hposX _ hp'
    have htt : t = t' := by
      have := inv_injective h1
      simp only at this
      nlinarith [this]
    subst htt
    simp only [projR, add_right_inj] at h
    have := smul_right_injective _ (inv_pos.2 h3).ne' h
    simp only [sub_left_inj] at this
    rw [this]
  -- the levels
  have hlev : ∀ u : ℝ, IsCompactPolyhedron (L ×ˢ ({u} : Set ℝ)) := fun u =>
    UKCollar.isCompactPolyhedron_prod hL (by
      simpa using UKCollar.isCompactPolyhedron_Icc u u)
  set Y' : ι ⊕ Fin 3 → Set ((Fin d → ℝ) × ℝ) :=
    Sum.elim Y ![L ×ˢ {(-1 : ℝ)}, L ×ˢ {(1 : ℝ)}, L ×ˢ Icc (0 : ℝ) 1] with hY'_def
  have hY' : ∀ j, IsCompactPolyhedron (Y' j) := by
    rintro (i | j)
    · exact hY i
    · fin_cases j
      · exact hlev _
      · exact hlev _
      · exact UKCollar.isCompactPolyhedron_prod hL (UKCollar.isCompactPolyhedron_Icc _ _)
  have hY'X : ∀ j, Y' j ⊆ X := by
    rintro (i | j)
    · exact hYX i
    · fin_cases j <;> rintro ⟨y, t⟩ ⟨hy, ht⟩
      · exact ⟨hy, by rw [mem_singleton_iff.1 ht], by rw [mem_singleton_iff.1 ht]; norm_num⟩
      · exact ⟨hy, by rw [mem_singleton_iff.1 ht]; norm_num, by rw [mem_singleton_iff.1 ht]⟩
      · exact ⟨hy, by linarith [ht.1], ht.2⟩
  obtain ⟨κ, hκpl, hκinj, hκX, hκY, hκ0⟩ := exists_projCollar hX hposX hinjX hY' hY'X
  -- the shell is the image
  have hshellX : projR c θ '' X = {x | a ≤ G x ∧ G x ≤ b} := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      show a ≤ G (projR c θ p) ∧ G (projR c θ p) ≤ b
      rw [hGX p hp]
      have h1 := hp.2.1
      have h2 := hp.2.2
      have h3 := hposX p hp
      constructor
      · rw [ha_def]; exact inv_anti₀ h3 (by nlinarith)
      · rw [hb_def]; exact inv_anti₀ (by linarith) (by nlinarith)
    · rintro ⟨h1, h2⟩
      have hapos : 0 < a := inv_pos.2 (by linarith)
      have hGpos : 0 < G x := hapos.trans_le h1
      refine ⟨(c + (G x)⁻¹ • (x - c), (1 - (G x)⁻¹) / θ), ⟨?_, ?_, ?_⟩, ?_⟩
      · show G _ = 1
        rw [hhom x _ (inv_nonneg.2 hGpos.le), inv_mul_cancel₀ hGpos.ne']
      · have : (G x)⁻¹ ≤ 1 + θ := by
          rw [inv_le_comm₀ hGpos (by linarith)]; exact h1
        rw [le_div_iff₀ hθ0]; linarith
      · have : 1 - θ ≤ (G x)⁻¹ := by
          rw [le_inv_comm₀ (by linarith) hGpos]; exact h2
        rw [div_le_iff₀ hθ0]; linarith
      · rw [projR_eq_smul]
        have : 1 - θ * ((1 - (G x)⁻¹) / θ) = (G x)⁻¹ := by field_simp; ring
        rw [this, inv_inv, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hGpos.ne', one_smul,
          add_sub_cancel]
  have hκshell : κ '' X = {x | a ≤ G x ∧ G x ≤ b} := hκX.trans hshellX
  -- the inverse
  set e := PLEquiv.ofInjOn' hX hκpl.isPLOn hκinj rfl
  obtain ⟨-, ρ, -, hρpl, -, hρe⟩ := e.exists_maps
  have hρκ : ∀ p ∈ X, ρ (κ p) = p := fun p hp => by
    have h1 := hρe ⟨κ p, ⟨p, hp, rfl⟩⟩
    have h2 : (⟨κ p, ⟨p, hp, rfl⟩⟩ : κ '' X) = e.toHomeomorph ⟨p, hp⟩ := by
      ext; rw [PLEquiv.ofInjOn'_apply]
    rw [h2, Homeomorph.symm_apply_apply] at h1
    exact h1
  have hκρ : ∀ x ∈ κ '' X, ρ x ∈ X ∧ κ (ρ x) = x := by
    rintro x ⟨p, hp, rfl⟩
    rw [hρκ p hp]
    exact ⟨hp, rfl⟩
  -- levels of the collar
  have hlevel : ∀ p ∈ X, ∀ j : Fin 3, κ p ∈ projR c θ '' Y' (.inr j) → p ∈ Y' (.inr j) := by
    intro p hp j hm
    rw [← hκY (.inr j)] at hm
    obtain ⟨q, hq, hqp⟩ := hm
    rw [← hκinj (hY'X _ hq) hp hqp]
    exact hq
  -- points of the shell as images
  have hrep : ∀ x ∈ κ '' X, ∃ q ∈ X, x = projR c θ q ∧ G x = (1 - θ * q.2)⁻¹ := by
    intro x hx
    rw [hκX] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    exact ⟨q, hq, rfl, hGX q hq⟩
  have hlev_eq : ∀ p ∈ X, ∀ u : ℝ, u = -1 ∨ u = 1 → G (κ p) = (1 - θ * u)⁻¹ → p.2 = u := by
    intro p hp u hu hG
    obtain ⟨q, hq, hqx, hGq⟩ := hrep (κ p) ⟨p, hp, rfl⟩
    have hqu : q.2 = u := by
      rw [hG] at hGq
      have h1 := inv_injective hGq
      have : θ * u = θ * q.2 := by linarith
      exact (mul_left_cancel₀ hθ0.ne' this).symm
    rcases hu with rfl | rfl
    · have := hlevel p hp 0 ⟨q, ⟨hq.1, by rw [hqu]; rfl⟩, hqx.symm⟩
      exact this.2
    · have := hlevel p hp 1 ⟨q, ⟨hq.1, by rw [hqu]; rfl⟩, hqx.symm⟩
      exact this.2
  have hGa : a = (1 - θ * (-1))⁻¹ := by rw [ha_def]; ring_nf
  have hGb : b = (1 - θ * 1)⁻¹ := by rw [hb_def]; ring_nf
  have ha1 : a < 1 := by rw [ha_def]; exact inv_lt_one_of_one_lt₀ (by linarith)
  have hb1 : 1 < b := by rw [hb_def]; exact one_lt_inv₀ (by linarith) |>.2 (by linarith)
  -- the height
  set g : (Fin d → ℝ) → ℝ := fun x => if G x - a ≤ 0 then -1 - (a - G x)
    else if G x - b ≤ 0 then (ρ x).2 else 1 + (G x - b) with hg_def
  have hshellQ : κ '' X ⊆ Q := hκshell ▸ hshell
  have hρpa : TauCeti.IsPiecewiseAffineOn ρ (κ '' X) :=
    hρpl.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional
      (hX.isCompact.image_of_continuousOn hκpl.continuousOn)
  have hmemshell : ∀ x, a ≤ G x → G x ≤ b → x ∈ κ '' X := fun x h1 h2 => hκshell ▸ ⟨h1, h2⟩
  have hρ2 : ∀ x ∈ κ '' X, ∀ u : ℝ, u = -1 ∨ u = 1 → G x = (1 - θ * u)⁻¹ → (ρ x).2 = u := by
    rintro x ⟨p, hp, rfl⟩ u hu hG
    rw [hρκ p hp]
    exact hlev_eq p hp u hu hG
  have hQpoly := hQ.isPolyhedron
  have hgpl : TauCeti.IsPiecewiseAffineOn g Q := by
    have hS₁ := hQpoly.inter_superlevel (hGpl.sub (TauCeti.isPiecewiseAffineOn_const a Q)) 0
    have hGpl₁ : TauCeti.IsPiecewiseAffineOn G (Q ∩ {x | 0 ≤ G x - a}) :=
      hGpl.mono inter_subset_left
    have hin := TauCeti.IsPiecewiseAffineOn.glue_le hS₁
      (hGpl₁.sub (TauCeti.isPiecewiseAffineOn_const b _))
      (f := fun x => (ρ x).2) (g := fun x => 1 + (G x - b))
      ((hρpa.mono (fun x hx =>
          hmemshell x (by linarith [hx.1.2.out]) (by linarith [hx.2.out]))).clm_comp
        (ContinuousLinearMap.snd ℝ (Fin d → ℝ) ℝ))
      ((TauCeti.isPiecewiseAffineOn_const 1 _).add
        ((hGpl₁.mono inter_subset_left).sub (TauCeti.isPiecewiseAffineOn_const b _)))
      (by
        intro x hx hx0
        have hGx : G x = b := by linarith
        have h := hρ2 x (hmemshell x (by linarith [hx.2.out]) hGx.le) 1 (Or.inr rfl)
          (by rw [hGx, hGb])
        simp only [h]
        linarith)
    refine (TauCeti.IsPiecewiseAffineOn.glue_le hQpoly
      (hGpl.sub (TauCeti.isPiecewiseAffineOn_const a Q))
      (f := fun x => -1 - (a - G x))
      ((TauCeti.isPiecewiseAffineOn_const (-1) _).sub
        ((TauCeti.isPiecewiseAffineOn_const a _).sub (hGpl.mono inter_subset_left)))
      hin (by
        intro x hx hx0
        have hGx : G x = a := by linarith
        have hb' : G x - b ≤ 0 := by linarith
        have h := hρ2 x (hmemshell x hGx.ge (by linarith)) (-1) (Or.inl rfl) (by rw [hGx, hGa])
        simp only [hb', ite_true, h]
        linarith)).congr fun x _ => rfl
  -- the values of the height
  have hg_in : ∀ x, G x < a → g x < -1 := fun x h => by
    simp only [hg_def, show G x - a ≤ 0 by linarith, ite_true]; linarith
  have hg_out : ∀ x, b < G x → 1 < g x := fun x h => by
    simp only [hg_def, show ¬ (G x - a ≤ 0) by linarith, show ¬ (G x - b ≤ 0) by linarith,
      ite_false]
    linarith
  have hg_shell : ∀ x ∈ κ '' X, g x = (ρ x).2 := by
    intro x hx
    have hx' := hκshell ▸ hx
    obtain ⟨h1, h2⟩ := hx'
    by_cases hxa : G x - a ≤ 0
    · have hGx : G x = a := by linarith
      simp only [hg_def, hxa, ite_true]
      rw [hρ2 x hx (-1) (Or.inl rfl) (by rw [hGx, hGa])]
      linarith
    · simp only [hg_def, hxa, ite_false, show G x - b ≤ 0 by linarith, ite_true]
  have hslab : ∀ x ∈ Q, -1 ≤ g x → g x ≤ 1 → x ∈ κ '' X := by
    intro x _ h1 h2
    refine hmemshell x ?_ ?_
    · by_contra h; push Not at h; linarith [hg_in x h]
    · by_contra h; push Not at h; linarith [hg_out x h]
  refine ⟨κ, ρ, g, ⟨hL, hκpl, fun p hp => hshellQ ⟨p, hp, rfl⟩, fun y hy => ?_, hgpl,
    fun p hp => by rw [hg_shell _ ⟨p, hp, rfl⟩, hρκ p hp], ?_, hρκ,
    fun x hx h1 h2 => hκρ x (hslab x hx h1 h2)⟩, fun i => hκY (.inl i), ?_, ?_⟩
  · exact hκ0 (y, 0) ⟨hy, by norm_num, by norm_num⟩ rfl
  · exact hρpa.mono fun x hx => hslab x hx.1 hx.2.1 hx.2.2
  rotate_left
  · -- the top of the collar
    intro x hx
    by_cases hxa : G x < a
    · have := hg_in x hxa
      exact ⟨⟨fun h => by linarith, fun h => by linarith⟩,
        ⟨fun _ => by linarith, fun _ => by linarith⟩⟩
    by_cases hxb : b < G x
    · have := hg_out x hxb
      exact ⟨⟨fun _ => hxb.le, fun _ => this.le⟩, ⟨fun h => by linarith, fun h => by linarith⟩⟩
    push Not at hxa hxb
    obtain ⟨p, hp, rfl⟩ := hmemshell x hxa hxb
    rw [hg_shell _ ⟨p, hp, rfl⟩, hρκ p hp]
    refine ⟨⟨?_, ?_⟩, ⟨fun _ => hxb, fun _ => hp.2.2⟩⟩
    · intro h1
      have hp1 : p.2 = 1 := le_antisymm hp.2.2 h1
      have hpY : p ∈ Y' (.inr 1) := ⟨hp.1, hp1⟩
      obtain ⟨q, hq, hqx⟩ : κ p ∈ projR c θ '' Y' (.inr 1) := hκY (.inr 1) ▸ ⟨p, hpY, rfl⟩
      have hq1 : q.2 = 1 := hq.2
      rw [← hqx, hGX q (hY'X _ hq), hq1, mul_one]
    · intro h1
      have hGb' : G (κ p) = (1 - θ * 1)⁻¹ := by rw [mul_one]; exact le_antisymm hxb h1
      exact (hlev_eq p hp 1 (Or.inr rfl) hGb').ge
  · intro x hx
    by_cases hxa : G x < a
    · have := hg_in x hxa
      constructor
      · intro h; linarith
      · intro h; linarith
    by_cases hxb : b < G x
    · have := hg_out x hxb
      constructor
      · intro _; linarith
      · intro _; linarith
    push Not at hxa hxb
    have hxs := hmemshell x hxa hxb
    obtain ⟨p, hp, rfl⟩ := hxs
    rw [hg_shell _ ⟨p, hp, rfl⟩, hρκ p hp]
    constructor
    · intro h0
      have hpY : p ∈ Y' (.inr 2) := ⟨hp.1, h0, hp.2.2⟩
      obtain ⟨q, hq, hqx⟩ : κ p ∈ projR c θ '' Y' (.inr 2) := hκY (.inr 2) ▸ ⟨p, hpY, rfl⟩
      rw [← hqx, hGX q (hY'X _ hq)]
      have h3 := hposX q (hY'X _ hq)
      have h4 : 0 ≤ q.2 := hq.2.1
      rw [one_le_inv₀ h3]
      nlinarith
    · intro h1
      obtain ⟨q, hq, hqx, hGq⟩ := hrep (κ p) ⟨p, hp, rfl⟩
      have h3 := hposX q hq
      rw [hGq, one_le_inv₀ h3] at h1
      have hq0 : 0 ≤ q.2 := by
        by_contra hneg; push Not at hneg; nlinarith
      have := hlevel p hp 2 ⟨q, ⟨hq.1, hq0, hq.2.2⟩, hqx.symm⟩
      exact this.2.1

end Gauge

end TopComb.ProjCollar
