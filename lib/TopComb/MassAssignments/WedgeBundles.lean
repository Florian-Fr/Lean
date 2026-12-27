module

public import TopComb.MassAssignments.Hyperplanes
public import TopComb.MassAssignments.WedgeFunctions

/-!
# Equipartitions of mass assignments by caps and by spherical wedges

Let `F` be a vector bundle over `X`, with unit sphere bundle `S(F)`, and let `G 1, …, G k` be
subbundles of `F` with fibres of dimension at least `2`. Let `E r` be a subbundle of `ℝ ⊕ G r`: a
vector `v = (t, w)` of the fibre of `E r` over `b` is the affine function `u ↦ t + ⟪u, w⟫` on the
fibre of `G r`. It defines two wedges in the sphere `S(F_b)` over the two caps `t + ⟪u, w⟫ ≥ 0` and
`t + ⟪u, w⟫ ≤ 0` of the sphere of `(G r)_b` (see `TopComb.MassAssignments.wedgeFun`).

* `TopComb.MassAssignments.wedgeIntegral φ b U v ε`: the integral of `φ` over the intersection of
  the `k` open wedges in `S(F_b)` for the subspaces `U r` and the functions `ε r • v r`;
* `TopComb.MassAssignments.exists_wedges_of_notMem`: if the power `e_k ^ j` is not in the ideal of
  the bundles `E r`, then for `j` continuous functions on `S(F)` there are a point `b` and unit
  vectors `v r ∈ (E r)_b` such that for each function its integrals over the `2 ^ k` intersections
  of wedges are equal; `TopComb.MassAssignments.exists_wedges_of_le_bundleIota` is the form with the
  number `ι_k(E 1, …, E k)`;
* `TopComb.MassAssignments.capIntegral`, `TopComb.MassAssignments.exists_caps_of_notMem`,
  `TopComb.MassAssignments.exists_caps_of_le_bundleIota`: the case `G r = F`, partitions of the
  spheres of `F` by caps that are not necessarily half spheres.

The condition `dim (G r)_b ≥ 2` is used: for a line `G r` the common boundary of two wedges can be a
half sphere.

## References

* P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass assignments*, Doc. Math. 30 (2025),
  no. 1, 41–104, arXiv:2303.01085, Section 9.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Metric Module Function
open scoped RealInnerProductSpace
open TopComb.Height TopComb.ProjectionBundle

namespace TopComb.MassAssignments

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : ProjectionBundle X V}

/-- The projections of a bundle are the orthogonal projections onto its fibres. -/
theorem starProjection_fiber (F : ProjectionBundle X V) (b : X) (x : V) :
    (F.fiber b).starProjection x = F.pr b x := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (F.pr_mem b x) fun y hy => ?_
  rw [inner_sub_left, F.symm b x y, F.mem_fiber.1 hy, sub_self]

variable [MeasurableSpace V] [BorelSpace V]

/-- The integral of `φ`, for the surface measure, over the set of all points `z` of the unit sphere
of the fibre of `F` over `b` with `ε r * (t r ‖P_{U r} z‖ + ⟪z, w r⟫) > 0` for every `r`, where
`v r = (t r, w r)`. For `w r ∈ U r` this set is the intersection of the open wedges over the caps
`{u ∈ S(U r) | ε r * (t r + ⟪u, w r⟫) > 0}`. -/
def wedgeIntegral {κ : Type*} (φ : F.Sph → ℝ) (b : X) (U : κ → Submodule ℝ V)
    (v : κ → WithLp 2 (ℝ × V)) (ε : κ → ℤˣ) : ℝ :=
  ∫ z in {z : sphere (0 : F.fiber b) 1 |
      ∀ r, 0 < ((ε r : ℤ) : ℝ) * wedgeFun (U r) (v r) ((z : F.fiber b) : V)},
    φ (fiberPoint F b z) ∂(volume : Measure (F.fiber b)).toSphere

/-- The integral of `φ`, for the surface measure, over the set of all points `z` of the unit sphere
of the fibre of `F` over `b` with `ε r * (t r + ⟪z, w r⟫) > 0` for every `r`, where
`v r = (t r, w r)`: an intersection of open caps. -/
def capIntegral {κ : Type*} (φ : F.Sph → ℝ) (b : X) (v : κ → WithLp 2 (ℝ × V)) (ε : κ → ℤˣ) : ℝ :=
  ∫ z in {z : sphere (0 : F.fiber b) 1 |
      ∀ r, 0 < ((ε r : ℤ) : ℝ) * ((v r).fst + ⟪((z : F.fiber b) : V), (v r).snd⟫)},
    φ (fiberPoint F b z) ∂(volume : Measure (F.fiber b)).toSphere

theorem capIntegral_eq_wedgeIntegral {κ : Type*} (φ : F.Sph → ℝ) (b : X)
    (v : κ → WithLp 2 (ℝ × V)) (ε : κ → ℤˣ) :
    capIntegral φ b v ε = wedgeIntegral φ b (fun _ => F.fiber b) v ε := by
  rw [capIntegral, wedgeIntegral]
  congr 2
  ext z
  refine forall_congr' fun r => ?_
  rw [wedgeFun_of_mem (z : F.fiber b).2 (mem_sphere_zero_iff_norm.1 z.2)]

/-- The zero set of the function of a wedge in the sphere of a subspace that contains `U`. -/
theorem toSphere_setOf_wedgeFun_eq_zero_of_le {A U : Submodule ℝ V} (hUA : U ≤ A)
    (hU : 2 ≤ finrank ℝ U) {v : WithLp 2 (ℝ × V)} (hv : v.snd ∈ A) (h0 : v ≠ 0) :
    (volume : Measure A).toSphere {z | wedgeFun U v ((z : A) : V) = 0} = 0 := by
  let U' : Submodule ℝ A := U.comap A.subtype
  have hU' : 2 ≤ finrank ℝ U' := by
    rwa [(Submodule.comapSubtypeEquivOfLe hUA).finrank_eq]
  let v' : WithLp 2 (ℝ × A) := WithLp.toLp 2 (v.fst, ⟨v.snd, hv⟩)
  have hv' : v' ≠ 0 := fun h => by
    refine h0 (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))
    · exact congrArg (fun a : WithLp 2 (ℝ × A) => a.fst) h
    · exact congrArg (fun a : WithLp 2 (ℝ × A) => (a.snd : V)) h
  have h1 (x : A) : ((U'.starProjection x : A) : V) = U.starProjection (x : V) := by
    symm
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := U) (u := (x : V))
      (U'.starProjection_apply_mem x) fun y hy => ?_
    exact U'.starProjection_inner_eq_zero x ⟨y, hUA hy⟩ hy
  have key := toSphere_setOf_wedgeFun_eq_zero (U := U') (v := v') hU' hv'
  refine measure_mono_null (fun z hz => ?_) key
  have h3 : wedgeFun U' v' (z : A) = wedgeFun U v ((z : A) : V) := by
    rw [wedgeFun, wedgeFun, ← h1]
    rfl
  exact h3.trans hz

variable {k j : ℕ} {G : Fin k → ProjectionBundle X V}
  {E : Fin k → ProjectionBundle X (WithLp 2 (ℝ × V))} {n : Fin k → ℕ}

/-- **Equipartitions by spherical wedges** (P. V. M. Blagojević, M. C. Crabb, *Many partitions of
mass assignments*, Doc. Math. 30 (2025), Section 9). Let `F` be a vector bundle over `X`, let
`G 1, …, G k` be subbundles of `F` with fibres of dimension at least `2`, and let `E r` be a bundle
of rank `n r` in `ℝ ⊕ G r`. If the power `e_k ^ j` of the product of the nonzero linear
forms in `x₁, …, x_k` is not in the ideal `(∑_s w_{n_r - s}(E r) x_r ^ s : 1 ≤ r ≤ k)` of
`H*(X; 𝔽₂)[x₁, …, x_k]`, then for `j` continuous functions on the sphere bundle of `F` there are a
point `b` and unit vectors `v r ∈ (E r)_b` such that for each function the integrals over the
`2 ^ k` intersections of the open wedges in `S(F_b)` that belong to `± v r` and the subspaces
`(G r)_b` are equal. It is enough that `E r` is contained in `ℝ ⊕ F`; the sets of `wedgeIntegral`
are intersections of wedges if it is contained in `ℝ ⊕ G r`. -/
theorem exists_wedges_of_notMem (hG : ∀ r x, (G r).fiber x ≤ F.fiber x)
    (hG2 : ∀ r x, 2 ≤ finrank ℝ ((G r).fiber x))
    (hEF : ∀ r x, ∀ v ∈ (E r).fiber x, v.snd ∈ F.fiber x) (hE : ∀ r, (E r).HasRank (n r))
    (h : eulerForm k (HRing X) ^ j ∉ swIdeal hE) (φ : Fin j → C(F.Sph, ℝ)) :
    ∃ b, ∃ v : Fin k → WithLp 2 (ℝ × V), (∀ r, v r ∈ (E r).fiber b ∧ ‖v r‖ = 1) ∧
      ∀ i (ε : Fin k → ℤˣ), wedgeIntegral (φ i) b (fun r => (G r).fiber b) v ε =
        1 / 2 ^ k * sphereIntegral (φ i) b := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hX : Nonempty X := by
      by_contra hX
      rw [not_nonempty_iff] at hX
      have := subsingleton_hRing (X := X)
      refine h ?_
      rw [Subsingleton.elim (eulerForm 0 (HRing X) ^ j) 0]
      exact zero_mem _
    obtain ⟨b⟩ := hX
    exact ⟨b, fun r => r.elim0, fun r => r.elim0, fun i ε => by
      simp [wedgeIntegral, sphereIntegral]⟩
  have hF (x : X) : F.fiber x ≠ ⊥ := fun h0 => by
    have h1 := (hG2 ⟨0, hk⟩ x).trans (Submodule.finrank_mono (hG ⟨0, hk⟩ x))
    rw [h0, finrank_bot] at h1
    omega
  rw [← nzProd_cl_pow_eq_zero_iff, Dickson.nzProd, filter_nonempty_eq_erase] at h
  have key := exists_regionIntegral_eq F E
    (fun r w z => w.fst * ‖(G r).pr z.pt z.vec‖ + ⟪z.vec, w.snd⟫) (fun r => ?_)
    (fun r w z => ?_) (fun r u => ?_) φ (FibProj.base E) FibProj.proj FibProj.toBase_proj
    (fun y => hF _) (by rw [Fintype.card_fin]; exact h)
  · obtain ⟨y, u, hu, hφ⟩ := key
    have hpt : ∀ r, (u r).pt = FibProj.base E y := fun r => by
      rw [← (E r).toBase_line, hu, FibProj.toBase_proj]
    refine ⟨FibProj.base E y, fun r => (u r).vec, fun r => ⟨hpt r ▸ (u r).vec_mem, (u r).norm_vec⟩,
      fun i ε => ?_⟩
    have h1 := hφ i ε
    rw [Fintype.card_fin] at h1
    rw [← h1, wedgeIntegral, regionIntegral]
    simp only [wedgeFun, starProjection_fiber, pt_fiberPoint, vec_fiberPoint]
  · have h1 : Continuous fun a : WithLp 2 (ℝ × V) × F.Sph => (G r).pr a.2.pt a.2.vec :=
      ((G r).pr.continuous.comp (Sph.continuous_pt.comp continuous_snd)).clm_apply
        (Sph.continuous_vec.comp continuous_snd)
    exact (((WithLp.continuous_fst 2 ℝ V).comp continuous_fst).mul h1.norm).add
      ((Sph.continuous_vec.comp continuous_snd).inner
        ((WithLp.continuous_snd 2 ℝ V).comp continuous_fst))
  · simp only [WithLp.neg_fst, WithLp.neg_snd, inner_neg_right]
    ring
  · rw [ae_iff]
    simp only [not_not]
    have h1 := toSphere_setOf_wedgeFun_eq_zero_of_le (hG r u.pt) (hG2 r u.pt)
      (hEF r _ _ u.vec_mem) u.vec_ne_zero
    simp only [wedgeFun, starProjection_fiber] at h1
    exact h1

/-- Equipartitions by spherical wedges, with the number `ι_k(E 1, …, E k)`: the largest `j` such
that `e_k ^ j` is not in the ideal of the bundles. -/
theorem exists_wedges_of_le_bundleIota [Nonempty X] (hk : 0 < k) (hn : ∀ r, 0 < n r)
    (hG : ∀ r x, (G r).fiber x ≤ F.fiber x) (hG2 : ∀ r x, 2 ≤ finrank ℝ ((G r).fiber x))
    (hEF : ∀ r x, ∀ v ∈ (E r).fiber x, v.snd ∈ F.fiber x) (hE : ∀ r, (E r).HasRank (n r))
    (h : j ≤ bundleIota hE) (φ : Fin j → C(F.Sph, ℝ)) :
    ∃ b, ∃ v : Fin k → WithLp 2 (ℝ × V), (∀ r, v r ∈ (E r).fiber b ∧ ‖v r‖ = 1) ∧
      ∀ i (ε : Fin k → ℤˣ), wedgeIntegral (φ i) b (fun r => (G r).fiber b) v ε =
        1 / 2 ^ k * sphereIntegral (φ i) b :=
  exists_wedges_of_notMem hG hG2 hEF hE ((le_bundleIota_iff hE hk hn).1 h) φ

/-- **Equipartitions by caps** (P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass
assignments*, Doc. Math. 30 (2025), Section 9). Let `F` be a vector bundle over `X` with fibres of
dimension at least `2`, and let `E r` be a subbundle of rank `n r` of `ℝ ⊕ F`. If the power
`e_k ^ j` of the product of the nonzero linear forms in `x₁, …, x_k` is not in the ideal
`(∑_s w_{n_r - s}(E r) x_r ^ s : 1 ≤ r ≤ k)` of `H*(X; 𝔽₂)[x₁, …, x_k]`, then for `j` continuous
functions on the sphere bundle of `F` there are a point `b` and unit vectors `(t r, w r) ∈ (E r)_b`
such that for each function the integrals over the `2 ^ k` intersections of the open caps
`{z ∈ S(F_b) | ± (t r + ⟪z, w r⟫) > 0}` are equal. -/
theorem exists_caps_of_notMem (hF2 : ∀ x, 2 ≤ finrank ℝ (F.fiber x))
    (hEF : ∀ r x, ∀ v ∈ (E r).fiber x, v.snd ∈ F.fiber x) (hE : ∀ r, (E r).HasRank (n r))
    (h : eulerForm k (HRing X) ^ j ∉ swIdeal hE) (φ : Fin j → C(F.Sph, ℝ)) :
    ∃ b, ∃ v : Fin k → WithLp 2 (ℝ × V), (∀ r, v r ∈ (E r).fiber b ∧ ‖v r‖ = 1) ∧
      ∀ i (ε : Fin k → ℤˣ), capIntegral (φ i) b v ε = 1 / 2 ^ k * sphereIntegral (φ i) b := by
  obtain ⟨b, v, hv, hφ⟩ := exists_wedges_of_notMem (G := fun _ => F) (fun _ _ => le_rfl)
    (fun _ => hF2) hEF hE h φ
  exact ⟨b, v, hv, fun i ε => by rw [capIntegral_eq_wedgeIntegral, hφ i ε]⟩

/-- Equipartitions by caps, with the number `ι_k(E 1, …, E k)`. -/
theorem exists_caps_of_le_bundleIota [Nonempty X] (hk : 0 < k) (hn : ∀ r, 0 < n r)
    (hF2 : ∀ x, 2 ≤ finrank ℝ (F.fiber x))
    (hEF : ∀ r x, ∀ v ∈ (E r).fiber x, v.snd ∈ F.fiber x) (hE : ∀ r, (E r).HasRank (n r))
    (h : j ≤ bundleIota hE) (φ : Fin j → C(F.Sph, ℝ)) :
    ∃ b, ∃ v : Fin k → WithLp 2 (ℝ × V), (∀ r, v r ∈ (E r).fiber b ∧ ‖v r‖ = 1) ∧
      ∀ i (ε : Fin k → ℤˣ), capIntegral (φ i) b v ε = 1 / 2 ^ k * sphereIntegral (φ i) b :=
  exists_caps_of_notMem hF2 hEF hE ((le_bundleIota_iff hE hk hn).1 h) φ

end TopComb.MassAssignments
