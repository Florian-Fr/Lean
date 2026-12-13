module

public import TopComb.Index.Sphere
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

/-!
# The join of two antipodal spheres

The map `SphereJoin.map` sends `(x, y, t)` to
`(sqrt (1 - t) • x, sqrt t • y)` in an orthogonal decomposition of Euclidean space.
It is an equivariant quotient map onto the sphere of dimension `a + b + 1`.
Its fibers identify the unused sphere coordinate at each endpoint.

`coindexGE_of_sphereJoin` descends a continuous equivariant map on these parameters.
This is the sphere-join construction used in the index and coindex inequalities for joins;
see J. Matoušek, *Using the Borsuk–Ulam Theorem*, Proposition 5.3.2(iii), and
Proposition 3.1(3) of arXiv:2012.15372 for the coindex argument.
-/

noncomputable section

open Set Topology
open scoped NNReal

namespace TopComb.SphereJoin

open Examples

/-- The interval coordinate of a join. -/
abbrev Interval := Set.Icc (0 : ℝ) 1

/-- Parameters for the join of an antipodal `a`-sphere and an antipodal `b`-sphere. -/
abbrev Domain (a b : ℕ) := Sphere a × Sphere b × Interval

/-- Simultaneous antipodal action on the two sphere factors. -/
def flip {a b : ℕ} (p : Domain a b) : Domain a b :=
  (-p.1, -p.2.1, p.2.2)

private theorem unit {n : ℕ} (x : Sphere n) : ‖x.val‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using x.property

/-- Orthogonal splitting into the two sphere-coordinate blocks. -/
def splitLp (a b : ℕ) :
    EuclideanSpace ℝ (Fin (a + b + 1 + 1)) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (a + 1)) × EuclideanSpace ℝ (Fin (b + 1))) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    ((finSumFinEquiv (m := a + 1) (n := b + 1)).trans
      (finCongr (show (a + 1) + (b + 1) = a + b + 1 + 1 by omega))).symm).trans
    (PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2
      (fun _ : Fin (a + 1) ⊕ Fin (b + 1) => ℝ))

/-- The same block splitting, with the usual product topology. -/
def split (a b : ℕ) :
    EuclideanSpace ℝ (Fin (a + b + 1 + 1)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (a + 1)) × EuclideanSpace ℝ (Fin (b + 1)) :=
  (splitLp a b).toContinuousLinearEquiv.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)

theorem split_norm_sq (a b : ℕ) (u : EuclideanSpace ℝ (Fin (a + b + 1 + 1))) :
    ‖u‖ ^ 2 = ‖(split a b u).1‖ ^ 2 + ‖(split a b u).2‖ ^ 2 := by
  have h := WithLp.prod_norm_sq_eq_of_L2 (splitLp a b u)
  rw [(splitLp a b).norm_map] at h
  exact h

/-- The ambient Euclidean vector of the round join parametrization. -/
def vector {a b : ℕ} (p : Domain a b) :
    EuclideanSpace ℝ (Fin (a + b + 1 + 1)) :=
  (split a b).symm
    (Real.sqrt (1 - p.2.2.val) • p.1.val, Real.sqrt p.2.2.val • p.2.1.val)

theorem vector_unit {a b : ℕ} (p : Domain a b) : ‖vector p‖ = 1 := by
  have h0 := p.2.2.property.1
  have h1 := p.2.2.property.2
  have hsum := split_norm_sq a b (vector p)
  rw [show split a b (vector p) =
      (Real.sqrt (1 - p.2.2.val) • p.1.val, Real.sqrt p.2.2.val • p.2.1.val) from
    (split a b).apply_symm_apply _] at hsum
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    unit, mul_one, Real.sq_sqrt (sub_nonneg.mpr h1), Real.sq_sqrt h0,
    sub_add_cancel] at hsum
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hsum.trans (one_pow _).symm)

/-- The standard round parametrization of the join of two spheres. The squared norm of
the second block is the interval parameter. -/
def map {a b : ℕ} (p : Domain a b) : Sphere (a + b + 1) :=
  ⟨vector p, by simpa using vector_unit p⟩

theorem continuous_map (a b : ℕ) : Continuous (@map a b) := by
  apply Continuous.subtype_mk
  apply (split a b).symm.continuous.comp
  exact ((Real.continuous_sqrt.comp (continuous_const.sub (continuous_subtype_val.comp
    continuous_snd.snd))).smul (continuous_subtype_val.comp continuous_fst)).prodMk
    ((Real.continuous_sqrt.comp (continuous_subtype_val.comp continuous_snd.snd)).smul
      (continuous_subtype_val.comp continuous_snd.fst))

theorem map_flip {a b : ℕ} (p : Domain a b) : map (flip p) = -map p := by
  apply Subtype.ext
  change vector (flip p) = -vector p
  simp only [vector, flip, coe_neg_sphere, smul_neg]
  rw [← map_neg]
  rfl

theorem map_zero {a b : ℕ} (x : Sphere a) (y y' : Sphere b)
    (t : Interval) (ht : t.val = 0) : map (x, y, t) = map (x, y', t) := by
  apply Subtype.ext
  simp [map, vector, ht]

theorem map_one {a b : ℕ} (x x' : Sphere a) (y : Sphere b)
    (t : Interval) (ht : t.val = 1) : map (x, y, t) = map (x', y, t) := by
  apply Subtype.ext
  simp [map, vector, ht]

private theorem exists_direction {n : ℕ} (u : EuclideanSpace ℝ (Fin (n + 1))) :
    ∃ x : Sphere n, ‖u‖ • x.val = u := by
  by_cases h : u = 0
  · obtain ⟨x⟩ := sphere_nonempty n
    exact ⟨x, by simp [h]⟩
  · have hn : 0 < ‖u‖ := norm_pos_iff.mpr h
    let x : Sphere n := ⟨‖u‖⁻¹ • u, by simp [norm_smul, hn.ne']⟩
    exact ⟨x, by simp [x, smul_smul, hn.ne']⟩

theorem map_surjective (a b : ℕ) : Function.Surjective (@map a b) := by
  intro u
  let v := (split a b u.val).1
  let w := (split a b u.val).2
  have hnorm : ‖v‖ ^ 2 + ‖w‖ ^ 2 = 1 := by
    rw [← split_norm_sq a b u.val, unit, one_pow]
  obtain ⟨x, hx⟩ := exists_direction v
  obtain ⟨y, hy⟩ := exists_direction w
  let t : Interval := ⟨‖w‖ ^ 2, sq_nonneg _, by nlinarith [sq_nonneg ‖v‖]⟩
  refine ⟨(x, y, t), Subtype.ext ?_⟩
  apply (split a b).injective
  have ht : 1 - t.val = ‖v‖ ^ 2 := by change 1 - ‖w‖ ^ 2 = _; linarith
  change split a b ((split a b).symm
      (Real.sqrt (1 - t.val) • x.val, Real.sqrt t.val • y.val)) = split a b u.val
  rw [(split a b).apply_symm_apply, ht, Real.sqrt_sq (norm_nonneg v)]
  change (‖v‖ • x.val, Real.sqrt (‖w‖ ^ 2) • y.val) = (v, w)
  rw [Real.sqrt_sq (norm_nonneg w), hx, hy]

/-- Equality in the sphere determines the interval parameter and every noncollapsed
sphere coordinate. -/
theorem parameters_of_eq {a b : ℕ} {p q : Domain a b} (h : map p = map q) :
    (p.2.2 : ℝ) = q.2.2 ∧
      (p.2.2.val < 1 → p.1 = q.1) ∧ (0 < p.2.2.val → p.2.1 = q.2.1) := by
  have hu := congrArg (fun x : Sphere (a + b + 1) => split a b x.val) h
  change split a b (vector p) = split a b (vector q) at hu
  simp only [vector, ContinuousLinearEquiv.apply_symm_apply] at hu
  have hv := congrArg Prod.fst hu
  have hw := congrArg Prod.snd hu
  have ht := congrArg (fun x : EuclideanSpace ℝ (Fin (b + 1)) => ‖x‖ ^ 2) hw
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    unit, mul_one, Real.sq_sqrt p.2.2.property.1, Real.sq_sqrt q.2.2.property.1] at ht
  refine ⟨ht, ?_, ?_⟩
  · intro hp
    change Real.sqrt (1 - p.2.2.val) • p.1.val =
      Real.sqrt (1 - q.2.2.val) • q.1.val at hv
    rw [← ht] at hv
    exact Subtype.ext
      (smul_right_injective _ (Real.sqrt_ne_zero'.mpr (sub_pos.mpr hp)) hv)
  · intro hp
    change Real.sqrt p.2.2.val • p.2.1.val = Real.sqrt q.2.2.val • q.2.1.val at hw
    rw [← ht] at hw
    exact Subtype.ext (smul_right_injective _ (Real.sqrt_ne_zero'.mpr hp) hw)

/-- The standard parametrization is a quotient map onto the sphere. -/
theorem isQuotientMap_map (a b : ℕ) : IsQuotientMap (@map a b) :=
  (continuous_map a b).isClosedMap.isQuotientMap
    (continuous_map a b) (map_surjective a b)

end TopComb.SphereJoin

namespace TopComb

open Examples SphereJoin

/-- **Coindex from a join of spheres.** A continuous equivariant map on
`S^a × S^b × [0,1]` that forgets the collapsed coordinate at each endpoint gives coindex at
least `a + b + 1`. This is the sphere-join construction in the proof of
Proposition 3.1(3) of arXiv:2012.15372, for `p = 2`. -/
theorem coindexGE_of_sphereJoin {a b : ℕ} {X : Type*} [TopologicalSpace X] {τ : X → X}
    (F : C(Domain a b, X)) (hflip : ∀ p, F (flip p) = τ (F p))
    (h0 : ∀ x (y y' : Sphere b) (t : Interval), t.val = 0 → F (x, y, t) = F (x, y', t))
    (h1 : ∀ x x' (y : Sphere b) (t : Interval), t.val = 1 → F (x, y, t) = F (x', y, t)) :
    CoindexGE τ (a + b + 1) := by
  let π : C(Domain a b, Sphere (a + b + 1)) := ⟨SphereJoin.map, continuous_map a b⟩
  have hπ : IsQuotientMap π := isQuotientMap_map a b
  have fibers : Function.FactorsThrough F π := by
    rintro ⟨x, y, t⟩ ⟨x', y', t'⟩ h
    obtain ⟨ht, hx, hy⟩ := parameters_of_eq h
    have he : t' = t := Subtype.ext ht.symm
    subst t'
    change t.val < 1 → x = x' at hx
    change 0 < t.val → y = y' at hy
    rcases eq_or_lt_of_le t.2.1 with hzero | hpos
    · rw [hx (by linarith)]
      exact h0 _ _ _ _ hzero.symm
    rcases lt_or_eq_of_le t.2.2 with hlt | hone
    · rw [hx hlt, hy hpos]
    · rw [hy hpos]
      exact h1 _ _ _ _ hone
  let g := hπ.lift F fibers
  have on_map (p : Domain a b) : g (SphereJoin.map p) = F p :=
    ContinuousMap.congr_fun (hπ.lift_comp F fibers) p
  refine ⟨g, ?_⟩
  intro u
  obtain ⟨p, rfl⟩ := map_surjective a b u
  rw [← map_flip, on_map, on_map, hflip]

end TopComb
