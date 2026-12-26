module

public import TopComb.Cohomology.Projective.ProductAxes
public import TopComb.Cohomology.Projective.Segre
public import TopComb.IndexClasses.ProjectiveSeries
public import TauCeti.Analysis.InnerProductSpace.PiL2
import all TopComb.Cohomology.Projective.ProductAxes
import all TopComb.Cohomology.Projective.Segre

@[expose] public section

/-!
# Tensor powers of lines

For a set `S ⊆ {1, …, r}` let `f_S : ℂPᵐ → ℂPᴹ`, `M + 1 = (m + 1)ʳ`, be the map that takes the line
of `u` to the line of the tensor product with the factor `u` at the places of `S` and with a fixed
basis vector at the other places. Then `f_S^* t = |S| · y` for the Euler class `t` of the
tautological line bundle, where `y` is the Euler class of the tautological line bundle of `ℂPᵐ` up
to the sign (`TopComb.IndexClasses.absPull_tensorLine`).
-/

noncomputable section

open Set Function Topology Module Filter
open TopComb.FramedManifolds TopComb.BaseBordism TopComb.Geometry TauCeti
open scoped InnerProductSpace LinearAlgebra.Projectivization unitInterval

namespace TopComb.IndexClasses

section Sign

variable {K K' E E' : Type} [TopologicalSpace K] [TopologicalSpace K'] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Euler classes and isomorphisms** over a map, up to the sign. -/
theorem euler_eq_or_eq_neg [PathConnectedSpace K] {ξ : OrBundle K} {η : OrBundle K'}
    {f : C(K, K')} (M : FibreIso ξ.P η.P f) {x : AbsH ℝ K' η.rk} (hx : x = η.euler)
    (h : ξ.rk = η.rk) : absPull f η.rk x = h ▸ ξ.euler ∨ absPull f η.rk x = h ▸ -ξ.euler := by
  subst hx
  have h₁ : absPull f η.rk η.euler = absPull ξ.zeroSec η.rk
      (toAbs ξ.T₀ η.rk (pairPull M.tot M.mapsTo_tot η.rk η.Θ)) := by
    rw [toAbs_pairPull]
    refine (absPull_absPull f η.zeroSec _ _).trans ?_
    refine Eq.trans ?_ (absPull_absPull ξ.zeroSec M.tot _ _).symm
    refine congrArg (fun g ↦ absPull g η.rk (toAbs η.T₀ η.rk η.Θ)) (ContinuousMap.ext fun x ↦ ?_)
    exact Tot.ext rfl (map_zero (M.T x)).symm
  have hu := (η.back M ξ.idem ξ.exists_bound).unit
  rw [h₁]
  change (∀ x, IsUnitClass (fibreClass ξ.idem (pairPull M.tot M.mapsTo_tot η.rk η.Θ) x)) at hu
  generalize pairPull M.tot M.mapsTo_tot η.rk η.Θ = Θ' at hu ⊢
  clear h₁ M
  generalize η.rk = q at h Θ' ⊢
  subst h
  rcases ξ.eq_or_eq_neg_of_unit hu with rfl | rfl
  · exact .inl rfl
  · refine .inr ?_
    change _ = -absPull ξ.zeroSec ξ.rk (toAbs ξ.T₀ ξ.rk ξ.Θ)
    rw [← map_neg, ← map_neg]

end Sign

section Isometry

variable {m M : ℕ} {A : ComplexEuclidean (m + 1) →L[ℂ] ComplexEuclidean (M + 1)}
  (hA : ∀ u v, ⟪A u, A v⟫_ℂ = ⟪u, v⟫_ℂ) {f : C(ComplexLines (m + 1), ComplexLines (M + 1))}
  (hf : ∀ u (h : u ≠ 0) (h' : A u ≠ 0), f (.mk ℂ u h) = .mk ℂ (A u) h')

include hA hf in
/-- The projections onto the lines of an isometric embedding. -/
theorem lineProj_of_isometry (L : ComplexLines (m + 1)) (v : ComplexEuclidean (M + 1)) :
    lineProj _ (f L) v = A (lineProj _ L (ContinuousLinearMap.adjoint A v)) := by
  obtain ⟨u, h, hu, rfl⟩ := exists_unit L
  have hu' : ‖A u‖ = 1 := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hA, ← norm_eq_sqrt_re_inner, hu]
  have h₀ : A u ≠ 0 := fun h ↦ by rw [h, norm_zero] at hu'; exact zero_ne_one hu'
  rw [hf u h h₀, lineProj_mk hu', lineProj_mk hu, ContinuousLinearMap.adjoint_inner_right, map_smul]

/-- The isomorphism of the tautological bundles over the map of an isometric embedding. -/
def isoOfIsometry {K' : Type} [TopologicalSpace K'] {g : C(ComplexLines (m + 1), K')}
    {Q : C(K', ComplexEuclidean (M + 1) →L[ℂ] ComplexEuclidean (M + 1))}
    (h : ∀ L, Q (g L) = lineProj _ (f L)) :
    FibreIso (realFam (lineProj (m + 1))) (realFam Q) g where
  T := .const _ (A.restrictScalars ℝ)
  T' := .const _ ((ContinuousLinearMap.adjoint A).restrictScalars ℝ)
  proj_apply L v := (congrArg (fun T : _ →L[ℂ] ComplexEuclidean (M + 1) ↦ T v) (h L)).trans
    (lineProj_of_isometry hA hf L v)
  inv_apply _ v _ := ext_inner_left ℂ fun w ↦
    (ContinuousLinearMap.adjoint_inner_right A w _).trans (hA w v)
  bounded := ⟨‖(ContinuousLinearMap.adjoint A).restrictScalars ℝ‖, fun _ ↦ le_rfl⟩

include hA hf in
/-- The Euler class of the tautological bundle pulls back to the Euler class up to the sign. -/
theorem absPull_tautClass :
    absPull f 2 (tautClass M) = tautClass m ∨ absPull f 2 (tautClass M) = -tautClass m :=
  euler_eq_or_eq_neg (ξ := taut m) (η := taut M) (isoOfIsometry hA hf fun _ ↦ rfl) rfl rfl

/-- A series in the Euler class whose odd coefficients are zero does not depend on the sign. -/
theorem hasSeries_of_eq_or_neg {K : Type} [TopologicalSpace K] {a : ∀ d, AbsH ℝ K d}
    {x y : AbsH ℝ K 2} (h : x = y ∨ x = -y) {F : PowerSeries ℝ}
    (hF : ∀ k, Odd k → PowerSeries.coeff k F = 0) (hs : HasSeries a x F) : HasSeries a y F := by
  intro k
  rw [hs k]
  rcases h with rfl | rfl
  · rfl
  · rw [← neg_one_smul ℝ, cupPow_smul]
    rcases Nat.even_or_odd k with hk | hk
    · rw [hk.neg_one_pow, one_smul]
    · rw [hF k hk, zero_smul, zero_smul]

/-- **One series for all dimensions** at most `M`. -/
theorem hasSeries_of_le (h : m ≤ M) {F : PowerSeries ℝ}
    (hF : ∀ k, Odd k → PowerSeries.coeff k F = 0)
    (hs : HasSeries (ccls (lineProj (M + 1)) isIdempotentElem_lineProj) (tautClass M) F) :
    HasSeries (ccls (lineProj (m + 1)) isIdempotentElem_lineProj) (tautClass m) F := by
  obtain ⟨L⟩ : Nonempty (ComplexEuclidean (m + 1) →ₗᵢ[ℂ] ComplexEuclidean (M + 1)) :=
    EuclideanSpace.nonempty_linearIsometry_iff_finrank_le.2 (by simpa using h)
  let f : C(ComplexLines (m + 1), ComplexLines (M + 1)) :=
    ⟨_, Projectivization.continuous_map L.injective L.continuous⟩
  have hA (u v) : ⟪L.toContinuousLinearMap u, L.toContinuousLinearMap v⟫_ℂ = ⟪u, v⟫_ℂ :=
    L.inner_map_map u v
  have hf (u) (h : u ≠ 0) (h' : L.toContinuousLinearMap u ≠ 0) :
      f (.mk ℂ u h) = .mk ℂ (L.toContinuousLinearMap u) h' := rfl
  refine hasSeries_of_eq_or_neg (absPull_tautClass hA hf) hF fun k ↦ ?_
  rw [ccls_eq_of_iso isIdempotentElem_lineProj (Q := (lineProj (M + 1)).comp f)
    (fun _ ↦ isIdempotentElem_lineProj _) (isoOfIsometry hA hf fun _ ↦ rfl),
    ccls_comp isIdempotentElem_lineProj, hs k, map_smul, absPull_cupPow]

end Isometry

variable {m r : ℕ}

/-- The dimension of the tensor power, minus one. -/
def tdim (m r : ℕ) : ℕ := (m + 1) ^ r - 1

/-- The numbering of the coordinates of the tensor power. -/
def tidx (m r : ℕ) : (Fin r → Fin (m + 1)) ≃ Fin (tdim m r + 1) :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, tdim, Nat.sub_add_cancel]
    exact Nat.one_le_pow _ _ (Nat.succ_pos m))

/-- The tensor power in euclidean coordinates. -/
def tequiv (m r : ℕ) : Segre.TensorCoords (m + 1) r ≃L[ℂ] ComplexEuclidean (tdim m r + 1) :=
  ((LinearEquiv.funCongrLeft ℂ ℂ (tidx m r).symm).trans
    (WithLp.linearEquiv 2 ℂ (Fin (tdim m r + 1) → ℂ)).symm).toContinuousLinearEquiv

/-- **The tensor product** of vectors, in euclidean coordinates. -/
def tens (v : Fin r → ComplexEuclidean (m + 1)) : ComplexEuclidean (tdim m r + 1) :=
  WithLp.toLp 2 fun j ↦ ∏ i, v i ((tidx m r).symm j i)

theorem tens_eq (v : Fin r → ComplexEuclidean (m + 1)) : tens v = tequiv m r (Segre.tensor v) := by
  exact PiLp.ext fun _ ↦ rfl

theorem tens_apply (v : Fin r → ComplexEuclidean (m + 1)) (J : Fin r → Fin (m + 1)) :
    tens v (tidx m r J) = ∏ i, v i (J i) := by
  change ∏ i, v i ((tidx m r).symm (tidx m r J) i) = _
  rw [Equiv.symm_apply_apply]

theorem tens_ne {v : Fin r → ComplexEuclidean (m + 1)} (h : ∀ i, v i ≠ 0) : tens v ≠ 0 :=
  tens_eq v ▸ (map_ne_zero_iff _ (tequiv m r).injective).2 (Segre.tensor_ne v h)

theorem inner_tens (v w : Fin r → ComplexEuclidean (m + 1)) :
    ⟪tens v, tens w⟫_ℂ = ∏ i, ⟪v i, w i⟫_ℂ := by
  simp_rw [PiLp.inner_apply]
  rw [← (tidx m r).sum_comp, Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  simp_rw [tens_apply]
  simp [Finset.prod_mul_distrib]

/-- The factors: `u` at the places of `S` and the basis vector at the other places. -/
def legs (S : Finset (Fin r)) (u : ComplexEuclidean (m + 1)) (i : Fin r) :
    ComplexEuclidean (m + 1) := if i ∈ S then u else bas 0

theorem legs_ne (S : Finset (Fin r)) {u : ComplexEuclidean (m + 1)} (hu : u ≠ 0) (i : Fin r) :
    legs S u i ≠ 0 := by
  rw [legs]
  split_ifs
  · exact hu
  · exact fun h ↦ one_ne_zero (α := ℂ) (by simpa using congrArg (fun v ↦ v 0) h)

theorem inner_tens_legs (S : Finset (Fin r)) {u : ComplexEuclidean (m + 1)} (hu : ‖u‖ = 1) :
    ⟪tens (legs S u), tens (legs S u)⟫_ℂ = 1 := by
  rw [inner_tens]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [legs]
  split_ifs
  · rw [inner_self_eq_norm_sq_to_K, hu]; simp
  · simp

theorem tens_legs_smul (S : Finset (Fin r)) (c : ℂ) (u : ComplexEuclidean (m + 1)) :
    tens (legs S (c • u)) = c ^ S.card • tens (legs S u) := by
  have h : Segre.tensor (legs S (c • u)) = c ^ S.card • Segre.tensor (legs S u) := funext fun J ↦ by
    change ∏ i, legs S (c • u) i (J i) = c ^ S.card * ∏ i, legs S u i (J i)
    rw [← Finset.prod_const, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S),
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S) fun i ↦ legs S u i (J i),
      ← mul_assoc, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.prod_mul_distrib]
    congr 1
    · exact Finset.prod_congr rfl fun i hi ↦ by rw [legs, legs, ite_eq_left hi, ite_eq_left hi]; rfl
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [legs, legs, ite_eq_right (Finset.mem_filter.1 hi).2,
        ite_eq_right (Finset.mem_filter.1 hi).2]
  rw [tens_eq, h, map_smul, ← tens_eq]

/-- The tensor product of lines. -/
def tensorPoint (m r : ℕ) : C(Fin r → ComplexLines (m + 1), ComplexLines (tdim m r + 1)) :=
  (⟨Projectivization.map (tequiv m r).toLinearMap (tequiv m r).injective,
    Projectivization.continuous_map (tequiv m r).injective (tequiv m r).continuous⟩ : C(_, _)).comp
    ⟨Segre.point, Segre.continuous_point⟩

/-- **The line of the tensor product** with the factor `L` at the places of `S`. -/
def tensorLine (m : ℕ) (S : Finset (Fin r)) :
    C(ComplexLines (m + 1), ComplexLines (tdim m r + 1)) :=
  (tensorPoint m r).comp ⟨fun L i ↦ if i ∈ S then L else axisLine 0, continuous_pi fun i ↦ by
    split_ifs <;> fun_prop⟩

theorem tensorLine_mk (S : Finset (Fin r)) {u : ComplexEuclidean (m + 1)} (hu : u ≠ 0) :
    tensorLine m S (.mk ℂ u hu) = .mk ℂ (tens (legs S u)) (tens_ne (legs_ne S hu)) := by
  have h : (fun i ↦ if i ∈ S then Projectivization.mk ℂ u hu else axisLine 0) =
      fun i ↦ .mk ℂ (legs S u i) (legs_ne S hu i) := funext fun i ↦ by
    by_cases hi : i ∈ S
    · simp only [legs, hi, ite_true]
    · simp only [legs, hi, ite_false]
      rfl
  change Projectivization.map _ (tequiv m r).injective (Segre.point fun i ↦
    if i ∈ S then Projectivization.mk ℂ u hu else axisLine 0) = _
  rw [h, Segre.point_mk]
  rfl

/-- The line of `u` at one place. -/
def oneLeg (m : ℕ) (i : Fin r) :
    ComplexEuclidean (m + 1) →L[ℂ] ComplexEuclidean (tdim m r + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ tens (legs {i} u)
      map_add' := fun u v ↦ by
        refine PiLp.ext fun j ↦ ?_
        obtain ⟨J, rfl⟩ := (tidx m r).surjective j
        rw [PiLp.add_apply, tens_apply, tens_apply, tens_apply]
        simp_rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        have h (w : ComplexEuclidean (m + 1)) : ∏ k ∈ Finset.univ.erase i, legs {i} w k (J k) =
            ∏ k ∈ Finset.univ.erase i, (bas 0 : ComplexEuclidean (m + 1)) (J k) :=
          Finset.prod_congr rfl fun k hk ↦ by
            rw [legs, ite_eq_right (by simpa using (Finset.mem_erase.1 hk).1)]
        rw [h, h, h, ← add_mul]
        simp [legs]
      map_smul' := fun c u ↦ by
        rw [tens_legs_smul, Finset.card_singleton, pow_one]
        rfl }

theorem inner_oneLeg (i : Fin r) (u v : ComplexEuclidean (m + 1)) :
    ⟪oneLeg m i u, oneLeg m i v⟫_ℂ = ⟪u, v⟫_ℂ := by
  change ⟪tens (legs {i} u), tens (legs {i} v)⟫_ℂ = _
  rw [inner_tens, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    Finset.prod_eq_one fun k hk ↦ ?_]
  · simp [legs]
  · simp [legs, (Finset.mem_erase.1 hk).1]

theorem tensorLine_singleton_mk (i : Fin r) {u : ComplexEuclidean (m + 1)} (hu : u ≠ 0)
    (h : oneLeg m i u ≠ 0) : tensorLine m {i} (.mk ℂ u hu) = .mk ℂ (oneLeg m i u) h :=
  tensorLine_mk {i} hu

/-- **All places give the same map** up to homotopy. -/
theorem homotopic_tensorLine (i j : Fin r) :
    (tensorLine m {i}).Homotopic (tensorLine m {j}) := by
  have : Nonempty (ComplexLines (tdim m r + 1)) := ⟨axisLine 0⟩
  refine Segre.homotopic_linear (ContinuousMap.id _) (fun p ↦ p.rep) Projectivization.rep_ne_zero
    (fun p ↦ p.mk_rep.symm) (oneLeg m i) (oneLeg m j) (fun t p he ↦ p.rep_ne_zero ?_)
    (fun p h ↦ ?_) fun p h ↦ ?_
  · have key (k : Fin r) (J : Fin r → Fin (m + 1)) :
        oneLeg m k p.rep (tidx m r J) = ∏ l, legs {k} p.rep l (J l) := tens_apply _ _
    have hJ (J : Fin r → Fin (m + 1)) : (1 - (t.val : ℂ)) * ∏ l, legs {i} p.rep l (J l) +
        (t.val : ℂ) * ∏ l, legs {j} p.rep l (J l) = 0 := by
      rw [← key, ← key]
      exact congrArg (fun v : ComplexEuclidean _ ↦ v (tidx m r J)) he
    have h₁ (k l : Fin r) (a : Fin (m + 1)) (ha : a ≠ 0) :
        ∏ q, legs {k} p.rep q (Pi.single (M := fun _ ↦ Fin (m + 1)) l a q) =
          if k = l then p.rep a else 0 := by
      split_ifs with h
      · subst h
        rw [Finset.prod_eq_single k _ (by simp)]
        · simp [legs]
        · intro q _ hq
          simp [legs, hq]
      · refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
        simp [legs, ne_comm.1 h, ha]
    have h₀ : p.rep 0 = 0 := by
      have h (k : Fin r) : ∏ l, legs {k} p.rep l ((0 : Fin r → Fin (m + 1)) l) = p.rep 0 := by
        rw [Finset.prod_eq_single k _ (by simp)]
        · simp [legs]
        · intro q _ hq
          simp [legs, hq]
      have := hJ 0
      rw [h, h] at this
      linear_combination this
    ext a
    change p.rep a = 0
    rcases eq_or_ne a 0 with rfl | ha
    · exact h₀
    have h₂ := hJ (Pi.single i a)
    have h₃ := hJ (Pi.single j a)
    rw [h₁ _ _ _ ha, h₁ _ _ _ ha] at h₂ h₃
    by_cases hij : i = j
    · subst hij
      simp only [ite_true] at h₂
      linear_combination h₂
    · rw [ite_eq_left rfl, ite_eq_right (Ne.symm hij)] at h₂
      rw [ite_eq_left rfl, ite_eq_right hij] at h₃
      linear_combination h₂ + h₃
  · rw [← tensorLine_singleton_mk i p.rep_ne_zero h, p.mk_rep]
  · rw [← tensorLine_singleton_mk j p.rep_ne_zero h, p.mk_rep]

/-- The pullback of the Euler class at one place. -/
theorem absPull_tensorLine_singleton (i : Fin r) :
    absPull (tensorLine m {i}) 2 (tautClass (tdim m r)) = tautClass m ∨
      absPull (tensorLine m {i}) 2 (tautClass (tdim m r)) = -tautClass m :=
  absPull_tautClass (inner_oneLeg i) fun _ h h' ↦ tensorLine_singleton_mk i h h'

theorem simplyConnectedSpace_lines (hm : m ≠ 0) : SimplyConnectedSpace (ComplexLines (m + 1)) := by
  have := complex_grassmannian_simply_connected (r := 1) (n := m + 1) (by omega)
  exact (euclideanLinesHomeomorph (m + 1)).toHomotopyEquiv.simplyConnectedSpace

/-- Degree two classes on powers, with real coefficients. -/
theorem absPull_eq_sum_axes {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] (b : X)
    (a : AbsH ℝ (Fin r → X) 2) :
    a = ∑ i, absPull (ContinuousMap.eval i) 2 (absPull (axisMap b i) 2 a) := by
  refine bijective_toInt.1 ((degree_two_axis_sum b _ (toInt 2 a)).trans ?_)
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [toInt_absPull, toInt_absPull]
  rfl

/-- **The class of a tensor power** is the multiple of the class of one factor. -/
theorem absPull_tensorLine (hm : m ≠ 0) (S : Finset (Fin r)) (i₀ : Fin r)
    (t : AbsH ℝ (ComplexLines (tdim m r + 1)) 2) :
    absPull (tensorLine m S) 2 t = (S.card : ℝ) • absPull (tensorLine m {i₀}) 2 t := by
  have := simplyConnectedSpace_lines hm
  let g (S : Finset (Fin r)) : C(ComplexLines (m + 1), Fin r → ComplexLines (m + 1)) :=
    ⟨fun L i ↦ if i ∈ S then L else axisLine 0, continuous_pi fun i ↦ by split_ifs <;> fun_prop⟩
  have h₁ : absPull (tensorLine m S) 2 t = absPull (g S) 2 (absPull (tensorPoint m r) 2 t) :=
    (absPull_absPull _ _ _ _).symm
  have h₂ (i : Fin r) : absPull (axisMap (axisLine 0) i) 2 (absPull (tensorPoint m r) 2 t) =
      absPull (tensorLine m {i₀}) 2 t := by
    rw [← absPull_eq_of_homotopy (homotopic_tensorLine i i₀).some]
    refine (absPull_absPull _ _ _ _).trans (congrArg (fun f ↦ absPull f 2 t) ?_)
    refine congrArg (tensorPoint m r).comp (ContinuousMap.ext fun L ↦ funext fun j ↦ ?_)
    simp [axisMap]
  rw [h₁, absPull_eq_sum_axes (axisLine 0) (absPull (tensorPoint m r) 2 t), map_sum]
  simp_rw [h₂]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S), Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.sum_congr rfl fun i hi ↦ ?_, Finset.sum_const, Finset.sum_eq_zero,
    add_zero, Nat.cast_smul_eq_nsmul]
  · intro i hi
    rw [absPull_absPull]
    refine Eq.trans (congrArg (fun f ↦ absPull f 2 _) ?_)
      (absPull_const_eq_zero (axisLine 0 : ComplexLines (m + 1)) two_pos _)
    exact ContinuousMap.ext fun L ↦ ite_eq_right (Finset.mem_filter.1 hi).2
  · rw [absPull_absPull]
    refine Eq.trans (congrArg (fun f ↦ absPull f 2 _) ?_) (absPull_id _ _)
    exact ContinuousMap.ext fun L ↦ ite_eq_left hi

end TopComb.IndexClasses
