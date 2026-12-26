module

public import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
public import TopComb.CellPosets.EmbeddedBalls
public import TopComb.FaceNumbers.SimplicialSphere
public import TopComb.LocalHomology.VertexStar

/-!
# Posets whose lower intervals are spheres

Let `Q` be a finite poset such that for every `q` the order complex of `{p | p < q}` is homeomorphic
to a sphere; the sphere of dimension `-1` is empty and belongs to the minimal elements. A. Björner
proved that `Q` is the poset of the closed cells of a regular CW complex.

* `TopComb.CellPosets.HasSphericalLowerIntervals Q`: the condition on `Q`.
* `TopComb.CellPosets.sphereDim q`: the number `n` such that the order complex of `{p | p < q}` is a
  sphere of dimension `n - 1`. It is strictly monotone, `TopComb.CellPosets.sphereDim_lt`.
* `TopComb.CellPosets.coneMap q`: the closed ball of dimension `sphereDim q` as the cone over the
  order complex of `{p | p < q}` with the apex `q`.
* `TopComb.CellPosets.exists_isRegularCW`: **Björner's theorem.** The realization of the order
  complex of `Q` is a finite regular CW complex whose closed cells are the realizations of the order
  complexes of `{p | p ≤ q}`, and its face poset is `Q`.

## References

* A. Björner, *Posets, regular CW complexes and Bruhat order*, European J. Combin. 5 (1984), 7–16.
-/

@[expose] public section

noncomputable section

open Set Metric Topology Function AbstractSimplicialComplex TauCeti
open TauCeti.AbstractSimplicialComplex (orderComplex mem_orderComplex_iff)
open TopComb.LocalHomology (coordSpace carrier mem_carrier)

universe u

namespace TopComb.CellPosets

/-- **The condition of Björner.** For every `q` the order complex of the elements below `q` is
homeomorphic to a sphere. For `n = 0` the sphere is empty, that is, `q` is minimal. -/
def HasSphericalLowerIntervals (Q : Type*) [PartialOrder Q] : Prop :=
  ∀ q : Q, ∃ n : ℕ, Nonempty ((orderComplex (Iio q)).Realization ≃ₜ
    sphere (0 : EuclideanSpace ℝ (Fin n)) 1)

/-! ### The cone over a sphere -/

section Cone

variable {Q : Type u} [PartialOrder Q] [Fintype Q] {q : Q} {n : ℕ}

/-- The polyhedron of the order complex of a finite poset in coordinates. -/
abbrev Coord (P : Type*) [PartialOrder P] [Fintype P] : Set (P → ℝ) :=
  coordSpace (orderComplex P).toPreAbstractSimplicialComplex

theorem mem_coord_iff {P : Type*} [PartialOrder P] [Fintype P] {f : P → ℝ} : f ∈ Coord P ↔
    (∀ p, 0 ≤ f p) ∧ ∑ p, f p = 1 ∧ ∀ p p', f p ≠ 0 → f p' ≠ 0 → p ≤ p' ∨ p' ≤ p := by
  refine and_congr_right fun h0 => and_congr_right fun h1 => ?_
  change carrier f ∈ orderComplex P ↔ _
  rw [TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff']
  simp only [mem_carrier]
  constructor
  · exact fun h p p' hp hp' => h.2 p hp p' hp'
  · refine fun h => ⟨?_, fun p hp p' hp' => h p p' hp hp'⟩
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have : ∀ p, f p = 0 := fun p => by
      by_contra hp
      exact Finset.notMem_empty p (hne ▸ mem_carrier.mpr hp)
    simp [this] at h1

open Classical in
/-- The extension by zero of a function on the elements below `q`. -/
def extendZero (q : Q) (f : Iio q → ℝ) : Q → ℝ := fun p => if h : p < q then f ⟨p, h⟩ else 0

omit [Fintype Q] in
theorem extendZero_of_lt (f : Iio q → ℝ) {p : Q} (h : p < q) : extendZero q f p = f ⟨p, h⟩ :=
  dite_eq_left h

omit [Fintype Q] in
theorem extendZero_of_not_lt (f : Iio q → ℝ) {p : Q} (h : ¬ p < q) : extendZero q f p = 0 :=
  dite_eq_right h

omit [Fintype Q] in
theorem lt_of_extendZero_ne_zero {f : Iio q → ℝ} {p : Q} (h : extendZero q f p ≠ 0) : p < q := by
  by_contra h'
  exact h (extendZero_of_not_lt f h')

theorem sum_extendZero [Fintype (Iio q)] (f : Iio q → ℝ) : ∑ p, extendZero q f p = ∑ p, f p := by
  classical
  have h1 : ∑ p ∈ Finset.univ.filter (· < q), extendZero q f p = ∑ p, extendZero q f p :=
    Finset.sum_subset (Finset.subset_univ _) fun p _ hp =>
      extendZero_of_not_lt f fun h => hp (by simpa using h)
  rw [← h1, Finset.sum_subtype (p := fun p => p ∈ Iio q) _ (fun p => by simp)]
  exact Finset.sum_congr rfl fun p _ => extendZero_of_lt f p.2

omit [Fintype Q] in
theorem continuous_extendZero : Continuous (extendZero q) := by
  refine continuous_pi fun p => ?_
  by_cases h : p < q
  · simp only [extendZero_of_lt _ h]
    exact continuous_apply _
  · simp only [extendZero_of_not_lt _ h]
    exact continuous_const

theorem extendZero_mem [Fintype (Iio q)] (y : Coord (Iio q)) : extendZero q y.1 ∈ Coord Q := by
  obtain ⟨h0, h1, h2⟩ := mem_coord_iff.mp y.2
  refine mem_coord_iff.mpr ⟨fun p => ?_, (sum_extendZero _).trans h1, fun p p' hp hp' => ?_⟩
  · by_cases h : p < q
    · rw [extendZero_of_lt _ h]
      exact h0 _
    · rw [extendZero_of_not_lt _ h]
  · have h := lt_of_extendZero_ne_zero hp
    have h' := lt_of_extendZero_ne_zero hp'
    rw [extendZero_of_lt _ h] at hp
    rw [extendZero_of_lt _ h'] at hp'
    exact h2 _ _ hp hp'

variable [Fintype (Iio q)] (h : sphere (0 : Fin n → ℝ) 1 ≃ₜ Coord (Iio q))

open Classical in
/-- The radial part of the cone map, homogeneous of degree one. -/
def radial (v : Fin n → ℝ) : Q → ℝ :=
  if hv : ‖‖v‖⁻¹ • v‖ = 1 then ‖v‖ • extendZero q (h ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr hv⟩).1
  else 0

theorem norm_inv_smul {v : Fin n → ℝ} (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := norm_smul_inv_norm hv

omit [Fintype Q] in
theorem radial_of_ne_zero {v : Fin n → ℝ} (hv : v ≠ 0) : radial h v = ‖v‖ • extendZero q
    (h ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr (norm_inv_smul hv)⟩).1 :=
  dite_eq_left (norm_inv_smul hv)

omit [Fintype Q] in
@[simp]
theorem radial_zero : radial h 0 = 0 := by simp [radial]

omit [Fintype Q] in
theorem radial_smul (w : sphere (0 : Fin n → ℝ) 1) {r : ℝ} (hr : 0 ≤ r) :
    radial h (r • w.1) = r • extendZero q (h w).1 := by
  rcases hr.eq_or_lt with rfl | hr
  · simp
  have hw : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
  have hn : ‖r • w.1‖ = r := by rw [norm_smul, hw, mul_one, Real.norm_of_nonneg hr.le]
  have hne : r • w.1 ≠ 0 := by
    rw [← norm_ne_zero_iff, hn]
    exact hr.ne'
  have hw' : (⟨‖r • w.1‖⁻¹ • (r • w.1), mem_sphere_zero_iff_norm.mpr (norm_inv_smul hne)⟩ :
      sphere (0 : Fin n → ℝ) 1) = w := by
    refine Subtype.ext ?_
    change ‖r • w.1‖⁻¹ • (r • w.1) = w.1
    rw [hn, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  rw [radial_of_ne_zero h hne, hw', hn]

/-- Every vector is a multiple of a unit vector, or it is zero. -/
theorem eq_smul_unit {v : Fin n → ℝ} (hv : v ≠ 0) : ∃ w : sphere (0 : Fin n → ℝ) 1, v = ‖v‖ • w.1 :=
  ⟨⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr (norm_inv_smul hv)⟩, by
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]⟩

theorem radial_nonneg (v : Fin n → ℝ) (p : Q) : 0 ≤ radial h v p := by
  by_cases hv : v = 0
  · simp [hv]
  · rw [radial_of_ne_zero h hv]
    exact mul_nonneg (norm_nonneg v) ((mem_coord_iff.mp (extendZero_mem _)).1 p)

theorem sum_radial (v : Fin n → ℝ) : ∑ p, radial h v p = ‖v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  · rw [radial_of_ne_zero h hv]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, (mem_coord_iff.mp (extendZero_mem _)).2.1, mul_one]

theorem radial_le_norm (v : Fin n → ℝ) (p : Q) : radial h v p ≤ ‖v‖ := by
  rw [← sum_radial h v]
  exact Finset.single_le_sum (fun p _ => radial_nonneg h v p) (Finset.mem_univ p)

omit [Fintype Q] in
theorem lt_of_radial_ne_zero {v : Fin n → ℝ} {p : Q} (hp : radial h v p ≠ 0) : p < q := by
  by_cases hv : v = 0
  · simp [hv] at hp
  · rw [radial_of_ne_zero h hv] at hp
    exact lt_of_extendZero_ne_zero (right_ne_zero_of_mul hp)

omit [Fintype Q] in
theorem radial_self (v : Fin n → ℝ) : radial h v q = 0 := by
  by_contra hp
  exact lt_irrefl q (lt_of_radial_ne_zero h hp)

theorem radial_chain {v : Fin n → ℝ} {p p' : Q} (hp : radial h v p ≠ 0) (hp' : radial h v p' ≠ 0) :
    p ≤ p' ∨ p' ≤ p := by
  by_cases hv : v = 0
  · simp [hv] at hp
  · rw [radial_of_ne_zero h hv] at hp hp'
    exact (mem_coord_iff.mp (extendZero_mem _)).2.2 _ _ (right_ne_zero_of_mul hp)
      (right_ne_zero_of_mul hp')

theorem continuous_radial : Continuous (radial h) := by
  refine continuous_iff_continuousAt.mpr fun v => ?_
  by_cases hv : v = 0
  · subst hv
    refine tendsto_pi_nhds.mpr fun p => ?_
    rw [radial_zero]
    refine squeeze_zero (fun v => radial_nonneg h v p) (fun v => radial_le_norm h v p) ?_
    simpa using (continuous_norm (E := Fin n → ℝ)).tendsto 0
  · have ho : IsOpen {v : Fin n → ℝ | v ≠ 0} := isOpen_ne
    refine ContinuousOn.continuousAt (s := {v : Fin n → ℝ | v ≠ 0}) ?_ (ho.mem_nhds hv)
    rw [continuousOn_iff_continuous_domRestrict]
    have hu : Continuous fun v : {v : Fin n → ℝ | v ≠ 0} => (⟨‖v.1‖⁻¹ • v.1,
        mem_sphere_zero_iff_norm.mpr (norm_inv_smul v.2)⟩ : sphere (0 : Fin n → ℝ) 1) :=
      Continuous.subtype_mk ((continuous_subtype_val.norm.inv₀ fun v =>
        norm_ne_zero_iff.mpr v.2).smul
        continuous_subtype_val) _
    refine ((continuous_subtype_val (p := fun v : Fin n → ℝ => v ≠ 0)).norm.smul
      (continuous_extendZero.comp (continuous_subtype_val.comp (h.continuous.comp hu)))).congr ?_
    exact fun v => (radial_of_ne_zero h v.2).symm

open Classical in
/-- **The cone map.** The closed ball is the cone over its boundary sphere. The center goes to the
vertex `q`, and the sphere goes to the order complex of the elements below `q`. -/
def coneMap (v : Fin n → ℝ) : Q → ℝ := radial h v + Pi.single q (1 - ‖v‖)

omit [Fintype Q] in
theorem coneMap_self (v : Fin n → ℝ) : coneMap h v q = 1 - ‖v‖ := by
  simp [coneMap, radial_self]

omit [Fintype Q] in
theorem coneMap_of_ne (v : Fin n → ℝ) {p : Q} (hp : p ≠ q) : coneMap h v p = radial h v p := by
  simp [coneMap, hp]

omit [Fintype Q] in
theorem le_of_coneMap_ne_zero {v : Fin n → ℝ} {p : Q} (hp : coneMap h v p ≠ 0) : p ≤ q := by
  by_cases hpq : p = q
  · exact hpq.le
  · rw [coneMap_of_ne h v hpq] at hp
    exact (lt_of_radial_ne_zero h hp).le

theorem continuous_coneMap : Continuous (coneMap h) := by
  classical
  refine (continuous_radial h).add (continuous_pi fun p => ?_)
  by_cases hp : p = q
  · subst hp
    simp only [Pi.single_eq_same]
    fun_prop
  · simp only [Pi.single_eq_of_ne hp]
    exact continuous_const

theorem coneMap_mem {v : Fin n → ℝ} (hv : ‖v‖ ≤ 1) : coneMap h v ∈ Coord Q := by
  classical
  refine mem_coord_iff.mpr ⟨fun p => ?_, ?_, fun p p' hp hp' => ?_⟩
  · by_cases hp : p = q
    · rw [hp, coneMap_self]
      linarith
    · rw [coneMap_of_ne h v hp]
      exact radial_nonneg h v p
  · simp only [coneMap, Pi.add_apply]
    rw [Finset.sum_add_distrib, sum_radial, Finset.sum_pi_single' q]
    simp
  · by_cases h1 : p = q
    · exact .inr (h1 ▸ le_of_coneMap_ne_zero h hp')
    · by_cases h2 : p' = q
      · exact .inl (h2 ▸ le_of_coneMap_ne_zero h hp)
      · rw [coneMap_of_ne h v h1] at hp
        rw [coneMap_of_ne h v h2] at hp'
        exact radial_chain h hp hp'

omit [Fintype Q] [Fintype (Iio q)] in
theorem extendZero_injective : Injective (extendZero q) := fun f g hfg => funext fun p => by
  have := congrFun hfg p.1
  rwa [extendZero_of_lt f p.2, extendZero_of_lt g p.2] at this

omit [Fintype Q] in
theorem coneMap_injective : Injective (coneMap h) := by
  intro v w hvw
  have hn : ‖v‖ = ‖w‖ := by
    have := congrFun hvw q
    rw [coneMap_self, coneMap_self] at this
    linarith
  have hr : radial h v = radial h w := by
    have h1 := hvw
    rw [coneMap, coneMap, hn] at h1
    exact add_right_cancel h1
  by_cases hv : v = 0
  · rw [hv, norm_zero] at hn
    rw [hv, norm_eq_zero.mp hn.symm]
  · have hv' := norm_ne_zero_iff.mpr hv
    have hw : w ≠ 0 := norm_ne_zero_iff.mp (hn ▸ hv')
    obtain ⟨v₁, hv₁⟩ := eq_smul_unit hv
    obtain ⟨w₁, hw₁⟩ := eq_smul_unit hw
    rw [hv₁, hw₁, radial_smul h _ (norm_nonneg v), radial_smul h _ (norm_nonneg w), ← hn] at hr
    have := h.injective (Subtype.ext (extendZero_injective (smul_right_injective _ hv' hr)))
    rw [hv₁, hw₁, ← hn, this]

/-- The image of the closed ball is the space of the order complex of the elements `p ≤ q`. -/
theorem exists_coneMap_eq {f : Q → ℝ} (hf : f ∈ Coord Q) (hq : ∀ p, f p ≠ 0 → p ≤ q) :
    ∃ v : Fin n → ℝ, ‖v‖ ≤ 1 ∧ coneMap h v = f := by
  classical
  obtain ⟨h0, h1, h2⟩ := mem_coord_iff.mp hf
  have hle : f q ≤ 1 := by
    rw [← h1]
    exact Finset.single_le_sum (fun p _ => h0 p) (Finset.mem_univ q)
  have hsum : f q + ∑ p ∈ Finset.univ.erase q, f p = 1 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ q), h1]
  rcases hle.eq_or_lt with h3 | h3
  · refine ⟨0, by simp, funext fun p => ?_⟩
    by_cases hp : p = q
    · rw [hp, coneMap_self, h3, norm_zero, sub_zero]
    · rw [coneMap_of_ne h 0 hp, radial_zero, Pi.zero_apply]
      rw [h3, add_eq_left] at hsum
      exact ((Finset.sum_eq_zero_iff_of_nonneg fun p _ => h0 p).mp hsum p
        (Finset.mem_erase.mpr ⟨hp, Finset.mem_univ p⟩)).symm
  · have h4 : 0 < 1 - f q := by linarith
    let g : Iio q → ℝ := fun p => (1 - f q)⁻¹ * f p.1
    have hext : (1 - f q) • extendZero q g = f - Pi.single q (f q) := by
      funext p
      rw [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      by_cases hp : p < q
      · rw [extendZero_of_lt g hp, Pi.single_eq_of_ne hp.ne, sub_zero,
          mul_inv_cancel_left₀ h4.ne']
      · rw [extendZero_of_not_lt g hp, mul_zero]
        by_cases hpq : p = q
        · rw [hpq, Pi.single_eq_same, sub_self]
        · rw [Pi.single_eq_of_ne hpq, sub_zero]
          by_contra hfp
          exact hp ((hq p (Ne.symm hfp)).lt_of_ne hpq)
    have hg : g ∈ Coord (Iio q) := by
      refine mem_coord_iff.mpr ⟨fun p => mul_nonneg (inv_nonneg.mpr h4.le) (h0 _), ?_,
        fun p p' hp hp' => h2 p.1 p'.1 (right_ne_zero_of_mul hp) (right_ne_zero_of_mul hp')⟩
      have h5 := congrArg (fun F : Q → ℝ => ∑ p, F p) hext
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_sub_distrib] at h5
      rw [← Finset.mul_sum, sum_extendZero, h1, Finset.sum_pi_single' q] at h5
      simp only [Finset.mem_univ, ite_true] at h5
      exact mul_left_cancel₀ h4.ne' (h5.trans (mul_one _).symm)
    obtain ⟨w, hw⟩ := h.surjective ⟨g, hg⟩
    have hnorm : ‖(1 - f q) • w.1‖ = 1 - f q := by
      rw [norm_smul, mem_sphere_zero_iff_norm.mp w.2, mul_one, Real.norm_of_nonneg h4.le]
    refine ⟨(1 - f q) • w.1, by rw [hnorm]; linarith [h0 q], ?_⟩
    rw [coneMap, radial_smul h w h4.le, hw, hext, hnorm, sub_sub_cancel, sub_add_cancel]

end Cone

/-! ### The dimension of the spheres -/

section Dimension

variable {Q : Type*} [PartialOrder Q] [Finite Q]

/-- The dimensions of the spheres increase. -/
theorem lt_of_homeomorph_spheres {p q : Q} (hpq : p < q) {m n : ℕ}
    (hp : (orderComplex (Iio p)).Realization ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin m)) 1)
    (hq : (orderComplex (Iio q)).Realization ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    m < n := by
  classical
  -- a chain below `p` with `m` elements
  obtain ⟨σ, hσ, hσm⟩ : ∃ σ : Finset (Iio p), IsChain (· ≤ ·) (σ : Set (Iio p)) ∧ σ.card = m := by
    cases m with
    | zero => exact ⟨∅, by simp, rfl⟩
    | succ m =>
      have e := (Nerve.realizationHomeomorph _).symm.trans hp
      obtain ⟨σ, hσ⟩ := exists_mem_of_ne_bot (FaceNumbers.ne_bot_of_homeomorph_sphere e)
      obtain ⟨τ, hτ, -, hc⟩ := PreAbstractSimplicialComplex.isPure_iff.mp
        (FaceNumbers.isPure_of_homeomorph_sphere (Set.toFinite _) e) σ hσ
      exact ⟨τ, (mem_orderComplex_iff.mp hτ).2, hc⟩
  -- with `p` it is a chain below `q`
  let f : Iio p ↪ Iio q := ⟨fun x => ⟨x.1, lt_trans x.2 hpq⟩, fun x y h =>
    Subtype.ext (congrArg (fun z : Iio q => z.1) h)⟩
  have hnot : (⟨p, hpq⟩ : Iio q) ∉ σ.map f := by
    rintro h
    obtain ⟨x, -, hx⟩ := Finset.mem_map.mp h
    exact (ne_of_lt x.2) (congrArg (fun z : Iio q => z.1) hx)
  have hchain : insert ⟨p, hpq⟩ (σ.map f) ∈ orderComplex (Iio q) := by
    refine mem_orderComplex_iff.mpr ⟨Finset.insert_nonempty _ _, ?_⟩
    rw [Finset.coe_insert]
    refine IsChain.insert ?_ fun y hy _ => .inr ?_
    · rintro _ hx _ hy hne
      obtain ⟨x, hx', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
      obtain ⟨y, hy', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
      exact hσ hx' hy' fun h => hne (h ▸ rfl)
    · obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
      exact (show x.1 < p from x.2).le
  have hcard : (insert ⟨p, hpq⟩ (σ.map f)).card = m + 1 := by
    rw [Finset.card_insert_of_notMem hnot, Finset.card_map, hσm]
  cases n with
  | zero =>
    have hx := (hq ((orderComplex (Iio q)).vertex ⟨p, hpq⟩)).2
    rw [mem_sphere_zero_iff_norm, Subsingleton.elim (hq _ : EuclideanSpace ℝ (Fin 0)) 0,
      norm_zero] at hx
    exact absurd hx zero_ne_one
  | succ n =>
    have := FaceNumbers.card_le_of_homeomorph_sphere
      ((Nerve.realizationHomeomorph _).symm.trans hq) hchain
    omega

variable (hQ : HasSphericalLowerIntervals Q)

/-- The number `n` such that the elements below `q` form a sphere of dimension `n - 1`. -/
def sphereDim (q : Q) : ℕ := (hQ q).choose

omit [Finite Q] in
theorem sphereDim_spec (q : Q) : Nonempty ((orderComplex (Iio q)).Realization ≃ₜ
    sphere (0 : EuclideanSpace ℝ (Fin (sphereDim hQ q))) 1) := (hQ q).choose_spec

theorem sphereDim_lt {p q : Q} (h : p < q) : sphereDim hQ p < sphereDim hQ q :=
  lt_of_homeomorph_spheres h (sphereDim_spec hQ p).some (sphereDim_spec hQ q).some

end Dimension

/-! ### Björner's theorem -/

/-- The unit spheres of the Euclidean norm and of the maximum norm are homeomorphic. -/
def sphereNormHomeomorph (n : ℕ) :
    sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ sphere (0 : Fin n → ℝ) 1 :=
  (EuclideanSpace.equiv (Fin n) ℝ).unitBallHomeomorph.subtype fun x => by
    rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm]
    exact ((EuclideanSpace.equiv (Fin n) ℝ).norm_unitBallHomeomorph_eq_one_iff).symm

section Main

variable {Q : Type u} [PartialOrder Q] [Fintype Q] (hQ : HasSphericalLowerIntervals Q)

variable (Q) in
/-- The realization of the order complex in coordinates. -/
def coordHomeomorph : (orderComplex Q).Realization ≃ₜ Coord Q :=
  (Nerve.realizationHomeomorph _).trans (LocalHomology.polyHomeomorphCoordSpace _)

theorem coordHomeomorph_apply (x : (orderComplex Q).Realization) (p : Q) :
    (coordHomeomorph Q x).1 p = x.1 p :=
  congrFun (PreAbstractSimplicialComplex.topRealizationHomeomorph_symm_val _ _ _) p

open Classical in
/-- The sphere below `q` in coordinates. -/
def lowerSphere (q : Q) : sphere (0 : Fin (sphereDim hQ q) → ℝ) 1 ≃ₜ Coord (Iio q) :=
  (sphereNormHomeomorph _).symm.trans ((sphereDim_spec hQ q).some.symm.trans (coordHomeomorph _))

open Classical in
/-- The closed ball of `q`. -/
def ballMap (q : Q) (v : closedBall (0 : Fin (sphereDim hQ q) → ℝ) 1) :
    (orderComplex Q).Realization :=
  (coordHomeomorph Q).symm
    ⟨coneMap (lowerSphere hQ q) v.1, coneMap_mem _ (mem_closedBall_zero_iff.mp v.2)⟩

open Classical in
theorem ballMap_apply (q : Q) (v : closedBall (0 : Fin (sphereDim hQ q) → ℝ) 1) (p : Q) :
    (ballMap hQ q v).1 p = coneMap (lowerSphere hQ q) v.1 p := by
  classical
  rw [← coordHomeomorph_apply, ballMap, Homeomorph.apply_symm_apply]

theorem mem_range_ballMap_iff (q : Q) (x : (orderComplex Q).Realization) :
    x ∈ range (ballMap hQ q) ↔ ∀ p, x.1 p ≠ 0 → p ≤ q := by
  classical
  constructor
  · rintro ⟨v, rfl⟩ p hp
    rw [ballMap_apply] at hp
    exact le_of_coneMap_ne_zero (lowerSphere hQ q) hp
  · intro hx
    obtain ⟨v, hv, h⟩ := exists_coneMap_eq (lowerSphere hQ q) (coordHomeomorph Q x).2
      fun p hp => hx p (by rwa [coordHomeomorph_apply] at hp)
    refine ⟨⟨v, mem_closedBall_zero_iff.mpr hv⟩, (coordHomeomorph Q).injective (Subtype.ext ?_)⟩
    rw [ballMap, Homeomorph.apply_symm_apply]
    exact h

theorem ballMap_self (q : Q) (v : closedBall (0 : Fin (sphereDim hQ q) → ℝ) 1) :
    (ballMap hQ q v).1 q = 1 - ‖v.1‖ := by
  classical
  rw [ballMap_apply, coneMap_self]

omit [Fintype Q] in
/-- The support of a point has a largest element. -/
theorem exists_max_support (x : (orderComplex Q).Realization) :
    ∃ q, x.1 q ≠ 0 ∧ ∀ p, x.1 p ≠ 0 → p ≤ q := by
  obtain ⟨h1, h2⟩ := mem_orderComplex_iff.mp ((orderComplex Q).support_mem x)
  obtain ⟨q, hq, hmax⟩ := x.1.support.exists_maximal h1
  refine ⟨q, Finsupp.mem_support_iff.mp hq, fun p hp => ?_⟩
  have hp' := Finsupp.mem_support_iff.mpr hp
  rcases h2.total (Finset.mem_coe.mpr hp') (Finset.mem_coe.mpr hq) with h | h
  · exact h
  · exact hmax hp' h

/-- The balls of the elements of `Q`. -/
def ballFamily : BallFamily (orderComplex Q).Realization Q where
  dim := sphereDim hQ
  toFun := ballMap hQ
  continuous_toFun q := by
    classical
    exact (coordHomeomorph Q).symm.continuous.comp (Continuous.subtype_mk
      ((continuous_coneMap _).comp continuous_subtype_val) _)
  injective_toFun q v w h := by
    classical
    exact Subtype.ext (coneMap_injective (lowerSphere hQ q)
      (congrArg Subtype.val ((coordHomeomorph Q).symm.injective h)))
  eq_of_mem i j v w hv hw h := by
    have hi : (ballMap hQ i v).1 i ≠ 0 := by
      rw [ballMap_self]
      linarith
    have hj : (ballMap hQ j w).1 j ≠ 0 := by
      rw [ballMap_self]
      linarith
    exact le_antisymm ((mem_range_ballMap_iff hQ j _).mp ⟨w, rfl⟩ i (h ▸ hi))
      ((mem_range_ballMap_iff hQ i _).mp ⟨v, rfl⟩ j (h ▸ hj))
  frontier i v hv := by
    obtain ⟨j, hj, hmax⟩ := exists_max_support (ballMap hQ i v)
    have hji : j ≤ i := (mem_range_ballMap_iff hQ i _).mp ⟨v, rfl⟩ j hj
    have hne : j ≠ i := by
      rintro rfl
      rw [ballMap_self, hv, sub_self] at hj
      exact hj rfl
    exact ⟨j, sphereDim_lt hQ (hji.lt_of_ne hne), (mem_range_ballMap_iff hQ j _).mpr hmax⟩
  cover x := by
    obtain ⟨j, -, hmax⟩ := exists_max_support x
    exact ⟨j, (mem_range_ballMap_iff hQ j x).mpr hmax⟩

theorem range_ballMap_subset_iff (i j : Q) :
    range (ballMap hQ i) ⊆ range (ballMap hQ j) ↔ i ≤ j := by
  classical
  constructor
  · intro h
    have hi : (orderComplex Q).vertex i ∈ range (ballMap hQ i) :=
      (mem_range_ballMap_iff hQ i _).mpr fun p hp => by
        rw [vertex_val, Finsupp.single_apply_ne_zero] at hp
        exact hp.1.le
    refine (mem_range_ballMap_iff hQ j _).mp (h hi) i ?_
    rw [vertex_val, Finsupp.single_eq_same]
    exact one_ne_zero
  · exact fun h x hx => (mem_range_ballMap_iff hQ j x).mpr fun p hp =>
      ((mem_range_ballMap_iff hQ i x).mp hx p hp).trans h

/-- **Björner's theorem** (A. Björner, *Posets, regular CW complexes and Bruhat order*, 1984). Let
`Q` be a finite poset such that for every `q` the order complex of the elements below `q` is
homeomorphic to a sphere. Then the realization of the order complex of `Q` has the structure of a
finite regular CW complex whose poset of closed cells is isomorphic to `Q`. The closed cell of `q`
is the realization of the order complex of the elements `p ≤ q`, and its dimension is `n` if the
elements below `q` form a sphere of dimension `n - 1`. -/
theorem exists_isRegularCW : ∃ _ : CWComplex (univ : Set (orderComplex Q).Realization),
    CW.IsRegularCW (univ : Set (orderComplex Q).Realization) ∧
    RelCWComplex.Finite (univ : Set (orderComplex Q).Realization) ∧
    ∃ φ : Q ≃o CW.FacePoset (orderComplex Q).Realization, ∀ q,
      (φ q).1 = {x | ∀ p, x.1 p ≠ 0 → p ≤ q} ∧ (φ q).dim = sphereDim hQ q :=
  ⟨(ballFamily hQ).cwComplex, (ballFamily hQ).isRegularCW, (ballFamily hQ).finite_cwComplex,
    (ballFamily hQ).facePosetIso (range_ballMap_subset_iff hQ), fun q =>
      ⟨((ballFamily hQ).facePosetIso_apply (range_ballMap_subset_iff hQ) q).trans
        (Set.ext fun x => mem_range_ballMap_iff hQ q x), by
        let _ := (ballFamily hQ).cwComplex
        exact CW.FacePoset.dim_mk (X := (orderComplex Q).Realization) _⟩⟩

end Main

end TopComb.CellPosets
