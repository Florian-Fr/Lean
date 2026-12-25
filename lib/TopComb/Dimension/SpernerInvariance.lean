module

public import TopComb.FairDivision.KuhnAlgorithm
public import DifferentialGeometry.External.ClassificationOfSurfaces.Topology.InvarianceOfDomain

/-!
# Invariance of dimension and of domain from Sperner's lemma

E. Sperner, *Neuer Beweis für die Invarianz der Dimensionszahl und des Gebietes*, Abh. Math. Sem.
Univ. Hamburg 6 (1928), 265–272, derives the invariance of dimension and the invariance of domain
from his lemma on the labellings of a triangulated simplex. This module gives such a derivation. The
only input about simplices is Sperner's lemma for the standard subdivision with denominator `N`, in
the form `TopComb.KuhnAlgorithm.exists_isDoorPath`; no homology is used.

* `TopComb.SpernerInvariance.exists_mem_iInter`: closed sets `A₀, …, A_d` that cover the
  `d`-simplex, with `Aᵢ` disjoint from the facet opposite to the vertex `i`, have a common point.
* `TopComb.SpernerInvariance.exists_fixedPoint_simplex`,
  `TopComb.SpernerInvariance.exists_fixedPoint_closedBall`: Brouwer's fixed point theorem.
* `TopComb.SpernerInvariance.isOpen_image`: **invariance of domain**. A continuous injective image
  of an open set in a space of the same dimension is open.
* `TopComb.SpernerInvariance.finrank_le_of_injOn` and
  `TopComb.SpernerInvariance.finrank_eq_of_homeomorph`: **invariance of dimension**.

The step from the fixed point theorem to the
invariance of domain is here the argument of T. Tao (*Brouwer's fixed point and invariance of domain
theorems, and Hilbert's fifth problem*, 2011), which the vendored module
`DifferentialGeometry.External.ClassificationOfSurfaces.Topology.InvarianceOfDomain` proves with the
fixed point theorem as a hypothesis.
-/

@[expose] public section

noncomputable section

open Set Metric Module TopComb.FairDivision PreAbstractSimplicialComplex TopComb.KuhnAlgorithm

namespace TopComb.SpernerInvariance

/-- Sperner's lemma for the standard subdivision with denominator `N`, for a labelling of the points
of the simplex: there are points `v₀, …, v_d` at distance at most `1/N` from each other such that
`vᵢ` has the label `i`. -/
theorem exists_labelled_points {d N : ℕ} (hN : 1 ≤ N) (c : (Fin (d + 1) → ℝ) → Fin (d + 1))
    (hc : ∀ x ∈ simplex (Fin (d + 1)), 0 < x (c x)) :
    ∃ v : Fin (d + 1) → Fin (d + 1) → ℝ, (∀ i, v i ∈ simplex (Fin (d + 1)) ∧ c (v i) = i) ∧
      ∀ i j, dist (v i) (v j) ≤ 1 / N := by
  have hcol : IsSpernerColoring d N fun z => c (kuhnToSimplex z) := fun z => by
    have h := hc _ (kuhnToSimplex_mem_simplex hN z)
    rw [kuhnToSimplex_apply, div_pos_iff_of_pos_right (by exact_mod_cast hN)] at h
    exact_mod_cast h
  obtain ⟨-, -, -, σ, -, -, hσ, hp⟩ := KuhnAlgorithm.exists_isDoorPath hN hcol
  obtain ⟨b, π, hgrid, rfl⟩ := mem_kuhnComplex_and_card_eq_iff.1 ⟨hσ, hp.1⟩
  choose z hz hzc using hp.exists_mem_color_eq
  refine ⟨fun i => kuhnToSimplex (z i), fun i => ⟨kuhnToSimplex_mem_simplex hN _, hzc i⟩,
    fun i j => ?_⟩
  obtain ⟨k, hk⟩ := mem_gridKuhnSimplexFinset_iff.1 (hz i)
  obtain ⟨l, hl⟩ := mem_gridKuhnSimplexFinset_iff.1 (hz j)
  change dist (kuhnToSimplex (z i)) (kuhnToSimplex (z j)) ≤ 1 / N
  rw [← hk, ← hl, dist_pi_le_iff (by positivity)]
  exact fun m => abs_kuhnToSimplex_gridKuhnVertex_sub_le hN hgrid k l m

/-- **Covering theorem for the simplex**, from Sperner's lemma. If closed sets `A₀, …, A_d` cover
the `d`-simplex and `Aᵢ` contains no point of the facet `xᵢ = 0`, then they have a common point. -/
theorem exists_mem_iInter {d : ℕ} {A : Fin (d + 1) → Set (Fin (d + 1) → ℝ)}
    (hA : ∀ i, IsClosed (A i)) (hcover : simplex (Fin (d + 1)) ⊆ ⋃ i, A i)
    (hfacet : ∀ i, ∀ x ∈ A i, x ∈ simplex (Fin (d + 1)) → x i ≠ 0) :
    ∃ x ∈ simplex (Fin (d + 1)), ∀ i, x ∈ A i := by
  classical
  by_contra! hno
  have hlab : ∀ x : Fin (d + 1) → ℝ, ∃ i, x ∈ simplex (Fin (d + 1)) → x ∈ A i := fun x => by
    by_cases hx : x ∈ simplex (Fin (d + 1))
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover hx)
      exact ⟨i, fun _ => hi⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose c hc using hlab
  have hpos : ∀ x ∈ simplex (Fin (d + 1)), 0 < x (c x) := fun x hx =>
    (hx.1 _).lt_of_ne' (hfacet _ x (hc x hx) hx)
  have hmem : ∀ x ∈ simplex (Fin (d + 1)), ∀ i, c x = i → x ∈ A i := fun x hx i h => h ▸ hc x hx
  -- all sets are nonempty
  have hne : ∀ i, (A i).Nonempty := fun i => by
    obtain ⟨v, hv, -⟩ := exists_labelled_points le_rfl c hpos
    exact ⟨v i, hmem _ (hv i).1 i (hv i).2⟩
  let g : (Fin (d + 1) → ℝ) → ℝ := fun x => ∑ i, infDist x (A i)
  have hg : Continuous g := continuous_finsetSum _ fun i _ => continuous_infDist_pt (A i)
  obtain ⟨x₀, hx₀, hmin⟩ := (compact_simplex (Fin (d + 1))).exists_isMinOn
    ⟨_, single_mem_simplex 0⟩ hg.continuousOn
  have hg0 : 0 < g x₀ := by
    obtain ⟨i, hi⟩ := hno x₀ hx₀
    exact Finset.sum_pos' (fun j _ => infDist_nonneg)
      ⟨i, Finset.mem_univ i, ((hA i).notMem_iff_infDist_pos (hne i)).1 hi⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ((d + 1) / g x₀)
  have hN0 : 0 < (N : ℝ) := lt_trans (by positivity) hN
  obtain ⟨v, hv, hdist⟩ := exists_labelled_points (N := N) (by exact_mod_cast hN0) c hpos
  have h1 : g (v 0) ≤ (d + 1) * (1 / N) := by
    refine (Finset.sum_le_card_nsmul _ _ (1 / (N : ℝ)) fun i _ => ?_).trans_eq (by simp)
    exact (infDist_le_dist_of_mem (hmem _ (hv i).1 i (hv i).2)).trans (hdist 0 i)
  have h2 : g x₀ ≤ g (v 0) := hmin (hv 0).1
  rw [div_lt_iff₀ hg0] at hN
  rw [mul_one_div, le_div_iff₀ hN0] at h1
  nlinarith

/-- **Brouwer's fixed point theorem for the simplex**, from the approximate fixed points that
Sperner's lemma gives. -/
theorem exists_fixedPoint_simplex {d : ℕ} {f : (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ}
    (hcont : ContinuousOn f (simplex (Fin (d + 1))))
    (hf : MapsTo f (simplex (Fin (d + 1))) (simplex (Fin (d + 1)))) :
    ∃ x ∈ simplex (Fin (d + 1)), f x = x := by
  obtain ⟨x₀, hx₀, hmin⟩ := (compact_simplex (Fin (d + 1))).exists_isMinOn
    ⟨_, single_mem_simplex 0⟩ (continuous_dist.comp_continuousOn (hcont.prodMk continuousOn_id))
  refine ⟨x₀, hx₀, dist_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
    dist_nonneg)⟩
  obtain ⟨N₀, h⟩ := exists_path_to_approximate_fixed_point hcont hf hε
  obtain ⟨⟨c, hc⟩, h'⟩ := h (N₀ + 1) (by omega) (by omega)
  obtain ⟨-, -, -, σ, -, -, hσ, -, hx⟩ := h' c hc
  obtain ⟨z, hz⟩ := (kuhnComplex d (N₀ + 1)).isRelLowerSet_faces hσ |>.1
  have hle : dist (f (kuhnToSimplex z)) (kuhnToSimplex z) ≤ ε :=
    (dist_pi_le_iff hε.le).2 (hx _ (subset_convexHull ℝ _ (mem_image_of_mem _ hz)))
  rw [zero_add]
  exact (hmin (kuhnToSimplex_mem_simplex (by omega) z)).trans hle

section Ball

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Brouwer's fixed point theorem** for the closed unit ball of a finite-dimensional normed space,
from Sperner's lemma. -/
theorem exists_fixedPoint_closedBall {f : E → E} (hf : ContinuousOn f (closedBall 0 1))
    (hmaps : MapsTo f (closedBall 0 1) (closedBall 0 1)) : ∃ x ∈ closedBall (0 : E) 1, f x = x := by
  let e := (finBasis ℝ E).equivFunL
  let d := finrank ℝ E
  -- the ball lies in a simplex
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ x ∈ closedBall (0 : E) 1, ∀ i, |e x i| ≤ R := by
    obtain ⟨R, hR⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
      e.continuous.continuousOn
    exact ⟨R, fun x hx i => (norm_le_pi_norm (e x) i).trans (hR x hx)⟩
  have hR0 : 0 ≤ R ∨ d = 0 := by
    rcases Nat.eq_zero_or_pos d with h | h
    · exact Or.inr h
    · exact Or.inl ((abs_nonneg _).trans (hR 0 (by simp) ⟨0, h⟩))
  let L : ℝ := 2 * R * d + 1
  have hL : 0 < L := by
    rcases hR0 with h | h
    · positivity
    · simp [L, h]
  let ψ : E → Fin (d + 1) → ℝ := fun x =>
    Fin.cons (1 - ∑ i, (e x i + R) / L) fun i => (e x i + R) / L
  let φ : (Fin (d + 1) → ℝ) → E := fun w => e.symm fun i => L * w i.succ - R
  have hφψ : ∀ x, φ (ψ x) = x := fun x => by
    refine e.injective ?_
    rw [ContinuousLinearEquiv.apply_symm_apply]
    funext i
    simp only [ψ, Fin.cons_succ]
    field_simp
    ring
  have hψ : Continuous ψ := by
    refine continuous_pi fun j => Fin.cases ?_ (fun i => ?_) j
    · simp only [ψ, Fin.cons_zero]
      fun_prop
    · simp only [ψ, Fin.cons_succ]
      fun_prop
  have hφ : Continuous φ := by fun_prop
  have hψmem : ∀ x ∈ closedBall (0 : E) 1, ψ x ∈ simplex (Fin (d + 1)) := fun x hx => by
    have h0 : ∀ i, 0 ≤ (e x i + R) / L := fun i => div_nonneg (by
      linarith [(abs_le.1 (hR x hx i)).1]) hL.le
    have h1 : ∑ i, (e x i + R) / L ≤ 1 := by
      rw [← Finset.sum_div, div_le_one hL]
      refine (Finset.sum_le_card_nsmul _ _ (2 * R) fun i _ => ?_).trans ?_
      · linarith [(abs_le.1 (hR x hx i)).2]
      · simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, L, d]
        linarith
    refine ⟨fun j => ?_, ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) j
      · simpa [ψ] using h1
      · simpa [ψ] using h0 i
    · rw [Fin.sum_univ_succ]
      simp only [ψ, Fin.cons_zero, Fin.cons_succ]
      exact sub_add_cancel _ _
  -- the radial retraction to the ball
  let r : E → E := fun x => (max 1 ‖x‖)⁻¹ • x
  have hm : ∀ x : E, 0 < max 1 ‖x‖ := fun x => lt_max_of_lt_left one_pos
  have hr : Continuous r :=
    ((continuous_const.max continuous_norm).inv₀ fun x => (hm x).ne').smul continuous_id
  have hrmem : ∀ x, r x ∈ closedBall (0 : E) 1 := fun x => by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (hm x).le,
      inv_mul_le_one₀ (hm x)]
    exact le_max_right _ _
  have hrfix : ∀ x ∈ closedBall (0 : E) 1, r x = x := fun x hx => by
    simp only [r]
    rw [max_eq_left (mem_closedBall_zero_iff.1 hx), inv_one, one_smul]
  obtain ⟨w, -, hw⟩ := exists_fixedPoint_simplex (d := d) (f := fun w => ψ (f (r (φ w))))
    (hψ.comp (hf.comp_continuous (hr.comp hφ) fun w => hrmem _)).continuousOn
    fun w _ => hψmem _ (hmaps (hrmem _))
  have hx : f (r (φ w)) = φ w := by rw [← hφψ (f (r (φ w))), hw]
  have hball : φ w ∈ closedBall (0 : E) 1 := hx ▸ hmaps (hrmem _)
  exact ⟨φ w, hball, by rwa [hrfix _ hball] at hx⟩

/-- **Invariance of domain** (L. E. J. Brouwer; E. Sperner, *Neuer Beweis für die Invarianz der
Dimensionszahl und des Gebietes* (1928)): a continuous injective map from an open set `U ⊆ E` to a
real vector space of the same finite dimension has an open image. It is derived here from Sperner's
lemma. -/
theorem isOpen_image (hdim : finrank ℝ E = finrank ℝ F) {U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : ContinuousOn f U) (hinj : InjOn f U) : IsOpen (f '' U) := by
  classical
  let W := EuclideanSpace ℝ (Fin (finrank ℝ F))
  have hbrouwer : DifferentialGeometry.Topology.BrouwerFixedPoint W := ⟨fun g hg => by
    have hr : ∀ x : closedBall (0 : W) 1, (closedBall (0 : W) 1).domRestrict
        (fun x => if h : x ∈ closedBall (0 : W) 1 then (g ⟨x, h⟩ : W) else 0) x = g x := fun x => by
      simp only [domRestrict_apply]
      rw [dite_eq_left x.2]
    obtain ⟨x, hx, h⟩ := exists_fixedPoint_closedBall
      (f := fun x => if h : x ∈ closedBall (0 : W) 1 then (g ⟨x, h⟩ : W) else 0)
      (continuousOn_iff_continuous_domRestrict.2 ((continuous_subtype_val.comp hg).congr
        fun x => (hr x).symm)) fun x hx => by
        simp only [dite_eq_left hx]
        exact (g ⟨x, hx⟩).2
    refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
    simpa only [dite_eq_left hx] using h⟩
  have e : W ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq (by simp [W, hdim])
  have e' : F ≃L[ℝ] W := ContinuousLinearEquiv.ofFinrankEq (by simp [W])
  have h := DifferentialGeometry.Topology.invariance_of_domain_open_map (fun x => e' (f (e x)))
    (e ⁻¹' U) (hU.preimage e.continuous)
    (e'.continuous.comp_continuousOn (hf.comp e.continuous.continuousOn fun x hx => hx))
    fun x hx y hy hxy => e.injective (hinj hx hy (e'.injective hxy))
  have himg : f '' U = e'.symm '' ((fun x => e' (f (e x))) '' (e ⁻¹' U)) := by
    rw [image_image]
    simp only [ContinuousLinearEquiv.symm_apply_apply]
    rw [← image_image f e, image_preimage_eq U e.surjective]
  rw [himg]
  exact e'.symm.toHomeomorph.isOpenMap _ h

/-- **Invariance of dimension**, inequality: if a nonempty open subset of `E` has a continuous
injective map to `F`, then `dim E ≤ dim F`. It is derived here from Sperner's lemma. -/
theorem finrank_le_of_injOn {U : Set E} (hU : IsOpen U) (hne : U.Nonempty) {f : E → F}
    (hf : ContinuousOn f U) (hinj : InjOn f U) : finrank ℝ E ≤ finrank ℝ F := by
  by_contra! hlt
  -- a linear injection of `F` into `E` is not surjective
  let k := finrank ℝ E - finrank ℝ F
  have hdim : finrank ℝ E = finrank ℝ (F × (Fin k → ℝ)) := by simp [k]; omega
  have hopen := isOpen_image hdim hU (f := fun x => (f x, (0 : Fin k → ℝ)))
    (hf.prodMk continuousOn_const) fun x hx y hy h => hinj hx hy (congrArg Prod.fst h)
  obtain ⟨x, hx⟩ := hne
  have hslice : IsOpen {t : Fin k → ℝ | (f x, t) ∈ (fun x => (f x, (0 : Fin k → ℝ))) '' U} :=
    hopen.preimage (Continuous.prodMk_right (f x))
  have hk : 0 < k := by omega
  have hsing : {t : Fin k → ℝ | (f x, t) ∈ (fun x => (f x, (0 : Fin k → ℝ))) '' U} = {0} := by
    ext t
    constructor
    · rintro ⟨y, -, hy⟩
      exact (congrArg Prod.snd hy).symm
    · rintro rfl
      exact ⟨x, hx, rfl⟩
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rw [hsing] at hslice
  exact not_isOpen_singleton (0 : Fin k → ℝ) hslice

theorem finrank_le_of_homeomorph {U : Set E} {V : Set F} (hU : IsOpen U) (hne : U.Nonempty)
    (h : U ≃ₜ V) : finrank ℝ E ≤ finrank ℝ F := by
  classical
  have hr : ∀ x : U, (if hx : (x : E) ∈ U then (h ⟨x, hx⟩ : F) else 0) = h x := fun x =>
    dite_eq_left x.2
  refine finrank_le_of_injOn hU hne (f := fun x => if hx : x ∈ U then (h ⟨x, hx⟩ : F) else 0)
    (continuousOn_iff_continuous_domRestrict.2 ((continuous_subtype_val.comp h.continuous).congr
      fun x => (hr x).symm)) fun x hx y hy hxy => ?_
  have hxy' : (h ⟨x, hx⟩ : F) = h ⟨y, hy⟩ := by
    simpa only [dite_eq_left hx, dite_eq_left hy] using hxy
  exact congrArg Subtype.val (h.injective (Subtype.ext hxy'))

/-- **Invariance of dimension** (L. E. J. Brouwer; E. Sperner, *Neuer Beweis für die Invarianz der
Dimensionszahl und des Gebietes* (1928)): homeomorphic nonempty open subsets of finite-dimensional
real vector spaces lie in spaces of the same dimension. It is derived here from Sperner's lemma. -/
theorem finrank_eq_of_homeomorph {U : Set E} {V : Set F} (hU : IsOpen U) (hV : IsOpen V)
    (hne : U.Nonempty) (h : U ≃ₜ V) : finrank ℝ E = finrank ℝ F := by
  obtain ⟨x, hx⟩ := hne
  exact le_antisymm (finrank_le_of_homeomorph hU ⟨x, hx⟩ h)
    (finrank_le_of_homeomorph hV ⟨_, (h ⟨x, hx⟩).2⟩ h.symm)

end Ball

end TopComb.SpernerInvariance
