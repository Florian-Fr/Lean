module

public import TopComb.AntipodalCoincidence.Core
public import TopComb.Index.SphereDegree
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Edgewise.Homeomorph
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Edgewise.Fatness

@[expose] public section

/-!
# The antipodal coincidence theorem for maps of spheres into complexes

**Theorem.** Let `K` be a finite simplicial complex all of whose faces have at most `k + 1`
vertices, and let `n ≥ 1` with `2k ≤ n`. Every continuous map `f : Sⁿ → |K|` identifies some pair
of antipodal points: `f x = f (-x)` (`TopComb.AntipodalCoincidence.exists_antipodal_coincidence`)
(E. V. Shchepin, *On a problem of L. A. Tumarkin*, Sov. Math. Dokl. 15 (1974); J. Jaworowski,
*Periodic coincidence for maps of spheres*, Kobe J. Math. 17 (2000); see also H. Hopf,
Fund. Math. 28 (1937). The bound `2k ≤ n` is sharp: M. Izydorek, J. Jaworowski, *Antipodal
coincidence for maps of spheres into complexes*, Proc. AMS 123 (1995).)

* `k = 0`: `|K|` is discrete and `Sⁿ` is connected, so `f` is constant.
* `n = 2k`, `k ≥ 1`: if `f x ≠ f (-x)` everywhere, these points are at distance at least `δ > 0`
  in barycentric coordinates. In the `m`-th edgewise subdivision of `K`, `m > 2 / δ`, which has
  the same dimension (`card_le_of_mem_edgewiseSubdivision`) and simplices of barycentric diameter
  at most `1 / m` (TauCeti's `norm_edgewisePoint_sub_edgewisePoint_le`), the supports of `f x` and
  `f (-x)` are then disjoint for every `x`, contradicting `exists_not_disjoint_support`.
* `n ≥ 2k`: restrict to the equatorial sphere `S^{2⌊n/2⌋} ⊆ Sⁿ`.
-/

noncomputable section

open Set Finset AbstractSimplicialComplex PreAbstractSimplicialComplex

namespace TopComb.AntipodalCoincidence

open Examples

/-! ### Edgewise subdivisions: dimension and mesh -/

section Edgewise

variable {ι : Type} [LinearOrder ι] {K : AbstractSimplicialComplex ι} {m : ℕ}

/-- A face of the `m`-th edgewise subdivision has at most as many vertices as the face of `K`
spanned by the entries of its vertices. -/
theorem card_le_of_mem_edgewiseSubdivision {ρ : Finset (K.EdgewiseVertex m)}
    (hρ : ρ ∈ K.edgewiseSubdivision m) :
    ρ.card ≤ (ρ.biUnion fun u => univ.image u.1).card := by
  classical
  set σ := ρ.biUnion fun u => univ.image u.1
  have hne : ρ.Nonempty := (mem_edgewiseSubdivision_iff.1 hρ).1
  have hmem : ∀ u ∈ ρ, ∀ l, u.1 l ∈ σ := fun u hu l =>
    mem_biUnion.2 ⟨u, hu, mem_image_of_mem _ (mem_univ l)⟩
  -- the counting function
  let c : K.EdgewiseVertex m → ℕ := fun u => ∑ i ∈ σ, #{l | u.1 l ≤ i}
  have hσne : σ.Nonempty := by
    obtain ⟨u, hu⟩ := hne
    obtain ⟨l⟩ : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero u.ne_zero⟩⟩
    exact ⟨_, hmem u hu l⟩
  set imax := σ.max' hσne
  have htop : ∀ u ∈ ρ, #{l | u.1 l ≤ imax} = m := by
    intro u hu
    rw [filter_true_of_mem fun l _ => le_max' σ _ (hmem u hu l), card_univ, Fintype.card_fin]
  have hstep : ∀ u ∈ ρ, ∀ w ∈ ρ, ∀ i, #{l | u.1 l ≤ i} ≤ #{l | w.1 l ≤ i} + 1 :=
    fun u hu w hw i => card_filter_le_card_filter_add_one_of_mem_edgewiseSubdivision hρ hu hw
      (p := (· ≤ i)) antitone_le
  -- `c` is strictly antitone along the chain
  have hlt : ∀ u ∈ ρ, ∀ w ∈ ρ, u < w → c w < c u := by
    intro u hu w hw huw
    have hle : ∀ i, #{l | w.1 l ≤ i} ≤ #{l | u.1 l ≤ i} := fun i =>
      card_le_card (monotone_filter_right _ fun l _ hl => le_trans (huw.le l) hl)
    obtain ⟨l₀, hl₀⟩ : ∃ l, u.1 l < w.1 l := by
      by_contra! h
      exact huw.ne (le_antisymm huw.le fun l => h l)
    have hi : u.1 l₀ ∈ σ := hmem u hu l₀
    refine sum_lt_sum (fun i _ => hle i) ⟨u.1 l₀, hi, ?_⟩
    refine card_lt_card ((Finset.ssubset_iff_of_subset
      (monotone_filter_right _ fun l _ h => le_trans (huw.le l) h)).2 ⟨l₀, ?_, ?_⟩)
    · simp
    · simp [hl₀]
  have hchain := (mem_edgewiseSubdivision_iff.1 hρ).2.2.1
  have hinj : Set.InjOn c ρ := by
    intro u hu w hw h
    by_contra hne
    rcases hchain.total (mem_coe.2 hu) (mem_coe.2 hw) with h' | h'
    · exact (hlt u hu w hw (lt_of_le_of_ne h' hne)).ne h.symm
    · exact (hlt w hw u hu (lt_of_le_of_ne h' (Ne.symm hne))).ne h
  obtain ⟨w₀, hw₀, hmin⟩ := ρ.exists_min_image c hne
  have hrange : ∀ u ∈ ρ, c u - c w₀ ∈ range σ.card := by
    intro u hu
    have hsplit : ∀ x ∈ ρ, c x = ∑ i ∈ σ.erase imax, #{l | x.1 l ≤ i} + m := by
      intro x hx
      simp only [c]
      rw [← add_sum_erase σ _ (max'_mem σ hσne), htop x hx, add_comm]
    have h1 : ∑ i ∈ σ.erase imax, #{l | u.1 l ≤ i} ≤
        ∑ i ∈ σ.erase imax, (#{l | w₀.1 l ≤ i} + 1) := sum_le_sum fun i _ => hstep u hu w₀ hw₀ i
    rw [sum_add_distrib, sum_const, card_erase_of_mem (max'_mem σ hσne), smul_eq_mul,
      mul_one] at h1
    rw [Finset.mem_range, hsplit u hu, hsplit w₀ hw₀]
    have := card_pos.2 hσne
    omega
  have hinj' : Set.InjOn (fun u => c u - c w₀) ρ := by
    intro u hu w hw h
    have := hmin u hu
    have := hmin w hw
    exact hinj hu hw (by simp only at h; omega)
  have := card_le_card_of_injOn _ hrange hinj'
  rwa [card_range] at this

/-- **Mesh of edgewise subdivisions.** If the support of `y ∈ |sd_m K|` lies in a face `ρ` with a
vertex `u`, every barycentric coordinate of the image of `y` in `|K|` is within `1 / m` of that of
the point `u`. -/
theorem abs_sub_edgewisePoint_le_of_subset (y : (K.edgewiseSubdivision m).Realization)
    {ρ : Finset (K.EdgewiseVertex m)} (hρ : ρ ∈ K.edgewiseSubdivision m)
    (hy : y.1.support ⊆ ρ) {u : K.EdgewiseVertex m} (hu : u ∈ ρ) (i : ι) :
    |(edgewiseSubdivisionRealizationMap K m y).1 i - TauCeti.edgewisePoint u.1 i| ≤
      (m : ℝ)⁻¹ := by
  classical
  have hsum : ∑ w ∈ y.1.support, y.1 w = 1 := by
    have := Realization.sum_eq_one _ y
    rwa [Finsupp.sum] at this
  have hval : (edgewiseSubdivisionRealizationMap K m y).1 i =
      ∑ w ∈ y.1.support, y.1 w * TauCeti.edgewisePoint w.1 i := by
    simp [edgewiseSubdivisionRealizationMap_val, Finsupp.linearCombination_apply, Finsupp.sum]
  have hpt : ∀ w ∈ y.1.support,
      |TauCeti.edgewisePoint w.1 i - TauCeti.edgewisePoint u.1 i| ≤ (m : ℝ)⁻¹ := by
    intro w hw
    have h := norm_edgewisePoint_sub_edgewisePoint_le hρ (hy hw) hu {i}
    have h' := norm_le_pi_norm ((fun j : ({i} : Finset ι) => TauCeti.edgewisePoint w.1 j) -
      fun j : ({i} : Finset ι) => TauCeti.edgewisePoint u.1 j) ⟨i, mem_singleton_self i⟩
    simp only [Pi.sub_apply, Real.norm_eq_abs] at h'
    exact h'.trans h
  rw [hval]
  have : ∑ w ∈ y.1.support, y.1 w * TauCeti.edgewisePoint w.1 i -
      TauCeti.edgewisePoint u.1 i =
      ∑ w ∈ y.1.support, y.1 w * (TauCeti.edgewisePoint w.1 i - TauCeti.edgewisePoint u.1 i) := by
    rw [Finset.sum_congr rfl fun w _ => mul_sub _ _ _, sum_sub_distrib, ← sum_mul, hsum, one_mul]
  rw [this]
  calc |∑ w ∈ y.1.support, y.1 w * (TauCeti.edgewisePoint w.1 i - TauCeti.edgewisePoint u.1 i)|
      ≤ ∑ w ∈ y.1.support, |y.1 w * (TauCeti.edgewisePoint w.1 i -
          TauCeti.edgewisePoint u.1 i)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ w ∈ y.1.support, y.1 w * (m : ℝ)⁻¹ := by
        refine sum_le_sum fun w hw => ?_
        rw [abs_mul, abs_of_nonneg (Realization.nonneg _ y w)]
        exact mul_le_mul_of_nonneg_left (hpt w hw) (Realization.nonneg _ y w)
    _ = (m : ℝ)⁻¹ := by rw [← sum_mul, hsum, one_mul]

/-- **Mesh of edgewise subdivisions.** If `u` is a vertex of the support of `y ∈ |sd_m K|`, every
barycentric coordinate of the image of `y` in `|K|` is within `1 / m` of that of the point `u`. -/
theorem abs_sub_edgewisePoint_le (y : (K.edgewiseSubdivision m).Realization)
    {u : K.EdgewiseVertex m} (hu : u ∈ y.1.support) (i : ι) :
    |(edgewiseSubdivisionRealizationMap K m y).1 i - TauCeti.edgewisePoint u.1 i| ≤ (m : ℝ)⁻¹ :=
  abs_sub_edgewisePoint_le_of_subset y (support_mem _ y) subset_rfl hu i

end Edgewise

/-! ### The theorem -/

variable {ι : Type} [Finite ι] {K : AbstractSimplicialComplex ι}

/-- The case `n = 2k`, `k ≥ 1`. -/
theorem exists_antipodal_coincidence_two_mul {k : ℕ} (hk : 1 ≤ k) (hK : ∀ σ ∈ K, σ.card ≤ k + 1)
    (f : C(Sphere (2 * k), K.Realization)) : ∃ x, f x = f (-x) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  by_contra! hne
  let φ : Sphere (2 * k) → ℝ := fun x => ‖((f x).1 : ι → ℝ) - (f (-x)).1‖
  have hφ : Continuous φ := by
    have h1 := (continuous_realization_coe K).comp f.continuous
    have h2 := (continuous_realization_coe K).comp (f.continuous.comp continuous_neg)
    exact (h1.sub h2).norm
  have : Nonempty (Sphere (2 * k)) := sphere_nonempty _
  obtain ⟨x₀, -, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty hφ.continuousOn
  set δ := φ x₀
  have hδ : 0 < δ := by
    refine norm_pos_iff.2 fun h => hne x₀ ?_
    exact injective_realization_coe K (sub_eq_zero.1 h)
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / δ)
  have hm0 : m ≠ 0 := by
    rintro rfl
    have : (0 : ℝ) < 2 / δ := by positivity
    simp at hm; linarith
  have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
  let Ψ := edgewiseSubdivisionRealizationHomeomorph K hm0
  let g : C(Sphere (2 * k), (K.edgewiseSubdivision m).Realization) :=
    ⟨Ψ.symm ∘ f, Ψ.symm.continuous.comp f.continuous⟩
  have hE : ∀ ρ ∈ K.edgewiseSubdivision m, ρ.card ≤ k + 1 := fun ρ hρ =>
    (card_le_of_mem_edgewiseSubdivision hρ).trans
      (hK _ (biUnion_image_mem_of_mem_edgewiseSubdivision hρ))
  obtain ⟨x, hx⟩ := exists_not_disjoint_support_of_finite hk hE g
  obtain ⟨u, hu₁, hu₂⟩ := Finset.not_disjoint_iff.1 hx
  have hf : ∀ y, f y = edgewiseSubdivisionRealizationMap K m (g y) := fun y => by
    change f y = edgewiseSubdivisionRealizationMap K m (Ψ.symm (f y))
    rw [← edgewiseSubdivisionRealizationHomeomorph_apply hm0, Homeomorph.apply_symm_apply]
  have hbound : φ x ≤ 2 * (m : ℝ)⁻¹ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    have h1 := abs_sub_edgewisePoint_le (g x) hu₁ i
    have h2 := abs_sub_edgewisePoint_le (g (-x)) hu₂ i
    rw [← hf] at h1 h2
    rw [Pi.sub_apply, Real.norm_eq_abs]
    calc |(f x).1 i - (f (-x)).1 i|
        = |((f x).1 i - TauCeti.edgewisePoint u.1 i) -
            ((f (-x)).1 i - TauCeti.edgewisePoint u.1 i)| := by ring_nf
      _ ≤ |(f x).1 i - TauCeti.edgewisePoint u.1 i| +
            |(f (-x)).1 i - TauCeti.edgewisePoint u.1 i| := abs_sub _ _
      _ ≤ 2 * (m : ℝ)⁻¹ := by linarith
  have hδx : δ ≤ φ x := hmin (mem_univ x)
  have : 2 * (m : ℝ)⁻¹ < δ := by
    rw [div_lt_iff₀ hδ] at hm
    rw [← div_eq_mul_inv, div_lt_iff₀ hmpos]
    linarith
  linarith

/-- The equator `Sⁿ ⊆ Sⁿ⁺¹` commutes with the antipodal maps. -/
theorem equator_neg {n : ℕ} (x : Sphere n) :
    SphereDegree.equator n (-x) = -SphereDegree.equator n x := by
  apply Subtype.ext
  change SphereDegree.equatorVec (-x.1) = -SphereDegree.equatorVec x.1
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [SphereDegree.equatorVec_apply_last]
  · simp [SphereDegree.equatorVec_apply_castSucc]

omit [Finite ι] in
/-- The case of zero-dimensional complexes: a continuous map from a connected sphere to a
discrete set of vertices is constant. -/
theorem exists_antipodal_coincidence_of_dim_zero {n : ℕ} (hn : 1 ≤ n) (hK : ∀ σ ∈ K, σ.card ≤ 1)
    (f : C(Sphere n, K.Realization)) (x : Sphere n) : f x = f (-x) := by
  classical
  have hvert : ∀ p : K.Realization, ∃ v, p = AbstractSimplicialComplex.vertex K v := by
    intro p
    obtain ⟨v, hv⟩ := CarrierExtension.support_nonempty p
    refine ⟨v, (Realization.eq_vertex_iff K p v).2 ?_⟩
    have hs : p.1.support = {v} := Finset.eq_singleton_iff_unique_mem.2
      ⟨hv, fun z hz => Finset.card_le_one.1 (hK _ (support_mem K p)) z hz v hv⟩
    have hsum := Realization.sum_eq_one K p
    rw [Finsupp.sum, hs, sum_singleton] at hsum
    exact hsum
  obtain ⟨v, hv⟩ := hvert (f x)
  -- the coordinate at `v` is continuous with values in `{0, 1}`, hence constant
  let c : Sphere n → ℝ := fun y => (f y).1 v
  have hc : Continuous c := (continuous_apply v).comp ((continuous_realization_coe K).comp
    f.continuous)
  have hval : ∀ y, c y = 0 ∨ c y = 1 := by
    intro y
    obtain ⟨w, hw⟩ := hvert (f y)
    simp only [c, hw, vertex_val, Finsupp.single_apply]
    split_ifs <;> simp
  have hconn : PreconnectedSpace (Sphere n) :=
    Subtype.preconnectedSpace (isPreconnected_sphere (E := EuclideanSpace ℝ (Fin (n + 1))) (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast (by omega))
      (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  have hconst : c (-x) = c x := by
    have hcl : IsClopen {y | c y = 1} := by
      refine ⟨isClosed_eq hc continuous_const, ?_⟩
      have : {y | c y = 1} = {y | (1 : ℝ) / 2 < c y} := by
        ext y
        rcases hval y with h | h
        · simp [h]
        · simp only [Set.mem_ofPred_eq, h]; norm_num
      rw [this]
      exact isOpen_lt continuous_const hc
    have hx1 : c x = 1 := by simp [c, hv]
    rcases isClopen_iff.1 hcl with h | h
    · exact absurd (show x ∈ {y | c y = 1} from hx1) (by rw [h]; exact Set.notMem_empty x)
    · have : -x ∈ {y | c y = 1} := h ▸ Set.mem_univ _
      exact this.trans hx1.symm
  rw [hv]
  refine ((Realization.eq_vertex_iff K _ v).2 ?_).symm
  change c (-x) = 1
  rw [hconst]
  simp [c, hv]

/-- **Antipodal coincidence theorem** (Shchepin 1974, Jaworowski 2000; see also Hopf 1937;
sharp by Izydorek–Jaworowski 1995). Let `K` be a finite
simplicial complex whose faces have at most `k + 1` vertices, and let `n ≥ 1` with `2k ≤ n`. Every
continuous map `f : Sⁿ → |K|` sends some pair of antipodal points to the same point. -/
theorem exists_antipodal_coincidence {k n : ℕ} (hn : 1 ≤ n) (hkn : 2 * k ≤ n)
    (hK : ∀ σ ∈ K, σ.card ≤ k + 1) (f : C(Sphere n, K.Realization)) : ∃ x, f x = f (-x) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨sphere_nonempty n |>.some, exists_antipodal_coincidence_of_dim_zero hn hK f _⟩
  -- pass to the even sphere `S^{2j}`, `j = ⌊n / 2⌋ ≥ k`
  obtain ⟨j, hkj, hcase⟩ : ∃ j, k ≤ j ∧ (n = 2 * j ∨ n = 2 * j + 1) := ⟨n / 2, by omega, by omega⟩
  have hK' : ∀ σ ∈ K, σ.card ≤ j + 1 := fun σ hσ => (hK σ hσ).trans (by omega)
  rcases hcase with rfl | rfl
  · exact exists_antipodal_coincidence_two_mul (by omega) hK' f
  · obtain ⟨x, hx⟩ := exists_antipodal_coincidence_two_mul (by omega) hK'
      (f.comp (SphereDegree.equator (2 * j)))
    refine ⟨SphereDegree.equator _ x, ?_⟩
    simpa [equator_neg] using hx

end TopComb.AntipodalCoincidence
