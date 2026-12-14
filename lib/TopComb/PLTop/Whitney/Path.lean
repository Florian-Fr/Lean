module

public import TopComb.PLTop.Whitney.Walls
public import TopComb.PLTop.Whitney.CellExist
public import TopComb.PLTop.Tube

@[expose] public section

/-!
# The generic path along `G` (C2♭)

* `dimLE_zero_locus`, `dimLE_pair`: the common zero set of two affine functionals with independent
  linear parts has codimension `≥ 2`; so has the *skeleton* `skel g` of a finite family.
* `exists_single_piece`: off all walls (no functional with nonzero linear part vanishes), a PL map
  is a single affine map near the point.
-/

noncomputable section

open Set Module Metric

namespace TopComb

section Dim

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- The zero set in `H` of an affine functional not vanishing on `H` has smaller dimension. -/
theorem dimLE_zero_locus (H : AffineSubspace ℝ E) (g : E →ᵃ[ℝ] ℝ) (h : ¬ ∀ z ∈ H, g z = 0) :
    DimLE {x | x ∈ H ∧ g x = 0} ((finrank ℝ H.direction : ℤ) - 1) := by
  let Q : AffineSubspace ℝ E := H ⊓ (affineSpan ℝ {(0 : ℝ)}).comap g
  have hQ : (Q : Set E) = {x | x ∈ H ∧ g x = 0} := by
    ext x
    simp [Q]
  rcases (Q : Set E).eq_empty_or_nonempty with he | hne
  · rw [← hQ, he]
    exact dimLE_empty _
  · have hlt : Q < H := lt_of_le_of_ne inf_le_left fun heq => h fun z hz => by
      have : z ∈ (Q : Set E) := heq ▸ hz
      rw [hQ] at this
      exact this.2
    have hfin :=
      Submodule.finrank_lt_finrank_of_lt (AffineSubspace.direction_lt_of_nonempty hlt hne)
    rw [← hQ]
    exact dimLE_of_subset (P := Q) subset_rfl (by omega)

omit [FiniteDimensional ℝ E] in
/-- Functionals whose kernels are nested are dependent. -/
theorem not_linearIndependent_of_ker_le {f f' : E →ₗ[ℝ] ℝ} (h : LinearMap.ker f ≤ LinearMap.ker f') :
    ¬ LinearIndependent ℝ ![f, f'] := by
  have := mem_span_of_iInf_ker_le_ker (L := fun _ : Unit => f) (K := f') (by simpa using h)
  rw [show Set.range (fun _ : Unit => f) = {f} by ext; simp, Submodule.mem_span_singleton] at this
  obtain ⟨c, hc⟩ := this
  rw [LinearIndependent.pair_iff]
  intro hind
  have := hind c (-1) (by rw [hc]; simp)
  norm_num at this

/-- **The common zero set of two independent affine functionals has codimension `≥ 2`.** -/
theorem dimLE_pair (f f' : E →ᵃ[ℝ] ℝ) (hind : LinearIndependent ℝ ![f.linear, f'.linear]) :
    DimLE {x | f x = 0 ∧ f' x = 0} ((finrank ℝ E : ℤ) - 2) := by
  let H : AffineSubspace ℝ E := (affineSpan ℝ {(0 : ℝ)}).comap f
  rcases (H : Set E).eq_empty_or_nonempty with he | ⟨z₀, hz₀⟩
  · refine (dimLE_empty _).mono (fun x hx => ?_) le_rfl
    have : x ∈ (H : Set E) := by simp [H, hx.1]
    rw [he] at this
    exact this
  have hz₀' : f z₀ = 0 := by simpa [H] using hz₀
  have hf0 : f.linear ≠ 0 := fun h0 => hind.ne_zero 0 (by simpa using h0)
  -- `H` is a proper subspace
  have hHlt : (finrank ℝ H.direction : ℤ) ≤ finrank ℝ E - 1 := by
    have : H.direction < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro htop
      apply hf0
      refine LinearMap.ext fun u => ?_
      have hu : u ∈ H.direction := htop ▸ Submodule.mem_top
      have : z₀ + u ∈ H := by
        have := AffineSubspace.vadd_mem_of_mem_direction hu hz₀
        simpa [vadd_eq_add, add_comm] using this
      have h1 : f (z₀ + u) = 0 := by simpa [H] using this
      have h2 := f.linear_apply_vsub (z₀ + u) z₀
      simp only [vsub_eq_sub, add_sub_cancel_left] at h2
      rw [LinearMap.zero_apply, h2, h1, hz₀', sub_self]
    have := Submodule.finrank_lt_finrank_of_lt this
    rw [finrank_top] at this
    omega
  have hnot : ¬ ∀ z ∈ H, f' z = 0 := by
    intro hall
    apply not_linearIndependent_of_ker_le (f := f.linear) (f' := f'.linear) _ hind
    intro u hu
    rw [LinearMap.mem_ker] at hu ⊢
    have hmem : u +ᵥ z₀ ∈ H := by
      simp only [H, AffineSubspace.mem_comap, vadd_eq_add]
      rw [show u + z₀ = u +ᵥ z₀ from rfl, f.map_vadd, hz₀', hu, vadd_eq_add, add_zero]
      exact mem_affineSpan ℝ (Set.mem_singleton 0)
    have h1 := hall _ hmem
    have h0 := hall z₀ hz₀
    rw [f'.map_vadd, h0, vadd_eq_add, add_zero] at h1
    exact h1
  refine (dimLE_zero_locus H f' hnot).mono (fun x hx => ⟨by simp [H, hx.1], hx.2⟩) (by omega)

end Dim

section Skel

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The *skeleton* of a finite family of affine functionals: points where two functionals with
independent linear parts vanish. -/
def skel {ι : Type*} (g : ι → E →ᴬ[ℝ] ℝ) : Set E :=
  {x | ∃ k k', g k x = 0 ∧ g k' x = 0 ∧
    LinearIndependent ℝ ![(g k : E →ᵃ[ℝ] ℝ).linear, (g k' : E →ᵃ[ℝ] ℝ).linear]}

theorem dimLE_skel {ι : Type*} [Finite ι] (g : ι → E →ᴬ[ℝ] ℝ) :
    DimLE (skel g) ((finrank ℝ E : ℤ) - 2) := by
  classical
  have := Fintype.ofFinite ι
  let T : ι × ι → Set E := fun kk => if LinearIndependent ℝ
      ![(g kk.1 : E →ᵃ[ℝ] ℝ).linear, (g kk.2 : E →ᵃ[ℝ] ℝ).linear]
    then {x | g kk.1 x = 0 ∧ g kk.2 x = 0} else ∅
  have hT : ∀ kk ∈ (Set.univ : Set (ι × ι)), DimLE (T kk) ((finrank ℝ E : ℤ) - 2) := by
    intro kk _
    simp only [T]
    split_ifs with hind
    · exact dimLE_pair (g kk.1 : E →ᵃ[ℝ] ℝ) (g kk.2 : E →ᵃ[ℝ] ℝ) hind
    · exact dimLE_empty _
  refine (DimLE.biUnion Set.finite_univ hT).mono ?_ le_rfl
  rintro x ⟨k, k', h1, h2, hind⟩
  refine Set.mem_iUnion₂.2 ⟨(k, k'), Set.mem_univ _, ?_⟩
  simp only [T, hind, ite_true]
  exact ⟨h1, h2⟩

omit [FiniteDimensional ℝ E] in
/-- **Off the walls a PL map is one affine map.** If no functional with nonzero linear part
vanishes at `v ∈ interior V`, then `G` agrees with one `A i` on a ball around `v`. -/
theorem exists_single_piece {ι : Type*} [Finite ι] {m : ι → ℕ}
    (g : ∀ i, Fin (m i) → E →ᴬ[ℝ] ℝ) (A : ι → E →ᴬ[ℝ] F) {G : E → F} {V : Set E}
    (hcov : V ⊆ ⋃ i, {x | ∀ l, g i l x ≤ 0})
    (hG : ∀ i, EqOn G (A i) (V ∩ {x | ∀ l, g i l x ≤ 0})) {v : E} (hv : v ∈ interior V)
    (hwall : ∀ i l, g i l v = 0 → (g i l : E →ᵃ[ℝ] ℝ).linear = 0) :
    ∃ r > 0, ∃ A' : E →ᴬ[ℝ] F, ∀ x ∈ ball v r, G x = A' x := by
  -- pick a piece containing `v`; membership is constant near `v`
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov (interior_subset hv))
  have hev : ∀ᶠ x in nhds v, x ∈ V ∧ ∀ l, g i l x ≤ 0 := by
    refine (Filter.eventually_of_mem (mem_interior_iff_mem_nhds.1 hv) fun x hx => hx).and
      (Filter.eventually_all.2 fun l => ?_)
    by_cases hl : g i l v = 0
    · have h0 := hwall i l hl
      refine Filter.Eventually.of_forall fun x => ?_
      have := Walls.aff_eq (g i l : E →ᵃ[ℝ] ℝ) x v
      rw [h0, LinearMap.zero_apply, zero_add] at this
      have hx : g i l x = g i l v := this
      rw [hx, hl]
    · have hlt : g i l v < 0 := lt_of_le_of_ne (hi l) hl
      exact (isOpen_lt (g i l).cont continuous_const).mem_nhds hlt |> Filter.eventually_of_mem
        <| fun x hx => le_of_lt hx
  obtain ⟨r', hr', hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  exact ⟨r', hr', A i, fun x hx => hG i ⟨(hball x hx).1, (hball x hx).2⟩⟩

end Skel

section Apex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The zero set of an affine functional with nonzero linear part is a proper affine subspace. -/
theorem not_top_le_direction_zero (g : E →ᴬ[ℝ] ℝ) (hg : (g : E →ᵃ[ℝ] ℝ).linear ≠ 0) :
    ¬ (⊤ : Submodule ℝ E) ≤ ((affineSpan ℝ {(0 : ℝ)}).comap (g : E →ᵃ[ℝ] ℝ)).direction := by
  intro htop
  set Q := (affineSpan ℝ {(0 : ℝ)}).comap (g : E →ᵃ[ℝ] ℝ)
  rcases (Q : Set E).eq_empty_or_nonempty with he | ⟨z, hz⟩
  · have hQ : Q = ⊥ := AffineSubspace.coe_eq_bot_iff Q |>.1 he
    rw [hQ, AffineSubspace.direction_bot] at htop
    obtain ⟨u, hu⟩ : ∃ u, (g : E →ᵃ[ℝ] ℝ).linear u ≠ 0 := by
      by_contra hcon
      simp only [not_exists, not_not] at hcon
      exact hg (LinearMap.ext hcon)
    have : u ∈ (⊥ : Submodule ℝ E) := htop Submodule.mem_top
    rw [Submodule.mem_bot] at this
    exact hu (by rw [this, map_zero])
  · apply hg
    refine LinearMap.ext fun u => ?_
    have hu : u +ᵥ z ∈ Q := AffineSubspace.vadd_mem_of_mem_direction (htop Submodule.mem_top) hz
    have h1 : g (u +ᵥ z) = 0 := by simpa [Q] using hu
    have h0 : g z = 0 := by simpa [Q] using hz
    have := (g : E →ᵃ[ℝ] ℝ).map_vadd z u
    rw [LinearMap.zero_apply]
    change (g : E →ᵃ[ℝ] ℝ) (u +ᵥ z) = _ at h1
    rw [this, vadd_eq_add] at h1
    change _ + g z = 0 at h1
    rw [h0, add_zero] at h1
    exact h1

/-- **A generic apex.** Near any point there is `c` such that the segments `a → c → b` avoid the
skeleton (except possibly at `a`, `b`), and no functional with nonzero linear part vanishes at
`c`. -/
theorem exists_generic_apex {ι : Type*} [Finite ι] (g : ι → E →ᴬ[ℝ] ℝ) (a b c₀ : E) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ c ∈ ball c₀ ε, (∀ t ∈ Ioc (0 : ℝ) 1, AffineMap.lineMap a c t ∉ skel g) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, AffineMap.lineMap c b t ∉ skel g) ∧
      ∀ k, (g k : E →ᵃ[ℝ] ℝ).linear ≠ 0 → g k c ≠ 0 := by
  classical
  have := Fintype.ofFinite ι
  -- open sets are open along every direction
  have hO : ∀ (c₁ : E) (ε₁ : ℝ), 0 < ε₁ → ∀ v ∈ (⊤ : Submodule ℝ E), ∃ δ > 0,
      ∀ t ∈ Ioo (0 : ℝ) δ, c₁ + t • v ∈ ball c₁ ε₁ := by
    intro c₁ ε₁ hε₁ v _
    refine ⟨ε₁ / (‖v‖ + 1), by positivity, fun t ht => ?_⟩
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
    calc t * ‖v‖ ≤ t * (‖v‖ + 1) := by nlinarith [norm_nonneg v, ht.1]
      _ < ε₁ / (‖v‖ + 1) * (‖v‖ + 1) := by gcongr; exact ht.2
      _ = ε₁ := by field_simp
  -- first a point off the walls
  set J := {k : ι // (g k : E →ᵃ[ℝ] ℝ).linear ≠ 0}
  let e := Fintype.equivFin J
  let Q : Fin (Fintype.card J) → AffineSubspace ℝ E :=
    fun i => (affineSpan ℝ {(0 : ℝ)}).comap (g (e.symm i) : E →ᵃ[ℝ] ℝ)
  obtain ⟨c₁, hc₁, hc₁Q⟩ := exists_mem_forall_not_mem (hO c₀ ε hε) Q
    fun i => not_top_le_direction_zero _ (e.symm i).2
  have hc₁g : ∀ k, (g k : E →ᵃ[ℝ] ℝ).linear ≠ 0 → g k c₁ ≠ 0 := by
    intro k hk h0
    apply hc₁Q (e ⟨k, hk⟩)
    simp [Q, h0]
  -- a ball around it, still off the walls
  have hopen : IsOpen (ball c₀ ε ∩ ⋂ k : J, {x | g k x ≠ 0}) :=
    isOpen_ball.inter (isOpen_iInter_of_finite fun k => isOpen_ne_fun (g k).cont continuous_const)
  obtain ⟨ε₁, hε₁, hball⟩ := Metric.isOpen_iff.1 hopen c₁
    ⟨hc₁, mem_iInter.2 fun k => hc₁g k k.2⟩
  obtain ⟨c, hc, h1, h2⟩ := exists_two_segment_avoiding (W := ⊤) (hO c₁ ε₁ hε₁) (dimLE_skel g)
    (by rw [finrank_top]; omega) a b
  refine ⟨c, (hball hc).1, h1, h2, fun k hk => ?_⟩
  exact mem_iInter.1 (hball hc).2 ⟨k, hk⟩

end Apex

section TwoSeg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The two-segment path `a → c → b`, parametrized by `[0, 1]`. -/
def apexPath (a c b : E) (s : ℝ) : E :=
  if s ≤ 1 / 2 then AffineMap.lineMap a c (2 * s) else AffineMap.lineMap c b (2 * s - 1)

theorem continuous_apexPath (a c b : E) : Continuous (apexPath a c b) := by
  refine Continuous.if_le ?_ ?_ continuous_id continuous_const fun s hs => ?_
  · exact (AffineMap.lineMap_continuous).comp (continuous_const.mul continuous_id)
  · exact (AffineMap.lineMap_continuous).comp ((continuous_const.mul continuous_id).sub
      continuous_const)
  · rw [hs]; norm_num

theorem apexPath_zero (a c b : E) : apexPath a c b 0 = a := by simp [apexPath]

theorem apexPath_one (a c b : E) : apexPath a c b 1 = b := by norm_num [apexPath]

/-- The path stays within `‖c - midpoint‖` of the segment `a b`. -/
theorem dist_apexPath_le (a c b : E) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    dist (apexPath a c b s) (AffineMap.lineMap a b s) ≤ ‖c - midpoint ℝ a b‖ := by
  have hm : midpoint ℝ a b = AffineMap.lineMap a b (1 / 2 : ℝ) := by
    rw [midpoint, AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module']
    norm_num
  rw [dist_eq_norm]
  unfold apexPath
  split_ifs with h
  · have e : AffineMap.lineMap a c (2 * s) - AffineMap.lineMap a b s =
        (2 * s) • (c - midpoint ℝ a b) := by
      rw [hm]
      simp only [AffineMap.lineMap_apply_module']
      module
    rw [e, norm_smul, Real.norm_of_nonneg (by linarith [hs.1])]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  · have e : AffineMap.lineMap c b (2 * s - 1) - AffineMap.lineMap a b s =
        (2 - 2 * s) • (c - midpoint ℝ a b) := by
      rw [hm]
      simp only [AffineMap.lineMap_apply_module']
      module
    rw [e, norm_smul, Real.norm_of_nonneg (by linarith [hs.2])]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)

/-- An affine functional nonzero at `c` vanishes at most once along `a → c`. -/
theorem subsingleton_zero_lineMap (g : E →ᴬ[ℝ] ℝ) (a c : E) (hc : g c ≠ 0) :
    {t : ℝ | g (AffineMap.lineMap a c t) = 0}.Subsingleton := by
  intro t₁ h₁ t₂ h₂
  have e : ∀ t, g (AffineMap.lineMap a c t) = g a + t * (g c - g a) := by
    intro t
    have := (g : E →ᵃ[ℝ] ℝ).apply_lineMap a c t
    rw [AffineMap.lineMap_apply_ring'] at this
    change (g : E →ᵃ[ℝ] ℝ) _ = _
    rw [this]
    simp only [ContinuousAffineMap.coe_toAffineMap]
    ring
  simp only [mem_ofPred_eq, e] at h₁ h₂
  by_contra hne
  have : g c - g a = 0 := by
    have := sub_eq_zero.2 (h₁.trans h₂.symm)
    have h3 : (t₁ - t₂) * (g c - g a) = 0 := by linarith
    exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hne)
  rw [this, mul_zero, add_zero] at h₁
  exact hc (by linarith)

end TwoSeg

/-- **The generic path, avoiding extra hyperplanes.** Near the midpoint of a segment `a b` inside
an open set `U` (inside the open cube and inside `K`) there is an apex `c`, off the zero sets of the
non-constant functionals `g' j`, such that the path `a → c → b` stays in `U`, `G` has a two-piece
structure at each of its points (on a ball in `K`, with the wall through the centre), and points
where `G` is one affine map are dense along it. -/
theorem exists_good_path_avoid {q d : ℕ} {ι' : Type*} [Finite ι'] (g' : ι' → (Fin q → ℝ) →ᴬ[ℝ] ℝ)
    {G : (Fin q → ℝ) → Fin d → ℝ}
    (hGpl : TauCeti.IsPiecewiseAffineOn G (unitCube q)) {K U : Set (Fin q → ℝ)}
    (hUo : IsOpen U) (hUI : U ⊆ interior (unitCube q)) (hUK : U ⊆ K) {a b : Fin q → ℝ}
    {ε : ℝ} (hε : 0 < ε) (hUε : ∀ t ∈ Icc (0 : ℝ) 1, ball (AffineMap.lineMap a b t) ε ⊆ U)
    {Aa Ab : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ)} {ρa ρb : ℝ} (hρa : 0 < ρa) (hρb : 0 < ρb)
    (hAa : ∀ x ∈ ball a ρa, G x = Aa x) (hAb : ∀ x ∈ ball b ρb, G x = Ab x) :
    ∃ c ∈ ball (midpoint ℝ a b) ε, (∀ j, (g' j : (Fin q → ℝ) →ᵃ[ℝ] ℝ).linear ≠ 0 → g' j c ≠ 0) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, apexPath a c b s ∈ U) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∃ (c' : Fin q → ℝ) (r : ℝ) (φ : (Fin q → ℝ) →ᴬ[ℝ] ℝ)
        (A₁ A₂ : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ)), 0 < r ∧ apexPath a c b s ∈ ball c' r ∧
          ball c' r ⊆ K ∧ φ c' = 0 ∧
          ∀ x ∈ ball c' r, (φ x ≤ 0 → G x = A₁ x) ∧ (0 ≤ φ x → G x = A₂ x)) ∧
      (∀ a' b' : ℝ, 0 ≤ a' → a' < b' → b' ≤ 1 → ∃ s ∈ Ioo a' b', ∃ ρ > 0,
        ∃ A : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ), ∀ x ∈ ball (apexPath a c b s) ρ, G x = A x) := by
  classical
  obtain ⟨n, C, A, hC, hcov, heq⟩ := TauCeti.isPiecewiseAffineOn_iff.1 hGpl
  choose m g hg using fun i => TauCeti.isConvexPolyhedron_iff.1 (hC i)
  have hcov' : unitCube q ⊆ ⋃ i, {x | ∀ l, g i l x ≤ 0} := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hx)
    exact mem_iUnion.2 ⟨i, by rw [← hg i]; exact hi⟩
  have hG' : ∀ i, EqOn G (A i) (unitCube q ∩ {x | ∀ l, g i l x ≤ 0}) := fun i x hx =>
    heq i ⟨hx.1, by rw [hg i]; exact hx.2⟩
  let gg : (Σ i, Fin (m i)) → (Fin q → ℝ) →ᴬ[ℝ] ℝ := fun k => g k.1 k.2
  obtain ⟨c, hc, h1', h2', h3'⟩ := exists_generic_apex (Sum.elim gg g') a b (midpoint ℝ a b) hε
  have hsk : skel gg ⊆ skel (Sum.elim gg g') := by
    rintro x ⟨k, k', h, h', hind⟩
    exact ⟨Sum.inl k, Sum.inl k', h, h', hind⟩
  have h1 : ∀ t ∈ Ioc (0 : ℝ) 1, AffineMap.lineMap a c t ∉ skel gg := fun t ht hs =>
    h1' t ht (hsk hs)
  have h2 : ∀ t ∈ Ico (0 : ℝ) 1, AffineMap.lineMap c b t ∉ skel gg := fun t ht hs =>
    h2' t ht (hsk hs)
  have h3 : ∀ k, (gg k : (Fin q → ℝ) →ᵃ[ℝ] ℝ).linear ≠ 0 → gg k c ≠ 0 := fun k hk =>
    h3' (Sum.inl k) hk
  set γ := apexPath a c b
  have hγU : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U := fun s hs =>
    hUε s hs (mem_ball.2 ((dist_apexPath_le a c b hs).trans_lt (by rwa [← dist_eq_norm])))
  have hnotskel : ∀ s ∈ Ioo (0 : ℝ) 1, γ s ∉ skel gg := by
    intro s hs
    simp only [γ, apexPath]
    split_ifs with h
    · exact h1 _ ⟨by linarith [hs.1], by linarith⟩
    · exact h2 _ ⟨by linarith, by linarith [hs.2]⟩
  -- a ball inside `U`
  have hballU : ∀ x ∈ U, ∃ ρ > 0, ball x ρ ⊆ U := fun x hx => Metric.isOpen_iff.1 hUo x hx
  have hsingle : ∀ (v : Fin q → ℝ) (ρ : ℝ) (A' : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ)), 0 < ρ →
      v ∈ U → (∀ x ∈ ball v ρ, G x = A' x) → ∃ (c' : Fin q → ℝ) (r : ℝ)
        (φ : (Fin q → ℝ) →ᴬ[ℝ] ℝ) (A₁ A₂ : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ)), 0 < r ∧
        v ∈ ball c' r ∧ ball c' r ⊆ K ∧ φ c' = 0 ∧
        ∀ x ∈ ball c' r, (φ x ≤ 0 → G x = A₁ x) ∧ (0 ≤ φ x → G x = A₂ x) := by
    intro v ρ A' hρ hv hA'
    obtain ⟨ρU, hρU, hU'⟩ := hballU v hv
    refine ⟨v, min ρ ρU, ContinuousAffineMap.const ℝ _ 0, A', A', lt_min hρ hρU,
      mem_ball_self (lt_min hρ hρU), fun x hx => hUK (hU' (ball_subset_ball (min_le_right _ _) hx)),
      rfl, fun x hx => ⟨fun _ => hA' x (ball_subset_ball (min_le_left _ _) hx),
        fun _ => hA' x (ball_subset_ball (min_le_left _ _) hx)⟩⟩
  refine ⟨c, hc, fun j hj => h3' (Sum.inr j) hj, hγU, fun s hs => ?_, fun a' b' ha' hab hb' => ?_⟩
  · rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · rw [apexPath_zero a c b]
      exact hsingle a ρa Aa hρa (by rw [← apexPath_zero a c b]; exact hγU 0 hs) hAa
    rcases eq_or_lt_of_le hs.2 with rfl | hs1
    · rw [apexPath_one a c b]
      exact hsingle b ρb Ab hρb (by rw [← apexPath_one a c b]; exact hγU 1 hs) hAb
    have hv := hUI (hγU s hs)
    obtain ⟨r, hr, φ, A₁, A₂, hφ, htwo⟩ := Walls.exists_two_piece g A hcov' hG' hv
      fun i l i' l' h h' hind => hnotskel s ⟨hs0, hs1⟩ ⟨⟨i, l⟩, ⟨i', l'⟩, h, h', hind⟩
    obtain ⟨ρU, hρU, hU'⟩ := hballU _ (hγU s hs)
    exact ⟨γ s, min r ρU, φ, A₁, A₂, lt_min hr hρU, mem_ball_self (lt_min hr hρU),
      fun x hx => hUK (hU' (ball_subset_ball (min_le_right _ _) hx)), hφ,
      fun x hx => htwo x (ball_subset_ball (min_le_left _ _) hx)⟩
  · -- finitely many wall parameters
    set J := {k : Σ i, Fin (m i) // (gg k : (Fin q → ℝ) →ᵃ[ℝ] ℝ).linear ≠ 0}
    have := Fintype.ofFinite (Σ i, Fin (m i))
    set Z : Set ℝ := ⋃ k : J, ({s | gg k (AffineMap.lineMap a c (2 * s)) = 0} ∪
      {s | gg k (AffineMap.lineMap c b (2 * s - 1)) = 0})
    have hZ : Z.Finite := by
      refine Set.finite_iUnion fun k => Set.Finite.union ?_ ?_
      · refine ((subsingleton_zero_lineMap (gg k) a c (h3 k k.2)).preimage
          (f := fun s : ℝ => 2 * s) fun x y hxy => by simpa using hxy).finite
      · have hcb : gg k c ≠ 0 := h3 k k.2
        refine ((subsingleton_zero_lineMap (gg k) b c hcb).preimage
          (f := fun s : ℝ => 1 - (2 * s - 1)) fun x y hxy => by simp at hxy; linarith).finite.subset
          fun s hs => ?_
        simp only [mem_preimage, mem_ofPred_eq]
        rw [AffineMap.lineMap_apply_one_sub]
        exact hs
    obtain ⟨s, hsI, hsZ⟩ := ((Set.Ioo_infinite hab).sdiff hZ).nonempty
    have hsI' : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hsI.1], by linarith [hsI.2]⟩
    have hv := hUI (hγU s hsI')
    have hwall : ∀ i l, g i l (γ s) = 0 → (g i l : (Fin q → ℝ) →ᵃ[ℝ] ℝ).linear = 0 := by
      intro i l h0
      by_contra hl
      apply hsZ
      refine mem_iUnion.2 ⟨⟨⟨i, l⟩, hl⟩, ?_⟩
      simp only [γ, apexPath] at h0
      split_ifs at h0
      · exact Or.inl h0
      · exact Or.inr h0
    obtain ⟨ρ, hρ, A', hA'⟩ := exists_single_piece g A hcov' hG' hv hwall
    exact ⟨s, hsI, ρ, hρ, A', hA'⟩

/-- **The generic path.** Near the midpoint of a segment `a b` inside an open set `U` (inside the
open cube and inside `K`) there is an apex `c` such that the path `a → c → b` stays in `U`, `G`
has a two-piece structure at each of its points (on a ball in `K`, with the wall through the
centre), and points where `G` is one affine map are dense along it (`exists_good_path_avoid` with
no extra functionals). -/
theorem exists_good_path {q d : ℕ} {G : (Fin q → ℝ) → Fin d → ℝ}
    (hGpl : TauCeti.IsPiecewiseAffineOn G (unitCube q)) {K U : Set (Fin q → ℝ)}
    (hUo : IsOpen U) (hUI : U ⊆ interior (unitCube q)) (hUK : U ⊆ K) {a b : Fin q → ℝ}
    {ε : ℝ} (hε : 0 < ε) (hUε : ∀ t ∈ Icc (0 : ℝ) 1, ball (AffineMap.lineMap a b t) ε ⊆ U)
    {Aa Ab : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ)} {ρa ρb : ℝ} (hρa : 0 < ρa) (hρb : 0 < ρb)
    (hAa : ∀ x ∈ ball a ρa, G x = Aa x) (hAb : ∀ x ∈ ball b ρb, G x = Ab x) :
    ∃ c ∈ ball (midpoint ℝ a b) ε, (∀ s ∈ Icc (0 : ℝ) 1, apexPath a c b s ∈ U) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∃ (c' : Fin q → ℝ) (r : ℝ) (φ : (Fin q → ℝ) →ᴬ[ℝ] ℝ)
        (A₁ A₂ : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ)), 0 < r ∧ apexPath a c b s ∈ ball c' r ∧
          ball c' r ⊆ K ∧ φ c' = 0 ∧
          ∀ x ∈ ball c' r, (φ x ≤ 0 → G x = A₁ x) ∧ (0 ≤ φ x → G x = A₂ x)) ∧
      (∀ a' b' : ℝ, 0 ≤ a' → a' < b' → b' ≤ 1 → ∃ s ∈ Ioo a' b', ∃ ρ > 0,
        ∃ A : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ), ∀ x ∈ ball (apexPath a c b s) ρ, G x = A x) := by
  obtain ⟨c, hc, -, h⟩ := exists_good_path_avoid (Empty.elim : Empty → (Fin q → ℝ) →ᴬ[ℝ] ℝ)
    hGpl hUo hUI hUK hε hUε hρa hρb hAa hAb
  exact ⟨c, hc, h⟩

end TopComb
