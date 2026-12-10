module

public import AdmissiblePrescribable.PLTop.DisjTubes

@[expose] public section

/-!
# The balls and the cut function of a step (Thm 6.1)

For the tubes `T` of the disk `Q`:
* the cut function `cut = max (ω - ε) (τ ∘ Tp⁻¹ ∘ Π)`, where `ω p = ∑_{v ∉ σ'} p v`,
  `Π p = p|_{σ'} + (ω p / #σ') 1_{σ'}` (into the affine hull of `σ'` on the simplex),
  `τ u = ‖u - c‖ - 1/2` with `c = (1/2, …, 1/2)` (sup norm, so `τ ≤ 0` on `I` and `τ < 0` on
  `int I`), and `0 < ε < μ` (the margin of `Tp`). On `σ'`, `ω = 0` and `Π = id`, so
  `{cut ≤ 0} ∩ σ' = Tp(I)`; on the simplex, `cut p ≤ 0` forces `p v ≥ μ - ε > 0` for `v ∈ σ'`,
  i.e. `p ∈ upCone σ'`;
* balls `{p ∈ |K| | dist p (pt l) < rad l}` around the points `pt l`, so small that they lie in
  `relint ρ l` (`eventually_mem_face_supp`), on them `g` has one-point fibres (`Disk.pt_loc`),
  `cut > 0` (at `pt l`: if `σ' ⊄ ρ l`, `pt l ∉ upCone σ'`; if `σ' ⊊ ρ l`, `ω (pt l) > ε` for `ε`
  small; if `σ' = ρ l`, `pt l ∉ Tp(I)`), and `g` maps them far from the compact `δ(Tm(I))`, which
  misses `g (pt l)` (`Tubes.pt_far`).
-/

noncomputable section

open Set Filter Topology Module Finset

namespace AdmissiblePrescribable

namespace DisjData

variable {r d : ℕ} {D : DisjData r d}

namespace Paths

variable {i : ℕ} {hi : i + 1 < r} {g : (Fin (D.N + 1) → ℝ) → Fin d → ℝ}
  {δ : (Fin (D.qq i) → ℝ) → Fin d → ℝ} {wX wY : Fin (D.qq i) → ℝ}
  {AX AY : (Fin (D.qq i) → ℝ) →ᵃ[ℝ] Fin d → ℝ} {P : D.Paths i hi g δ wX wY AX AY}

namespace Disk

variable {Q : P.Disk}

namespace Tubes

/-- **The balls and the cut function of a step** (see the module docstring). -/
structure Balls (T : Q.Tubes) where
  /-- The radii of the balls around the points `pt l`. -/
  rad : Q.ι → ℝ
  rad_pos : ∀ l, 0 < rad l
  /-- The cut function. -/
  cut : (Fin (D.N + 1) → ℝ) → ℝ
  cut_pl : TauCeti.IsPiecewiseAffineOn cut univ
  cut_upCone : ∀ p ∈ D.K.space, cut p ≤ 0 → p ∈ upCone (D.σ ⟨i + 1, hi⟩)
  cut_face_le : ∀ p ∈ face (D.σ ⟨i + 1, hi⟩), cut p ≤ 0 ↔ p ∈ T.Tp '' unitCube _
  cut_face_lt : ∀ p ∈ face (D.σ ⟨i + 1, hi⟩), cut p < 0 ↔ p ∈ T.Tp '' interior (unitCube _)
  ball_cut : ∀ l, ∀ p ∈ D.K.space, dist p (Q.pt l) < rad l → 0 < cut p
  ball_sub : ∀ l, ∀ p ∈ D.K.space, dist p (Q.pt l) < rad l → p ∈ openFace (Q.ρ l)
  ball_inj : ∀ l, ∀ p ∈ D.K.space, dist p (Q.pt l) < rad l →
    ∀ p' ∈ D.K.space, g p' = g p → p' = p
  ball_far : ∃ κ > 0, ∀ l, ∀ p ∈ D.K.space, dist p (Q.pt l) < rad l →
    ∀ v ∈ unitCube (D.qq i), κ ≤ dist (g p) (δ (T.Tm v))

/-- A PL function on `ℝ^n` that is `≤ 0` exactly on the unit cube and `< 0` exactly on its
interior: the maximum of `-1` and the `max (u k - 1) (-u k)`. -/
private theorem exists_cubeFun (n : ℕ) :
    ∃ τ : (Fin n → ℝ) → ℝ, TauCeti.IsPiecewiseAffineOn τ univ ∧
      (∀ u, τ u ≤ 0 ↔ u ∈ unitCube n) ∧ ∀ u, τ u < 0 ↔ u ∈ interior (unitCube n) := by
  have hcoord : ∀ k : Fin n,
      TauCeti.IsPiecewiseAffineOn (fun u : Fin n → ℝ => max (u k - 1) (-u k)) univ := by
    intro k
    have hk : TauCeti.IsPiecewiseAffineOn (fun u : Fin n → ℝ => u k) univ :=
      isPiecewiseAffineOn_affineMap (LinearMap.proj k : (Fin n → ℝ) →ₗ[ℝ] ℝ).toAffineMap univ
    exact (hk.sub (TauCeti.isPiecewiseAffineOn_const 1 univ)).max hk.neg
  have hpl : ∀ s : Finset (Fin n), TauCeti.IsPiecewiseAffineOn
      (fun u : Fin n → ℝ => s.fold max (-1) fun k => max (u k - 1) (-u k)) univ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.fold_empty] using TauCeti.isPiecewiseAffineOn_const (-1) univ
    | insert k s hk ih =>
      simp only [Finset.fold_insert hk]
      exact (hcoord k).max ih
  refine ⟨_, hpl univ, fun u => ?_, fun u => ?_⟩
  · simp only [Finset.fold_max_le, Finset.mem_univ, true_implies, max_le_iff, unitCube_eq_pi,
      mem_univ_pi, Set.mem_Icc]
    constructor
    · rintro ⟨-, h⟩ k
      exact ⟨by linarith [(h k).2], by linarith [(h k).1]⟩
    · intro h
      exact ⟨by norm_num, fun k => ⟨by linarith [(h k).2], by linarith [(h k).1]⟩⟩
  · simp only [Finset.fold_max_lt, Finset.mem_univ, true_implies, max_lt_iff,
      mem_interior_unitCube]
    constructor
    · rintro ⟨-, h⟩ k
      exact ⟨by linarith [(h k).2], by linarith [(h k).1]⟩
    · intro h
      exact ⟨by norm_num, fun k => ⟨by linarith [(h k).2], by linarith [(h k).1]⟩⟩

/-- Two points of a closed face differ by a direction of the face. -/
private theorem sub_mem_faceDir_of_mem_face' {N : ℕ} {σ : Finset (Fin (N + 1))}
    {z w : Fin (N + 1) → ℝ} (hz : z ∈ face σ) (hw : w ∈ face σ) : z - w ∈ faceDir σ := by
  refine mem_faceDir.2 ⟨?_, fun u hu => ?_⟩
  · simp only [Pi.sub_apply, Finset.sum_sub_distrib, hz.1.2, hw.1.2, sub_self]
  · simp only [Pi.sub_apply, zero_of_mem_face hz hu, zero_of_mem_face hw hu, sub_self]

/-- **The balls and the cut function of a step exist.** -/
theorem exists_balls (hg : D.StepInv i g) (hδ : D.BallInv i g δ wX wY AX AY) (T : Q.Tubes) :
    Nonempty T.Balls := by
  have hfin := Q.ι_finite
  have hσne : (D.σ ⟨i + 1, hi⟩).Nonempty := D.K.nonempty_of_mem _ (D.exact.1 _)
  have hcard : (1 : ℝ) ≤ #(D.σ ⟨i + 1, hi⟩) := Nat.one_le_cast.2 hσne.card_pos
  have hrange : LinearMap.range (edgeMap (D.σ ⟨i + 1, hi⟩)) = faceDir (D.σ ⟨i + 1, hi⟩) :=
    range_edgeMap hσne
  have hxface : D.x ⟨i + 1, hi⟩ ∈ face (D.σ ⟨i + 1, hi⟩) :=
    openFace_subset_face _ (D.x_mem_openFace _)
  -- the mass `ω` off `σ'`
  obtain ⟨ω, hω⟩ : ∃ ω : (Fin (D.N + 1) → ℝ) →ₗ[ℝ] ℝ,
      ∀ p, ω p = ∑ v ∈ univ.filter (· ∉ D.σ ⟨i + 1, hi⟩), p v :=
    ⟨∑ v ∈ univ.filter (· ∉ D.σ ⟨i + 1, hi⟩), LinearMap.proj v, fun p => by simp⟩
  have hω_nonneg : ∀ p ∈ Simplex D.N, 0 ≤ ω p := fun p hp => by
    rw [hω]
    exact Finset.sum_nonneg fun v _ => hp.1 v
  have hω_face : ∀ p ∈ face (D.σ ⟨i + 1, hi⟩), ω p = 0 := fun p hp => by
    rw [hω]
    exact Finset.sum_eq_zero fun v hv => zero_of_mem_face hp (Finset.mem_filter.1 hv).2
  have hω_zero : ∀ p ∈ Simplex D.N, ω p = 0 → p ∈ face (D.σ ⟨i + 1, hi⟩) := by
    intro p hp h0
    refine ⟨hp, fun v hv => ?_⟩
    by_contra hvσ
    rw [hω, Finset.sum_eq_zero_iff_of_nonneg fun w _ => hp.1 w] at h0
    exact mem_supp.1 hv (h0 v (Finset.mem_filter.2 ⟨Finset.mem_univ _, hvσ⟩))
  have hsum_split : ∀ p : Fin (D.N + 1) → ℝ, ∑ v ∈ D.σ ⟨i + 1, hi⟩, p v + ω p = ∑ v, p v := by
    intro p
    rw [hω, ← Finset.sum_filter_add_sum_filter_not univ (· ∈ D.σ ⟨i + 1, hi⟩),
      Finset.filter_mem_eq_inter, Finset.univ_inter]
  -- the projection `Π` onto the affine hull of `σ'`
  obtain ⟨pr, hpr⟩ : ∃ pr : (Fin (D.N + 1) → ℝ) →ₗ[ℝ] (Fin (D.N + 1) → ℝ), ∀ p v,
      pr p v = if v ∈ D.σ ⟨i + 1, hi⟩ then p v + ω p / #(D.σ ⟨i + 1, hi⟩) else 0 :=
    ⟨{ toFun := fun p v => if v ∈ D.σ ⟨i + 1, hi⟩ then p v + ω p / #(D.σ ⟨i + 1, hi⟩) else 0
       map_add' := fun p q => by
         funext v
         simp only [Pi.add_apply, map_add]
         split_ifs <;> ring
       map_smul' := fun c p => by
         funext v
         simp only [Pi.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply]
         split_ifs <;> ring }, fun _ _ => rfl⟩
  have hpr_sum : ∀ p, ∑ v, pr p v = ∑ v, p v := fun p => by
    simp only [hpr]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, mul_div_cancel₀ _ (by linarith), hsum_split]
  have hpr_face : ∀ p ∈ face (D.σ ⟨i + 1, hi⟩), pr p = p := by
    intro p hp
    funext v
    rw [hpr, hω_face p hp, zero_div, add_zero]
    split_ifs with hv
    · rfl
    · exact (zero_of_mem_face hp hv).symm
  have hslice : ∀ p : Fin (D.N + 1) → ℝ, ∑ v, p v = 1 → T.Tp (T.Tpinv (pr p)) = pr p := by
    intro p hp
    refine T.Tp_Tpinv _ (hrange ▸ mem_faceDir.2 ⟨?_, fun v hv => ?_⟩)
    · simp only [Pi.sub_apply, Finset.sum_sub_distrib, hpr_sum, hp, hxface.1.2, sub_self]
    · simp only [Pi.sub_apply, hpr, ite_eq_right hv, zero_of_mem_face hxface hv, sub_self]
  have hface_iff : ∀ p ∈ face (D.σ ⟨i + 1, hi⟩), ∀ s, p ∈ T.Tp '' s ↔ T.Tpinv p ∈ s := by
    intro p hp s
    refine ⟨?_, fun h => ⟨_, h, T.Tp_Tpinv _ (hrange ▸ sub_mem_faceDir_of_mem_face' hp hxface)⟩⟩
    rintro ⟨u, hu, rfl⟩
    rwa [T.Tpinv_Tp]
  -- the cube function `τ`
  obtain ⟨τ, hτ_pl, hτ_le, hτ_lt⟩ := exists_cubeFun (#(D.σ ⟨i + 1, hi⟩) - 1)
  -- the constant `ε`
  obtain ⟨ε, ⟨hεμ, hεpt⟩, hε⟩ : ∃ ε : ℝ,
      (ε < T.μ ∧ ∀ l, 0 < ω (Q.pt l) → ε < ω (Q.pt l)) ∧ 0 < ε := by
    have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ε < T.μ ∧ ∀ l, 0 < ω (Q.pt l) → ε < ω (Q.pt l) := by
      refine (eventually_lt_nhds T.μ_pos).and (Filter.eventually_all.2 fun l => ?_)
      by_cases hl : 0 < ω (Q.pt l)
      · filter_upwards [Iio_mem_nhds hl] with ε hε _ using hε
      · exact Filter.Eventually.of_forall fun ε h => absurd h hl
    exact ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  -- the cut function
  obtain ⟨cut, hcut⟩ : ∃ cut : (Fin (D.N + 1) → ℝ) → ℝ,
      ∀ p, cut p = max (ω p - ε) (τ (T.Tpinv (pr p))) := ⟨_, fun _ => rfl⟩
  have hcut_pl : TauCeti.IsPiecewiseAffineOn cut univ := by
    have h1 : TauCeti.IsPiecewiseAffineOn (fun p => ω p - ε) univ :=
      (isPiecewiseAffineOn_affineMap ω.toAffineMap univ).sub
        (TauCeti.isPiecewiseAffineOn_const ε univ)
    have h2 : TauCeti.IsPiecewiseAffineOn (fun p => τ (T.Tpinv (pr p))) univ :=
      (hτ_pl.comp T.Tpinv_pl (mapsTo_univ _ _)).comp
        (isPiecewiseAffineOn_affineMap pr.toAffineMap univ) (mapsTo_univ _ _)
    exact (h1.max h2).congr fun p _ => hcut p
  have hcut_upCone : ∀ p ∈ D.K.space, cut p ≤ 0 → p ∈ upCone (D.σ ⟨i + 1, hi⟩) := by
    intro p hp hcp
    rw [hcut] at hcp
    have h1 : ω p - ε ≤ 0 := (le_max_left _ _).trans hcp
    have h2 : T.Tpinv (pr p) ∈ unitCube _ := (hτ_le _).1 ((le_max_right _ _).trans hcp)
    have hω0 : 0 ≤ ω p := hω_nonneg p ⟨hp.1, hp.2.1⟩
    have hdiv : ω p / #(D.σ ⟨i + 1, hi⟩) ≤ ω p := div_le_self hω0 hcard
    refine ⟨⟨hp.1, hp.2.1⟩, fun v hv => mem_supp.2 (ne_of_gt ?_)⟩
    have hm := T.Tp_margin _ h2 v hv
    rw [hslice p hp.2.1, hpr, ite_eq_left hv] at hm
    linarith
  have hcut_face : ∀ p ∈ face (D.σ ⟨i + 1, hi⟩), cut p = max (-ε) (τ (T.Tpinv p)) := by
    intro p hp
    rw [hcut, hω_face p hp, hpr_face p hp, zero_sub]
  have hcut_face_le : ∀ p ∈ face (D.σ ⟨i + 1, hi⟩), cut p ≤ 0 ↔ p ∈ T.Tp '' unitCube _ := by
    intro p hp
    rw [hcut_face p hp, max_le_iff, hface_iff p hp, ← hτ_le]
    exact and_iff_right (by linarith)
  have hcut_face_lt : ∀ p ∈ face (D.σ ⟨i + 1, hi⟩),
      cut p < 0 ↔ p ∈ T.Tp '' interior (unitCube _) := by
    intro p hp
    rw [hcut_face p hp, max_lt_iff, hface_iff p hp, ← hτ_lt]
    exact and_iff_right (by linarith)
  -- `cut > 0` at the points `pt l`
  have hcut_pt : ∀ l, 0 < cut (Q.pt l) := by
    intro l
    have hpK := Q.pt_space l
    rcases (hω_nonneg _ ⟨hpK.1, hpK.2.1⟩).lt_or_eq with hpos | hzero
    · rw [hcut]
      exact lt_max_of_lt_left (by linarith [hεpt l hpos])
    · have hface := hω_zero _ ⟨hpK.1, hpK.2.1⟩ hzero.symm
      exact lt_of_not_ge fun h => T.pt_notMem l ((hcut_face_le _ hface).1 h)
  -- the distance from the images of the `pt l` to `δ(Tm(I))`
  have hC : IsCompact (δ '' (T.Tm '' unitCube (D.qq i))) :=
    ((isCompact_unitCube _).image (continuousOn_univ.1 T.Tm_pl.continuousOn)).image_of_continuousOn
      (hδ.pl.continuousOn.mono (T.Tm_sub.trans interior_subset))
  obtain ⟨κ, hκ, hκC⟩ := hC.exists_thickening_subset_open
    (Set.finite_range fun l => g (Q.pt l)).isClosed.isOpen_compl
    (by
      rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩ ⟨l, hl⟩
      exact T.pt_far l v hv hl.symm)
  have hfar : ∀ l, ∀ v ∈ unitCube (D.qq i), κ ≤ dist (g (Q.pt l)) (δ (T.Tm v)) := by
    intro l v hv
    by_contra hlt
    push Not at hlt
    exact hκC (Metric.mem_thickening_iff.2 ⟨_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, hlt⟩) ⟨l, rfl⟩
  -- the properties near each `pt l`
  have hev : ∀ l, ∀ᶠ p in 𝓝 (Q.pt l), p ∈ D.K.space →
      0 < cut p ∧ p ∈ openFace (Q.ρ l) ∧ (∀ p' ∈ D.K.space, g p' = g p → p' = p) ∧
        ∀ v ∈ unitCube (D.qq i), κ / 2 ≤ dist (g p) (δ (T.Tm v)) := by
    intro l
    have hpK := Q.pt_space l
    have hsupp : supp (Q.pt l) = Q.ρ l := (Q.pt_mem l).2
    have h1 : ∀ᶠ p in 𝓝 (Q.pt l), 0 < cut p :=
      continuousAt_const.eventually_lt (continuousOn_univ.1 hcut_pl.continuousOn).continuousAt
        (hcut_pt l)
    have h2 := eventually_mem_face_supp D.card_faces hpK (by rw [hsupp]; exact (Q.ρ_mem l).2)
    have h3 : ∀ᶠ p in 𝓝 (Q.pt l), ∀ v ∈ Q.ρ l, 0 < p v :=
      (Filter.eventually_all_finset _).2 fun v hv => continuousAt_const.eventually_lt
        (continuous_apply v).continuousAt (pos_of_mem_openFace (Q.pt_mem l) hv)
    obtain ⟨ε₁, hε₁, hinj⟩ := Q.pt_loc l
    have h4 : ∀ᶠ p in 𝓝 (Q.pt l), p ∈ D.K.space → ∀ p' ∈ D.K.space, g p' = g p → p' = p :=
      Metric.eventually_nhds_iff.2 ⟨ε₁, hε₁, fun p hp hpK' => hinj p hpK' hp⟩
    have h5 : ∀ᶠ p in 𝓝 (Q.pt l), p ∈ D.K.space → g p ∈ Metric.ball (g (Q.pt l)) (κ / 2) :=
      eventually_nhdsWithin_iff.1 ((hg.continuousOn _ hpK).eventually
        (Metric.ball_mem_nhds _ (half_pos hκ)))
    filter_upwards [h1, h2, h3, h4, h5] with p hp1 hp2 hp3 hp4 hp5 hpK'
    refine ⟨hp1, ?_, hp4 hpK', fun v hv => ?_⟩
    · have hf := hp2 hpK'
      rw [hsupp] at hf
      exact ⟨hf.1, Finset.Subset.antisymm hf.2 fun w hw => mem_supp.2 (hp3 w hw).ne'⟩
    · have h6 := hfar l v hv
      have h7 := dist_triangle (g (Q.pt l)) (g p) (δ (T.Tm v))
      have h8 := Metric.mem_ball.1 (hp5 hpK')
      rw [dist_comm] at h8
      linarith
  choose rad hrad hP using fun l => Metric.eventually_nhds_iff.1 (hev l)
  exact ⟨{
    rad := rad
    rad_pos := hrad
    cut := cut
    cut_pl := hcut_pl
    cut_upCone := hcut_upCone
    cut_face_le := hcut_face_le
    cut_face_lt := hcut_face_lt
    ball_cut := fun l p hp hd => (hP l hd hp).1
    ball_sub := fun l p hp hd => (hP l hd hp).2.1
    ball_inj := fun l p hp hd => (hP l hd hp).2.2.1
    ball_far := ⟨κ / 2, half_pos hκ, fun l p hp hd => (hP l hd hp).2.2.2⟩ }⟩

namespace Balls

variable {T : Q.Tubes} (B : T.Balls)

/-- The ball around `pt l`, in `|K|`. -/
def ball (l : Q.ι) : Set (Fin (D.N + 1) → ℝ) := {p | p ∈ D.K.space ∧ dist p (Q.pt l) < B.rad l}

end Balls

end Tubes

end Disk

end Paths

end DisjData

end AdmissiblePrescribable
