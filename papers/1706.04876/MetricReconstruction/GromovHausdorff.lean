module

public import MetricReconstruction.Basic
public import TopComb.GromovHausdorff.Gluing
public import TopComb.GromovHausdorff.Hausdorff
public import TopComb.MetricThickening.Isometry

@[expose] public section

/-!
# Metric thickenings and the Gromov–Hausdorff distance: Appendix A of arXiv:1706.04876

If `d_GH(X, Y) < ε`, then `X` and `Y` embed isometrically in the space `Z` obtained by gluing
them along a correspondence (`TopComb.exists_isometry_of_correspondenceEGHDist_lt`), with every
point of each image within `ε` of a paired point of the other. Push-forward embeds the
thickenings of `X` and `Y` isometrically in the space of finite laws on `Z`
(`TopComb.FiniteProbability.isometry_map`), and `d_GH` is at most the Hausdorff distance of the
images.

* Lemma A.1: if every law of `K^m` is within `r` of a Dirac mass, and likewise for `L^m`, then
  `d_GH(K^m, L^m) ≤ r + d_GH(X, Y)`: a law `μ` near `δ_x` is within `r + ε` of `δ_y` for a point
  `y` paired with `x` (`correspondenceEGHDist_complexThickening_le`). This applies to the
  Vietoris–Rips thickenings (a support point) and the Čech thickenings (a common point of the
  balls).
* Lemma A.3, `≤`: `VR^m(X; ∞)` is the space of all finite laws on `X`, and pushing a law forward
  along a choice of paired points moves it by at most `ε`.
-/

noncomputable section

open TopComb Metric
open scoped ENNReal

namespace MetricReconstruction

universe u v

variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]

/-- To bound a quantity by `ofReal r + d_GH(X, Y)`, it suffices to bound it by `ofReal (r + ε)`
for every `ε > 0` with `d_GH(X, Y) < ε`. -/
theorem le_ofReal_add_correspondenceEGHDist {a : ℝ≥0∞} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ ε : ℝ, 0 < ε → correspondenceEGHDist X Y < ENNReal.ofReal ε →
      a ≤ ENNReal.ofReal (r + ε)) :
    a ≤ ENNReal.ofReal r + correspondenceEGHDist X Y := by
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ hfin => ?_
  have hd : correspondenceEGHDist X Y ≠ ⊤ := fun h' => by simp [h'] at hfin
  have hδ' : (0 : ℝ) < δ := hδ
  have hε : 0 < (correspondenceEGHDist X Y).toReal + δ := by positivity
  have hlt : correspondenceEGHDist X Y <
      ENNReal.ofReal ((correspondenceEGHDist X Y).toReal + δ) := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hδ'.le, ENNReal.ofReal_toReal hd,
      ENNReal.ofReal_coe_nnreal]
    exact ENNReal.lt_add_right hd (by simpa using hδ.ne')
  refine (h _ hε hlt).trans_eq ?_
  rw [ENNReal.ofReal_add hr hε.le, ENNReal.ofReal_add ENNReal.toReal_nonneg hδ'.le,
    ENNReal.ofReal_toReal hd, ENNReal.ofReal_coe_nnreal, add_assoc]

section LemmaA1

variable {S T : Type*} [SetLike S (Finset X)] [SetLike T (Finset Y)] (K : S) (L : T)

/-- Lemma A.1 of arXiv:1706.04876 for any complexes: if every point is a vertex and every law of
`K^m` and of `L^m` is within distance `r` of a Dirac mass, then
`d_GH(K^m, L^m) ≤ r + d_GH(X, Y)`. -/
theorem correspondenceEGHDist_complexThickening_le {r : ℝ} (hr : 0 ≤ r)
    (hKs : ∀ x : X, ({x} : Finset X) ∈ K) (hLs : ∀ y : Y, ({y} : Finset Y) ∈ L)
    (hK : ∀ μ : ComplexThickening K, ∃ x, dist μ.1 (FiniteProbability.dirac x) ≤ r)
    (hL : ∀ ν : ComplexThickening L, ∃ y, dist ν.1 (FiniteProbability.dirac y) ≤ r) :
    correspondenceEGHDist (ComplexThickening K) (ComplexThickening L) ≤
      ENNReal.ofReal r + correspondenceEGHDist X Y := by
  refine le_ofReal_add_correspondenceEGHDist hr fun ε hε hlt => ?_
  obtain ⟨Z, _, φ, ψ, R, hφ, hψ, hR, hRd⟩ := exists_isometry_of_correspondenceEGHDist_lt hε hlt
  let Φ : ComplexThickening K → FiniteProbability Z := fun μ => FiniteProbability.map φ μ.1
  let Ψ : ComplexThickening L → FiniteProbability Z := fun ν => FiniteProbability.map ψ ν.1
  have hΦ : Isometry Φ := (FiniteProbability.isometry_map φ hφ).comp
    (Isometry.of_dist_eq fun _ _ => rfl : Isometry (Subtype.val : ComplexThickening K → _))
  have hΨ : Isometry Ψ := (FiniteProbability.isometry_map ψ hψ).comp
    (Isometry.of_dist_eq fun _ _ => rfl : Isometry (Subtype.val : ComplexThickening L → _))
  refine (correspondenceEGHDist_le_hausdorffEDist_range hΦ hΨ).trans
    (hausdorffEDist_le_of_mem_edist ?_ ?_)
  · rintro _ ⟨μ, rfl⟩
    obtain ⟨x, hx⟩ := hK μ
    obtain ⟨y, hxy⟩ := hR.exists_right x
    refine ⟨Ψ (ComplexThickening.diracMap hLs y), Set.mem_range_self _, ?_⟩
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    calc dist (Φ μ) (Ψ (ComplexThickening.diracMap hLs y))
        ≤ dist (Φ μ) (FiniteProbability.map φ (FiniteProbability.dirac x)) +
          dist (FiniteProbability.map φ (FiniteProbability.dirac x))
            (Ψ (ComplexThickening.diracMap hLs y)) := dist_triangle _ _ _
      _ ≤ r + ε := by
        refine add_le_add ?_ ?_
        · rw [(FiniteProbability.isometry_map φ hφ).dist_eq]; exact hx
        · change dist (FiniteProbability.map φ (FiniteProbability.dirac x))
            (FiniteProbability.map ψ (FiniteProbability.dirac y)) ≤ ε
          rw [FiniteProbability.map_dirac, FiniteProbability.map_dirac,
            FiniteProbability.dist_dirac]
          exact hRd _ hxy
  · rintro _ ⟨ν, rfl⟩
    obtain ⟨y, hy⟩ := hL ν
    obtain ⟨x, hxy⟩ := hR.exists_left y
    refine ⟨Φ (ComplexThickening.diracMap hKs x), Set.mem_range_self _, ?_⟩
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    calc dist (Ψ ν) (Φ (ComplexThickening.diracMap hKs x))
        ≤ dist (Ψ ν) (FiniteProbability.map ψ (FiniteProbability.dirac y)) +
          dist (FiniteProbability.map ψ (FiniteProbability.dirac y))
            (Φ (ComplexThickening.diracMap hKs x)) := dist_triangle _ _ _
      _ ≤ r + ε := by
        refine add_le_add ?_ ?_
        · rw [(FiniteProbability.isometry_map ψ hψ).dist_eq]; exact hy
        · change dist (FiniteProbability.map ψ (FiniteProbability.dirac y))
            (FiniteProbability.map φ (FiniteProbability.dirac x)) ≤ ε
          rw [FiniteProbability.map_dirac, FiniteProbability.map_dirac,
            FiniteProbability.dist_dirac, dist_comm]
          exact hRd _ hxy

end LemmaA1

/-- A law of `VR^m_≤(X; r)` is within distance `r` of the Dirac mass at a support point. -/
theorem exists_dist_dirac_le_vietorisRipsLe {r : ℝ}
    (μ : ComplexThickening (vietorisRipsLe X r)) :
    ∃ x, dist μ.1 (FiniteProbability.dirac x) ≤ r := by
  obtain ⟨x, hx⟩ := μ.1.support_nonempty
  refine ⟨x, ?_⟩
  rw [FiniteProbability.dist_dirac_right]
  refine (FiniteProbability.linearExt_mono (g := fun _ => r) _ fun y hy => μ.2.2 y hy x hx).trans_eq
    (FiniteProbability.linearExt_const r _)

/-- A law of `VR^m_<(X; r)` is within distance `r` of the Dirac mass at a support point. -/
theorem exists_dist_dirac_le_vietorisRipsLt {r : ℝ}
    (μ : ComplexThickening (vietorisRipsLt X r)) :
    ∃ x, dist μ.1 (FiniteProbability.dirac x) ≤ r := by
  obtain ⟨x, hx⟩ := μ.1.support_nonempty
  refine ⟨x, ?_⟩
  rw [FiniteProbability.dist_dirac_right]
  refine (FiniteProbability.linearExt_mono (g := fun _ => r) _
    fun y hy => (μ.2.2 y hy x hx).le).trans_eq (FiniteProbability.linearExt_const r _)

/-- A law of `Č^m_<(X; r)` is within distance `r` of the Dirac mass at a common point of the
balls of its support. -/
theorem exists_dist_dirac_le_cechLt {r : ℝ} (μ : ComplexThickening (cechLt X r)) :
    ∃ x, dist μ.1 (FiniteProbability.dirac x) ≤ r := by
  obtain ⟨-, z, hz⟩ := μ.2
  refine ⟨z, ?_⟩
  rw [FiniteProbability.dist_dirac_right]
  refine (FiniteProbability.linearExt_mono (g := fun _ => r) _ fun y hy => by
    have := hz y hy
    rw [Metric.mem_ball, dist_comm] at this
    exact this.le).trans_eq (FiniteProbability.linearExt_const r _)

/-- A law of `Č^m_≤(X; r)` is within distance `r` of the Dirac mass at a common point of the
closed balls of its support. -/
theorem exists_dist_dirac_le_cechLe {r : ℝ} (μ : ComplexThickening (cechLe X r)) :
    ∃ x, dist μ.1 (FiniteProbability.dirac x) ≤ r := by
  obtain ⟨-, z, hz⟩ := μ.2
  refine ⟨z, ?_⟩
  rw [FiniteProbability.dist_dirac_right]
  refine (FiniteProbability.linearExt_mono (g := fun _ => r) _ fun y hy => by
    have := Metric.closure_ball_subset_closedBall (hz y hy)
    rw [Metric.mem_closedBall, dist_comm] at this
    exact this).trans_eq (FiniteProbability.linearExt_const r _)

section Bounds

variable {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]

/-- A correspondence all of whose distance deviations are at most `c` gives `d_GH ≤ c/2`. -/
theorem correspondenceEGHDist_le_of_forall {R : Set (A × B)} (hR : IsCorrespondence R) {c : ℝ}
    (h : ∀ p ∈ R, ∀ q ∈ R, |dist p.1 q.1 - dist p.2 q.2| ≤ c) :
    correspondenceEGHDist A B ≤ ENNReal.ofReal (c / 2) := by
  have hd : edistortion R ≤ ENNReal.ofReal c := edistortion_le_iff.mpr fun p hp q hq => by
    rw [edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (h p hp q hq)
  rw [correspondenceEGHDist_def, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat]
  gcongr
  exact (iInf₂_le R hR).trans hd

/-- If every correspondence has, for every `η > 0`, a distance deviation at least `c − η`, then
`d_GH ≥ c/2`. -/
theorem le_correspondenceEGHDist_of_forall {c : ℝ}
    (h : ∀ R : Set (A × B), IsCorrespondence R → ∀ η : ℝ, 0 < η →
      ∃ p ∈ R, ∃ q ∈ R, c - η ≤ |dist p.1 q.1 - dist p.2 q.2|) :
    ENNReal.ofReal (c / 2) ≤ correspondenceEGHDist A B := by
  rw [correspondenceEGHDist_def, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat]
  gcongr
  refine le_iInf₂ fun R hR => ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
  obtain ⟨p, hp, q, hq, hpq⟩ := h R hR η hη
  calc ENNReal.ofReal c = ENNReal.ofReal ((c - η) + η) := by ring_nf
    _ ≤ ENNReal.ofReal (c - η) + ENNReal.ofReal η := ENNReal.ofReal_add_le
    _ ≤ edistortion R + η := by
        rw [ENNReal.ofReal_coe_nnreal]
        gcongr
        refine le_trans ?_ (edist_dist_le_edistortion hp hq)
        rw [edist_dist, Real.dist_eq]
        exact ENNReal.ofReal_le_ofReal hpq

/-- Two two-point spaces are at Gromov–Hausdorff distance half the difference of their
diameters. -/
theorem correspondenceEGHDist_twoPoint {a b : A} (hA : ∀ p, p = a ∨ p = b) {c d : B}
    (hB : ∀ q, q = c ∨ q = d) :
    correspondenceEGHDist A B = ENNReal.ofReal (|dist a b - dist c d| / 2) := by
  have hdA : ∀ p p' : A, dist p p' = 0 ∨ dist p p' = dist a b := by
    intro p p'
    rcases hA p with rfl | rfl <;> rcases hA p' with rfl | rfl <;> simp [dist_comm]
  have hdB : ∀ q q' : B, dist q q' = 0 ∨ dist q q' = dist c d := by
    intro q q'
    rcases hB q with rfl | rfl <;> rcases hB q' with rfl | rfl <;> simp [dist_comm]
  refine le_antisymm (correspondenceEGHDist_le_of_forall (R := {(a, c), (b, d)}) ?_ ?_)
    (le_correspondenceEGHDist_of_forall fun R hR η hη => ?_)
  · refine ⟨fun p => ?_, fun q => ?_⟩
    · rcases hA p with rfl | rfl
      · exact ⟨c, Set.mem_insert _ _⟩
      · exact ⟨d, Set.mem_insert_of_mem _ rfl⟩
    · rcases hB q with rfl | rfl
      · exact ⟨a, Set.mem_insert _ _⟩
      · exact ⟨b, Set.mem_insert_of_mem _ rfl⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro p (rfl | rfl) q (rfl | rfl) <;> simp [dist_comm]
  · obtain ⟨q₁, h₁⟩ := hR.exists_right a
    obtain ⟨q₂, h₂⟩ := hR.exists_right b
    obtain ⟨p₁, h₃⟩ := hR.exists_left c
    obtain ⟨p₂, h₄⟩ := hR.exists_left d
    have hab := dist_nonneg (x := a) (y := b)
    have hcd := dist_nonneg (x := c) (y := d)
    rcases le_total (dist c d) (dist a b) with hle | hle
    · refine ⟨_, h₁, _, h₂, ?_⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact le_trans (by rcases hdB q₁ q₂ with h | h <;> rw [h] <;> linarith) (le_abs_self _)
    · refine ⟨_, h₃, _, h₄, ?_⟩
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      exact le_trans (by rcases hdA p₁ p₂ with h | h <;> rw [h] <;> linarith) (neg_le_abs _)

/-- A two-point space at distance `D` and a space isometric to an interval of length at most `D`
are at Gromov–Hausdorff distance `D/2`. For the lower bound, the points of the interval paired
with the two points cover it, so by connectedness some of them are arbitrarily close. -/
theorem correspondenceEGHDist_twoPoint_interval {a b : A} (hA : ∀ p, p = a ∨ p = b) (m : B → ℝ)
    (hm : ∀ q q', dist q q' = |m q - m q'|) {c d : ℝ} (hcd : c ≤ d)
    (hrange : Set.range m = Set.Icc c d) (hL : d - c ≤ dist a b) :
    correspondenceEGHDist A B = ENNReal.ofReal (dist a b / 2) := by
  have hmem : ∀ q, m q ∈ Set.Icc c d := fun q => hrange ▸ Set.mem_range_self q
  obtain ⟨qc, hqc⟩ : c ∈ Set.range m := hrange ▸ Set.left_mem_Icc.mpr hcd
  obtain ⟨qd, hqd⟩ : d ∈ Set.range m := hrange ▸ Set.right_mem_Icc.mpr hcd
  have hD := dist_nonneg (x := a) (y := b)
  refine le_antisymm (correspondenceEGHDist_le_of_forall
    (R := {pq | (pq.1 = a ∧ m pq.2 ≤ (c + d) / 2) ∨ (pq.1 = b ∧ (c + d) / 2 ≤ m pq.2)}) ?_ ?_)
    (le_correspondenceEGHDist_of_forall fun R hR η hη => ?_)
  · constructor
    · intro p
      rcases hA p with rfl | rfl
      · exact ⟨qc, Or.inl ⟨rfl, by rw [hqc]; linarith⟩⟩
      · exact ⟨qd, Or.inr ⟨rfl, by rw [hqd]; linarith⟩⟩
    · intro q
      rcases le_total (m q) ((c + d) / 2) with h | h
      · exact ⟨a, Or.inl ⟨rfl, h⟩⟩
      · exact ⟨b, Or.inr ⟨rfl, h⟩⟩
  · rintro ⟨p, q⟩ hpq ⟨p', q'⟩ hpq'
    simp only [Set.mem_ofPred_eq] at hpq hpq'
    rw [hm]
    have hq := hmem q
    have hq' := hmem q'
    have ht0 : 0 ≤ |m q - m q'| := abs_nonneg _
    have ht : |m q - m q'| ≤ d - c :=
      abs_sub_le_iff.mpr ⟨by linarith [hq.2, hq'.1], by linarith [hq.1, hq'.2]⟩
    rcases hpq with ⟨hp, h1⟩ | ⟨hp, h1⟩ <;> rcases hpq' with ⟨hp', h2⟩ | ⟨hp', h2⟩ <;>
      simp only [hp, hp', dist_self, dist_comm b a] <;> rw [abs_le] <;> constructor <;> linarith
  · let Pa : Set B := {q | (a, q) ∈ R}
    let Pb : Set B := {q | (b, q) ∈ R}
    obtain ⟨qa, hqa⟩ := hR.exists_right a
    obtain ⟨qb, hqb⟩ := hR.exists_right b
    have hcover : Set.Icc c d ⊆ closure (m '' Pa) ∪ closure (m '' Pb) := by
      intro s hs
      rw [← hrange] at hs
      obtain ⟨q, rfl⟩ := hs
      obtain ⟨p, hp⟩ := hR.exists_left q
      rcases hA p with rfl | rfl
      · exact Or.inl (subset_closure ⟨q, hp, rfl⟩)
      · exact Or.inr (subset_closure ⟨q, hp, rfl⟩)
    obtain ⟨s, -, hsa, hsb⟩ := isPreconnected_closed_iff.mp isPreconnected_Icc _ _
      isClosed_closure isClosed_closure hcover ⟨m qa, hmem qa, subset_closure ⟨qa, hqa, rfl⟩⟩
      ⟨m qb, hmem qb, subset_closure ⟨qb, hqb, rfl⟩⟩
    obtain ⟨_, ⟨q₁, hq₁, rfl⟩, h₁⟩ := Metric.mem_closure_iff.mp hsa (η / 2) (half_pos hη)
    obtain ⟨_, ⟨q₂, hq₂, rfl⟩, h₂⟩ := Metric.mem_closure_iff.mp hsb (η / 2) (half_pos hη)
    refine ⟨(a, q₁), hq₁, (b, q₂), hq₂, ?_⟩
    have h12 : dist q₁ q₂ < η := by
      rw [hm]
      rw [Real.dist_eq] at h₁ h₂
      calc |m q₁ - m q₂| ≤ |s - m q₁| + |s - m q₂| := by
            rw [abs_sub_comm s (m q₁)]; exact abs_sub_le _ _ _
        _ < η / 2 + η / 2 := add_lt_add h₁ h₂
        _ = η := by ring
    exact le_trans (by linarith) (le_abs_self _)

end Bounds

/-- Two empty spaces are at Gromov–Hausdorff distance `0`. -/
theorem correspondenceEGHDist_of_isEmpty {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    [IsEmpty A] [IsEmpty B] : correspondenceEGHDist A B = 0 := by
  refine le_antisymm ((correspondenceEGHDist_le_of_forall (R := ∅)
    ⟨fun a => isEmptyElim a, fun b => isEmptyElim b⟩ (c := 0) fun _ h => h.elim).trans ?_)
    (by simp)
  simp

/-- At a scale where both thickenings are empty, every bound on their distance holds. -/
theorem correspondenceEGHDist_le_of_isEmpty {A B : Type*} [PseudoMetricSpace A]
    [PseudoMetricSpace B] (hA : IsEmpty A) (hB : IsEmpty B) (c : ℝ≥0∞) :
    correspondenceEGHDist A B ≤ c := by
  rw [correspondenceEGHDist_of_isEmpty]
  simp

theorem isEmpty_vietorisRipsLe_of_neg {Z : Type*} [MetricSpace Z] {r : ℝ} (hr : r < 0) :
    IsEmpty (ComplexThickening (vietorisRipsLe Z r)) :=
  ⟨fun μ => by
    obtain ⟨x, hx⟩ := μ.1.support_nonempty
    have := μ.2.2 x hx x hx
    rw [dist_self] at this
    linarith⟩

theorem isEmpty_cechLt_of_nonpos {Z : Type*} [MetricSpace Z] {r : ℝ} (hr : r ≤ 0) :
    IsEmpty (ComplexThickening (cechLt Z r)) :=
  ⟨fun μ => by
    obtain ⟨x, hx⟩ := μ.1.support_nonempty
    obtain ⟨-, z, hz⟩ := μ.2
    have := hz x hx
    rw [Metric.ball_eq_empty.mpr hr] at this
    exact this⟩

theorem isEmpty_cechLe_of_nonpos {Z : Type*} [MetricSpace Z] {r : ℝ} (hr : r ≤ 0) :
    IsEmpty (ComplexThickening (cechLe Z r)) :=
  ⟨fun μ => by
    obtain ⟨x, hx⟩ := μ.1.support_nonempty
    obtain ⟨-, z, hz⟩ := μ.2
    have := hz x hx
    rw [Metric.ball_eq_empty.mpr hr, closure_empty] at this
    exact this⟩

/-- **Lemma A.1** of arXiv:1706.04876 for `VR^m_≤`:
`d_GH(VR^m_≤(X; r), VR^m_≤(Y; r)) ≤ r + d_GH(X, Y)`. -/
theorem lemma_A_1_vietorisRipsLe (r : ℝ) :
    correspondenceEGHDist (ComplexThickening (vietorisRipsLe X r))
        (ComplexThickening (vietorisRipsLe Y r)) ≤
      ENNReal.ofReal r + correspondenceEGHDist X Y := by
  rcases le_or_gt 0 r with hr | hr
  · exact correspondenceEGHDist_complexThickening_le _ _ hr (singleton_mem_vietorisRipsLe hr)
      (singleton_mem_vietorisRipsLe hr) exists_dist_dirac_le_vietorisRipsLe
      exists_dist_dirac_le_vietorisRipsLe
  · exact correspondenceEGHDist_le_of_isEmpty (isEmpty_vietorisRipsLe_of_neg hr)
      (isEmpty_vietorisRipsLe_of_neg hr) _

/-- **Lemma A.1** of arXiv:1706.04876 for `VR^m_<`:
`d_GH(VR^m_<(X; r), VR^m_<(Y; r)) ≤ r + d_GH(X, Y)`. -/
theorem lemma_A_1_vietorisRipsLt (r : ℝ) :
    correspondenceEGHDist (ComplexThickening (vietorisRipsLt X r))
        (ComplexThickening (vietorisRipsLt Y r)) ≤
      ENNReal.ofReal r + correspondenceEGHDist X Y := by
  rcases le_or_gt r 0 with hr | hr
  · exact correspondenceEGHDist_le_of_isEmpty (isEmpty_vietorisRipsLt hr)
      (isEmpty_vietorisRipsLt hr) _
  · exact correspondenceEGHDist_complexThickening_le _ _ hr.le (singleton_mem_vietorisRipsLt hr)
      (singleton_mem_vietorisRipsLt hr) exists_dist_dirac_le_vietorisRipsLt
      exists_dist_dirac_le_vietorisRipsLt

/-- **Lemma A.1** of arXiv:1706.04876 for `Č^m_<`:
`d_GH(Č^m_<(X; r), Č^m_<(Y; r)) ≤ r + d_GH(X, Y)`. -/
theorem lemma_A_1_cechLt (r : ℝ) :
    correspondenceEGHDist (ComplexThickening (cechLt X r)) (ComplexThickening (cechLt Y r)) ≤
      ENNReal.ofReal r + correspondenceEGHDist X Y := by
  rcases le_or_gt r 0 with hr | hr
  · exact correspondenceEGHDist_le_of_isEmpty (isEmpty_cechLt_of_nonpos hr)
      (isEmpty_cechLt_of_nonpos hr) _
  · exact correspondenceEGHDist_complexThickening_le _ _ hr.le (singleton_mem_cechLt hr)
      (singleton_mem_cechLt hr) exists_dist_dirac_le_cechLt exists_dist_dirac_le_cechLt

/-- **Lemma A.1** of arXiv:1706.04876 for `Č^m_≤`:
`d_GH(Č^m_≤(X; r), Č^m_≤(Y; r)) ≤ r + d_GH(X, Y)`. -/
theorem lemma_A_1_cechLe (r : ℝ) :
    correspondenceEGHDist (ComplexThickening (cechLe X r)) (ComplexThickening (cechLe Y r)) ≤
      ENNReal.ofReal r + correspondenceEGHDist X Y := by
  rcases le_or_gt r 0 with hr | hr
  · exact correspondenceEGHDist_le_of_isEmpty (isEmpty_cechLe_of_nonpos hr)
      (isEmpty_cechLe_of_nonpos hr) _
  · exact correspondenceEGHDist_complexThickening_le _ _ hr.le (singleton_mem_cechLe hr)
      (singleton_mem_cechLe hr) exists_dist_dirac_le_cechLe exists_dist_dirac_le_cechLe

/-- **Lemma A.3** of arXiv:1706.04876, the inequality `≤`: `VR^m(X; ∞)` is the space of all finitely
supported probability laws on `X`, and `d_GH(VR^m(X; ∞), VR^m(Y; ∞)) ≤ d_GH(X, Y)`. -/
theorem lemma_A_3_le :
    correspondenceEGHDist (FiniteProbability X) (FiniteProbability Y) ≤
      correspondenceEGHDist X Y := by
  have h := le_ofReal_add_correspondenceEGHDist (X := X) (Y := Y)
    (a := correspondenceEGHDist (FiniteProbability X) (FiniteProbability Y)) le_rfl
    fun ε hε hlt => ?_
  · simpa using h
  obtain ⟨Z, _, φ, ψ, R, hφ, hψ, hR, hRd⟩ := exists_isometry_of_correspondenceEGHDist_lt hε hlt
  choose g hg using hR.exists_right
  choose k hk using hR.exists_left
  refine (correspondenceEGHDist_le_hausdorffEDist_range (FiniteProbability.isometry_map φ hφ)
    (FiniteProbability.isometry_map ψ hψ)).trans (hausdorffEDist_le_of_mem_edist ?_ ?_)
  · rintro _ ⟨μ, rfl⟩
    refine ⟨FiniteProbability.map ψ (FiniteProbability.map g μ), Set.mem_range_self _, ?_⟩
    rw [edist_dist, zero_add]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [FiniteProbability.map_map]
    refine (FiniteProbability.dist_map_map_le _ _ μ).trans ?_
    rw [← FiniteProbability.linearExt_const ε μ]
    exact FiniteProbability.linearExt_mono _ fun x _ => hRd _ (hg x)
  · rintro _ ⟨ν, rfl⟩
    refine ⟨FiniteProbability.map φ (FiniteProbability.map k ν), Set.mem_range_self _, ?_⟩
    rw [edist_dist, zero_add]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [FiniteProbability.map_map]
    refine (FiniteProbability.dist_map_map_le _ _ ν).trans ?_
    rw [← FiniteProbability.linearExt_const ε ν]
    exact FiniteProbability.linearExt_mono _ fun y _ => by
      rw [Function.comp_apply, dist_comm]; exact hRd _ (hk y)

section RemarkA2

/-- The two-point set `{−s, s} ⊆ ℝ`. -/
def symmPair (s : ℝ) : Set ℝ := {-s, s}

/-- The point `−s` of `{−s, s}`. -/
def symmPair.left (s : ℝ) : symmPair s := ⟨-s, Set.mem_insert _ _⟩

/-- The point `s` of `{−s, s}`. -/
def symmPair.right (s : ℝ) : symmPair s := ⟨s, Set.mem_insert_of_mem _ rfl⟩

theorem symmPair.cases {s : ℝ} (p : symmPair s) : p = symmPair.left s ∨ p = symmPair.right s := by
  rcases p with ⟨x, hx⟩
  rcases hx with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem symmPair.dist_left_right {s : ℝ} (hs : 0 ≤ s) :
    dist (symmPair.left s) (symmPair.right s) = 2 * s := by
  rw [Subtype.dist_eq, Real.dist_eq]
  change |-s - s| = 2 * s
  rw [show -s - s = -(2 * s) by ring, abs_neg, abs_of_nonneg (by linarith)]

theorem symmPair.left_ne_right {s : ℝ} (hs : 0 < s) : symmPair.left s ≠ symmPair.right s := by
  intro h
  have := congrArg Subtype.val h
  change -s = s at this
  linarith

theorem symmPair.dist_le {s : ℝ} (hs : 0 ≤ s) (p q : symmPair s) : dist p q ≤ 2 * s := by
  rcases symmPair.cases p with rfl | rfl <;> rcases symmPair.cases q with rfl | rfl <;>
    simp only [dist_self, symmPair.dist_left_right hs, dist_comm (symmPair.right s)] <;> linarith

/-- The space `X = {−(r+ε)/2, (r+ε)/2} ⊆ ℝ` of Remark A.2 of arXiv:1706.04876. -/
abbrev remarkA2X (r ε : ℝ) : Set ℝ := symmPair ((r + ε) / 2)

/-- The space `Y = {−(r−ε)/2, (r−ε)/2} ⊆ ℝ` of Remark A.2 of arXiv:1706.04876. -/
abbrev remarkA2Y (r ε : ℝ) : Set ℝ := symmPair ((r - ε) / 2)

theorem FiniteProbability.eq_dirac_of_support_eq {α : Type*} {μ : FiniteProbability α} {x : α}
    (h : μ.weights.support = {x}) : μ = FiniteProbability.dirac x := by
  have h' := (Convexity.StdSimplex.support_weights_eq_singleton (w := μ.toStdSimplex)).mp h
  change μ = ⟨Convexity.StdSimplex.single x⟩
  rw [← h']

/-- If no face contains both points of `{−s, s}`, every law of the thickening is a Dirac mass. -/
theorem symmPair.eq_dirac {s : ℝ} {S : Type*} [SetLike S (Finset (symmPair s))]
    {K : S} (hK : ∀ σ ∈ K, ∀ x ∈ σ, ∀ y ∈ σ, x = y) (μ : ComplexThickening K) :
    μ.1 = FiniteProbability.dirac (symmPair.left s) ∨
      μ.1 = FiniteProbability.dirac (symmPair.right s) := by
  obtain ⟨x, hx⟩ := μ.1.support_nonempty
  have hsupp : μ.1.weights.support = {x} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy => hK _ μ.2 y hy x hx⟩
  rcases symmPair.cases x with rfl | rfl
  · exact Or.inl (FiniteProbability.eq_dirac_of_support_eq hsupp)
  · exact Or.inr (FiniteProbability.eq_dirac_of_support_eq hsupp)

/-- On `{−s, s}`, the masses of a law at the two points add up to one. -/
theorem symmPair.weights_add {s : ℝ} (hs : 0 < s) (μ : FiniteProbability (symmPair s)) :
    μ.weights (symmPair.left s) + μ.weights (symmPair.right s) = 1 := by
  classical
  have h := μ.total
  rw [Finsupp.sum_of_support_subset μ.weights (s := {symmPair.left s, symmPair.right s})
    (fun p _ => by rcases symmPair.cases p with rfl | rfl <;> simp) _ (fun _ _ => rfl),
    Finset.sum_pair (symmPair.left_ne_right hs)] at h
  exact h

/-- A law on `{−s, s}` is the convex combination of the two Dirac masses with the mass at `s` as
parameter. -/
theorem symmPair.eq_mix {s : ℝ} (hs : 0 < s) (μ : FiniteProbability (symmPair s)) :
    μ = FiniteProbability.mix ⟨μ.weights (symmPair.right s), μ.nonneg _,
      by linarith [symmPair.weights_add hs μ, μ.nonneg (symmPair.left s)]⟩
      (FiniteProbability.dirac (symmPair.left s)) (FiniteProbability.dirac (symmPair.right s)) := by
  have hne := symmPair.left_ne_right hs
  have hadd := symmPair.weights_add hs μ
  ext p
  rcases symmPair.cases p with rfl | rfl
  · simp [FiniteProbability.weights_mix, hne]
    linarith
  · simp [FiniteProbability.weights_mix, hne.symm]

/-- The position `Σ λᵢ xᵢ ∈ ℝ` of a law on a subset of `ℝ`. -/
def positionMean {Y : Set ℝ} (μ : FiniteProbability Y) : ℝ :=
  μ.linearExt fun y : Y => (y : ℝ)

theorem positionMean_mix_dirac {s : ℝ} (t : unitInterval) :
    positionMean (FiniteProbability.mix t (FiniteProbability.dirac (symmPair.left s))
      (FiniteProbability.dirac (symmPair.right s))) = s * (2 * t - 1) := by
  rw [positionMean, FiniteProbability.linearExt_mix, FiniteProbability.linearExt_dirac,
    FiniteProbability.linearExt_dirac]
  change (1 - (t : ℝ)) * -s + t * s = _
  ring

/-- On `{−s, s}`, the Wasserstein distance of two laws is the distance of their positions. -/
theorem symmPair.dist_eq {s : ℝ} (hs : 0 < s) (μ ν : FiniteProbability (symmPair s)) :
    dist μ ν = |positionMean μ - positionMean ν| := by
  have hlip : LipschitzWith 1 fun y : symmPair s => (y : ℝ) :=
    LipschitzWith.of_dist_le_mul fun x y => by simp [Subtype.dist_eq]
  refine le_antisymm ?_ (abs_sub_le_iff.mpr ⟨FiniteProbability.linearExt_sub_le_dist hlip μ ν,
    by rw [dist_comm]; exact FiniteProbability.linearExt_sub_le_dist hlip ν μ⟩)
  rw [symmPair.eq_mix hs μ, symmPair.eq_mix hs ν, positionMean_mix_dirac, positionMean_mix_dirac]
  refine (FiniteProbability.dist_mix_le_abs_sub _ _ _ _).trans_eq ?_
  rw [FiniteProbability.dist_dirac, symmPair.dist_left_right hs.le,
    show s * (2 * μ.weights (symmPair.right s) - 1) - s * (2 * ν.weights (symmPair.right s) - 1) =
      2 * s * (μ.weights (symmPair.right s) - ν.weights (symmPair.right s)) by ring,
    abs_mul, abs_of_pos (by positivity : 0 < 2 * s)]
  change |μ.weights (symmPair.right s) - ν.weights (symmPair.right s)| * (2 * s) = _
  ring

theorem symmPair.eq_of_dist_lt {s : ℝ} (hs : 0 ≤ s) {x y : symmPair s} (h : dist x y < 2 * s) :
    x = y := by
  rcases symmPair.cases x with rfl | rfl <;> rcases symmPair.cases y with rfl | rfl
  · rfl
  · rw [symmPair.dist_left_right hs] at h; exact absurd h (lt_irrefl _)
  · rw [dist_comm, symmPair.dist_left_right hs] at h; exact absurd h (lt_irrefl _)
  · rfl

/-- Remark A.2 for complexes `K` on `X = {−(r+ε)/2, (r+ε)/2}` with no edge and `L` on
`Y = {−(r−ε)/2, (r−ε)/2}` containing every nonempty set: `d_GH(K^m, L^m) = (r + ε)/2`. -/
theorem correspondenceEGHDist_remarkA2 {r ε : ℝ} (hε : 0 < ε) (hεr : ε < r)
    {S T : Type*} [SetLike S (Finset (remarkA2X r ε))] [SetLike T (Finset (remarkA2Y r ε))]
    {K : S} {L : T} (hK : ∀ σ ∈ K, ∀ x ∈ σ, ∀ y ∈ σ, x = y) (hKs : ∀ x, ({x} : Finset _) ∈ K)
    (hL : ∀ σ : Finset (remarkA2Y r ε), σ.Nonempty → σ ∈ L) :
    correspondenceEGHDist (ComplexThickening K) (ComplexThickening L) =
      ENNReal.ofReal ((r + ε) / 2) := by
  have ht : 0 < (r - ε) / 2 := by linarith
  have hs : 0 < (r + ε) / 2 := by linarith
  set a := ComplexThickening.dirac (hKs (symmPair.left _))
  set b := ComplexThickening.dirac (hKs (symmPair.right _))
  have hab : dist a b = r + ε := by
    change dist (FiniteProbability.dirac (symmPair.left ((r + ε) / 2)))
      (FiniteProbability.dirac (symmPair.right ((r + ε) / 2))) = _
    rw [FiniteProbability.dist_dirac, symmPair.dist_left_right hs.le]
    ring
  have hA : ∀ p : ComplexThickening K, p = a ∨ p = b := fun p =>
    (symmPair.eq_dirac hK p).imp Subtype.ext Subtype.ext
  have hrange : Set.range (fun ν : ComplexThickening L => positionMean ν.1) =
      Set.Icc (-((r - ε) / 2)) ((r - ε) / 2) := by
    ext v
    constructor
    · rintro ⟨ν, rfl⟩
      dsimp only
      rw [symmPair.eq_mix ht ν.1, positionMean_mix_dirac]
      have h0 := ν.1.nonneg (symmPair.right _)
      have h1 := symmPair.weights_add ht ν.1
      have h2 := ν.1.nonneg (symmPair.left _)
      change -((r - ε) / 2) ≤ (r - ε) / 2 * (2 * ν.1.weights (symmPair.right _) - 1) ∧
        (r - ε) / 2 * (2 * ν.1.weights (symmPair.right _) - 1) ≤ (r - ε) / 2
      constructor <;> nlinarith
    · rintro ⟨hv0, hv1⟩
      set w : unitInterval := ⟨(v + (r - ε) / 2) / (2 * ((r - ε) / 2)),
        div_nonneg (by linarith) (by positivity),
        (div_le_one (by positivity)).mpr (by linarith)⟩
      refine ⟨⟨FiniteProbability.mix w (FiniteProbability.dirac (symmPair.left _))
        (FiniteProbability.dirac (symmPair.right _)), hL _ (FiniteProbability.support_nonempty _)⟩,
        ?_⟩
      dsimp only
      rw [positionMean_mix_dirac]
      change (r - ε) / 2 * (2 * ((v + (r - ε) / 2) / (2 * ((r - ε) / 2))) - 1) = v
      field_simp
      ring
  rw [correspondenceEGHDist_twoPoint_interval hA (fun ν : ComplexThickening L => positionMean ν.1)
    (fun μ ν => symmPair.dist_eq ht μ.1 ν.1) (by linarith) hrange (by rw [hab]; linarith), hab]

/-- **Remark A.2** of arXiv:1706.04876, convention `≤`: for `0 < ε < r`,
`X = {−(r+ε)/2, (r+ε)/2}` and `Y = {−(r−ε)/2, (r−ε)/2}` satisfy `d_GH(X, Y) = ε` and
`d_GH(VR^m_≤(X; r), VR^m_≤(Y; r)) = (r + ε)/2`. -/
theorem remark_A_2_le {r ε : ℝ} (hε : 0 < ε) (hεr : ε < r) :
    correspondenceEGHDist (remarkA2X r ε) (remarkA2Y r ε) = ENNReal.ofReal ε ∧
      correspondenceEGHDist (ComplexThickening (vietorisRipsLe (remarkA2X r ε) r))
        (ComplexThickening (vietorisRipsLe (remarkA2Y r ε) r)) =
        ENNReal.ofReal ((r + ε) / 2) := by
  have ht : 0 ≤ (r - ε) / 2 := by linarith
  have hs : 0 ≤ (r + ε) / 2 := by linarith
  refine ⟨?_, correspondenceEGHDist_remarkA2 hε hεr
    (fun σ hσ x hx y hy => symmPair.eq_of_dist_lt hs (by linarith [hσ.2 x hx y hy]))
    (singleton_mem_vietorisRipsLe (by linarith))
    (fun σ hσ => ⟨hσ, fun x _ y _ => (symmPair.dist_le ht x y).trans (by linarith)⟩)⟩
  rw [correspondenceEGHDist_twoPoint symmPair.cases symmPair.cases,
    symmPair.dist_left_right hs, symmPair.dist_left_right ht,
    show 2 * ((r + ε) / 2) - 2 * ((r - ε) / 2) = 2 * ε by ring, abs_of_pos (by linarith)]
  ring_nf

/-- **Remark A.2** of arXiv:1706.04876, convention `<`: for `0 < ε < r`,
`d_GH(VR^m_<(X; r), VR^m_<(Y; r)) = (r + ε)/2`, while `d_GH(X, Y) = ε` (`remark_A_2_le`). -/
theorem remark_A_2_lt {r ε : ℝ} (hε : 0 < ε) (hεr : ε < r) :
    correspondenceEGHDist (ComplexThickening (vietorisRipsLt (remarkA2X r ε) r))
        (ComplexThickening (vietorisRipsLt (remarkA2Y r ε) r)) =
      ENNReal.ofReal ((r + ε) / 2) := by
  have ht : 0 ≤ (r - ε) / 2 := by linarith
  have hs : 0 ≤ (r + ε) / 2 := by linarith
  exact correspondenceEGHDist_remarkA2 hε hεr
    (fun σ hσ x hx y hy => symmPair.eq_of_dist_lt hs (by linarith [hσ.2 x hx y hy]))
    (singleton_mem_vietorisRipsLt (by linarith))
    (fun σ hσ => ⟨hσ, fun x _ y _ => (symmPair.dist_le ht x y).trans_lt (by linarith)⟩)

end RemarkA2

end MetricReconstruction
