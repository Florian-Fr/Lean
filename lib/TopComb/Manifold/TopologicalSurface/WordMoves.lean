module

public import TopComb.Manifold.TopologicalSurface.Word
public import TopComb.Manifold.Surface.A2Merge
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Polygons without double covers are discs or spheres

Two consecutive sides of a polygon that are glued to each other with opposite directions can be
folded away: the quotient does not change if they are removed
(`TopComb.Surface.Word.fold_homeomorph`).
Together with the combinatorics of the pairs this shows by induction on the number of sides that
the space of a polygon with some of its sides glued in pairs is a closed disc or a sphere if it
has only trivial double covers (`TopComb.Surface.Word.disk_or_sphere`, in the module
`TopComb.Manifold.TopologicalSurface.SphereDisk`).
-/

@[expose] public section

open Set Topology Function

noncomputable section

namespace TopComb.Surface

namespace Word

variable {W : Word}

theorem trivialDoubleCoversOn_congr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (h : Cech.TrivialDoubleCoversOn (univ : Set X)) :
    Cech.TrivialDoubleCoversOn (univ : Set Y) := by
  have := h.image e.isOpenEmbedding
  rwa [image_univ, e.surjective.range_eq] at this

/-! ### Rotations -/

/-- The rotation of the disc by the angle `c`, in turns. -/
def rotDisk (c : ℝ) (z : Disk) : Disk :=
  ⟨circ c * z, by
    rw [mem_closedBall_zero_iff, norm_mul, norm_circ, one_mul]; exact mem_closedBall_zero_iff.1 z.2⟩

theorem continuous_rotDisk (c : ℝ) : Continuous (rotDisk c) :=
  (continuous_const.mul continuous_subtype_val).subtype_mk _

theorem rotDisk_neg (c : ℝ) (z : Disk) : rotDisk c (rotDisk (-c) z) = z := by
  apply Subtype.ext
  change circ c * (circ (-c) * z) = z
  rw [← mul_assoc, ← circ_add, add_neg_cancel, circ_zero, one_mul]

theorem injective_rotDisk (c : ℝ) : Injective (rotDisk c) := fun z w h => by
  have h1 := rotDisk_neg (-c)
  simp only [neg_neg] at h1
  rw [← h1 z, ← h1 w, h]

/-- The number of the next side. -/
def next (N k : ℕ) : ℕ := if k + 1 = N then 0 else k + 1

/-- The number of the previous side. -/
def prev (N k : ℕ) : ℕ := if k = 0 then N - 1 else k - 1

theorem next_lt {N k : ℕ} (hk : k < N) : next N k < N := by unfold next; split_ifs <;> omega

theorem prev_lt {N k : ℕ} (hk : k < N) : prev N k < N := by unfold prev; split_ifs <;> omega

theorem next_prev {N k : ℕ} (hk : k < N) : next N (prev N k) = k := by
  unfold next prev
  by_cases h : k = 0
  · rw [ite_eq_left h, ite_eq_left (by omega), h]
  · rw [ite_eq_right h, ite_eq_right (by omega)]; omega

theorem prev_next {N k : ℕ} : prev N (next N k) = k := by
  unfold next prev
  by_cases h : k + 1 = N
  · rw [ite_eq_left h, ite_eq_left rfl]; omega
  · rw [ite_eq_right h, ite_eq_right (by omega)]; omega

theorem rotDisk_edgeDisk {N k : ℕ} (hk : k < N) (τ : ℝ) :
    rotDisk (1 / N) (edgeDisk N k τ) = edgeDisk N (next N k) τ := by
  apply Subtype.ext
  change circ (1 / N) * (edgeDisk N k τ : ℂ) = _
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  rw [coe_edgeDisk, coe_edgeDisk, ← circ_add]
  unfold next
  split_ifs with h
  · refine circ_eq_circ_iff.2 ⟨1, ?_⟩
    have : (N : ℝ) = k + 1 := by exact_mod_cast h.symm
    rw [this] at hN ⊢
    field_simp; push_cast; ring
  · congr 1; push_cast; ring

/-- The word with the numbers of the sides increased by one. -/
def rotate (W : Word) : Word where
  N := W.N
  pos := W.pos
  pair k := next W.N (W.pair (prev W.N k))
  inv k := W.inv (prev W.N k)
  pair_lt k hk := next_lt (W.pair_lt _ (prev_lt hk))
  pair_pair k hk := by
    rw [prev_next, W.pair_pair _ (prev_lt hk), next_prev hk]
  inv_pair k hk := by
    rw [prev_next, W.inv_pair _ (prev_lt hk)]

theorem rotate_pair_next (k : ℕ) :
    W.rotate.pair (next W.N k) = next W.N (W.pair k) := by
  change next W.N (W.pair (prev W.N (next W.N k))) = _
  rw [prev_next]

/-- Rotating the numbers of the sides does not change the space. -/
def rotateEquiv (W : Word) : W.Space ≃ₜ W.rotate.Space :=
  quotHomeomorphOfMap (rotDisk (1 / W.N))
    (isQuotientMap_of_compact (continuous_rotDisk _) fun z => ⟨_, rotDisk_neg _ z⟩)
    (fun a b h => by rw [injective_rotDisk _ h]; exact .refl _)
    (by
      rintro a b ⟨k, hk, hne, τ, hτ, rfl, rfl⟩
      refine .rel _ _ ⟨next W.N k, next_lt hk, ?_, τ, hτ, rotDisk_edgeDisk hk τ, ?_⟩
      · rw [rotate_pair_next]
        intro h
        apply hne
        rw [← prev_next (N := W.N) (k := W.pair k), h, prev_next]
      · rw [rotate_pair_next, rotDisk_edgeDisk (W.pair_lt k hk)]
        change _ = edgeDisk _ _ (flipParam (W.inv (prev W.N (next W.N k))) τ)
        rw [prev_next]; rfl)
    (by
      rintro c d ⟨k, hk, hne, τ, hτ, rfl, rfl⟩
      have hk' : prev W.N k < W.N := prev_lt hk
      have hkk : next W.N (prev W.N k) = k := next_prev hk
      refine ⟨edgeDisk W.N (prev W.N k) τ, edgeDisk W.N (W.pair (prev W.N k))
        (flipParam (W.inv (prev W.N k)) τ), ?_, ?_, .rel _ _ ⟨_, hk', fun h => hne ?_, τ, hτ, rfl,
          rfl⟩⟩
      · rw [rotDisk_edgeDisk hk', hkk]; rfl
      · rw [rotDisk_edgeDisk (W.pair_lt _ hk')]; rfl
      · change next W.N (W.pair (prev W.N k)) = k
        rw [h, hkk])

/-- A glued side can be given the number `0`. -/
theorem exists_pair_zero_ne (n : ℕ) : ∀ (W : Word) (k : ℕ), k < W.N → W.N - k = n → W.pair k ≠ k →
    ∃ W' : Word, W'.N = W.N ∧ Nonempty (W.Space ≃ₜ W'.Space) ∧ W'.pair 0 ≠ 0 := by
  induction n with
  | zero => intro W k hk h; omega
  | succ n ih =>
    intro W k hk hn hne
    by_cases h0 : k = 0
    · subst h0; exact ⟨W, rfl, ⟨Homeomorph.refl _⟩, hne⟩
    have hne' : W.rotate.pair (next W.N k) ≠ next W.N k := by
      rw [rotate_pair_next]
      intro h; apply hne
      rw [← prev_next (N := W.N) (k := W.pair k), h, prev_next]
    by_cases h1 : k + 1 = W.N
    · refine ⟨W.rotate, rfl, ⟨W.rotateEquiv⟩, ?_⟩
      have : next W.N k = 0 := ite_eq_left h1
      rwa [this] at hne'
    · have : next W.N k = k + 1 := ite_eq_right h1
      rw [this] at hne'
      obtain ⟨W', h2, ⟨e⟩, h3⟩ := ih W.rotate (k + 1) (by change k + 1 < W.N; omega)
        (by change W.N - (k + 1) = n; omega) hne'
      exact ⟨W', h2, ⟨W.rotateEquiv.trans e⟩, h3⟩

/-- Two consecutive sides that are glued to each other can be made the last two sides. -/
theorem exists_pair_last (n : ℕ) : ∀ (W : Word) (k : ℕ), W.N - (k + 2) = n → k + 1 < W.N →
    W.pair k = k + 1 → ∃ (W' : Word) (m : ℕ), W'.N = m + 2 ∧ W'.N = W.N ∧
      Nonempty (W.Space ≃ₜ W'.Space) ∧ W'.pair m = m + 1 := by
  induction n with
  | zero => intro W k hn hk h; exact ⟨W, k, by omega, rfl, ⟨Homeomorph.refl _⟩, h⟩
  | succ n ih =>
    intro W k hn hk h
    have h1 := rotate_pair_next (W := W) k
    rw [h, show next W.N k = k + 1 from ite_eq_right (by omega),
      show next W.N (k + 1) = k + 1 + 1 from ite_eq_right (by omega)] at h1
    obtain ⟨W', m, h2, h3, ⟨e⟩, h4⟩ := ih W.rotate (k + 1) (by change W.N - (k + 1 + 2) = n; omega)
      (by change k + 1 + 1 < W.N; omega) h1
    exact ⟨W', m, h2, h3, ⟨W.rotateEquiv.trans e⟩, h4⟩

/-- **Consecutive sides glued to each other.** A polygon with at least one pair of glued sides and
with only trivial double covers can be renumbered so that its last two sides are glued to each
other, with opposite directions. -/
theorem exists_adjacent (hT : Cech.TrivialDoubleCoversOn (univ : Set W.Space)) {k : ℕ}
    (hk : k < W.N) (hne : W.pair k ≠ k) : ∃ (W' : Word) (m : ℕ), W'.N = m + 2 ∧ W'.N = W.N ∧
      Nonempty (W.Space ≃ₜ W'.Space) ∧ W'.pair m = m + 1 ∧ W'.inv m = true := by
  obtain ⟨W₁, h1, ⟨e₁⟩, h2⟩ := exists_pair_zero_ne _ W k hk rfl hne
  have hT₁ := trivialDoubleCoversOn_congr e₁ hT
  obtain ⟨W₂, l, h3, ⟨e₂⟩, h4, h5⟩ : ∃ (W₂ : Word) (l : ℕ), W₂.N = W₁.N ∧
      Nonempty (W₁.Space ≃ₜ W₂.Space) ∧ l + 1 < W₂.N ∧ W₂.pair l = l + 1 := by
    rcases exists_consecutive hT₁ h2 with ⟨l, h3, h4⟩ | h3
    · exact ⟨W₁, l, rfl, ⟨Homeomorph.refl _⟩, h3, h4⟩
    · have h4 := rotate_pair_next (W := W₁) (W₁.pair 0)
      rw [W₁.pair_pair 0 W₁.pos, show next W₁.N (W₁.pair 0) = 0 from ite_eq_left h3,
        show next W₁.N 0 = 1 from ite_eq_right (by omega)] at h4
      exact ⟨W₁.rotate, 0, rfl, ⟨W₁.rotateEquiv⟩, by change 0 + 1 < W₁.N; omega, h4⟩
  obtain ⟨W₃, m, h6, h7, ⟨e₃⟩, h8⟩ := exists_pair_last _ W₂ l rfl h4 h5
  have e := (e₁.trans e₂).trans e₃
  exact ⟨W₃, m, h6, by omega, ⟨e⟩, h8,
    (unlinked (trivialDoubleCoversOn_congr e hT) (by omega) (by omega) h8).1⟩

/-! ### The folding map -/

/-- The closed upper half of the unit disc. -/
def HalfDisk : Set ℂ := {z | ‖z‖ ≤ 1 ∧ 0 ≤ z.im}

theorem convex_halfDisk : Convex ℝ HalfDisk := by
  have : HalfDisk = Metric.closedBall 0 1 ∩ Complex.imCLM ⁻¹' Ici 0 := by
    ext z; simp [HalfDisk]
  rw [this]
  exact (convex_closedBall _ _).inter ((convex_Ici 0).linear_preimage Complex.imCLM.toLinearMap)

theorem isClosed_halfDisk : IsClosed HalfDisk :=
  (isClosed_le continuous_norm continuous_const).inter
    (isClosed_le continuous_const Complex.continuous_im)

/-- The boundary curve of the upper half disc: the upper half circle, parametrized by `[0, m]`, and
the diameter, parametrized by `[m, m + 2]`. -/
def foldLoop (m : ℕ) (s : ℝ) : ℂ := if s ≤ m then circ (s / (2 * m)) else ((s - (m + 1) : ℝ) : ℂ)

variable {m : ℕ}

theorem foldLoop_of_le {s : ℝ} (h : s ≤ m) : foldLoop m s = circ (s / (2 * m)) := ite_eq_left h

theorem foldLoop_of_ge (hm : 0 < m) {s : ℝ} (h : m ≤ s) :
    foldLoop m s = ((s - (m + 1) : ℝ) : ℂ) := by
  rcases h.eq_or_lt with rfl | h
  · have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    rw [foldLoop_of_le le_rfl, show (m : ℝ) / (2 * m) = 1 / 2 by field_simp, circ_half]
    push_cast; ring
  · exact ite_eq_right (not_le.2 h)

theorem continuous_foldLoop (hm : 0 < m) : Continuous (foldLoop m) := by
  refine Continuous.if_le (continuous_circ.comp (continuous_id.div_const _)) ?_ continuous_id
    continuous_const fun s hs => ?_
  · exact Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)
  · have h := foldLoop_of_ge hm hs.ge
    rwa [foldLoop_of_le hs.le] at h

theorem im_circ_pos {t : ℝ} (h0 : 0 < t) (h1 : t < 1 / 2) : 0 < (circ t).im := by
  rw [circ_im]
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])

theorem im_circ_neg {t : ℝ} (h0 : 1 / 2 < t) (h1 : t < 1) : (circ t).im < 0 := by
  have h := im_circ_pos (t := t - 1 / 2) (by linarith) (by linarith)
  have : circ t = -circ (t - 1 / 2) := by
    rw [show t = (t - 1 / 2) + 1 / 2 by ring, circ_add, circ_half]; ring_nf
  rw [this, Complex.neg_im]; linarith

theorem foldLoop_injOn (hm : 0 < m) : InjOn (foldLoop m) (Ico 0 (m + 2)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have key : ∀ s ∈ Ico (0 : ℝ) (m + 2), ∀ t ∈ Ico (0 : ℝ) (m + 2), foldLoop m s = foldLoop m t →
      s ≤ m → m < t → False := by
    intro s hs t ht h h1 h2
    rw [foldLoop_of_le h1, foldLoop_of_ge hm h2.le] at h
    have h3 := congrArg Complex.im h
    rw [Complex.ofReal_im] at h3
    have h5 : s / (2 * m) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
    rcases (show 0 ≤ s / (2 * m) from div_nonneg hs.1 (by positivity)).eq_or_lt with h4 | h4
    · rw [← h4, circ_zero] at h
      have : (1 : ℝ) = t - (m + 1) := by exact_mod_cast h
      linarith [ht.2]
    rcases h5.eq_or_lt with h5 | h5
    · rw [h5, circ_half] at h
      have : (-1 : ℝ) = t - (m + 1) := by exact_mod_cast h
      linarith
    · exact absurd h3 (im_circ_pos h4 h5).ne'
  intro s hs t ht h
  rcases le_or_gt s m with h1 | h1 <;> rcases le_or_gt t m with h2 | h2
  · rw [foldLoop_of_le h1, foldLoop_of_le h2] at h
    have hI : ∀ r, 0 ≤ r → r ≤ (m : ℝ) → r / (2 * m) ∈ Ico (0 : ℝ) (0 + 1) := fun r h3 h4 =>
      ⟨div_nonneg h3 (by positivity), by rw [zero_add, div_lt_one (by positivity)]; linarith⟩
    have := circPt_injOn 0 (hI s hs.1 h1) (hI t ht.1 h2) (Subtype.ext h)
    rwa [div_left_inj₀ (by positivity)] at this
  · exact (key s hs t ht h h1 h2).elim
  · exact (key t ht s hs h.symm h2 h1).elim
  · rw [foldLoop_of_ge hm h1.le, foldLoop_of_ge hm h2.le] at h
    have : s - (m + 1) = t - (m + 1) := by exact_mod_cast h
    linarith

theorem foldLoop_mem (hm : 0 < m) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (m + 2)) :
    foldLoop m s ∈ HalfDisk := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rcases le_total s m with h | h
  · rw [foldLoop_of_le h]
    refine ⟨(norm_circ _).le, ?_⟩
    have h5 : s / (2 * m) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
    rcases (show 0 ≤ s / (2 * m) from div_nonneg hs.1 (by positivity)).eq_or_lt with h4 | h4
    · rw [← h4, circ_zero]; simp
    rcases h5.eq_or_lt with h5 | h5
    · rw [h5, circ_half]; simp
    · exact (im_circ_pos h4 h5).le
  · rw [foldLoop_of_ge hm h]
    refine ⟨?_, by rw [Complex.ofReal_im]⟩
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hs.2]

/-- The boundary curve of the half disc as a map of the circle. -/
def foldCirc (m : ℕ) (z : S1) : ℂ := circLift (fun t => foldLoop m ((m + 2) * Int.fract t)) z

theorem foldLoop_ends (hm : 0 < m) : foldLoop m (m + 2) = foldLoop m 0 := by
  rw [foldLoop_of_ge hm (by linarith), foldLoop_of_le (Nat.cast_nonneg m), zero_div, circ_zero]
  push_cast; ring

theorem foldCirc_of_mem (hm : 0 < m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    foldCirc m (circS t) = foldLoop m ((m + 2) * t) := by
  rw [foldCirc, circLift_circS (g := fun t => foldLoop m ((m + 2) * Int.fract t))
    (fun t => by simp) t]
  rcases ht.2.lt_or_eq with h | rfl
  · rw [Int.fract_eq_self.2 ⟨ht.1, h⟩]
  · rw [Int.fract_one, mul_zero, mul_one, foldLoop_ends hm]

theorem continuous_foldCirc (hm : 0 < m) : Continuous (foldCirc m) := by
  refine continuous_circLift (g := fun t => foldLoop m ((m + 2) * Int.fract t)) (fun t => by
    rw [Int.fract_add_one]) ?_
  refine ContinuousOn.comp_fract'' (f := fun s => foldLoop m ((m + 2) * s)) ?_ ?_
  · exact ((continuous_foldLoop hm).comp (continuous_const.mul continuous_id)).continuousOn
  · simp [foldLoop_ends hm]

theorem injective_foldCirc (hm : 0 < m) : Injective (foldCirc m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine injective_circLift (g := fun t => foldLoop m ((m + 2) * Int.fract t)) (fun t => by
    rw [Int.fract_add_one]) fun s hs t ht h => ?_
  simp only at h
  rw [Int.fract_eq_self.2 hs, Int.fract_eq_self.2 ht] at h
  have := foldLoop_injOn hm ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩ h
  exact mul_left_cancel₀ (by positivity) this

theorem frontier_halfDisk_subset (hm : 0 < m) : frontier HalfDisk ⊆ range (foldCirc m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have key : ∀ s ∈ Icc (0 : ℝ) (m + 2), foldLoop m s ∈ range (foldCirc m) := fun s hs =>
    ⟨circS (s / (m + 2)), by
      rw [foldCirc_of_mem hm ⟨div_nonneg hs.1 (by positivity), by
        rw [div_le_one (by positivity)]; exact hs.2⟩]
      congr 1; field_simp⟩
  intro z hz
  obtain ⟨h1, h2⟩ := isClosed_halfDisk.frontier_subset hz
  have hopen : IsOpen {z : ℂ | ‖z‖ < 1 ∧ 0 < z.im} :=
    (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  have hint : {z : ℂ | ‖z‖ < 1 ∧ 0 < z.im} ⊆ interior HalfDisk :=
    interior_maximal (fun z hz => ⟨hz.1.le, hz.2.le⟩) hopen
  rcases h2.lt_or_eq with h2 | h2
  · rcases h1.lt_or_eq with h1 | h1
    · exact absurd (hint ⟨h1, h2⟩) hz.2
    · obtain ⟨t, ht, h⟩ := exists_circPt 0 (z := ⟨z, by simp [h1]⟩) h1
      have h3 : circ t = z := congrArg Subtype.val h
      rw [zero_add] at ht
      have h4 : t ≤ 1 / 2 := by
        by_contra h5
        have := im_circ_neg (not_le.1 h5) ht.2
        rw [h3] at this; linarith
      have h6 := key (2 * m * t) ⟨by nlinarith [ht.1], by nlinarith⟩
      rwa [foldLoop_of_le (by nlinarith), show 2 * (m : ℝ) * t / (2 * m) = t by field_simp,
        h3] at h6
  · have h3 : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h2])
    have h4 : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans h1
    rw [abs_le] at h4
    have h6 := key (z.re + (m + 1)) ⟨by linarith, by linarith⟩
    rwa [foldLoop_of_ge hm (by linarith), add_sub_cancel_right, ← h3] at h6

theorem filledHull_range_foldCirc (hm : 0 < m) :
    TauCeti.filledHull (range (foldCirc m)) = HalfDisk := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine subset_antisymm (filledHull_subset_of_convex ⟨_, circS 0, rfl⟩ convex_halfDisk
    isClosed_halfDisk ?_) (TauCeti.subset_filledHull_of_frontier_subset
      (Metric.isBounded_closedBall.subset fun z hz => mem_closedBall_zero_iff.2 hz.1)
      (frontier_halfDisk_subset hm))
  rintro _ ⟨z, rfl⟩
  obtain ⟨t, ht, h⟩ := exists_circPt 0 (z := z.toDisk) (norm_coe_S1 z)
  have : circS t = z := S1.toDisk_injective h
  rw [zero_add] at ht
  rw [← this, foldCirc_of_mem hm ⟨ht.1, ht.2.le⟩]
  exact foldLoop_mem hm ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩

/-- **The folding map.** There is a continuous map of the closed disc with `m + 2` sides onto the
closed disc with `m` sides that preserves the first `m` sides and their parameters, and that
identifies only the points of the last two sides that are symmetric to their common corner. -/
theorem exists_foldMap (hm : 0 < m) : ∃ F : Disk → Disk, Continuous F ∧ Surjective F ∧
    (∀ k < m, ∀ τ ∈ Icc (0 : ℝ) 1, F (edgeDisk (m + 2) k τ) = edgeDisk m k τ) ∧
    (∀ τ ∈ Icc (0 : ℝ) 1, F (edgeDisk (m + 2) m τ) = F (edgeDisk (m + 2) (m + 1) (1 - τ))) ∧
    ∀ z w, F z = F w → z = w ∨ ∃ τ ∈ Icc (0 : ℝ) 1,
      z = edgeDisk (m + 2) m τ ∧ w = edgeDisk (m + 2) (m + 1) (1 - τ) ∨
        w = edgeDisk (m + 2) m τ ∧ z = edgeDisk (m + 2) (m + 1) (1 - τ) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨β, b1, b2, b3, b4, -⟩ := exists_disk_of_circle (continuous_foldCirc hm)
    (injective_foldCirc hm)
  rw [filledHull_range_foldCirc hm] at b4
  have hβ : ∀ z, β z ∈ HalfDisk := fun z => b4 ▸ mem_range_self z
  have hedge : ∀ k < m + 2, ∀ τ ∈ Icc (0 : ℝ) 1, β (edgeDisk (m + 2) k τ) = foldLoop m (k + τ) := by
    intro k hk τ hτ
    have hk' : (k : ℝ) + 1 ≤ m + 2 := by exact_mod_cast hk
    have e : edgeDisk (m + 2) k τ = (circS ((k + τ) / (m + 2))).toDisk := by
      apply Subtype.ext
      rw [coe_edgeDisk]; push_cast; rfl
    rw [e, b3, foldCirc_of_mem hm ⟨div_nonneg (add_nonneg (Nat.cast_nonneg k) hτ.1)
      (by positivity), by rw [div_le_one (by positivity)]; linarith [hτ.2]⟩]
    congr 1; field_simp
  have h1 : ∀ τ ∈ Icc (0 : ℝ) 1, β (edgeDisk (m + 2) m τ) = ((τ - 1 : ℝ) : ℂ) := fun τ hτ => by
    rw [hedge m (by omega) τ hτ, foldLoop_of_ge hm (by linarith [hτ.1])]; congr 1; ring
  have h2 : ∀ τ ∈ Icc (0 : ℝ) 1, β (edgeDisk (m + 2) (m + 1) τ) = ((τ : ℝ) : ℂ) := fun τ hτ => by
    rw [hedge (m + 1) (by omega) τ hτ, foldLoop_of_ge hm (by push_cast; linarith [hτ.1])]
    congr 1; push_cast; ring
  have hflip : ∀ τ ∈ Icc (0 : ℝ) 1, 1 - τ ∈ Icc (0 : ℝ) 1 := fun τ hτ =>
    ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  let F : Disk → Disk := fun z => ⟨β z ^ 2, by
    rw [mem_closedBall_zero_iff, norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hβ z).1⟩
  refine ⟨F, (b1.pow 2).subtype_mk _, fun w => ?_, fun k hk τ hτ => ?_, fun τ hτ => ?_,
    fun z w h => ?_⟩
  · obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (w : ℂ) (n := 2) (by norm_num)
    have hu1 : ‖u‖ ≤ 1 := by
      have : ‖u‖ ^ 2 ≤ 1 := by rw [← norm_pow, hu]; exact mem_closedBall_zero_iff.1 w.2
      exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
    rcases le_total 0 u.im with h | h
    · obtain ⟨z, hz⟩ : u ∈ range β := b4 ▸ ⟨hu1, h⟩
      exact ⟨z, Subtype.ext (by change β z ^ 2 = w; rw [hz, hu])⟩
    · obtain ⟨z, hz⟩ : -u ∈ range β := b4 ▸ ⟨by rwa [norm_neg], by simpa using h⟩
      exact ⟨z, Subtype.ext (by change β z ^ 2 = w; rw [hz, neg_sq, hu])⟩
  · apply Subtype.ext
    change β _ ^ 2 = _
    have hk' : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
    rw [hedge k (by omega) τ hτ, foldLoop_of_le (by linarith [hτ.2]), coe_edgeDisk, sq, ← circ_add]
    congr 1; field_simp; ring
  · apply Subtype.ext
    change β _ ^ 2 = β _ ^ 2
    rw [h1 τ hτ, h2 _ (hflip τ hτ)]; push_cast; ring
  · have h3 : β z ^ 2 = β w ^ 2 := congrArg Subtype.val h
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h4 | h4
    · exact .inl (b2 h4)
    right
    have hz := hβ z
    have hw := hβ w
    have h5 : (β z).im = -(β w).im := by rw [h4, Complex.neg_im]
    have h6 : (β w).im = 0 := by linarith [hz.2, hw.2]
    have h7 : β w = (((β w).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h6])
    have h8 : |(β w).re| ≤ 1 := (Complex.abs_re_le_norm _).trans hw.1
    set x := (β w).re
    rw [abs_le] at h8
    rcases le_total x 0 with h9 | h9
    · have hx : 1 + x ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      refine ⟨1 + x, hx, .inr ⟨b2 ?_, b2 ?_⟩⟩
      · rw [h1 _ hx, h7]; congr 1; ring
      · rw [h2 _ (hflip _ hx), h4, h7]; push_cast; ring
    · have hx : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      refine ⟨1 - x, hx, .inl ⟨b2 ?_, b2 ?_⟩⟩
      · rw [h1 _ hx, h4, h7]; push_cast; ring
      · rw [h2 _ (hflip _ hx), h7]; congr 1; ring

/-- The word without its last two sides, if these are glued to each other. -/
def fold (W : Word) (hm : 0 < m) (hN : W.N = m + 2) (h : W.pair m = m + 1) : Word where
  N := m
  pos := hm
  pair := W.pair
  inv := W.inv
  pair_lt k hk := by
    have h1 := W.pair_lt k (by omega)
    have h2 := W.pair_pair k (by omega)
    have h3 := W.pair_pair m (by omega)
    by_contra h4
    rcases (show W.pair k = m ∨ W.pair k = m + 1 by omega) with h5 | h5
    · rw [h5, h] at h2; omega
    · rw [h5, ← h, h3] at h2; omega
  pair_pair k hk := W.pair_pair k (by omega)
  inv_pair k hk := W.inv_pair k (by omega)

/-- **Folding two consecutive sides** does not change the space. -/
theorem fold_homeomorph (W : Word) (hm : 0 < m) (hN : W.N = m + 2) (h : W.pair m = m + 1)
    (hinv : W.inv m = true) : Nonempty (W.Space ≃ₜ (W.fold hm hN h).Space) := by
  obtain ⟨F, f1, f2, f3, f4, f5⟩ := exists_foldMap hm
  have hpair : W.pair (m + 1) = m := by rw [← h, W.pair_pair m (by omega)]
  have hrel : ∀ τ ∈ Icc (0 : ℝ) 1,
      W.Rel (edgeDisk (m + 2) m τ) (edgeDisk (m + 2) (m + 1) (1 - τ)) :=
    fun τ hτ => ⟨m, by omega, by omega, τ, hτ, by rw [hN], by rw [hN, h, hinv]; rfl⟩
  refine ⟨quotHomeomorphOfMap F (isQuotientMap_of_compact f1 f2) (fun a b hab => ?_) ?_ ?_⟩
  · rcases f5 a b hab with rfl | ⟨τ, hτ, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact .refl _
    · exact .rel _ _ (hrel τ hτ)
    · exact .rel _ _ (hrel τ hτ).symm
  · have hlast : ∀ a b, W.Rel a b → (∃ τ ∈ Icc (0 : ℝ) 1, a = edgeDisk (m + 2) m τ ∧
        b = edgeDisk (m + 2) (m + 1) (1 - τ)) → F a = F b := by
      rintro _ _ - ⟨τ, hτ, rfl, rfl⟩; exact f4 τ hτ
    rintro a b ⟨k, hk, hne, τ, hτ, rfl, rfl⟩
    rw [hN]
    by_cases h1 : k < m
    · have h2 := (W.fold hm hN h).pair_lt k h1
      refine .rel _ _ ⟨k, h1, hne, τ, hτ, f3 k h1 τ hτ, f3 _ h2 _ (flipParam_mem hτ)⟩
    · rcases (show k = m ∨ k = m + 1 by omega) with rfl | rfl
      · rw [h, hinv, f4 τ hτ]; exact .refl _
      · have h3 : W.inv (m + 1) = true := by rw [← h, W.inv_pair m (by omega), hinv]
        rw [hpair, h3, flipParam_true, f4 (1 - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩,
          sub_sub_cancel]
        exact .refl _
  · rintro c d ⟨k, hk, hne, τ, hτ, rfl, rfl⟩
    have hk' : k < m := hk
    have h2 := (W.fold hm hN h).pair_lt k hk
    refine ⟨_, _, f3 k hk' τ hτ, f3 _ h2 _ (flipParam_mem hτ),
      .rel _ _ ⟨k, by omega, hne, τ, hτ, by rw [hN], by rw [hN]; rfl⟩⟩

end Word

end TopComb.Surface
