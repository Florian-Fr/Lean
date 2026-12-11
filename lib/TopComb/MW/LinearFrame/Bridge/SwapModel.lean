module

public import TopComb.MW.LinearFrame.Bridge.Swap
public import TopComb.Unknot.BallComplement
public import TopComb.Unknot.CubeChart
public import TopComb.PLMfd.ConeGauge

@[expose] public section

/-!
# The model swap `P₀′ ≅ P*` (the surgery-step bridge): proof

`TopComb.MW.LinearFrame.swapStmt : ∀ k q ca β, SwapStmt k q ca β`.

## Route ((A1) of `TopComb.MW.LinearFrame.Model`)

`cup × E` and `H*` are complementary halves of the boundary of the box `X`. Both are
parametrized by the cell `K = I^{k+1} × I^{q+ca}` through explicit PL bijections built from the
**cup map** (`cupMap`): for a sup-normed block `ℝ^d`, the map
`y ↦ (clamp(y_j, ±A_j), T − σ·c)`, with `c = max(0, ‖y‖ − 1)` and `A_j = (|y_j| − c + K)/(1 + K)`,
is a PL bijection of `{‖y‖ ≤ 1 + L}` onto the cup
`{‖x‖ ≤ 1, s = T} ∪ {‖x‖ = 1, s = T − σc, 0 ≤ c ≤ L}`. It uses only PL operations (no radial
rescaling). Both parametrizations carry `∂K` onto the common boundary `Σ = cup × E ∩ H*`. The PL
homeomorphism of `∂K` that they induce extends conewise over `K` (Alexander), which gives
`cup × E ≅ H*` rel `Σ`. Together with the identity elsewhere, this is the swap.
-/

noncomputable section

open Set Metric TauCeti

namespace TopComb.MW.LinearFrame.SwapModel

open TopComb.UKCollar

/-! ### The scalar profile -/

/-- The radial profile of the cup map at depth `c`. -/
def gC (K c r : ℝ) : ℝ := min r ((r - c + K) / (1 + K))

/-- Its inverse. -/
def fC (K c u : ℝ) : ℝ := max u ((1 + K) * u + c - K)

theorem fC_gC {K : ℝ} (hK : 0 < K) (c r : ℝ) : fC K c (gC K c r) = r := by
  have h1K : (0 : ℝ) < 1 + K := by linarith
  unfold fC gC
  rcases le_total r ((r - c + K) / (1 + K)) with h | h
  · rw [min_eq_left h]
    rw [le_div_iff₀ h1K] at h
    exact max_eq_left (by nlinarith)
  · rw [min_eq_right h, mul_div_cancel₀ _ h1K.ne']
    rw [div_le_iff₀ h1K] at h
    rw [max_eq_right (by rw [div_le_iff₀ h1K]; nlinarith)]
    ring

theorem gC_fC {K : ℝ} (hK : 0 < K) (c u : ℝ) : gC K c (fC K c u) = u := by
  have h1K : (0 : ℝ) < 1 + K := by linarith
  unfold fC gC
  rcases le_total ((1 + K) * u + c - K) u with h | h
  · rw [max_eq_left h]
    exact min_eq_left (by rw [le_div_iff₀ h1K]; nlinarith)
  · rw [max_eq_right h]
    have : ((1 + K) * u + c - K - c + K) / (1 + K) = u := by field_simp; ring
    rw [this]
    exact min_eq_right h

theorem fC_mono {K c u u' : ℝ} (hK : 0 < K) (h : u ≤ u') : fC K c u ≤ fC K c u' :=
  max_le_max h (by nlinarith)

theorem fC_zero {K c : ℝ} (hc : c ≤ K) : fC K c 0 = 0 := by
  unfold fC; rw [mul_zero, zero_add]; exact max_eq_left (by linarith)

theorem fC_one {K c : ℝ} (hc : 0 ≤ c) : fC K c 1 = 1 + c := by
  unfold fC; rw [max_eq_right (by linarith)]; ring

theorem le_fC (K c u : ℝ) : u ≤ fC K c u := le_max_left _ _

theorem gC_of_le_one {K : ℝ} (hK : 0 < K) {r : ℝ} (hr : r ≤ 1) : gC K 0 r = r := by
  have h1K : (0 : ℝ) < 1 + K := by linarith
  unfold gC
  exact min_eq_left (by rw [le_div_iff₀ h1K]; nlinarith)

/-- The coordinate of the cup map. -/
def hC (K c t : ℝ) : ℝ :=
  max (-((|t| - c + K) / (1 + K))) (min t ((|t| - c + K) / (1 + K)))

/-- Its inverse. -/
def hInv (K c x : ℝ) : ℝ := if 0 ≤ x then fC K c x else -fC K c (-x)

theorem hC_of_nonneg {K c t : ℝ} (hK : 0 < K) (hc : c ≤ K) (ht : 0 ≤ t) :
    hC K c t = gC K c t := by
  have h1K : (0 : ℝ) < 1 + K := by linarith
  have hA : 0 ≤ (t - c + K) / (1 + K) := div_nonneg (by linarith) h1K.le
  unfold hC gC
  rw [abs_of_nonneg ht]
  exact max_eq_right (le_trans (by linarith) (le_min ht hA))

theorem hC_of_nonpos {K c t : ℝ} (hK : 0 < K) (hc : c ≤ K) (ht : t ≤ 0) :
    hC K c t = -gC K c (-t) := by
  have h1K : (0 : ℝ) < 1 + K := by linarith
  have hA : 0 ≤ (-t - c + K) / (1 + K) := div_nonneg (by linarith) h1K.le
  unfold hC gC
  rw [abs_of_nonpos ht, min_eq_left (ht.trans hA), ← max_neg_neg, neg_neg, max_comm]

theorem gC_nonneg {K c r : ℝ} (hK : 0 < K) (hc : c ≤ K) (hr : 0 ≤ r) : 0 ≤ gC K c r :=
  le_min hr (div_nonneg (by linarith) (by linarith))

theorem hInv_of_nonneg {K c x : ℝ} (hx : 0 ≤ x) : hInv K c x = fC K c x := by
  unfold hInv; simp only [hx, ↓reduceIte]

theorem hInv_of_nonpos {K c x : ℝ} (hc : c ≤ K) (hx : x ≤ 0) : hInv K c x = -fC K c (-x) := by
  unfold hInv
  rcases eq_or_lt_of_le hx with h0 | hlt
  · subst h0; simp only [le_refl, ↓reduceIte, neg_zero, fC_zero hc]
  · simp only [not_le.2 hlt, ↓reduceIte]

theorem hInv_hC {K c t : ℝ} (hK : 0 < K) (hc : c ≤ K) : hInv K c (hC K c t) = t := by
  rcases le_total 0 t with ht | ht
  · rw [hC_of_nonneg hK hc ht, hInv_of_nonneg (gC_nonneg hK hc ht), fC_gC hK]
  · rw [hC_of_nonpos hK hc ht, hInv_of_nonpos hc (neg_nonpos.2 (gC_nonneg hK hc (neg_nonneg.2 ht))),
      neg_neg, fC_gC hK, neg_neg]

theorem hC_hInv {K c x : ℝ} (hK : 0 < K) (hc : c ≤ K) : hC K c (hInv K c x) = x := by
  rcases le_total 0 x with hx | hx
  · rw [hInv_of_nonneg hx, hC_of_nonneg hK hc (hx.trans (le_fC K c x)), gC_fC hK]
  · rw [hInv_of_nonpos hc hx, hC_of_nonpos hK hc (neg_nonpos.2 ((neg_nonneg.2 hx).trans
      (le_fC K c _))), neg_neg, gC_fC hK, neg_neg]

theorem abs_hC {K c t : ℝ} (hK : 0 < K) (hc : c ≤ K) : |hC K c t| = gC K c |t| := by
  rcases le_total 0 t with ht | ht
  · rw [hC_of_nonneg hK hc ht, abs_of_nonneg (gC_nonneg hK hc ht), abs_of_nonneg ht]
  · rw [hC_of_nonpos hK hc ht, abs_neg, abs_of_nonneg (gC_nonneg hK hc (neg_nonneg.2 ht)),
      abs_of_nonpos ht]

theorem abs_hInv {K c x : ℝ} (hc : c ≤ K) : |hInv K c x| = fC K c |x| := by
  rcases le_total 0 x with hx | hx
  · rw [hInv_of_nonneg hx, abs_of_nonneg (hx.trans (le_fC K c x)), abs_of_nonneg hx]
  · rw [hInv_of_nonpos hc hx, abs_neg, abs_of_nonneg ((neg_nonneg.2 hx).trans (le_fC K c _)),
      abs_of_nonpos hx]

theorem hC_zero_depth {K t : ℝ} (hK : 0 < K) (ht : |t| ≤ 1) : hC K 0 t = t := by
  rcases le_total 0 t with h | h
  · rw [hC_of_nonneg hK hK.le h, gC_of_le_one hK (by rwa [abs_of_nonneg h] at ht)]
  · rw [hC_of_nonpos hK hK.le h, gC_of_le_one hK (by rwa [abs_of_nonpos h] at ht), neg_neg]

theorem gC_le_one {K c r : ℝ} (hK : 0 < K) (hr : r ≤ 1 + c) : gC K c r ≤ 1 :=
  (min_le_right _ _).trans (by rw [div_le_one (by linarith)]; linarith)

theorem gC_one_add {K c : ℝ} (hK : 0 < K) (hc : 0 ≤ c) : gC K c (1 + c) = 1 := by
  unfold gC
  rw [show (1 + c - c + K) / (1 + K) = 1 by field_simp; ring]
  exact min_eq_right (by linarith)

/-! ### The cup map -/

variable {d : ℕ}

theorem exists_abs_eq_norm (y : Fin d → ℝ) (hy : 0 < ‖y‖) : ∃ j, |y j| = ‖y‖ := by
  by_contra h
  simp only [not_exists] at h
  have : ‖y‖ < ‖y‖ := (pi_norm_lt_iff hy).2 fun j => by
    rw [Real.norm_eq_abs]
    exact lt_of_le_of_ne (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm y j) (h j)
  exact lt_irrefl _ this

theorem norm_eq_of_abs {x : Fin d → ℝ} {r : ℝ} (hr : 0 ≤ r) (hle : ∀ j, |x j| ≤ r) (j : Fin d)
    (hj : |x j| = r) : ‖x‖ = r :=
  le_antisymm ((pi_norm_le_iff_of_nonneg hr).2 fun i => by rw [Real.norm_eq_abs]; exact hle i)
    (by rw [← hj, ← Real.norm_eq_abs]; exact norm_le_pi_norm x j)

theorem abs_le_norm' (x : Fin d → ℝ) (j : Fin d) : |x j| ≤ ‖x‖ := by
  rw [← Real.norm_eq_abs]; exact norm_le_pi_norm x j

/-- The depth `c(y) = max(0, ‖y‖ − 1)`. -/
def depth (y : Fin d → ℝ) : ℝ := max 0 (‖y‖ - 1)

/-- The **cup map** (profile constant `K = L + 1`). -/
def cupMap (T σ L : ℝ) (y : Fin d → ℝ) : (Fin d → ℝ) × ℝ :=
  (fun j => hC (L + 1) (depth y) (y j), T - σ * depth y)

/-- Its inverse. -/
def cupInv (T σ L : ℝ) (p : (Fin d → ℝ) × ℝ) : Fin d → ℝ :=
  fun j => hInv (L + 1) (σ * (T - p.2)) (p.1 j)

/-- The **cup**: a top `{‖x‖ ≤ 1, s = T}` and a side `{‖x‖ = 1, s = T − σc, 0 ≤ c ≤ L}`. -/
def cupSet (T σ L : ℝ) : Set ((Fin d → ℝ) × ℝ) :=
  {p | (‖p.1‖ ≤ 1 ∧ p.2 = T) ∨ (‖p.1‖ = 1 ∧ ∃ c ∈ Icc 0 L, p.2 = T - σ * c)}

variable {T σ L : ℝ}

theorem depth_nonneg (y : Fin d → ℝ) : 0 ≤ depth y := le_max_left _ _

theorem depth_le (hL : 0 ≤ L) {y : Fin d → ℝ} (hy : ‖y‖ ≤ 1 + L) : depth y ≤ L :=
  max_le hL (by linarith)

theorem depth_eq_zero {y : Fin d → ℝ} : depth y = 0 ↔ ‖y‖ ≤ 1 := by
  unfold depth
  constructor
  · intro h; have := le_max_right 0 (‖y‖ - 1); rw [h] at this; linarith
  · intro h; exact max_eq_left (by linarith)

theorem isPLOn_depth : TauCeti.IsPLOn (fun y : Fin d → ℝ => depth y) univ :=
  (isPLOn_max (isPLOn_const' 0 univ) (isPLOn_add (isPLOn_norm univ) (isPLOn_const' (-1) univ))).congr
    fun y _ => by simp only [depth, sub_eq_add_neg]

theorem isPLOn_cupMap : TauCeti.IsPLOn (cupMap (d := d) T σ L) univ := by
  have hyj : ∀ j : Fin d, TauCeti.IsPLOn (fun y : Fin d → ℝ => y j) univ := fun j =>
    isPLOn_continuousAffineMap (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ)
      j).toContinuousAffineMap univ
  have habs : ∀ j : Fin d, TauCeti.IsPLOn (fun y : Fin d → ℝ => |y j|) univ := fun j =>
    (isPLOn_max (hyj j) (isPLOn_neg (hyj j))).congr fun y _ => abs_eq_max_neg
  have hA : ∀ j : Fin d, TauCeti.IsPLOn (fun y : Fin d → ℝ =>
      (|y j| - depth y + (L + 1)) / (1 + (L + 1))) univ := fun j =>
    (isPLOn_const_mul (isPLOn_add (isPLOn_add (habs j) (isPLOn_neg isPLOn_depth))
      (isPLOn_const' (L + 1) univ)) (1 / (1 + (L + 1)))).congr fun y _ => by ring
  refine (TauCeti.IsPLOn.prodMk (isPLOn_pi fun j => (isPLOn_max (isPLOn_neg (hA j))
    (isPLOn_min (hyj j) (hA j))).congr fun y _ => rfl)
    ((isPLOn_add (isPLOn_const' T univ) (isPLOn_const_mul isPLOn_depth (-σ))).congr
      fun y _ => by ring)).congr fun y _ => rfl

variable (hL : 0 < L) (hσ : σ * σ = 1)
include hL hσ

theorem cupInv_cupMap {y : Fin d → ℝ} (hy : y ∈ closedBall (0 : Fin d → ℝ) (1 + L)) :
    cupInv T σ L (cupMap T σ L y) = y := by
  funext j
  have hc : σ * (T - (T - σ * depth y)) = depth y := by
    rw [sub_sub_cancel, ← mul_assoc, hσ, one_mul]
  simp only [cupMap, cupInv]
  rw [hc]
  exact hInv_hC (by linarith) ((depth_le hL.le (mem_closedBall_zero_iff.1 hy)).trans (by linarith))

theorem injOn_cupMap : InjOn (cupMap (d := d) T σ L) (closedBall 0 (1 + L)) :=
  LeftInvOn.injOn fun _ hy => cupInv_cupMap hL hσ hy

omit hσ in
theorem cupMap_of_norm_le_one {y : Fin d → ℝ} (hy : ‖y‖ ≤ 1) : cupMap T σ L y = (y, T) := by
  have h0 : depth y = 0 := depth_eq_zero.2 hy
  simp only [cupMap, h0, mul_zero, sub_zero, Prod.mk.injEq, and_true]
  funext j
  exact hC_zero_depth (by linarith) ((abs_le_norm' y j).trans hy)

omit hσ in
theorem image_cupMap : cupMap T σ L '' closedBall (0 : Fin d → ℝ) (1 + L) = cupSet T σ L := by
  have hK : (0 : ℝ) < L + 1 := by linarith
  ext ⟨x, s⟩
  constructor
  · rintro ⟨y, hy, hxy⟩
    rw [mem_closedBall_zero_iff] at hy
    by_cases hy1 : ‖y‖ ≤ 1
    · rw [cupMap_of_norm_le_one hL hy1, Prod.mk.injEq] at hxy
      obtain ⟨rfl, rfl⟩ := hxy
      exact Or.inl ⟨hy1, rfl⟩
    · have hc : depth y = ‖y‖ - 1 := max_eq_right (by linarith)
      simp only [cupMap, Prod.mk.injEq] at hxy
      obtain ⟨rfl, rfl⟩ := hxy
      refine Or.inr ⟨?_, depth y, ⟨depth_nonneg y, depth_le hL.le hy⟩, rfl⟩
      obtain ⟨j₀, hj₀⟩ := exists_abs_eq_norm y (by linarith)
      have hdK : depth y ≤ L + 1 := (depth_le hL.le hy).trans (by linarith)
      refine norm_eq_of_abs zero_le_one (fun j => ?_) j₀ ?_
      · rw [abs_hC hK hdK]
        exact gC_le_one hK (by rw [hc]; linarith [abs_le_norm' y j])
      · rw [abs_hC hK hdK, hj₀, show ‖y‖ = 1 + depth y by rw [hc]; ring]
        exact gC_one_add hK (depth_nonneg y)
  · rintro (⟨hx, rfl⟩ | ⟨hx, c, hc, rfl⟩)
    · exact ⟨x, mem_closedBall_zero_iff.2 (by linarith), cupMap_of_norm_le_one hL hx⟩
    · have hcK : c ≤ L + 1 := by linarith [hc.2]
      set y : Fin d → ℝ := fun j => hInv (L + 1) c (x j)
      have hyj : ∀ j, |y j| = fC (L + 1) c |x j| := fun j => abs_hInv hcK
      obtain ⟨j₀, hj₀⟩ := exists_abs_eq_norm x (by rw [hx]; norm_num)
      have hny : ‖y‖ = 1 + c := by
        refine norm_eq_of_abs (by linarith [hc.1]) (fun j => ?_) j₀ ?_
        · rw [hyj, ← fC_one hc.1]
          exact fC_mono hK ((abs_le_norm' x j).trans hx.le)
        · rw [hyj, hj₀, hx, fC_one hc.1]
      have hdy : depth y = c := by unfold depth; rw [hny]; simp only [add_sub_cancel_left]; exact max_eq_right hc.1
      refine ⟨y, mem_closedBall_zero_iff.2 (by rw [hny]; linarith [hc.2]), ?_⟩
      simp only [cupMap, hdy, Prod.mk.injEq, and_true]
      funext j
      exact hC_hInv hK hcK

theorem cupMap_snd_eq_rim {y : Fin d → ℝ} :
    (cupMap T σ L y).2 = T - σ * L ↔ ‖y‖ = 1 + L := by
  have hσ0 : σ ≠ 0 := fun h => by rw [h, zero_mul] at hσ; exact zero_ne_one hσ
  simp only [cupMap]
  constructor
  · intro h
    have h1 : depth y = L := mul_left_cancel₀ hσ0 (by linarith)
    unfold depth at h1
    rcases le_total 0 (‖y‖ - 1) with h2 | h2
    · rw [max_eq_right h2] at h1; linarith
    · rw [max_eq_left h2] at h1; linarith
  · intro h
    have : depth y = L := by
      unfold depth; rw [h, max_eq_right (by linarith : (0 : ℝ) ≤ 1 + L - 1)]; ring
    rw [this]

omit hL in
theorem cupMap_snd_eq_top {y : Fin d → ℝ} : (cupMap T σ L y).2 = T ↔ ‖y‖ ≤ 1 := by
  have hσ0 : σ ≠ 0 := fun h => by rw [h, zero_mul] at hσ; exact zero_ne_one hσ
  simp only [cupMap, sub_eq_self, mul_eq_zero, hσ0, false_or]
  exact depth_eq_zero

omit hL hσ

/-! ### Splitting a block -/

variable {q ca : ℕ}

/-- `ℝ^{q+ca} → ℝ^q × ℝ^{ca}`. -/
def split (u : Fin (q + ca) → ℝ) : (Fin q → ℝ) × (Fin ca → ℝ) :=
  (fun i => u (Fin.castAdd ca i), fun j => u (Fin.natAdd q j))

theorem norm_split_eq (u : Fin (q + ca) → ℝ) : max ‖(split u).1‖ ‖(split u).2‖ = ‖u‖ := by
  refine le_antisymm (max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg u)).2 fun i =>
    norm_le_pi_norm u _) ((pi_norm_le_iff_of_nonneg (norm_nonneg u)).2 fun j =>
    norm_le_pi_norm u _)) ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_)
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · exact (norm_le_pi_norm (split u).1 i).trans (le_max_left _ _)
  · exact (norm_le_pi_norm (split u).2 j).trans (le_max_right _ _)

theorem split_append (y : Fin q → ℝ) (a : Fin ca → ℝ) : split (Fin.append y a) = (y, a) := by
  simp [split]

theorem injective_split : Function.Injective (split (q := q) (ca := ca)) := fun u u' h => by
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · exact congrFun (congrArg Prod.fst h) i
  · exact congrFun (congrArg Prod.snd h) j

theorem isPLOn_split (s : Set (Fin (q + ca) → ℝ)) : TauCeti.IsPLOn (split (q := q) (ca := ca)) s :=
  TauCeti.IsPLOn.prodMk (isPLOn_pi fun i => isPLOn_continuousAffineMap (ContinuousLinearMap.proj
      (R := ℝ) (φ := fun _ : Fin (q + ca) => ℝ) (Fin.castAdd ca i)).toContinuousAffineMap s)
    (isPLOn_pi fun j => isPLOn_continuousAffineMap (ContinuousLinearMap.proj
      (R := ℝ) (φ := fun _ : Fin (q + ca) => ℝ) (Fin.natAdd q j)).toContinuousAffineMap s)

/-! ### The unit ball as a cone -/

section Cone

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem isConeInjective_zero_sphere : TopComb.IsConeInjective (0 : V) (sphere 0 1) := by
  intro y hy y' hy' t ht t' ht' he
  simp only [smul_zero, add_zero] at he
  have hn := congrArg norm he
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1,
    abs_of_nonneg ht'.1, mem_sphere_zero_iff_norm.1 hy, mem_sphere_zero_iff_norm.1 hy',
    mul_one, mul_one] at hn
  subst hn
  rcases eq_or_lt_of_le ht.1 with h0 | hpos
  · exact Or.inl ⟨h0.symm, h0.symm⟩
  · exact Or.inr ⟨rfl, smul_right_injective V hpos.ne' he⟩

theorem coneSet_zero_sphere {y₀ : V} (hy₀ : y₀ ∈ sphere (0 : V) 1) :
    TopComb.coneSet (0 : V) (sphere 0 1) = closedBall 0 1 := by
  ext x
  constructor
  · rintro ⟨y, hy, t, ht, rfl⟩
    rw [smul_zero, add_zero, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1, mem_sphere_zero_iff_norm.1 hy, mul_one]
    exact ht.2
  · intro hx
    rw [mem_closedBall_zero_iff] at hx
    rcases eq_or_ne x 0 with rfl | hx0
    · exact ⟨y₀, hy₀, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    · have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx0
      refine ⟨‖x‖⁻¹ • x, ?_, ‖x‖, ⟨norm_nonneg x, hx⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
      · rw [smul_zero, add_zero, smul_smul, mul_inv_cancel₀ hn, one_smul]

end Cone

/-! ### The two parametrizations of the model -/

open Model

variable {k β : ℕ}

/-- The parameter space `W = ℝ^{k+1} × ℝ^{q+ca}`; the parameter cell is its unit ball. -/
abbrev Wsp (k q ca : ℕ) := (Fin (k + 1) → ℝ) × (Fin (q + ca) → ℝ)

/-- The point `(s, x, split u, 0)` of the model. -/
def toPt (s : ℝ) (x : Fin (k + 1) → ℝ) (u : Fin (q + ca) → ℝ) : Pt k q ca β :=
  (s, x, (split u).1, (split u).2, 0)

/-- The cup of `cup × E`: `T = 2`, downwards, depth `9/4`. -/
abbrev cupA (y : Fin (k + 1) → ℝ) : (Fin (k + 1) → ℝ) × ℝ := cupMap 2 1 (9 / 4) y

/-- The cup of `H*` in the `w`-block: `T = −1/4`, upwards, depth `9/4`. -/
abbrev cupB (u : Fin (q + ca) → ℝ) : (Fin (q + ca) → ℝ) × ℝ := cupMap (-1 / 4) (-1) (9 / 4) u

/-- The parametrization of `cup × E`. -/
def aMap (z : Wsp k q ca) : Pt k q ca β :=
  toPt (cupA ((13 / 4 : ℝ) • z.1)).2 (cupA ((13 / 4 : ℝ) • z.1)).1 z.2

/-- The parametrization of `H*`. -/
def bMap (z : Wsp k q ca) : Pt k q ca β :=
  toPt (cupB ((13 / 4 : ℝ) • z.2)).2 z.1 (cupB ((13 / 4 : ℝ) • z.2)).1

/-- `H* = I^{k+1} × ((E × {s₀}) ∪ (∂E × [s₀, 2]))`, `s₀ = −1/4`. -/
def Hs (k q ca β : ℕ) : Set (Pt k q ca β) :=
  {z | z.b = 0 ∧ ‖z.x‖ ≤ 1 ∧ ((z.w ≤ 1 ∧ z.s = -1 / 4) ∨ (z.w = 1 ∧ -1 / 4 ≤ z.s ∧ z.s ≤ 2))}

theorem w_toPt (s : ℝ) (x : Fin (k + 1) → ℝ) (u : Fin (q + ca) → ℝ) :
    (toPt (β := β) s x u).w = ‖u‖ := norm_split_eq u

theorem mem_K {z : Wsp k q ca} : z ∈ closedBall (0 : Wsp k q ca) 1 ↔ ‖z.1‖ ≤ 1 ∧ ‖z.2‖ ≤ 1 := by
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]

theorem norm_eq_one_K {z : Wsp k q ca} (hz : z ∈ closedBall (0 : Wsp k q ca) 1) :
    ‖z‖ = 1 ↔ ‖z.1‖ = 1 ∨ ‖z.2‖ = 1 := by
  rw [mem_K] at hz
  rw [Prod.norm_def]
  constructor
  · intro h
    rcases le_total ‖z.1‖ ‖z.2‖ with h' | h'
    · rw [max_eq_right h'] at h; exact Or.inr h
    · rw [max_eq_left h'] at h; exact Or.inl h
  · rintro (h | h)
    · rw [h]; exact max_eq_left hz.2
    · rw [h]; exact max_eq_right hz.1

theorem smul_mem_R {d : ℕ} {y : Fin d → ℝ} :
    (13 / 4 : ℝ) • y ∈ closedBall (0 : Fin d → ℝ) (1 + 9 / 4) ↔ ‖y‖ ≤ 1 := by
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  constructor <;> intro h <;> linarith

theorem norm_smul_R {d : ℕ} {y : Fin d → ℝ} : ‖(13 / 4 : ℝ) • y‖ = 1 + 9 / 4 ↔ ‖y‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  constructor <;> intro h <;> linarith

theorem hL₀ : (0 : ℝ) < 9 / 4 := by norm_num
theorem hσA : (1 : ℝ) * 1 = 1 := by norm_num
theorem hσB : (-1 : ℝ) * -1 = 1 := by norm_num

theorem isPLOn_aMap : TauCeti.IsPLOn (aMap (k := k) (q := q) (ca := ca) (β := β)) univ := by
  have h1 : TauCeti.IsPLOn (fun z : Wsp k q ca => cupA ((13 / 4 : ℝ) • z.1)) univ :=
    isPLOn_cupMap.comp (isPLOn_continuousAffineMap ((13 / 4 : ℝ) • ContinuousLinearMap.fst ℝ
      (Fin (k + 1) → ℝ) (Fin (q + ca) → ℝ)).toContinuousAffineMap univ) fun _ _ => mem_univ _
  have h2 : TauCeti.IsPLOn (fun z : Wsp k q ca => split z.2) univ :=
    (isPLOn_split univ).comp (isPLOn_continuousAffineMap (ContinuousLinearMap.snd ℝ
      (Fin (k + 1) → ℝ) (Fin (q + ca) → ℝ)).toContinuousAffineMap univ) fun _ _ => mem_univ _
  refine (TauCeti.IsPLOn.prodMk (isPLOn_prod_iff.1 h1).2 (TauCeti.IsPLOn.prodMk (isPLOn_prod_iff.1 h1).1
    (TauCeti.IsPLOn.prodMk (isPLOn_prod_iff.1 h2).1 (TauCeti.IsPLOn.prodMk (isPLOn_prod_iff.1 h2).2
    (isPLOn_continuousAffineMap (0 : Wsp k q ca →L[ℝ] (Fin β → ℝ)).toContinuousAffineMap
      univ))))).congr fun z _ => rfl

theorem isPLOn_bMap : TauCeti.IsPLOn (bMap (k := k) (q := q) (ca := ca) (β := β)) univ := by
  have h1 : TauCeti.IsPLOn (fun z : Wsp k q ca => cupB ((13 / 4 : ℝ) • z.2)) univ :=
    isPLOn_cupMap.comp (isPLOn_continuousAffineMap ((13 / 4 : ℝ) • ContinuousLinearMap.snd ℝ
      (Fin (k + 1) → ℝ) (Fin (q + ca) → ℝ)).toContinuousAffineMap univ) fun _ _ => mem_univ _
  have h2 : TauCeti.IsPLOn (fun z : Wsp k q ca => split (cupB ((13 / 4 : ℝ) • z.2)).1) univ :=
    (isPLOn_split univ).comp (isPLOn_prod_iff.1 h1).1 fun _ _ => mem_univ _
  refine (TauCeti.IsPLOn.prodMk (isPLOn_prod_iff.1 h1).2 (TauCeti.IsPLOn.prodMk (isPLOn_continuousAffineMap
    (ContinuousLinearMap.fst ℝ (Fin (k + 1) → ℝ) (Fin (q + ca) → ℝ)).toContinuousAffineMap univ)
    (TauCeti.IsPLOn.prodMk (isPLOn_prod_iff.1 h2).1 (TauCeti.IsPLOn.prodMk (isPLOn_prod_iff.1 h2).2
    (isPLOn_continuousAffineMap (0 : Wsp k q ca →L[ℝ] (Fin β → ℝ)).toContinuousAffineMap
      univ))))).congr fun z _ => rfl

theorem injOn_aMap : InjOn (aMap (k := k) (q := q) (ca := ca) (β := β)) (closedBall 0 1) := by
  intro z hz z' hz' he
  simp only [aMap, toPt, Prod.mk.injEq] at he
  obtain ⟨h1, h2, h3, h4, -⟩ := he
  have hc : cupA ((13 / 4 : ℝ) • z.1) = cupA ((13 / 4 : ℝ) • z'.1) := Prod.ext h2 h1
  have := injOn_cupMap hL₀ hσA (smul_mem_R.2 (mem_K.1 hz).1) (smul_mem_R.2 (mem_K.1 hz').1) hc
  refine Prod.ext (smul_right_injective _ (by norm_num : (13 / 4 : ℝ) ≠ 0) this)
    (injective_split (Prod.ext h3 h4))

theorem injOn_bMap : InjOn (bMap (k := k) (q := q) (ca := ca) (β := β)) (closedBall 0 1) := by
  intro z hz z' hz' he
  simp only [bMap, toPt, Prod.mk.injEq] at he
  obtain ⟨h1, h2, h3, h4, -⟩ := he
  have hc : cupB ((13 / 4 : ℝ) • z.2) = cupB ((13 / 4 : ℝ) • z'.2) :=
    Prod.ext (injective_split (Prod.ext h3 h4)) h1
  have := injOn_cupMap hL₀ hσB (smul_mem_R.2 (mem_K.1 hz).2) (smul_mem_R.2 (mem_K.1 hz').2) hc
  exact Prod.ext h2 (smul_right_injective _ (by norm_num : (13 / 4 : ℝ) ≠ 0) this)

section Components

variable (z : Wsp k q ca)

theorem aMap_s : (aMap (β := β) z).s = (cupA ((13 / 4 : ℝ) • z.1)).2 := rfl
theorem aMap_x : (aMap (β := β) z).x = (cupA ((13 / 4 : ℝ) • z.1)).1 := rfl
theorem aMap_w : (aMap (β := β) z).w = ‖z.2‖ := norm_split_eq _
theorem aMap_b : (aMap (β := β) z).b = 0 := rfl
theorem bMap_s : (bMap (β := β) z).s = (cupB ((13 / 4 : ℝ) • z.2)).2 := rfl
theorem bMap_x : (bMap (β := β) z).x = z.1 := rfl
theorem bMap_w : (bMap (β := β) z).w = ‖(cupB ((13 / 4 : ℝ) • z.2)).1‖ :=
  norm_split_eq (cupB ((13 / 4 : ℝ) • z.2)).1
theorem bMap_b : (bMap (β := β) z).b = 0 := rfl

end Components

theorem cupA_mem {z : Wsp k q ca} (hz : z ∈ closedBall (0 : Wsp k q ca) 1) :
    cupA ((13 / 4 : ℝ) • z.1) ∈ cupSet 2 1 (9 / 4) := by
  rw [← image_cupMap (T := 2) (σ := 1) hL₀]
  exact mem_image_of_mem _ (smul_mem_R.2 (mem_K.1 hz).1)

theorem cupB_mem {z : Wsp k q ca} (hz : z ∈ closedBall (0 : Wsp k q ca) 1) :
    cupB ((13 / 4 : ℝ) • z.2) ∈ cupSet (-1 / 4) (-1) (9 / 4) := by
  rw [← image_cupMap (T := -1 / 4) (σ := -1) hL₀]
  exact mem_image_of_mem _ (smul_mem_R.2 (mem_K.1 hz).2)

theorem cupSet_A_bounds {d : ℕ} {p : (Fin d → ℝ) × ℝ} (hp : p ∈ cupSet 2 1 (9 / 4)) :
    ‖p.1‖ ≤ 1 ∧ -1 / 4 ≤ p.2 ∧ p.2 ≤ 2 := by
  rcases hp with ⟨h1, h2⟩ | ⟨h1, c, hc, h2⟩
  · rw [h2]; exact ⟨h1, by norm_num, le_rfl⟩
  · rw [h2]; exact ⟨h1.le, by linarith [hc.2], by linarith [hc.1]⟩

theorem cupSet_B_bounds {d : ℕ} {p : (Fin d → ℝ) × ℝ} (hp : p ∈ cupSet (-1 / 4) (-1) (9 / 4)) :
    ‖p.1‖ ≤ 1 ∧ -1 / 4 ≤ p.2 ∧ p.2 ≤ 2 := by
  rcases hp with ⟨h1, h2⟩ | ⟨h1, c, hc, h2⟩
  · rw [h2]; exact ⟨h1, le_rfl, by norm_num⟩
  · rw [h2]; exact ⟨h1.le, by linarith [hc.1], by linarith [hc.2]⟩

theorem image_aMap :
    aMap (k := k) (q := q) (ca := ca) (β := β) '' closedBall 0 1 = cupE k q ca β (-1 / 4) := by
  ext pt
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hp := cupA_mem hz
    refine ⟨rfl, by rw [aMap_w]; exact (mem_K.1 hz).2, ?_⟩
    rw [aMap_x, aMap_s]
    rcases hp with ⟨h1, h2⟩ | ⟨h1, c, hc, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inl ⟨h1, by rw [h2]; linarith [hc.2], by rw [h2]; linarith [hc.1]⟩
  · obtain ⟨s, x, y, a, b⟩ := pt
    rintro ⟨hb, hw, h⟩
    have hb' : b = 0 := hb
    subst hb'
    have hp : (x, s) ∈ cupSet (d := k + 1) 2 1 (9 / 4) := by
      rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h1, 2 - s, ⟨by linarith, by linarith⟩, by ring⟩
      · exact Or.inl ⟨h1, h2⟩
    rw [← image_cupMap (T := 2) (σ := 1) hL₀] at hp
    obtain ⟨y₀, hy₀, he⟩ := hp
    rw [mem_closedBall_zero_iff] at hy₀
    refine ⟨((4 / 13 : ℝ) • y₀, Fin.append y a), mem_K.2 ⟨?_, ?_⟩, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
    · rw [← norm_split_eq, split_append]; exact hw
    · have hy : (13 / 4 : ℝ) • (4 / 13 : ℝ) • y₀ = y₀ := by rw [smul_smul]; norm_num
      simp only [aMap, toPt, hy, he, split_append]

theorem image_bMap :
    bMap (k := k) (q := q) (ca := ca) (β := β) '' closedBall 0 1 = Hs k q ca β := by
  ext pt
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hp := cupB_mem hz
    refine ⟨rfl, by rw [bMap_x]; exact (mem_K.1 hz).1, ?_⟩
    rw [bMap_w, bMap_s]
    rcases hp with ⟨h1, h2⟩ | ⟨h1, c, hc, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, by rw [h2]; linarith [hc.1], by rw [h2]; linarith [hc.2]⟩
  · obtain ⟨s, x, y, a, b⟩ := pt
    rintro ⟨hb, hx, h⟩
    have hb' : b = 0 := hb
    subst hb'
    set u : Fin (q + ca) → ℝ := Fin.append y a
    have hu : ‖u‖ = max ‖y‖ ‖a‖ := by rw [← norm_split_eq, split_append]
    have hp : (u, s) ∈ cupSet (d := q + ca) (-1 / 4) (-1) (9 / 4) := by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨by rw [hu]; exact h1, h2⟩
      · exact Or.inr ⟨by rw [hu]; exact h1, s + 1 / 4, ⟨by linarith, by linarith⟩, by ring⟩
    rw [← image_cupMap (T := -1 / 4) (σ := -1) hL₀] at hp
    obtain ⟨u₀, hu₀, he⟩ := hp
    rw [mem_closedBall_zero_iff] at hu₀
    refine ⟨(x, (4 / 13 : ℝ) • u₀), mem_K.2 ⟨hx, ?_⟩, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
    · have hy : (13 / 4 : ℝ) • (4 / 13 : ℝ) • u₀ = u₀ := by rw [smul_smul]; norm_num
      simp only [bMap, toPt, hy, he, u, split_append]

theorem aMap_mem_Hs {z : Wsp k q ca} (hz : z ∈ closedBall (0 : Wsp k q ca) 1) :
    aMap (β := β) z ∈ Hs k q ca β ↔ ‖z‖ = 1 := by
  obtain ⟨hx1, hs1, hs2⟩ := cupSet_A_bounds (cupA_mem hz)
  have hrim : (cupA ((13 / 4 : ℝ) • z.1)).2 = -1 / 4 ↔ ‖z.1‖ = 1 := by
    rw [← norm_smul_R, ← cupMap_snd_eq_rim (T := 2) hL₀ hσA]
    constructor <;> intro h <;> linarith
  rw [norm_eq_one_K hz]
  simp only [Hs, mem_ofPred_eq]
  rw [aMap_b, aMap_x, aMap_w, aMap_s]
  constructor
  · rintro ⟨-, -, ⟨-, h⟩ | ⟨h, -⟩⟩
    · exact Or.inl (hrim.1 h)
    · exact Or.inr h
  · rintro (h | h)
    · exact ⟨rfl, hx1, Or.inl ⟨(mem_K.1 hz).2, hrim.2 h⟩⟩
    · exact ⟨rfl, hx1, Or.inr ⟨h, hs1, hs2⟩⟩

theorem bMap_mem_cupE {z : Wsp k q ca} (hz : z ∈ closedBall (0 : Wsp k q ca) 1) :
    bMap (β := β) z ∈ cupE k q ca β (-1 / 4) ↔ ‖z‖ = 1 := by
  obtain ⟨hw1, hs1, hs2⟩ := cupSet_B_bounds (cupB_mem hz)
  have hrim : (cupMap (-1 / 4) (-1) (9 / 4) ((13 / 4 : ℝ) • z.2)).2 = 2 ↔ ‖z.2‖ = 1 := by
    rw [← norm_smul_R, ← cupMap_snd_eq_rim (T := -1 / 4) hL₀ hσB]
    constructor <;> intro h <;> linarith
  rw [norm_eq_one_K hz]
  simp only [cupE, mem_ofPred_eq]
  rw [bMap_b, bMap_x, bMap_w, bMap_s]
  constructor
  · rintro ⟨-, -, ⟨h, -⟩ | ⟨-, h⟩⟩
    · exact Or.inl h
    · exact Or.inr (hrim.1 h)
  · rintro (h | h)
    · exact ⟨rfl, hw1, Or.inl ⟨h, hs1, hs2⟩⟩
    · exact ⟨rfl, hw1, Or.inr ⟨(mem_K.1 hz).1, hrim.2 h⟩⟩

/-! ### The swap of the two halves (Alexander) -/

theorem isCompactPolyhedron_K : IsCompactPolyhedron (closedBall (0 : Wsp k q ca) 1) := by
  rw [show (0 : Wsp k q ca) = (0, 0) from rfl, ← closedBall_prod_same]
  exact isCompactPolyhedron_prod (isCell_closedBall_zero 1).isCompactPolyhedron
    (isCell_closedBall_zero 1).isCompactPolyhedron

theorem isPLOn_norm_W : TauCeti.IsPLOn (fun z : Wsp k q ca => ‖z‖) univ :=
  (isPLOn_max ((isPLOn_norm univ).comp (isPLOn_continuousAffineMap (ContinuousLinearMap.fst ℝ
    (Fin (k + 1) → ℝ) (Fin (q + ca) → ℝ)).toContinuousAffineMap univ) fun _ _ => mem_univ _)
    ((isPLOn_norm univ).comp (isPLOn_continuousAffineMap (ContinuousLinearMap.snd ℝ
    (Fin (k + 1) → ℝ) (Fin (q + ca) → ℝ)).toContinuousAffineMap univ) fun _ _ => mem_univ _)).congr
    fun z _ => Prod.norm_def z

theorem isCompactPolyhedron_S : IsCompactPolyhedron (sphere (0 : Wsp k q ca) 1) := by
  have h := (isCompactPolyhedron_K (k := k) (q := q) (ca := ca)).inter_preimage
    ((isPLOn_norm_W (k := k) (q := q) (ca := ca)).mono (subset_univ _))
    (isCompactPolyhedron_Icc 1 1)
  convert h using 1
  ext z
  simp only [mem_sphere_zero_iff_norm, mem_inter_iff, mem_closedBall_zero_iff, mem_preimage,
    mem_Icc]
  constructor
  · intro h; exact ⟨h.le, h.ge, h.le⟩
  · intro h; exact le_antisymm h.2.2 h.2.1

theorem exists_mem_S : ∃ z₀ : Wsp k q ca, z₀ ∈ sphere (0 : Wsp k q ca) 1 :=
  ⟨(fun _ => 1, 0), by rw [mem_sphere_zero_iff_norm, Prod.norm_def, pi_norm_const, norm_zero]; norm_num⟩

/-- **The core swap**: a PL bijection of `cup × E` onto `H*`, the identity on `cup × E ∩ H*`. -/
theorem exists_core_swap :
    ∃ Φ : Pt k q ca β → Pt k q ca β, TauCeti.IsPLOn Φ (cupE k q ca β (-1 / 4)) ∧
      InjOn Φ (cupE k q ca β (-1 / 4)) ∧ Φ '' cupE k q ca β (-1 / 4) = Hs k q ca β ∧
      ∀ p ∈ cupE k q ca β (-1 / 4), p ∈ Hs k q ca β → Φ p = p := by
  classical
  set K : Set (Wsp k q ca) := closedBall 0 1 with hKdef
  set S : Set (Wsp k q ca) := sphere 0 1 with hSdef
  have hKpoly : IsCompactPolyhedron K := isCompactPolyhedron_K
  have hSpoly : IsCompactPolyhedron S := isCompactPolyhedron_S
  have hSK : S ⊆ K := sphere_subset_closedBall
  set eA : PLEquiv K (cupE k q ca β (-1 / 4)) := PLEquiv.ofInjOn' hKpoly
    (isPLOn_aMap.mono (subset_univ _)) injOn_aMap image_aMap
  set eB : PLEquiv K (Hs k q ca β) := PLEquiv.ofInjOn' hKpoly
    (isPLOn_bMap.mono (subset_univ _)) injOn_bMap image_bMap
  obtain ⟨af, ag, -, hag, -, hagM, hagf, hafg, hafe, -⟩ := UKCollar.exists_maps' eA
  obtain ⟨bf, bg, hbf, hbg, hbfM, hbgM, hbgf, hbfg, hbfe, -⟩ := UKCollar.exists_maps' eB
  have haf : ∀ z ∈ K, af z = aMap z := fun z hz => by rw [hafe z hz]; simp [eA]
  have hbf' : ∀ z ∈ K, bf z = bMap z := fun z hz => by rw [hbfe z hz]; simp [eB]
  have haK : ∀ z ∈ K, aMap (β := β) z ∈ cupE k q ca β (-1 / 4) := fun z hz =>
    image_aMap (β := β) ▸ mem_image_of_mem _ hz
  have hbK : ∀ z ∈ K, bMap (β := β) z ∈ Hs k q ca β := fun z hz =>
    image_bMap (β := β) ▸ mem_image_of_mem _ hz
  -- the boundary homeomorphism `b⁻¹ ∘ a` of `∂K`
  have haS : MapsTo (aMap (β := β)) S (Hs k q ca β) := fun z hz => (aMap_mem_Hs (hSK hz)).2 (mem_sphere_zero_iff_norm.1 hz)
  have hmapS : ∀ z ∈ S, bg (aMap (β := β) z) ∈ S := fun z hz => by
    have hw := hbgM (haS hz)
    have h1 : bMap (β := β) (bg (aMap z)) = aMap z := by rw [← hbf' _ hw]; exact hbfg _ (haS hz)
    have h2 := haK z (hSK hz)
    rw [← h1] at h2
    exact mem_sphere_zero_iff_norm.2 ((bMap_mem_cupE hw).1 h2)
  have himS : (fun z => bg (aMap (β := β) z)) '' S = S := by
    refine Subset.antisymm (image_subset_iff.2 fun z hz => hmapS z hz) fun z' hz' => ?_
    have h1 := (bMap_mem_cupE (β := β) (hSK hz')).2 (mem_sphere_zero_iff_norm.1 hz')
    rw [← image_aMap (β := β)] at h1
    obtain ⟨z, hz, hze⟩ := h1
    have hzS : z ∈ S := mem_sphere_zero_iff_norm.2 ((aMap_mem_Hs hz).1 (hze ▸ hbK z' (hSK hz')))
    refine ⟨z, hzS, ?_⟩
    show bg (aMap z) = z'
    rw [hze, ← hbf' z' (hSK hz'), hbgf z' (hSK hz')]
  have hinjS : InjOn (fun z => bg (aMap (β := β) z)) S := by
    intro z hz z' hz' he
    have h1 := congrArg bf he
    simp only at h1
    rw [hbfg _ (haS hz), hbfg _ (haS hz')] at h1
    exact injOn_aMap (hSK hz) (hSK hz') h1
  have hplS : TauCeti.IsPLOn (fun z => bg (aMap (β := β) z)) S :=
    hbg.comp (isPLOn_aMap.mono (subset_univ _)) haS
  set h : PLEquiv S S := PLEquiv.ofInjOn' hSpoly hplS hinjS himS
  -- the cone extension
  obtain ⟨z₀, hz₀⟩ := exists_mem_S (k := k) (q := q) (ca := ca)
  have hcone : TopComb.coneSet (0 : Wsp k q ca) S = K := coneSet_zero_sphere hz₀
  obtain ⟨Φc, hΦc⟩ := PLEquiv.exists_coneExtension_of_isCompactPolyhedron hSpoly h
    (a := 0) (a' := 0) (by simp [hSdef]) isConeInjective_zero_sphere isConeInjective_zero_sphere
  set G : PLEquiv K K := Φc.cast hcone hcone
  obtain ⟨Gf, Gg, hGf, -, hGfM, hGgM, hGgf, hGfg, hGfe, -⟩ := UKCollar.exists_maps' G
  have hGS : ∀ z ∈ S, Gf z = bg (aMap (β := β) z) := fun z hz => by
    have hx : (1 : ℝ) • z + ((1 : ℝ) - 1) • (0 : Wsp k q ca) ∈ TopComb.coneSet (0 : Wsp k q ca) S :=
      ⟨z, hz, 1, ⟨zero_le_one, le_rfl⟩, by simp⟩
    have h1 := hΦc z hz 1 ⟨zero_le_one, le_rfl⟩ hx
    have hz1 : (1 : ℝ) • z + ((1 : ℝ) - 1) • (0 : Wsp k q ca) = z := by simp
    rw [hGfe z (hSK hz), PLEquiv.cast_apply]
    have h2 : (⟨z, hcone ▸ hSK hz⟩ : TopComb.coneSet (0 : Wsp k q ca) S) = ⟨_, hx⟩ :=
      Subtype.ext hz1.symm
    rw [h2, h1]
    simp [h]
  -- the swap on `cup × E`
  refine ⟨fun p => bf (Gf (ag p)), ?_, ?_, ?_, ?_⟩
  · exact hbf.comp (hGf.comp hag hagM) fun p hp => hGfM (hagM hp)
  · intro p hp p' hp' he
    have h1 := congrArg bg he
    simp only at h1
    rw [hbgf _ (hGfM (hagM hp)), hbgf _ (hGfM (hagM hp'))] at h1
    have h2 := congrArg Gg h1
    rw [hGgf _ (hagM hp), hGgf _ (hagM hp')] at h2
    rw [← hafg p hp, ← hafg p' hp', h2]
  · refine Subset.antisymm (image_subset_iff.2 fun p hp => hbfM (hGfM (hagM hp))) fun p' hp' => ?_
    set u := Gg (bg p')
    have hu : u ∈ K := hGgM (hbgM hp')
    refine ⟨af u, ?_, ?_⟩
    · rw [haf u hu]; exact haK u hu
    · show bf (Gf (ag (af u))) = p'
      rw [hagf u hu, hGfg _ (hbgM hp'), hbfg p' hp']
  · intro p hp hpH
    have hu := hagM hp
    have h1 : aMap (β := β) (ag p) = p := by rw [← haf _ hu]; exact hafg p hp
    have huS : ag p ∈ S := mem_sphere_zero_iff_norm.2 ((aMap_mem_Hs hu).1 (h1 ▸ hpH))
    show bf (Gf (ag p)) = p
    rw [hGS _ huS, h1, hbfg p hpH]

/-! ### The model sets -/

/-- The part of `P₀ ∩ V₀′` where the swap is the identity: `{|w| ≥ 1} ∪ {s ≤ s₀}`. -/
def Wset (k q ca β : ℕ) : Set (Pt k q ca β) :=
  {z | z ∈ P0 k q ca β ∩ modelBox k q ca β ∧ (1 ≤ z.w ∨ z.s ≤ -1 / 4)}

theorem cupE_subset_P :
    cupE k q ca β (-1 / 4) ⊆ P0 k q ca β ∩ modelBox k q ca β := by
  rintro z ⟨hb, hw, h⟩
  have hy : ‖z.y‖ ≤ 1 := (le_max_left _ _).trans hw
  have ha : ‖z.a‖ ≤ 1 := (le_max_right _ _).trans hw
  have hx : ‖z.x‖ ≤ 1 := by rcases h with ⟨h1, -⟩ | ⟨h1, -⟩; exacts [h1.le, h1]
  have hs : -1 / 4 ≤ z.s ∧ z.s ≤ 2 := by
    rcases h with ⟨-, h2, h3⟩ | ⟨-, h2⟩
    · exact ⟨h2, h3⟩
    · rw [h2]; norm_num
  refine ⟨⟨hb, ?_⟩, by linarith [hs.1], by linarith [hs.2], by linarith, by linarith,
    by linarith, by rw [hb, norm_zero]; norm_num⟩
  rcases h with ⟨h1, h2, h3⟩ | h1
  · exact Or.inr (Or.inl ⟨h1, by linarith, h3⟩)
  · exact Or.inr (Or.inr h1)

theorem Hs_subset_box : Hs k q ca β ⊆ modelBox k q ca β := by
  rintro z ⟨hb, hx, h⟩
  have hw : z.w ≤ 1 := by rcases h with ⟨h1, -⟩ | ⟨h1, -⟩; exacts [h1, h1.le]
  have hs : -1 / 4 ≤ z.s ∧ z.s ≤ 2 := by
    rcases h with ⟨-, h2⟩ | ⟨-, h2, h3⟩
    · rw [h2]; norm_num
    · exact ⟨h2, h3⟩
  exact ⟨by linarith [hs.1], by linarith [hs.2], by linarith,
    by linarith [(le_max_left ‖z.y‖ ‖z.a‖).trans hw],
    by linarith [(le_max_right ‖z.y‖ ‖z.a‖).trans hw], by rw [hb, norm_zero]; norm_num⟩

theorem P_eq_union :
    P0 k q ca β ∩ modelBox k q ca β = cupE k q ca β (-1 / 4) ∪ Wset k q ca β := by
  ext z
  constructor
  · intro hz
    by_cases h : 1 ≤ z.w ∨ z.s ≤ -1 / 4
    · exact Or.inr ⟨hz, h⟩
    · left
      simp only [not_or, not_le] at h
      obtain ⟨⟨hb, hP⟩, hs0, -⟩ := hz
      refine ⟨hb, h.1.le, ?_⟩
      rcases hP with ⟨h1, -⟩ | ⟨h1, -, h3⟩ | h1
      · linarith
      · exact Or.inl ⟨h1, h.2.le, h3⟩
      · exact Or.inr h1
  · rintro (hz | hz)
    · exact cupE_subset_P hz
    · exact hz.1

theorem Pstar_eq_union :
    Pstar k q ca β (-1 / 4) ∩ modelBox k q ca β = Hs k q ca β ∪ Wset k q ca β := by
  ext z
  constructor
  · rintro ⟨⟨hb, h⟩, hV⟩
    obtain ⟨hs0, hs4, hx2, hy2, ha2, hb1⟩ := hV
    rcases h with ⟨h1, -⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3, h4⟩
    · linarith
    · exact Or.inr ⟨⟨⟨hb, Or.inr (Or.inl ⟨h1, h2, by linarith⟩)⟩, hs0, hs4, hx2, hy2, ha2, hb1⟩,
        Or.inr h3⟩
    · exact Or.inr ⟨⟨⟨hb, Or.inr (Or.inl ⟨h1, by linarith, h4⟩)⟩, hs0, hs4, hx2, hy2, ha2, hb1⟩,
        Or.inl h2⟩
    · exact Or.inr ⟨⟨⟨hb, Or.inr (Or.inr ⟨h1, h3⟩)⟩, hs0, hs4, hx2, hy2, ha2, hb1⟩, Or.inl h2⟩
    · exact Or.inl ⟨hb, h1, Or.inl ⟨h2, h3⟩⟩
    · exact Or.inl ⟨hb, h1, Or.inr ⟨h2, h3, h4⟩⟩
  · rintro (hz | hz)
    · have hV := Hs_subset_box hz
      obtain ⟨hb, hx, h⟩ := hz
      refine ⟨⟨hb, ?_⟩, hV⟩
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, h1, h2⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hx, h1, h2, h3⟩))))
    · obtain ⟨⟨⟨hb, hP⟩, hV⟩, hW⟩ := hz
      refine ⟨⟨hb, ?_⟩, hV⟩
      have hs0 := hV.1
      rcases hP with ⟨h1, -⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
      · linarith
      · rcases hW with hw | hs
        · by_cases hs' : z.s ≤ -1 / 4
          · exact Or.inr (Or.inl ⟨h1, h2, hs'⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨h1, hw, (not_le.1 hs').le, h3⟩))
        · exact Or.inr (Or.inl ⟨h1, h2, hs⟩)
      · rcases hW with hw | hs
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, hw, h2⟩)))
        · rw [h2] at hs; norm_num at hs

theorem Wset_cupE_Hs {z : Pt k q ca β} (hW : z ∈ Wset k q ca β)
    (hc : z ∈ cupE k q ca β (-1 / 4)) : z ∈ Hs k q ca β := by
  obtain ⟨-, hW⟩ := hW
  obtain ⟨hb, hw, h⟩ := hc
  refine ⟨hb, ?_, ?_⟩
  · rcases h with ⟨h1, -⟩ | ⟨h1, -⟩; exacts [h1.le, h1]
  · rcases hW with hw1 | hs
    · rcases h with ⟨-, h2, h3⟩ | ⟨-, h2⟩
      · exact Or.inr ⟨le_antisymm hw hw1, h2, h3⟩
      · exact Or.inr ⟨le_antisymm hw hw1, by rw [h2]; norm_num, h2.le⟩
    · rcases h with ⟨-, h2, -⟩ | ⟨-, h2⟩
      · exact Or.inl ⟨hw, le_antisymm hs h2⟩
      · rw [h2] at hs; norm_num at hs

theorem Hs_Wset_cupE {z : Pt k q ca β} (hH : z ∈ Hs k q ca β) (hW : z ∈ Wset k q ca β) :
    z ∈ cupE k q ca β (-1 / 4) := by
  obtain ⟨hb, -, h⟩ := hH
  obtain ⟨⟨⟨-, hP⟩, hs0, -⟩, -⟩ := hW
  have hw : z.w ≤ 1 := by rcases h with ⟨h1, -⟩ | ⟨h1, -⟩; exacts [h1, h1.le]
  have hsl : -1 / 4 ≤ z.s := by rcases h with ⟨-, h2⟩ | ⟨-, h2, -⟩; exacts [h2.ge, h2]
  refine ⟨hb, hw, ?_⟩
  rcases hP with ⟨h1, -⟩ | ⟨h1, -, h3⟩ | h1
  · linarith
  · exact Or.inl ⟨h1, hsl, h3⟩
  · exact Or.inr h1

/-! ### Polyhedrality -/

section Poly

theorem isPLOn_s : TauCeti.IsPLOn (fun z : Pt k q ca β => z.s) univ :=
  (isPLOn_continuousAffineMap (ContinuousLinearMap.fst ℝ ℝ ((Fin (k + 1) → ℝ) × (Fin q → ℝ) ×
    (Fin ca → ℝ) × (Fin β → ℝ))).toContinuousAffineMap univ).congr fun _ _ => rfl

theorem isPLOn_normx : TauCeti.IsPLOn (fun z : Pt k q ca β => ‖z.x‖) univ := by
  have h : TauCeti.IsPLOn (fun z : Pt k q ca β => z.x) univ :=
    (isPLOn_continuousAffineMap ((ContinuousLinearMap.fst ℝ (Fin (k + 1) → ℝ) ((Fin q → ℝ) ×
      (Fin ca → ℝ) × (Fin β → ℝ))).comp (ContinuousLinearMap.snd ℝ ℝ ((Fin (k + 1) → ℝ) ×
      (Fin q → ℝ) × (Fin ca → ℝ) × (Fin β → ℝ)))).toContinuousAffineMap univ).congr
      fun _ _ => rfl
  exact (isPLOn_norm univ).comp h fun _ _ => mem_univ _

theorem isPLOn_w : TauCeti.IsPLOn (fun z : Pt k q ca β => z.w) univ := by
  have hy : TauCeti.IsPLOn (fun z : Pt k q ca β => z.y) univ :=
    (isPLOn_continuousAffineMap ((ContinuousLinearMap.fst ℝ (Fin q → ℝ) ((Fin ca → ℝ) ×
      (Fin β → ℝ))).comp ((ContinuousLinearMap.snd ℝ (Fin (k + 1) → ℝ) ((Fin q → ℝ) ×
      (Fin ca → ℝ) × (Fin β → ℝ))).comp (ContinuousLinearMap.snd ℝ ℝ ((Fin (k + 1) → ℝ) ×
      (Fin q → ℝ) × (Fin ca → ℝ) × (Fin β → ℝ))))).toContinuousAffineMap univ).congr
      fun _ _ => rfl
  have ha : TauCeti.IsPLOn (fun z : Pt k q ca β => z.a) univ :=
    (isPLOn_continuousAffineMap ((ContinuousLinearMap.fst ℝ (Fin ca → ℝ) (Fin β → ℝ)).comp
      ((ContinuousLinearMap.snd ℝ (Fin q → ℝ) ((Fin ca → ℝ) × (Fin β → ℝ))).comp
      ((ContinuousLinearMap.snd ℝ (Fin (k + 1) → ℝ) ((Fin q → ℝ) × (Fin ca → ℝ) × (Fin β → ℝ))).comp
      (ContinuousLinearMap.snd ℝ ℝ ((Fin (k + 1) → ℝ) × (Fin q → ℝ) × (Fin ca → ℝ) ×
      (Fin β → ℝ)))))).toContinuousAffineMap univ).congr fun _ _ => rfl
  exact isPLOn_max ((isPLOn_norm univ).comp hy fun _ _ => mem_univ _)
    ((isPLOn_norm univ).comp ha fun _ _ => mem_univ _)

/-- The box `[−½, 2] × I^{k+1} × (2I)^q × (2I)^{ca} × {0}`. -/
def Box0 (k q ca β : ℕ) : Set (Pt k q ca β) :=
  Icc (-1 / 2 : ℝ) 2 ×ˢ (closedBall (0 : Fin (k + 1) → ℝ) 1 ×ˢ (closedBall (0 : Fin q → ℝ) 2 ×ˢ
    (closedBall (0 : Fin ca → ℝ) 2 ×ˢ ({0} : Set (Fin β → ℝ)))))

theorem isCompactPolyhedron_Box0 : IsCompactPolyhedron (Box0 k q ca β) :=
  isCompactPolyhedron_prod (isCompactPolyhedron_Icc _ _) (isCompactPolyhedron_prod
    (isCell_closedBall_zero 1).isCompactPolyhedron (isCompactPolyhedron_prod
    (isCell_closedBall_zero 2).isCompactPolyhedron (isCompactPolyhedron_prod
    (isCell_closedBall_zero 2).isCompactPolyhedron
    (by simpa using isCompactPolyhedron_convexHull_finset ({0} : Finset (Fin β → ℝ))))))

theorem P_eq_box : P0 k q ca β ∩ modelBox k q ca β =
    Box0 k q ca β ∩ (fun z : Pt k q ca β => max (‖z.x‖ - 1) (z.s - 2)) ⁻¹' Icc 0 0 := by
  ext ⟨s, x, y, a, b⟩
  simp only [P0, modelBox, Box0, mem_inter_iff, mem_prod, mem_preimage, mem_Icc,
    mem_closedBall_zero_iff, mem_singleton_iff, mem_ofPred_eq, Pt.s, Pt.x, Pt.y, Pt.a, Pt.b]
  constructor
  · rintro ⟨⟨hb, hP⟩, hs0, hs4, hx2, hy2, ha2, hb1⟩
    have hxs : ‖x‖ ≤ 1 ∧ s ≤ 2 ∧ (‖x‖ = 1 ∨ s = 2) := by
      rcases hP with ⟨h1, -⟩ | ⟨h1, -, h3⟩ | ⟨h1, h2⟩
      · linarith
      · exact ⟨h1.le, h3, Or.inl h1⟩
      · exact ⟨h1, h2.le, Or.inr h2⟩
    obtain ⟨hx1, hs2, h⟩ := hxs
    refine ⟨⟨⟨hs0, hs2⟩, hx1, hy2, ha2, hb⟩, ?_, max_le (by linarith) (by linarith)⟩
    rcases h with h | h
    · exact le_max_of_le_left (by linarith)
    · exact le_max_of_le_right (by linarith)
  · rintro ⟨⟨⟨hs0, hs2⟩, hx1, hy2, ha2, hb⟩, hF0, -⟩
    refine ⟨⟨hb, ?_⟩, hs0, by linarith, by linarith, hy2, ha2, by rw [hb, norm_zero]; norm_num⟩
    by_cases hx : ‖x‖ = 1
    · exact Or.inr (Or.inl ⟨hx, by linarith, hs2⟩)
    · right; right
      refine ⟨hx1, ?_⟩
      by_contra hs
      have h1 : ‖x‖ - 1 < 0 := by
        have := lt_of_le_of_ne hx1 hx; linarith
      have h2 : s - 2 < 0 := by
        have := lt_of_le_of_ne hs2 hs; linarith
      have := max_lt h1 h2
      linarith

theorem isCompactPolyhedron_P : IsCompactPolyhedron (P0 k q ca β ∩ modelBox k q ca β) := by
  rw [P_eq_box]
  exact isCompactPolyhedron_Box0.inter_preimage ((isPLOn_max (isPLOn_add isPLOn_normx
    (isPLOn_const' (-1) univ)) (isPLOn_add isPLOn_s (isPLOn_const' (-2) univ))).mono
      (subset_univ _) |>.congr fun z _ => by simp only [sub_eq_add_neg])
    (isCompactPolyhedron_Icc 0 0)

theorem isCompactPolyhedron_Wset : IsCompactPolyhedron (Wset k q ca β) := by
  have hP := isCompactPolyhedron_P (k := k) (q := q) (ca := ca) (β := β)
  have h : Wset k q ca β = ((P0 k q ca β ∩ modelBox k q ca β) ∩
      (fun z : Pt k q ca β => z.w) ⁻¹' Icc 1 2) ∪
      ((P0 k q ca β ∩ modelBox k q ca β) ∩ (fun z : Pt k q ca β => z.s) ⁻¹' Icc (-1 / 2) (-1 / 4)) := by
    ext z
    simp only [Wset, mem_ofPred_eq, mem_union, mem_inter_iff, mem_preimage, mem_Icc]
    constructor
    · rintro ⟨⟨hP0, hV⟩, h | h⟩
      · exact Or.inl ⟨⟨hP0, hV⟩, h, max_le hV.2.2.2.1 hV.2.2.2.2.1⟩
      · exact Or.inr ⟨⟨hP0, hV⟩, hV.1, h⟩
    · rintro (⟨hP, h, -⟩ | ⟨hP, -, h⟩)
      · exact ⟨hP, Or.inl h⟩
      · exact ⟨hP, Or.inr h⟩
  rw [h]
  exact (hP.inter_preimage (isPLOn_w.mono (subset_univ _)) (isCompactPolyhedron_Icc 1 2)).union
    (hP.inter_preimage (isPLOn_s.mono (subset_univ _)) (isCompactPolyhedron_Icc _ _))

end Poly

end TopComb.MW.LinearFrame.SwapModel

namespace TopComb.MW.LinearFrame

open Set Model SwapModel

/-- **The model swap** ((A1) of `TopComb.MW.LinearFrame.Model`). -/
theorem swapStmt (k q ca β : ℕ) : SwapStmt k q ca β := by
  classical
  obtain ⟨Φ, hΦpl, hΦinj, hΦim, hΦid⟩ := exists_core_swap (k := k) (q := q) (ca := ca) (β := β)
  set cE := cupE k q ca β (-1 / 4) with hcE
  set φ : Pt k q ca β → Pt k q ca β := fun z => if z ∈ cE then Φ z else z with hφdef
  have hφc : ∀ z ∈ cE, φ z = Φ z := fun z hz => by simp only [hφdef, hz, ↓reduceIte]
  have hφn : ∀ z, z ∉ cE → φ z = z := fun z hz => by simp only [hφdef, hz, ↓reduceIte]
  have hφW : ∀ z ∈ Wset k q ca β, φ z = z := fun z hz => by
    by_cases h : z ∈ cE
    · rw [hφc z h]; exact hΦid z h (Wset_cupE_Hs hz h)
    · exact hφn z h
  have hPeq := P_eq_union (k := k) (q := q) (ca := ca) (β := β)
  have hcEpoly : IsCompactPolyhedron cE := by
    rw [hcE, ← image_aMap (β := β)]
    exact isCompactPolyhedron_K.image (isPLOn_aMap.mono (subset_univ _))
  refine ⟨φ, ?_, ?_, ?_, fun z _ hz => hφn z hz⟩
  · have hpl : TauCeti.IsPLOn φ (P0 k q ca β ∩ modelBox k q ca β) := by
      rw [hPeq]
      exact isPLOn_union hcEpoly isCompactPolyhedron_Wset (hΦpl.congr fun z hz => hφc z hz)
        ((isPLOn_id _).congr fun z hz => hφW z hz)
    exact hpl.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional
      isCompactPolyhedron_P.isCompact
  · have hcross : ∀ z ∈ P0 k q ca β ∩ modelBox k q ca β, ∀ z' ∈ P0 k q ca β ∩ modelBox k q ca β,
        z ∈ cE → z' ∉ cE → φ z ≠ φ z' := by
      intro z _ z' hz' h h' he
      rw [hφc z h, hφn z' h'] at he
      have hz'W : z' ∈ Wset k q ca β := (hPeq ▸ hz' : z' ∈ cE ∪ Wset k q ca β).resolve_left h'
      have hz'H : z' ∈ Hs k q ca β := by rw [← he, ← hΦim]; exact mem_image_of_mem Φ h
      exact h' (Hs_Wset_cupE hz'H hz'W)
    intro z hz z' hz' he
    by_cases h : z ∈ cE <;> by_cases h' : z' ∈ cE
    · rw [hφc z h, hφc z' h'] at he; exact hΦinj h h' he
    · exact absurd he (hcross z hz z' hz' h h')
    · exact absurd he.symm (hcross z' hz' z hz h' h)
    · rwa [hφn z h, hφn z' h'] at he
  · rw [Pstar_eq_union, hPeq, image_union]
    congr 1
    · rw [← hΦim]; exact image_congr fun z hz => hφc z hz
    · rw [image_congr fun z hz => hφW z hz, image_id']

end TopComb.MW.LinearFrame
