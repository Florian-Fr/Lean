module

public import TopComb.Unknot.CubeChart
public import TopComb.Unknot.ExpansionTools

@[expose] public section

/-!
# The shell of the cross-polytope is a product

For `0 < ε < 1` the shell `crossShell q ε = {x | ε ≤ ‖x‖₁ ≤ 1}` between two concentric
cross-polytopes is PL homeomorphic to `crossSphere q × [0,1]`. This is the nested cone collar for
the one cone the collar package needs: the cross-polytope as the cone from `0` on its boundary.

## Main definitions

* `TopComb.crossShell q ε`.
* `TopComb.UKCollar.shellMap ε`, `TopComb.UKCollar.shellInv ε`: the two PL maps, in closed form.
* `TopComb.UKCollar.shellEquiv`: the PL homeomorphism `crossSphere q × [0,1] ≅ crossShell q ε`.

## Main results

* `TopComb.UKCollar.shellMap_zero`, `shellMap_one`: level `0` is the identity of the outer
  sphere, level `1` is `y ↦ ε • y`.
* `TopComb.UKCollar.sign_shellMap`: the map preserves the sign of every coordinate. So it restricts
  to every orthant, every half-space `{x₀ ≥ 0}` and every coordinate hyperplane.
* `TopComb.UKCollar.l1Norm_shellMap`: level `s` is the sphere of radius `ε s + (1 - s)`.

## The formula

The point `(y, s)` is sent to `x`, with `xᵢ = sign yᵢ · (g(Sᵢ₊₁) - g(Sᵢ))`. Here
`Sₖ = |y₀| + ⋯ + |y_{k-1}|` and `g(u) = ε min(u, s) + max(u - s, 0)`. The inverse reads
`s = (1 - ‖x‖₁)/(1 - ε)` and `Sₖ = min(Uₖ/ε, Uₖ + 1 - ‖x‖₁)`, where `Uₖ` are the partial sums
of `|xᵢ|`. On each closed orthant both maps are minima and maxima of affine maps, hence PL. This
is the staircase triangulation of `σ × [0,1]` written in partial sums, as in 2612.02152's
`AdmissiblePrescribable.Decomp.Staircase`. No triangulation is built.

## References

* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology* (1972), Ch. 1
  (pseudo-radial projection, collars of cones).
-/

noncomputable section

open Set Topology TauCeti

namespace TopComb

/-- The **shell** between the cross-polytopes of radii `ε` and `1`. -/
def crossShell (q : ℕ) (ε : ℝ) : Set (Fin q → ℝ) :=
  {x | ε ≤ l1Norm x ∧ l1Norm x ≤ 1}

namespace UKCollar

/-! ### Two PL tools: finite polyhedral covers and maps into `Fin m → G` -/

section Tools

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **PL on the pieces of a finite polyhedral cover.** A map that is PL on the trace of `s` on
each of finitely many convex polyhedra covering `s` is PL on `s`. -/
theorem isPLOn_of_cover {ι : Type*} [Finite ι] {C : ι → Set E}
    (hC : ∀ i, IsConvexPolyhedron (C i)) {s : Set E} (hcov : s ⊆ ⋃ i, C i) {f : E → F}
    (h : ∀ i, TauCeti.IsPLOn f (s ∩ C i)) : TauCeti.IsPLOn f s := by
  classical
  rw [isPLOn_iff]
  intro x hx
  have : Fintype ι := Fintype.ofFinite ι
  have hV : ∀ i, x ∈ C i → ∃ W ∈ 𝓝 x, IsPiecewiseAffineOn f (s ∩ C i ∩ W) := fun i hi => by
    obtain ⟨V, hV, hVf⟩ := isPLOn_iff.1 (h i) x ⟨hx, hi⟩
    obtain ⟨W, hWo, hxW, hWV⟩ := mem_nhdsWithin.1 hV
    exact ⟨W, hWo.mem_nhds hxW, hVf.mono fun y hy => hWV ⟨hy.2, hy.1⟩⟩
  choose! W hW hWf using hV
  set U : Set E := (⋃ i ∈ {i | x ∉ C i}, C i)ᶜ
  have hU : U ∈ 𝓝 x := by
    refine IsOpen.mem_nhds ?_ ?_
    · exact ((Set.toFinite _).isClosed_biUnion fun i _ => (hC i).isClosed).isOpen_compl
    · simp only [U, mem_compl_iff, mem_iUnion, not_exists]
      exact fun i hi hxi => hi hxi
  set W' : Set E := U ∩ ⋂ i ∈ {i | x ∈ C i}, W i
  have hW' : W' ∈ 𝓝 x := Filter.inter_mem hU <| (Filter.biInter_mem (Set.toFinite _)).2 fun i hi => hW i hi
  refine ⟨s ∩ W', inter_mem_nhdsWithin s hW', ?_⟩
  have hpa : ∀ i : {i // x ∈ C i}, IsPiecewiseAffineOn f (s ∩ W' ∩ C i) := fun i =>
    (hWf i i.2).mono fun y hy => ⟨⟨hy.1.1, hy.2⟩, mem_iInter₂.1 hy.1.2.2 i i.2⟩
  choose n D A hD hcovD heq using fun i => isPiecewiseAffineOn_iff.1 (hpa i)
  refine isPiecewiseAffineOn_of_finite (ι := Σ i : {i // x ∈ C i}, Fin (n i))
    (C := fun p => D p.1 p.2 ∩ C p.1) (A := fun p => A p.1 p.2)
    (fun p => (hD p.1 p.2).inter (hC p.1)) ?_ ?_
  · rintro y ⟨hys, hyU, hyW⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hys)
    have hxi : x ∈ C i := by
      by_contra hxi
      exact hyU (mem_biUnion hxi hi)
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hcovD ⟨i, hxi⟩ ⟨⟨hys, hyU, hyW⟩, hi⟩)
    exact mem_iUnion.2 ⟨⟨⟨i, hxi⟩, k⟩, hk, hi⟩
  · rintro ⟨i, k⟩ y ⟨hy, hyD, hyC⟩
    exact heq i k ⟨⟨hy, hyC⟩, hyD⟩

/-- A finite intersection of convex polyhedra is a convex polyhedron. -/
theorem isConvexPolyhedron_iInter {ι : Type*} [Finite ι] {C : ι → Set E}
    (hC : ∀ i, IsConvexPolyhedron (C i)) : IsConvexPolyhedron (⋂ i, C i) := by
  choose m g hg using fun i => isConvexPolyhedron_iff.1 (hC i)
  convert isConvexPolyhedron_setOf_forall (ι := Σ i, Fin (m i)) (fun q => g q.1 q.2) using 1
  ext x
  simp only [mem_iInter, mem_ofPred_eq, Sigma.forall]
  exact forall_congr' fun i => by rw [hg i]; rfl

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ G]

omit [FiniteDimensional ℝ G] in
/-- A map into `Fin m → G` is piecewise affine if its components are. -/
theorem isPiecewiseAffineOn_pi {m : ℕ} {f : E → Fin m → G} {s : Set E}
    (h : ∀ j, IsPiecewiseAffineOn (fun x => f x j) s) : IsPiecewiseAffineOn f s := by
  choose n C A hC hcov heq using fun j => isPiecewiseAffineOn_iff.1 (h j)
  refine isPiecewiseAffineOn_of_finite (ι := (j : Fin m) → Fin (n j))
    (C := fun σ => ⋂ j, C j (σ j))
    (A := fun σ => ⟨AffineMap.pi fun j => (A j (σ j)).toAffineMap,
      (AffineMap.pi fun j => (A j (σ j)).toAffineMap).continuous_of_finiteDimensional⟩)
    (fun σ => isConvexPolyhedron_iInter fun j => hC j (σ j)) ?_ ?_
  · intro x hx
    choose σ hσ using fun j => mem_iUnion.1 (hcov j hx)
    exact mem_iUnion.2 ⟨σ, mem_iInter.2 hσ⟩
  · intro σ x hx
    funext j
    exact heq j (σ j) ⟨hx.1, mem_iInter.1 hx.2 j⟩

omit [FiniteDimensional ℝ G] in
/-- A map into `Fin m → G` is PL if its components are. -/
theorem isPLOn_pi {m : ℕ} {f : E → Fin m → G} {s : Set E}
    (h : ∀ j, TauCeti.IsPLOn (fun x => f x j) s) : TauCeti.IsPLOn f s := by
  rw [isPLOn_iff]
  intro x hx
  choose V hV hVf using fun j => isPLOn_iff.1 (h j) x hx
  refine ⟨⋂ j, V j, (Filter.iInter_mem).2 hV, isPiecewiseAffineOn_pi fun j =>
    (hVf j).mono (iInter_subset _ j)⟩

end Tools

/-! ### Partial sums of absolute values -/

section Cum

variable {q : ℕ}

/-- The partial sum `|x₀| + ⋯ + |x_{k-1}|` (all of `l1Norm x` once `k ≥ q`). -/
def cum (x : Fin q → ℝ) (k : ℕ) : ℝ :=
  ∑ j : Fin q, if (j : ℕ) < k then |x j| else 0

theorem cum_zero (x : Fin q → ℝ) : cum x 0 = 0 := by
  simp [cum]

theorem cum_succ (x : Fin q → ℝ) (k : ℕ) :
    cum x (k + 1) = cum x k + if h : k < q then |x ⟨k, h⟩| else 0 := by
  have hpt : ∀ j : Fin q, (if (j : ℕ) < k + 1 then |x j| else 0) =
      (if (j : ℕ) < k then |x j| else 0) + (if (j : ℕ) = k then |x j| else 0) := by
    intro j
    by_cases h1 : (j : ℕ) < k
    · have h2 : (j : ℕ) ≠ k := by omega
      have h3 : (j : ℕ) < k + 1 := by omega
      simp [h1, h2, h3]
    · by_cases h2 : (j : ℕ) = k
      · simp [h2]
      · have h3 : ¬ (j : ℕ) < k + 1 := by omega
        simp [h1, h2, h3]
  unfold cum
  rw [Finset.sum_congr rfl fun j _ => hpt j, Finset.sum_add_distrib]
  congr 1
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨k, h⟩ : Fin q)]
    · simp
    · intro b _ hb
      have : (b : ℕ) ≠ k := fun h' => hb (Fin.ext h')
      simp [this]
    · simp
  · refine Finset.sum_eq_zero fun j _ => ?_
    have : (j : ℕ) ≠ k := by omega
    simp [this]

theorem cum_succ_fin (x : Fin q → ℝ) (i : Fin q) : cum x (i + 1) = cum x i + |x i| := by
  simp only [cum_succ, i.2, ↓reduceDIte]

theorem cum_nonneg (x : Fin q → ℝ) (k : ℕ) : 0 ≤ cum x k :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> simp

theorem cum_mono (x : Fin q → ℝ) {k l : ℕ} (h : k ≤ l) : cum x k ≤ cum x l :=
  Finset.sum_le_sum fun j _ => by
    split_ifs with h₁ h₂ <;> first | exact le_rfl | exact abs_nonneg _ | omega

theorem cum_q (x : Fin q → ℝ) : cum x q = l1Norm x := by
  unfold cum l1Norm
  exact Finset.sum_congr rfl fun j _ => by simp [j.2]

theorem cum_le_l1Norm (x : Fin q → ℝ) (k : ℕ) : cum x k ≤ l1Norm x := by
  rw [← cum_q]
  unfold cum
  exact Finset.sum_le_sum fun j _ => by
    split_ifs with h₁ h₂ <;> first | exact le_rfl | exact abs_nonneg _ | exact absurd j.2 h₂

/-- **Transfer of partial sums.** If `|zᵢ| = G(Sᵢ₊₁(y)) - G(Sᵢ(y))` for all `i`, and `G 0 = 0`,
then the partial sums of `z` are `G` of those of `y`. -/
theorem cum_eq_comp {y z : Fin q → ℝ} {G : ℝ → ℝ} (hG : G 0 = 0)
    (h : ∀ i : Fin q, |z i| = G (cum y (i + 1)) - G (cum y i)) (k : ℕ) :
    cum z k = G (cum y k) := by
  induction k with
  | zero => rw [cum_zero, cum_zero, hG]
  | succ k ih =>
    rw [cum_succ, ih, cum_succ y k]
    split_ifs with hk
    · rw [h ⟨k, hk⟩]
      simp only [cum_succ, hk, ↓reduceDIte]
      ring
    · simp

end Cum

/-! ### The two reparametrizations -/

section Reparam

/-- `g(u) = ε min(u, s) + max(u - s, 0)`: slope `ε` below `s`, slope `1` above. -/
def gL (ε s u : ℝ) : ℝ := ε * min u s + max (u - s) 0

/-- The inverse of `gL ε s` when `1 - T = s (1 - ε)`: `min(u/ε, u + 1 - T)`. -/
def gI (ε T u : ℝ) : ℝ := min (u / ε) (u + 1 - T)

variable {ε s T u v : ℝ}

theorem gL_zero (hs : 0 ≤ s) : gL ε s 0 = 0 := by
  simp [gL, hs]

theorem gL_mono (hε : 0 ≤ ε) (h : u ≤ v) : gL ε s u ≤ gL ε s v := by
  unfold gL
  gcongr

theorem gL_strictMono (hε : 0 < ε) (hε1 : ε ≤ 1) (h : u < v) : gL ε s u < gL ε s v := by
  unfold gL
  rcases le_total u s with hu | hu <;> rcases le_total v s with hv | hv
  · rw [min_eq_left hu, min_eq_left hv, max_eq_right (show u - s ≤ 0 by linarith),
      max_eq_right (show v - s ≤ 0 by linarith)]
    nlinarith
  · rw [min_eq_left hu, min_eq_right hv, max_eq_right (show u - s ≤ 0 by linarith),
      max_eq_left (show 0 ≤ v - s by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right hε1 (sub_nonneg.2 hu)]
  · linarith
  · rw [min_eq_right hu, min_eq_right hv, max_eq_left (show 0 ≤ u - s by linarith),
      max_eq_left (show 0 ≤ v - s by linarith)]
    linarith

theorem gL_one (hs1 : s ≤ 1) : gL ε s 1 = ε * s + (1 - s) := by
  simp [gL, min_eq_right hs1, max_eq_left (sub_nonneg.2 hs1)]

theorem gL_level_zero (hu : 0 ≤ u) : gL ε 0 u = u := by
  simp [gL, min_eq_right hu, max_eq_left hu]

theorem gL_level_one (hu : u ≤ 1) : gL ε 1 u = ε * u := by
  simp [gL, min_eq_left hu, max_eq_right (sub_nonpos.2 hu)]

theorem gI_zero (hT : T ≤ 1) : gI ε T 0 = 0 := by
  simp [gI, min_eq_left (sub_nonneg.2 hT)]

theorem gI_mono (hε : 0 < ε) (h : u ≤ v) : gI ε T u ≤ gI ε T v :=
  min_le_min (by gcongr) (by linarith)

theorem gI_strictMono (hε : 0 < ε) (h : u < v) : gI ε T u < gI ε T v :=
  lt_min (min_lt_of_left_lt ((div_lt_div_iff_of_pos_right hε).2 h))
    (min_lt_of_right_lt (by linarith))

theorem gI_gL (hε0 : 0 < ε) (hε1 : ε < 1) :
    gI ε (ε * s + (1 - s)) (gL ε s u) = u := by
  unfold gI gL
  rcases le_total u s with h | h
  · rw [min_eq_left h, max_eq_right (show u - s ≤ 0 by linarith), add_zero,
      mul_div_cancel_left₀ _ hε0.ne']
    exact min_eq_left (show u ≤ ε * u + 1 - (ε * s + (1 - s)) by nlinarith)
  · rw [min_eq_right h, max_eq_left (show (0 : ℝ) ≤ u - s by linarith),
      min_eq_right (show ε * s + (u - s) + 1 - (ε * s + (1 - s)) ≤ (ε * s + (u - s)) / ε by
        rw [le_div_iff₀ hε0]; nlinarith)]
    ring

theorem gL_gI (hε0 : 0 < ε) (hε1 : ε < 1) :
    gL ε ((1 - T) / (1 - ε)) (gI ε T u) = u := by
  have h1ε : 0 < 1 - ε := by linarith
  set s := (1 - T) / (1 - ε) with hsdef
  have hT : 1 - T = s * (1 - ε) := by rw [hsdef]; field_simp
  unfold gL gI
  rcases le_total u (ε * s) with h | h
  · have hle : u / ε ≤ u + 1 - T := by
      rw [div_le_iff₀ hε0]; nlinarith
    rw [min_eq_left hle]
    have hus : u / ε ≤ s := by rw [div_le_iff₀ hε0]; linarith
    rw [min_eq_left hus, max_eq_right (show u / ε - s ≤ 0 by linarith), mul_div_cancel₀ _ hε0.ne']
    ring
  · have hle : u + 1 - T ≤ u / ε := by
      rw [le_div_iff₀ hε0]; nlinarith
    rw [min_eq_right hle]
    have hus : s ≤ u + 1 - T := by nlinarith
    rw [min_eq_right hus, max_eq_left (show (0 : ℝ) ≤ u + 1 - T - s by linarith)]
    linarith

end Reparam

/-! ### The maps -/

variable {q : ℕ} {ε : ℝ}

/-- The forward map `(y, s) ↦ x`. -/
def shellMap (ε : ℝ) (p : (Fin q → ℝ) × ℝ) : Fin q → ℝ := fun i =>
  (SignType.sign (p.1 i) : ℝ) * (gL ε p.2 (cum p.1 (i + 1)) - gL ε p.2 (cum p.1 i))

/-- The inverse map `x ↦ (y, s)`. -/
def shellInv (ε : ℝ) (x : Fin q → ℝ) : (Fin q → ℝ) × ℝ :=
  (fun i => (SignType.sign (x i) : ℝ) *
      (gI ε (l1Norm x) (cum x (i + 1)) - gI ε (l1Norm x) (cum x i)),
    (1 - l1Norm x) / (1 - ε))

/-- `sign a * |a| = a`. -/
theorem sign_mul_abs' (a : ℝ) : (SignType.sign a : ℝ) * |a| = a := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · simp [h, abs_of_neg h]
  · simp
  · simp [h, abs_of_pos h]

/-- `|sign a * d| = d` for `d ≥ 0`, provided `d = 0` when `a = 0`. -/
theorem abs_sign_mul {a d : ℝ} (hd : 0 ≤ d) (h0 : a = 0 → d = 0) :
    |(SignType.sign a : ℝ) * d| = d := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · simp [h, abs_of_nonneg hd]
  · simp [h0 rfl]
  · simp [h, abs_of_nonneg hd]

theorem abs_shellMap (hε : 0 ≤ ε) {p : (Fin q → ℝ) × ℝ} (i : Fin q) :
    |shellMap ε p i| = gL ε p.2 (cum p.1 (i + 1)) - gL ε p.2 (cum p.1 i) := by
  refine abs_sign_mul (sub_nonneg.2 (gL_mono hε (cum_mono _ (Nat.le_succ _)))) fun h => ?_
  rw [cum_succ_fin, h, abs_zero, add_zero, sub_self]

theorem cum_shellMap (hε : 0 ≤ ε) {p : (Fin q → ℝ) × ℝ} (hs : 0 ≤ p.2) (k : ℕ) :
    cum (shellMap ε p) k = gL ε p.2 (cum p.1 k) :=
  cum_eq_comp (gL_zero hs) (fun i => abs_shellMap hε i) k

theorem l1Norm_shellMap (hε : 0 ≤ ε) {y : Fin q → ℝ} (hy : y ∈ crossSphere q) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : l1Norm (shellMap ε (y, s)) = ε * s + (1 - s) := by
  rw [← cum_q, cum_shellMap hε hs.1, cum_q, mem_crossSphere.1 hy, gL_one hs.2]

theorem shellMap_mem (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {p : (Fin q → ℝ) × ℝ}
    (hp : p ∈ crossSphere q ×ˢ Icc (0 : ℝ) 1) : shellMap ε p ∈ crossShell q ε := by
  obtain ⟨y, s⟩ := p
  obtain ⟨hy, hs⟩ := hp
  rw [crossShell, mem_ofPred_eq, l1Norm_shellMap hε0 hy hs]
  constructor <;> nlinarith [hs.1, hs.2]

theorem abs_shellInv (hε : 0 < ε) {x : Fin q → ℝ} (i : Fin q) :
    |(shellInv ε x).1 i| = gI ε (l1Norm x) (cum x (i + 1)) - gI ε (l1Norm x) (cum x i) := by
  refine abs_sign_mul (sub_nonneg.2 (gI_mono hε (cum_mono _ (Nat.le_succ _)))) fun h => ?_
  rw [cum_succ_fin, h, abs_zero, add_zero, sub_self]

theorem cum_shellInv (hε : 0 < ε) {x : Fin q → ℝ} (hx : l1Norm x ≤ 1) (k : ℕ) :
    cum (shellInv ε x).1 k = gI ε (l1Norm x) (cum x k) :=
  cum_eq_comp (gI_zero hx) (fun i => abs_shellInv hε i) k

theorem shellInv_mem (hε0 : 0 < ε) (hε1 : ε < 1) {x : Fin q → ℝ} (hx : x ∈ crossShell q ε) :
    shellInv ε x ∈ crossSphere q ×ˢ Icc (0 : ℝ) 1 := by
  obtain ⟨hx1, hx2⟩ := hx
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_crossSphere, ← cum_q, cum_shellInv hε0 hx2, cum_q, gI]
    refine min_eq_right ?_ |>.trans (by ring)
    rw [le_div_iff₀ hε0]; nlinarith
  · exact div_nonneg (by linarith) (by linarith)
  · show (1 - l1Norm x) / (1 - ε) ≤ 1
    rw [div_le_one (by linarith)]; linarith

/-- `sign (sign a * d) = sign a` for `d > 0`. -/
theorem sign_sign_mul {a d : ℝ} (hd : 0 < d) :
    SignType.sign ((SignType.sign a : ℝ) * d) = SignType.sign a := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · rw [sign_neg h, sign_neg (by simp; linarith)]
  · simp
  · rw [sign_pos h, sign_pos (by simpa using hd)]

/-- Strict positivity transfers: `yᵢ ≠ 0` gives a positive increment. -/
theorem shellMap_sign (hε : 0 < ε) (hε1 : ε ≤ 1) {p : (Fin q → ℝ) × ℝ} (i : Fin q) :
    SignType.sign (shellMap ε p i) = SignType.sign (p.1 i) := by
  unfold shellMap
  rcases eq_or_ne (p.1 i) 0 with h | h
  · simp [h]
  · refine sign_sign_mul (sub_pos.2 (gL_strictMono hε hε1 ?_))
    rw [cum_succ_fin]
    exact lt_add_of_pos_right _ (abs_pos.2 h)

theorem shellInv_shellMap (hε0 : 0 < ε) (hε1 : ε < 1) {p : (Fin q → ℝ) × ℝ}
    (hp : p ∈ crossSphere q ×ˢ Icc (0 : ℝ) 1) : shellInv ε (shellMap ε p) = p := by
  obtain ⟨y, s⟩ := p
  obtain ⟨hy, hs⟩ := hp
  have hT := l1Norm_shellMap hε0.le hy hs
  have h1ε : (1 : ℝ) - ε ≠ 0 := by linarith
  ext i
  · simp only [shellInv]
    rw [hT, cum_shellMap hε0.le hs.1, cum_shellMap hε0.le hs.1,
      gI_gL hε0 hε1, gI_gL hε0 hε1, cum_succ_fin,
      add_sub_cancel_left]
    have := shellMap_sign hε0 hε1.le (p := (y, s)) i
    simp only at this
    rw [show (SignType.sign (shellMap ε (y, s) i) : ℝ) = SignType.sign (y i) by rw [this]]
    exact sign_mul_abs' _
  · simp only [shellInv]
    rw [hT]
    field_simp
    ring

theorem shellMap_shellInv (hε0 : 0 < ε) (hε1 : ε < 1) {x : Fin q → ℝ}
    (hx : x ∈ crossShell q ε) : shellMap ε (shellInv ε x) = x := by
  obtain ⟨hx1, hx2⟩ := hx
  funext i
  have hsign : SignType.sign ((shellInv ε x).1 i) = SignType.sign (x i) := by
    simp only [shellInv]
    rcases eq_or_ne (x i) 0 with h | h
    · simp [h]
    · refine sign_sign_mul (sub_pos.2 (gI_strictMono hε0 ?_))
      rw [cum_succ_fin]
      exact lt_add_of_pos_right _ (abs_pos.2 h)
  unfold shellMap
  rw [cum_shellInv hε0 hx2, cum_shellInv hε0 hx2, hsign]
  simp only [shellInv]
  rw [gL_gI hε0 hε1, gL_gI hε0 hε1, cum_succ_fin,
    add_sub_cancel_left, sign_mul_abs']

theorem shellMap_zero {y : Fin q → ℝ} : shellMap ε (y, 0) = y := by
  funext i
  simp only [shellMap]
  rw [gL_level_zero (cum_nonneg _ _), gL_level_zero (cum_nonneg _ _), cum_succ_fin,
    add_sub_cancel_left, sign_mul_abs']

theorem shellMap_one {y : Fin q → ℝ} (hy : y ∈ crossSphere q) : shellMap ε (y, 1) = ε • y := by
  have hle : ∀ k, cum y k ≤ 1 := fun k => (cum_le_l1Norm y k).trans (mem_crossSphere.1 hy).le
  funext i
  simp only [shellMap, Pi.smul_apply, smul_eq_mul]
  rw [gL_level_one (hle _), gL_level_one (hle _), cum_succ_fin, ← mul_sub, add_sub_cancel_left,
    mul_left_comm, sign_mul_abs']

/-! ### PL -/

/-- The sign vectors `σ ∈ {±1}^q`, as `Bool`s. -/
def sgnB (b : Bool) : ℝ := if b then 1 else -1

theorem abs_sgnB (b : Bool) : |sgnB b| = 1 := by
  cases b <;> simp [sgnB]

/-- The closed orthant of the sign vector `σ`, in the first factor of `(Fin q → ℝ) × ℝ`. -/
def orthant (σ : Fin q → Bool) : Set ((Fin q → ℝ) × ℝ) :=
  {p | ∀ j, 0 ≤ sgnB (σ j) * p.1 j}

theorem isConvexPolyhedron_orthant (σ : Fin q → Bool) : IsConvexPolyhedron (orthant σ) := by
  convert isConvexPolyhedron_setOf_forall (E := (Fin q → ℝ) × ℝ)
    (fun j : Fin q => ((-sgnB (σ j)) • ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin q => ℝ) j).comp (ContinuousLinearMap.fst ℝ (Fin q → ℝ) ℝ))).toContinuousAffineMap)
    using 1
  ext p
  simp only [orthant, mem_ofPred_eq]
  exact forall_congr' fun j => by simp [neg_mul]

theorem iUnion_orthant : (⋃ σ : Fin q → Bool, orthant σ) = univ := by
  refine eq_univ_of_forall fun p => mem_iUnion.2 ⟨fun j => decide (0 ≤ p.1 j), fun j => ?_⟩
  by_cases h : 0 ≤ p.1 j
  · rw [show sgnB (decide (0 ≤ p.1 j)) = 1 by simp [sgnB, h], one_mul]
    exact h
  · rw [show sgnB (decide (0 ≤ p.1 j)) = -1 by simp [sgnB, h]]
    linarith [not_le.1 h]

/-- On an orthant, `|y j| = σⱼ yⱼ`. -/
theorem abs_eq_of_orthant {σ : Fin q → Bool} {p : (Fin q → ℝ) × ℝ} (hp : p ∈ orthant σ)
    (j : Fin q) : |p.1 j| = sgnB (σ j) * p.1 j := by
  have h := hp j
  cases hσ : σ j <;> simp only [sgnB, hσ, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · rw [abs_of_nonpos (by linarith)]; ring
  · rw [abs_of_nonneg (by linarith)]; ring

/-- On an orthant, `sign yᵢ · d = σᵢ d` when `d = 0` at `yᵢ = 0`. -/
theorem sign_mul_of_orthant {σ : Fin q → Bool} {p : (Fin q → ℝ) × ℝ} (hp : p ∈ orthant σ)
    (j : Fin q) {d : ℝ} (hd : p.1 j = 0 → d = 0) :
    (SignType.sign (p.1 j) : ℝ) * d = sgnB (σ j) * d := by
  rcases eq_or_ne (p.1 j) 0 with h | h
  · simp [hd h]
  · have h' := hp j
    cases hσ : σ j <;> simp only [sgnB, hσ] at h' ⊢
    · have : p.1 j < 0 := lt_of_le_of_ne (by simpa using h') h
      simp [this]
    · have : 0 < p.1 j := lt_of_le_of_ne (by simpa using h') (Ne.symm h)
      simp [this]

/-- The orthant form of the partial sums: linear in `y`. -/
def cumL (σ : Fin q → Bool) (k : ℕ) (p : (Fin q → ℝ) × ℝ) : ℝ :=
  ∑ j : Fin q, if (j : ℕ) < k then sgnB (σ j) * p.1 j else 0

/-- Finite sums of PL functions are PL. -/
theorem isPLOn_finsetSum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (t : Finset ι)
    {f : ι → E → ℝ} {s : Set E} (hf : ∀ j ∈ t, TauCeti.IsPLOn (f j) s) :
    TauCeti.IsPLOn (fun x => ∑ j ∈ t, f j x) s := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact (isPLOn_continuousAffineMap (ContinuousAffineMap.const ℝ E (0 : ℝ)) s).congr
      fun _ _ => by simp
  | insert a t ha ih =>
    refine (isPLOn_add (hf a (Finset.mem_insert_self a t))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))).congr fun x _ => ?_
    simp [Finset.sum_insert ha]

theorem isPLOn_cumL (σ : Fin q → Bool) (k : ℕ) (s : Set ((Fin q → ℝ) × ℝ)) :
    TauCeti.IsPLOn (cumL σ k) s :=
  isPLOn_finsetSum _ fun j _ => by
    split_ifs
    · exact isPLOn_continuousAffineMap ((sgnB (σ j)) • ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin q => ℝ) j).comp
          (ContinuousLinearMap.fst ℝ (Fin q → ℝ) ℝ))).toContinuousAffineMap s
    · exact isPLOn_continuousAffineMap (ContinuousAffineMap.const ℝ _ (0 : ℝ)) s

theorem cum_eq_cumL {σ : Fin q → Bool} {p : (Fin q → ℝ) × ℝ} (hp : p ∈ orthant σ) (k : ℕ) :
    cum p.1 k = cumL σ k p := by
  simp only [cum, cumL]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · exact abs_eq_of_orthant hp j
  · rfl

theorem isPLOn_const' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ)
    (s : Set E) : TauCeti.IsPLOn (fun _ : E => c) s :=
  isPLOn_continuousAffineMap (ContinuousAffineMap.const ℝ E c) s

theorem isPLOn_gL_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : E → ℝ}
    {s : Set E} (ha : TauCeti.IsPLOn a s) (hb : TauCeti.IsPLOn b s) :
    TauCeti.IsPLOn (fun x => gL ε (a x) (b x)) s := by
  unfold gL
  exact isPLOn_add (isPLOn_const_mul (isPLOn_min hb ha) ε)
    (isPLOn_max (isPLOn_add hb (isPLOn_neg ha)) (isPLOn_const' 0 s))

/-- **The forward map is PL** (everywhere). -/
theorem isPLOn_shellMap : TauCeti.IsPLOn (shellMap (q := q) ε) univ := by
  refine isPLOn_pi fun i => isPLOn_of_cover isConvexPolyhedron_orthant
    (iUnion_orthant.symm ▸ subset_univ _) fun σ => ?_
  have hsnd : TauCeti.IsPLOn (fun p : (Fin q → ℝ) × ℝ => p.2) (univ ∩ orthant σ) :=
    isPLOn_continuousAffineMap (ContinuousLinearMap.snd ℝ (Fin q → ℝ) ℝ).toContinuousAffineMap _
  have hc : ∀ k, TauCeti.IsPLOn (fun p : (Fin q → ℝ) × ℝ => cumL σ k p) (univ ∩ orthant σ) := fun k =>
    isPLOn_cumL σ k _
  refine (isPLOn_const_mul (isPLOn_add (isPLOn_gL_comp (ε := ε) hsnd (hc ((i : ℕ) + 1)))
    (isPLOn_neg (isPLOn_gL_comp (ε := ε) hsnd (hc i)))) (sgnB (σ i))).congr fun p hp => ?_
  simp only [shellMap]
  rw [sign_mul_of_orthant hp.2 i fun h => by rw [cum_succ_fin, h, abs_zero, add_zero, sub_self],
    cum_eq_cumL hp.2, cum_eq_cumL hp.2, sub_eq_add_neg]

/-- The `x`-orthants, in `Fin q → ℝ`. -/
def orthantX (σ : Fin q → Bool) : Set (Fin q → ℝ) := {x | ∀ j, 0 ≤ sgnB (σ j) * x j}

/-- **The inverse map is PL** (everywhere). -/
theorem isPLOn_shellInv : TauCeti.IsPLOn (shellInv (q := q) ε) univ := by
  have hl1 : TauCeti.IsPLOn (l1Norm : (Fin q → ℝ) → ℝ) univ := isPLOn_l1Norm univ
  refine TauCeti.IsPLOn.prodMk ?_ ?_
  · refine isPLOn_pi fun i => ?_
    -- reduce to the orthant cover pulled back along `x ↦ (x, 0)`
    have hcov := isPLOn_of_cover (E := Fin q → ℝ) (s := univ) (C := orthantX (q := q))
      (f := fun x => (shellInv ε x).1 i) (fun σ => by
        have := (isConvexPolyhedron_orthant σ).preimage
          ((ContinuousLinearMap.inl ℝ (Fin q → ℝ) ℝ).toContinuousAffineMap)
        convert this using 1
        ext x
        simp [orthantX, orthant]) (fun x _ => by
          have := iUnion_orthant (q := q) ▸ mem_univ (x, (0 : ℝ))
          obtain ⟨σ, hσ⟩ := mem_iUnion.1 this
          exact mem_iUnion.2 ⟨σ, hσ⟩)
    refine hcov fun σ => ?_
    have hc : ∀ k, TauCeti.IsPLOn (fun x : Fin q → ℝ => cumL σ k (x, 0)) (univ ∩ orthantX σ) :=
      fun k => (isPLOn_cumL σ k univ).comp (isPLOn_continuousAffineMap
        (ContinuousLinearMap.inl ℝ (Fin q → ℝ) ℝ).toContinuousAffineMap _) fun _ _ => mem_univ _
    have hgI : ∀ k, TauCeti.IsPLOn (fun x : Fin q → ℝ => gI ε (l1Norm x) (cumL σ k (x, 0)))
        (univ ∩ orthantX σ) := fun k => by
      unfold gI
      refine isPLOn_min ?_ ?_
      · simpa [div_eq_inv_mul] using isPLOn_const_mul (hc k) ε⁻¹
      · exact isPLOn_add (isPLOn_add (hc k) (isPLOn_const' 1 _)) (isPLOn_neg (hl1.mono
          (subset_univ _))) |>.congr fun x _ => by ring
    refine (isPLOn_const_mul (isPLOn_add (hgI ((i : ℕ) + 1)) (isPLOn_neg (hgI i)))
      (sgnB (σ i))).congr
      fun x hx => ?_
    have hx' : (x, (0 : ℝ)) ∈ orthant σ := hx.2
    simp only [shellInv]
    rw [sign_mul_of_orthant hx' i fun h => by
      simp only at h; rw [cum_succ_fin, h, abs_zero, add_zero, sub_self],
      cum_eq_cumL hx', cum_eq_cumL hx', sub_eq_add_neg]
  · refine (isPLOn_const_mul (isPLOn_add (isPLOn_const' 1 _) (isPLOn_neg hl1)) (1 - ε)⁻¹).congr
      fun x _ => ?_
    show (1 - l1Norm x) / (1 - ε) = _
    rw [div_eq_inv_mul, sub_eq_add_neg, sub_eq_add_neg]

/-- **The shell is a product**: `crossSphere q × [0,1] ≅ crossShell q ε`. -/
def shellEquiv (hε0 : 0 < ε) (hε1 : ε < 1) :
    PLEquiv (crossSphere q ×ˢ Icc (0 : ℝ) 1) (crossShell q ε) :=
  PLEquiv.ofInverse (shellMap ε) (shellInv ε) (isPLOn_shellMap.mono (subset_univ _))
    (isPLOn_shellInv.mono (subset_univ _)) (fun _ hp => shellMap_mem hε0.le hε1.le hp)
    (fun _ hx => shellInv_mem hε0 hε1 hx) (fun _ hp => shellInv_shellMap hε0 hε1 hp)
    (fun _ hx => shellMap_shellInv hε0 hε1 hx)

theorem shellEquiv_apply (hε0 : 0 < ε) (hε1 : ε < 1) (p : crossSphere q ×ˢ Icc (0 : ℝ) 1) :
    ((shellEquiv hε0 hε1).toHomeomorph p : Fin q → ℝ) = shellMap ε p := rfl

theorem shellEquiv_symm_apply (hε0 : 0 < ε) (hε1 : ε < 1) (x : crossShell q ε) :
    (((shellEquiv hε0 hε1).toHomeomorph.symm x) : (Fin q → ℝ) × ℝ) = shellInv ε x := rfl

end UKCollar

end TopComb
