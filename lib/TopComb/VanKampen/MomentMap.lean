module

public import TopComb.VanKampen.ModTwo
public import TopComb.HW.ReapproxGP
public import TopComb.ColoredTverberg.GeneralPosition
public import TopComb.Convex.MomentRadon

@[expose] public section

/-!
# The moment curve map is in general position

Let `momentMap N d : Δ_N → ℝ^d` be the affine map that sends the vertex `v` to the point
`(v, v², …, v^d)` of the moment curve.

* `card_le_of_momentMap_eq`: the images of two points with disjoint supports are different if the
  supports have at most `d + 1` vertices together;
* `Interlaced σ τ`: neighbors in `σ ∪ τ` lie in different sets of the pair;
* `ncard_interPts_momentMap`: the images of two disjoint faces with `d + 2` vertices together have
  one point in common if the faces are interlaced, and none otherwise;
* `isGP_momentMap`: `momentMap N d` is in general position for `Π_2^{(d₁,d₂)}(K)`, for every complex
  `K` and all `d₁`, `d₂`;
* `intersectionNumber_momentMap`: so for a set `Z` of pairs of disjoint `n`-faces the number
  `intersectionNumber Z (momentMap N (2 * n))` is the number of interlaced unordered pairs in `Z`.

The proofs use that a nontrivial affine dependence of points of the moment curve in `ℝ^d` involves
at least `d + 2` points, and that its coefficients alternate in sign if there are exactly `d + 2`
(`Convex/MomentCurve.lean`).
-/

noncomputable section

open Finset Polynomial

namespace TopComb.VanKampen

variable {N d n : ℕ}

/-- The affine map `Δ_N → ℝ^d` that sends the vertex `v` to the point `(v, v², …, v^d)`. -/
def momentMap (N d : ℕ) : (Fin (N + 1) → ℝ) → Fin d → ℝ :=
  affMap fun v => MomentCurve.point d (v : ℝ)

/-- An affine dependence of the points `(v, v², …, v^d)`. -/
def IsMomentDep (d : ℕ) (l : Fin (N + 1) → ℝ) : Prop :=
  ∑ v, l v = 0 ∧ momentMap N d l = 0

theorem momentMap_sub (x y : Fin (N + 1) → ℝ) :
    momentMap N d (x - y) = momentMap N d x - momentMap N d y :=
  map_sub (affMapLinear _) x y

theorem momentMap_smul (a : ℝ) (x : Fin (N + 1) → ℝ) :
    momentMap N d (a • x) = a • momentMap N d x :=
  map_smul (affMapLinear _) a x

theorem IsMomentDep.smul {l : Fin (N + 1) → ℝ} (h : IsMomentDep d l) (a : ℝ) :
    IsMomentDep d (a • l) := by
  refine ⟨?_, by rw [momentMap_smul, h.2, smul_zero]⟩
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, h.1, mul_zero]

theorem IsMomentDep.sub {l l' : Fin (N + 1) → ℝ} (h : IsMomentDep d l) (h' : IsMomentDep d l') :
    IsMomentDep d (l - l') := by
  refine ⟨?_, by rw [momentMap_sub, h.2, h'.2, sub_zero]⟩
  simp only [Pi.sub_apply, sum_sub_distrib, h.1, h'.1, sub_zero]

/-! ### Dependences and polynomials -/

theorem cast_injective : Function.Injective fun v : Fin (N + 1) => (v : ℝ) := fun _ _ h =>
  Fin.ext (Nat.cast_injective (R := ℝ) h)

/-- The coefficients of a dependence as a function of the parameter. -/
def coeffFn (l : Fin (N + 1) → ℝ) : ℝ → ℝ := Function.extend (fun v : Fin (N + 1) => (v : ℝ)) l 0

theorem coeffFn_cast (l : Fin (N + 1) → ℝ) (v : Fin (N + 1)) : coeffFn l (v : ℝ) = l v :=
  cast_injective.extend_apply l 0 v

/-- The parameters of the vertices with nonzero coefficients. -/
def params (l : Fin (N + 1) → ℝ) : Finset ℝ :=
  (supp l).map ⟨fun v : Fin (N + 1) => (v : ℝ), cast_injective⟩

theorem mem_params {l : Fin (N + 1) → ℝ} {v : Fin (N + 1)} : (v : ℝ) ∈ params l ↔ l v ≠ 0 := by
  rw [← mem_supp]
  exact mem_map' ⟨fun v : Fin (N + 1) => (v : ℝ), cast_injective⟩

theorem IsMomentDep.sum_eval {l : Fin (N + 1) → ℝ} (h : IsMomentDep d l) (q : ℝ[X])
    (hq : q.natDegree ≤ d) : ∑ s ∈ params l, coeffFn l s * q.eval s = 0 := by
  have hs : ∀ v, v ∉ supp l → l v = 0 := fun v hv => notMem_supp.1 hv
  refine MomentCurve.sum_mul_eval_eq_zero ?_ ?_ hq
  · rw [params, sum_map]
    simp only [Function.Embedding.coeFn_mk, coeffFn_cast]
    rw [← h.1]
    exact sum_subset (subset_univ _) fun v _ hv => hs v hv
  · rw [params, sum_map]
    simp only [Function.Embedding.coeFn_mk, coeffFn_cast]
    rw [← h.2]
    exact sum_subset (subset_univ _) fun v _ hv => by rw [hs v hv, zero_smul]

/-- A nontrivial dependence involves at least `d + 2` points. -/
theorem IsMomentDep.card_le {l : Fin (N + 1) → ℝ} (h : IsMomentDep d l) {a : Fin (N + 1)}
    (ha : l a ≠ 0) : d + 2 ≤ #(supp l) := by
  have h' := MomentCurve.card_le_of_sum_eq_zero h.sum_eval (mem_params.2 ha)
    (by rwa [coeffFn_cast])
  rwa [params, card_map] at h'

/-- In a dependence of exactly `d + 2` points the coefficients of neighbors have opposite signs. -/
theorem IsMomentDep.mul_neg {l : Fin (N + 1) → ℝ} (h : IsMomentDep d l) (hc : #(supp l) = d + 2)
    {u v : Fin (N + 1)} (hu : l u ≠ 0) (hv : l v ≠ 0) (huv : u < v)
    (hb : ∀ w, l w ≠ 0 → ¬ (u < w ∧ w < v)) : l u * l v < 0 := by
  have h' := MomentCurve.mul_neg_of_consecutive h.sum_eval (by rw [params, card_map, hc])
    (fun s hs => by
      obtain ⟨w, hw, rfl⟩ := mem_map.1 hs
      change coeffFn l (w : ℝ) ≠ 0
      rw [coeffFn_cast]
      exact mem_supp.1 hw)
    (mem_params.2 hu) (mem_params.2 hv) (Nat.cast_lt.2 huv) (fun s hs hlt => by
      obtain ⟨w, hw, rfl⟩ := mem_map.1 hs
      exact hb w (mem_supp.1 hw) ⟨Nat.cast_lt.1 hlt.1, Nat.cast_lt.1 hlt.2⟩)
  rwa [coeffFn_cast, coeffFn_cast] at h'

/-- Any `d + 2` of the points have a dependence with exactly these points. -/
theorem exists_isMomentDep {S : Finset (Fin (N + 1))} (hS : #S = d + 2) :
    ∃ l : Fin (N + 1) → ℝ, IsMomentDep d l ∧ supp l = S := by
  classical
  have hni : ¬ AffineIndependent ℝ fun v : S => MomentCurve.point d (v.1 : ℝ) := fun hi => by
    have h1 := hi.card_le_finrank_succ
    have h2 := Submodule.finrank_le
      (vectorSpan ℝ (Set.range fun v : S => MomentCurve.point d (v.1 : ℝ)))
    simp only [Fintype.card_coe, Module.finrank_fin_fun] at h1 h2
    omega
  rw [affineIndependent_iff] at hni
  push Not at hni
  obtain ⟨s, w, hw0, hw, a, has, ha⟩ := hni
  let l : Fin (N + 1) → ℝ := fun v => if h : v ∈ S then (if ⟨v, h⟩ ∈ s then w ⟨v, h⟩ else 0) else 0
  have hsub : supp l ⊆ S := fun v hv => by
    by_contra h
    exact mem_supp.1 hv (dite_eq_right h)
  have hl : ∀ v : S, l v.1 = if v ∈ s then w v else 0 := fun v => dite_eq_left v.2
  have hdep : IsMomentDep d l := by
    constructor
    · rw [← hw0, ← sum_subset (subset_univ S) fun v _ hv => show l v = 0 from dite_eq_right hv,
        ← sum_coe_sort S]
      simp only [hl]
      rw [← sum_filter]
      exact sum_congr (by ext; simp) fun _ _ => rfl
    · change ∑ v, l v • MomentCurve.point d (v : ℝ) = 0
      rw [← hw, ← sum_subset (subset_univ S) fun v _ hv => by
          rw [show l v = 0 from dite_eq_right hv, zero_smul], ← sum_coe_sort S]
      simp only [hl, ite_smul, zero_smul]
      rw [← sum_filter]
      exact sum_congr (by ext; simp) fun _ _ => rfl
  have hla : l a.1 ≠ 0 := by
    rw [hl, ite_eq_left has]
    exact ha
  exact ⟨l, hdep, eq_of_subset_of_card_le hsub (by rw [hS]; exact hdep.card_le hla)⟩

/-! ### Intersections of the images of disjoint faces -/

/-- The difference of two points with the same image is a dependence. -/
theorem isMomentDep_sub {x y : Fin (N + 1) → ℝ} (hx : x ∈ Simplex N) (hy : y ∈ Simplex N)
    (h : momentMap N d x = momentMap N d y) : IsMomentDep d (x - y) := by
  refine ⟨?_, by rw [momentMap_sub, h, sub_self]⟩
  simp only [Pi.sub_apply, sum_sub_distrib, hx.2, hy.2, sub_self]

theorem apply_eq_zero_of_mem_face {σ : Finset (Fin (N + 1))} {x : Fin (N + 1) → ℝ}
    (hx : x ∈ face σ) {v : Fin (N + 1)} (hv : v ∉ σ) : x v = 0 :=
  notMem_supp.1 fun h => hv (hx.2 h)

theorem supp_sub {x y : Fin (N + 1) → ℝ} (hd : Disjoint (supp x) (supp y)) :
    supp (x - y) = supp x ∪ supp y := by
  ext v
  simp only [mem_union, mem_supp, Pi.sub_apply]
  by_cases hx : x v = 0
  · simp [hx]
  · have hy : y v = 0 := notMem_supp.1 (disjoint_left.1 hd (mem_supp.2 hx))
    simp [hx, hy]

/-- Two points with disjoint supports and the same image have at least `d + 2` vertices in their
supports. -/
theorem card_le_of_momentMap_eq {x y : Fin (N + 1) → ℝ} (hx : x ∈ Simplex N) (hy : y ∈ Simplex N)
    (hd : Disjoint (supp x) (supp y)) (h : momentMap N d x = momentMap N d y) :
    d + 2 ≤ #(supp x) + #(supp y) := by
  obtain ⟨a, ha⟩ := supp_nonempty_of_mem_Simplex hx
  have ha' : (x - y) a ≠ 0 := mem_supp.1 (supp_sub hd ▸ mem_union_left _ ha)
  have h' := (isMomentDep_sub hx hy h).card_le ha'
  rwa [supp_sub hd, card_union_of_disjoint hd] at h'

/-- **Interlaced sets**: of two neighbors in `σ ∪ τ` exactly one lies in `σ`. -/
def Interlaced (σ τ : Finset (Fin (N + 1))) : Prop :=
  ∀ u ∈ σ ∪ τ, ∀ v ∈ σ ∪ τ, u < v → (∀ w ∈ σ ∪ τ, ¬ (u < w ∧ w < v)) → (u ∈ σ ↔ v ∉ σ)

section Pair

variable {σ τ : Finset (Fin (N + 1))}

theorem supp_eq_of_momentMap_eq (hd : Disjoint σ τ) (hc : #σ + #τ = d + 2)
    {x y : Fin (N + 1) → ℝ} (hx : x ∈ face σ) (hy : y ∈ face τ)
    (h : momentMap N d x = momentMap N d y) : supp x = σ ∧ supp y = τ := by
  have h1 := card_le_of_momentMap_eq hx.1 hy.1 (disjoint_of_subset_left hx.2
    (disjoint_of_subset_right hy.2 hd)) h
  have h2 := card_le_card hx.2
  have h3 := card_le_card hy.2
  exact ⟨eq_of_subset_of_card_le hx.2 (by omega), eq_of_subset_of_card_le hy.2 (by omega)⟩

theorem interlaced_of_momentMap_eq (hd : Disjoint σ τ) (hc : #σ + #τ = d + 2)
    {x y : Fin (N + 1) → ℝ} (hx : x ∈ face σ) (hy : y ∈ face τ)
    (h : momentMap N d x = momentMap N d y) : Interlaced σ τ := by
  obtain ⟨hsx, hsy⟩ := supp_eq_of_momentMap_eq hd hc hx hy h
  have hs : supp (x - y) = σ ∪ τ := by rw [supp_sub (by rwa [hsx, hsy]), hsx, hsy]
  have hdep := isMomentDep_sub hx.1 hy.1 h
  have hσ : ∀ v ∈ σ, 0 ≤ (x - y) v := fun v hv => by
    rw [Pi.sub_apply, apply_eq_zero_of_mem_face hy (disjoint_left.1 hd hv), sub_zero]
    exact hx.1.1 v
  have hτ : ∀ v ∈ σ ∪ τ, v ∉ σ → (x - y) v ≤ 0 := fun v _ hv => by
    rw [Pi.sub_apply, apply_eq_zero_of_mem_face hx hv, zero_sub, neg_nonpos]
    exact hy.1.1 v
  intro u hu v hv huv hb
  have hneg := hdep.mul_neg (by rw [hs, card_union_of_disjoint hd, hc])
    (mem_supp.1 (hs ▸ hu)) (mem_supp.1 (hs ▸ hv)) huv fun w hw => hb w (hs ▸ mem_supp.2 hw)
  constructor
  · exact fun h1 h2 => absurd (mul_nonneg (hσ u h1) (hσ v h2)) (not_le.2 hneg)
  · intro h2
    by_contra h1
    exact absurd (mul_nonneg_of_nonpos_of_nonpos (hτ u hu h1) (hτ v hv h2)) (not_le.2 hneg)

theorem exists_momentMap_eq_of_interlaced (hd : Disjoint σ τ) (hc : #σ + #τ = d + 2)
    (hσ : σ.Nonempty) (hI : Interlaced σ τ) :
    ∃ x ∈ face σ, ∃ y ∈ face τ, momentMap N d x = momentMap N d y := by
  classical
  obtain ⟨l, hl, hls⟩ := exists_isMomentDep (d := d) (S := σ ∪ τ)
    (by rw [card_union_of_disjoint hd, hc])
  have hne : ∀ v ∈ σ ∪ τ, l v ≠ 0 := fun v hv => mem_supp.1 (hls ▸ hv)
  have h0 : ∀ v ∉ σ ∪ τ, l v = 0 := fun v hv => notMem_supp.1 (hls ▸ hv)
  let s : Fin (N + 1) → ℝ := fun v => if v ∈ σ then l v else -l v
  have hs : ∀ v ∈ σ ∪ τ, s v ≠ 0 := fun v hv => by
    change (if _ then _ else _) ≠ _
    split_ifs
    · exact hne v hv
    · exact neg_ne_zero.2 (hne v hv)
  -- neighbors have the same sign after the correction
  have hstep : ∀ u ∈ σ ∪ τ, ∀ v ∈ σ ∪ τ, u < v → (∀ w ∈ σ ∪ τ, ¬ (u < w ∧ w < v)) →
      0 < s u * s v := by
    intro u hu v hv huv hb
    have hneg := hl.mul_neg (by rw [hls, card_union_of_disjoint hd, hc]) (hne u hu) (hne v hv) huv
      fun w hw => hb w (hls ▸ mem_supp.2 hw)
    have h := hI u hu v hv huv hb
    by_cases h1 : u ∈ σ
    · have h2 := h.1 h1
      simp only [s, h1, h2, ↓reduceIte]
      linarith
    · have h2 : v ∈ σ := by_contra fun h2 => h1 (h.2 h2)
      simp only [s, h1, h2, ↓reduceIte]
      linarith
  obtain ⟨a, ha⟩ := hσ
  have hS : (σ ∪ τ).Nonempty := ⟨a, mem_union_left _ ha⟩
  set m := (σ ∪ τ).min' hS with hm
  have hmS : m ∈ σ ∪ τ := min'_mem _ hS
  have hall : ∀ v ∈ σ ∪ τ, 0 < s m * s v := by
    intro v
    induction v using WellFoundedLT.induction with
    | ind v ih =>
      intro hv
      rcases (min'_le _ v hv : m ≤ v).eq_or_lt with h | h
      · rw [← h]
        exact mul_self_pos.2 (hs m hmS)
      · have hne' : ((σ ∪ τ).filter (· < v)).Nonempty := ⟨m, mem_filter.2 ⟨hmS, h⟩⟩
        obtain ⟨huS, huv⟩ := mem_filter.1 (max'_mem _ hne')
        set u := ((σ ∪ τ).filter (· < v)).max' hne'
        have h1 := ih u huv huS
        have h2 := hstep u huS v hv huv fun w hw hw' =>
          not_lt.2 (le_max' _ w (mem_filter.2 ⟨hw, hw'.2⟩)) hw'.1
        have h3 : 0 < (s u * s u) * (s m * s v) := by
          calc 0 < (s m * s u) * (s u * s v) := mul_pos h1 h2
            _ = _ := by ring
        exact (pos_iff_pos_of_mul_pos h3).1 (mul_self_pos.2 (hs u huS))
  -- the dependence with positive coefficients on `σ` and negative ones on `τ`
  obtain ⟨c, hcs⟩ : ∃ c, c = s m := ⟨_, rfl⟩
  rw [← hcs] at hall
  set l' : Fin (N + 1) → ℝ := c • l with hl'
  have hdep : IsMomentDep d l' := hl.smul _
  have hpos : ∀ v ∈ σ, 0 < l' v := fun v hv => by
    have := hall v (mem_union_left _ hv)
    simp only [s, hv, ↓reduceIte] at this
    exact this
  have hneg : ∀ v ∈ τ, l' v < 0 := fun v hv => by
    have := hall v (mem_union_right _ hv)
    simp only [s, disjoint_right.1 hd hv, ↓reduceIte, mul_neg] at this
    exact neg_pos.1 this
  have h0' : ∀ v ∉ σ ∪ τ, l' v = 0 := fun v hv => by
    rw [hl', Pi.smul_apply, h0 v hv, smul_zero]
  set M := ∑ v ∈ σ, l' v with hM
  have hMpos : 0 < M := sum_pos hpos ⟨a, ha⟩
  have hMτ : ∑ v ∈ τ, -l' v = M := by
    have h1 : ∑ v ∈ σ ∪ τ, l' v = 0 := by
      rw [← hdep.1]
      exact sum_subset (subset_univ _) fun v _ hv => h0' v hv
    rw [sum_union hd] at h1
    rw [sum_neg_distrib]
    linarith
  let x : Fin (N + 1) → ℝ := fun v => if v ∈ σ then l' v / M else 0
  let y : Fin (N + 1) → ℝ := fun v => if v ∈ τ then -l' v / M else 0
  have hxy : x - y = M⁻¹ • l' := by
    funext v
    change (if v ∈ σ then l' v / M else 0) - (if v ∈ τ then -l' v / M else 0) = M⁻¹ * l' v
    by_cases h1 : v ∈ σ
    · rw [ite_eq_left h1, ite_eq_right (disjoint_left.1 hd h1)]
      ring
    · by_cases h2 : v ∈ τ
      · rw [ite_eq_right h1, ite_eq_left h2]
        ring
      · rw [ite_eq_right h1, ite_eq_right h2, h0' v (by simp [h1, h2])]
        ring
  refine ⟨x, ⟨⟨fun v => ?_, ?_⟩, fun v hv => ?_⟩, y, ⟨⟨fun v => ?_, ?_⟩, fun v hv => ?_⟩, ?_⟩
  · change (0 : ℝ) ≤ if _ then _ else _
    split_ifs with h
    · exact div_nonneg (hpos v h).le hMpos.le
    · exact le_rfl
  · change ∑ v, (if v ∈ σ then l' v / M else 0) = 1
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← sum_div]
    exact div_self hMpos.ne'
  · by_contra h
    exact mem_supp.1 hv (ite_eq_right h)
  · change (0 : ℝ) ≤ if _ then _ else _
    split_ifs with h
    · exact div_nonneg (neg_nonneg.2 (hneg v h).le) hMpos.le
    · exact le_rfl
  · change ∑ v, (if v ∈ τ then -l' v / M else 0) = 1
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← sum_div, hMτ]
    exact div_self hMpos.ne'
  · by_contra h
    exact mem_supp.1 hv (ite_eq_right h)
  · rw [← sub_eq_zero, ← momentMap_sub, hxy, momentMap_smul, hdep.2, smul_zero]

theorem mem_interPts_pair_iff {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    {z : Fin 2 → Fin (N + 1) → ℝ} :
    z ∈ interPts f ![σ, τ] ↔ z 0 ∈ face σ ∧ z 1 ∈ face τ ∧ f (z 0) = f (z 1) := by
  constructor
  · exact fun h => ⟨h.1 0, h.1 1, h.2 0 1⟩
  · rintro ⟨h0, h1, h⟩
    refine ⟨fun i => ?_, fun i j => ?_⟩
    · fin_cases i
      · exact h0
      · exact h1
    · fin_cases i <;> fin_cases j
      · rfl
      · exact h
      · exact h.symm
      · rfl

/-- Two disjoint faces with `d + 2` vertices together have at most one intersection. -/
theorem interPts_momentMap_subsingleton (hd : Disjoint σ τ) (hc : #σ + #τ = d + 2) :
    (interPts (momentMap N d) ![σ, τ]).Subsingleton := by
  intro z hz z' hz'
  rw [mem_interPts_pair_iff] at hz hz'
  have hl := isMomentDep_sub hz.1.1 hz.2.1.1 hz.2.2
  have hl' := isMomentDep_sub hz'.1.1 hz'.2.1.1 hz'.2.2
  have hσ : ∀ {w : Fin 2 → Fin (N + 1) → ℝ}, w 1 ∈ face τ → ∀ v ∈ σ, (w 0 - w 1) v = w 0 v :=
    fun {w} hw v hv => by
      rw [Pi.sub_apply, apply_eq_zero_of_mem_face hw (disjoint_left.1 hd hv), sub_zero]
  have hτ : ∀ {w : Fin 2 → Fin (N + 1) → ℝ}, w 0 ∈ face σ → ∀ v ∈ τ, (w 0 - w 1) v = -w 1 v :=
    fun {w} hw v hv => by
      rw [Pi.sub_apply, apply_eq_zero_of_mem_face hw (disjoint_right.1 hd hv), zero_sub]
  have hsum : ∀ {x : Fin (N + 1) → ℝ}, x ∈ face σ → ∑ v ∈ σ, x v = 1 := fun {x} hx => by
    rw [← hx.1.2]
    exact sum_subset (subset_univ _) fun v _ hv => apply_eq_zero_of_mem_face hx hv
  set l := z 0 - z 1
  set l' := z' 0 - z' 1
  obtain ⟨a, ha⟩ := supp_nonempty_of_mem_Simplex hz.1.1
  have haσ : a ∈ σ := hz.1.2 ha
  have hla : l a ≠ 0 := by
    have h : l a = z 0 a := hσ hz.2.1 a haσ
    rw [h]
    exact mem_supp.1 ha
  -- the combination of the two dependences that vanishes at `a` is trivial
  have hcomb : l' a • l - l a • l' = 0 := by
    by_contra hne
    obtain ⟨b, hb⟩ := Function.ne_iff.1 hne
    have h1 := ((hl.smul (l' a)).sub (hl'.smul (l a))).card_le hb
    have h2 : supp (l' a • l - l a • l') ⊆ (σ ∪ τ).erase a := by
      intro v hv
      rw [mem_supp, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at hv
      refine mem_erase.2 ⟨fun h => hv (by rw [h]; ring), ?_⟩
      by_contra hv'
      rw [mem_union, not_or] at hv'
      refine hv ?_
      simp only [l, l', Pi.sub_apply, apply_eq_zero_of_mem_face hz.1 hv'.1,
        apply_eq_zero_of_mem_face hz.2.1 hv'.2, apply_eq_zero_of_mem_face hz'.1 hv'.1,
        apply_eq_zero_of_mem_face hz'.2.1 hv'.2]
      ring
    have h3 := card_le_card h2
    rw [card_erase_of_mem (mem_union_left _ haσ), card_union_of_disjoint hd, hc] at h3
    omega
  have hprop : ∀ v, l' a * l v = l a * l' v := fun v => sub_eq_zero.1 (congrFun hcomb v)
  have hA : l' a = l a := by
    have h1 : ∑ v ∈ σ, l v = 1 := (sum_congr rfl fun v hv => hσ hz.2.1 v hv).trans (hsum hz.1)
    have h2 : ∑ v ∈ σ, l' v = 1 := (sum_congr rfl fun v hv => hσ hz'.2.1 v hv).trans (hsum hz'.1)
    have h3 : l' a * ∑ v ∈ σ, l v = l a * ∑ v ∈ σ, l' v := by
      rw [mul_sum, mul_sum]
      exact sum_congr rfl fun v _ => hprop v
    rwa [h1, h2, mul_one, mul_one] at h3
  have hll : ∀ v, l v = l' v := fun v => mul_left_cancel₀ hla (hA ▸ hprop v)
  funext i v
  fin_cases i
  · change z 0 v = z' 0 v
    by_cases hv : v ∈ σ
    · rw [← hσ hz.2.1 v hv, ← hσ hz'.2.1 v hv]
      exact hll v
    · rw [apply_eq_zero_of_mem_face hz.1 hv, apply_eq_zero_of_mem_face hz'.1 hv]
  · change z 1 v = z' 1 v
    by_cases hv : v ∈ τ
    · refine neg_injective ?_
      rw [← hτ hz.1 v hv, ← hτ hz'.1 v hv]
      exact hll v
    · rw [apply_eq_zero_of_mem_face hz.2.1 hv, apply_eq_zero_of_mem_face hz'.2.1 hv]

open scoped Classical in
/-- **Intersections on the moment curve.** The images of two disjoint faces with `d + 2` vertices
together have exactly one point in common if the faces are interlaced, and none otherwise. -/
theorem ncard_interPts_momentMap (hd : Disjoint σ τ) (hc : #σ + #τ = d + 2) (hσ : σ.Nonempty) :
    (interPts (momentMap N d) ![σ, τ]).ncard = if Interlaced σ τ then 1 else 0 := by
  split_ifs with h
  · obtain ⟨x, hx, y, hy, hxy⟩ := exists_momentMap_eq_of_interlaced hd hc hσ h
    have hmem : ![x, y] ∈ interPts (momentMap N d) ![σ, τ] :=
      mem_interPts_pair_iff.2 ⟨hx, hy, hxy⟩
    rw [(interPts_momentMap_subsingleton hd hc).eq_singleton_of_mem hmem, Set.ncard_singleton]
  · rw [Set.eq_empty_of_forall_notMem (s := interPts (momentMap N d) ![σ, τ]) fun z hz => h ?_,
      Set.ncard_empty]
    rw [mem_interPts_pair_iff] at hz
    exact interlaced_of_momentMap_eq hd hc hz.1 hz.2.1 hz.2.2

end Pair

/-! ### General position -/

/-- **The moment curve map is in general position** for the deleted product of two factors, for
every complex and all dimensions of the factors. -/
theorem isGP_momentMap (K : Cx N) (dd : Fin 2 → ℕ) (d : ℕ) : IsGP K dd (momentMap N d) := by
  have hpair : ∀ σ : Fin 2 → Finset (Fin (N + 1)), σ = ![σ 0, σ 1] := fun σ => by
    funext i
    fin_cases i <;> rfl
  have hcard : ∀ σ : Fin 2 → Finset (Fin (N + 1)), IsPiCell K dd σ →
      #(σ 0) + #(σ 1) = prodDim σ + 2 := fun σ hσ => by
    have h0 := card_pos.2 (hσ.nonempty 0)
    have h1 := card_pos.2 (hσ.nonempty 1)
    simp only [prodDim, dims, Fin.sum_univ_two]
    omega
  have hd01 : ∀ σ : Fin 2 → Finset (Fin (N + 1)), IsPiCell K dd σ → Disjoint (σ 0) (σ 1) :=
    fun σ hσ => hσ.2.1 0 1 (by decide)
  refine ⟨isPLOn_affMap _ _, (affMapLinear _).continuous_of_finiteDimensional.continuousOn,
    fun σ hσ hlt => ?_, fun σ hσ => ?_⟩
  · refine Set.eq_empty_of_forall_notMem fun z hz => ?_
    have h1 := card_le_of_momentMap_eq (hz.1 0).1 (hz.1 1).1 (disjoint_of_subset_left (hz.1 0).2
      (disjoint_of_subset_right (hz.1 1).2 (hd01 σ hσ))) (hz.2 0 1)
    have h2 := card_le_card (hz.1 0).2
    have h3 := card_le_card (hz.1 1).2
    have h4 := hcard σ hσ
    omega
  · have hc : #(σ 0) + #(σ 1) = d + 2 := by
      rw [hcard σ hσ.1, hσ.2]
      omega
    have hfin : (interPts (momentMap N d) σ).Finite := by
      rw [hpair σ]
      exact (interPts_momentMap_subsingleton (hd01 σ hσ.1) hc).finite
    refine ⟨hfin, fun z hz => ?_⟩
    have hs := supp_eq_of_momentMap_eq (hd01 σ hσ.1) hc (hz.1 0) (hz.1 1) (hz.2 0 1)
    have hopen : ∀ i, z i ∈ openFace (σ i) := fun i => by
      refine ⟨(hz.1 i).1, ?_⟩
      fin_cases i
      · exact hs.1
      · exact hs.2
    exact ⟨fun i => ⟨hopen i, isAffineNear_affMap _ _ _⟩,
      HW.localSign_ne_zero_of_finite one_le_two hσ.1.nonempty hσ.2 hz hopen
        (fun _ => (affMapLinear _).toAffineMap)
        (fun _ => ⟨1, one_pos, fun _ _ _ => rfl⟩) hfin⟩

open scoped Classical in
/-- For a set of pairs of disjoint `n`-faces the number of intersections of the moment curve map to
`ℝ^{2n}` is the number of interlaced unordered pairs. -/
theorem intersectionNumber_momentMap {K : Cx N}
    {Z : Finset (Finset (Fin (N + 1)) × Finset (Fin (N + 1)))} (hZ : IsPairCycle K n Z) :
    intersectionNumber Z (momentMap N (2 * n)) = #{p ∈ pairReps Z | Interlaced p.1 p.2} := by
  rw [intersectionNumber, card_filter]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨h1, -, hd, hc1, hc2⟩ := hZ.isCell p (mem_filter.1 hp).1
  exact ncard_interPts_momentMap hd (by omega) (K.nonempty_of_mem _ h1)

end TopComb.VanKampen

end
