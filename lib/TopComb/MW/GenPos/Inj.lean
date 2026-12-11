module

public import TopComb.MW.GenPos.Affine
public import TopComb.PLGen.Coords

@[expose] public section

/-!
# Small vertex moves keep a simplexwise affine embedding injective (part 2)

Let `g` be affine on every simplex of a finite simplicial complex `K`, with values `P v` at the
vertices. Injectivity of `g` on `|K|` follows from a condition on the vertex values alone
(`TopComb.MW.GenPosFam.PairInj`): for every two simplices `s`, `t`, a vector `c` on `s ∪ t` with
`∑ c = 0`, `c ≥ 0` on `s ∖ t`, `c ≤ 0` on `t ∖ s` and `∑ c v • P v = 0` vanishes
(`TopComb.MW.GenPosFam.injOn_of_pairInj`: write `g x = g y` in barycentric coordinates).

* An injective simplexwise affine map satisfies it (`TopComb.MW.GenPosFam.pairInj_of_injOn`): the
  positive and negative parts of `c` give two points `x ∈ s`, `y ∈ t` with `g x = g y`, so
  `x = y ∈ s ∩ t`, and uniqueness of barycentric coordinates forces `c = 0`.
* It is open in the vertex values (`TopComb.MW.GenPosFam.exists_pairInj_near`): for each pair, the
  admissible `c` of norm one form a compact set on which `‖∑ c v • P v‖` has a positive minimum.

So small moves of the vertex values keep an injective simplexwise affine map injective, with no
Lipschitz estimate for the inverse.
-/

noncomputable section

open Set Metric Module Finset Geometry

namespace TopComb.MW

namespace GenPosFam

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- **Uniqueness of barycentric coordinates.** -/
theorem eq_zero_of_affineIndependent {s : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) {c : E → ℝ} (h0 : ∑ v ∈ s, c v = 0)
    (h1 : ∑ v ∈ s, c v • v = 0) : ∀ v ∈ s, c v = 0 := by
  intro v hv
  have h0' : ∑ i : s, c i = 0 := by rw [Finset.sum_coe_sort s c]; exact h0
  have key := hs Finset.univ (fun i : s => c i) h0'
    (by
      rw [Finset.weightedVSub_eq_linear_combination _ h0']
      rw [Finset.sum_coe_sort s fun v => c v • v]
      exact h1)
  exact key ⟨v, hv⟩ (Finset.mem_univ _)

variable [DecidableEq E]

/-- **The vertex criterion for injectivity** of the simplexwise affine maps with vertex values
`P` on `K`. -/
def PairInj (K : SimplicialComplex ℝ E) (P : E → V) : Prop :=
  ∀ s ∈ K.faces, ∀ t ∈ K.faces, ∀ c : E → ℝ,
    (∀ v ∈ s, v ∉ t → 0 ≤ c v) → (∀ v ∈ t, v ∉ s → c v ≤ 0) →
    ∑ v ∈ s ∪ t, c v = 0 → ∑ v ∈ s ∪ t, c v • P v = 0 → ∀ v ∈ s ∪ t, c v = 0

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem sum_union_ite_left {M : Type*} [AddCommMonoid M] (s t : Finset E) (f : E → M) :
    ∑ v ∈ s ∪ t, (if v ∈ s then f v else 0) = ∑ v ∈ s, f v := by
  rw [Finset.sum_ite_mem, Finset.union_inter_cancel_left]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem sum_union_ite_right {M : Type*} [AddCommMonoid M] (s t : Finset E) (f : E → M) :
    ∑ v ∈ s ∪ t, (if v ∈ t then f v else 0) = ∑ v ∈ t, f v := by
  rw [Finset.sum_ite_mem, Finset.union_inter_cancel_right]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem sum_union_eq_left {M : Type*} [AddCommMonoid M] {s t : Finset E} (φ : E → M)
    (h : ∀ v ∈ s ∪ t, v ∉ s → φ v = 0) : ∑ v ∈ s ∪ t, φ v = ∑ v ∈ s, φ v :=
  (Finset.sum_subset Finset.subset_union_left fun v hv hvs => h v hv hvs).symm

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem sum_union_eq_right {M : Type*} [AddCommMonoid M] {s t : Finset E} (φ : E → M)
    (h : ∀ v ∈ s ∪ t, v ∉ t → φ v = 0) : ∑ v ∈ s ∪ t, φ v = ∑ v ∈ t, φ v :=
  (Finset.sum_subset Finset.subset_union_right fun v hv hvt => h v hv hvt).symm

omit [DecidableEq E] in
/-- The value of a simplexwise affine map at a point of a simplex, in barycentric coordinates. -/
theorem apply_eq_sum {t : Finset E} {g P : E → V} {A : E →ᵃ[ℝ] V}
    (hA : EqOn g A (convexHull ℝ (t : Set E))) (hv : ∀ v ∈ t, g v = P v) {w : E → ℝ}
    (hw1 : ∑ v ∈ t, w v = 1) (hx : ∑ v ∈ t, w v • v ∈ convexHull ℝ (t : Set E)) :
    g (∑ v ∈ t, w v • v) = ∑ v ∈ t, w v • P v := by
  have hs := TopComb.PLGen.affine_sum A t w id hw1
  simp only [id] at hs
  rw [hA hx, hs]
  refine Finset.sum_congr rfl fun v hvt => ?_
  rw [← hA (subset_convexHull ℝ _ hvt), hv v hvt]

/-- **The criterion gives injectivity.** -/
theorem injOn_of_pairInj {K : SimplicialComplex ℝ E} {g P : E → V}
    (haff : ∀ t ∈ K.faces, ∃ A : E →ᵃ[ℝ] V, EqOn g A (convexHull ℝ (t : Set E)))
    (hv : ∀ t ∈ K.faces, ∀ v ∈ t, g v = P v) (h : PairInj K P) : InjOn g K.space := by
  intro x hx y hy hxy
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
  obtain ⟨t, ht, hyt⟩ := SimplicialComplex.mem_space_iff.1 hy
  obtain ⟨a, ha0, ha1, rfl⟩ := Finset.mem_convexHull'.1 hxs
  obtain ⟨b, hb0, hb1, rfl⟩ := Finset.mem_convexHull'.1 hyt
  obtain ⟨As, hAs⟩ := haff s hs
  obtain ⟨At, hAt⟩ := haff t ht
  rw [apply_eq_sum hAs (hv s hs) ha1 hxs, apply_eq_sum hAt (hv t ht) hb1 hyt] at hxy
  set c : E → ℝ := fun v => (if v ∈ s then a v else 0) - (if v ∈ t then b v else 0)
  have hc := h s hs t ht c
    (fun v hvs hvt => by simp [c, hvs, hvt, ha0 v hvs])
    (fun v hvt hvs => by simp [c, hvs, hvt, hb0 v hvt])
    (by
      simp only [c, Finset.sum_sub_distrib, sum_union_ite_left, sum_union_ite_right, ha1, hb1,
        sub_self])
    (by
      simp only [c, sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, sum_union_ite_left,
        sum_union_ite_right, hxy, sub_self])
  have hsum : ∑ v ∈ s ∪ t, c v • v = 0 :=
    Finset.sum_eq_zero fun v hv => by rw [hc v hv, zero_smul]
  simp only [c, sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, sum_union_ite_left,
    sum_union_ite_right] at hsum
  exact sub_eq_zero.1 hsum

/-- **An injective simplexwise affine map satisfies the criterion.** -/
theorem pairInj_of_injOn {K : SimplicialComplex ℝ E} {f : E → V}
    (haff : ∀ t ∈ K.faces, ∃ A : E →ᵃ[ℝ] V, EqOn f A (convexHull ℝ (t : Set E)))
    (hinj : InjOn f K.space) : PairInj K f := by
  intro s hs t ht c hcs hct hc0 hcf
  set U := s ∪ t
  set a : E → ℝ := fun v => max (c v) 0
  set b : E → ℝ := fun v => max (-c v) 0
  have ha0 : ∀ v, 0 ≤ a v := fun v => le_max_right _ _
  have hb0 : ∀ v, 0 ≤ b v := fun v => le_max_right _ _
  have hcab : ∀ v, c v = a v - b v := fun v => by
    simp only [a, b]
    rcases le_total (c v) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]; ring
  have hab : ∀ v, a v = 0 ∨ b v = 0 := fun v => by
    simp only [a, b]
    rcases le_total (c v) 0 with h | h
    · exact Or.inl (max_eq_right h)
    · exact Or.inr (max_eq_right (neg_nonpos.2 h))
  -- `a` lives on `s`, `b` on `t`
  have has : ∀ v ∈ U, v ∉ s → a v = 0 := fun v hv hvs => by
    have hvt : v ∈ t := (Finset.mem_union.1 hv).resolve_left hvs
    exact max_eq_right (hct v hvt hvs)
  have hbt : ∀ v ∈ U, v ∉ t → b v = 0 := fun v hv hvt => by
    have hvs : v ∈ s := (Finset.mem_union.1 hv).resolve_right hvt
    exact max_eq_right (neg_nonpos.2 (hcs v hvs hvt))
  set m := ∑ v ∈ U, a v
  have hmb : ∑ v ∈ U, b v = m := by
    have : ∑ v ∈ U, (a v - b v) = 0 := by rw [← hc0]; exact Finset.sum_congr rfl fun v _ => (hcab v).symm
    rw [Finset.sum_sub_distrib] at this
    linarith
  by_contra hne
  push Not at hne
  obtain ⟨v₀, hv₀U, hv₀⟩ := hne
  have hm : 0 < m := by
    rcases (Finset.sum_nonneg fun v _ => ha0 v : 0 ≤ m).lt_or_eq with h | h
    · exact h
    · exfalso
      have ha : a v₀ = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => ha0 v).1 h.symm v₀ hv₀U
      have hb : b v₀ = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hb0 v).1
        (hmb.trans h.symm) v₀ hv₀U
      exact hv₀ (by rw [hcab, ha, hb, sub_zero])
  -- the two points
  set wa : E → ℝ := fun v => a v / m
  set wb : E → ℝ := fun v => b v / m
  have hwa1 : ∑ v ∈ s, wa v = 1 := by
    rw [← Finset.sum_div, ← sum_union_eq_left a fun v hv hvs => has v hv hvs, div_self hm.ne']
  have hwb1 : ∑ v ∈ t, wb v = 1 := by
    rw [← Finset.sum_div, ← sum_union_eq_right b fun v hv hvt => hbt v hv hvt, hmb, div_self hm.ne']
  have hxs : ∑ v ∈ s, wa v • v ∈ convexHull ℝ (s : Set E) :=
    (convex_convexHull ℝ _).sum_mem (fun v _ => div_nonneg (ha0 v) hm.le) hwa1
      fun v hv => subset_convexHull ℝ _ hv
  have hyt : ∑ v ∈ t, wb v • v ∈ convexHull ℝ (t : Set E) :=
    (convex_convexHull ℝ _).sum_mem (fun v _ => div_nonneg (hb0 v) hm.le) hwb1
      fun v hv => subset_convexHull ℝ _ hv
  obtain ⟨As, hAs⟩ := haff s hs
  obtain ⟨At, hAt⟩ := haff t ht
  have hfx := apply_eq_sum hAs (fun _ _ => rfl) hwa1 hxs
  have hfy := apply_eq_sum hAt (fun _ _ => rfl) hwb1 hyt
  have hfeq : f (∑ v ∈ s, wa v • v) = f (∑ v ∈ t, wb v • v) := by
    rw [hfx, hfy]
    have h1 : ∑ v ∈ s, wa v • f v = m⁻¹ • ∑ v ∈ U, a v • f v := by
      rw [sum_union_eq_left (fun v => a v • f v) fun v hv hvs => by rw [has v hv hvs, zero_smul],
        Finset.smul_sum]
      exact Finset.sum_congr rfl fun v _ => by rw [smul_smul]; simp only [wa, div_eq_inv_mul]
    have h2 : ∑ v ∈ t, wb v • f v = m⁻¹ • ∑ v ∈ U, b v • f v := by
      rw [sum_union_eq_right (fun v => b v • f v) fun v hv hvt => by rw [hbt v hv hvt, zero_smul],
        Finset.smul_sum]
      exact Finset.sum_congr rfl fun v _ => by rw [smul_smul]; simp only [wb, div_eq_inv_mul]
    rw [h1, h2]
    congr 1
    have : ∑ v ∈ U, (a v - b v) • f v = 0 := by
      rw [← hcf]; exact Finset.sum_congr rfl fun v _ => by rw [hcab]
    simp only [sub_smul, Finset.sum_sub_distrib] at this
    exact sub_eq_zero.1 this
  have hxy := hinj (K.convexHull_subset_space hs hxs) (K.convexHull_subset_space ht hyt) hfeq
  -- the common point lies in `s ∩ t`
  have hx_st : ∑ v ∈ s, wa v • v ∈ convexHull ℝ ((s ∩ t : Finset E) : Set E) := by
    have := K.inter_subset_convexHull hs ht ⟨hxs, hxy ▸ hyt⟩
    simpa [Finset.coe_inter] using this
  obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.1 hx_st
  set w' : E → ℝ := fun v => if v ∈ s ∩ t then w v else 0
  have hw's : ∑ v ∈ s, w' v • v = ∑ v ∈ s ∩ t, w v • v := by
    simp only [w', ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 Finset.inter_subset_left]
  have hw't : ∑ v ∈ t, w' v • v = ∑ v ∈ s ∩ t, w v • v := by
    simp only [w', ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 Finset.inter_subset_right]
  have hw's1 : ∑ v ∈ s, w' v = 1 := by
    simp only [w']
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 Finset.inter_subset_left, hw1]
  have hw't1 : ∑ v ∈ t, w' v = 1 := by
    simp only [w']
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 Finset.inter_subset_right, hw1]
  have hes := eq_zero_of_affineIndependent (K.indep hs) (c := fun v => wa v - w' v)
    (by rw [Finset.sum_sub_distrib, hwa1, hw's1, sub_self])
    (by simp only [sub_smul, Finset.sum_sub_distrib, hw's, hwx, sub_self])
  have het := eq_zero_of_affineIndependent (K.indep ht) (c := fun v => wb v - w' v)
    (by rw [Finset.sum_sub_distrib, hwb1, hw't1, sub_self])
    (by simp only [sub_smul, Finset.sum_sub_distrib, hw't, ← hxy, hwx, sub_self])
  -- so `w = 0` on `s ∩ t`, against `∑ w = 1`
  have hw0' : ∀ v ∈ s ∩ t, w v = 0 := by
    intro v hv
    obtain ⟨hvs, hvt⟩ := Finset.mem_inter.1 hv
    have h1 : wa v = w v := by have := hes v hvs; simp only [w', hv, ite_true] at this; linarith
    have h2 : wb v = w v := by have := het v hvt; simp only [w', hv, ite_true] at this; linarith
    rcases hab v with h | h
    · rw [← h1]; simp [wa, h]
    · rw [← h2]; simp [wb, h]
  rw [Finset.sum_eq_zero hw0'] at hw1
  exact zero_ne_one hw1

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- **Openness of the criterion for one pair of simplices.** -/
theorem exists_pairInj_near_pair (s t : Finset E) {P₀ : E → V}
    (h : ∀ c : E → ℝ, (∀ v ∈ s, v ∉ t → 0 ≤ c v) → (∀ v ∈ t, v ∉ s → c v ≤ 0) →
      ∑ v ∈ s ∪ t, c v = 0 → ∑ v ∈ s ∪ t, c v • P₀ v = 0 → ∀ v ∈ s ∪ t, c v = 0) :
    ∃ δ > 0, ∀ P : E → V, (∀ v, dist (P v) (P₀ v) < δ) →
      ∀ c : E → ℝ, (∀ v ∈ s, v ∉ t → 0 ≤ c v) → (∀ v ∈ t, v ∉ s → c v ≤ 0) →
        ∑ v ∈ s ∪ t, c v = 0 → ∑ v ∈ s ∪ t, c v • P v = 0 → ∀ v ∈ s ∪ t, c v = 0 := by
  classical
  set U := s ∪ t
  -- the compact set of admissible coefficient vectors of norm one
  let B : Set (U → ℝ) := {c | ∀ v : U, (v : E) ∈ s → (v : E) ∉ t → 0 ≤ c v} ∩
    ({c | ∀ v : U, (v : E) ∈ t → (v : E) ∉ s → c v ≤ 0} ∩ ({c | ∑ v, c v = 0} ∩ sphere 0 1))
  have hBc : IsCompact B := by
    refine (isCompact_sphere (0 : U → ℝ) 1).of_isClosed_subset ?_ fun c hc => hc.2.2.2
    have hcl : ∀ v : U, IsClosed {c : U → ℝ | 0 ≤ c v} := fun v =>
      isClosed_le continuous_const (continuous_apply v)
    have hcl' : ∀ v : U, IsClosed {c : U → ℝ | c v ≤ 0} := fun v =>
      isClosed_le (continuous_apply v) continuous_const
    refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ isClosed_sphere))
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_iInter fun _ => hcl v
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_iInter fun _ => hcl' v
    · exact isClosed_eq (continuous_finsetSum _ fun v _ => continuous_apply v) continuous_const
  let φ : (U → ℝ) → ℝ := fun c => ‖∑ v, c v • P₀ v‖
  have hφ : Continuous φ :=
    (continuous_finsetSum _ fun v _ => (continuous_apply v).smul continuous_const).norm
  -- the extension of a coefficient vector on `U` by zero
  let ext : (U → ℝ) → E → ℝ := fun c v => if hv : v ∈ U then c ⟨v, hv⟩ else 0
  have hext : ∀ (c : U → ℝ) (v : U), ext c v = c v := fun c v => dite_eq_left v.2
  have hext_sum : ∀ (c : U → ℝ), ∑ v ∈ U, ext c v • P₀ v = ∑ v : U, c v • P₀ v := by
    intro c
    rw [← Finset.sum_coe_sort U]
    exact Finset.sum_congr rfl fun v _ => by rw [hext]
  have hext_sum' : ∀ (c : U → ℝ), ∑ v ∈ U, ext c v = ∑ v : U, c v := by
    intro c
    rw [← Finset.sum_coe_sort U]
    exact Finset.sum_congr rfl fun v _ => by rw [hext]
  have hpos : ∀ c ∈ B, 0 < φ c := by
    intro c hc
    rcases (norm_nonneg _ : 0 ≤ φ c).lt_or_eq with h' | h'
    · exact h'
    · exfalso
      have hz := h (ext c)
        (fun v hvs hvt => by
          have hvU : v ∈ U := Finset.mem_union.2 (Or.inl hvs)
          rw [hext c ⟨v, hvU⟩]
          exact hc.1 ⟨v, hvU⟩ hvs hvt)
        (fun v hvt hvs => by
          have hvU : v ∈ U := Finset.mem_union.2 (Or.inr hvt)
          rw [hext c ⟨v, hvU⟩]
          exact hc.2.1 ⟨v, hvU⟩ hvt hvs)
        (by rw [hext_sum' c]; exact hc.2.2.1)
        (by rw [hext_sum c]; exact norm_eq_zero.1 h'.symm)
      have hc0 : c = 0 := funext fun v => by
        have := hz v v.2
        rwa [hext] at this
      have := hc.2.2.2
      rw [hc0, mem_sphere_zero_iff_norm, norm_zero] at this
      exact zero_ne_one this
  rcases B.eq_empty_or_nonempty with hBe | hBne
  · -- no admissible vector: the condition is vacuous after normalization
    refine ⟨1, one_pos, fun P _ c hcs hct hc0 _ => ?_⟩
    by_contra hne
    push Not at hne
    obtain ⟨v₀, hv₀, hcv₀⟩ := hne
    set c' : U → ℝ := fun v => c v
    have hc'ne : c' ≠ 0 := fun h0 => hcv₀ (by simpa [c'] using congrFun h0 ⟨v₀, hv₀⟩)
    have hn : 0 < ‖c'‖ := norm_pos_iff.2 hc'ne
    have hmem : ‖c'‖⁻¹ • c' ∈ B := by
      refine ⟨fun v hvs hvt => ?_, fun v hvt hvs => ?_, ?_, ?_⟩
      · simpa [c'] using mul_nonneg (inv_nonneg.2 hn.le) (hcs v hvs hvt)
      · simpa [c'] using mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hn.le) (hct v hvt hvs)
      · show ∑ v, (‖c'‖⁻¹ • c') v = 0
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, c']
        rw [Finset.sum_coe_sort U c, hc0, mul_zero]
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    rw [hBe] at hmem
    exact hmem
  · obtain ⟨c₀, hc₀B, hc₀min⟩ := hBc.exists_isMinOn hBne hφ.continuousOn
    set μ := φ c₀
    have hμ : 0 < μ := hpos c₀ hc₀B
    refine ⟨μ / (U.card + 1), div_pos hμ (by positivity), fun P hP c hcs hct hc0 hcP => ?_⟩
    by_contra hne
    push Not at hne
    obtain ⟨v₀, hv₀, hcv₀⟩ := hne
    set c' : U → ℝ := fun v => c v
    have hc'ne : c' ≠ 0 := fun h0 => hcv₀ (by simpa [c'] using congrFun h0 ⟨v₀, hv₀⟩)
    have hn : 0 < ‖c'‖ := norm_pos_iff.2 hc'ne
    set ĉ := ‖c'‖⁻¹ • c'
    have hmem : ĉ ∈ B := by
      refine ⟨fun v hvs hvt => ?_, fun v hvt hvs => ?_, ?_, ?_⟩
      · simpa [ĉ, c'] using mul_nonneg (inv_nonneg.2 hn.le) (hcs v hvs hvt)
      · simpa [ĉ, c'] using mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hn.le) (hct v hvt hvs)
      · show ∑ v, ĉ v = 0
        simp only [ĉ, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, c']
        rw [Finset.sum_coe_sort U c, hc0, mul_zero]
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have hmin : μ ≤ φ ĉ := hc₀min hmem
    -- but `∑ ĉ v • P v = 0`, so `φ ĉ` is small
    have hĉP : ∑ v : U, ĉ v • P v = 0 := by
      simp only [ĉ, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, c']
      rw [Finset.sum_coe_sort U fun v => c v • P v, hcP, smul_zero]
    have hĉ1 : ∀ v, ‖ĉ v‖ ≤ 1 := fun v => by
      have := norm_le_pi_norm ĉ v
      rwa [mem_sphere_zero_iff_norm.1 hmem.2.2.2] at this
    have hsmall : φ ĉ ≤ U.card * (μ / (U.card + 1)) := by
      have : ∑ v : U, ĉ v • P₀ v = ∑ v : U, ĉ v • (P₀ v - P v) := by
        simp only [smul_sub, Finset.sum_sub_distrib, hĉP, sub_zero]
      calc φ ĉ = ‖∑ v : U, ĉ v • (P₀ v - P v)‖ := by simp only [φ, this]
        _ ≤ ∑ v : U, ‖ĉ v • (P₀ v - P v)‖ := norm_sum_le _ _
        _ ≤ ∑ _v : U, μ / (U.card + 1) := by
            refine Finset.sum_le_sum fun v _ => ?_
            rw [norm_smul]
            have h1 : ‖P₀ v - P v‖ ≤ μ / (U.card + 1) := by
              rw [← dist_eq_norm, dist_comm]; exact (hP v).le
            calc ‖ĉ v‖ * ‖P₀ v - P v‖ ≤ 1 * (μ / (U.card + 1)) :=
                  mul_le_mul (hĉ1 v) h1 (norm_nonneg _) zero_le_one
              _ = μ / (U.card + 1) := one_mul _
        _ = U.card * (μ / (U.card + 1)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    have hlt : (U.card : ℝ) * (μ / (U.card + 1)) < μ := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    linarith

/-- A finite family of positive thresholds has a positive common lower bound. -/
theorem exists_pos_forall_of_finite {α : Type*} {S : Set α} (hS : S.Finite) {Q : α → ℝ → Prop}
    (hQ : ∀ a ∈ S, ∃ δ > 0, ∀ δ', 0 < δ' → δ' ≤ δ → Q a δ') :
    ∃ δ > 0, ∀ a ∈ S, ∀ δ', 0 < δ' → δ' ≤ δ → Q a δ' := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨1, one_pos, fun a ha => ha.elim⟩
  | @insert a S _ _ ih =>
    obtain ⟨δ₁, hδ₁, h₁⟩ := ih fun b hb => hQ b (mem_insert_of_mem _ hb)
    obtain ⟨δ₂, hδ₂, h₂⟩ := hQ a (mem_insert _ _)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun b hb δ' hδ' hle => ?_⟩
    rcases hb with rfl | hb
    · exact h₂ δ' hδ' (hle.trans (min_le_right _ _))
    · exact h₁ b hb δ' hδ' (hle.trans (min_le_left _ _))

/-- **Openness of the criterion.** Small moves of the vertex values keep it. -/
theorem exists_pairInj_near {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) {P₀ : E → V}
    (h : PairInj K P₀) :
    ∃ δ > 0, ∀ P : E → V, (∀ v, dist (P v) (P₀ v) < δ) → PairInj K P := by
  obtain ⟨δ, hδ, hall⟩ := exists_pos_forall_of_finite (hK.prod hK)
    (Q := fun q δ => ∀ P : E → V, (∀ v, dist (P v) (P₀ v) < δ) →
      ∀ c : E → ℝ, (∀ v ∈ q.1, v ∉ q.2 → 0 ≤ c v) → (∀ v ∈ q.2, v ∉ q.1 → c v ≤ 0) →
        ∑ v ∈ q.1 ∪ q.2, c v = 0 → ∑ v ∈ q.1 ∪ q.2, c v • P v = 0 →
          ∀ v ∈ q.1 ∪ q.2, c v = 0)
    (fun q hq => by
      obtain ⟨δ, hδ, hq'⟩ := exists_pairInj_near_pair q.1 q.2 (h q.1 hq.1 q.2 hq.2)
      exact ⟨δ, hδ, fun δ' _ hle P hP => hq' P fun v => (hP v).trans_le hle⟩)
  exact ⟨δ, hδ, fun P hP s hs t ht => hall (s, t) ⟨hs, ht⟩ δ hδ le_rfl P hP⟩

end GenPosFam

end TopComb.MW
