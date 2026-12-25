module

public import NeuralCodes.ConvexSets
public import NeuralCodes.Examples
public import NeuralCodes.GoodCover
public import NeuralCodes.Graphs
public import NeuralCodes.LocallyGreat
public import NeuralCodes.MinimumCode

/-!
# Max intersection-complete codes

A code that contains the empty word is max intersection-complete if it contains every
intersection of facets of its complex (C. Curto, E. Gross, J. Jeffries, K. Morrison, M. Omar,
Z. Rosen, A. Shiu and N. Youngs, *What makes a neural code convex?* (2017, arXiv:1508.00150),
Definition 1.5).

## Main results

* `NeuralCodes.Code.IsMaxInterComplete.locallyGood`: such codes are locally good (Corollary 1.6).
* `NeuralCodes.Code.IsMaxInterComplete.isConvex`: such codes are convex (Proposition 1.8, due to
  J. Cruz, C. Giusti, V. Itskov and W. Kronholm). `Code.IsMaxInterComplete.exists_realization`
  gives a realization in `ℝ^{k+1}` for a code with `k ≥ 1` facets, in particular in the plane for a
  code with one maximal codeword (Lemma 2.5).
* `NeuralCodes.isConvex_iff_isMaxInterComplete`: for at most four neurons, the convex codes are the
  max intersection-complete ones (Proposition 1.7).
* `NeuralCodes.exists_realization_two_of_disjoint`: a code whose maximal codewords are pairwise
  disjoint is convex in the plane (Proposition 2.6).

The construction in `NeuralCodes.exists_capFields` starts from open half-spaces `H_j`, one for
every facet `M_j`, whose complements cover the unit ball. A point of the ball receives the
intersection of the facets `M_j` with `x ∉ H_j`. Every nonempty codeword `c` is then cut in at a
small cap of the ball inside the region of a facet that contains `c`: the neurons outside `c` lose
the cap, which preserves convexity.
-/

@[expose] public section

open Set Finset PreAbstractSimplicialComplex Filter Topology TopComb

namespace NeuralCodes

/-! ### Max intersection-complete codes are locally good -/

section Basic

variable {n : ℕ}

/-- The intersections of nonempty families of facets of `K`, together with the empty set: the code
`F_∩(K)` of arXiv:1508.00150. -/
def maxIntersections (K : _root_.PreAbstractSimplicialComplex (Fin n)) : Set (Finset (Fin n)) :=
  {σ | σ = ∅ ∨ ∃ S : Finset (Finset (Fin n)), S.Nonempty ∧ (∀ F ∈ S, IsFacet K F) ∧
    ∀ i, i ∈ σ ↔ ∀ F ∈ S, i ∈ F}

/-- **Definition 1.5 of arXiv:1508.00150.** A code is max intersection-complete if it contains the
empty word and every intersection of facets of its complex. -/
def Code.IsMaxInterComplete (C : Code n) : Prop :=
  maxIntersections C.complex ⊆ C

/-- The minimum code consists of intersections of facets, Lemma 1.4 of arXiv:1508.00150. -/
theorem minimumCode_subset_maxIntersections (K : _root_.PreAbstractSimplicialComplex (Fin n)) :
    (minimumCode K : Set (Finset (Fin n))) ⊆ maxIntersections K := by
  classical
  intro σ hσ
  rcases σ.eq_empty_or_nonempty with h | hne
  · exact Or.inl h
  obtain ⟨⟨F, hF, hσF⟩, h⟩ := lemma_1_4 hσ hne
  refine Or.inr ⟨univ.filter fun F => IsFacet K F ∧ σ ⊆ F, ⟨F, by simp [hF, hσF]⟩,
    fun F hF => (Finset.mem_filter.mp hF).2.1, fun i => ?_⟩
  simp [h i]

/-- **Corollary 1.6 of arXiv:1508.00150.** Max intersection-complete codes have no local
obstructions. -/
theorem Code.IsMaxInterComplete.locallyGood {C : Code n} (h : C.IsMaxInterComplete) :
    C.LocallyGood :=
  (minimumCode_spec (h (Or.inl rfl)) rfl).mpr fun _ hσ =>
    h (minimumCode_subset_maxIntersections _ hσ)

end Basic

/-! ### Cutting codewords into a ball -/

section Caps

variable {n k d : ℕ}

/-- Let `H_j`, `j < k`, be open convex sets such that every point of the open unit ball lies outside
some `H_j`, and assign a word `M_j` to each. Let `p_c`, for the nonempty words `c` of a code `C`, be
distinct unit vectors that lie in all `H_j` except possibly one, whose word contains `c`. If `C`
contains the empty word and all intersections of words `M_j`, then there are open convex sets in
the unit ball for which the sets `{i | x ∈ U_i}`, `x ∈ ℝ^d`, are the codewords of `C`, except that
the empty word may be missing. -/
theorem exists_capFields {C : Code n} (M : Fin k → Finset (Fin n)) (H : Fin k → Set (E d))
    (hHo : ∀ j, IsOpen (H j)) (hHc : ∀ j, Convex ℝ (H j))
    (hcov : ∀ x : E d, ‖x‖ < 1 → ∃ j, x ∉ H j)
    (hM : ∀ S : Finset (Fin k), S.Nonempty → ∀ σ : Finset (Fin n),
      (∀ i, i ∈ σ ↔ ∀ j ∈ S, i ∈ M j) → σ ∈ C)
    (h0 : ∅ ∈ C) (p : {c // c ∈ C.erase ∅} → E d) (hp : Function.Injective p)
    (hp1 : ∀ c, ‖p c‖ = 1) (f : {c // c ∈ C.erase ∅} → Fin k)
    (hf : ∀ c : {c // c ∈ C.erase ∅}, (c : Finset (Fin n)) ⊆ M (f c))
    (hpH : ∀ c, ∀ j ≠ f c, p c ∈ H j) :
    ∃ U : Fin n → Set (E d), (∀ i, IsOpen (U i) ∧ Convex ℝ (U i) ∧ ∀ x ∈ U i, ‖x‖ < 1) ∧
      (∀ x, ∀ σ : Finset (Fin n), {i | x ∈ U i} = (σ : Set (Fin n)) → σ ∈ C) ∧
      ∀ c ∈ C, c.Nonempty → ∃ x, {i | x ∈ U i} = (c : Set (Fin n)) := by
  classical
  -- a radius for which the balls around the points `p c` are disjoint and lie in the sets `H j`
  obtain ⟨δ, hδ0, hδ1, hδd, hδH⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      (∀ c c', c ≠ c' → 2 * δ < dist (p c) (p c')) ∧
        ∀ c, ∀ j, j ≠ f c → Metric.ball (p c) δ ⊆ H j := by
    have h1 : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < 1 := eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds zero_lt_one)
    have h2 : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ c c', c ≠ c' → 2 * δ < dist (p c) (p c') := by
      refine eventually_all.mpr fun c => eventually_all.mpr fun c' => ?_
      by_cases hcc : c = c'
      · exact Eventually.of_forall fun _ h => absurd hcc h
      · have : 0 < dist (p c) (p c') := dist_pos.mpr fun h => hcc (hp h)
        filter_upwards [eventually_nhdsWithin_of_eventually_nhds
          (eventually_lt_nhds (half_pos this))] with δ hδ _
        linarith
    have h3 : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ c, ∀ j, j ≠ f c → Metric.ball (p c) δ ⊆ H j := by
      refine eventually_all.mpr fun c => eventually_all.mpr fun j => ?_
      by_cases hj : j = f c
      · exact Eventually.of_forall fun _ h => absurd hj h
      · obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp (hHo j) _ (hpH c j hj)
        filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hε)]
          with δ hδ _
        exact (Metric.ball_subset_ball hδ.le).trans hsub
    obtain ⟨δ, ⟨h1, h2, h3⟩, h0⟩ := ((h1.and (h2.and h3)).and self_mem_nhdsWithin).exists
    exact ⟨δ, h0, h1, h2, h3⟩
  let t : ℝ := 1 - δ ^ 2 / 4
  -- the cap at `p c` lies in the ball of radius `δ` around `p c`
  have hcap : ∀ c x, ‖x‖ < 1 → t ≤ inner ℝ (p c) x → x ∈ Metric.ball (p c) δ := by
    intro c x hx ht
    rw [Metric.mem_ball, dist_eq_norm]
    refine lt_of_pow_lt_pow_left₀ 2 hδ0.le ?_
    rw [norm_sub_sq_real, real_inner_comm, hp1]
    have h1 : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
    have h2 : 0 < δ ^ 2 := by positivity
    simp only [t] at ht
    linarith
  let U : Fin n → Set (E d) := fun i => {x | ‖x‖ < 1 ∧ (∀ j, i ∉ M j → x ∈ H j) ∧
    ∀ c : {c // c ∈ C.erase ∅}, i ∉ (c : Finset (Fin n)) → inner ℝ (p c) x < t}
  -- the word of a point outside all caps, and of a point in a cap
  have hout : ∀ x, ‖x‖ < 1 → (∀ c, inner ℝ (p c) x < t) → ∀ i, x ∈ U i ↔
      ∀ j ∈ (Finset.univ.filter fun j => x ∉ H j), i ∈ M j := by
    intro x hx hc i
    simp only [U, mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h j hj => by_contra fun hi => hj (h.2.1 j hi),
      fun h => ⟨hx, fun j hi => by_contra fun hj => hi (h j hj), fun c _ => hc c⟩⟩
  have hin : ∀ c x, ‖x‖ < 1 → t ≤ inner ℝ (p c) x → ∀ i, x ∈ U i ↔
      i ∈ (c : Finset (Fin n)) := by
    intro c x hx hc i
    refine ⟨fun h => by_contra fun hi => absurd (h.2.2 c hi) (not_lt.mpr hc), fun hi =>
      ⟨hx, fun j hj => hδH c j (fun h => hj (h ▸ hf c hi)) (hcap c x hx hc), fun c' hi' => ?_⟩⟩
    by_contra! hc'
    have hne : c ≠ c' := fun h => hi' (h ▸ hi)
    have h1 := Metric.mem_ball'.mp (hcap c x hx hc)
    have h2 := Metric.mem_ball.mp (hcap c' x hx hc')
    have := dist_triangle (p c) x (p c')
    linarith [hδd c c' hne]
  refine ⟨U, fun i => ⟨?_, ?_, fun x hx => hx.1⟩, fun x σ hσ => ?_, fun c hc hne => ?_⟩
  · have : U i = Metric.ball 0 1 ∩ ((⋂ j, {x | i ∉ M j → x ∈ H j}) ∩
        ⋂ c : {c // c ∈ C.erase ∅}, {x | i ∉ (c : Finset (Fin n)) → inner ℝ (p c) x < t}) := by
      ext x; simp [U]
    rw [this]
    refine Metric.isOpen_ball.inter (IsOpen.inter (isOpen_iInter_of_finite fun j => ?_)
      (isOpen_iInter_of_finite fun c => ?_))
    · by_cases h : i ∈ M j
      · simp [h]
      · simpa [h] using hHo j
    · by_cases h : i ∈ (c : Finset (Fin n))
      · simp [h]
      · simpa [h] using isOpen_lt (by fun_prop) continuous_const
  · have : U i = Metric.ball 0 1 ∩ ((⋂ j, {x | i ∉ M j → x ∈ H j}) ∩
        ⋂ c : {c // c ∈ C.erase ∅}, {x | i ∉ (c : Finset (Fin n)) → inner ℝ (p c) x < t}) := by
      ext x; simp [U]
    rw [this]
    refine (convex_ball _ _).inter (Convex.inter (convex_iInter fun j => ?_)
      (convex_iInter fun c => ?_))
    · by_cases h : i ∈ M j
      · simp [h, convex_univ]
      · simpa [h] using hHc j
    · by_cases h : i ∈ (c : Finset (Fin n))
      · simp [h, convex_univ]
      · simpa [h] using convex_halfSpace_lt (innerₛₗ ℝ (p c)).isLinear t
  · have hσ' : ∀ i, x ∈ U i ↔ i ∈ σ := fun i => Set.ext_iff.mp hσ i
    by_cases hx : ‖x‖ < 1
    · by_cases hc : ∀ c, inner ℝ (p c) x < t
      · obtain ⟨j, hj⟩ := hcov x hx
        exact hM _ ⟨j, by simp [hj]⟩ σ fun i => (hσ' i).symm.trans (hout x hx hc i)
      · push Not at hc
        obtain ⟨c, hc⟩ := hc
        have : (c : Finset (Fin n)) = σ :=
          Finset.ext fun i => (hin c x hx hc i).symm.trans (hσ' i)
        exact this ▸ Finset.mem_of_mem_erase c.2
    · have : σ = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => hx ((hσ' i).mpr hi).1
      exact this ▸ h0
  · let c' : {c // c ∈ C.erase ∅} := ⟨c, Finset.mem_erase.mpr ⟨hne.ne_empty, hc⟩⟩
    have hδ2 : 0 < δ ^ 2 := by positivity
    have hδ3 : δ ^ 2 < 1 := by nlinarith
    refine ⟨(1 - δ ^ 2 / 8) • p c', Set.ext fun i => hin c' _ ?_ ?_ i⟩
    · rw [norm_smul, hp1, mul_one, Real.norm_of_nonneg (by linarith)]
      linarith
    · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hp1]
      simp only [t]
      linarith

/-- Open convex sets whose code is `C` up to the empty word give a realization of `C`, if `C`
contains the empty word and some point lies in none of the sets. -/
def realizationOfFields {C : Code n} (U : Fin n → Set (E d))
    (hout : ∃ x, ∀ i, x ∉ U i)
    (h1 : ∀ x, ∀ σ : Finset (Fin n), {i | x ∈ U i} = (σ : Set (Fin n)) → σ ∈ C)
    (h2 : ∀ c ∈ C, c.Nonempty → ∃ x, {i | x ∈ U i} = (c : Set (Fin n))) : Realization C d where
  X := Set.univ
  U := U
  subset _ := Set.subset_univ _
  code σ := by
    refine ⟨fun hσ => ?_, fun ⟨x, _, hx⟩ => h1 x σ hx⟩
    rcases σ.eq_empty_or_nonempty with rfl | hne
    · obtain ⟨x, hx⟩ := hout
      exact ⟨x, trivial, by ext i; simp [hx i]⟩
    · obtain ⟨x, hx⟩ := h2 σ hσ hne
      exact ⟨x, trivial, hx⟩

end Caps

/-! ### Convexity of max intersection-complete codes -/

section Convexity

variable {n : ℕ}

/-- A family of `k ≥ 1` facets of the complex of a max intersection-complete code: open convex
subsets of the unit ball of `ℝ^{k+1}` whose code is `C`. The half-space `H_j` consists of the
points whose `j`-th coordinate is smaller than the mean of the first `k` coordinates. -/
theorem exists_fields_of_facets {C : Code n} {k : ℕ} (hk : 0 < k) (M : Fin k → Finset (Fin n))
    (hM : ∀ S : Finset (Fin k), S.Nonempty → ∀ σ : Finset (Fin n),
      (∀ i, i ∈ σ ↔ ∀ j ∈ S, i ∈ M j) → σ ∈ C)
    (h0 : ∅ ∈ C) (hsub : ∀ c ∈ C, c.Nonempty → ∃ j, c ⊆ M j) :
    ∃ U : Fin n → Set (E (k + 1)),
      (∀ i, IsOpen (U i) ∧ Convex ℝ (U i) ∧ ∀ x ∈ U i, ‖x‖ < 1) ∧
      (∀ x, ∀ σ : Finset (Fin n), {i | x ∈ U i} = (σ : Set (Fin n)) → σ ∈ C) ∧
      ∀ c ∈ C, c.Nonempty → ∃ x, {i | x ∈ U i} = (c : Set (Fin n)) := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  choose f hf using fun c : {c // c ∈ C.erase ∅} => hsub c (Finset.mem_of_mem_erase c.2)
    (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase c.2))
  -- distinct positive heights for the points of the sphere
  let e := Finset.equivFin (C.erase ∅)
  let q : {c // c ∈ C.erase ∅} → E (k + 1) := fun c =>
    WithLp.toLp 2 (Fin.snoc (fun j => if j = f c then 1 else 0) ((e c : ℕ) : ℝ))
  have hqj : ∀ c (j : Fin k), q c j.castSucc = if j = f c then 1 else 0 := fun c j => by
    simp [q]
  have hql : ∀ c, q c (Fin.last k) = ((e c : ℕ) : ℝ) := fun c => by simp [q]
  have hq0 : ∀ c, 0 < ‖q c‖ := fun c => norm_pos_iff.mpr fun h => by
    have := hqj c (f c)
    rw [h] at this
    simp at this
  have hpj : ∀ c j, (‖q c‖⁻¹ • q c) j = ‖q c‖⁻¹ * q c j := fun c j => rfl
  refine exists_capFields M (fun j => {x | (k : ℝ) * x j.castSucc < ∑ l : Fin k, x l.castSucc})
    (fun j => isOpen_lt (by fun_prop) (by fun_prop)) (fun j => ?_) (fun x _ => ?_) hM h0
    (fun c => ‖q c‖⁻¹ • q c) (fun c c' h => ?_) (fun c => ?_) f hf fun c j hj => ?_
  · intro x hx y hy a b ha hb hab
    simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum] at *
    rcases ha.eq_or_lt with rfl | ha'
    · obtain rfl : b = 1 := by linarith
      linarith
    · nlinarith [mul_lt_mul_of_pos_left hx ha', mul_le_mul_of_nonneg_left hy.le hb]
  · by_contra! h
    have : ∑ j : Fin k, (k : ℝ) * x j.castSucc < ∑ _j : Fin k, ∑ l : Fin k, x l.castSucc :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => h j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum] at this
    exact lt_irrefl _ this
  · have hj : f c = f c' := by
      by_contra hne
      have := congrArg (fun x : E (k + 1) => x (f c).castSucc) h
      simp only [hpj, hqj, hne, ite_true, ite_false, mul_one, mul_zero] at this
      exact (inv_pos.mpr (hq0 c)).ne' this
    have h1 := congrArg (fun x : E (k + 1) => x (f c).castSucc) h
    have h2 := congrArg (fun x : E (k + 1) => x (Fin.last k)) h
    simp only [hpj, hqj, hql, ← hj, ite_true, mul_one] at h1 h2
    rw [h1] at h2
    have := mul_left_cancel₀ (inv_pos.mpr (hq0 c')).ne' h2
    exact e.injective (Fin.ext (by exact_mod_cast this))
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hq0 c).ne']
  · have hsum : ∑ l : Fin k, (if l = f c then (1 : ℝ) else 0) = 1 := by simp
    simp only [mem_ofPred_eq, hpj, hqj, hj, ite_false, mul_zero, ← Finset.mul_sum, hsum, mul_one]
    exact inv_pos.mpr (hq0 c)

/-- A max intersection-complete code whose complex has `k ≥ 1` facets has a realization by open
convex sets in `ℝ^{k+1}`. The case `k = 1` is **Lemma 2.5 of arXiv:1508.00150**: a code with a
unique maximal codeword is convex in the plane. -/
theorem Code.IsMaxInterComplete.exists_realization {C : Code n} (hC : C.IsMaxInterComplete)
    {k : ℕ} (hk : 0 < k) (hcard : {F | IsFacet C.complex F}.ncard = k) :
    ∃ R : Realization C (k + 1), ∀ i, IsOpen (R.U i) ∧ Convex ℝ (R.U i) := by
  classical
  have h0 : ∅ ∈ C := hC (Or.inl rfl)
  let Φ : Finset (Finset (Fin n)) := Finset.univ.filter fun F => IsFacet C.complex F
  have hΦ : Φ.card = k := by
    rw [← hcard, ← Set.ncard_coe_finset]
    congr
    ext F
    simp [Φ]
  let e : Fin k ≃ {F // F ∈ Φ} := (Finset.equivFinOfCardEq hΦ).symm
  have hM : ∀ j, IsFacet C.complex (e j) := fun j => (Finset.mem_filter.mp (e j).2).2
  obtain ⟨U, hU, h1, h2⟩ := exists_fields_of_facets hk (fun j => (e j : Finset (Fin n)))
    (fun S hS σ hσ => hC (Or.inr ⟨S.image fun j => (e j : Finset (Fin n)), hS.image _,
      by simp only [Finset.mem_image]; rintro F ⟨j, -, rfl⟩; exact hM j, by simpa using hσ⟩)) h0
    fun c hc hne => by
      obtain ⟨F, hF, hcF⟩ := exists_isFacet_superset
        (Code.mem_complex.mpr ⟨hne, c, hc, subset_rfl⟩)
      exact ⟨e.symm ⟨F, by simp [Φ, hF]⟩, by simpa using hcF⟩
  refine ⟨realizationOfFields U ⟨EuclideanSpace.single 0 1, fun i hi => ?_⟩ h1 h2,
    fun i => ⟨(hU i).1, (hU i).2.1⟩⟩
  have := (hU i).2.2 _ hi
  simp at this

/-- **Proposition 1.8 of arXiv:1508.00150**, due to J. Cruz, C. Giusti, V. Itskov and W. Kronholm.
Max intersection-complete codes are convex. -/
theorem Code.IsMaxInterComplete.isConvex {C : Code n} (hC : C.IsMaxInterComplete) :
    C.IsConvex := by
  rcases Nat.eq_zero_or_pos {F | IsFacet C.complex F}.ncard with h | h
  · have hC0 : ∀ σ ∈ C, σ = ∅ := fun σ hσ => by
      by_contra hne
      obtain ⟨F, hF, -⟩ := exists_isFacet_superset
        (Code.mem_complex.mpr ⟨Finset.nonempty_iff_ne_empty.mpr hne, σ, hσ, subset_rfl⟩)
      exact Set.notMem_empty F (((Set.ncard_eq_zero (Set.toFinite _)).mp h) ▸ hF)
    refine ⟨0, ⟨Set.univ, fun _ => ∅, fun _ => Set.empty_subset _, fun σ => ⟨fun hσ => ?_, ?_⟩⟩,
      fun _ => ⟨isOpen_empty, convex_empty⟩⟩
    · exact ⟨0, trivial, by simp [hC0 σ hσ]⟩
    · rintro ⟨x, -, hx⟩
      have : (σ : Set (Fin n)) = ∅ := by rw [← hx]; simp
      exact Finset.coe_eq_empty.mp this ▸ hC (Or.inl rfl)
  · exact ⟨_, hC.exists_realization h rfl⟩

/-- **Lemma 2.5 of arXiv:1508.00150.** A code that contains the empty word and has a unique maximal
codeword is convex in the plane. -/
theorem exists_realization_two {C : Code n} (h0 : ∅ ∈ C) {ρ : Finset (Fin n)} (hρ : ρ ∈ C)
    (hmax : ∀ c ∈ C, c ⊆ ρ) :
    ∃ R : Realization C 2, ∀ i, IsOpen (R.U i) ∧ Convex ℝ (R.U i) := by
  obtain ⟨U, hU, h1, h2⟩ := exists_fields_of_facets (C := C) zero_lt_one (fun _ => ρ)
    (fun S ⟨j, hj⟩ σ hσ => by
      have : σ = ρ := Finset.ext fun i => (hσ i).trans ⟨fun h => h j hj, fun h _ _ => h⟩
      exact this ▸ hρ) h0 fun c hc _ => ⟨0, hmax c hc⟩
  refine ⟨realizationOfFields U ⟨EuclideanSpace.single 0 1, fun i hi => ?_⟩ h1 h2,
    fun i => ⟨(hU i).1, (hU i).2.1⟩⟩
  have := (hU i).2.2 _ hi
  simp at this

end Convexity

/-! ### Codes with pairwise disjoint maximal codewords -/

section Disjoint

variable {n : ℕ}

/-- **Proposition 2.6 of arXiv:1508.00150.** A code that contains the empty word and whose complex
has pairwise disjoint facets is convex in the plane. -/
theorem exists_realization_two_of_disjoint {C : Code n} (h0 : ∅ ∈ C)
    (hdisj : ∀ F G, IsFacet C.complex F → IsFacet C.complex G → F ≠ G → Disjoint F G) :
    ∃ R : Realization C 2, ∀ i, IsOpen (R.U i) ∧ Convex ℝ (R.U i) := by
  classical
  let ι := {F // IsFacet C.complex F}
  -- open convex sets in the unit disk for every facet
  have hloc : ∀ F : ι, ∃ U : Fin n → Set (E 2),
      (∀ i, IsOpen (U i) ∧ Convex ℝ (U i) ∧ ∀ x ∈ U i, ‖x‖ < 1) ∧
      (∀ x, ∀ σ : Finset (Fin n), {i | x ∈ U i} = (σ : Set (Fin n)) →
        σ ∈ C.filter (· ⊆ F.1)) ∧
      ∀ c ∈ C.filter (· ⊆ F.1), c.Nonempty → ∃ x, {i | x ∈ U i} = (c : Set (Fin n)) := by
    intro F
    refine exists_fields_of_facets zero_lt_one (fun _ => F.1) (fun S ⟨j, hj⟩ σ hσ => ?_)
      (by simpa using h0) fun c hc _ => ⟨0, (Finset.mem_filter.mp hc).2⟩
    have : σ = F.1 := Finset.ext fun i => (hσ i).trans ⟨fun h => h j hj, fun h _ _ => h⟩
    rw [this, Finset.mem_filter]
    exact ⟨(mem_and_maximal_of_isFacet F.2).1, subset_rfl⟩
  choose U hU h1 h2 using hloc
  -- the disks are translated to disjoint positions
  let e := Fintype.equivFin ι
  let z : ι → E 2 := fun F => EuclideanSpace.single 0 (2 * ((e F : ℕ) : ℝ))
  have hz : ∀ F G : ι, F ≠ G → 2 ≤ ‖z F - z G‖ := by
    intro F G hFG
    have hne : ((e F : ℕ) : ℤ) - (e G : ℕ) ≠ 0 := fun h =>
      hFG (e.injective (Fin.ext (by omega)))
    have h1 : (1 : ℝ) ≤ |((e F : ℕ) : ℝ) - (e G : ℕ)| := by
      exact_mod_cast Int.one_le_abs hne
    have h2 : z F - z G = EuclideanSpace.single 0 (2 * (((e F : ℕ) : ℝ) - (e G : ℕ))) := by
      ext j
      fin_cases j <;> simp [z, mul_sub]
    rw [h2, PiLp.norm_single, Real.norm_eq_abs, abs_mul, abs_two]
    linarith
  have hin : ∀ F i x, x ∈ U F i → i ∈ F.1 := by
    intro F i x hx
    have := (Finset.mem_filter.mp (h1 F x (univ.filter fun i => x ∈ U F i) (by simp))).2
    exact this (by simpa using hx)
  let V : Fin n → Set (E 2) := fun i => {x | ∃ F, x - z F ∈ U F i}
  -- the fields that contain a point of the disk of `F` belong to `F`
  have hV : ∀ F x, ‖x - z F‖ < 1 → ∀ i, x ∈ V i ↔ x - z F ∈ U F i := by
    refine fun F x hx i => ⟨fun ⟨G, hG⟩ => ?_, fun h => ⟨F, h⟩⟩
    by_cases hFG : F = G
    · exact hFG ▸ hG
    · have h3 := hz F G hFG
      have h4 := (hU G i).2.2 _ hG
      have h5 : z F - z G = (x - z G) - (x - z F) := by abel
      rw [h5] at h3
      linarith [norm_sub_le (x - z G) (x - z F)]
  have hVi : ∀ F : ι, ∀ i ∈ F.1, V i = (fun x => x - z F) ⁻¹' U F i := by
    refine fun F i hi => Subset.antisymm (fun x ⟨G, hG⟩ => ?_) fun x hx => ⟨F, hx⟩
    have : F = G := by
      by_contra hFG
      exact Finset.disjoint_left.mp (hdisj _ _ F.2 G.2 fun h => hFG (Subtype.ext h)) hi
        (hin G i _ hG)
    exact this ▸ hG
  have hbd : ∃ x : E 2, ∀ i, x ∉ V i := by
    refine ⟨EuclideanSpace.single 1 1, fun i ⟨F, hF⟩ => ?_⟩
    have h3 := (hU F i).2.2 _ hF
    have h4 := (PiLp.norm_apply_le (EuclideanSpace.single 1 1 - z F) 1).trans_lt h3
    simp [z] at h4
  refine ⟨realizationOfFields V hbd (fun x σ hσ => ?_) fun c hc hne => ?_, fun i => ?_⟩
  · by_cases hx : ∃ F, ‖x - z F‖ < 1
    · obtain ⟨F, hF⟩ := hx
      refine (Finset.mem_filter.mp (h1 F (x - z F) σ ?_)).1
      rw [← hσ]
      exact Set.ext fun i => (hV F x hF i).symm
    · have : σ = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => by
        have : x ∈ V i := by rw [← Finset.mem_coe, ← hσ] at hi; exact hi
        obtain ⟨F, hF⟩ := this
        exact hx ⟨F, (hU F i).2.2 _ hF⟩
      exact this ▸ h0
  · obtain ⟨F, hF, hcF⟩ := exists_isFacet_superset
      (Code.mem_complex.mpr ⟨hne, c, hc, subset_rfl⟩)
    obtain ⟨x, hx⟩ := h2 ⟨F, hF⟩ c (Finset.mem_filter.mpr ⟨hc, hcF⟩) hne
    obtain ⟨i, hi⟩ := hne
    have hxi : x ∈ U ⟨F, hF⟩ i := by rw [← Finset.mem_coe, ← hx] at hi; exact hi
    refine ⟨x + z ⟨F, hF⟩, ?_⟩
    rw [← hx]
    ext j
    have := hV ⟨F, hF⟩ (x + z ⟨F, hF⟩) (by simpa using (hU _ i).2.2 _ hxi) j
    simpa using this
  · change IsOpen (V i) ∧ Convex ℝ (V i)
    by_cases h : ∃ F : ι, i ∈ F.1
    · obtain ⟨F, hF⟩ := h
      rw [hVi F i hF]
      refine ⟨(hU F i).1.preimage (by fun_prop), ?_⟩
      have : (fun x => x - z F) ⁻¹' U F i = (fun x => x + -z F) ⁻¹' U F i := by
        simp only [sub_eq_add_neg]
      rw [this]
      exact (hU F i).2.1.translate_preimage_left _
    · have : V i = ∅ := Set.eq_empty_of_forall_notMem fun x ⟨F, hF⟩ => h ⟨F, hin F i _ hF⟩
      rw [this]
      exact ⟨isOpen_empty, convex_empty⟩

end Disjoint

/-! ### At most four neurons -/

section FourNeurons

/-- A contractible complex on at most three vertices is a cone. -/
theorem exists_isCone_of_isContractible {ι : Type*} [Finite ι] [LinearOrder ι]
    {L : _root_.PreAbstractSimplicialComplex ι} {V : Finset ι} (hV : V.card ≤ 3)
    (hL : ∀ ρ ∈ L, ρ ⊆ V) (hc : IsContractible L) : ∃ v, IsCone L v := by
  classical
  by_cases hVL : V ∈ L
  · obtain ⟨v, hv⟩ := (L.isRelLowerSet_faces hVL).1
    have hsub : ∀ ρ ⊆ V, ρ.Nonempty → ρ ∈ L := fun ρ h hne =>
      (L.isRelLowerSet_faces hVL).2 h hne
    exact ⟨v, hsub _ (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v),
      fun ρ hρ => hsub _ (Finset.insert_subset hv (hL ρ hρ)) (Finset.insert_nonempty _ _)⟩
  have := contractibleSpace_toCx hc
  -- every vertex has a neighbour if there is a second vertex
  have hnb : ∀ a b, {a} ∈ L → {b} ∈ L → a ≠ b → ∃ c, c ≠ a ∧ {c, a} ∈ L := by
    intro a b ha hb hab
    obtain ⟨-, hedge, -⟩ := bfsParent_spec (edgeReachable_of_contractible (PreCx.toCx L)
      ⟨b, hb⟩ ⟨a, ha⟩) fun h => hab (congrArg Subtype.val h)
    exact ⟨_, fun h => bfsParent_ne (edgeReachable_of_contractible (PreCx.toCx L)
      ⟨b, hb⟩ ⟨a, ha⟩) (fun h => hab (congrArg Subtype.val h)) (Subtype.ext h),
      pair_mem_of_isEdge_toCx hedge⟩
  have hvert : ∀ {a ρ}, ρ ∈ L → a ∈ ρ → {a} ∈ L := fun hρ ha =>
    (L.isRelLowerSet_faces hρ).2 (Finset.singleton_subset_iff.mpr ha) (Finset.singleton_nonempty _)
  have hvV : ∀ {a}, {a} ∈ L → a ∈ V := fun ha => Finset.singleton_subset_iff.mp (hL _ ha)
  -- some vertex is adjacent to all others
  obtain ⟨d, hd, hadj⟩ : ∃ d, {d} ∈ L ∧ ∀ x, {x} ∈ L → x ≠ d → {d, x} ∈ L := by
    obtain ⟨⟨a, ha⟩⟩ : Nonempty {x : ι // {x} ∈ L} :=
      ⟨VertexComponents.supportVertex (PreCx.toCx L)
        (Classical.arbitrary (PreCx.toCx L).Realization)⟩
    by_cases h : ∀ x, {x} ∈ L → x ≠ a → {a, x} ∈ L
    · exact ⟨a, ha, h⟩
    push Not at h
    obtain ⟨b, hb, hba, hab⟩ := h
    obtain ⟨c, hca, hc⟩ := hnb a b ha hb hba.symm
    obtain ⟨c', hcb, hc'⟩ := hnb b a hb ha hba
    have hcb' : c ≠ b := fun h => hab (Finset.pair_comm b a ▸ h ▸ hc)
    have hca' : c' ≠ a := fun h => hab (h ▸ hc')
    have h3 : ({a, b, c} : Finset ι).card = 3 :=
      Finset.card_eq_three.mpr ⟨a, b, c, hba.symm, hca.symm, hcb'.symm, rfl⟩
    have hVe : ({a, b, c} : Finset ι) = V := Finset.eq_of_subset_of_card_le
      (by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        exacts [hvV ha, hvV hb, hvV (hvert hc (Finset.mem_insert_self _ _))]) (h3 ▸ hV)
    have hmem : ∀ x, {x} ∈ L → x = a ∨ x = b ∨ x = c := fun x hx => by
      simpa [← hVe] using hvV hx
    have hcc : c' = c := ((hmem c' (hvert hc' (Finset.mem_insert_self _ _))).resolve_left
      hca').resolve_left hcb
    refine ⟨c, hvert hc (Finset.mem_insert_self _ _), fun x hx hxc => ?_⟩
    rcases hmem x hx with rfl | rfl | rfl
    exacts [hc, hcc ▸ hc', absurd rfl hxc]
  refine ⟨d, hd, fun ρ hρ => ?_⟩
  by_contra hins
  -- otherwise the complex is the boundary of a triangle
  have hdρ : d ∉ ρ := fun h => hins (by rwa [Finset.insert_eq_of_mem h])
  have hρ2 : 2 ≤ ρ.card := by
    by_contra! hlt
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp
      (le_antisymm (Nat.lt_succ_iff.mp hlt) (L.isRelLowerSet_faces hρ).1.card_pos)
    exact hins (hadj x hρ fun h => hdρ (by simp [h]))
  have hVe : insert d ρ = V := Finset.eq_of_subset_of_card_le
    (Finset.insert_subset (hvV hd) (hL ρ hρ)) (by
      rw [Finset.card_insert_of_notMem hdρ]; omega)
  have hV3 : V.card = 1 + 2 := by
    have := Finset.card_insert_of_notMem hdρ
    rw [hVe] at this
    omega
  have hρ2' : ρ.card = 2 := by
    have := Finset.card_insert_of_notMem hdρ
    rw [hVe] at this
    omega
  have hLe : L = simplexBoundary V := by
    refine SetLike.ext fun τ => ?_
    rw [mem_simplexBoundary]
    refine ⟨fun hτ => ⟨(L.isRelLowerSet_faces hτ).1, Finset.ssubset_iff_subset_ne.mpr
      ⟨hL τ hτ, fun h => hVL (h ▸ hτ)⟩⟩, fun ⟨hne, hss⟩ => ?_⟩
    by_cases hdτ : d ∈ τ
    · have hτ2 := Finset.card_lt_card hss
      have he : insert d (τ.erase d) = τ := Finset.insert_erase hdτ
      have hcard := Finset.card_erase_add_one hdτ
      have hle : (τ.erase d).card ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h | h
      · rw [Finset.card_eq_zero.mp h] at he
        exact he ▸ hd
      · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h
        have hxτ : x ∈ τ.erase d := by simp [hx]
        obtain ⟨hxd, hxτ'⟩ := Finset.mem_erase.mp hxτ
        have hxρ : x ∈ ρ := by
          have := hss.1 hxτ'
          rw [← hVe] at this
          exact (Finset.mem_insert.mp this).resolve_left hxd
        rw [← he, hx]
        exact hadj x (hvert hρ hxρ) hxd
    · refine (L.isRelLowerSet_faces hρ).2 (fun x hx => ?_) hne
      have := hss.1 hx
      rw [← hVe] at this
      exact (Finset.mem_insert.mp this).resolve_left fun h => hdτ (h ▸ hx)
  rw [hLe] at hc
  exact (isCombinatorialSphere_simplexBoundary hV3).not_contractibleSpace (A := ⊤) (le_top _) hc

variable {n : ℕ}

/-- On at most four vertices, every nonempty intersection of facets is a mandatory face. With
`minimumCode_subset_maxIntersections` this is the equality `C_min(Δ) = F_∩(Δ)` in the proof of the
first lemma on four neurons of the supplement of arXiv:1508.00150. -/
theorem minimumCode_eq_maxIntersections (hn : n ≤ 4)
    (K : _root_.PreAbstractSimplicialComplex (Fin n)) :
    (minimumCode K : Set (Finset (Fin n))) = maxIntersections K := by
  classical
  refine (minimumCode_subset_maxIntersections K).antisymm ?_
  rintro σ (rfl | ⟨S, ⟨F, hF⟩, hS, hσ⟩)
  · exact empty_mem_minimumCode K
  rcases σ.eq_empty_or_nonempty with rfl | hne
  · exact empty_mem_minimumCode K
  have hsub : ∀ G ∈ S, σ ⊆ G := fun G hG i hi => (hσ i).mp hi G hG
  have hσK : σ ∈ K := (K.isRelLowerSet_faces (hS F hF).1).2 (hsub F hF) hne
  refine mem_minimumCode.mpr (Or.inr ⟨hσK, fun hc => ?_⟩)
  obtain ⟨v, hv, hcone⟩ := exists_isCone_of_isContractible (V := univ \ σ)
    (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ σ), Finset.card_univ,
          Fintype.card_fin]
        have := hne.card_pos
        omega)
    (fun ρ hρ x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,
      Finset.disjoint_left.mp (mem_link.mp hρ).2.1 hx⟩) hc
  have hvσ : v ∉ σ := Finset.disjoint_singleton_left.mp (mem_link.mp hv).2.1
  -- a cone point lies in every facet that contains `σ`
  refine hvσ ((hσ v).mpr fun G hG => ?_)
  have hGK := (hS G hG).1
  have hu : insert v G ∈ K := by
    by_cases hGσ : G ⊆ σ
    · have : G = σ := hGσ.antisymm (hsub G hG)
      have h := (mem_link.mp hv).2.2
      rwa [this, Finset.insert_eq]
    · have hne' : (G \ σ).Nonempty := Finset.sdiff_nonempty.mpr hGσ
      have hmem : G \ σ ∈ link K σ := mem_link.mpr
        ⟨(K.isRelLowerSet_faces hGK).2 Finset.sdiff_subset hne', Finset.sdiff_disjoint, by
          rwa [Finset.sdiff_union_of_subset (hsub G hG)]⟩
      have h := (mem_link.mp (hcone hmem)).2.2
      rwa [Finset.insert_union, Finset.sdiff_union_of_subset (hsub G hG)] at h
  have := (hS G hG).2 hu (Finset.subset_insert v G)
  exact this ▸ Finset.mem_insert_self v G

/-- If every intersection of facets is a word of the minimum code of the complex, then a code that
contains the empty word is convex if and only if it is max intersection-complete. This is the last
proposition of Text S1 in the supplement of arXiv:1508.00150. -/
theorem isConvex_iff_of_minimumCode_eq {C : Code n} (h0 : ∅ ∈ C)
    (h : (minimumCode C.complex : Set (Finset (Fin n))) = maxIntersections C.complex) :
    C.IsConvex ↔ C.IsMaxInterComplete := by
  refine ⟨fun hC => ?_, fun hC => hC.isConvex⟩
  rw [Code.IsMaxInterComplete, ← h]
  exact Finset.coe_subset.mpr ((minimumCode_spec h0 rfl).mp hC.locallyGood)

/-- **Proposition 1.7 of arXiv:1508.00150.** A code on at most four neurons that contains the empty
word is convex if and only if it is max intersection-complete. -/
theorem isConvex_iff_isMaxInterComplete (hn : n ≤ 4) {C : Code n} (h0 : ∅ ∈ C) :
    C.IsConvex ↔ C.IsMaxInterComplete :=
  isConvex_iff_of_minimumCode_eq h0 (minimumCode_eq_maxIntersections hn _)

/-- A code on at most four neurons that contains the empty word is locally good if and only if it
is max intersection-complete. -/
theorem locallyGood_iff_isMaxInterComplete (hn : n ≤ 4) {C : Code n} (h0 : ∅ ∈ C) :
    C.LocallyGood ↔ C.IsMaxInterComplete := by
  rw [minimumCode_spec h0 rfl, Code.IsMaxInterComplete, ← minimumCode_eq_maxIntersections hn,
    Finset.coe_subset]

end FourNeurons

/-! ### A lower bound for the dimension -/

/-- After the proposition on `k`-dimensional faces in Text S3 of the supplement of
arXiv:1508.00150. If every set of `k + 1 ≤ n` neurons lies in a codeword and the full word does
not belong to the code, then a realization by convex sets has dimension greater than `k`. If the
full word belongs to the code, then the code is convex in the plane by `exists_realization_two`. -/
theorem lt_of_isConvexRealizable {n k d : ℕ} {C : Code n} (hk : k < n)
    (hC : ∀ σ : Finset (Fin n), σ.card = k + 1 → ∃ c ∈ C, σ ⊆ c) (huniv : Finset.univ ∉ C)
    (h : C.IsConvexRealizable d) : k < d := by
  by_contra! hle
  obtain ⟨R, hR⟩ := h
  have hne : (⋂ i ∈ (Finset.univ : Finset (Fin n)), R.U i).Nonempty := by
    refine Convex.helly_theorem (𝕜 := ℝ) (by simp; omega) (fun i _ => hR i) fun I _ hI => ?_
    rw [finrank_euclideanSpace_fin] at hI
    obtain ⟨J, hIJ, -, hJ⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ I)
      (n := k + 1) (by omega) (by simp; omega)
    obtain ⟨c, hc, hJc⟩ := hC J hJ
    obtain ⟨x, -, hx⟩ := R.exists_codeAt_eq hc
    exact ⟨x, mem_iInter₂.mpr fun i hi => R.mem_codeAt.mp (hx ▸ hJc (hIJ hi))⟩
  obtain ⟨x, hx⟩ := hne
  have hxU : ∀ i, x ∈ R.U i := fun i => mem_iInter₂.mp hx i (Finset.mem_univ i)
  have hcode : R.codeAt x = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun i => R.mem_codeAt.mpr (hxU i)
  exact huniv (hcode ▸ R.codeAt_mem (R.subset ⟨0, by omega⟩ (hxU _)))

end NeuralCodes
