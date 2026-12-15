module

public import FanCovering.Colorful
public import FanCovering.Cyclic
public import TopComb.AntipodalCoincidence.Rainbow

@[expose] public section

/-!
# Colorful corollaries: Corollaries 3.1–3.3

* `corollary_3_1` (**colorful Fan theorem**): Theorem 2.6 with the points on the moment curve,
  whose Radon pairs alternate along the curve (`TopComb.MomentCurve.exists_strictMono_alternating`).
* `corollary_3_2`: `Sᵈ` is the equator of `S^{d+1}`; the cones `B_i^{(j)}` over the sets `A_i^{(j)}`
  with apex the north pole (`cone`) satisfy the hypotheses of Corollary 3.1, and since both signs
  occur, the point of Corollary 3.1 lies on the equator.
* `corollary_3_3`: the printed statement for `d ≥ 1`, from the rainbow points of cross-disjoint
  coverings in the library (`TopComb.AntipodalCoincidence.exists_rainbow`, by the antipodal
  coincidence theorem for maps of spheres into complexes) with the `d + 3` colors. It does not
  hold for `d = 0` (`corollary_3_3_zero`).
* `corollary_3_3_signed`: the signed pattern of the paper's argument, Corollary 3.1 on `S^{d+2}`
  for the cones over `B_i^{(j)}` and over `−B_i^{(j)}` (`doubleFamily`, through
  `corollary_3_2_alternating` on `S^{d+1}`), and the same argument twice.
-/

noncomputable section

open Set TopComb TopComb.Examples

namespace FanCovering

variable {M : ℕ}

private theorem corollary_3_1_succ {e : ℕ} (A : Fin (e + 2) → Fin (M + 1) → Set (Sphere (e + 1)))
    (hA : ∀ j i, IsClosed (A j i)) (hcov : ∀ j y, ∃ i, y ∈ A j i ∨ -y ∈ A j i)
    (hC : CrossDisjoint A) :
    ∃ i : Fin (e + 2) → Fin (M + 1), StrictMono i ∧ ∃ π : Equiv.Perm (Fin (e + 2)),
      ∃ y, ∀ k : Fin (e + 2), (if Even (k : ℕ) then -y else y) ∈ A (π k) (i k) := by
  classical
  obtain ⟨S, T, hST, hmeet, π, hπ, y, hyS, hyT⟩ :=
    theorem_2_6_eq A hA hcov hC fun i => MomentCurve.point e ((i : ℕ) : ℝ)
  obtain ⟨i, hmono, halt⟩ := exists_strictMono_alternating_index hST hmeet
  have hiST : ∀ k, i k ∈ S ∪ T := fun k => by
    rcases halt with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> by_cases hk : Even (k : ℕ)
    exacts [Finset.mem_union_left _ (h1 k hk), Finset.mem_union_right _ (h2 k hk),
      Finset.mem_union_right _ (h1 k hk), Finset.mem_union_left _ (h2 k hk)]
  have hinj : Function.Injective fun k => π (i k) := fun a b h =>
    hmono.injective (hπ (Finset.mem_coe.2 (hiST a)) (Finset.mem_coe.2 (hiST b)) h)
  refine ⟨i, hmono, Equiv.ofBijective _ hinj.bijective_of_finite, ?_⟩
  rcases halt with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨-y, fun j => ?_⟩
    by_cases hj : Even (j : ℕ)
    · simp only [hj, ↓reduceIte, neg_neg]; exact hyS _ (h1 j hj)
    · simp only [hj, ↓reduceIte]; exact hyT _ (h2 j hj)
  · refine ⟨y, fun j => ?_⟩
    by_cases hj : Even (j : ℕ)
    · simp only [hj, ↓reduceIte]; exact hyT _ (h1 j hj)
    · simp only [hj, ↓reduceIte]; exact hyS _ (h2 j hj)

/-- **Corollary 3.1 (colorful Fan theorem).** Let `A_1^{(j)}, …, A_m^{(j)} ⊆ Sᵈ`
(`j ∈ [d + 1]`, `m = M + 1`) be closed with `A_i^{(j)} ∩ (−A_i^{(ℓ)}) = ∅` for `j ≠ ℓ`
whose copies `±A_i^{(j)}` cover `Sᵈ` for every `j`. Then there are indices
`i₁ < i₂ < ⋯ < i_{d+1}` and a bijection `π` of `[d + 1]` with
`⋂_{k=1}^{d+1} (−1)ᵏ A_{i_k}^{(π k)} ≠ ∅`. The indices are `i 0 < ⋯ < i d`, and the point `y` of
the intersection satisfies `−y ∈ A_{i k}^{(π k)}` for even `k` and `y ∈ A_{i k}^{(π k)}` for
odd `k`. Corollary 3.1 of arXiv:2509.07247. -/
theorem corollary_3_1 {d : ℕ} (A : Fin (d + 1) → Fin (M + 1) → Set (Sphere d))
    (hA : ∀ j i, IsClosed (A j i)) (hcov : ∀ j y, ∃ i, y ∈ A j i ∨ -y ∈ A j i)
    (hC : CrossDisjoint A) :
    ∃ i : Fin (d + 1) → Fin (M + 1), StrictMono i ∧ ∃ π : Equiv.Perm (Fin (d + 1)),
      ∃ y, ∀ k : Fin (d + 1), (if Even (k : ℕ) then -y else y) ∈ A (π k) (i k) := by
  rcases d with _ | e
  · -- `d = 0`: one covering, one set containing a point or its antipode
    obtain ⟨y⟩ := sphere_nonempty 0
    obtain ⟨i, hi⟩ := hcov 0 y
    refine ⟨fun _ => i, fun a b hab => absurd hab (by simp [Fin.lt_def]), 1, ?_⟩
    rcases hi with hi | hi
    · exact ⟨-y, fun j => by
        rw [Fin.fin_one_eq_zero j]; simpa using hi⟩
    · exact ⟨y, fun j => by
        rw [Fin.fin_one_eq_zero j]; simpa using hi⟩
  · exact corollary_3_1_succ A hA hcov hC

/-! ### Cones over subsets of the sphere -/

/-- The point `(√(1 − s²) a, s)` of `ℝ^{n+2}`. -/
def coneMap {n : ℕ} (a : Sphere n) (s : ℝ) : EuclideanSpace ℝ (Fin (n + 2)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i => √(1 - s ^ 2) * a.1 i) s)

theorem coneMap_last {n : ℕ} (a : Sphere n) (s : ℝ) : coneMap a s (Fin.last _) = s := by
  simp [coneMap]

theorem coneMap_castSucc {n : ℕ} (a : Sphere n) (s : ℝ) (i : Fin (n + 1)) :
    coneMap a s i.castSucc = √(1 - s ^ 2) * a.1 i := by
  simp [coneMap]

theorem sum_sq_sphere {n : ℕ} (a : Sphere n) : ∑ i, a.1 i ^ 2 = 1 := by
  have h := a.2
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq] at h
  have h2 := congrArg (· ^ 2) h
  simp only [Real.norm_eq_abs, sq_abs, one_pow] at h2
  rwa [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)] at h2

theorem coneMap_mem {n : ℕ} (a : Sphere n) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    coneMap a s ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 := by
  have h1 : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]
  simp only [coneMap_last, coneMap_castSucc, Real.norm_eq_abs, sq_abs, mul_pow,
    Real.sq_sqrt h1, ← Finset.mul_sum, sum_sq_sphere, mul_one]
  simp


theorem continuous_coneMap {n : ℕ} : Continuous fun q : Sphere n × ℝ => coneMap q.1 q.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]; fun_prop
  · simp only [Fin.snoc_castSucc]
    have : Continuous fun q : Sphere n × ℝ => q.1.1 j :=
      (continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp
        (continuous_subtype_val.comp continuous_fst))
    exact ((continuous_const.sub (continuous_snd.pow 2)).sqrt).mul this

theorem neg_coneMap {n : ℕ} (a : Sphere n) (s : ℝ) : -coneMap a s = coneMap (-a) (-s) := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [coneMap_last]
  · simp [coneMap_castSucc]

theorem coneMap_zero_injective {n : ℕ} {a b : Sphere n} (h : coneMap a 0 = coneMap b 0) :
    a = b := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  have := congrArg (· i.castSucc) h
  simpa [coneMap_castSucc] using this

/-- The cone over `A ⊆ Sⁿ` with apex the north pole of `S^{n+1}`: the points `(√(1 − s²) a, s)`
with `a ∈ A` and `s ∈ [0, 1]`. -/
def cone {n : ℕ} (A : Set (Sphere n)) : Set (Sphere (n + 1)) :=
  {p | ∃ a ∈ A, ∃ s ∈ Icc (0 : ℝ) 1, p.1 = coneMap a s}

theorem isClosed_cone {n : ℕ} {A : Set (Sphere n)} (hA : IsClosed A) : IsClosed (cone A) := by
  have hK : IsCompact ((fun q : Sphere n × ℝ => coneMap q.1 q.2) '' (A ×ˢ Icc 0 1)) :=
    (hA.isCompact.prod isCompact_Icc).image continuous_coneMap
  convert hK.isClosed.preimage continuous_subtype_val using 1
  ext p
  simp only [cone, mem_ofPred_eq, mem_preimage, mem_image, mem_prod, Prod.exists]
  constructor
  · rintro ⟨a, ha, s, hs, h⟩; exact ⟨a, s, ⟨ha, hs⟩, h.symm⟩
  · rintro ⟨a, s, ⟨ha, hs⟩, h⟩; exact ⟨a, ha, s, hs, h.symm⟩

theorem last_nonneg_of_mem_cone {n : ℕ} {A : Set (Sphere n)} {p : Sphere (n + 1)}
    (hp : p ∈ cone A) : 0 ≤ p.1 (Fin.last _) := by
  obtain ⟨a, -, s, hs, h⟩ := hp
  rw [h, coneMap_last]; exact hs.1

theorem last_mem_Icc {n : ℕ} (p : Sphere (n + 1)) : p.1 (Fin.last _) ∈ Icc (-1 : ℝ) 1 := by
  have h := sum_sq_sphere p
  rw [Fin.sum_univ_castSucc] at h
  have : p.1 (Fin.last _) ^ 2 ≤ 1 := by
    nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (p.1 (Fin.castSucc i))]
  exact ⟨by nlinarith, by nlinarith⟩

/-- Every point of `S^{n+1}` is `(√(1 − s²) a, s)` for its last coordinate `s`. -/
theorem exists_coneMap {n : ℕ} (p : Sphere (n + 1)) :
    ∃ a : Sphere n, p.1 = coneMap a (p.1 (Fin.last _)) := by
  set s := p.1 (Fin.last _)
  let v : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 fun i => p.1 i.castSucc
  have hv : ‖v‖ = √(1 - s ^ 2) := by
    have h := sum_sq_sphere p
    rw [Fin.sum_univ_castSucc] at h
    rw [EuclideanSpace.norm_eq]
    congr 1
    simp only [v, Real.norm_eq_abs, sq_abs]
    linarith
  by_cases h0 : v = 0
  · refine ⟨⟨EuclideanSpace.single 0 1, by simp⟩, PiLp.ext fun i => ?_⟩
    have hs : √(1 - s ^ 2) = 0 := by rw [← hv, h0, norm_zero]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [coneMap_last]
    · rw [coneMap_castSucc, hs, zero_mul]
      exact congrArg (· j) h0
  · have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 h0
    refine ⟨⟨‖v‖⁻¹ • v, by simp [norm_smul, hn]⟩, PiLp.ext fun i => ?_⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [coneMap_last]
    · rw [coneMap_castSucc, ← hv]
      simp only [PiLp.smul_apply, smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]

/-- A point of the cone on the equator comes from a point of `A`. -/
theorem mem_of_mem_cone {n : ℕ} {A : Set (Sphere n)} {p : Sphere (n + 1)} {a : Sphere n}
    (hp : p ∈ cone A) (ha : p.1 = coneMap a 0) : a ∈ A := by
  obtain ⟨b, hb, s, -, h⟩ := hp
  have hs : s = 0 := by
    have := congrArg (· (Fin.last _)) (h.symm.trans ha)
    simpa [coneMap_last] using this
  subst hs
  exact coneMap_zero_injective (h.symm.trans ha) ▸ hb

theorem mem_cone_of {n : ℕ} {A : Set (Sphere n)} {p : Sphere (n + 1)} {a : Sphere n}
    (ha : a ∈ A) (hp : p.1 = coneMap a (p.1 (Fin.last _))) (h0 : 0 ≤ p.1 (Fin.last _)) :
    p ∈ cone A :=
  ⟨a, ha, _, ⟨h0, (last_mem_Icc p).2⟩, hp⟩



/-- The cones `B_i^{(j)}` over closed sets `A_i^{(j)}` that cover `Sᵈ` satisfy the hypotheses of
Theorem 2.6 on `S^{d+1}`. -/
theorem cone_hyp {k d : ℕ} (A : Fin k → Fin (M + 1) → Set (Sphere d))
    (hA : ∀ j i, IsClosed (A j i)) (hcov : ∀ j y, ∃ i, y ∈ A j i) (hC : CrossDisjoint A) :
    (∀ j i, IsClosed (cone (A j i))) ∧ (∀ j p, ∃ i, p ∈ cone (A j i) ∨ -p ∈ cone (A j i)) ∧
      CrossDisjoint fun j i => cone (A j i) := by
  refine ⟨fun j i => isClosed_cone (hA j i), fun j p => ?_, fun i j ℓ hjl p hp hn => ?_⟩
  · obtain ⟨a, ha⟩ := exists_coneMap p
    obtain ⟨b, hb⟩ := exists_coneMap (-p)
    by_cases h0 : 0 ≤ p.1 (Fin.last _)
    · obtain ⟨i, hi⟩ := hcov j a
      exact ⟨i, Or.inl (mem_cone_of hi ha h0)⟩
    · obtain ⟨i, hi⟩ := hcov j b
      refine ⟨i, Or.inr (mem_cone_of hi hb ?_)⟩
      change 0 ≤ -p.1 (Fin.last _)
      linarith
  · have h1 := last_nonneg_of_mem_cone hp
    have h2 := last_nonneg_of_mem_cone hn
    change 0 ≤ -p.1 (Fin.last _) at h2
    have h0 : p.1 (Fin.last _) = 0 := by linarith
    obtain ⟨a, ha⟩ := exists_coneMap p
    rw [h0] at ha
    have hna : (-p).1 = coneMap (-a) 0 := by
      rw [show (-p).1 = -p.1 from rfl, ha, neg_coneMap, neg_zero]
    exact hC i j ℓ hjl a (mem_of_mem_cone hp ha) (mem_of_mem_cone hn hna)

/-- Corollary 3.2 with the indices in increasing order and alternating signs. -/
theorem corollary_3_2_alternating {d : ℕ} (A : Fin (d + 2) → Fin (M + 1) → Set (Sphere d))
    (hA : ∀ j i, IsClosed (A j i)) (hcov : ∀ j y, ∃ i, y ∈ A j i) (hC : CrossDisjoint A) :
    ∃ i : Fin (d + 2) → Fin (M + 1), StrictMono i ∧ ∃ π : Equiv.Perm (Fin (d + 2)),
      ∃ z, ∀ k : Fin (d + 2), (if Even (k : ℕ) then z else -z) ∈ A (π k) (i k) := by
  obtain ⟨hB, hcovB, hCB⟩ := cone_hyp A hA hcov hC
  obtain ⟨i, hi, π, y, hy⟩ := corollary_3_1 (fun j i => cone (A j i)) hB hcovB hCB
  have h0 := hy 0
  have h1 := hy 1
  simp only [Fin.val_zero, Even.zero, ↓reduceIte, Fin.val_one, Nat.not_even_one] at h0 h1
  have hl := last_nonneg_of_mem_cone h1
  have hl' := last_nonneg_of_mem_cone h0
  change 0 ≤ -y.1 (Fin.last _) at hl'
  have hy0 : y.1 (Fin.last _) = 0 := by linarith
  obtain ⟨a, ha⟩ := exists_coneMap y
  rw [hy0] at ha
  have hna : (-y).1 = coneMap (-a) 0 := by
    rw [show (-y).1 = -y.1 from rfl, ha, neg_coneMap, neg_zero]
  refine ⟨i, hi, π, -a, fun k => ?_⟩
  have hk := hy k
  by_cases he : Even (k : ℕ)
  · simp only [he, ↓reduceIte] at hk ⊢
    exact mem_of_mem_cone hk hna
  · simp only [he, ↓reduceIte, neg_neg] at hk ⊢
    exact mem_of_mem_cone hk ha

theorem card_filter_even (n : ℕ) :
    (Finset.univ.filter fun k : Fin n => Even (k : ℕ)).card = (n + 1) / 2 := by
  rw [Finset.card_filter, Fin.sum_univ_eq_sum_range (fun k => if Even k then 1 else 0)]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : Even n
    · simp only [h, ↓reduceIte]; obtain ⟨r, rfl⟩ := h; omega
    · simp only [h, ↓reduceIte]; rw [Nat.not_even_iff_odd] at h; obtain ⟨r, rfl⟩ := h; omega


/-- From a sequence `i₀ < ⋯ < i_{n-1}` with alternating signs to the sets `S` of the indices with
even position and `T` of those with odd position. -/
theorem exists_split_of_alternating {n d : ℕ} [NeZero n]
    (A : Fin n → Fin (M + 1) → Set (Sphere d))
    (i : Fin n → Fin (M + 1)) (hi : StrictMono i) (π : Equiv.Perm (Fin n)) (z : Sphere d)
    (hz : ∀ k : Fin n, (if Even (k : ℕ) then z else -z) ∈ A (π k) (i k)) :
    ∃ S T : Finset (Fin (M + 1)), Disjoint S T ∧ S.card = (n + 1) / 2 ∧ T.card = n / 2 ∧
      ∃ σ : Fin (M + 1) → Fin n, Set.BijOn σ ↑(S ∪ T) Set.univ ∧
        (∀ m ∈ S, z ∈ A (σ m) m) ∧ ∀ m ∈ T, -z ∈ A (σ m) m := by
  classical
  have hinj := hi.injective
  set E := Finset.univ.filter fun k : Fin n => Even (k : ℕ)
  set O := Finset.univ.filter fun k : Fin n => ¬Even (k : ℕ)
  have hEO : E.card + O.card = n := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have hE : E.card = (n + 1) / 2 := card_filter_even n
  have hinv : ∀ k, Function.invFun i (i k) = k := Function.leftInverse_invFun hinj
  refine ⟨E.image i, O.image i, ?_, by rw [Finset.card_image_of_injective _ hinj, hE],
    by rw [Finset.card_image_of_injective _ hinj]; omega, fun m => π (Function.invFun i m),
    ⟨fun _ _ => Set.mem_univ _, ?_, ?_⟩, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    simp only [E, O, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro m ⟨k, hk, rfl⟩ ⟨k', hk', h⟩
    exact hk' (hinj h ▸ hk)
  · intro m hm m' hm' h
    simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image] at hm hm'
    obtain ⟨k, -, rfl⟩ | ⟨k, -, rfl⟩ := hm <;> obtain ⟨k', -, rfl⟩ | ⟨k', -, rfl⟩ := hm' <;>
      exact congrArg i (π.injective (by simpa only [hinv] using h))
  · intro j _
    refine ⟨i (π.symm j), ?_, by simp only [hinv, Equiv.apply_symm_apply]⟩
    by_cases he : Even ((π.symm j : Fin n) : ℕ)
    · exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem i
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩)))
    · exact Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem i
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩)))
  · intro m hm
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hm
    have := hz k
    simp only [(Finset.mem_filter.1 hk).2, ↓reduceIte] at this
    simpa only [hinv] using this
  · intro m hm
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hm
    have := hz k
    simp only [(Finset.mem_filter.1 hk).2, ↓reduceIte] at this
    simpa only [hinv] using this

/-- **Corollary 3.2.** Let `A_1^{(j)}, …, A_m^{(j)} ⊆ Sᵈ` (`j ∈ [d + 2]`, `m = M + 1`) be closed
with `A_i^{(j)} ∩ (−A_i^{(ℓ)}) = ∅` for `j ≠ ℓ` and `⋃_i A_i^{(j)} = Sᵈ` for every `j`. Then there
are disjoint `S, T ⊆ [m]` with `|S| = ⌈(d + 2)/2⌉`, `|T| = ⌊(d + 2)/2⌋` and a bijection
`π : S ∪ T → [d + 2]` with `⋂_{i ∈ S} A_i^{(π i)} ∩ ⋂_{i ∈ T} (−A_i^{(π i)}) ≠ ∅`.
Corollary 3.2 of arXiv:2509.07247. -/
theorem corollary_3_2 {d : ℕ} (A : Fin (d + 2) → Fin (M + 1) → Set (Sphere d))
    (hA : ∀ j i, IsClosed (A j i)) (hcov : ∀ j y, ∃ i, y ∈ A j i) (hC : CrossDisjoint A) :
    ∃ S T : Finset (Fin (M + 1)), Disjoint S T ∧ S.card = (d + 3) / 2 ∧ T.card = (d + 2) / 2 ∧
      ∃ π : Fin (M + 1) → Fin (d + 2), Set.BijOn π ↑(S ∪ T) Set.univ ∧
        ∃ z, (∀ i ∈ S, z ∈ A (π i) i) ∧ ∀ i ∈ T, -z ∈ A (π i) i := by
  obtain ⟨i, hi, π, z, hz⟩ := corollary_3_2_alternating A hA hcov hC
  obtain ⟨S, T, h⟩ := exists_split_of_alternating A i hi π z hz
  exact ⟨S, T, h.1, h.2.1, h.2.2.1, by
    obtain ⟨σ, h1, h2, h3⟩ := h.2.2.2; exact ⟨σ, h1, z, h2, h3⟩⟩


/-- The cones over `A_i^{(j)}` for `i < m` and the negatives of these cones for `i ≥ m`. -/
def doubleFamily {k d : ℕ} (A : Fin k → Fin (M + 1) → Set (Sphere d)) (j : Fin k)
    (i : Fin (2 * M + 1 + 1)) : Set (Sphere (d + 1)) :=
  if h : (i : ℕ) < M + 1 then cone (A j ⟨i, h⟩)
  else (fun p => -p) ⁻¹' cone (A j ⟨i - (M + 1), by omega⟩)

/-- The index in `[m]` of an index in `[2m]`. -/
def halfIdx (i : Fin (2 * M + 1 + 1)) : Fin (M + 1) :=
  if h : (i : ℕ) < M + 1 then ⟨i, h⟩ else ⟨i - (M + 1), by omega⟩

/-- Corollary 3.3 with signs: there are `i₀ < ⋯ < i_{d+2}` in `[2m]`, a bijection `π` of
`[d + 3]` and a point `z` with `±z ∈ A_{i_k mod m}^{(π k)}`, where the sign is `+` exactly when
`k` is even and `i_k < m` or `k` is odd and `i_k ≥ m`. -/
theorem corollary_3_3_signed {d : ℕ} (A : Fin (d + 3) → Fin (M + 1) → Set (Sphere d))
    (hA : ∀ j i, IsClosed (A j i)) (hcov : ∀ j y, ∃ i, y ∈ A j i) (hC : CrossDisjoint A) :
    ∃ i : Fin (d + 3) → Fin (2 * M + 1 + 1), StrictMono i ∧ ∃ π : Equiv.Perm (Fin (d + 3)),
      ∃ z, ∀ k : Fin (d + 3), (if (Even (k : ℕ) ↔ (i k : ℕ) < M + 1) then z else -z) ∈
        A (π k) (halfIdx (i k)) := by
  obtain ⟨hB, hcovB, hCB⟩ := cone_hyp A hA hcov hC
  have hD : ∀ j i, IsClosed (doubleFamily A j i) := fun j i => by
    unfold doubleFamily
    split_ifs
    · exact hB _ _
    · exact (hB _ _).preimage continuous_neg
  have hcovD : ∀ j p, ∃ i, p ∈ doubleFamily A j i := fun j p => by
    obtain ⟨i, hi | hi⟩ := hcovB j p
    · refine ⟨⟨i, by omega⟩, ?_⟩
      simp only [doubleFamily, i.2, ↓reduceDIte]; exact hi
    · refine ⟨⟨i + (M + 1), by omega⟩, ?_⟩
      simp only [doubleFamily, show ¬((i : ℕ) + (M + 1) < M + 1) by omega, ↓reduceDIte,
        Nat.add_sub_cancel]
      exact hi
  have hCD : CrossDisjoint (doubleFamily A) := fun i j ℓ hjl p hp hn => by
    unfold doubleFamily at hp hn
    split_ifs at hp hn with h
    · exact hCB _ j ℓ hjl p hp hn
    · exact hCB _ ℓ j (Ne.symm hjl) p (by simpa using hn) hp
  obtain ⟨i, hi, π, z, hz⟩ := corollary_3_2_alternating (doubleFamily A) hD hcovD hCD
  have hw : ∀ k, (if (Even (k : ℕ) ↔ (i k : ℕ) < M + 1) then z else -z) ∈
      cone (A (π k) (halfIdx (i k))) := fun k => by
    have h := hz k
    unfold doubleFamily at h
    by_cases hl : (i k : ℕ) < M + 1 <;> by_cases he : Even (k : ℕ) <;>
      simp only [hl, he, halfIdx, ↓reduceDIte, ↓reduceIte, mem_preimage, neg_neg,
        iff_true, iff_false, not_true_eq_false] at h ⊢ <;>
      exact h
  -- both signs occur among the positions `0, 1, 2`
  have hmono : ∀ a b : Fin (d + 3), a ≤ b → (i b : ℕ) < M + 1 → (i a : ℕ) < M + 1 :=
    fun a b hab h => lt_of_le_of_lt (hi.monotone hab) h
  have hboth : (∃ k : Fin (d + 3), (Even (k : ℕ) ↔ (i k : ℕ) < M + 1)) ∧
      ∃ k : Fin (d + 3), ¬(Even (k : ℕ) ↔ (i k : ℕ) < M + 1) := by
    have h01 := hmono 0 1 (by simp)
    have h12 := hmono 1 2 (by rw [Fin.le_def, Fin.val_one, Fin.val_two]; omega)
    have e0 : Even ((0 : Fin (d + 3)) : ℕ) := by simp
    have e1 : ¬Even ((1 : Fin (d + 3)) : ℕ) := by simp
    have e2 : Even ((2 : Fin (d + 3)) : ℕ) := by
      rw [show ((2 : Fin (d + 3)) : ℕ) = 2 from rfl]; decide
    by_cases b0 : (i 0 : ℕ) < M + 1 <;> by_cases b1 : (i 1 : ℕ) < M + 1 <;>
      by_cases b2 : (i 2 : ℕ) < M + 1
    · exact ⟨⟨0, iff_of_true e0 b0⟩, ⟨1, fun h => e1 (h.2 b1)⟩⟩
    · exact ⟨⟨0, iff_of_true e0 b0⟩, ⟨1, fun h => e1 (h.2 b1)⟩⟩
    · exact absurd (h12 b2) b1
    · exact ⟨⟨1, iff_of_false e1 b1⟩, ⟨2, fun h => b2 (h.1 e2)⟩⟩
    · exact absurd (h01 b1) b0
    · exact absurd (h01 b1) b0
    · exact absurd (h12 b2) b1
    · exact ⟨⟨1, iff_of_false e1 b1⟩, ⟨0, fun h => b0 (h.1 e0)⟩⟩
  obtain ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩ := hboth
  have h1 := hw k1
  have h2 := hw k2
  simp only [hk1, hk2, ↓reduceIte] at h1 h2
  have hl := last_nonneg_of_mem_cone h1
  have hl' := last_nonneg_of_mem_cone h2
  change 0 ≤ -z.1 (Fin.last _) at hl'
  have hz0 : z.1 (Fin.last _) = 0 := by linarith
  obtain ⟨a, ha⟩ := exists_coneMap z
  rw [hz0] at ha
  have hna : (-z).1 = coneMap (-a) 0 := by
    rw [show (-z).1 = -z.1 from rfl, ha, neg_coneMap, neg_zero]
  refine ⟨i, hi, π, a, fun k => ?_⟩
  have hk := hw k
  by_cases hs : (Even (k : ℕ) ↔ (i k : ℕ) < M + 1)
  · simp only [hs, ↓reduceIte] at hk ⊢; exact mem_of_mem_cone hk ha
  · simp only [hs, ↓reduceIte] at hk ⊢; exact mem_of_mem_cone hk hna

/-- **Corollary 3.3** (colorful Lusternik–Schnirelmann). Let `d ≥ 1` and let
`A_1^{(j)}, …, A_m^{(j)} ⊆ Sᵈ` (`j ∈ [d + 3]`, `m = M + 1`) be closed with
`A_i^{(j)} ∩ (−A_i^{(ℓ)}) = ∅` for `j ≠ ℓ` and `⋃_i A_i^{(j)} = Sᵈ` for every `j`. Then there are
a set `S` of `⌈(d + 3)/2⌉` indices and colors `π i`, pairwise different on `S`, with
`⋂_{i ∈ S} A_i^{(π i)} ≠ ∅`. Corollary 3.3 of arXiv:2509.07247, for `d ≥ 1`
(`TopComb.AntipodalCoincidence.exists_rainbow` with `C = [d + 3]`). -/
theorem corollary_3_3 {d : ℕ} (hd : 1 ≤ d) (A : Fin (d + 3) → Fin (M + 1) → Set (Sphere d))
    (hA : ∀ j i, IsClosed (A j i)) (hcov : ∀ j y, ∃ i, y ∈ A j i) (hC : CrossDisjoint A) :
    ∃ S : Finset (Fin (M + 1)), S.card = (d + 4) / 2 ∧ ∃ π : Fin (M + 1) → Fin (d + 3),
      Set.InjOn π ↑S ∧ ∃ z, ∀ i ∈ S, z ∈ A (π i) i := by
  obtain ⟨S, hS, π, hπ, z, hz⟩ :=
    TopComb.AntipodalCoincidence.exists_rainbow hd (by rw [Fintype.card_fin]; omega) A hA hcov hC
  exact ⟨S, by omega, π, hπ, z, hz⟩

/-- The point `1` of `S⁰`. -/
def spherePt0 : Sphere 0 := ⟨EuclideanSpace.single 0 1, by simp⟩

theorem sphere0_eq (y : Sphere 0) : y = spherePt0 ∨ y = -spherePt0 := by
  have h := sum_sq_sphere y
  rw [Fin.sum_univ_succ] at h
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h
  have h' : (y.1 0 - 1) * (y.1 0 + 1) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.1 h' with h1 | h1
  · left
    refine Subtype.ext (PiLp.ext fun i => ?_)
    rw [Fin.fin_one_eq_zero i]
    simp [spherePt0]; linarith
  · right
    refine Subtype.ext (PiLp.ext fun i => ?_)
    rw [Fin.fin_one_eq_zero i]
    change y.1 0 = -(EuclideanSpace.single (0 : Fin 1) (1 : ℝ) 0)
    simp; linarith

/-- The statement of Corollary 3.3 as printed, with pairwise different indices `i ∈ S`, does not
hold for `d = 0`, which the paper implicitly excludes, as the cited uncolored result does: the
sets `A_0^{(j)} = {1}` and `A_1^{(j)} = {−1}` of `S⁰` (`m = 2`, three colors) satisfy the
hypotheses, but no point lies in two of them with different indices. -/
theorem corollary_3_3_zero :
    ∃ A : Fin 3 → Fin 2 → Set (Sphere 0), (∀ j i, IsClosed (A j i)) ∧
      (∀ j y, ∃ i, y ∈ A j i) ∧ CrossDisjoint A ∧
      ¬∃ S : Finset (Fin 2), S.card = (0 + 4) / 2 ∧ ∃ π : Fin 2 → Fin 3, Set.InjOn π ↑S ∧
        ∃ z, ∀ i ∈ S, z ∈ A (π i) i := by
  have hne := Coupled.sphere_ne_neg spherePt0
  refine ⟨fun _ i => if i = 0 then {spherePt0} else {-spherePt0}, fun j i => ?_,
    fun j y => ?_, fun i j ℓ _ y hy hn => ?_, ?_⟩
  · dsimp only; split_ifs <;> exact isClosed_singleton
  · rcases sphere0_eq y with h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
  · by_cases hi : i = 0
    · simp only [hi, ↓reduceIte, mem_singleton_iff] at hy hn
      exact hne (by rw [hy] at hn; exact hn.symm)
    · simp only [hi, ↓reduceIte, mem_singleton_iff] at hy hn
      exact hne (by rw [hy, neg_neg] at hn; exact hn)
  · rintro ⟨S, hS, π, -, z, hz⟩
    have hS' : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hS)
    have h0 := hz 0 (by simp [hS'])
    have h1 := hz 1 (by simp [hS'])
    simp only [↓reduceIte, mem_singleton_iff, one_ne_zero] at h0 h1
    exact hne (h0.symm.trans h1)

end FanCovering
