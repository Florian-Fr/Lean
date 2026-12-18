module

public import ZeroMeanRoots.ConvexCurve

@[expose] public section

/-!
# A cyclic action through points of a convex curve (Lemma 4.1)

Points `v 0, …, v (p - 1)` of `ℝⁿ` (indexed by `ℤ/p`) form a *cyclic configuration* when `0` is
in the interior of their convex hull and every affine functional has at most `n` sign changes
around the cycle while any `n` of the points can be interpolated. For such a configuration the
facets of the convex hull are exactly the sets satisfying Gale's evenness condition along the
cycle, so the shift `k ↦ k + 1` permutes facets. Writing each point of a cone over a facet in
the basis of the facet's vertices and shifting the basis gives a piecewise linear homeomorphism
`T` of `ℝⁿ` with `T (v k) = v (k + 1)`, `T^p = id`, and no fixed point but `0`
(`IsCyclicConfig.exists_homeomorph`).

Sampling a convex curve at a prime number of points in cyclic order gives a cyclic
configuration, which proves Lemma 4.1 of the paper (`lemma_4_1`).
-/

noncomputable section

namespace ZeroMeanRoots

open Set Filter Topology Finset

/-! ### Cyclic blocks -/

section Blocks

variable {p : ℕ} [NeZero p]

/-- The number of steps back from `k` to the nearest index outside `F` (in `ℤ/p`). -/
def backDist (F : Finset (ZMod p)) (k : ZMod p) : ℕ := sInf {i : ℕ | k - i ∉ F}

theorem backDist_nonempty {F : Finset (ZMod p)} (hF : ∃ j, j ∉ F) (k : ZMod p) :
    {i : ℕ | k - i ∉ F}.Nonempty := by
  obtain ⟨j, hj⟩ := hF
  exact ⟨(k - j).val, by simpa [ZMod.natCast_zmod_val] using hj⟩

theorem sub_backDist_notMem {F : Finset (ZMod p)} (hF : ∃ j, j ∉ F) (k : ZMod p) :
    k - backDist F k ∉ F :=
  Nat.sInf_mem (backDist_nonempty hF k)

omit [NeZero p] in
theorem backDist_eq_zero {F : Finset (ZMod p)} {k : ZMod p} (hk : k ∉ F) : backDist F k = 0 :=
  Nat.sInf_eq_zero.2 (Or.inl (by simpa using hk))

theorem backDist_succ {F : Finset (ZMod p)} (hF : ∃ j, j ∉ F) {k : ZMod p} (hk : k + 1 ∈ F) :
    backDist F (k + 1) = backDist F k + 1 := by
  have h1 : (k + 1) - ((backDist F k + 1 : ℕ) : ZMod p) = k - backDist F k := by
    push_cast; ring
  refine le_antisymm (Nat.sInf_le ?_) (le_csInf (backDist_nonempty hF _) fun i hi => ?_)
  · show (k + 1) - ((backDist F k + 1 : ℕ) : ZMod p) ∉ F
    rw [h1]
    exact sub_backDist_notMem hF k
  · rcases i with _ | i
    · exact absurd (by simpa using hk) hi
    · have : k - (i : ZMod p) ∉ F := by
        have h2 : (k + 1) - ((i + 1 : ℕ) : ZMod p) = k - i := by push_cast; ring
        rw [mem_ofPred_eq, h2] at hi
        exact hi
      exact Nat.succ_le_succ (Nat.sInf_le this)

omit [NeZero p] in
theorem mem_image_add_one {F : Finset (ZMod p)} {j : ZMod p} :
    j ∈ F.image (· + 1) ↔ j - 1 ∈ F := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · intro h
    exact ⟨j - 1, h, by ring⟩

omit [NeZero p] in
theorem backDist_image_add_one (F : Finset (ZMod p)) (k : ZMod p) :
    backDist (F.image (· + 1)) (k + 1) = backDist F k := by
  unfold backDist
  congr 1
  ext i
  simp only [mem_ofPred_eq, mem_image_add_one]
  ring_nf

/-- `F ⊆ ℤ/p` satisfies *Gale's evenness condition* (for `|F| = n`, `n` even): `F ≠ ℤ/p` and
every maximal block of consecutive elements of `F` has even length. -/
def IsGale (n : ℕ) (F : Finset (ZMod p)) : Prop :=
  F.card = n ∧ (∃ j, j ∉ F) ∧ ∀ k, k + 1 ∉ F → Even (backDist F k)

omit [NeZero p] in
theorem IsGale.image_add_one {n : ℕ} {F : Finset (ZMod p)} (hF : IsGale n F) :
    IsGale n (F.image (· + 1)) := by
  obtain ⟨hcard, ⟨j, hj⟩, hev⟩ := hF
  refine ⟨by rw [card_image_of_injective _ (add_left_injective 1), hcard], ⟨j + 1, ?_⟩,
    fun k hk => ?_⟩
  · rw [mem_image_add_one]; simpa using hj
  · have hk' : (k - 1) + 1 ∉ F := by
      rw [mem_image_add_one] at hk
      simpa using hk
    have := hev (k - 1) hk'
    rwa [← backDist_image_add_one, sub_add_cancel] at this

/-- The sign `±1` of a real number (`-1` for `0`). -/
def sgn (x : ℝ) : ℝ := if 0 < x then 1 else -1

theorem sgn_eq_one_or (x : ℝ) : sgn x = 1 ∨ sgn x = -1 := by
  unfold sgn; split_ifs <;> simp

/-- The sign pattern that alternates along each block of `F` and agrees with `g` off `F`. -/
def blockSign (F : Finset (ZMod p)) (g : ZMod p → ℝ) (k : ZMod p) : ℝ :=
  (-1) ^ backDist F k * sgn (g (k - backDist F k))

omit [NeZero p] in
theorem blockSign_eq_one_or (F : Finset (ZMod p)) (g : ZMod p → ℝ) (k : ZMod p) :
    blockSign F g k = 1 ∨ blockSign F g k = -1 := by
  unfold blockSign
  rcases neg_one_pow_eq_or ℝ (backDist F k) with h | h <;>
    rcases sgn_eq_one_or (g (k - backDist F k)) with h' | h' <;> simp [h, h']

theorem blockSign_succ_of_mem {F : Finset (ZMod p)} (hF : ∃ j, j ∉ F) (g : ZMod p → ℝ)
    {k : ZMod p} (hk : k + 1 ∈ F) : blockSign F g (k + 1) = -blockSign F g k := by
  unfold blockSign
  rw [backDist_succ hF hk, pow_succ]
  have : (k + 1) - ((backDist F k + 1 : ℕ) : ZMod p) = k - backDist F k := by push_cast; ring
  rw [this]; ring

omit [NeZero p] in
theorem blockSign_of_notMem {F : Finset (ZMod p)} (g : ZMod p → ℝ) {k : ZMod p} (hk : k ∉ F) :
    blockSign F g k = sgn (g k) := by
  simp [blockSign, backDist_eq_zero hk]

/-- **Sign counting.** Let `|F| = n`, `F ≠ ℤ/p`, and `g : ℤ/p → ℝ` vanish exactly on `F`.
Suppose every sign pattern on `F` is realized by a perturbation `θ` of `g` such that each
`g + εθ` has at most `n` cyclic sign changes. Then `g` has the sign of `blockSign` just before
every index outside `F`. -/
theorem blockSign_eq_of_signChanges {n : ℕ} {F : Finset (ZMod p)} (hFn : F.card = n)
    (hF : ∃ j, j ∉ F) (g : ZMod p → ℝ) (hg0 : ∀ k ∈ F, g k = 0) (hgne : ∀ k ∉ F, g k ≠ 0)
    (hreal : ∀ s : ZMod p → ℝ, ∃ θ : ZMod p → ℝ, (∀ k ∈ F, θ k = s k) ∧ ∀ ε : ℝ,
      (univ.filter fun k => (g k + ε * θ k) * (g (k + 1) + ε * θ (k + 1)) < 0).card ≤ n)
    {k : ZMod p} (hk : k + 1 ∉ F) : blockSign F g k = sgn (g (k + 1)) := by
  set s := blockSign F g
  obtain ⟨θ, hθF, hθ⟩ := hreal s
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j, 0 < (g j + ε * θ j) * s j := by
    refine eventually_all.2 fun j => ?_
    by_cases hj : j ∈ F
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [hg0 j hj, hθF j hj, zero_add, mul_assoc]
      rcases blockSign_eq_one_or F g j with h | h <;> simp [s, h, hε]
    · have hsj : s j = sgn (g j) := blockSign_of_notMem g hj
      have hlim : Tendsto (fun ε : ℝ => (g j + ε * θ j) * s j) (𝓝[>] 0) (𝓝 (g j * s j)) := by
        have : Tendsto (fun ε : ℝ => (g j + ε * θ j) * s j) (𝓝 0) (𝓝 ((g j + 0 * θ j) * s j)) :=
          ((tendsto_const_nhds.add (tendsto_id.mul tendsto_const_nhds)).mul tendsto_const_nhds)
        simpa using this.mono_left nhdsWithin_le_nhds
      refine hlim.eventually (lt_mem_nhds ?_)
      rw [hsj]
      unfold sgn
      split_ifs with h
      · linarith
      · have : g j < 0 := lt_of_le_of_ne (not_lt.1 h) (hgne j hj)
        linarith
  obtain ⟨ε, hε⟩ := hev.exists
  set f := fun j => g j + ε * θ j
  have hs2 : ∀ j, s j * s j = 1 := fun j => by
    rcases blockSign_eq_one_or F g j with h | h <;> simp [s, h]
  have hiff : ∀ j, f j * f (j + 1) < 0 ↔ s j * s (j + 1) < 0 := by
    intro j
    have h1 := hε j
    have h2 := hε (j + 1)
    have : f j * f (j + 1) = ((f j * s j) * (f (j + 1) * s (j + 1))) * (s j * s (j + 1)) := by
      linear_combination (-(f j * f (j + 1) * s (j + 1) * s (j + 1))) * hs2 j -
        (f j * f (j + 1)) * hs2 (j + 1)
    rw [this]
    have hpos : 0 < (f j * s j) * (f (j + 1) * s (j + 1)) := mul_pos h1 h2
    constructor
    · intro h; by_contra h'; push Not at h'; nlinarith
    · intro h; nlinarith
  by_contra hne
  have hB : (univ.filter fun j : ZMod p => j + 1 ∈ F).card = n := by
    rw [← hFn]
    refine card_bij (fun j _ => j + 1) (by simp) (fun a _ b _ h => add_right_cancel h) ?_
    intro b hb
    exact ⟨b - 1, by simpa using hb, by ring⟩
  have hsub : insert k (univ.filter fun j : ZMod p => j + 1 ∈ F) ⊆
      univ.filter fun j => f j * f (j + 1) < 0 := by
    intro j hj
    rw [mem_filter, hiff]
    refine ⟨mem_univ _, ?_⟩
    rcases mem_insert.1 hj with rfl | hj
    · have hsk : s (j + 1) = sgn (g (j + 1)) := blockSign_of_notMem g hk
      rcases blockSign_eq_one_or F g j with h | h <;>
        rcases sgn_eq_one_or (g (j + 1)) with h' | h' <;> simp_all [s]
    · have := blockSign_succ_of_mem hF g (mem_filter.1 hj).2
      rcases blockSign_eq_one_or F g j with h | h <;> simp_all [s]
  have hk' : k ∉ univ.filter fun j : ZMod p => j + 1 ∈ F := by simp [hk]
  have := Finset.card_le_card hsub
  rw [card_insert_of_notMem hk', hB] at this
  have h2 : (univ.filter fun j => f j * f (j + 1) < 0).card ≤ n := hθ ε
  omega

end Blocks

/-! ### Facets of a cyclic configuration -/

theorem exists_weights_of_mem_convexHull {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    (v : ι → E) {z : E} (hz : z ∈ convexHull ℝ (range v)) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • v i = z := by
  classical
  rw [convexHull_range_eq_exists_affineCombination] at hz
  obtain ⟨s, w, hw0, hw1, rfl⟩ := hz
  refine ⟨fun i => if i ∈ s then w i else 0, fun i => ?_, ?_, ?_⟩
  · by_cases h : i ∈ s <;> simp [h, hw0]
  · simpa [Finset.sum_ite_mem] using hw1
  · rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1]
    simp [ite_smul, Finset.sum_ite_mem]

section Config

variable {p n : ℕ} [NeZero p]

/-- The hypotheses on the points `v k = γ(x_k)` of a convex curve in `ℝ^n`, listed in cyclic order,
that the construction of the action uses: `0` is an interior point of their convex hull, an affine
hyperplane contains at most `n` of them, any values at `n` of them are attained by an affine
function, and an affine function changes sign at most `n` times along the cyclic sequence. -/
structure IsCyclicConfig (n : ℕ) (v : ZMod p → V n) : Prop where
  pos : ∀ a : V n, a ≠ 0 → ∃ k, 0 < inner ℝ a (v k)
  zeros : ∀ a : V n, a ≠ 0 → ∀ b : ℝ, (univ.filter fun k => inner ℝ a (v k) = b).card ≤ n
  interp : ∀ F : Finset (ZMod p), F.card ≤ n → ∀ s : ZMod p → ℝ,
    ∃ (a : V n) (b : ℝ), ∀ k ∈ F, inner ℝ a (v k) - b = s k
  signChanges : ∀ (a : V n) (b : ℝ),
    (univ.filter fun k => (inner ℝ a (v k) - b) * (inner ℝ a (v (k + 1)) - b) < 0).card ≤ n

/-- `F` indexes a facet of the polytope `conv {v k}`: `|F| = n`, and a linear functional is `1` on
`v k` for `k ∈ F` and `< 1` on the other points. -/
def IsFacet (v : ZMod p → V n) (F : Finset (ZMod p)) : Prop :=
  F.card = n ∧ ∃ ℓ : V n, (∀ k ∈ F, inner ℝ ℓ (v k) = 1) ∧ ∀ k ∉ F, inner ℝ ℓ (v k) < 1

/-- The perturbation hypothesis of `blockSign_eq_of_signChanges` holds for affine functions. -/
theorem IsCyclicConfig.realize {v : ZMod p → V n} (hc : IsCyclicConfig n v)
    {F : Finset (ZMod p)} (hFn : F.card = n) (a : V n) (b : ℝ) (s : ZMod p → ℝ) :
    ∃ θ : ZMod p → ℝ, (∀ k ∈ F, θ k = s k) ∧ ∀ ε : ℝ,
      (univ.filter fun k => ((inner ℝ a (v k) - b) + ε * θ k) *
        ((inner ℝ a (v (k + 1)) - b) + ε * θ (k + 1)) < 0).card ≤ n := by
  obtain ⟨a', b', h⟩ := hc.interp F hFn.le s
  refine ⟨fun k => inner ℝ a' (v k) - b', h, fun ε => ?_⟩
  convert hc.signChanges (a + ε • a') (b + ε * b') using 4 with k
  simp only [inner_add_left, real_inner_smul_left]
  ring_nf

theorem IsFacet.isGale {v : ZMod p → V n} (hc : IsCyclicConfig n v) (hnp : n < p)
    {F : Finset (ZMod p)} (hF : IsFacet v F) : IsGale n F := by
  obtain ⟨hcard, ℓ, h1, hlt⟩ := hF
  have hne : ∃ j, j ∉ F := by
    by_contra h
    push Not at h
    have : F = (Finset.univ : Finset (ZMod p)) := Finset.eq_univ_of_forall h
    rw [this, card_univ, ZMod.card] at hcard
    omega
  refine ⟨hcard, hne, fun k hk => ?_⟩
  set g : ZMod p → ℝ := fun k => inner ℝ ℓ (v k) - 1
  have hg0 : ∀ k ∈ F, g k = 0 := fun k hk => by simp [g, h1 k hk]
  have hgneg : ∀ k ∉ F, g k < 0 := fun k hk => by simp only [g]; linarith [hlt k hk]
  have := blockSign_eq_of_signChanges hcard hne g hg0 (fun k hk => (hgneg k hk).ne)
    (hc.realize hcard ℓ 1) hk
  have hsg : ∀ k ∉ F, sgn (g k) = -1 := fun k hk => by
    simp [sgn, not_lt.2 (hgneg k hk).le]
  rw [blockSign, hsg _ (sub_backDist_notMem hne k), hsg _ hk] at this
  have h' : (-1 : ℝ) ^ backDist F k = 1 := by linarith
  exact (neg_one_pow_eq_one_iff_even (by norm_num)).1 h'

/-- The affine evaluation map `(a, b) ↦ (⟪a, v k⟫ - b)_{k ∈ F}`. -/
def evalMap (v : ZMod p → V n) (F : Finset (ZMod p)) : (V n × ℝ) →ₗ[ℝ] (F → ℝ) where
  toFun x k := inner ℝ x.1 (v k) - x.2
  map_add' x y := by ext k; simp [inner_add_left]; ring
  map_smul' c x := by ext k; simp [real_inner_smul_left]; ring

theorem IsGale.isFacet {v : ZMod p → V n} (hc : IsCyclicConfig n v) (hn : 0 < n)
    {F : Finset (ZMod p)} (hF : IsGale n F) : IsFacet v F := by
  obtain ⟨hcard, hne, hev⟩ := hF
  -- an affine function vanishing on `v F`
  have hker : LinearMap.ker (evalMap v F) ≠ ⊥ := by
    refine LinearMap.ker_ne_bot_of_finrank_lt ?_
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self,
      Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hcard]
    omega
  obtain ⟨⟨a, b⟩, hab, hab0⟩ := (Submodule.ne_bot_iff _).1 hker
  have hF0 : ∀ k ∈ F, inner ℝ a (v k) = b := by
    intro k hk
    have := congrFun (LinearMap.mem_ker.1 hab) ⟨k, hk⟩
    simp only [evalMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
    linarith
  have ha : a ≠ 0 := by
    rintro rfl
    obtain ⟨k, hk⟩ := card_pos.1 (hcard ▸ hn)
    have := hF0 k hk
    rw [inner_zero_left] at this
    exact hab0 (by rw [← this]; rfl)
  have hoff : ∀ k ∉ F, inner ℝ a (v k) ≠ b := by
    intro k hk hkb
    have hsub : insert k F ⊆ univ.filter fun j => inner ℝ a (v j) = b := by
      intro j hj
      rcases mem_insert.1 hj with rfl | hj
      · simpa using hkb
      · simpa using hF0 j hj
    have := (Finset.card_le_card hsub).trans (hc.zeros a ha b)
    rw [card_insert_of_notMem hk, hcard] at this
    omega
  set g : ZMod p → ℝ := fun k => inner ℝ a (v k) - b
  have hcore := fun k (hk : k + 1 ∉ F) => blockSign_eq_of_signChanges hcard hne g
    (fun j hj => by simp [g, hF0 j hj]) (fun j hj => sub_ne_zero.2 (hoff j hj))
      (hc.realize hcard a b)
    hk
  -- the sign of `g` is the same at all indices outside `F`
  set t : ZMod p → ℝ := fun k => sgn (g (k - backDist F k))
  have ht : ∀ k, t (k + 1) = t k := by
    intro k
    by_cases hk : k + 1 ∈ F
    · simp only [t, backDist_succ hne hk]
      congr 2
      push_cast; ring
    · have h := hcore k hk
      obtain ⟨m, hm⟩ := hev k hk
      simp only [blockSign, hm, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul] at h
      show sgn (g ((k + 1) - (backDist F (k + 1) : ZMod p))) = sgn (g (k - backDist F k))
      rw [backDist_eq_zero hk, Nat.cast_zero, sub_zero, ← h, hm, ← two_mul]
  have ht0 : ∀ k, t k = t 0 := by
    have : ∀ m : ℕ, t m = t 0 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [Nat.cast_succ, ht, ih]
    intro k
    rw [← ZMod.natCast_zmod_val k, this]
  have hσ : ∀ k ∉ F, sgn (g k) = t 0 := fun k hk => by
    calc sgn (g k) = t k := by simp [t, backDist_eq_zero hk]
      _ = t 0 := ht0 k
  -- normalize so that `g < 0` off `F`
  obtain ⟨a', b', ha', hF0', hneg⟩ : ∃ (a' : V n) (b' : ℝ), a' ≠ 0 ∧
      (∀ k ∈ F, inner ℝ a' (v k) = b') ∧ ∀ k ∉ F, inner ℝ a' (v k) < b' := by
    have h01 : t 0 = 1 ∨ t 0 = -1 := sgn_eq_one_or _
    rcases h01 with h | h
    · refine ⟨-a, -b, neg_ne_zero.2 ha, fun k hk => by simp [hF0 k hk], fun k hk => ?_⟩
      have := hσ k hk
      rw [h] at this
      simp only [sgn, g] at this
      split_ifs at this with h'
      · simp only [inner_neg_left, neg_lt_neg_iff]; linarith
      · norm_num at this
    · refine ⟨a, b, ha, hF0, fun k hk => ?_⟩
      have := hσ k hk
      rw [h] at this
      simp only [sgn, g] at this
      split_ifs at this with h'
      · norm_num at this
      · exact lt_of_le_of_ne (by linarith) (hoff k hk)
  have hb : 0 < b' := by
    obtain ⟨k, hk⟩ := hc.pos a' ha'
    by_cases hkF : k ∈ F
    · linarith [hF0' k hkF]
    · linarith [hneg k hkF]
  refine ⟨hcard, b'⁻¹ • a', fun k hk => ?_, fun k hk => ?_⟩
  · rw [real_inner_smul_left, hF0' k hk, inv_mul_cancel₀ hb.ne']
  · rw [real_inner_smul_left, inv_mul_lt_iff₀ hb, mul_one]
    exact hneg k hk

theorem IsFacet.image_add_one {v : ZMod p → V n} (hc : IsCyclicConfig n v) (hn : 0 < n)
    (hnp : n < p) {F : Finset (ZMod p)} (hF : IsFacet v F) : IsFacet v (F.image (· + 1)) :=
  (hF.isGale hc hnp).image_add_one.isFacet hc hn

omit [NeZero p] in
theorem IsFacet.inner_le_one {v : ZMod p → V n} {F : Finset (ZMod p)} {ℓ : V n}
    (h1 : ∀ k ∈ F, inner ℝ ℓ (v k) = 1) (hlt : ∀ k ∉ F, inner ℝ ℓ (v k) < 1) (k : ZMod p) :
    inner ℝ ℓ (v k) ≤ 1 := by
  by_cases hk : k ∈ F
  · exact (h1 k hk).le
  · exact (hlt k hk).le

/-- The points of a facet are linearly independent. -/
theorem IsFacet.eq_zero_of_sum {v : ZMod p → V n} (hc : IsCyclicConfig n v)
    {F : Finset (ZMod p)} (hF : IsFacet v F) {c : ZMod p → ℝ} (hcF : ∀ k ∉ F, c k = 0)
    (hsum : ∑ k, c k • v k = 0) : c = 0 := by
  obtain ⟨hcard, ℓ, h1, -⟩ := hF
  have hsum1 : ∑ k, c k = 0 := by
    have := congrArg (inner ℝ ℓ) hsum
    rw [inner_sum, inner_zero_right] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [real_inner_smul_right]
    by_cases hk : k ∈ F
    · rw [h1 k hk, mul_one]
    · rw [hcF k hk, zero_mul]
  funext j
  by_cases hj : j ∈ F
  · obtain ⟨a, b, hab⟩ := hc.interp F hcard.le (Pi.single j 1)
    have := congrArg (inner ℝ a) hsum
    rw [inner_sum, inner_zero_right] at this
    have h2 : ∀ k,
        c k * inner ℝ a (v k) = c k * (Pi.single j (1 : ℝ) : ZMod p → ℝ) k + b * c k := by
      intro k
      by_cases hk : k ∈ F
      · rw [← hab k hk]; ring
      · rw [hcF k hk]; ring
    simp only [real_inner_smul_right, h2, Finset.sum_add_distrib, ← Finset.mul_sum, hsum1,
      mul_zero, add_zero] at this
    simpa [Pi.single_apply] using this
  · exact hcF j hj

/-- `c` is a nonnegative coefficient vector supported on a facet with `x = ∑ c k • v k`. -/
def IsRep (v : ZMod p → V n) (x : V n) (c : ZMod p → ℝ) : Prop :=
  (∀ k, 0 ≤ c k) ∧ (∃ F, IsFacet v F ∧ ∀ k ∉ F, c k = 0) ∧ x = ∑ k, c k • v k

/-- The coefficients of `x` on the cone over a facet are unique. -/
theorem IsRep.unique {v : ZMod p → V n} (hc : IsCyclicConfig n v) {x : V n}
    {c c' : ZMod p → ℝ} (h : IsRep v x c) (h' : IsRep v x c') : c = c' := by
  obtain ⟨hc0, ⟨F, hF, hcF⟩, rfl⟩ := h
  obtain ⟨hc0', ⟨G, hG, hcG⟩, hx⟩ := h'
  obtain ⟨-, ℓ, h1, hlt⟩ := id hF
  obtain ⟨-, ℓ', h1', hlt'⟩ := hG
  -- `⟪ℓ, ∑ c k • v k⟫ = ∑ c k` for `c` supported on the facet of `ℓ`
  have hval : ∀ (m : V n) (G : Finset (ZMod p)) (d : ZMod p → ℝ),
      (∀ k ∈ G, inner ℝ m (v k) = 1) → (∀ k ∉ G, d k = 0) →
      inner ℝ m (∑ k, d k • v k) = ∑ k, d k := by
    intro m G d hm hd
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [real_inner_smul_right]
    by_cases hk : k ∈ G
    · rw [hm k hk, mul_one]
    · rw [hd k hk, zero_mul]
  have hle : ∀ (m : V n) (d : ZMod p → ℝ), (∀ k, 0 ≤ d k) → (∀ k, inner ℝ m (v k) ≤ 1) →
      inner ℝ m (∑ k, d k • v k) ≤ ∑ k, d k := by
    intro m d hd hm
    rw [inner_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [real_inner_smul_right]
    nlinarith [hd k, hm k]
  have e1 := hval ℓ F c h1 hcF
  have e2 := hval ℓ' G c' h1' hcG
  have i1 := hle ℓ c' hc0' (IsFacet.inner_le_one h1 hlt)
  have i2 := hle ℓ' c hc0 (IsFacet.inner_le_one h1' hlt')
  rw [hx] at e1 i2
  -- so `c'` is supported on `F`
  have hc'F : ∀ k ∉ F, c' k = 0 := by
    have hsum : ∑ k, c' k * (1 - inner ℝ ℓ (v k)) = 0 := by
      have : inner ℝ ℓ (∑ k, c' k • v k) = ∑ k, c' k * inner ℝ ℓ (v k) := by
        rw [inner_sum]; simp [real_inner_smul_right]
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
      rw [← this]
      linarith
    intro k hk
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_nonneg (hc0' j) (sub_nonneg.2 (IsFacet.inner_le_one h1 hlt j))).1 hsum k (mem_univ k)
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · linarith [hlt k hk]
  have hd := IsFacet.eq_zero_of_sum hc hF (c := c - c') (fun k hk => by simp [hcF k hk, hc'F k hk])
    (by simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, hx, sub_self])
  exact sub_eq_zero.1 hd

/-- The origin is an interior point of the convex hull of the configuration. -/
theorem IsCyclicConfig.zero_mem_interior {v : ZMod p → V n} (hc : IsCyclicConfig n v) :
    (0 : V n) ∈ interior (convexHull ℝ (range v)) := by
  by_contra h0
  set P := convexHull ℝ (range v)
  have hPc : IsCompact P := isCompact_convexHull_V (Set.finite_range v).isCompact
  obtain ⟨a, ha, hle⟩ : ∃ a : V n, a ≠ 0 ∧ ∀ k, inner ℝ a (v k) ≤ 0 := by
    by_cases hP : (0 : V n) ∈ P
    · obtain ⟨a, ha, h⟩ := exists_support_of_not_mem_interior (convex_convexHull ℝ _) hP h0
      exact ⟨a, ha, fun k => by simpa using h _ (subset_convexHull ℝ _ (mem_range_self k))⟩
    · obtain ⟨f, u, hfu, hu⟩ :=
        geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hPc.isClosed hP
      rw [map_zero] at hu
      set a := (InnerProductSpace.toDual ℝ (V n)).symm f
      have hfa : ∀ x, inner ℝ a x = f x := fun x => by
        simp [a, InnerProductSpace.toDual_symm_apply]
      refine ⟨a, fun ha0 => ?_, fun k => ?_⟩
      · have := hfu _ (subset_convexHull ℝ _ (mem_range_self 0))
        rw [← hfa, ha0, inner_zero_left] at this
        linarith
      · rw [hfa]
        exact (hfu _ (subset_convexHull ℝ _ (mem_range_self k))).le.trans hu.le
  obtain ⟨k, hk⟩ := hc.pos a ha
  linarith [hle k]

/-- **Cover.** Every nonzero vector lies in the cone over a facet: on the ray through `y`, take
the boundary point `z` of the polytope and a supporting functional at `z` whose set of tight
points is as large as possible; it has `n` tight points. -/
theorem IsCyclicConfig.exists_rep_of_ne_zero {v : ZMod p → V n} (hc : IsCyclicConfig n v)
    {y : V n} (hy : y ≠ 0) : ∃ c, IsRep v y c := by
  set P := convexHull ℝ (range v)
  have hPc : IsCompact P := isCompact_convexHull_V (Set.finite_range v).isCompact
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior 0 hc.zero_mem_interior
  have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy
  set δ := r / (2 * ‖y‖)
  have hδ : 0 < δ := by positivity
  have hδy : δ • y ∈ P := by
    refine interior_subset (hball ?_)
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hδ.le]
    have : δ * ‖y‖ = r / 2 := by simp only [δ]; field_simp
    linarith
  obtain ⟨z, hzP, hzi, hseg⟩ :=
    exists_mem_segment_not_mem_interior (x₀ := 0) hPc hδy (smul_ne_zero hδ.ne' hy)
  obtain ⟨α, β, -, hβ, -, hδz⟩ := hseg
  rw [smul_zero, zero_add] at hδz
  have hyz : y = (δ⁻¹ * β) • z := by
    rw [mul_smul, hδz, smul_smul, inv_mul_cancel₀ hδ.ne', one_smul]
  obtain ⟨a, ha, hsup⟩ := exists_support_of_not_mem_interior (convex_convexHull ℝ _) hzP hzi
  have ha0 : 0 < inner ℝ a z := by
    obtain ⟨k, hk⟩ := hc.pos a ha
    exact hk.trans_le (hsup _ (subset_convexHull ℝ _ (mem_range_self k)))
  set S : Set (V n) := {ℓ | inner ℝ ℓ z = 1 ∧ ∀ k, inner ℝ ℓ (v k) ≤ 1}
  set tight : V n → Finset (ZMod p) := fun ℓ => univ.filter fun k => inner ℝ ℓ (v k) = 1
  have hS : (inner ℝ a z)⁻¹ • a ∈ S := by
    refine ⟨by rw [real_inner_smul_left, inv_mul_cancel₀ ha0.ne'], fun k => ?_⟩
    rw [real_inner_smul_left, inv_mul_le_iff₀ ha0, mul_one]
    exact hsup _ (subset_convexHull ℝ _ (mem_range_self k))
  obtain ⟨w, hw0, hw1, hwz⟩ := exists_weights_of_mem_convexHull v hzP
  have hwt : ∀ ℓ ∈ S, ∀ k, k ∉ tight ℓ → w k = 0 := by
    intro ℓ hℓ k hk
    have hsum : ∑ j, w j * (1 - inner ℝ ℓ (v j)) = 0 := by
      have : inner ℝ ℓ z = ∑ j, w j * inner ℝ ℓ (v j) := by
        rw [← hwz, inner_sum]; simp [real_inner_smul_right]
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hw1, ← this, hℓ.1, sub_self]
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_nonneg (hw0 j) (sub_nonneg.2 (hℓ.2 j))).1 hsum k (Finset.mem_univ k)
    have hlt : inner ℝ ℓ (v k) < 1 := lt_of_le_of_ne (hℓ.2 k) (by simpa [tight] using hk)
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · linarith
  have hcard_le : ∀ ℓ ∈ S, (tight ℓ).card ≤ n := by
    intro ℓ hℓ
    refine hc.zeros ℓ ?_ 1
    rintro rfl
    have := hℓ.1
    rw [inner_zero_left] at this
    exact zero_ne_one this
  have hbdd : BddAbove {m | ∃ ℓ ∈ S, (tight ℓ).card = m} :=
    ⟨n, fun m ⟨ℓ, hℓ, hm⟩ => hm ▸ hcard_le ℓ hℓ⟩
  obtain ⟨ℓ, hℓS, hℓM⟩ :=
    Nat.sSup_mem (⟨_, _, hS, rfl⟩ : Set.Nonempty {m | ∃ ℓ ∈ S, (tight ℓ).card = m}) hbdd
  have hmax : ∀ ℓ' ∈ S, (tight ℓ').card ≤ (tight ℓ).card :=
    fun ℓ' hℓ' => hℓM ▸ le_csSup hbdd ⟨ℓ', hℓ', rfl⟩
  have hTn : (tight ℓ).card = n := by
    refine le_antisymm (hcard_le ℓ hℓS) ?_
    by_contra hlt
    push Not at hlt
    set T := tight ℓ
    let Ψ : V n →ₗ[ℝ] (T → ℝ) :=
      { toFun := fun a k => inner ℝ a (v k)
        map_add' := fun a b => by ext k; simp [inner_add_left]
        map_smul' := fun c a => by ext k; simp [real_inner_smul_left] }
    have hker : LinearMap.ker Ψ ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, finrank_euclideanSpace_fin]
      exact hlt)
    obtain ⟨μ, hμ, hμ0⟩ := (Submodule.ne_bot_iff _).1 hker
    have hμT : ∀ k ∈ T, inner ℝ μ (v k) = 0 := fun k hk =>
      congrFun (LinearMap.mem_ker.1 hμ) ⟨k, hk⟩
    have hμz : inner ℝ μ z = 0 := by
      rw [← hwz, inner_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [real_inner_smul_right]
      by_cases hk : k ∈ T
      · rw [hμT k hk, mul_zero]
      · rw [hwt ℓ hℓS k hk, zero_mul]
    obtain ⟨k0, hk0⟩ := hc.pos μ hμ0
    set K := univ.filter fun k => 0 < inner ℝ μ (v k)
    have hK : K.Nonempty := ⟨k0, by simp [K, hk0]⟩
    obtain ⟨k1, hk1K, hk1⟩ :=
      K.exists_min_image (fun k => (1 - inner ℝ ℓ (v k)) / inner ℝ μ (v k)) hK
    have hk1pos : 0 < inner ℝ μ (v k1) := (mem_filter.1 hk1K).2
    set t := (1 - inner ℝ ℓ (v k1)) / inner ℝ μ (v k1)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 (hℓS.2 k1)) hk1pos.le
    set ℓ' := ℓ + t • μ
    have hℓ'k : ∀ k, inner ℝ ℓ' (v k) = inner ℝ ℓ (v k) + t * inner ℝ μ (v k) := fun k => by
      simp [ℓ', inner_add_left, real_inner_smul_left]
    have hℓ'S : ℓ' ∈ S := by
      refine ⟨by simp [ℓ', inner_add_left, real_inner_smul_left, hℓS.1, hμz], fun k => ?_⟩
      rw [hℓ'k]
      by_cases hk : 0 < inner ℝ μ (v k)
      · have := hk1 k (by simp [K, hk])
        rw [le_div_iff₀ hk] at this
        linarith
      · push Not at hk
        nlinarith [hℓS.2 k]
    have hk1T : k1 ∉ T := fun h => by linarith [hμT k1 h]
    have hsub : insert k1 T ⊆ tight ℓ' := by
      intro k hk
      simp only [tight, mem_filter, Finset.mem_univ, true_and]
      rcases mem_insert.1 hk with rfl | hk
      · rw [hℓ'k, div_mul_cancel₀ _ hk1pos.ne']
        ring
      · rw [hℓ'k, hμT k hk, mul_zero, add_zero]
        simpa [T, tight] using hk
    have := (Finset.card_le_card hsub).trans (hmax ℓ' hℓ'S)
    rw [card_insert_of_notMem hk1T] at this
    omega
  have hβ' : 0 ≤ δ⁻¹ * β := mul_nonneg (inv_nonneg.2 hδ.le) hβ
  refine ⟨fun k => (δ⁻¹ * β) * w k, fun k => mul_nonneg hβ' (hw0 k),
    ⟨tight ℓ, ⟨hTn, ℓ, fun k hk => (mem_filter.1 hk).2, fun k hk =>
      lt_of_le_of_ne (hℓS.2 k) fun h => hk (by simp [tight, h])⟩,
      fun k hk => by show δ⁻¹ * β * w k = 0; rw [hwt ℓ hℓS k hk, mul_zero]⟩, ?_⟩
  rw [hyz, ← hwz, Finset.smul_sum]
  simp only [smul_smul]

theorem IsCyclicConfig.exists_facet {v : ZMod p → V n} (hc : IsCyclicConfig n v) (hn : 0 < n) :
    ∃ F, IsFacet v F := by
  have : (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ) : V n) ≠ 0 := by
    intro h
    have := congrArg (fun x : V n => x ⟨0, hn⟩) h
    simp at this
  obtain ⟨c, -, ⟨F, hF, -⟩, -⟩ := hc.exists_rep_of_ne_zero this
  exact ⟨F, hF⟩

theorem IsCyclicConfig.exists_rep {v : ZMod p → V n} (hc : IsCyclicConfig n v) (hn : 0 < n)
    (y : V n) : ∃ c, IsRep v y c := by
  by_cases hy : y = 0
  · obtain ⟨F, hF⟩ := hc.exists_facet hn
    exact ⟨0, fun _ => le_rfl, ⟨F, hF, fun _ _ => rfl⟩, by simp [hy]⟩
  · exact hc.exists_rep_of_ne_zero hy

theorem IsCyclicConfig.exists_facet_mem {v : ZMod p → V n} (hc : IsCyclicConfig n v)
    (hn : 0 < n) (hnp : n < p) (j : ZMod p) : ∃ F, IsFacet v F ∧ j ∈ F := by
  obtain ⟨F, hF⟩ := hc.exists_facet hn
  obtain ⟨i, hi⟩ := card_pos.1 (hF.1 ▸ hn)
  have key : ∀ m : ℕ, IsFacet v (F.image (· + (m : ZMod p))) := by
    intro m
    induction m with
    | zero => simpa using hF
    | succ m ih =>
      have := ih.image_add_one hc hn hnp
      rw [Finset.image_image] at this
      convert this using 2
      ext x
      simp only [Function.comp_apply, Nat.cast_succ]
      ring
  exact ⟨_, key (j - i).val, Finset.mem_image.2 ⟨i, hi, by simp⟩⟩

/-- The coefficients on the cone over a facet, as a continuous linear map. -/
theorem IsFacet.exists_coeff {v : ZMod p → V n} (hc : IsCyclicConfig n v)
    {F : Finset (ZMod p)} (hF : IsFacet v F) :
    ∃ L : V n →L[ℝ] (ZMod p → ℝ), (∀ x, ∑ k, L x k • v k = x) ∧ ∀ x, ∀ k ∉ F, L x k = 0 := by
  classical
  have hli : LinearIndependent ℝ fun i : F => v i := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    set c : ZMod p → ℝ := fun k => if h : k ∈ F then g ⟨k, h⟩ else 0
    have hsum : ∑ k, c k • v k = ∑ i : F, g i • v i := by
      rw [← Finset.sum_subset (subset_univ F) fun k _ hk => by simp [c, hk],
        ← Finset.sum_coe_sort F]
      exact Finset.sum_congr rfl fun i _ => by simp [c]
    have := hF.eq_zero_of_sum hc (c := c) (fun k hk => by simp [c, hk]) (hsum.trans hg)
    simpa [c] using congrFun this i
  have hcard : Fintype.card F = Module.finrank ℝ (V n) := by
    rw [Fintype.card_coe, hF.1, finrank_euclideanSpace_fin]
  set b := basisOfLinearIndependentOfCardEqFinrank' _ hli hcard
  let L : V n →ₗ[ℝ] (ZMod p → ℝ) :=
    { toFun := fun x k => if h : k ∈ F then b.repr x ⟨k, h⟩ else 0
      map_add' := fun x y => by ext k; by_cases h : k ∈ F <;> simp [h]
      map_smul' := fun c x => by ext k; by_cases h : k ∈ F <;> simp [h] }
  refine ⟨LinearMap.toContinuousLinearMap L, fun x => ?_, fun x k hk => by simp [L, hk]⟩
  simp only [LinearMap.coe_toContinuousLinearMap', L, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← Finset.sum_subset (subset_univ F) fun k _ hk => by simp [hk], ← Finset.sum_coe_sort F]
  conv_rhs => rw [← b.sum_repr x]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [b]

/-- The piecewise linear map sending `x = ∑ c k • v k` (`c ≥ 0` supported on a facet) to
`∑ c k • v (k + 1)`. -/
def cyclicMap (v : ZMod p → V n) (x : V n) : V n :=
  ∑ k, Classical.epsilon (IsRep v x) k • v (k + 1)

theorem IsRep.cyclicMap_eq {v : ZMod p → V n} (hc : IsCyclicConfig n v) {x : V n}
    {c : ZMod p → ℝ} (h : IsRep v x c) : cyclicMap v x = ∑ k, c k • v (k + 1) := by
  rw [cyclicMap, (Classical.epsilon_spec ⟨c, h⟩ : IsRep v x _).unique hc h]

theorem IsRep.shift {v : ZMod p → V n} (hc : IsCyclicConfig n v) (hn : 0 < n) (hnp : n < p)
    {x : V n} {c : ZMod p → ℝ} (h : IsRep v x c) :
    IsRep v (∑ k, c k • v (k + 1)) fun k => c (k - 1) := by
  obtain ⟨hc0, ⟨F, hF, hcF⟩, -⟩ := h
  refine ⟨fun k => hc0 _, ⟨_, hF.image_add_one hc hn hnp, fun k hk => hcF _ ?_⟩, ?_⟩
  · rwa [mem_image_add_one] at hk
  · exact Fintype.sum_equiv (Equiv.addRight 1) _ _ fun k => by simp

theorem IsRep.iterate {v : ZMod p → V n} (hc : IsCyclicConfig n v) (hn : 0 < n) (hnp : n < p)
    {x : V n} {c : ZMod p → ℝ} (h : IsRep v x c) (j : ℕ) :
    IsRep v ((cyclicMap v)^[j] x) fun k => c (k - j) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih.cyclicMap_eq hc]
    convert ih.shift hc hn hnp using 2 with k
    push_cast
    ring_nf

theorem IsRep.smul {v : ZMod p → V n} {x : V n} {c : ZMod p → ℝ} (h : IsRep v x c) {t : ℝ}
    (ht : 0 ≤ t) : IsRep v (t • x) (t • c) := by
  obtain ⟨hc0, ⟨F, hF, hcF⟩, rfl⟩ := h
  refine ⟨fun k => mul_nonneg ht (hc0 k), ⟨F, hF, fun k hk => by simp [hcF k hk]⟩, ?_⟩
  rw [Finset.smul_sum]
  simp [smul_smul]

/-- **The piecewise linear action.** For a cyclic configuration of `p > n` points in `ℝ^n`
(`n > 0`), the map `x = ∑ c k • v k ↦ ∑ c k • v (k + 1)` (`c ≥ 0` supported on a facet) is a
homeomorphism `T` of `ℝ^n` that commutes with multiplication by nonnegative scalars, has
`T^p = id`, fixes only `0`, and sends `v k` to `v (k + 1)`. -/
theorem IsCyclicConfig.exists_homeomorph {v : ZMod p → V n} (hc : IsCyclicConfig n v)
    (hn : 0 < n) (hnp : n < p) :
    ∃ T : V n ≃ₜ V n, (∀ t : ℝ, 0 ≤ t → ∀ x, T (t • x) = t • T x) ∧ (⇑T)^[p] = id ∧
      (∀ x, T x = x → x = 0) ∧ ∀ k, T (v k) = v (k + 1) := by
  -- `(cyclicMap v)^[p] = id`
  have hp : (cyclicMap v)^[p] = id := by
    funext x
    obtain ⟨c, hcx⟩ := hc.exists_rep hn x
    have := hcx.iterate hc hn hnp p
    simp only [ZMod.natCast_self, sub_zero] at this
    rw [hcx.2.2] at this ⊢
    rw [this.2.2]
    rfl
  -- continuity: the map is linear on the cone over each facet
  have hcont : Continuous (cyclicMap v) := by
    classical
    choose L hL hL0 using fun F : {F : Finset (ZMod p) // IsFacet v F} => F.2.exists_coeff hc
    set C : {F : Finset (ZMod p) // IsFacet v F} → Set (V n) := fun F => {x | ∀ k, 0 ≤ L F x k}
    have hrep : ∀ F x, x ∈ C F → IsRep v x (L F x) := fun F x hx =>
      ⟨hx, ⟨F.1, F.2, hL0 F x⟩, (hL F x).symm⟩
    refine LocallyFinite.continuous (locallyFinite_of_finite C) ?_ (fun F => ?_) (fun F => ?_)
    · refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
      obtain ⟨c, hc0, ⟨F, hF, hcF⟩, hx⟩ := hc.exists_rep hn x
      refine ⟨⟨F, hF⟩, fun k => ?_⟩
      have := hF.eq_zero_of_sum hc (c := c - L ⟨F, hF⟩ x)
        (fun k hk => by simp [hcF k hk, hL0 ⟨F, hF⟩ x k hk])
        (by simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, hL, ← hx, sub_self])
      rw [← sub_eq_zero.1 (congrFun this k)]
      exact hc0 k
    · rw [show C F = ⋂ k, {x | 0 ≤ L F x k} by ext; simp [C]]
      exact isClosed_iInter fun k => isClosed_le continuous_const
        ((continuous_apply k).comp (L F).continuous)
    · refine ContinuousOn.congr (f := fun x => ∑ k, L F x k • v (k + 1)) ?_ fun x hx =>
        (hrep F x hx).cyclicMap_eq hc
      exact Continuous.continuousOn (continuous_finsetSum _ fun k _ =>
        ((continuous_apply k).comp (L F).continuous).smul continuous_const)
  have hp1 : p = (p - 1) + 1 := (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero (NeZero.ne p))).symm
  let T : V n ≃ₜ V n :=
    { toFun := cyclicMap v
      invFun := (cyclicMap v)^[p - 1]
      left_inv := fun x => by
        rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, ← hp1, hp, id]
      right_inv := fun x => by
        rw [← Function.iterate_succ_apply' (cyclicMap v), Nat.succ_eq_add_one, ← hp1, hp, id]
      continuous_toFun := hcont
      continuous_invFun := hcont.iterate _ }
  refine ⟨T, fun t ht x => ?_, hp, fun x hx => ?_, fun k => ?_⟩
  · obtain ⟨c, hcx⟩ := hc.exists_rep hn x
    show cyclicMap v (t • x) = t • cyclicMap v x
    rw [(hcx.smul ht).cyclicMap_eq hc, hcx.cyclicMap_eq hc, Finset.smul_sum]
    simp [smul_smul]
  · obtain ⟨c, hcx⟩ := hc.exists_rep hn x
    have h1 := hcx.iterate hc hn hnp 1
    have hfx : cyclicMap v x = x := hx
    simp only [Function.iterate_one, hfx, Nat.cast_one] at h1
    have hcc := hcx.unique hc h1
    have hconst : ∀ m : ℕ, c m = c 0 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [← ih]
        have := congrFun hcc (m + 1 : ℕ)
        simpa using this
    obtain ⟨-, ⟨F, hF, hcF⟩, hxc⟩ := hcx
    obtain ⟨j, hj⟩ : ∃ j, j ∉ F := by
      by_contra h
      push Not at h
      have : F = (Finset.univ : Finset (ZMod p)) := Finset.eq_univ_of_forall h
      have := hF.1
      rw [‹F = _›, card_univ, ZMod.card] at this
      omega
    have hc0 : ∀ k, c k = 0 := by
      intro k
      rw [← ZMod.natCast_zmod_val k, hconst, ← hconst j.val, ZMod.natCast_zmod_val]
      exact hcF j hj
    rw [hxc]
    simp [hc0]
  · obtain ⟨F, hF, hkF⟩ := hc.exists_facet_mem hn hnp k
    have hrep : IsRep v (v k) (Pi.single k 1) := by
      refine ⟨fun j => ?_, ⟨F, hF, fun j hj => ?_⟩, ?_⟩
      · by_cases h : j = k <;> simp [h]
      · have : j ≠ k := fun h => hj (h ▸ hkF)
        simp [this]
      · simp [Pi.single_apply]
    show cyclicMap v (v k) = v (k + 1)
    rw [hrep.cyclicMap_eq hc]
    simp [Pi.single_apply]

end Config

/-! ### Points of a convex curve in cyclic order -/

section Curve

/-- **Interpolation.** For a convex closed curve of order `n` in `ℝ^n`, any values at `n`
parameters are attained by an affine function `⟪a, γ⟫ - b`. -/
theorem IsConvexCurve.interp {n : ℕ} {γ : S1 → V n} (hγ : IsConvexCurve n γ) (F : Finset S1)
    (hF : F.card ≤ n) (s : S1 → ℝ) : ∃ (a : V n) (b : ℝ), ∀ t ∈ F, inner ℝ a (γ t) - b = s t := by
  obtain ⟨F', hFF', hcard⟩ := Infinite.exists_superset_card_eq F (n + 1) (by omega)
  let Ψ : (V n × ℝ) →ₗ[ℝ] (F' → ℝ) :=
    { toFun := fun x t => inner ℝ x.1 (γ t) - x.2
      map_add' := fun x y => by ext t; simp [inner_add_left]; ring
      map_smul' := fun c x => by ext t; simp [real_inner_smul_left]; ring }
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨a, b⟩ h
    have hF0 : ∀ t ∈ F', inner ℝ a (γ t) = b := fun t ht => by
      have := congrFun h ⟨t, ht⟩
      simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
      linarith
    by_cases ha : a = 0
    · obtain ⟨t, ht⟩ : F'.Nonempty := card_pos.1 (by omega)
      have := hF0 t ht
      rw [ha, inner_zero_left] at this
      simp [ha, ← this]
    · exfalso
      obtain ⟨hfin, hle⟩ := hγ a ha b
      have hsub : (F' : Set S1) ⊆ {t | inner ℝ a (γ t) = b} := fun t ht => hF0 t ht
      have := Set.ncard_le_ncard hsub hfin
      rw [Set.ncard_coe_finset, hcard] at this
      omega
  have hsurj : Function.Surjective Ψ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self,
        Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hcard])).1 hinj
  obtain ⟨⟨a, b⟩, hab⟩ := hsurj fun t => s t
  exact ⟨a, b, fun t ht => congrFun hab ⟨t, hFF' ht⟩⟩

variable {p n : ℕ} [Fact p.Prime]

/-- Points `u 0 < u 1 < ⋯ < u (p - 1)` of `[0, 1)`, read in `S¹`, on a convex closed curve of
order `n` whose convex hull contains `0` in its interior (in the form `hpos`) form a cyclic
configuration. -/
theorem isCyclicConfig_of_curve {γ : C(S1, V n)} (hγ : IsConvexCurve n γ) {u : ZMod p → ℝ}
    (hu : ∀ k, u k ∈ Ico (0 : ℝ) 1) (hmono : ∀ j k : ZMod p, j.val < k.val → u j < u k)
    (hpos : ∀ a : V n, a ≠ 0 → ∃ k, 0 < inner ℝ a (γ (u k))) :
    IsCyclicConfig n fun k => γ (u k) := by
  have hp := (Fact.out : p.Prime)
  have hp1 : Fact (1 < p) := ⟨hp.one_lt⟩
  set x : ZMod p → S1 := fun k => (u k : S1)
  have hmono' : ∀ j k : ZMod p, j.val ≤ k.val → u j ≤ u k := by
    intro j k h
    rcases h.lt_or_eq with h | h
    · exact (hmono j k h).le
    · rw [ZMod.val_injective p h]
  have hxinj : Function.Injective x := by
    intro j k h
    have h' : u j = u k := (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0)
      (by simpa using hu j) (by simpa using hu k)).1 h
    rcases lt_trichotomy j.val k.val with hjk | hjk | hjk
    · exact absurd h' (hmono j k hjk).ne
    · exact ZMod.val_injective p hjk
    · exact absurd h' (hmono k j hjk).ne'
  -- the end of the arc after `u k`
  set next : ZMod p → ℝ := fun k => if k.val + 1 < p then u (k + 1) else u 0 + 1
  have hval1 : ∀ k : ZMod p, k.val + 1 < p → (k + 1).val = k.val + 1 := fun k hk => by
    rw [ZMod.val_add_of_lt (by rwa [ZMod.val_one]), ZMod.val_one]
  have hnext : ∀ k, ((next k : ℝ) : S1) = x (k + 1) := by
    intro k
    simp only [next, x]
    split_ifs with hk
    · rfl
    · have hk1 : k + 1 = 0 := by
        rw [← ZMod.val_eq_zero, ZMod.val_add, ZMod.val_one]
        have := ZMod.val_lt k
        rw [show k.val + 1 = p by omega, Nat.mod_self]
      rw [hk1, AddCircle.coe_add_period]
  have hlt : ∀ k, u k < next k := by
    intro k
    simp only [next]
    split_ifs with hk
    · exact hmono _ _ (by rw [hval1 k hk]; omega)
    · linarith [(hu k).2, (hu 0).1]
  have hle1 : ∀ k, next k ≤ u 0 + 1 := by
    intro k
    simp only [next]
    split_ifs
    · linarith [(hu (k + 1)).2, (hu 0).1]
    · exact le_rfl
  have hu0 : ∀ k, u 0 ≤ u k := fun k => hmono' 0 k (by simp)
  have hdisj : ∀ j k : ZMod p, j.val < k.val → next j ≤ u k := by
    intro j k hjk
    have hj : j.val + 1 < p := by have := ZMod.val_lt k; omega
    simp only [next, hj, ↓reduceIte]
    exact hmono' _ _ (by rw [hval1 j hj]; omega)
  have hIco : ∀ k, ∀ z ∈ Ioo (u k) (next k), z ∈ Ico (u 0) (u 0 + 1) := fun k z hz =>
    ⟨(hu0 k).trans hz.1.le, hz.2.trans_le (hle1 k)⟩
  refine ⟨hpos, fun a ha b => ?_, fun F hF s => ?_, fun a b => ?_⟩
  · -- zeros
    obtain ⟨hfin, hle⟩ := hγ a ha b
    refine le_trans ?_ ((Set.ncard_eq_toFinset_card _ hfin).symm.le.trans hle |>.trans' le_rfl)
    rw [← card_image_of_injective _ hxinj]
    refine Finset.card_le_card fun t ht => ?_
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ht
    simpa [x] using (mem_filter.1 hk).2
  · -- interpolation
    obtain ⟨a, b, hab⟩ := hγ.interp (F.image x) (card_image_le.trans hF)
      fun t => s (Function.invFun x t)
    refine ⟨a, b, fun k hk => ?_⟩
    have := hab (x k) (Finset.mem_image_of_mem x hk)
    rwa [Function.leftInverse_invFun hxinj k] at this
  · -- sign changes
    set S := univ.filter fun k : ZMod p =>
      (inner ℝ a (γ (u k)) - b) * (inner ℝ a (γ (u (k + 1))) - b) < 0
    by_cases ha : a = 0
    · have : S = ∅ := by
        refine Finset.filter_false_of_mem fun k _ => ?_
        simp only [ha, inner_zero_left, zero_sub, not_lt]
        nlinarith
      simp [this]
    have hz : ∀ k ∈ S, ∃ z ∈ Ioo (u k) (next k), inner ℝ a (γ z) = b := by
      intro k hk
      have hk' := (mem_filter.1 hk).2
      set φ : ℝ → ℝ := fun s => inner ℝ a (γ s) - b
      have hφ : Continuous φ := by fun_prop
      have h1 : φ (next k) = inner ℝ a (γ (u (k + 1))) - b := by
        simp only [φ]; rw [hnext k]
      rw [← h1] at hk'
      rcases mul_neg_iff.1 hk' with ⟨hpos', hneg⟩ | ⟨hneg, hpos'⟩
      · obtain ⟨z, hz, hz0⟩ := intermediate_value_Ioo' (hlt k).le hφ.continuousOn ⟨hneg, hpos'⟩
        exact ⟨z, hz, by simp only [φ] at hz0; linarith⟩
      · obtain ⟨z, hz, hz0⟩ := intermediate_value_Ioo (hlt k).le hφ.continuousOn ⟨hneg, hpos'⟩
        exact ⟨z, hz, by simp only [φ] at hz0; linarith⟩
    choose! z hzI hz0 using hz
    obtain ⟨hfin, hle⟩ := hγ a ha b
    have hinj : Set.InjOn (fun k => ((z k : ℝ) : S1)) S := by
      intro j hj k hk h
      have h' : z j = z k := (AddCircle.coe_eq_coe_iff_of_mem_Ico (hIco j _ (hzI j hj))
        (hIco k _ (hzI k hk))).1 h
      rcases lt_trichotomy j.val k.val with hjk | hjk | hjk
      · linarith [(hzI j hj).2, (hzI k hk).1, hdisj j k hjk]
      · exact ZMod.val_injective p hjk
      · linarith [(hzI k hk).2, (hzI j hj).1, hdisj k j hjk]
    rw [← card_image_of_injOn hinj]
    refine le_trans (Finset.card_le_card fun t ht => ?_)
      ((Set.ncard_eq_toFinset_card _ hfin).symm.le.trans hle)
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ht
    simpa using hz0 k hk

end Curve

/-! ### Choosing the points -/

/-- If `0` is an interior point of the convex hull of a curve, finitely many points of the curve
already have a point with `⟪a, γ t⟫ > 0` for every `a ≠ 0`. -/
theorem exists_finset_inner_pos {n : ℕ} (γ : C(S1, V n))
    (h0 : (0 : V n) ∈ interior (convexHull ℝ (range γ))) :
    ∃ T0 : Finset S1, ∀ a : V n, a ≠ 0 → ∃ t ∈ T0, 0 < inner ℝ a (γ t) := by
  have hpt : ∀ a : V n, a ≠ 0 → ∃ t, 0 < inner ℝ a (γ t) := by
    intro a ha
    by_contra h
    push Not at h
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior 0 h0
    have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
    set c := r / (2 * ‖a‖)
    have hc : 0 < c := by positivity
    have hmem : c • a ∈ convexHull ℝ (range γ) := by
      refine interior_subset (hball ?_)
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hc.le]
      have : c * ‖a‖ = r / 2 := by simp only [c]; field_simp
      linarith
    have hsub : convexHull ℝ (range γ) ⊆ {x | inner ℝ a x ≤ 0} :=
      convexHull_min (by rintro _ ⟨t, rfl⟩; exact h t)
        (convex_halfSpace_le (innerₛₗ ℝ a).isLinear 0)
    have := hsub hmem
    simp only [mem_ofPred_eq, real_inner_smul_right, real_inner_self_eq_norm_sq] at this
    nlinarith [mul_pos hc (pow_pos ha' 2)]
  set U : S1 → Set (V n) := fun t => {a | 0 < inner ℝ a (γ t)}
  have hU : ∀ t, IsOpen (U t) := fun t => isOpen_lt continuous_const (by fun_prop)
  obtain ⟨T0, hT0⟩ := (isCompact_sphere (0 : V n) 1).elim_finite_subcover U hU fun a ha => by
    have ha0 : a ≠ 0 := by
      rintro rfl
      simp at ha
    obtain ⟨t, ht⟩ := hpt a ha0
    exact mem_iUnion.2 ⟨t, ht⟩
  refine ⟨T0, fun a ha => ?_⟩
  have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hmem : ‖a‖⁻¹ • a ∈ Metric.sphere (0 : V n) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ha'.le),
      inv_mul_cancel₀ ha'.ne']
  obtain ⟨t, ht, hta⟩ := mem_iUnion₂.1 (hT0 hmem)
  refine ⟨t, ht, ?_⟩
  simp only [U, mem_ofPred_eq, real_inner_smul_left] at hta
  exact (mul_pos_iff_of_pos_left (inv_pos.2 ha')).1 hta

/-- For any finite set `T0 ⊆ S¹`, any `ε > 0` and any `N`, there are a prime `p > N` and points
`u 0 < ⋯ < u (p - 1)` of `[0, 1)` whose images in `S¹` contain `T0` and are `ε`-dense. -/
theorem exists_cyclic_sample (T0 : Finset S1) {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ ∃ u : ZMod p → ℝ, (∀ k, u k ∈ Ico (0 : ℝ) 1) ∧
      (∀ j k : ZMod p, j.val < k.val → u j < u k) ∧ (∀ t ∈ T0, ∃ k, (u k : S1) = t) ∧
      ∀ t : S1, ∃ k, dist t (u k : S1) < ε := by
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
  set grid : Finset S1 := (Finset.range (M + 1)).image fun j : ℕ => ((j / (M + 1 : ℝ) : ℝ) : S1)
  set A := T0 ∪ grid
  obtain ⟨p, hpm, hp⟩ := Nat.exists_infinite_primes (A.card + N + 1)
  obtain ⟨B, hAB, hB⟩ := Infinite.exists_superset_card_eq A p (by omega)
  have : Fact p.Prime := ⟨hp⟩
  have hr : ∀ t : S1, ∃ s : ℝ, s ∈ Ico (0 : ℝ) 1 ∧ (s : S1) = t := exists_rep_Ico_S1
  choose r hrI hrt using hr
  have hrinj : Function.Injective r := fun s t h => by rw [← hrt s, ← hrt t, h]
  set R := B.image r
  have hR : R.card = p := by rw [card_image_of_injective _ hrinj, hB]
  set e := R.orderEmbOfFin hR
  -- every point of `B` is one of the `u k`
  have hcov : ∀ t ∈ B, ∃ k : ZMod p, ((e ⟨k.val, ZMod.val_lt k⟩ : ℝ) : S1) = t := by
    intro t ht
    have : r t ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_image_of_mem r ht
    obtain ⟨i, hi⟩ := this
    refine ⟨(i.val : ZMod p), ?_⟩
    have hval : ((i.val : ZMod p)).val = i.val := ZMod.val_cast_of_lt i.2
    simp only [hval, Fin.eta, hi, hrt]
  refine ⟨p, hp, by omega, fun k => e ⟨k.val, ZMod.val_lt k⟩, fun k => ?_, fun j k hjk => ?_,
    ?_, ?_⟩
  · obtain ⟨t, -, ht⟩ := Finset.mem_image.1 (R.orderEmbOfFin_mem hR ⟨k.val, ZMod.val_lt k⟩)
    show e ⟨k.val, ZMod.val_lt k⟩ ∈ Set.Ico (0 : ℝ) 1
    rw [show e ⟨k.val, ZMod.val_lt k⟩ = r t from ht.symm]
    exact hrI t
  · exact e.strictMono (Fin.mk_lt_mk.2 hjk)
  · exact fun t ht => hcov t (hAB (mem_union_left _ ht))
  · intro t
    set s := r t
    set j := ⌊s * (M + 1)⌋₊
    have hM1 : (0 : ℝ) < M + 1 := by positivity
    have hj : j < M + 1 := by
      have : s * (M + 1) < M + 1 := by nlinarith [(hrI t).2]
      exact_mod_cast (Nat.floor_lt (by nlinarith [(hrI t).1])).2 (by exact_mod_cast this)
    have hgrid : ((j / (M + 1 : ℝ) : ℝ) : S1) ∈ B :=
      hAB (mem_union_right _ (Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, rfl⟩))
    obtain ⟨k, hk⟩ := hcov _ hgrid
    refine ⟨k, ?_⟩
    rw [hk, ← hrt t, dist_eq_norm, ← AddCircle.coe_sub]
    refine (QuotientAddGroup.norm_mk_le_norm).trans_lt ?_
    have h1 : (j : ℝ) ≤ s * (M + 1) := Nat.floor_le (by nlinarith [(hrI t).1])
    have h2 : s * (M + 1) < j + 1 := Nat.lt_floor_add_one _
    rw [Real.norm_eq_abs, abs_lt]
    have e1 : (j : ℝ) / (M + 1) ≤ s := by rw [div_le_iff₀ hM1]; linarith
    have e2 : s < (j + 1) / (M + 1) := by rw [lt_div_iff₀ hM1]; linarith
    have e3 : ((j : ℝ) + 1) / (M + 1) = j / (M + 1) + 1 / (M + 1) := by ring
    constructor <;> linarith

/-- **Lemma 4.1.** Let `γ : S¹ → ℝ^{2d}` be a convex closed curve (every affine hyperplane meets
it in at most `2d` parameters) with `0` in the interior of its convex hull, let `ε > 0`, and let
`N` be a natural number. Then there are a prime `p > N` and points `x_k`, `k ∈ ℤ/p`, of `S¹` in
cyclic order (`x_k` is the image of `u k`, `0 ≤ u 0 < u 1 < ⋯ < u (p - 1) < 1`) that are `ε`-dense,
and a homeomorphism `T` of `ℝ^{2d}` with `T^p = id` (an action of `ℤ/p`) that commutes with
multiplication by nonnegative scalars, has no fixed point other than `0` for `T, T², …, T^{p-1}`,
and sends `γ(x_k)` to `γ(x_{k+1})`. -/
theorem lemma_4_1 {d : ℕ} (γ : C(S1, V (2 * d))) (hγ : IsConvexCurve (2 * d) γ)
    (h0 : (0 : V (2 * d)) ∈ interior (convexHull ℝ (range γ))) {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ ∃ u : ZMod p → ℝ, (∀ k, u k ∈ Ico (0 : ℝ) 1) ∧
      (∀ j k : ZMod p, j.val < k.val → u j < u k) ∧ (∀ t : S1, ∃ k, dist t (u k : S1) < ε) ∧
      ∃ T : V (2 * d) ≃ₜ V (2 * d), (∀ c : ℝ, 0 ≤ c → ∀ v, T (c • v) = c • T v) ∧
        (⇑T)^[p] = id ∧ (∀ j, 0 < j → j < p → ∀ v, (⇑T)^[j] v = v → v = 0) ∧
        ∀ k, T (γ (u k)) = γ (u (k + 1)) := by
  obtain ⟨T0, hT0⟩ := exists_finset_inner_pos γ h0
  obtain ⟨p, hp, hNp, u, hu, hmono, hT0u, hdense⟩ := exists_cyclic_sample T0 hε (N + 2 * d)
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨p, hp, by omega, u, hu, hmono, hdense, ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hsub : ∀ v w : V (2 * 0), v = w := fun v w => by ext i; exact i.elim0
    refine ⟨Homeomorph.refl _, fun c _ v => hsub _ _, ?_, fun j _ _ v _ => hsub _ _,
      fun k => hsub _ _⟩
    funext v
    exact hsub _ _
  have hc : IsCyclicConfig (2 * d) fun k => γ (u k) := by
    refine isCyclicConfig_of_curve hγ hu hmono fun a ha => ?_
    obtain ⟨t, ht, hta⟩ := hT0 a ha
    obtain ⟨k, rfl⟩ := hT0u t ht
    exact ⟨k, hta⟩
  obtain ⟨T, hhom, hTp, hfix, horb⟩ := hc.exists_homeomorph (by omega) (by omega)
  refine ⟨T, hhom, hTp, fun j hj0 hjp v hv => hfix v ?_, horb⟩
  have h1 : Function.IsPeriodicPt T j v := hv
  have h2 : Function.IsPeriodicPt T p v := by
    show (⇑T)^[p] v = v
    rw [hTp, id]
  have hcop : j.gcd p = 1 := Nat.Coprime.symm
    ((Nat.Prime.coprime_iff_not_dvd hp).2 (Nat.not_dvd_of_pos_of_lt hj0 hjp))
  have := h1.gcd h2
  rw [hcop] at this
  exact this

end ZeroMeanRoots
