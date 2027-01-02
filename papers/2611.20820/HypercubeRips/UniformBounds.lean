module

public import HypercubeRips.Escape
public import HypercubeRips.PuncturedBalls
public import TopComb.Leray.ThetaIteratedLinks

@[expose] public section

/-!
# Upper bounds that do not depend on the dimension

Section 5 of arXiv:2611.20820.

* `HypercubeRips.HypothesisS r`: Hypothesis `(S_r)`, the binary case of the skew set-pair theorem
  for the Hamming distance; `HypercubeRips.hypothesisS` proves it for all `r`, from
  `HypercubeRips.theorem_5_2` (Gao and Zhao).
* `HypercubeRips.lemma_5_1`: the invariant `d'(VR(Z; r))` and separated sequences.
* `HypercubeRips.conjecture_5_9_of_small`: Conjecture 5.9 for `r ≤ 2` and for `n = r + 1`.
* `HypercubeRips.theorem_5_3`: `d'(VR(I_n; r)) ≤ 2^(r+1)`.
* `HypercubeRips.lemma_5_5`, `HypercubeRips.lemma_5_5_exists`: links of faces and the padding of
  separated sequences.
* `HypercubeRips.theorem_5_7`: `θ(VR(Y; r)) ≤ 2^(r+1) - 4` for `r ≥ 2`.
* `HypercubeRips.corollary_5_8_a`, `HypercubeRips.theorem_1_4_a`, `HypercubeRips.theorem_1_4_b`: the
  combined bounds.

The theorems with the suffix `_of_hypothesisS` assume Hypothesis `(S_r)`, as in the paper; the
theorems without the suffix, which are listed here, do not assume it, as `hypothesisS` proves it.
-/

open Finset TopComb TopComb.Leray HypercubeRips.Point

namespace HypercubeRips

variable {n r : ℕ}

/-! ### The skew set-pair theorem -/

/-- **The skew set-pair theorem of Gao and Zhao for the Hamming distance** (Theorem 5.2 of
arXiv:2611.20820): if `d(aᵢ, bᵢ) ≥ t + 1` for all `i` and `d(aᵢ, bⱼ) ≤ t` for `i < j`, there are at
most `2^(t+1)` pairs. -/
theorem theorem_5_2 {A : Type*} [DecidableEq A] {n m t : ℕ} (a b : Fin m → Fin n → A)
    (h : ∀ i, t + 1 ≤ hammingDist (a i) (b i))
    (h' : ∀ i j, i < j → hammingDist (a i) (b j) ≤ t) : m ≤ 2 ^ (t + 1) :=
  card_le_two_pow_of_skew_hammingDist a b h h'

/-- Theorem 5.2 of arXiv:2611.20820, sharpness: for an alphabet with at least two letters and
`n > t` there are `2^(t+1)` such pairs, even with `d(aᵢ, bⱼ) ≤ t` for all `i ≠ j`. -/
theorem theorem_5_2_sharp {A : Type*} [DecidableEq A] [Nontrivial A] {n t : ℕ} (h : t < n) :
    ∃ a b : Fin (2 ^ (t + 1)) → Fin n → A, (∀ i, t + 1 ≤ hammingDist (a i) (b i)) ∧
      ∀ i j, i ≠ j → hammingDist (a i) (b j) ≤ t := by
  obtain ⟨s, hs⟩ := exists_card_eq h
  have hc : #(subcube s (fun _ => false)) = 2 ^ (t + 1) := by rw [card_subcube, hs]
  let e := (subcube s (fun _ => false)).equivFinOfCardEq hc
  obtain ⟨p, q, hpq⟩ := exists_pair_ne A
  let f : Bool → A := fun b => if b then p else q
  have hf : Function.Injective f := fun x y hxy => by
    cases x <;> cases y <;> simp_all [f, hpq.symm]
  refine ⟨fun i j => f ((e.symm i).1 j), fun i j => f (flip s (e.symm i).1 j), fun i => ?_,
    fun i j hij => ?_⟩
  · refine le_trans (Nat.le_of_eq ?_) (hammingDist_comp (fun _ => f) fun _ => hf).ge
    rw [hammingDist_flip, hs]
  · refine (hammingDist_comp (fun _ => f) fun _ => hf).le.trans (not_lt.1 fun hcon => hij ?_)
    have h1 := (theorem_3_2_matching hs (e.symm i).2 (flip_mem_subcube (e.symm j).2)).1 hcon
    exact e.symm.injective (Subtype.ext (flip_injective s h1).symm)

/-- **Hypothesis `(S_r)`** of arXiv:2611.20820: for every `n > r`, if `(a₁, b₁), …, (a_k, b_k)` are
pairs of points of the cube of dimension `n` such that `d(aᵢ, bᵢ) > r` for every `i` and
`d(aᵢ, bⱼ) ≤ r` whenever `i < j`, then `k ≤ 2^(r+1)`. -/
def HypothesisS (r : ℕ) : Prop :=
  ∀ n, r < n → ∀ (k : ℕ) (a b : Fin k → Point n), (∀ i, r < hammingDist (a i) (b i)) →
    (∀ i j, i < j → hammingDist (a i) (b j) ≤ r) → k ≤ 2 ^ (r + 1)

/-- Hypothesis `(S_r)` holds for every `r`, by the theorem of Gao and Zhao. -/
theorem hypothesisS (r : ℕ) : HypothesisS r := fun _ _ _ a b h h' => theorem_5_2 a b h h'

/-! ### Separated sequences and Lew's invariant -/

/-- **Lemma 5.1 of arXiv:2611.20820**: `d'(VR(Z; r))` is the greatest length of a sequence of points
`vᵢ` of `Z`, pairwise at distance at most `r`, that is `r`-separated with witnesses `wᵢ` in `Z`:
`d(wᵢ, vᵢ) ≥ r + 1`, and `d(wᵢ, vⱼ) ≤ r` for `j < i`. -/
theorem lemma_5_1 (Z : Finset (Point n)) (r d : ℕ) :
    lewNumber (rips Z r) ≤ d ↔ ∀ (k : ℕ) (v w : Fin k → Point n), (∀ i, v i ∈ Z ∧ w i ∈ Z) →
      (∀ i j, hammingDist (v i) (v j) ≤ r) → (∀ i, r + 1 ≤ hammingDist (w i) (v i)) →
      (∀ i j, j < i → hammingDist (w i) (v j) ≤ r) → k ≤ d := by
  rw [lewNumber_le_iff, rips_eq_induced, proposition_3_1_flag]
  constructor
  · intro h k v w h0 h1 h2 h3
    have hinj : Function.Injective v := fun i j e => by
      rcases lt_trichotomy i j with hij | hij | hij
      · have := h3 j i hij
        rw [e] at this
        exact absurd (h2 j) (by omega)
      · exact hij
      · have := h3 i j hij
        rw [← e] at this
        exact absurd (h2 i) (by omega)
    obtain ⟨v', τ, h4⟩ := (exists_isExclusionSequence_induced_iff (farGraph n r) Z).2
      ⟨v, w, h0, hinj, fun i j => not_lt.2 (h1 i j),
        fun i => show r < hammingDist _ _ from hammingDist_comm (w i) (v i) ▸ h2 i,
        fun i j hij => not_lt.2 (hammingDist_comm (w i) (v j) ▸ h3 i j hij)⟩
    exact h k v' τ h4
  · intro h k v τ h4
    obtain ⟨p, q, h0, -, h1, h2, h3⟩ :=
      (exists_isExclusionSequence_induced_iff (farGraph n r) Z).1 ⟨v, τ, h4⟩
    exact h k p q h0 (fun i j => not_lt.1 (h1 i j))
      (fun i => hammingDist_comm (p i) (q i) ▸ h2 i)
      fun i j hij => hammingDist_comm (p j) (q i) ▸ not_lt.1 (h3 i j hij)

/-- **Conjecture 5.9 of arXiv:2611.20820** for `n > r` with `r ∈ {1, 2}` or `n = r + 1`: if the
points `vᵢ` are pairwise at distance at most `r`, `d(wᵢ, vᵢ) ≥ r + 1` for every `i` and
`d(wᵢ, vⱼ) ≤ r` whenever `j < i`, then there are at most `2^r` of them. -/
theorem conjecture_5_9_of_small (h : r < n) (hc : r = 1 ∨ r = 2 ∨ n = r + 1) {k : ℕ}
    (v w : Fin k → Point n) (h1 : ∀ i j, hammingDist (v i) (v j) ≤ r)
    (h2 : ∀ i, r + 1 ≤ hammingDist (w i) (v i)) (h3 : ∀ i j, j < i → hammingDist (w i) (v j) ≤ r) :
    k ≤ 2 ^ r :=
  (lemma_5_1 univ r (2 ^ r)).1 (by exact_mod_cast (theorem_1_1_lew h hc).le) k v w
    (fun _ => ⟨mem_univ _, mem_univ _⟩) h1 h2 h3

/-- **Theorem 5.3 of arXiv:2611.20820**, under Hypothesis `(S_r)`: for `n > r`,
`2^r ≤ L_k(VR(I_n; r)) ≤ C(VR(I_n; r)) ≤ θ(VR(I_n; r)) ≤ d'(VR(I_n; r)) ≤ 2^(r+1)`. -/
theorem theorem_5_3_of_hypothesisS (k : Type*) [Field k] (h : r < n) (hS : HypothesisS r) :
    2 ^ r ≤ leray k (cubeRips n r) ∧
      leray k (cubeRips n r) ≤ collapsibilityNumber (cubeRips n r) ∧
      collapsibilityNumber (cubeRips n r) ≤ thetaNumber (cubeRips n r) ∧
      thetaNumber (cubeRips n r) ≤ lewNumber (cubeRips n r) ∧
      lewNumber (cubeRips n r) ≤ 2 ^ (r + 1) := by
  have h1 := chain_rips k (univ : Finset (Point n)) r
  obtain ⟨-, h2, h3, -⟩ := theorem_3_2 k h
  refine ⟨h3 ▸ h2, h1.1, h1.2.1, h1.2.2.1, ?_⟩
  have h4 := (lemma_5_1 (univ : Finset (Point n)) r (2 ^ (r + 1))).2 fun m v w _ _ h5 h6 =>
    hS n h m v w (fun i => hammingDist_comm (w i) (v i) ▸ h5 i)
      fun i j hij => hammingDist_comm (w j) (v i) ▸ h6 j i hij
  exact_mod_cast h4

/-- **Theorem 5.3 of arXiv:2611.20820**, with `(S_r)` proved. -/
theorem theorem_5_3 (k : Type*) [Field k] (h : r < n) :
    2 ^ r ≤ leray k (cubeRips n r) ∧
      leray k (cubeRips n r) ≤ collapsibilityNumber (cubeRips n r) ∧
      collapsibilityNumber (cubeRips n r) ≤ thetaNumber (cubeRips n r) ∧
      thetaNumber (cubeRips n r) ≤ lewNumber (cubeRips n r) ∧
      lewNumber (cubeRips n r) ≤ 2 ^ (r + 1) :=
  theorem_5_3_of_hypothesisS k h (hypothesisS r)

/-! ### Links of faces -/

/-- The points outside `σ` at distance at most `r` from all points of `σ`. -/
def commonBall (σ : Finset (Point n)) (r : ℕ) : Finset (Point n) :=
  {x | x ∉ σ ∧ ∀ y ∈ σ, hammingDist x y ≤ r}

theorem mem_commonBall {σ : Finset (Point n)} {x : Point n} :
    x ∈ commonBall σ r ↔ x ∉ σ ∧ ∀ y ∈ σ, hammingDist x y ≤ r := by simp [commonBall]

/-- The link of a face of `VR(I_n; r)` is the Vietoris–Rips complex of the points outside the face
that are close to all its points. -/
theorem link_cubeRips_face {σ : Finset (Point n)} (hσ : σ ∈ cubeRips n r) :
    link (cubeRips n r) σ = rips (commonBall σ r) r := by
  ext s
  rw [mem_link, mem_cubeRips, mem_rips]
  rw [mem_cubeRips] at hσ
  simp only [mem_union]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun x hx => mem_commonBall.2 ⟨disjoint_left.1 h1 hx, fun y hy =>
      h2 x (.inl hx) y (.inr hy)⟩, fun x hx y hy => h2 x (.inl hx) y (.inl hy)⟩
  · rintro ⟨h1, h2⟩
    have h3 : ∀ x ∈ s, x ∉ σ ∧ ∀ y ∈ σ, hammingDist x y ≤ r := fun x hx =>
      mem_commonBall.1 (h1 hx)
    refine ⟨disjoint_left.2 fun x hx => (h3 x hx).1, ?_⟩
    rintro x (hx | hx) y (hy | hy)
    · exact h2 x hx y hy
    · exact (h3 x hx).2 y hy
    · exact hammingDist_comm y x ▸ (h3 y hy).2 x hx
    · exact hσ x hx y hy

/-- **Lemma 5.5 of arXiv:2611.20820** (padding lemma), under Hypothesis `(S_r)`. Let
`σ = {u₁, …, u_s}` be a face of `VR(I_n; r)` with `s` vertices, `n > r`. Suppose that there are
points `y_ℓ`, `x_ℓ` with `d(y_ℓ, u_ℓ) ≥ r + 1`, `d(y_ℓ, u_j) ≤ r` for `j < ℓ`, `d(x_ℓ, u_ℓ) ≥ r + 1`
and `d(x_ℓ, u_j) ≤ r` for `j > ℓ`. Then `d'(lk σ) + 2s ≤ 2^(r+1)`. -/
theorem lemma_5_5_of_hypothesisS (h : r < n) (hS : HypothesisS r) {s : ℕ} (u y x : Fin s → Point n)
    (hσ : univ.image u ∈ cubeRips n r)
    (hy : ∀ l, r + 1 ≤ hammingDist (y l) (u l) ∧ ∀ j < l, hammingDist (y l) (u j) ≤ r)
    (hx : ∀ l, r + 1 ≤ hammingDist (x l) (u l) ∧ ∀ j > l, hammingDist (x l) (u j) ≤ r) :
    lewNumber (link (cubeRips n r) (univ.image u)) + 2 * s ≤ 2 ^ (r + 1) := by
  rw [link_cubeRips_face hσ]
  have hu : ∀ i j, hammingDist (u i) (u j) ≤ r := fun i j => mem_cubeRips.1 hσ _
    (mem_image_of_mem u (mem_univ i)) _ (mem_image_of_mem u (mem_univ j))
  have hZ : ∀ z ∈ commonBall (univ.image u) r, ∀ i, hammingDist z (u i) ≤ r := fun z hz i =>
    (mem_commonBall.1 hz).2 _ (mem_image_of_mem u (mem_univ i))
  have key : ∀ (k : ℕ) (v w : Fin k → Point n),
      (∀ i, v i ∈ commonBall (univ.image u) r ∧ w i ∈ commonBall (univ.image u) r) →
      (∀ i, r + 1 ≤ hammingDist (w i) (v i)) →
      (∀ i j, j < i → hammingDist (w i) (v j) ≤ r) → k + 2 * s ≤ 2 ^ (r + 1) := by
    intro k v w h0 h1 h2
    have h3 := hS n h (s + k + s) (Fin.append (Fin.append u v) x) (Fin.append (Fin.append y w) u)
      (fun i => ?_) fun i j hij => ?_
    · omega
    · induction i using Fin.addCases with
      | left i =>
        induction i using Fin.addCases with
        | left i => simpa only [Fin.append_left, hammingDist_comm (u i)] using
            Nat.lt_of_succ_le (hy i).1
        | right i =>
          simpa only [Fin.append_left, Fin.append_right, hammingDist_comm (v i)] using
            Nat.lt_of_succ_le (h1 i)
      | right i => simpa only [Fin.append_right] using Nat.lt_of_succ_le (hx i).1
    · induction i using Fin.addCases with
      | left i =>
        induction i using Fin.addCases with
        | left i =>
          induction j using Fin.addCases with
          | left j =>
            induction j using Fin.addCases with
            | left j =>
              simp only [Fin.append_left]
              rw [hammingDist_comm]
              exact (hy j).2 i hij
            | right j =>
              simp only [Fin.append_left, Fin.append_right]
              rw [hammingDist_comm]
              exact hZ _ (h0 j).2 i
          | right j =>
            simp only [Fin.append_left, Fin.append_right]
            exact hu i j
        | right i =>
          induction j using Fin.addCases with
          | left j =>
            induction j using Fin.addCases with
            | left j =>
              have h4 : s + i.1 < j.1 := hij
              omega
            | right j =>
              simp only [Fin.append_left, Fin.append_right]
              rw [hammingDist_comm]
              have h4 : s + i.1 < s + j.1 := hij
              exact h2 j i (Fin.lt_def.2 (by omega))
          | right j =>
            simp only [Fin.append_left, Fin.append_right]
            exact hZ _ (h0 i).1 j
      | right i =>
        induction j using Fin.addCases with
        | left j =>
          have h4 : s + k + i.1 < j.1 := hij
          omega
        | right j =>
          simp only [Fin.append_right]
          have h4 : s + k + i.1 < s + k + j.1 := hij
          exact (hx i).2 j (Fin.lt_def.2 (by omega))
  have h1 := key 0 Fin.elim0 Fin.elim0 (fun i => i.elim0) (fun i => i.elim0) fun i => i.elim0
  have h2 := (lemma_5_1 (commonBall (univ.image u) r) r (2 ^ (r + 1) - 2 * s)).2
    fun k v w h0 _ h3 h4 => by
      have := key k v w h0 h3 h4
      omega
  refine (add_le_add_left h2 _).trans ?_
  norm_cast
  omega

/-- **Lemma 5.5 of arXiv:2611.20820** (padding lemma), with `(S_r)` proved. -/
theorem lemma_5_5 (h : r < n) {s : ℕ} (u y x : Fin s → Point n)
    (hσ : univ.image u ∈ cubeRips n r)
    (hy : ∀ l, r + 1 ≤ hammingDist (y l) (u l) ∧ ∀ j < l, hammingDist (y l) (u j) ≤ r)
    (hx : ∀ l, r + 1 ≤ hammingDist (x l) (u l) ∧ ∀ j > l, hammingDist (x l) (u j) ≤ r) :
    lewNumber (link (cubeRips n r) (univ.image u)) + 2 * s ≤ 2 ^ (r + 1) :=
  lemma_5_5_of_hypothesisS h (hypothesisS r) u y x hσ hy hx

/-- **Lemma 5.5 of arXiv:2611.20820**, the existence of the points: for a face with at most four
vertices, in any order, there are points `y_ℓ` and `x_ℓ` as in the lemma. -/
theorem lemma_5_5_exists (h : r < n) {s : ℕ} (hs : s ≤ 4) {u : Fin s → Point n}
    (hu : Function.Injective u) (hσ : univ.image u ∈ cubeRips n r) :
    ∃ y x : Fin s → Point n,
      (∀ l, r + 1 ≤ hammingDist (y l) (u l) ∧ ∀ j < l, hammingDist (y l) (u j) ≤ r) ∧
      ∀ l, r + 1 ≤ hammingDist (x l) (u l) ∧ ∀ j > l, hammingDist (x l) (u j) ≤ r := by
  have hd : ∀ i j, hammingDist (u i) (u j) ≤ r := fun i j => mem_cubeRips.1 hσ _
    (mem_image_of_mem u (mem_univ i)) _ (mem_image_of_mem u (mem_univ j))
  have key : ∀ (l : Fin s) (J : Finset (Fin s)), l ∉ J →
      ∃ z, r + 1 ≤ hammingDist z (u l) ∧ ∀ j ∈ J, hammingDist z (u j) ≤ r := fun l J hJ => by
    obtain ⟨z, h1, h2⟩ := lemma_5_4 h (u := u l) (A := J.image u) (by simpa [hu.eq_iff] using hJ)
      (by
        rw [card_image_of_injective _ hu]
        have := card_le_card (subset_erase.2 ⟨subset_univ J, hJ⟩)
        rw [card_erase_of_mem (mem_univ l), card_univ, Fintype.card_fin] at this
        omega)
      (by
        rw [← image_insert]
        simp only [forall_mem_image]
        exact fun i _ j _ => hd i j)
    exact ⟨z, h1, fun j hj => h2 _ (mem_image_of_mem u hj)⟩
  choose y hy using fun l : Fin s => key l (univ.filter (· < l)) (by simp)
  choose x hx using fun l : Fin s => key l (univ.filter (l < ·)) (by simp)
  exact ⟨y, x, fun l => ⟨(hy l).1, fun j hj => (hy l).2 j (by simpa using hj)⟩,
    fun l => ⟨(hx l).1, fun j hj => (hx l).2 j (by simpa using hj)⟩⟩

/-! ### The improved bound -/

/-- **Theorem 5.7 of arXiv:2611.20820**, under Hypothesis `(S_r)`: for `n > r ≥ 2` and every set `Y`
of points, `L_k(VR(Y; r)) ≤ C(VR(Y; r)) ≤ θ(VR(Y; r)) ≤ θ(VR(I_n; r)) ≤ 2^(r+1) - 4`. -/
theorem theorem_5_7_of_hypothesisS (k : Type*) [CommRing k] (hr : 2 ≤ r) (h : r < n)
    (hS : HypothesisS r) (Y : Finset (Point n)) :
    leray k (rips Y r) ≤ collapsibilityNumber (rips Y r) ∧
      collapsibilityNumber (rips Y r) ≤ thetaNumber (rips Y r) ∧
      thetaNumber (rips Y r) ≤ thetaNumber (cubeRips n r) ∧
      thetaNumber (cubeRips n r) ≤ (2 ^ (r + 1) - 4 : ℕ) := by
  have h1 := chain_rips k Y r
  have h8 : 8 ≤ 2 ^ (r + 1) := (Nat.pow_le_pow_right two_pos (by omega : 3 ≤ r + 1))
  have hlow := isLowerSet_rips (univ : Finset (Point n)) r
  refine ⟨h1.1, h1.2.1, thetaNumber_rips_mono (subset_univ Y), thetaNumber_le_iff.2
    (ThetaLE.of_forall_card_eq (s := 4) hlow (Set.toFinite _) (empty_mem_rips _ _)
      (fun τ _ hτ _ => by omega) fun σ hσ hcard => ⟨2 ^ (r + 1) - 8, by omega, ?_⟩)⟩
  let u : Fin 4 → Point n := fun i => ((σ.equivFinOfCardEq hcard).symm i).1
  have hu : Function.Injective u :=
    Subtype.val_injective.comp (σ.equivFinOfCardEq hcard).symm.injective
  have hσu : univ.image u = σ := by
    refine eq_of_subset_of_card_le (image_subset_iff.2 fun i _ =>
      ((σ.equivFinOfCardEq hcard).symm i).2) ?_
    rw [card_image_of_injective _ hu, hcard, card_univ, Fintype.card_fin]
  obtain ⟨y, x, hy, hx⟩ := lemma_5_5_exists h le_rfl hu (hσu ▸ hσ)
  have h2 := lemma_5_5_of_hypothesisS h hS u y x (hσu ▸ hσ) hy hx
  rw [hσu] at h2
  refine thetaNumber_le_iff.1 ((thetaNumber_le_lewNumber (isLowerSet_link hlow σ) (Set.toFinite _)
    ⟨disjoint_empty_left _, by rwa [empty_union]⟩).trans ?_)
  change lewNumber (link (cubeRips n r) σ) ≤ _
  have h3 : lewNumber (link (cubeRips n r) σ) ≠ ⊤ := fun e => by
    rw [e, top_add] at h2
    exact absurd h2 (not_le.2 (by exact_mod_cast ENat.natCast_lt_top (2 ^ (r + 1))))
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.1 h3
  rw [← hd] at h2 ⊢
  norm_cast at h2 ⊢
  omega

/-- **Theorem 5.7 of arXiv:2611.20820**, with `(S_r)` proved. -/
theorem theorem_5_7 (k : Type*) [CommRing k] (hr : 2 ≤ r) (h : r < n) (Y : Finset (Point n)) :
    leray k (rips Y r) ≤ collapsibilityNumber (rips Y r) ∧
      collapsibilityNumber (rips Y r) ≤ thetaNumber (rips Y r) ∧
      thetaNumber (rips Y r) ≤ thetaNumber (cubeRips n r) ∧
      thetaNumber (cubeRips n r) ≤ (2 ^ (r + 1) - 4 : ℕ) :=
  theorem_5_7_of_hypothesisS k hr h (hypothesisS r) Y

/-! ### Theorem 1.4 -/

/-- The number `U(n, r) = min {κ(n, r), 2^(r+1) - 4}`. -/
noncomputable def upperBound (n r : ℕ) : ℕ∞ := min (kappa (cubeRips n r)) (2 ^ (r + 1) - 4 : ℕ)

/-- **Corollary 5.8 (a) of arXiv:2611.20820**:
`C(VR(I_n; r)) ≤ θ(VR(I_n; r)) ≤ d'(VR(I_n; r)) ≤ κ(n, r)`. -/
theorem corollary_5_8_a (n r : ℕ) :
    collapsibilityNumber (cubeRips n r) ≤ thetaNumber (cubeRips n r) ∧
      thetaNumber (cubeRips n r) ≤ lewNumber (cubeRips n r) ∧
      lewNumber (cubeRips n r) ≤ kappa (cubeRips n r) :=
  (chain_rips ℤ (univ : Finset (Point n)) r).2

/-- **Theorem 1.4 (a) of arXiv:2611.20820**: for `n > r`,
`2^r = im(H_{n,r}) ≤ L_k(VR(I_n; r)) ≤ C(VR(I_n; r)) ≤ θ(VR(I_n; r)) ≤ d'(VR(I_n; r)) ≤ κ(n, r)`. -/
theorem theorem_1_4_a (k : Type*) [Field k] (h : r < n) :
    2 ^ r = inducedMatchingNumber (farGraph n r) ∧
      inducedMatchingNumber (farGraph n r) ≤ leray k (cubeRips n r) ∧
      leray k (cubeRips n r) ≤ collapsibilityNumber (cubeRips n r) ∧
      collapsibilityNumber (cubeRips n r) ≤ thetaNumber (cubeRips n r) ∧
      thetaNumber (cubeRips n r) ≤ lewNumber (cubeRips n r) ∧
      lewNumber (cubeRips n r) ≤ kappa (cubeRips n r) := by
  have h1 := corollary_3_4 h
  obtain ⟨-, h2, h3, h4, -⟩ := theorem_3_2 k h
  exact ⟨h1.symm, h1 ▸ h3 ▸ h2, h4, corollary_5_8_a n r⟩

/-- **Theorem 1.4 (b) and Corollary 5.8 (b) of arXiv:2611.20820**, under Hypothesis `(S_r)`: for
`n > r ≥ 2`, `d'(VR(I_n; r)) ≤ min {κ(n, r), 2^(r+1)}` and `θ(VR(I_n; r)) ≤ U(n, r) ≤ 2^(r+1) - 4`.
-/
theorem theorem_1_4_b_of_hypothesisS (hr : 2 ≤ r) (h : r < n) (hS : HypothesisS r) :
    lewNumber (cubeRips n r) ≤ min (kappa (cubeRips n r)) (2 ^ (r + 1)) ∧
      thetaNumber (cubeRips n r) ≤ upperBound n r ∧ upperBound n r ≤ (2 ^ (r + 1) - 4 : ℕ) := by
  have h1 := corollary_5_8_a n r
  exact ⟨le_min h1.2.2 (theorem_5_3_of_hypothesisS ℚ h hS).2.2.2.2,
    le_min (h1.2.1.trans h1.2.2) (theorem_5_7_of_hypothesisS ℚ hr h hS univ).2.2.2,
    min_le_right _ _⟩

/-- **Theorem 1.4 (b) and Corollary 5.8 (b) of arXiv:2611.20820**, with `(S_r)` proved. -/
theorem theorem_1_4_b (hr : 2 ≤ r) (h : r < n) :
    lewNumber (cubeRips n r) ≤ min (kappa (cubeRips n r)) (2 ^ (r + 1)) ∧
      thetaNumber (cubeRips n r) ≤ upperBound n r ∧ upperBound n r ≤ (2 ^ (r + 1) - 4 : ℕ) :=
  theorem_1_4_b_of_hypothesisS hr h (hypothesisS r)

end HypercubeRips
