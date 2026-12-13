module

public import TopComb.Basic.Defs

@[expose] public section

/-!
# `d`-intervals, piercing, and the covering sets of Section 4

This file contains the setup of the proof of Theorem 1.3 of arXiv:1710.07722 (Section 4).

* `IsDInterval d h`: `h ⊆ ℝ` is a nonempty union of at most `d` pairwise disjoint closed bounded
  intervals (single points allowed).
* `IsSepDInterval d h`: `h = h⁰ ∪ ⋯ ∪ h^{d-1}` with nonempty closed intervals `h^t ⊆ (t, t + 1)`
  (the paper's `h^{t+1} ⊆ (t, t + 1)`).
* `Pierces k F`: some set of at most `k` reals meets every member of `F`, that is `τ(F) ≤ k`.
* `psum x j = x₀ + ⋯ + x_{j-1}`, the paper's `p_x(j)`, and `slot x j = (p_x(j), p_x(j + 1))`, the
  open interval of length `x_j`.
* `simplexSet G T` (`T ⊆ [k+1]`), the paper's set `A_T` for a hypergraph `G` of `d`-intervals in
  `(0, 1)`, and `prodSet G T` (`T ∈ [k+1]^d`), the paper's set `A_T` on `(Δ_k)^d` for a
  hypergraph `G` of separated `d`-intervals.

For both, the file proves the covering condition from `τ(G) > k` (resp. `τ(G) > kd`), the face
condition (a point of `A_T` has positive coordinates at the indices of `T`), openness, and that
witnesses for index sets that are disjoint (resp. differ in every coordinate) are disjoint.
Indices are `0`-based: `Fin (k + 1)` stands for the paper's `[k + 1]`.
-/

noncomputable section

open Set Finset

namespace ColorfulKomiya

/-! ## `d`-intervals and piercing -/

/-- A **`d`-interval**: a nonempty union of at most `d` pairwise disjoint closed bounded intervals
(single points allowed). -/
def IsDInterval (d : ℕ) (h : Set ℝ) : Prop :=
  ∃ (n : ℕ) (a b : Fin n → ℝ), 0 < n ∧ n ≤ d ∧ (∀ i, a i ≤ b i) ∧
    Pairwise (Function.onFun Disjoint fun i => Set.Icc (a i) (b i)) ∧ h = ⋃ i, Set.Icc (a i) (b i)

/-- A **separated `d`-interval**: `h = h⁰ ∪ ⋯ ∪ h^{d-1}` with nonempty closed intervals
`h^t = [a_t, b_t] ⊆ (t, t + 1)`. -/
def IsSepDInterval (d : ℕ) (h : Set ℝ) : Prop :=
  ∃ a b : Fin d → ℝ, (∀ t : Fin d, (t : ℝ) < a t ∧ a t ≤ b t ∧ b t < t + 1) ∧
    h = ⋃ t, Set.Icc (a t) (b t)

/-- `Pierces k F`: some set of at most `k` real numbers meets every member of `F`, that is,
`τ(F) ≤ k`. -/
def Pierces (k : ℕ) (F : Finset (Set ℝ)) : Prop :=
  ∃ S : Finset ℝ, S.card ≤ k ∧ ∀ h ∈ F, ∃ s ∈ S, s ∈ h

theorem not_pierces_iff {k : ℕ} {F : Finset (Set ℝ)} :
    ¬ Pierces k F ↔ ∀ S : Finset ℝ, S.card ≤ k → ∃ h ∈ F, ∀ s ∈ S, s ∉ h := by
  simp only [Pierces, not_exists, not_and, not_forall]
  exact forall_congr' fun S => imp_congr_right fun _ => by
    constructor
    · rintro ⟨h, hF, hS⟩; exact ⟨h, hF, fun s hs hsh => hS s hs hsh⟩
    · rintro ⟨h, hF, hS⟩; exact ⟨h, hF, fun s hs hsh => hS s hs hsh⟩

theorem Pierces.mono {k l : ℕ} {F : Finset (Set ℝ)} (h : Pierces k F) (hkl : k ≤ l) :
    Pierces l F := by
  obtain ⟨S, hS, hF⟩ := h
  exact ⟨S, hS.trans hkl, hF⟩

theorem IsDInterval.nonempty {d : ℕ} {h : Set ℝ} (hh : IsDInterval d h) : h.Nonempty := by
  obtain ⟨n, a, b, hn, -, hab, -, rfl⟩ := hh
  exact ⟨a ⟨0, hn⟩, mem_iUnion.2 ⟨⟨0, hn⟩, left_mem_Icc.2 (hab _)⟩⟩

/-- There is no `0`-interval. -/
theorem IsDInterval.one_le {d : ℕ} {h : Set ℝ} (hh : IsDInterval d h) : 1 ≤ d := by
  obtain ⟨n, a, b, hn, hnd, -⟩ := hh
  omega

/-- A hypergraph that cannot be pierced by `k` points has a member. -/
theorem exists_mem_of_not_pierces {k : ℕ} {F : Finset (Set ℝ)} (hτ : ¬ Pierces k F) :
    ∃ f, f ∈ F := by
  obtain ⟨f, hf, -⟩ := not_pierces_iff.1 hτ ∅ (by simp)
  exact ⟨f, hf⟩

theorem IsDInterval.isCompact {d : ℕ} {h : Set ℝ} (hh : IsDInterval d h) : IsCompact h := by
  obtain ⟨n, a, b, -, -, -, -, rfl⟩ := hh
  exact isCompact_iUnion fun i => isCompact_Icc

theorem IsSepDInterval.isCompact {d : ℕ} {h : Set ℝ} (hh : IsSepDInterval d h) : IsCompact h := by
  obtain ⟨a, b, -, rfl⟩ := hh
  exact isCompact_iUnion fun i => isCompact_Icc

/-- The components of a separated `d`-interval lie in pairwise disjoint unit intervals. -/
theorem IsSepDInterval.inter_Ioo {d : ℕ} {h : Set ℝ} {a b : Fin d → ℝ}
    (hab : ∀ t : Fin d, (t : ℝ) < a t ∧ a t ≤ b t ∧ b t < t + 1) (hh : h = ⋃ t, Set.Icc (a t) (b t))
    (t : Fin d) : h ∩ Set.Ioo (t : ℝ) (t + 1) = Set.Icc (a t) (b t) := by
  subst hh
  ext y
  simp only [mem_inter_iff, mem_iUnion, Set.mem_Icc, Set.mem_Ioo]
  constructor
  · rintro ⟨⟨s, hs1, hs2⟩, hy1, hy2⟩
    obtain rfl : s = t := by
      have h1 := hab s
      have e1 : (s : ℝ) < t + 1 := by linarith
      have e2 : (t : ℝ) < s + 1 := by linarith
      have h3 : (s : ℕ) < t + 1 := by exact_mod_cast e1
      have h4 : (t : ℕ) < s + 1 := by exact_mod_cast e2
      exact Fin.ext (by omega)
    exact ⟨hs1, hs2⟩
  · rintro ⟨h1, h2⟩
    have := hab t
    exact ⟨⟨t, h1, h2⟩, by linarith, by linarith⟩

/-- Every point of a separated `d`-interval lies in one of the unit intervals `(t, t + 1)`. -/
theorem IsSepDInterval.exists_mem_Ioo {d : ℕ} {h : Set ℝ} (hh : IsSepDInterval d h) {y : ℝ}
    (hy : y ∈ h) : ∃ t : Fin d, y ∈ h ∩ Set.Ioo (t : ℝ) (t + 1) := by
  obtain ⟨a, b, hab, rfl⟩ := hh
  obtain ⟨t, ht⟩ := mem_iUnion.1 hy
  have := hab t
  exact ⟨t, hy, by linarith [ht.1], by linarith [ht.2]⟩

/-- A separated `d`-interval is a `d`-interval (for `d ≥ 1`). -/
theorem IsSepDInterval.isDInterval {d : ℕ} (hd : 0 < d) {h : Set ℝ} (hh : IsSepDInterval d h) :
    IsDInterval d h := by
  obtain ⟨a, b, hab, rfl⟩ := hh
  refine ⟨d, a, b, hd, le_rfl, fun t => (hab t).2.1, fun s t hst => ?_, rfl⟩
  have h1 := IsSepDInterval.inter_Ioo hab rfl s
  have h2 := IsSepDInterval.inter_Ioo hab rfl t
  simp only [Function.onFun]
  rw [← h1, ← h2]
  refine Set.disjoint_left.2 fun y hy1 hy2 => hst ?_
  have e1 : (s : ℝ) < t + 1 := by linarith [hy1.2.1, hy2.2.2]
  have e2 : (t : ℝ) < s + 1 := by linarith [hy2.2.1, hy1.2.2]
  have h3 : (s : ℕ) < t + 1 := by exact_mod_cast e1
  have h4 : (t : ℕ) < s + 1 := by exact_mod_cast e2
  exact Fin.ext (by omega)

/-! ## Rescaling -/

/-- An increasing affine map of `ℝ` sends a `d`-interval to a `d`-interval. -/
theorem IsDInterval.image_affine {d : ℕ} {h : Set ℝ} (hh : IsDInterval d h) {α β : ℝ}
    (hα : 0 < α) : IsDInterval d ((fun y => α * y + β) '' h) := by
  obtain ⟨n, a, b, hn, hnd, hab, hdisj, rfl⟩ := hh
  have hinj : Function.Injective fun y : ℝ => α * y + β := fun y z hyz => by
    simpa [hα.ne'] using hyz
  refine ⟨n, fun i => α * a i + β, fun i => α * b i + β, hn, hnd,
    fun i => by nlinarith [hab i], fun i j hij => ?_, ?_⟩
  · simp only [Function.onFun, ← image_affine_Icc' hα]
    exact (disjoint_image_iff hinj).2 (hdisj hij)
  · rw [image_iUnion]
    simp only [image_affine_Icc' hα]

/-- **Rescaling.** A finite family of `d`-intervals is moved into `(0, 1)` by an increasing affine
map of `ℝ`. -/
theorem exists_affine_image_subset_Ioo {d : ℕ} (F : Finset (Set ℝ))
    (hF : ∀ h ∈ F, IsDInterval d h) :
    ∃ α β : ℝ, 0 < α ∧ ∀ h ∈ F, (fun y => α * y + β) '' h ⊆ Set.Ioo 0 1 := by
  have hb : ∀ h ∈ F, Bornology.IsBounded h := fun h hh => (hF h hh).isCompact.isBounded
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ h ∈ F, h ⊆ Set.Icc (-M) M := by
    choose M hM using fun h (hh : h ∈ F) => (Metric.isBounded_iff_subset_closedBall 0).1 (hb h hh)
    refine ⟨∑ h ∈ F.attach, |M h.1 h.2|, fun h hh y hy => ?_⟩
    have hy' := hM h hh hy
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hy'
    have : M h hh ≤ ∑ h ∈ F.attach, |M h.1 h.2| :=
      (le_abs_self _).trans (Finset.single_le_sum (f := fun h : F => |M h.1 h.2|)
        (fun _ _ => abs_nonneg _) (Finset.mem_attach F ⟨h, hh⟩))
    constructor <;> linarith [abs_le.1 hy']
  refine ⟨1 / (2 * (|M| + 1)), 1 / 2, by positivity, fun h hh => ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hy' := hM h hh hy
  have h1 : -|M| ≤ y := (neg_le_neg (le_abs_self M)).trans hy'.1
  have h2 : y ≤ |M| := hy'.2.trans (le_abs_self M)
  dsimp only
  have e : 1 / (2 * (|M| + 1)) * y = y / (2 * (|M| + 1)) := by ring
  rw [e]
  constructor
  · have : -1 / 2 < y / (2 * (|M| + 1)) := by rw [lt_div_iff₀ (by positivity)]; linarith
    linarith
  · have : y / (2 * (|M| + 1)) < 1 / 2 := by rw [div_lt_iff₀ (by positivity)]; linarith
    linarith

/-- An injective map preserves piercing numbers: `τ(φ(F)) ≤ k` if and only if `τ(F) ≤ k`. -/
theorem pierces_image_iff {k : ℕ} {F : Finset (Set ℝ)} {φ : ℝ → ℝ} (hφ : Function.Bijective φ) :
    Pierces k (F.image fun h => φ '' h) ↔ Pierces k F := by
  classical
  constructor
  · rintro ⟨S, hS, hF⟩
    obtain ⟨ψ, hψ1, hψ2⟩ := Function.bijective_iff_has_inverse.1 hφ
    refine ⟨S.image ψ, card_image_le.trans hS, fun h hh => ?_⟩
    obtain ⟨s, hs, y, hy, rfl⟩ := hF _ (mem_image_of_mem _ hh)
    exact ⟨ψ (φ y), mem_image_of_mem _ hs, by rwa [hψ1]⟩
  · rintro ⟨S, hS, hF⟩
    refine ⟨S.image φ, card_image_le.trans hS, fun h hh => ?_⟩
    obtain ⟨h₀, hh₀, rfl⟩ := Finset.mem_image.1 hh
    obtain ⟨s, hs, hsh⟩ := hF h₀ hh₀
    exact ⟨φ s, mem_image_of_mem _ hs, mem_image_of_mem _ hsh⟩

/-! ## The points `p_x(j)` and the slots -/

variable {k : ℕ}

/-- `psum x j = x₀ + ⋯ + x_{j-1}`: the paper's `p_x(j)`, with `0`-based coordinates. -/
def psum (x : Fin (k + 1) → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ univ.filter (fun i : Fin (k + 1) => (i : ℕ) < j), x i

/-- The open interval `(p_x(j), p_x(j + 1))` of length `x_j`. -/
def slot (x : Fin (k + 1) → ℝ) (j : Fin (k + 1)) : Set ℝ :=
  Set.Ioo (psum x j) (psum x ((j : ℕ) + 1))

@[simp] theorem psum_zero (x : Fin (k + 1) → ℝ) : psum x 0 = 0 := by
  simp [psum]

theorem psum_succ (x : Fin (k + 1) → ℝ) (j : Fin (k + 1)) :
    psum x ((j : ℕ) + 1) = psum x j + x j := by
  unfold psum
  have : (univ.filter fun i : Fin (k + 1) => (i : ℕ) < j + 1) =
      insert j (univ.filter fun i : Fin (k + 1) => (i : ℕ) < j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [this, sum_insert (by simp), add_comm]

theorem psum_of_le (x : Fin (k + 1) → ℝ) {j : ℕ} (hj : k + 1 ≤ j) : psum x j = ∑ i, x i := by
  unfold psum
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  omega

theorem psum_mono {x : Fin (k + 1) → ℝ} (hx : ∀ i, 0 ≤ x i) : Monotone (psum x) := by
  intro j l hjl
  refine sum_le_sum_of_subset_of_nonneg (fun i => ?_) fun i _ _ => hx i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  omega

theorem continuous_psum (j : ℕ) : Continuous fun x : Fin (k + 1) → ℝ => psum x j :=
  continuous_finsetSum _ fun i _ => continuous_apply i

theorem psum_lt_psum_succ_iff (x : Fin (k + 1) → ℝ) (j : Fin (k + 1)) :
    psum x j < psum x ((j : ℕ) + 1) ↔ 0 < x j := by
  rw [psum_succ]; constructor <;> intro h <;> linarith

/-- A slot is nonempty only if its coordinate is positive. -/
theorem pos_of_slot_nonempty {x : Fin (k + 1) → ℝ} {j : Fin (k + 1)} (h : (slot x j).Nonempty) :
    0 < x j := by
  obtain ⟨y, hy1, hy2⟩ := h
  exact (psum_lt_psum_succ_iff x j).1 (hy1.trans hy2)

/-- Distinct slots are disjoint. -/
theorem disjoint_slot {x : Fin (k + 1) → ℝ} (hx : ∀ i, 0 ≤ x i) {j l : Fin (k + 1)} (hjl : j ≠ l) :
    Disjoint (slot x j) (slot x l) := by
  wlog h : j < l generalizing j l
  · exact (this hjl.symm (lt_of_le_of_ne (not_lt.1 h) hjl.symm)).symm
  refine Set.disjoint_left.2 fun y hy1 hy2 => ?_
  have : psum x ((j : ℕ) + 1) ≤ psum x l := psum_mono hx (by omega)
  exact lt_irrefl y (hy1.2.trans_le (this.trans hy2.1.le))

/-- The `k` cut points `p_x(1), …, p_x(k)`. -/
def cuts (x : Fin (k + 1) → ℝ) : Finset ℝ :=
  (Finset.range k).image fun j => psum x (j + 1)

theorem card_cuts_le (x : Fin (k + 1) → ℝ) : (cuts x).card ≤ k :=
  card_image_le.trans (card_range k).le

/-- A point of `(0, 1)` that is not a cut point lies in a slot. -/
theorem exists_mem_slot {x : Fin (k + 1) → ℝ} (hx1 : ∑ i, x i = 1) {y : ℝ} (hy : y ∈ Set.Ioo 0 1)
    (hcut : y ∉ cuts x) : ∃ j, y ∈ slot x j := by
  classical
  have h1 : psum x (k + 1) = 1 := by rw [psum_of_le x le_rfl, hx1]
  have hex : ∃ m, y < psum x m := ⟨k + 1, h1 ▸ hy.2⟩
  obtain ⟨m, hm1, hmin⟩ : ∃ m, y < psum x m ∧ ∀ m' < m, ¬ y < psum x m' :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m' h => Nat.find_min hex h⟩
  have hmk : m ≤ k + 1 := by
    by_contra h
    exact hmin (k + 1) (by omega) (h1 ▸ hy.2)
  cases m with
  | zero => rw [psum_zero] at hm1; exact absurd hm1 (not_lt.2 hy.1.le)
  | succ j =>
    have hjlt : ¬ y < psum x j := hmin j (by omega)
    refine ⟨⟨j, by omega⟩, lt_of_le_of_ne (not_lt.1 hjlt) fun hyj => ?_, hm1⟩
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0; rw [psum_zero] at hyj; exact hy.1.ne hyj
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt hpos
      have hyj' : psum x (i + 1) = y := by simpa using hyj
      exact hcut (Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), hyj'⟩)

/-- An interval of `(0, 1)` that contains no cut point and starts in slot `j` lies in slot `j`. -/
theorem Icc_subset_slot {x : Fin (k + 1) → ℝ} (hx1 : ∑ i, x i = 1)
    {a b : ℝ} (hb : b < 1) (hcut : ∀ c ∈ cuts x, c ∉ Set.Icc a b) {j : Fin (k + 1)}
    (ha : a ∈ slot x j) : Set.Icc a b ⊆ slot x j := by
  intro y hy
  refine ⟨ha.1.trans_le hy.1, ?_⟩
  by_contra hlt
  rw [not_lt] at hlt
  rcases Nat.lt_or_ge (j : ℕ) k with hjk | hjk
  · exact hcut _ (Finset.mem_image.2 ⟨j, Finset.mem_range.2 hjk, rfl⟩) ⟨ha.2.le, hlt.trans hy.2⟩
  · rw [psum_of_le x (by omega), hx1] at hlt
    exact lt_irrefl _ ((hlt.trans hy.2).trans_lt hb)

/-! ## The sets `A_T` on the simplex -/

/-- `f` witnesses `x ∈ A_T`: `f` lies in the union of the slots `j ∈ T` and meets each of them
(conditions (a) and (b) of the paper). -/
def SimplexWitness (x : Fin (k + 1) → ℝ) (T : Finset (Fin (k + 1))) (f : Set ℝ) : Prop :=
  f ⊆ ⋃ j ∈ T, slot x j ∧ ∀ j ∈ T, (f ∩ slot x j).Nonempty

/-- The paper's set `A_T = A_T^i` on `Δ_k` for the hypergraph `G = F_i` (in `(0, 1)`), as a
subset of the ambient space `ℝ^{k+1}`. -/
def simplexSet (G : Finset (Set ℝ)) (T : Finset (Fin (k + 1))) : Set (Fin (k + 1) → ℝ) :=
  {x | ∃ f ∈ G, SimplexWitness x T f}

/-- **Covering condition.** If `τ(G) > k` and the members of `G` lie in `(0, 1)`, every point of
`Δ_k` lies in some `A_T`. -/
theorem exists_mem_simplexSet {G : Finset (Set ℝ)} (hG : ∀ f ∈ G, f ⊆ Set.Ioo 0 1)
    (hτ : ¬ Pierces k G) {x : Fin (k + 1) → ℝ} (hx : x ∈ TopComb.Simplex k) :
    ∃ T, x ∈ simplexSet G T := by
  classical
  obtain ⟨f, hfG, hf⟩ := not_pierces_iff.1 hτ (cuts x) (card_cuts_le x)
  refine ⟨univ.filter fun j => (f ∩ slot x j).Nonempty, f, hfG, fun y hy => ?_, fun j hj => ?_⟩
  · obtain ⟨j, hj⟩ := exists_mem_slot hx.2 (hG f hfG hy) fun hc => hf y hc hy
    exact mem_biUnion (Finset.mem_filter.2 ⟨Finset.mem_univ j, y, hy, hj⟩) hj
  · exact (Finset.mem_filter.1 hj).2

/-- **Face condition.** A point of `A_T` has positive coordinates at the indices of `T`; hence a
point of the face `Δ^S` lies only in sets `A_T` with `T ⊆ S`. -/
theorem pos_of_mem_simplexSet {G : Finset (Set ℝ)} {T : Finset (Fin (k + 1))}
    {x : Fin (k + 1) → ℝ} (hx : x ∈ simplexSet G T) {j : Fin (k + 1)} (hj : j ∈ T) : 0 < x j := by
  obtain ⟨f, -, -, hf⟩ := hx
  obtain ⟨y, -, hy⟩ := hf j hj
  exact pos_of_slot_nonempty ⟨y, hy⟩

theorem subset_of_mem_simplexSet {G : Finset (Set ℝ)} {T S : Finset (Fin (k + 1))}
    {x : Fin (k + 1) → ℝ} (hx : x ∈ simplexSet G T) (hS : ∀ j, j ∉ S → x j = 0) : T ⊆ S :=
  fun j hj => by
    by_contra hjS
    exact (pos_of_mem_simplexSet hx hj).ne' (hS j hjS)

/-- `A_T = ∅` for `T = ∅` (a nonempty `f` meets some slot of `T`). -/
theorem nonempty_of_mem_simplexSet {G : Finset (Set ℝ)} (hG : ∀ f ∈ G, f.Nonempty)
    {T : Finset (Fin (k + 1))} {x : Fin (k + 1) → ℝ} (hx : x ∈ simplexSet G T) : T.Nonempty := by
  obtain ⟨f, hfG, hf, -⟩ := hx
  obtain ⟨y, hy⟩ := hG f hfG
  obtain ⟨j, hj, -⟩ := mem_iUnion₂.1 (hf hy)
  exact ⟨j, hj⟩

/-- A closed interval inside the union of the slots lies in one slot. -/
theorem exists_Icc_subset_slot {x : Fin (k + 1) → ℝ} (hx : ∀ i, 0 ≤ x i) {T : Finset (Fin (k + 1))}
    {a b : ℝ} (hab : a ≤ b) (h : Set.Icc a b ⊆ ⋃ j ∈ T, slot x j) :
    ∃ j ∈ T, Set.Icc a b ⊆ slot x j := by
  obtain ⟨j, hj, haj⟩ := mem_iUnion₂.1 (h (left_mem_Icc.2 hab))
  refine ⟨j, hj, fun y hy => ⟨haj.1.trans_le hy.1, ?_⟩⟩
  by_contra hlt
  rw [not_lt] at hlt
  -- the cut point `p_x(j + 1)` lies in `[a, y]` but in no slot
  have hc : psum x ((j : ℕ) + 1) ∈ Set.Icc a b := ⟨haj.2.le, hlt.trans hy.2⟩
  obtain ⟨l, -, hl⟩ := mem_iUnion₂.1 (h hc)
  rcases lt_trichotomy (l : ℕ) j with hlj | hlj | hlj
  · have : psum x ((l : ℕ) + 1) ≤ psum x ((j : ℕ) + 1) := psum_mono hx (by omega)
    exact lt_irrefl _ (hl.2.trans_le this)
  · rw [show l = j from Fin.ext hlj] at hl
    exact lt_irrefl _ hl.2
  · have : psum x ((j : ℕ) + 1) ≤ psum x l := psum_mono hx (by omega)
    exact lt_irrefl _ (hl.1.trans_le this)

/-- `A_T = ∅` whenever `|T| > d`: a `d`-interval meets at most `d` slots of a cover by slots. -/
theorem card_le_of_simplexWitness {d : ℕ} {f : Set ℝ} (hf : IsDInterval d f)
    {x : Fin (k + 1) → ℝ} (hx : ∀ i, 0 ≤ x i) {T : Finset (Fin (k + 1))}
    (hw : SimplexWitness x T f) : T.card ≤ d := by
  classical
  obtain ⟨n, a, b, -, hnd, hab, -, rfl⟩ := hf
  have hcomp : ∀ r, ∃ j ∈ T, Set.Icc (a r) (b r) ⊆ slot x j := fun r =>
    exists_Icc_subset_slot hx (hab r) ((subset_iUnion (fun r => Set.Icc (a r) (b r)) r).trans hw.1)
  choose c hcT hc using hcomp
  have hsub : T ⊆ univ.image c := by
    intro j hj
    obtain ⟨y, hy, hyj⟩ := hw.2 j hj
    obtain ⟨r, hr⟩ := mem_iUnion.1 hy
    refine Finset.mem_image.2 ⟨r, Finset.mem_univ r, ?_⟩
    by_contra hne
    exact Set.disjoint_left.1 (disjoint_slot hx hne) (hc r hr) hyj
  exact (Finset.card_le_card hsub).trans (card_image_le.trans (by simpa using hnd))

theorem card_le_of_mem_simplexSet {d : ℕ} {G : Finset (Set ℝ)} (hG : ∀ f ∈ G, IsDInterval d f)
    {x : Fin (k + 1) → ℝ} (hx : ∀ i, 0 ≤ x i) {T : Finset (Fin (k + 1))}
    (hxT : x ∈ simplexSet G T) : T.card ≤ d := by
  obtain ⟨f, hfG, hw⟩ := hxT
  exact card_le_of_simplexWitness (hG f hfG) hx hw

/-- Witnesses for disjoint index sets are disjoint. -/
theorem disjoint_of_simplexWitness {x : Fin (k + 1) → ℝ} (hx : ∀ i, 0 ≤ x i)
    {T T' : Finset (Fin (k + 1))} (hTT' : Disjoint T T') {f f' : Set ℝ}
    (hf : SimplexWitness x T f) (hf' : SimplexWitness x T' f') : Disjoint f f' := by
  refine Set.disjoint_left.2 fun y hy hy' => ?_
  obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 (hf.1 hy)
  obtain ⟨l, hl, hyl⟩ := mem_iUnion₂.1 (hf'.1 hy')
  have hjl : j ≠ l := fun h => Finset.disjoint_left.1 hTT' hj (h ▸ hl)
  exact Set.disjoint_left.1 (disjoint_slot hx hjl) hyj hyl

/-- **Openness.** For compact members, the sets `A_T` are open in `ℝ^{k+1}` (so relatively open
in `Δ_k`). -/
theorem isOpen_simplexSet {G : Finset (Set ℝ)} (hG : ∀ f ∈ G, IsCompact f)
    (T : Finset (Fin (k + 1))) : IsOpen (simplexSet G T) := by
  have hopen : ∀ f ∈ G, IsOpen {x : Fin (k + 1) → ℝ | SimplexWitness x T f} := by
    intro f hfG
    have hsplit : {x : Fin (k + 1) → ℝ | SimplexWitness x T f} =
        {x | f ⊆ ⋃ j ∈ T, slot x j} ∩ {x | ∀ j ∈ T, (f ∩ slot x j).Nonempty} := rfl
    rw [hsplit]
    refine IsOpen.inter ?_ ?_
    · -- `f ⊆ ⋃ slots`: by compactness of `f`
      refine isOpen_iff_eventually.2 fun x₀ hx₀ => ?_
      have : ∀ y ∈ f, ∀ᶠ z : (Fin (k + 1) → ℝ) × ℝ in nhds (x₀, y),
          z.2 ∈ ⋃ j ∈ T, slot z.1 j := by
        intro y hy
        obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 (hx₀ hy)
        have h1 : ∀ᶠ z : (Fin (k + 1) → ℝ) × ℝ in nhds (x₀, y), psum z.1 j < z.2 :=
          ((continuous_psum j).comp continuous_fst).continuousAt.eventually_lt
            continuous_snd.continuousAt hyj.1
        have h2 : ∀ᶠ z : (Fin (k + 1) → ℝ) × ℝ in nhds (x₀, y), z.2 < psum z.1 ((j : ℕ) + 1) :=
          continuous_snd.continuousAt.eventually_lt
            ((continuous_psum _).comp continuous_fst).continuousAt hyj.2
        exact (h1.and h2).mono fun z hz => mem_biUnion hj hz
      exact (hG f hfG).eventually_forall_of_forall_eventually this
    · have hall : {x : Fin (k + 1) → ℝ | ∀ j ∈ T, (f ∩ slot x j).Nonempty} =
          ⋂ j ∈ T, {x | (f ∩ slot x j).Nonempty} := by
        ext x; simp
      rw [hall]
      refine isOpen_biInter_finset fun j _ => ?_
      have : {x : Fin (k + 1) → ℝ | (f ∩ slot x j).Nonempty} =
          ⋃ y ∈ f, {x | psum x j < y} ∩ {x | y < psum x ((j : ℕ) + 1)} := by
        ext x
        simp only [Set.Nonempty, slot, mem_inter_iff, Set.mem_Ioo, mem_ofPred_eq, mem_iUnion,
          exists_prop]
      rw [this]
      exact isOpen_biUnion fun y _ =>
        (isOpen_lt (continuous_psum _) continuous_const).inter
          (isOpen_lt continuous_const (continuous_psum _))
  have : simplexSet G T = ⋃ f ∈ G, {x | SimplexWitness x T f} := by
    ext x; simp [simplexSet]
  rw [this]
  exact isOpen_biUnion fun f hf => hopen f hf

/-! ## The sets `A_T` on `(Δ_k)^d` -/

/-- `f` witnesses `X ∈ A_T` for `T ∈ [k+1]^d`: for every `t`, the `t`-th component
`f ∩ (t, t + 1)` lies in `t + (p_{x^t}(T_t), p_{x^t}(T_t + 1))`. -/
def ProdWitness {d : ℕ} (X : Fin d → Fin (k + 1) → ℝ) (T : Fin d → Fin (k + 1)) (f : Set ℝ) :
    Prop :=
  ∀ t : Fin d, f ∩ Set.Ioo (t : ℝ) (t + 1) ⊆
    Set.Ioo (t + psum (X t) (T t)) (t + psum (X t) ((T t : ℕ) + 1))

/-- The paper's set `A_T = A_T^i` on `P = (Δ_k)^d` for the hypergraph `G = F_i` and the `d`-tuple
`T`, as a subset of the ambient space `(ℝ^{k+1})^d`. -/
def prodSet {d : ℕ} (G : Finset (Set ℝ)) (T : Fin d → Fin (k + 1)) :
    Set (Fin d → Fin (k + 1) → ℝ) :=
  {X | ∃ f ∈ G, ProdWitness X T f}

/-- The `k d` points `t + p_{x^t}(j)`, `t ∈ [d]`, `j ∈ [k]`. -/
def prodCuts {d : ℕ} (X : Fin d → Fin (k + 1) → ℝ) : Finset ℝ :=
  (univ : Finset (Fin d)).biUnion fun t => (cuts (X t)).image fun c => (t : ℝ) + c

theorem card_prodCuts_le {d : ℕ} (X : Fin d → Fin (k + 1) → ℝ) : (prodCuts X).card ≤ k * d := by
  refine card_biUnion_le.trans ?_
  calc ∑ t : Fin d, ((cuts (X t)).image fun c => (t : ℝ) + c).card
      ≤ ∑ _t : Fin d, k := sum_le_sum fun t _ => card_image_le.trans (card_cuts_le _)
    _ = k * d := by simp [mul_comm]

/-- **Covering condition.** If `τ(G) > kd` and `G` consists of separated `d`-intervals, every point
of `(Δ_k)^d` lies in some `A_T`. -/
theorem exists_mem_prodSet {d : ℕ} {G : Finset (Set ℝ)} (hG : ∀ f ∈ G, IsSepDInterval d f)
    (hτ : ¬ Pierces (k * d) G) {X : Fin d → Fin (k + 1) → ℝ}
    (hX : ∀ t, X t ∈ TopComb.Simplex k) : ∃ T, X ∈ prodSet G T := by
  classical
  obtain ⟨f, hfG, hf⟩ := not_pierces_iff.1 hτ (prodCuts X) (card_prodCuts_le X)
  obtain ⟨a, b, hab, hfab⟩ := hG f hfG
  have hslot : ∀ t : Fin d, ∃ j, Set.Icc (a t - t) (b t - t) ⊆ slot (X t) j := by
    intro t
    have hcut : ∀ c ∈ cuts (X t), c ∉ Set.Icc (a t - t) (b t - t) := by
      intro c hc hcab
      refine hf ((t : ℝ) + c) ?_ ?_
      · exact Finset.mem_biUnion.2 ⟨t, Finset.mem_univ t, Finset.mem_image.2 ⟨c, hc, rfl⟩⟩
      · rw [hfab]
        exact mem_iUnion.2 ⟨t, by constructor <;> linarith [hcab.1, hcab.2]⟩
    have hat := hab t
    obtain ⟨j, hj⟩ := exists_mem_slot (hX t).2 (y := a t - t) ⟨by linarith, by linarith⟩
      fun hc => hcut _ hc ⟨le_rfl, by linarith⟩
    exact ⟨j, Icc_subset_slot (hX t).2 (by linarith) hcut hj⟩
  choose T hT using hslot
  refine ⟨T, f, hfG, fun t y hy => ?_⟩
  rw [IsSepDInterval.inter_Ioo hab hfab t] at hy
  have := hT t (show y - t ∈ Set.Icc (a t - t) (b t - t) from
    ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- **Face condition.** A point of `A_T` has `x^t_{T_t} > 0` for every `t`. -/
theorem pos_of_prodWitness {d : ℕ} {f : Set ℝ} (hf : IsSepDInterval d f)
    {X : Fin d → Fin (k + 1) → ℝ} {T : Fin d → Fin (k + 1)} (hw : ProdWitness X T f) (t : Fin d) :
    0 < X t (T t) := by
  obtain ⟨a, b, hab, hfab⟩ := hf
  have hat : a t ∈ f ∩ Set.Ioo (t : ℝ) (t + 1) := by
    rw [IsSepDInterval.inter_Ioo hab hfab t]; exact left_mem_Icc.2 (hab t).2.1
  have := hw t hat
  rw [← psum_lt_psum_succ_iff]
  linarith [this.1, this.2]

theorem pos_of_mem_prodSet {d : ℕ} {G : Finset (Set ℝ)} (hG : ∀ f ∈ G, IsSepDInterval d f)
    {X : Fin d → Fin (k + 1) → ℝ} {T : Fin d → Fin (k + 1)} (hX : X ∈ prodSet G T) (t : Fin d) :
    0 < X t (T t) := by
  obtain ⟨f, hfG, hw⟩ := hX
  exact pos_of_prodWitness (hG f hfG) hw t

/-- Witnesses for `d`-tuples that differ in every coordinate are disjoint. -/
theorem disjoint_of_prodWitness {d : ℕ} {X : Fin d → Fin (k + 1) → ℝ} (hX : ∀ t i, 0 ≤ X t i)
    {T T' : Fin d → Fin (k + 1)} (hTT' : ∀ t, T t ≠ T' t) {f f' : Set ℝ}
    (hsep : IsSepDInterval d f) (hf : ProdWitness X T f) (hf' : ProdWitness X T' f') :
    Disjoint f f' := by
  refine Set.disjoint_left.2 fun y hy hy' => ?_
  obtain ⟨t, ht⟩ := hsep.exists_mem_Ioo hy
  have h1 := hf t ht
  have h2 := hf' t ⟨hy', ht.2⟩
  have h1' : y - t ∈ slot (X t) (T t) := ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have h2' : y - t ∈ slot (X t) (T' t) := ⟨by linarith [h2.1], by linarith [h2.2]⟩
  exact Set.disjoint_left.1 (disjoint_slot (hX t) (hTT' t)) h1' h2'

/-- **Openness.** For separated `d`-intervals the sets `A_T` are open in `(ℝ^{k+1})^d` (so
relatively open in `(Δ_k)^d`). -/
theorem isOpen_prodSet {d : ℕ} {G : Finset (Set ℝ)} (hG : ∀ f ∈ G, IsSepDInterval d f)
    (T : Fin d → Fin (k + 1)) : IsOpen (prodSet G T) := by
  have hopen : ∀ f ∈ G, IsOpen {X : Fin d → Fin (k + 1) → ℝ | ProdWitness X T f} := by
    intro f hfG
    obtain ⟨a, b, hab, hfab⟩ := hG f hfG
    have : {X : Fin d → Fin (k + 1) → ℝ | ProdWitness X T f} =
        ⋂ t : Fin d, {X | (t : ℝ) + psum (X t) (T t) < a t} ∩
          {X | b t < (t : ℝ) + psum (X t) ((T t : ℕ) + 1)} := by
      ext X
      simp only [ProdWitness, IsSepDInterval.inter_Ioo hab hfab, mem_ofPred_eq, mem_iInter,
        mem_inter_iff]
      refine forall_congr' fun t => ?_
      rw [Set.Icc_subset_Ioo_iff (hab t).2.1]
    rw [this]
    refine isOpen_iInter_of_finite fun t => IsOpen.inter ?_ ?_
    · exact isOpen_lt (continuous_const.add ((continuous_psum _).comp (continuous_apply t)))
        continuous_const
    · exact isOpen_lt continuous_const
        (continuous_const.add ((continuous_psum _).comp (continuous_apply t)))
  have : prodSet G T = ⋃ f ∈ G, {X | ProdWitness X T f} := by
    ext X; simp [prodSet]
  rw [this]
  exact isOpen_biUnion fun f hf => hopen f hf

end ColorfulKomiya
