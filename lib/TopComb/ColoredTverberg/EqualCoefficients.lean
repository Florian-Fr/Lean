module

public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.GroupTheory.CosetCover
public import TopComb.Combinatorics.ColorfulCount
public import TopComb.Convex.Kirchberger
public import TopComb.Convex.TolerantCaratheodory

@[expose] public section

/-!
# Colored Tverberg partitions with equal coefficients

Let `F j`, `j ∈ ι`, be color classes of points of a real vector space `E` of dimension `d`. A choice
of `k` points of every class, given by `σ j : Fin k → κ`, defines `k` colorful sets `A i = {F j (σ j
i) | j ∈ ι}`. Their convex hulls *meet with equal coefficients* (`MeetEqually`) if one convex
combination `α : ι → ℝ` of the classes gives the same point `∑ j, α j • F j (σ j i)` for all `i`.
This file proves results of P. Soberón, *Equal coefficients and tolerance in coloured Tverberg
partitions*, Combinatorica 35 (2015), 235–252, arXiv:1204.1202.

* `exists_equal_coefficients`: Theorem 1, first half. For `(k - 1) d + 1` classes of `k` points
  there is a colorful partition whose parts meet with equal coefficients.
* `exists_not_meetEqually`: Theorem 1, second half. For at most `(k - 1) d` classes of any number of
  points this can fail.
* `le_ncard_equal_coefficients`: there are at least `((k - 1)!)^((k - 1) d)` such partitions.
* `exists_equal_coefficients_tolerant`: Theorem 2. For `d ≥ 2` and `(r + 1)(k - 1) d + 1` classes,
  there is a colorful partition whose parts meet with equal coefficients after the removal of any
  `r` classes.
* `colored_radon_tolerant`: Corollary 3, the case `k = 2`.

The partition is obtained from any numbering of the classes by cyclic shifts of each class. In the
space `(Fin k → E) / E` of `k`-tuples modulo constant tuples, of dimension `(k - 1) d`, the group
`ℤ/k` acts by shifts, and all orbits have sum `0`.
-/

noncomputable section

open Finset Module

namespace TopComb

variable {ι κ E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E] {k : ℕ}

/-- The colorful sets `{F j (σ j i) | j ∈ ι}`, `i < k`, meet with equal coefficients that vanish on
the color classes in `C`. -/
def MeetEqually (F : ι → κ → E) (σ : ι → Fin k → κ) (C : Finset ι) : Prop :=
  ∃ α : ι → ℝ, (∀ j, 0 ≤ α j) ∧ (∀ j ∈ C, α j = 0) ∧ ∑ j, α j = 1 ∧
    ∀ i i', ∑ j, α j • F j (σ j i) = ∑ j, α j • F j (σ j i')

/-- If the parts meet with equal coefficients off `C`, the convex hulls of the parts without the
classes in `C` have a common point. -/
theorem MeetEqually.exists_mem_convexHull {F : ι → κ → E} {σ : ι → Fin k → κ} {C : Finset ι}
    (h : MeetEqually F σ C) :
    ∃ y, ∀ i, y ∈ convexHull ℝ ((fun j => F j (σ j i)) '' {j | j ∉ C}) := by
  classical
  obtain ⟨α, h0, hC, h1, h⟩ := h
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨0, fun i => i.elim0⟩
  refine ⟨∑ j, α j • F j (σ j ⟨0, hk⟩), fun i => ?_⟩
  rw [h ⟨0, hk⟩ i]
  have hs : univ.filter (· ∉ C) ⊆ (univ : Finset ι) := filter_subset _ _
  have hn : ∀ j ∈ (univ : Finset ι), j ∉ univ.filter (· ∉ C) → α j = 0 := fun j _ hj =>
    hC j (by simpa using hj)
  rw [← sum_subset hs fun j hj hj' => by rw [hn j hj hj', zero_smul]]
  refine (convex_convexHull ℝ _).sum_mem (fun j _ => h0 j) ?_ fun j hj =>
    subset_convexHull ℝ _ ⟨j, (mem_filter.1 hj).2, rfl⟩
  rw [sum_subset hs hn, h1]

namespace EqualCoefficients

/-- The constant `k`-tuples. -/
def constTuples (k : ℕ) (E : Type*) [AddCommGroup E] [Module ℝ E] : Submodule ℝ (Fin k → E) :=
  LinearMap.range (LinearMap.pi fun _ : Fin k => (LinearMap.id : E →ₗ[ℝ] E))

theorem mem_constTuples {f : Fin k → E} : f ∈ constTuples k E ↔ ∃ e, ∀ i, f i = e := by
  rw [constTuples, LinearMap.mem_range]
  exact ⟨fun ⟨e, h⟩ => ⟨e, fun i => (congrFun h i).symm⟩, fun ⟨e, h⟩ => ⟨e, (funext h).symm⟩⟩

theorem finrank_quotient [FiniteDimensional ℝ E] (hk : 1 ≤ k) :
    finrank ℝ ((Fin k → E) ⧸ constTuples k E) = (k - 1) * finrank ℝ E := by
  have h1 := (constTuples k E).finrank_quotient_add_finrank
  have h2 : finrank ℝ (constTuples k E) = finrank ℝ E :=
    LinearMap.finrank_range_of_inj fun a b h => congrFun h ⟨0, hk⟩
  rw [h2, finrank_pi_fintype, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  linarith

/-- The cyclic shift of `k`-tuples modulo constant tuples. -/
def shift (k : ℕ) (E : Type*) [AddCommGroup E] [Module ℝ E] [NeZero k] :
    Representation ℝ (Multiplicative (Fin k)) ((Fin k → E) ⧸ constTuples k E) where
  toFun g := (constTuples k E).mapQ (constTuples k E) (LinearMap.funLeft ℝ E (· + g.toAdd))
    fun f hf => by
      obtain ⟨e, he⟩ := mem_constTuples.1 hf
      exact mem_constTuples.2 ⟨e, fun i => he _⟩
  map_one' := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun f => ?_)
    simp [LinearMap.funLeft, Function.comp_def]
  map_mul' g h := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun f => ?_)
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply, mul_apply_eq_comp]
    congr 1
    funext i
    simp [LinearMap.funLeft_apply, add_assoc]

theorem shift_mk [NeZero k] (g : Multiplicative (Fin k)) (f : Fin k → E) :
    shift k E g ((constTuples k E).mkQ f) = (constTuples k E).mkQ fun i => f (i + g.toAdd) :=
  rfl

theorem sum_shift [NeZero k] (v : (Fin k → E) ⧸ constTuples k E) :
    ∑ g, shift k E g v = 0 := by
  obtain ⟨f, rfl⟩ := (constTuples k E).mkQ_surjective v
  simp only [shift_mk]
  rw [← map_sum]
  refine (Submodule.Quotient.mk_eq_zero _).2 (mem_constTuples.2 ⟨∑ i, f i, fun i => ?_⟩)
  rw [Finset.sum_apply]
  exact Fintype.sum_equiv (Multiplicative.toAdd.trans (Equiv.addLeft i)) _ _ fun g => rfl

end EqualCoefficients

open EqualCoefficients

/-- **Theorem 2** of P. Soberón, *Equal coefficients and tolerance in coloured Tverberg partitions*
(2015), arXiv:1204.1202, in the form given by the proof: the partition consists of cyclic shifts of
the given numberings of the classes. For `r = 0` this is the existence part of Theorem 1; for `r ≥
1` the condition `k ≤ (k - 1) d` holds if `k ≥ 2` and `d ≥ 2`. -/
theorem exists_shift_meetEqually [FiniteDimensional ℝ E] [NeZero k] {r : ℕ}
    (hr : r ≠ 0 → k ≤ (k - 1) * finrank ℝ E)
    (hn : (r + 1) * ((k - 1) * finrank ℝ E) + 1 ≤ Fintype.card ι) (F : ι → Fin k → E) :
    ∃ c : ι → Fin k, ∀ C : Finset ι, #C ≤ r → MeetEqually F (fun j i => i + c j) C := by
  classical
  have hk : 1 ≤ k := NeZero.one_le
  obtain ⟨c, hc⟩ := exists_tolerant_transversal (shift k E) sum_shift
    (finrank_quotient hk).le (fun h => by simpa using hr h) hn
    fun j => (constTuples k E).mkQ (F j)
  refine ⟨fun j => (c j).toAdd, fun C hC => ?_⟩
  have h := hc C hC
  have hset : {j | j ∉ C} = ((univ.filter (· ∉ C) : Finset ι) : Set ι) := by ext; simp
  rw [hset] at h
  obtain ⟨w, hw0, hw1, hw⟩ := Kirchberger.exists_weights _ _ h
  simp only [shift_mk] at hw
  simp only [← map_smul] at hw
  rw [← map_sum] at hw
  obtain ⟨e, he⟩ := mem_constTuples.1 ((Submodule.Quotient.mk_eq_zero _).1 hw)
  refine ⟨fun j => if j ∈ C then 0 else w j, fun j => ?_, fun j hj => ?_, ?_, ?_⟩
  · dsimp only
    split_ifs
    exacts [le_rfl, hw0 j]
  · simp [hj]
  · rw [← hw1, sum_filter]
    exact sum_congr rfl fun j _ => by by_cases h : j ∈ C <;> simp [h]
  · suffices H : ∀ i, ∑ j, (if j ∈ C then 0 else w j) • F j (i + (c j).toAdd) = e from
      fun i i' => (H i).trans (H i').symm
    intro i
    rw [← he i, Finset.sum_apply, sum_filter]
    exact sum_congr rfl fun j _ => by by_cases h : j ∈ C <;> simp [h]

/-- **Theorem 1** of P. Soberón, *Equal coefficients and tolerance in coloured Tverberg partitions*
(2015), arXiv:1204.1202, first half: `(k - 1) d + 1` classes of `k` points of `ℝ^d` have a partition
into `k` colorful sets whose convex hulls meet with equal coefficients. The `i`-th part contains the
point `F j (σ j i)` of the class `F j`. -/
theorem exists_equal_coefficients {d : ℕ} (hk : 1 ≤ k)
    (F : Fin ((k - 1) * d + 1) → Fin k → Fin d → ℝ) :
    ∃ σ : Fin ((k - 1) * d + 1) → Equiv.Perm (Fin k), MeetEqually F (fun j => σ j) ∅ := by
  have : NeZero k := ⟨by omega⟩
  obtain ⟨c, hc⟩ := exists_shift_meetEqually (r := 0) (fun h => absurd rfl h) (by simp) F
  exact ⟨fun j => Equiv.addRight (c j), hc ∅ (by simp)⟩

/-- **Theorem 2** of P. Soberón, *Equal coefficients and tolerance in coloured Tverberg partitions*
(2015), arXiv:1204.1202: for `d ≥ 2` and `k ≥ 2`, any `(r + 1)(k - 1) d + 1` classes of `k` points
of `ℝ^d` have a partition into `k` colorful sets such that, after the removal of any `r` classes,
the convex hulls of the remaining parts meet with equal coefficients. -/
theorem exists_equal_coefficients_tolerant {d r : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k)
    (F : Fin ((r + 1) * (k - 1) * d + 1) → Fin k → Fin d → ℝ) :
    ∃ σ : Fin ((r + 1) * (k - 1) * d + 1) → Equiv.Perm (Fin k),
      ∀ C : Finset (Fin ((r + 1) * (k - 1) * d + 1)), #C ≤ r → MeetEqually F (fun j => σ j) C := by
  have : NeZero k := ⟨by omega⟩
  obtain ⟨c, hc⟩ := exists_shift_meetEqually (r := r) (fun _ => by
    rw [finrank_fin_fun]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    rw [show m + 2 - 1 = m + 1 by omega]
    nlinarith) (by simp [mul_assoc]) F
  exact ⟨fun j => Equiv.addRight (c j), hc⟩

/-- **Colored Radon theorem with tolerance** (Corollary 3 of P. Soberón, arXiv:1204.1202): for `d ≥
2`, any `(r + 1) d + 1` pairs of points of `ℝ^d` can be split into two colorful sets such that,
after the removal of any `r` pairs, the convex hulls of what is left of the two sets intersect. -/
theorem colored_radon_tolerant {d r : ℕ} (hd : 2 ≤ d)
    (F : Fin ((r + 1) * d + 1) → Fin 2 → Fin d → ℝ) :
    ∃ σ : Fin ((r + 1) * d + 1) → Equiv.Perm (Fin 2),
      ∀ C : Finset (Fin ((r + 1) * d + 1)), #C ≤ r →
        (convexHull ℝ ((fun j => F j (σ j 0)) '' {j | j ∉ C}) ∩
          convexHull ℝ ((fun j => F j (σ j 1)) '' {j | j ∉ C})).Nonempty := by
  obtain ⟨c, hc⟩ := exists_shift_meetEqually (k := 2) (r := r)
    (fun _ => by rw [finrank_fin_fun]; omega) (by simp) F
  refine ⟨fun j => Equiv.addRight (c j), fun C hC => ?_⟩
  obtain ⟨y, hy⟩ := (hc C hC).exists_mem_convexHull
  exact ⟨y, hy 0, hy 1⟩

theorem EqualCoefficients.factorial_pow_le_ncard [FiniteDimensional ℝ E] {p m : ℕ}
    (hm : p * finrank ℝ E = m) (F : Fin (m + 1) → Fin (p + 1) → E) :
    p.factorial ^ m ≤ {σ : Fin (m + 1) → Equiv.Perm (Fin (p + 1)) |
      σ 0 = 1 ∧ MeetEqually F (fun j => σ j) ∅}.ncard := by
  classical
  let D : Finset (Fin m → Equiv.Perm (Fin (p + 1))) := Fintype.piFinset fun _ => {τ | τ 0 = 0}
  have hD : #D = p.factorial ^ m := by
    rw [Fintype.card_piFinset_const, card_perm_apply_zero]
  have key : ∀ τ : Fin m → Equiv.Perm (Fin (p + 1)), ∃ c : Fin (m + 1) → Fin (p + 1), c 0 = 0 ∧
      MeetEqually F (fun j i => (Fin.cons 1 τ : Fin (m + 1) → Equiv.Perm (Fin (p + 1))) j
        (i + c j)) ∅ := by
    intro τ
    obtain ⟨c, hc⟩ := exists_shift_meetEqually (k := p + 1) (r := 0) (fun h => absurd rfl h)
      (by simp [hm]) fun (j : Fin (m + 1)) i =>
        F j ((Fin.cons 1 τ : Fin (m + 1) → Equiv.Perm (Fin (p + 1))) j i)
    refine ⟨fun j => c j - c 0, sub_self _, ?_⟩
    obtain ⟨α, h0, hC, h1, h⟩ := hc ∅ (by simp)
    refine ⟨α, h0, hC, h1, fun i i' => ?_⟩
    have := h (i - c 0) (i' - c 0)
    simpa only [sub_add_eq_add_sub, add_sub_assoc] using this
  choose c hc0 hc using key
  rw [← hD, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn
    (fun τ j => (Equiv.addRight (c τ j)).trans
      ((Fin.cons 1 τ : Fin (m + 1) → Equiv.Perm (Fin (p + 1))) j)) (fun τ _ => ⟨?_, hc τ⟩)
    (fun τ hτ τ' hτ' h => ?_) (Set.toFinite _)
  · ext i
    simp [hc0]
  · funext j
    have hj : ∀ i, τ j (i + c τ j.succ) = τ' j (i + c τ' j.succ) := fun i => by
      have := Equiv.congr_fun (congrFun h j.succ) i
      simpa using this
    have h1 : τ j 0 = 0 := by simpa using Fintype.mem_piFinset.1 (mem_coe.1 hτ) j
    have h2 : τ' j 0 = 0 := by simpa using Fintype.mem_piFinset.1 (mem_coe.1 hτ') j
    have h3 := hj (-c τ j.succ)
    rw [neg_add_cancel, h1, ← h2] at h3
    have h4 : c τ j.succ = c τ' j.succ := by
      have := (τ' j).injective h3
      rw [eq_comm, neg_add_eq_zero] at this
      exact this
    refine Equiv.ext fun i => ?_
    have := hj (i - c τ j.succ)
    rwa [← h4, sub_add_cancel] at this

/-- **The number of partitions with equal coefficients** (P. Soberón, arXiv:1204.1202, Section 4):
there are at least `((k - 1)!)^((k - 1) d)` partitions of `(k - 1) d + 1` classes of `k` points of
`ℝ^d` into `k` colorful sets that meet with equal coefficients. Every partition is counted once: its
parts are numbered so that the `i`-th part contains the point `F 0 i`. -/
theorem le_ncard_equal_coefficients {d : ℕ} (hk : 1 ≤ k)
    (F : Fin ((k - 1) * d + 1) → Fin k → Fin d → ℝ) :
    (k - 1).factorial ^ ((k - 1) * d) ≤
      {σ : Fin ((k - 1) * d + 1) → Equiv.Perm (Fin k) |
        σ 0 = 1 ∧ MeetEqually F (fun j => σ j) ∅}.ncard := by
  obtain ⟨p, rfl⟩ : ∃ p, k = p + 1 := ⟨k - 1, by omega⟩
  exact EqualCoefficients.factorial_pow_le_ncard (by simp) F

/-- Color classes for which no choice of `k` points in every class gives a linear dependence in the
space of `k`-tuples modulo constant tuples. -/
theorem exists_linearIndependent_mkQ [FiniteDimensional ℝ E] (hk : 1 ≤ k) (t : ℕ) :
    ∀ n ≤ (k - 1) * finrank ℝ E, ∃ F : Fin n → Fin t → E, (∀ j, Function.Injective (F j)) ∧
      ∀ σ : Fin n → Fin k ↪ Fin t,
        LinearIndependent ℝ fun j => (constTuples k E).mkQ fun i => F j (σ j i) := by
  intro n
  induction n with
  | zero => exact fun _ => ⟨fun j => j.elim0, fun j => j.elim0,
      fun _ => linearIndependent_empty_type⟩
  | succ n ih =>
    intro hn
    obtain ⟨F, hF, hli⟩ := ih (by omega)
    have hE : 0 < finrank ℝ E := Nat.pos_of_ne_zero fun h => by simp [h] at hn
    have : Nontrivial E := finrank_pos_iff.1 hE
    let L : (Fin k ↪ Fin t) → (Fin t → E) →ₗ[ℝ] (Fin k → E) ⧸ constTuples k E := fun τ =>
      (constTuples k E).mkQ ∘ₗ LinearMap.funLeft ℝ E τ
    have hL : ∀ τ, Function.Surjective (L τ) := fun τ =>
      (constTuples k E).mkQ_surjective.comp
        (LinearMap.funLeft_surjective_of_injective _ _ _ τ.injective)
    let Z : ({q : Fin t × Fin t // q.1 ≠ q.2} ⊕ (Fin n → Fin k ↪ Fin t) × (Fin k ↪ Fin t)) →
        Submodule ℝ (Fin t → E) := Sum.elim
      (fun q => LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin t => E) q.1.1 -
        LinearMap.proj q.1.2))
      fun q => (Submodule.span ℝ (Set.range fun j => (constTuples k E).mkQ fun i =>
        F j (q.1 j i))).comap (L q.2)
    obtain ⟨G, hG⟩ : ∃ G, ∀ a, G ∉ Z a := by
      by_contra h
      push Not at h
      obtain ⟨a, ha⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p := Z)
        (Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 (h x))
      rcases a with ⟨⟨a, b⟩, hab⟩ | ⟨σ, τ⟩
      · obtain ⟨e, he⟩ := exists_ne (0 : E)
        have h1 : (Pi.single a e : Fin t → E) ∈ Z (Sum.inl ⟨(a, b), hab⟩) := ha ▸ Submodule.mem_top
        have h2 : (Pi.single a e : Fin t → E) a - (Pi.single a e : Fin t → E) b = 0 :=
          LinearMap.mem_ker.1 h1
        rw [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hab), sub_zero] at h2
        exact he h2
      · have h1 : Submodule.span ℝ (Set.range fun j => (constTuples k E).mkQ fun i =>
            F j (σ j i)) = ⊤ := by
          refine eq_top_iff.2 fun v _ => ?_
          obtain ⟨x, rfl⟩ := hL τ v
          have : x ∈ Z (Sum.inr (σ, τ)) := ha ▸ Submodule.mem_top
          exact this
        have h2 := finrank_span_eq_card (hli σ)
        rw [h1, finrank_top, finrank_quotient hk, Fintype.card_fin] at h2
        omega
    refine ⟨Fin.snoc F G, fun j => ?_, fun σ => ?_⟩
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · rw [Fin.snoc_last]
        intro a b hab
        by_contra hne
        exact hG (Sum.inl ⟨(a, b), hne⟩) (LinearMap.mem_ker.2 (sub_eq_zero.2 hab))
      · rw [Fin.snoc_castSucc]
        exact hF j
    · have h1 : (fun j => (constTuples k E).mkQ fun i =>
          (Fin.snoc F G : Fin (n + 1) → Fin t → E) j (σ j i)) =
          Fin.snoc (fun j : Fin n => (constTuples k E).mkQ fun i => F j (σ j.castSucc i))
            (L (σ (Fin.last n)) G) := by
        funext j
        refine Fin.lastCases ?_ (fun j => ?_) j
        · simp only [Fin.snoc_last]
          rfl
        · simp only [Fin.snoc_castSucc]
      rw [h1, linearIndependent_finSnoc]
      exact ⟨hli fun j => σ j.castSucc,
        hG (Sum.inr (fun j => σ j.castSucc, σ (Fin.last n)))⟩

/-- **Theorem 1** of P. Soberón, *Equal coefficients and tolerance in coloured Tverberg partitions*
(2015), arXiv:1204.1202, second half: `(k - 1) d + 1` classes are necessary, for any number `t` of
points in every class. If `n ≤ (k - 1) d`, there are `n` sets of `t` points of `ℝ^d` such that the
convex hulls of `k` disjoint colorful sets never meet with equal coefficients. -/
theorem exists_not_meetEqually {d n : ℕ} (hk : 1 ≤ k) (hn : n ≤ (k - 1) * d) (t : ℕ) :
    ∃ F : Fin n → Fin t → Fin d → ℝ, (∀ j, Function.Injective (F j)) ∧
      ∀ σ : Fin n → Fin k ↪ Fin t, ¬ MeetEqually F (fun j => σ j) ∅ := by
  obtain ⟨F, hF, hli⟩ := exists_linearIndependent_mkQ (E := Fin d → ℝ) hk t n (by simpa using hn)
  refine ⟨F, hF, fun σ => ?_⟩
  rintro ⟨α, -, -, h1, h⟩
  have h2 : ∑ j, α j • (constTuples k (Fin d → ℝ)).mkQ (fun i => F j (σ j i)) = 0 := by
    simp only [← map_smul]
    rw [← map_sum]
    refine (Submodule.Quotient.mk_eq_zero _).2 (mem_constTuples.2
      ⟨∑ j, α j • F j (σ j ⟨0, hk⟩), fun i => ?_⟩)
    rw [Finset.sum_apply]
    exact h i ⟨0, hk⟩
  have h3 := Fintype.linearIndependent_iff.1 (hli σ) α h2
  simp [h3] at h1

end TopComb
