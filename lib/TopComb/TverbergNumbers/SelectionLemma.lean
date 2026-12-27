module

public import TopComb.TverbergNumbers.SelectionEquipartitions
public import TopComb.TverbergNumbers.SelectionLabelings
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# A point in the images of many faces

Let `f` be a continuous map from a simplex with `N` vertices to `ℝ^d`.

* `exists_div_pi_mul_choose_le`: some point lies in the images of at least
  `(d + 1)! / (π (d + 1)) ^ (d + 1) * C(N, d + 1)` of the `d`-dimensional faces;
* `exists_div_four_mul_choose_le`: the same with `4` in place of `π`.

This is a topological version of the first selection lemma, Theorem 2 of A. Lopez, P. Soberón,
*Asymptotically sharp bounds for the number of Tverberg partitions*, arXiv:2612.22686. For an odd
prime `p` and `q = d + 1`, all maps `u` from a set of `q p` positions to the vertices are
considered. The lower bound for the number of Tverberg labelings of `q (p - 1) + 1` positions gives
many pairs of a map `u` and an equipartition of the positions into `p` parts such that the images
under `f` of the faces spanned by the parts have a common point (`card_small_labelings_le`). If no
point lies in many images, the number of such pairs is at most a constant times the `p`-th power of
a small number (`card_common_point_le`). The result follows for `p → ∞`.
-/

@[expose] public section

noncomputable section

namespace TopComb.TverbergNumbers

open Finset ManyTverberg Classical Filter

variable {d m n p : ℕ}

/-- The affine map between simplices given by the map `u` of the vertices. -/
def vertexPush (u : Fin (n + 1) → Fin (m + 1)) (x : Fin (n + 1) → ℝ) : Fin (m + 1) → ℝ :=
  fun w => ∑ j, if u j = w then x j else 0

theorem continuous_vertexPush (u : Fin (n + 1) → Fin (m + 1)) : Continuous (vertexPush u) :=
  continuous_pi fun w => continuous_finsetSum _ fun j _ => by
    split_ifs
    · exact continuous_apply j
    · exact continuous_const

theorem vertexPush_mem_Simplex (u : Fin (n + 1) → Fin (m + 1)) {x : Fin (n + 1) → ℝ}
    (hx : x ∈ Simplex n) : vertexPush u x ∈ Simplex m := by
  refine ⟨fun w => sum_nonneg fun j _ => ?_, ?_⟩
  · split_ifs
    · exact hx.1 j
    · exact le_rfl
  · simp only [vertexPush]
    rw [sum_comm, ← hx.2]
    exact sum_congr rfl fun j _ => by simp

theorem vertexPush_mem_face (u : Fin (n + 1) → Fin (m + 1)) {x : Fin (n + 1) → ℝ}
    {F : Finset (Fin (n + 1))} (hx : x ∈ face F) : vertexPush u x ∈ face (F.image u) := by
  refine ⟨vertexPush_mem_Simplex u hx.1, fun w hw => ?_⟩
  have h0 : vertexPush u x w ≠ 0 := mem_supp.mp hw
  have hw' : (∑ j, if u j = w then x j else 0) ≠ 0 := h0
  obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero hw'
  have hu : u j = w := by
    by_contra h
    exact hj (by simp [h])
  rw [ite_eq_left hu] at hj
  exact mem_image.mpr ⟨j, hx.2 (mem_supp.mpr hj), hu⟩

/-- The images of the faces spanned by the parts of `π` under `u` have a common point. -/
def HasCommonPoint {α κ : Type*} [Fintype α] (f : (Fin (m + 1) → ℝ) → Fin d → ℝ)
    (π : α → κ) (u : α → Fin (m + 1)) : Prop :=
  ∃ w, ∀ i, w ∈ f '' face ((univ.filter fun a => π a = i).image u)

/-- For every map `u` of the positions to the vertices there are at least as many equipartitions
with a common point as in the bound for Tverberg labelings with small parts. -/
theorem card_small_labelings_le [Fact p.Prime] (hp : p ≠ 2) (hn : n = (d + 1) * (p - 1))
    {f : (Fin (m + 1) → ℝ) → Fin d → ℝ} (hf : ContinuousOn f (Simplex m))
    (u : Fin (n + 1) ⊕ Fin d → Fin (m + 1)) :
    p * ((p : ℝ) / Real.pi) ^ n ≤ ((univ.filter fun π : Fin (n + 1) ⊕ Fin d → Cp p =>
      IsEquipartition (d + 1) π ∧ HasCommonPoint f π u).card : ℝ) := by
  set f' : (Fin (n + 1) → ℝ) → Fin d → ℝ := fun x => f (vertexPush (fun j => u (Sum.inl j)) x)
  have hf' : ContinuousOn f' (Simplex n) :=
    hf.comp (continuous_vertexPush _).continuousOn fun x hx => vertexPush_mem_Simplex _ hx
  refine (mul_div_pi_pow_le_card_isGood_small hp hn hf').trans (Nat.cast_le.mpr ?_)
  have hp1 : 0 < p := (Fact.out : p.Prime).pos
  have hcard : Fintype.card (Fin (n + 1)) + Fintype.card (Fin d) =
      (d + 1) * Fintype.card (Cp p) := by
    rw [Fintype.card_fin, Fintype.card_fin, Fintype.card_multiplicative, ZMod.card, hn]
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  have hex : ∀ s : Fin (n + 1) → Cp p, (∀ i, (univ.filter fun v => s v = i).card ≤ d + 1) →
      ∃ π : Fin (n + 1) ⊕ Fin d → Cp p, IsEquipartition (d + 1) π ∧ ∀ a, π (Sum.inl a) = s a :=
    fun s hs => exists_equipartition_extending s (fun i => by convert hs i) hcard
  choose! e he hes using hex
  refine card_le_card_of_injOn e (fun s hs => ?_) fun s hs s' hs' h => ?_
  · obtain ⟨⟨w, hw⟩, hsmall⟩ := (mem_filter.mp (mem_coe.mp hs)).2
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, he s hsmall, w, fun i => ?_⟩)
    obtain ⟨x, hx, hxw⟩ := Set.mem_iInter.mp hw i
    have hx' := vertexPush_mem_face (fun j => u (Sum.inl j)) hx
    refine ⟨_, ⟨hx'.1, hx'.2.trans fun v hv => ?_⟩, hxw⟩
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
    have hj' : e s (Sum.inl j) = i := (hes s hsmall j).trans (mem_filter.mp hj).2
    exact mem_image.mpr ⟨Sum.inl j, by simpa using hj', rfl⟩
  · have h1 := (mem_filter.mp (mem_coe.mp hs)).2.2
    have h2 := (mem_filter.mp (mem_coe.mp hs')).2.2
    exact funext fun a => by rw [← hes s h1 a, ← hes s' h2 a, h]

/-- If every point lies in the images of the faces of at most `A` maps `Fin (d + 1) → Fin (m + 1)`,
then the number of maps `u` with a common point for an equipartition is at most a constant times
`A ^ p`. -/
theorem card_common_point_le {α κ : Type*} [Fintype α] [Fintype κ]
    (f : (Fin (m + 1) → ℝ) → Fin d → ℝ) {A : ℕ}
    (hA : ∀ w, (univ.filter fun v : Fin (d + 1) → Fin (m + 1) =>
      w ∈ f '' face (univ.image v)).card ≤ A)
    {π : α → κ} (hπ : IsEquipartition (d + 1) π) :
    (univ.filter fun u : α → Fin (m + 1) => HasCommonPoint f π u).card ≤
      Fintype.card (Finset (Finset (Fin (m + 1)))) * A ^ Fintype.card κ := by
  -- a point in the images of all faces of a family
  have hex : ∀ 𝒮 : Finset (Finset (Fin (m + 1))), ∃ w : Fin d → ℝ,
      (∃ w', ∀ S ∈ 𝒮, w' ∈ f '' face S) → ∀ S ∈ 𝒮, w ∈ f '' face S := fun 𝒮 => by
    by_cases h : ∃ w', ∀ S ∈ 𝒮, w' ∈ f '' face S
    · obtain ⟨w, hw⟩ := h
      exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose z hz using hex
  have hsub : (univ.filter fun u : α → Fin (m + 1) => HasCommonPoint f π u) ⊆
      univ.biUnion fun 𝒮 => univ.filter fun u : α → Fin (m + 1) =>
        ∀ i, z 𝒮 ∈ f '' face ((univ.filter fun a => π a = i).image u) := by
    intro u hu
    obtain ⟨w, hw⟩ := (mem_filter.mp hu).2
    refine mem_biUnion.mpr ⟨univ.image fun i => (univ.filter fun a => π a = i).image u,
      mem_univ _, mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩⟩
    refine hz _ ⟨w, fun S hS => ?_⟩ _ (mem_image_of_mem _ (mem_univ i))
    obtain ⟨j, -, rfl⟩ := mem_image.mp hS
    exact hw j
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ∑ 𝒮 : Finset (Finset (Fin (m + 1))), (univ.filter fun u : α → Fin (m + 1) =>
        ∀ i, z 𝒮 ∈ f '' face ((univ.filter fun a => π a = i).image u)).card := card_biUnion_le
    _ ≤ ∑ _𝒮 : Finset (Finset (Fin (m + 1))), A ^ Fintype.card κ := by
      refine sum_le_sum fun 𝒮 _ => ?_
      have h := card_filter_forall_fiber (X := Fin (m + 1)) hπ fun S => z 𝒮 ∈ f '' face S
      refine (le_of_eq ?_).trans (Nat.pow_le_pow_left (hA (z 𝒮)) _)
      convert h
    _ = _ := by rw [sum_const, card_univ, smul_eq_mul]

/-- The comparison of the two counts, for an odd prime `p`. -/
theorem pow_le_mul_pow [Fact p.Prime] (hp : p ≠ 2) {f : (Fin (m + 1) → ℝ) → Fin d → ℝ}
    (hf : ContinuousOn f (Simplex m)) {A : ℕ}
    (hA : ∀ w, (univ.filter fun v : Fin (d + 1) → Fin (m + 1) =>
      w ∈ f '' face (univ.image v)).card ≤ A) :
    (((m + 1 : ℕ) : ℝ) ^ (d + 1) * (d + 1).factorial / (Real.pi * (d + 1 : ℕ)) ^ (d + 1)) ^ p ≤
      Fintype.card (Finset (Finset (Fin (m + 1)))) * (p : ℝ) ^ (d + 1) * (A : ℝ) ^ p := by
  obtain ⟨n, hn⟩ : ∃ n, n = (d + 1) * (p - 1) := ⟨_, rfl⟩
  have hprime : p.Prime := Fact.out
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
  have hcardκ : Fintype.card (Cp p) = p := by rw [Fintype.card_multiplicative, ZMod.card]
  have hcardα : Fintype.card (Fin (n + 1) ⊕ Fin d) = (d + 1) * p := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hn]
    obtain ⟨k, hk⟩ : ∃ k, p = k + 1 := ⟨p - 1, by have := hprime.pos; omega⟩
    rw [hk, Nat.add_sub_cancel]
    ring
  set M := Fintype.card (Finset (Finset (Fin (m + 1))))
  set q := d + 1
  set 𝓔 := univ.filter fun π : Fin (n + 1) ⊕ Fin d → Cp p => IsEquipartition q π
  -- double counting
  have h1 : ((m + 1 : ℕ) : ℝ) ^ (q * p) * (p * ((p : ℝ) / Real.pi) ^ n) ≤
      𝓔.card * (M * (A : ℝ) ^ p) := by
    have hcount : ∑ u : Fin (n + 1) ⊕ Fin d → Fin (m + 1),
        (univ.filter fun π : Fin (n + 1) ⊕ Fin d → Cp p =>
          IsEquipartition q π ∧ HasCommonPoint f π u).card =
        ∑ π ∈ 𝓔, (univ.filter fun u : Fin (n + 1) ⊕ Fin d → Fin (m + 1) =>
          HasCommonPoint f π u).card := by
      simp only [card_filter]
      rw [sum_comm, sum_filter]
      refine sum_congr rfl fun π _ => ?_
      split_ifs with h <;> simp [h]
    calc ((m + 1 : ℕ) : ℝ) ^ (q * p) * (p * ((p : ℝ) / Real.pi) ^ n)
        = ∑ _u : Fin (n + 1) ⊕ Fin d → Fin (m + 1), p * ((p : ℝ) / Real.pi) ^ n := by
          rw [sum_const, card_univ, Fintype.card_fun, hcardα, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          rfl
      _ ≤ ∑ u : Fin (n + 1) ⊕ Fin d → Fin (m + 1),
          ((univ.filter fun π : Fin (n + 1) ⊕ Fin d → Cp p =>
            IsEquipartition q π ∧ HasCommonPoint f π u).card : ℝ) :=
          sum_le_sum fun u _ => card_small_labelings_le hp hn hf u
      _ = ∑ π ∈ 𝓔, ((univ.filter fun u : Fin (n + 1) ⊕ Fin d → Fin (m + 1) =>
          HasCommonPoint f π u).card : ℝ) := by exact_mod_cast hcount
      _ ≤ ∑ _π ∈ 𝓔, (M * (A : ℝ) ^ p) := by
          refine sum_le_sum fun π hπ => ?_
          have := card_common_point_le f hA (mem_filter.mp hπ).2
          rw [hcardκ] at this
          have h' : (univ.filter fun u : Fin (n + 1) ⊕ Fin d → Fin (m + 1) =>
              HasCommonPoint f π u).card ≤ M * A ^ p := by convert this
          exact_mod_cast h'
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  -- the number of equipartitions
  have h2 : (𝓔.card : ℝ) * (q.factorial : ℝ) ^ p ≤ (q : ℝ) ^ (q * p) * (p.factorial : ℝ) ^ q := by
    have h := card_equipartitions_mul_le (κ := Cp p) (q := q) (by rw [hcardα, hcardκ])
    rw [hcardκ] at h
    have h' : 𝓔.card * q.factorial ^ p ≤ q ^ (q * p) * p.factorial ^ q := by
      convert h.trans (factorial_mul_le q p)
    exact_mod_cast h'
  have h3 : (p.factorial : ℝ) ^ q ≤ (p : ℝ) ^ q * (p : ℝ) ^ n := by
    have h : p.factorial ≤ p * p ^ (p - 1) := by
      rw [← Nat.mul_factorial_pred hprime.ne_zero]
      exact Nat.mul_le_mul_left _ (factorial_pred_le_pow p)
    calc (p.factorial : ℝ) ^ q ≤ ((p * p ^ (p - 1) : ℕ) : ℝ) ^ q := by gcongr
      _ = _ := by rw [hn]; push_cast; rw [mul_pow, ← pow_mul, mul_comm (p - 1) q]
  have h4 : (p : ℝ) ^ n / Real.pi ^ (q * p) ≤ p * ((p : ℝ) / Real.pi) ^ n := by
    rw [div_pow]
    have h5 : Real.pi ^ n ≤ Real.pi ^ (q * p) :=
      pow_le_pow_right₀ (by linarith [Real.two_le_pi]) (by
        rw [hn]
        exact Nat.mul_le_mul_left _ (Nat.sub_le p 1))
    have h6 : (1 : ℝ) ≤ p := by exact_mod_cast hprime.one_le
    calc (p : ℝ) ^ n / Real.pi ^ (q * p) ≤ (p : ℝ) ^ n / Real.pi ^ n := by gcongr
      _ ≤ p * ((p : ℝ) ^ n / Real.pi ^ n) := le_mul_of_one_le_left (by positivity) h6
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.succ_pos d
  have hpi := Real.pi_pos
  -- the combination
  have h7 : ((m + 1 : ℕ) : ℝ) ^ (q * p) * (q.factorial : ℝ) ^ p / Real.pi ^ (q * p) * (p : ℝ) ^ n ≤
      (q : ℝ) ^ (q * p) * (M * (p : ℝ) ^ q * (A : ℝ) ^ p) * (p : ℝ) ^ n := by
    calc _ = ((m + 1 : ℕ) : ℝ) ^ (q * p) * ((p : ℝ) ^ n / Real.pi ^ (q * p)) *
          (q.factorial : ℝ) ^ p := by ring
      _ ≤ ((m + 1 : ℕ) : ℝ) ^ (q * p) * (p * ((p : ℝ) / Real.pi) ^ n) *
          (q.factorial : ℝ) ^ p := by gcongr
      _ ≤ 𝓔.card * (M * (A : ℝ) ^ p) * (q.factorial : ℝ) ^ p := by gcongr
      _ = (𝓔.card * (q.factorial : ℝ) ^ p) * (M * (A : ℝ) ^ p) := by ring
      _ ≤ ((q : ℝ) ^ (q * p) * ((p : ℝ) ^ q * (p : ℝ) ^ n)) * (M * (A : ℝ) ^ p) := by
          exact mul_le_mul_of_nonneg_right
            (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))) (by positivity)
      _ = _ := by ring
  have h8 := le_of_mul_le_mul_right h7 (by positivity)
  rw [div_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
    div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ (by positivity)] at h8
  linarith

/-- If `b ^ p ≤ C p ^ k a ^ p` for all odd primes `p`, then `b ≤ a`. -/
theorem le_of_forall_prime_pow_le {a b C : ℝ} (k : ℕ) (ha : 0 ≤ a)
    (h : ∀ p : ℕ, p.Prime → p ≠ 2 → b ^ p ≤ C * (p : ℝ) ^ k * a ^ p) : b ≤ a := by
  by_contra! hab
  have hb : 0 < b := ha.trans_lt hab
  have hlim : Tendsto (fun p : ℕ => C * ((p : ℝ) ^ k * (a / b) ^ p)) atTop (nhds (C * 0)) :=
    (tendsto_pow_const_mul_const_pow_of_lt_one k (div_nonneg ha hb.le)
      ((div_lt_one hb).mpr hab)).const_mul C
  rw [mul_zero] at hlim
  obtain ⟨P, hP⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds one_pos))
  obtain ⟨p, hpP, hprime⟩ := Nat.exists_infinite_primes (max P 3)
  have h1 := hP p (le_of_max_le_left hpP)
  have h2 := h p hprime (by have := le_of_max_le_right hpP; omega)
  have h3 : C * ((p : ℝ) ^ k * (a / b) ^ p) = C * (p : ℝ) ^ k * a ^ p / b ^ p := by
    rw [div_pow]
    ring
  rw [h3, div_lt_one (pow_pos hb p)] at h1
  exact absurd h1 (not_lt.mpr h2)

/-- **A point in the images of many faces**, with the constant `π`: for a continuous map from the
simplex with `m + 1 ≥ d + 1` vertices to `ℝ^d` some point lies in the images of at least
`(d + 1)! / (π (d + 1)) ^ (d + 1) * C(m + 1, d + 1)` of the `d`-dimensional faces. This is Theorem 2
of arXiv:2612.22686 with `π` in place of `4`. -/
theorem exists_div_pi_mul_choose_le (hdm : d ≤ m) {f : (Fin (m + 1) → ℝ) → Fin d → ℝ}
    (hf : ContinuousOn f (Simplex m)) :
    ∃ w : Fin d → ℝ, ((d + 1).factorial : ℝ) / (Real.pi ^ (d + 1) * ((d : ℝ) + 1) ^ (d + 1)) *
      (m + 1).choose (d + 1) ≤
        (((powersetCard (d + 1) univ).filter fun S : Finset (Fin (m + 1)) =>
          w ∈ f '' face S).card : ℝ) := by
  -- a point in the largest number of images
  let a (w : Fin d → ℝ) : ℕ :=
    (univ.filter fun v : Fin (d + 1) → Fin (m + 1) => w ∈ f '' face (univ.image v)).card
  have hfin : (Set.range a).Finite := (Set.finite_Iic
    (univ : Finset (Fin (d + 1) → Fin (m + 1))).card).subset (by
      rintro _ ⟨w, rfl⟩
      exact card_le_card (filter_subset _ _))
  obtain ⟨_, ⟨w, rfl⟩, hmax⟩ := Set.exists_max_image (Set.range a) id hfin ⟨_, Set.mem_range_self 0⟩
  have hA : ∀ w', a w' ≤ a w := fun w' => hmax _ (Set.mem_range_self w')
  refine ⟨w, ?_⟩
  have h1 : ((m + 1 : ℕ) : ℝ) ^ (d + 1) * (d + 1).factorial /
      (Real.pi * (d + 1 : ℕ)) ^ (d + 1) ≤ (a w : ℝ) :=
    le_of_forall_prime_pow_le (d + 1) (Nat.cast_nonneg _) fun p hp hp2 => by
      have : Fact p.Prime := ⟨hp⟩
      exact pow_le_mul_pow hp2 hf hA
  have h2 := card_mul_choose_le (X := Fin (m + 1)) (q := d + 1)
    (g := fun S => w ∈ f '' face S) (by rw [Fintype.card_fin]; omega) fun S T hST => by
      rintro ⟨x, hx, rfl⟩
      exact ⟨x, ⟨hx.1, hx.2.trans hST⟩, rfl⟩
  rw [Fintype.card_fin] at h2
  have h2' : a w * (m + 1).choose (d + 1) ≤
      ((powersetCard (d + 1) univ).filter fun S : Finset (Fin (m + 1)) =>
        w ∈ f '' face S).card * (m + 1) ^ (d + 1) := by convert h2
  have h3 : (a w : ℝ) * (m + 1).choose (d + 1) ≤
      (((powersetCard (d + 1) univ).filter fun S : Finset (Fin (m + 1)) =>
        w ∈ f '' face S).card : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (d + 1) := by exact_mod_cast h2'
  have hm : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) ^ (d + 1) := by positivity
  refine le_of_mul_le_mul_right ?_ hm
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)).trans h3)
  rw [mul_pow]
  push_cast
  ring

/-- **A point in the images of many faces.** For a continuous map from the simplex with `N ≥ d + 1`
vertices, `N = m + 1`, to `ℝ^d` some point lies in the images of at least
`(d + 1)! / (4 ^ (d + 1) (d + 1) ^ (d + 1)) * C(N, d + 1)` of the `d`-dimensional faces. Theorem 2
of arXiv:2612.22686. -/
theorem exists_div_four_mul_choose_le (hdm : d ≤ m) {f : (Fin (m + 1) → ℝ) → Fin d → ℝ}
    (hf : ContinuousOn f (Simplex m)) :
    ∃ w : Fin d → ℝ, ((d + 1).factorial : ℝ) / (4 ^ (d + 1) * ((d : ℝ) + 1) ^ (d + 1)) *
      (m + 1).choose (d + 1) ≤
        (((powersetCard (d + 1) univ).filter fun S : Finset (Fin (m + 1)) =>
          w ∈ f '' face S).card : ℝ) := by
  obtain ⟨w, hw⟩ := exists_div_pi_mul_choose_le hdm hf
  refine ⟨w, le_trans ?_ hw⟩
  have := Real.pi_le_four
  have := Real.pi_pos
  gcongr

end TopComb.TverbergNumbers
