module

public import SignRank.Height
public import SignRank.VC
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.GroupTheory.Coset.Card

@[expose] public section

/-!
# The Hadamard matrix

The `2^n × 2^n` Hadamard matrix `H_{x,y} = (-1)^{⟨x, y⟩}` on `𝔽₂^n` (`hadamard n`).

* `lemma_31` (Lemma 31 of arXiv:2604.01510): its height is `n + 1`. Every member of `𝓘(H)` is an
  affine subspace of `𝔽₂^n`, so its size is a power of `2`; the coordinate subspaces form a chain
  of length `n + 1`.
* `vc_hadamard`: its VC dimension is `n`, and `theorem_32_lower` (the lower bound of Theorem 32):
  `n − 1 ≤ ind(S(H))`, by Proposition 6.
-/

noncomputable section
open Set Finset

namespace SignRank
open TopComb TopologicalFLM

/-- The inner product `⟨x, y⟩ = ∑ x_i y_i` of `𝔽₂^n`. -/
def dot {n : ℕ} (x y : Fin n → ZMod 2) : ZMod 2 := ∑ i, x i * y i

/-- The Hadamard matrix `H_{x,y} = (-1)^{⟨x, y⟩}`. -/
def hadamard (n : ℕ) (x y : Fin n → ZMod 2) : ℝ := if dot x y = 0 then 1 else -1

theorem zmod2_eq_one_of_ne_zero {z : ZMod 2} (h : z ≠ 0) : z = 1 := by
  revert z h; decide

theorem dot_add {n : ℕ} (x a b : Fin n → ZMod 2) : dot x (a + b) = dot x a + dot x b := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem dot_comm {n : ℕ} (x y : Fin n → ZMod 2) : dot x y = dot y x := by
  simp only [dot, mul_comm]

theorem dot_single {n : ℕ} (i : Fin n) (y : Fin n → ZMod 2) : dot (Pi.single i 1) y = y i := by
  simp only [dot, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

theorem add_self_fun {n : ℕ} (y : Fin n → ZMod 2) : y + y = 0 := by
  funext i
  have h : ∀ z : ZMod 2, z + z = 0 := by decide
  exact h (y i)

/-- Sets closed under `a + b + c`: in `𝔽₂^n` these are the affine subspaces and the empty set. -/
def AffineClosed {n : ℕ} (S : Set (Fin n → ZMod 2)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a + b + c ∈ S

theorem affineClosed_shore {n : ℕ} {S : Set (Fin n → ZMod 2)} (h : S ∈ shores (hadamard n)) :
    AffineClosed S := by
  have key (x : Fin n → ZMod 2) (e : ZMod 2) : AffineClosed {y | dot x y = e} := by
    intro a ha b hb c hc
    simp only [Set.mem_ofPred_eq] at ha hb hc ⊢
    rw [dot_add, dot_add, ha, hb, hc]
    have h3 : ∀ z : ZMod 2, z + z + z = z := by decide
    exact h3 e
  obtain ⟨x, rfl | rfl⟩ := h
  · convert key x 0 using 1
    ext y
    simp only [Set.mem_ofPred_eq, hadamard]
    split_ifs with h <;> norm_num [h]
  · convert key x 1 using 1
    ext y
    simp only [Set.mem_ofPred_eq, hadamard]
    split_ifs with h
    · simp [h]; norm_num
    · simp [zmod2_eq_one_of_ne_zero h]

/-- A nonempty set closed under `a + b + c` has a power of `2` as its size, at most `2^n`. -/
theorem ncard_eq_two_pow {n : ℕ} {S : Set (Fin n → ZMod 2)} (hS : AffineClosed S)
    (hne : S.Nonempty) : ∃ m ≤ n, S.ncard = 2 ^ m := by
  obtain ⟨y₀, hy₀⟩ := hne
  have h2 (z : Fin n → ZMod 2) : z + y₀ + y₀ = z := by rw [add_assoc, add_self_fun, add_zero]
  let H : AddSubgroup (Fin n → ZMod 2) :=
    { carrier := {z | z + y₀ ∈ S}
      add_mem' := fun {a b} ha hb => by
        have := hS _ ha _ hb _ hy₀
        simp only [Set.mem_ofPred_eq] at this ⊢
        convert this using 1
        have : y₀ + y₀ = 0 := add_self_fun y₀
        calc a + b + y₀ = a + b + y₀ + (y₀ + y₀) := by rw [this, add_zero]
          _ = a + y₀ + (b + y₀) + y₀ := by abel
      zero_mem' := by simpa using hy₀
      neg_mem' := fun {a} ha => by
        have : -a = a := by rw [neg_eq_iff_add_eq_zero, add_self_fun]
        simpa [this] using ha }
  have he : S.ncard = Nat.card H := by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_congr
      { toFun := fun s => ⟨s.val + y₀, by simp [H, h2, s.property]⟩
        invFun := fun z => ⟨z.val + y₀, z.property⟩
        left_inv := fun s => by simp [h2]
        right_inv := fun z => by ext1; simp [h2] }
  have hd : Nat.card H ∣ 2 ^ n := by
    have := AddSubgroup.card_addSubgroup_dvd_card H
    simpa [Nat.card_eq_fintype_card, ZMod.card] using this
  obtain ⟨m, hm, hc⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  exact ⟨m, hm, he.trans hc⟩

theorem affineClosed_of_mem_interFamily {n : ℕ} {S : Set (Fin n → ZMod 2)}
    (h : S ∈ interFamily (hadamard n)) : AffineClosed S := by
  obtain ⟨-, F, -, hF, rfl⟩ := h
  intro a ha b hb c hc
  simp only [Set.mem_iInter] at ha hb hc ⊢
  exact fun T hT => affineClosed_shore (hF hT) _ (ha T hT) _ (hb T hT) _ (hc T hT)

/-- Strict chains in `𝓘(H)` have length at most `n + 1`. -/
theorem hasChain_le {n k : ℕ} (h : HasChain (hadamard n) k) : k ≤ n + 1 := by
  obtain ⟨c, hc, hmem⟩ := h
  have hm (i : Fin k) := ncard_eq_two_pow (affineClosed_of_mem_interFamily (hmem i)) (hmem i).1
  choose m hmn hm using hm
  have hinj : Function.Injective
      fun i : Fin k => (⟨m i, Nat.lt_succ_of_le (hmn i)⟩ : Fin (n + 1)) := by
    intro i j hij
    have he : m i = m j := congrArg Fin.val hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := Set.ncard_lt_ncard (hc hlt) (Set.toFinite _)
      rw [hm, hm, he] at this
      exact lt_irrefl _ this
    · have := Set.ncard_lt_ncard (hc hlt) (Set.toFinite _)
      rw [hm, hm, he] at this
      exact lt_irrefl _ this
  simpa using Fintype.card_le_of_injective _ hinj

/-- The coordinate subspace `{y | y_i = 0 for i ≥ k}`. -/
def coordSubspace (n k : ℕ) : Set (Fin n → ZMod 2) := {y | ∀ i : Fin n, k ≤ i.val → y i = 0}

theorem coordSubspace_mem (n : ℕ) (k : ℕ) : coordSubspace n k ∈ interFamily (hadamard n) := by
  classical
  refine ⟨⟨0, fun _ _ => rfl⟩, insert {y | hadamard n 0 y = 1}
    ((Finset.univ.filter fun i : Fin n => k ≤ i.val).image
      fun i => {y | hadamard n (Pi.single i 1) y = 1}), Finset.insert_nonempty _ _, ?_, ?_⟩
  · intro T hT
    rcases Finset.mem_insert.mp hT with rfl | hT
    · exact ⟨0, Or.inl rfl⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hT
      exact ⟨_, Or.inl rfl⟩
  · ext y
    simp only [coordSubspace, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_insert,
      Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro hy T (rfl | ⟨i, hi, rfl⟩)
      · simp [hadamard, dot]
      · simp [hadamard, dot_single, hy i hi]
    · intro hy i hi
      have := hy _ (Or.inr ⟨i, hi, rfl⟩)
      simp only [Set.mem_ofPred_eq, hadamard, dot_single] at this
      split_ifs at this with h
      · exact h
      · norm_num at this

/-- **Lemma 31** of arXiv:2604.01510: the Hadamard matrix of size `2^n` has height `n + 1`. -/
theorem lemma_31 (n : ℕ) : height (hadamard n) = n + 1 := by
  refine le_antisymm (height_le fun k hk => hasChain_le hk) (le_height (fun k hk => hasChain_le hk)
    ⟨fun k => coordSubspace n k, ?_, fun k => coordSubspace_mem n k⟩)
  intro a b hab
  refine Set.ssubset_iff_subset_ne.mpr ⟨fun y hy i hi => hy i (le_trans (le_of_lt hab) hi), ?_⟩
  intro he
  have ha : (a : ℕ) < n := lt_of_lt_of_le hab (Nat.lt_succ_iff.mp b.isLt)
  have hmem : (Pi.single (⟨a, ha⟩ : Fin n) (1 : ZMod 2)) ∈ coordSubspace n b := by
    intro i hi
    have : i ≠ ⟨a, ha⟩ := fun h => by subst h; simp at hi; omega
    simp [this]
  have he' : coordSubspace n a = coordSubspace n b := he
  rw [← he'] at hmem
  have := hmem ⟨a, ha⟩ le_rfl
  simp at this

/-- The VC dimension of the Hadamard matrix of size `2^n` is `n`: the unit vectors are shattered,
and a shattered set of `t` columns needs `2^t` rows. -/
theorem vc_hadamard (n : ℕ) : Sign.vc (hadamard n) = n := by
  classical
  apply le_antisymm
  · refine Finset.sup_le fun T hT => ?_
    have hs := (Finset.mem_filter.mp hT).2
    choose r hr using hs
    let f : (T → Bool) → (Fin n → ZMod 2) := fun s =>
      r fun j => if hj : j ∈ T then s ⟨j, hj⟩ else true
    have hf : Function.Injective f := by
      intro s s' he
      funext j
      have h1 := hr (fun j => if hj : j ∈ T then s ⟨j, hj⟩ else true) j j.property
      have h2 := hr (fun j => if hj : j ∈ T then s' ⟨j, hj⟩ else true) j j.property
      have e := h1.symm.trans ((congrArg (fun x => hadamard n x j) he).trans h2)
      simp only [Subtype.coe_eta, j.property, dite_true] at e
      cases hs : s j <;> cases hs' : s' j <;> simp only [hs, hs'] at e <;>
        first | rfl | (norm_num at e)
    have := Fintype.card_le_of_injective f hf
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Fintype.card_fin,
      ZMod.card] at this
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp this
  · let T := Finset.univ.image fun i : Fin n => (Pi.single i (1 : ZMod 2) : Fin n → ZMod 2)
    have hinj : Function.Injective fun i : Fin n => (Pi.single i (1 : ZMod 2) : Fin n → ZMod 2) :=
      fun i j h => (Pi.single_left_inj one_ne_zero).mp h
    have hT : T.card = n := by simp [T, Finset.card_image_of_injective _ hinj]
    have hsh : Sign.Shattered (hadamard n) T := by
      intro s
      refine ⟨fun i => if s (Pi.single i 1) then 0 else 1, fun y hy => ?_⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
      have hc : dot (fun i => if s (Pi.single i 1) then (0 : ZMod 2) else 1) (Pi.single i 1) =
          if s (Pi.single i 1) then 0 else 1 := by
        rw [dot_comm, dot_single]
      simp only [hadamard, hc]
      cases s (Pi.single i 1) <;> simp
    have := Sign.dim_le hsh
    rwa [hT] at this

/-- **Theorem 32** of arXiv:2604.01510, the lower bound: `n − 1 ≤ ind(S(H))` for the Hadamard
matrix of size `2^n`. -/
theorem theorem_32_lower (n : ℕ) :
    (((n : ℝ) - 1 : ℝ) : WithTop ℝ) ≤ index (Sign.neg (hadamard n)) := by
  have := (chain_3_index (hadamard n)).1
  rwa [vc_hadamard] at this

end SignRank
