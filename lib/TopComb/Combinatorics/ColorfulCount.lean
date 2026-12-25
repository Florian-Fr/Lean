module

public import Mathlib.GroupTheory.Perm.Fin
public import TopComb.Prescribable.Inputs

@[expose] public section

/-!
# The number of colorful Tverberg types

A colorful coloring `c : {0, …, (r-1)(d+1)} → [r]` consists of `d + 1` permutations of the `r`
colors, one for each window of `r` consecutive positions, and the last color of a window is the
first color of the next one. Hence there are `r! · ((r-1)!)^d` colorful colorings
(`ncard_colorful`), that is, `((r-1)!)^d` colorful partitions (B. Bukh, P.-S. Loh and G. Nivasch,
*Classifying unavoidable Tverberg partitions*, arXiv:1611.01078, §1.1).
-/

noncomputable section

open Finset

namespace TopComb

variable {p d : ℕ}

/-- The permutations of `Fin (p + 1)` with a prescribed value at `0`. -/
theorem card_perm_apply_zero (b : Fin (p + 1)) :
    #{τ : Equiv.Perm (Fin (p + 1)) | τ 0 = b} = p.factorial := by
  have : ({τ : Equiv.Perm (Fin (p + 1)) | τ 0 = b} : Finset _) =
      univ.map ⟨fun e : Equiv.Perm (Fin p) => Equiv.Perm.decomposeFin.symm (b, e),
        fun e e' h => by simpa using h⟩ := by
    ext τ
    simp only [mem_filter, mem_univ, true_and, mem_map]
    constructor
    · rintro rfl
      refine ⟨(Equiv.Perm.decomposeFin τ).2, ?_⟩
      have h1 : (Equiv.Perm.decomposeFin τ).1 = τ 0 := by
        have := Equiv.Perm.decomposeFin_symm_apply_zero (Equiv.Perm.decomposeFin τ).1
          (Equiv.Perm.decomposeFin τ).2
        rw [Prod.mk.eta, Equiv.symm_apply_apply] at this
        exact this.symm
      rw [← h1]
      exact Equiv.symm_apply_apply _ τ
    · rintro ⟨e, rfl⟩
      exact Equiv.Perm.decomposeFin_symm_apply_zero b e
  rw [this, card_map, card_univ, Fintype.card_perm, Fintype.card_fin]

/-- Chains of permutations: the last value of each one is the first value of the next one. -/
def permChains (p d : ℕ) : Finset (Fin (d + 1) → Equiv.Perm (Fin (p + 1))) :=
  {σ | ∀ k : Fin d, σ k.castSucc (Fin.last p) = σ k.succ 0}

theorem card_permChains (p d : ℕ) :
    #(permChains p d) = (p + 1).factorial * p.factorial ^ d := by
  induction d with
  | zero =>
    have : permChains p 0 = univ := by
      ext σ
      simp [permChains]
    rw [this, card_univ, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin]
    simp
  | succ d ih =>
    have h : permChains p (d + 1) = (permChains p d).biUnion fun σ =>
        ({τ : Equiv.Perm (Fin (p + 1)) | τ 0 = σ (Fin.last d) (Fin.last p)} : Finset _).image
          fun τ => (Fin.snoc σ τ : Fin (d + 2) → Equiv.Perm (Fin (p + 1))) := by
      ext ρ
      simp only [permChains, mem_filter, mem_univ, true_and, mem_biUnion, mem_image]
      constructor
      · intro hρ
        refine ⟨Fin.init ρ, fun k => ?_, ρ (Fin.last _), ?_, Fin.snoc_init_self ρ⟩
        · have := hρ k.castSucc
          rwa [← Fin.castSucc_succ] at this
        · exact (hρ (Fin.last d)).symm
      · rintro ⟨σ, hσ, τ, hτ, rfl⟩ k
        refine Fin.lastCases ?_ (fun k => ?_) k
        · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hτ]
        · rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
          exact hσ k
    rw [h, card_biUnion, sum_congr rfl fun σ _ => ?_, sum_const, ih, smul_eq_mul, pow_succ,
      mul_assoc]
    · rw [card_image_of_injective, card_perm_apply_zero]
      intro τ τ' h
      simpa using congrFun h (Fin.last _)
    · intro σ _ σ' _ hne
      refine disjoint_left.2 ?_
      rintro ρ h1 h2
      obtain ⟨τ, -, rfl⟩ := mem_image.1 h1
      obtain ⟨τ', -, h3⟩ := mem_image.1 h2
      refine hne (funext fun k => ?_)
      have := congrFun h3 k.castSucc
      simpa using this.symm

/-- The coloring with the given windows. -/
def ofChain (σ : Fin (d + 1) → Equiv.Perm (Fin (p + 1))) (i : Fin (p * (d + 1) + 1)) :
    Fin (p + 1) :=
  if h : (i : ℕ) / p < d + 1 then σ ⟨i / p, h⟩ (Fin.ofNat (p + 1) (i % p))
  else σ (Fin.last d) (Fin.last p)

theorem ofChain_window (hp : 0 < p) {σ : Fin (d + 1) → Equiv.Perm (Fin (p + 1))}
    (hσ : σ ∈ permChains p d) (k : Fin (d + 1)) (j : Fin (p + 1))
    (h : p * k + j < p * (d + 1) + 1) : ofChain σ ⟨p * k + j, h⟩ = σ k j := by
  have hσ' : ∀ k : Fin d, σ k.castSucc (Fin.last p) = σ k.succ 0 := (mem_filter.1 hσ).2
  unfold ofChain
  dsimp only
  rcases Nat.lt_or_ge j p with hj | hj
  · have h1 : (p * k + j) / p = k := by
      rw [Nat.mul_add_div hp, Nat.div_eq_of_lt hj, add_zero]
    have h2 : (p * k + j) % p = j := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    simp only [h1, h2, k.2, dite_true]
    congr 1
    exact Fin.ext (by simp)
  · obtain rfl : j = Fin.last p := Fin.ext (by have := j.2; simp; omega)
    have h1 : (p * k + Fin.last p) / p = k + 1 := by
      rw [Fin.val_last, Nat.mul_add_div hp, Nat.div_self hp]
    have h2 : (p * k + Fin.last p) % p = 0 := by
      rw [Fin.val_last, Nat.mul_add_mod, Nat.mod_self]
    simp only [h1, h2]
    split_ifs with hk
    · have := hσ' ⟨k, by omega⟩
      exact this.symm
    · congr 1
      rw [show k = Fin.last d from Fin.ext (by have := k.2; simp; omega)]

/-- **The number of colorful colorings** is `r! · ((r - 1)!)^d`. -/
theorem ncard_colorful {r : ℕ} (hr : 1 ≤ r) (d : ℕ) :
    {c : Fin ((r - 1) * (d + 1) + 1) → Fin r | Colorful r d c}.ncard =
      r.factorial * (r - 1).factorial ^ d := by
  obtain ⟨p, rfl⟩ : ∃ p, r = p + 1 := ⟨r - 1, by omega⟩
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    have : {c : Fin ((0 + 1 - 1) * (d + 1) + 1) → Fin (0 + 1) | Colorful (0 + 1) d c} = {0} := by
      ext c
      refine ⟨fun _ => Subsingleton.elim _ _, fun _ k => ⟨fun a b _ => Subsingleton.elim a b,
        fun j => ⟨0, Subsingleton.elim _ _⟩⟩⟩
    rw [this]
    simp
  rw [show (p + 1 - 1).factorial = p.factorial from rfl, ← card_permChains,
    ← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr (fun σ _ => ofChain σ) (fun σ hσ k => ?_) (fun σ τ hσ hτ h => ?_)
    fun c hc => ?_
  · have : (fun j : Fin (p + 1) => ofChain σ ⟨p * k + j, window_lt (r := p + 1) k.2 j.2⟩) = σ k :=
      funext fun j => ofChain_window hp hσ k j _
    exact this ▸ (σ k).bijective
  · refine funext fun k => Equiv.ext fun j => ?_
    rw [← ofChain_window hp hσ k j (window_lt (r := p + 1) k.2 j.2),
      ← ofChain_window hp hτ k j (window_lt (r := p + 1) k.2 j.2), h]
  · let σ : Fin (d + 1) → Equiv.Perm (Fin (p + 1)) := fun k => Equiv.ofBijective _ (hc k)
    have hσ : σ ∈ permChains p d := mem_filter.2 ⟨mem_univ _, fun k => by
      simp only [σ, Equiv.ofBijective_apply]
      congr 1⟩
    refine ⟨σ, hσ, funext fun i => ?_⟩
    have hi : (i : ℕ) < p * (d + 1) + 1 := i.2
    rcases Nat.lt_or_ge i (p * (d + 1)) with h | h
    · have hk : (i : ℕ) / p < d + 1 := (Nat.div_lt_iff_lt_mul hp).2 (h.trans_eq (mul_comm _ _))
      have hj : (i : ℕ) % p < p + 1 := (Nat.mod_lt _ hp).trans (Nat.lt_succ_self _)
      have e : i = ⟨p * (⟨i / p, hk⟩ : Fin (d + 1)) + (⟨i % p, hj⟩ : Fin (p + 1)),
          window_lt (r := p + 1) hk hj⟩ := Fin.ext (Nat.div_add_mod _ _).symm
      rw [e, ofChain_window hp hσ]
      rfl
    · have e : i = ⟨p * (Fin.last d) + (Fin.last p),
          window_lt (r := p + 1) (Fin.last d).2 (Fin.last p).2⟩ := Fin.ext (by
        simp only [Fin.val_last]
        have : p * (d + 1) = p * d + p := by ring
        omega)
      rw [e, ofChain_window hp hσ]
      rfl

end TopComb
