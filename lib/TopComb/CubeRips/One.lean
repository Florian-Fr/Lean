module

public import TopComb.CubeRips.OneLink
public import TopComb.CubeRips.Summation
public import TopComb.CubeRips.CoordinateCount

/-! # The hypercube at scale one

The circle count from the introduction of arXiv:2103.01040
is the sum over nonzero vertices of one less than the number of
earlier neighbors. Counting these neighbors counts each edge once.
-/

@[expose] public section
noncomputable section
namespace TopComb.CubeRips

open Finset HammingVR TauCeti.SetLike PreAbstractSimplicialComplex
open scoped ContinuousMap

theorem one_matching {n m : ℕ} (hm : 0 < m) (hn : m ≤ 2^n) :
    ∃ c, HasSphereMatching (initial n m 1) 1 c ∧
      c + m = (∑ k ∈ range m, #(ones (word n k))) + 1 := by
  induction m, hm using Nat.le_induction with
  | base =>
    refine ⟨0,.of_collapsible ((initial_one n 1).collapsible (Set.toFinite _)) _,?_⟩
    rw [sum_range_one,zero_ones,card_empty]
  | succ m hm ih =>
    obtain ⟨c,hc,he⟩ := ih (by omega)
    have h := ofBits_word (n := n) (k := m) hn
    have hp : 0 < Nat.ofBits (word n m) := by omega
    have hl := one_link_matching hp
    have hd := delete_last (word n m) 1
    rw [h] at hl hd
    refine ⟨_,HasSphereMatching.of_link_deletion hl (hd.symm ▸ hc),?_⟩
    rw [sum_range_succ]
    have := card_pos.mpr (ones_nonempty hp)
    omega

theorem sum_ones (n : ℕ) :
    (∑ k ∈ range (2^n), #(ones (word n k))) = n * 2^(n-1) := by
  have h (x : Word n) : #(ones x) = ∑ i, if x i then 1 else 0 := by
    rw [ones,card_image_of_injective _ (fun _ _ he => Fin.ext (Nat.succ.inj he))]
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  rw [sum_words (fun x : Word n => #(ones x))]
  simp_rw [h]
  rw [sum_comm]
  have hv (i : Fin n) : (∑ x : Word n, if x i then 1 else 0) = 2^(n-1) := by
    have he : (univ.filter fun x : Word n => x i) = fixed {i} (fun _ => true) := by
      ext x
      simp [mem_fixed]
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one,he,card_fixed,card_singleton]
  simp [hv]

/-- The scale-one circle bouquet of arXiv:2103.01040. The multiplicity is written
as edges plus one minus vertices so that the formula also applies for `n ≤ 1`. -/
theorem one_homotopyEquiv (n : ℕ) :
    Nonempty ((vr n 1).Realization ≃ₕ TopCat.sphereBouquet (n * 2^(n-1) + 1 - 2^n) 1) := by
  obtain ⟨c,h,he⟩ := one_matching (Nat.two_pow_pos n) (le_refl _)
  rw [sum_ones] at he
  rw [initial_full] at h
  rw [← he,Nat.add_sub_cancel]
  obtain ⟨e⟩ := h.nonempty_homotopyEquiv_sphereBouquet (Set.toFinite _)
  exact ⟨(Nerve.realizationHomeomorph _).toHomotopyEquiv.trans e⟩

end TopComb.CubeRips
