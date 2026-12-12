module

public import TopComb.Kneser.Stretched
public import TopComb.Kneser.Stable

/-!
# Stability of colorful tuples

Every part of a colorful tuple is almost `2`-stable. This is the combinatorial property of the
stretched moment curve used in Theorems 3.6, 3.10, 4.2 and 4.3 of arXiv:1710.09434.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb

/-- Consecutive positions in a colorful partition have different colors
(Lemma 3.2 and the proof of Theorem 3.6 of arXiv:1710.09434). -/
theorem Colorful.ne_of_consecutive {r d : ℕ} (hr : 2 ≤ r)
    {c : Fin ((r - 1) * (d + 1) + 1) → Fin r} (hc : Colorful r d c)
    {u v : Fin ((r - 1) * (d + 1) + 1)} (huv : u.val + 1 = v.val) : c u ≠ c v := by
  have hp : 0 < r - 1 := by omega
  have hmod := Nat.mod_lt u.val hp
  have hdiv := Nat.div_add_mod u.val (r - 1)
  have hk : u.val / (r - 1) < d + 1 := by
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    have := v.isLt
    calc u.val < (r - 1) * (d + 1) := by omega
      _ = (d + 1) * (r - 1) := Nat.mul_comm _ _
  let k : Fin (d + 1) := ⟨u.val / (r - 1), hk⟩
  let a : Fin r := ⟨u.val % (r - 1), by omega⟩
  let b : Fin r := ⟨u.val % (r - 1) + 1, by omega⟩
  have ha : (⟨(r - 1) * k.val + a.val, window_lt k.isLt a.isLt⟩ :
      Fin ((r - 1) * (d + 1) + 1)) = u := Fin.ext (by simpa [k, a] using hdiv)
  have hb : (⟨(r - 1) * k.val + b.val, window_lt k.isLt b.isLt⟩ :
      Fin ((r - 1) * (d + 1) + 1)) = v := by
    apply Fin.ext
    dsimp [k, b]
    omega
  intro h
  have hab : a = b := (hc k).1 (by simpa only [ha, hb] using h)
  have := congrArg Fin.val hab
  dsimp [a, b] at this
  omega

/-- Every part of a colorful tuple is almost `2`-stable
(the proof of Theorem 3.6 of arXiv:1710.09434). -/
theorem IsColorfulTuple.isAlmostStable {r d N : ℕ} (hr : 2 ≤ r)
    {S : Fin r → Finset (Fin N)} (hS : IsColorfulTuple r d S) (q : Fin r) :
    IsAlmostStable (S q) := by
  obtain ⟨e, c, hc, hSj⟩ := hS
  intro i hi j hj hij
  rw [hSj q] at hi hj
  obtain ⟨a, ha, rfl⟩ := mem_map.mp hi
  obtain ⟨b, hb, rfl⟩ := mem_map.mp hj
  change (e a).val + 1 = (e b).val at hij
  have hca := (mem_filter.mp ha).2
  have hcb := (mem_filter.mp hb).2
  have hab : a < b := e.lt_iff_lt.mp (Fin.lt_def.mpr (by omega))
  have hab' : a.val + 1 = b.val := by
    by_contra h
    let m : Fin ((r - 1) * (d + 1) + 1) := ⟨a.val + 1, by omega⟩
    have ham : a < m := Fin.lt_def.mpr (by dsimp [m]; omega)
    have hmb : m < b := Fin.lt_def.mpr (by dsimp [m]; omega)
    have h₁ : (e a).val < (e m).val := e.strictMono ham
    have h₂ : (e m).val < (e b).val := e.strictMono hmb
    omega
  exact hc.ne_of_consecutive hr hab' (hca.trans hcb.symm)

/-- Almost stability passes to subsets (the stable-family constructions of arXiv:1710.09434). -/
theorem IsAlmostStable.mono {n : ℕ} {σ τ : Finset (Fin n)} (hσ : IsAlmostStable σ)
    (hτ : τ ⊆ σ) : IsAlmostStable τ := fun i hi j hj => hσ i (hτ hi) j (hτ hj)

/-- Almost stability passes to the first `n` vertices
(the padding construction in Section 4 of arXiv:1710.09434). -/
theorem IsAlmostStable.preimage_castLE {n M : ℕ} (hn : n ≤ M) {σ : Finset (Fin M)}
    (hσ : IsAlmostStable σ) :
    IsAlmostStable (σ.preimage (Fin.castLEEmb hn) (Fin.castLEEmb hn).injective.injOn) := by
  intro i hi j hj
  exact hσ ((Fin.castLEEmb hn) i) (mem_preimage.mp hi)
    ((Fin.castLEEmb hn) j) (mem_preimage.mp hj)

/-- An almost stable set without both endpoints of the linear order is cyclically `2`-stable
(the passage from `K` to `K ∩ L` in Theorems 3.6 and 4.2 of arXiv:1710.09434). -/
theorem IsAlmostStable.isStable_two {n : ℕ} {σ : Finset (Fin n)} (hσ : IsAlmostStable σ)
    (hwrap : ∀ i ∈ σ, ∀ j ∈ σ, i.val = 0 → j.val + 1 = n → False) : IsStable 2 σ := by
  intro i hi j hj hij
  have hn := i.isLt
  have hjn := j.isLt
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have heq : (j.val + n - i.val) % n = j.val - i.val := by
      rw [show j.val + n - i.val = (j.val - i.val) + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [heq]
    have := hσ i hi j hj
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    by_contra h
    exact hwrap j hj i hi (by omega) (by omega)

end TopComb
