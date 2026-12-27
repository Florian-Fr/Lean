module

public import TopComb.Piercing.FractionalHellyProperty
public import TopComb.Piercing.PQ
public import TopComb.Piercing.SelectionToNets

/-!
# The (p, q)-theorem from a fractional Helly property and a selection lemma

Let `𝓕` be a family of subsets of a set `X`. If `𝓕` has a fractional Helly property and a selection
property, then the finite families of members of `𝓕` with the `(p, q)`-property are pierced by a
bounded number of points. This is the proof of N. Alon and D. J. Kleitman of the (p, q)-theorem in a
general setting, which is due to N. Alon, G. Kalai, J. Matoušek and R. Meshulam.

* `TopComb.Piercing.HasFractionalHelly.exists_forall_le_load`: the fractional version. Let
  `P = (m - 1) (p - 1) + 1` and let `𝓕` have the fractional Helly property `FH(m, 1 / C(P, m), β)`.
  If among any `p` members of a family of nonempty sets of `𝓕` some `m` have a common point, then
  for all probability weights on the family some point lies in sets of total weight at least `β`.
* `TopComb.Piercing.HasFractionalHelly.exists_piercing_of_hasPQProperty`: **the (p, q)-theorem**
  with `(a / β)^a / c` points, if `𝓕` moreover has the selection property with `a` points and the
  fraction `c`.

## References

* N. Alon, D. J. Kleitman, *Piercing convex sets and the Hadwiger–Debrunner (p, q)-problem*,
  Adv. Math. 96 (1992), 103–112.
* N. Alon, G. Kalai, J. Matoušek, R. Meshulam, *Transversal numbers for hypergraphs arising in
  geometry*, Adv. in Appl. Math. 29 (2002), 79–101.
-/

@[expose] public section

open Finset

namespace TopComb.Piercing

variable {X ι : Type*} {𝓕 : Set (Set X)} {m p q : ℕ} {β : ℝ} {U : ι → Set X}

/-- **The fractional version of the (p, q)-theorem.** Let `m ≥ 1`, `P = (m - 1) (p - 1) + 1`, and
let `𝓕` have the fractional Helly property `FH(m, 1 / C(P, m), β)` with `β ≥ 0`. If among any
`p ≥ m` members of a finite family of nonempty sets of `𝓕` some `m` members have a common point,
then for all probability weights on the family there is a point that lies in members of total weight
at least `β`. -/
theorem HasFractionalHelly.exists_forall_le_load [Fintype ι] (hm : 0 < m) (hmp : m ≤ p)
    (hβ : 0 ≤ β)
    (hF : HasFractionalHelly 𝓕 m (1 / (((m - 1) * (p - 1) + 1).choose m : ℝ)) β)
    (hU : ∀ i, U i ∈ 𝓕) (hne : ∀ i, (U i).Nonempty) (h : HasPQProperty p m U) {y : ι → ℝ}
    (hy : y ∈ probVectors ι) : ∃ x, β ≤ load U y x := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hF
  set P := k * (p - 1) + 1 with hPdef
  have hkP : k + 1 ≤ P := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · simp [hPdef, h0]
    · have : k * 1 ≤ k * (p - 1) := Nat.mul_le_mul_left k (by omega)
      omega
  have hC : (0 : ℝ) < P.choose (k + 1) := by exact_mod_cast Nat.choose_pos hkP
  have hι : Nonempty ι := by
    by_contra hι
    rw [not_nonempty_iff] at hι
    simpa using hy.2
  -- the statement up to a summand `|ι|`
  have key : ∀ M : ℕ, P ≤ M → ∃ x, β * M ≤ M * load U y x + Fintype.card ι := by
    intro M hM
    obtain ⟨r, hr⟩ := exists_multiplicities hy.1 M
    have hcard : Fintype.card (Σ i, Fin (r i)) = ∑ i, r i := by simp
    have h1 := (hr univ).1
    rw [hy.2, mul_one, ← hcard] at h1
    have h1' : M ≤ Fintype.card (Σ i, Fin (r i)) := by exact_mod_cast h1
    have h2 := (h.sigma hne r).choose_le (hM.trans h1')
    obtain ⟨x, hx⟩ := hF.exists_mul_card_le_ncard (U := fun e : Σ i, Fin (r i) => U e.1)
      (fun e => hU e.1) (hkP.trans (hM.trans h1')) (by
        rw [one_div, inv_mul_le_iff₀ hC, mul_comm (P.choose (k + 1) : ℝ)]
        exact_mod_cast h2)
    refine ⟨x, ?_⟩
    have h3 : ({e : Σ i, Fin (r i) | x ∈ U e.1}.ncard : ℝ) ≤ M * load U y x + Fintype.card ι := by
      refine le_trans (le_of_eq ?_) (hr {i | x ∈ U i}).2
      rw [← card_filter_sigma r (fun i => x ∈ U i), ← Set.ncard_coe_finset]
      congr 3
      ext
      simp
    exact (mul_le_mul_of_nonneg_left h1 hβ).trans (hx.trans h3)
  -- the load takes only finitely many values
  have hfin : (Set.range (load U y)).Finite :=
    (Set.finite_range fun s : Finset ι => ∑ i ∈ s, y i).subset (by
      rintro _ ⟨x, rfl⟩
      exact ⟨({i | x ∈ U i} : Finset ι), by simp [load]⟩)
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Set.exists_max_image _ id hfin
    ⟨_, (hne (Classical.arbitrary ι)).some, rfl⟩
  refine ⟨x, ?_⟩
  by_contra! hlt
  obtain ⟨M, hM⟩ := exists_nat_gt ((Fintype.card ι : ℝ) / (β - load U y x))
  obtain ⟨z, hz⟩ := key (max M P) (le_max_right _ _)
  have h1 : load U y z ≤ load U y x := hx _ ⟨z, rfl⟩
  have h2 : (M : ℝ) ≤ (max M P : ℕ) := by exact_mod_cast le_max_left M P
  rw [div_lt_iff₀ (sub_pos.2 hlt)] at hM
  have h3 : (0 : ℝ) ≤ (max M P : ℕ) := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left h1 h3, mul_le_mul_of_nonneg_right h2 (sub_pos.2 hlt).le]

/-- **The (p, q)-theorem from a fractional Helly property and a selection lemma.** Let
`p ≥ q ≥ m ≥ 1` and `P = (m - 1) (p - 1) + 1`. Let `𝓕` have the fractional Helly property
`FH(m, 1 / C(P, m), β)` with `β > 0` and the selection property with `a ≥ 1` points and the fraction
`c > 0`. If among any `p` members of a finite family of nonempty sets of `𝓕` some `q` members have a
common point, then at most `(a / β)^a / c` points meet all members. -/
theorem HasFractionalHelly.exists_piercing_of_hasPQProperty [Finite ι] {a : ℕ} {c : ℝ}
    (hF : HasFractionalHelly 𝓕 m (1 / (((m - 1) * (p - 1) + 1).choose m : ℝ)) β) (hβ : 0 < β)
    (hS : HasSelection 𝓕 a c) (ha : 0 < a) (hc : 0 < c) (hm : 0 < m) (hmq : m ≤ q) (hqp : q ≤ p)
    (hU : ∀ i, U i ∈ 𝓕) (hne : ∀ i, (U i).Nonempty) (h : HasPQProperty p q U) :
    ∃ N : Finset X, (#N : ℝ) ≤ (a / β) ^ a / c ∧ ∀ i, ∃ x ∈ N, x ∈ U i := by
  have := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨∅, by simpa using by positivity, fun i => hι.elim i⟩
  have : Nonempty X := ⟨(hne i₀).some⟩
  obtain ⟨w, hw, hw1, hwU⟩ := exists_forall_le_mass fun y hy =>
    hF.exists_forall_le_load hm (hmq.trans hqp) hβ.le hU hne (h.mono hmq) hy
  obtain ⟨N, hN, hNA⟩ := hS.exists_weakNet_mass ha hc hw hw1 hβ
  exact ⟨N, hN, fun i => hNA _ (hU i) (hwU i)⟩

end TopComb.Piercing
