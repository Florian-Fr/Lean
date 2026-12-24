module

public import TopComb.Cech.NerveMaps.SquaresOfClasses
public import TopComb.CechBorel.DualityBases

@[expose] public section

/-!
# The degrees of classes with a nonzero square

Let `F` be a space with a class `x ∈ Ȟ^q(F; ℤ/2)`, `q ≥ 1`, such that `x² ≠ 0` and
`Ȟⁱ(F; ℤ/2) = 0` for `q < i < 2q`. Then `q` is `1`, `2`, `4` or `8`, provided that for the other
even numbers `q` no map `S^{2q-1} → S^q` has odd Hopf invariant and the `q`-sphere has a model with
finite homotopy groups (`NerveMaps.IsConeSquareZero`, `NerveMaps.SphereModel`):
`NerveMaps.eq_of_ringCup_self_ne_zero`.

The spaces with the cohomology ring of a projective space `Pʰ(q)`, `h ≥ 2`, or of
`P²(q) # −P²(q)` have such a class: `NerveMaps.HasSquare.of_projectiveSpace`,
`NerveMaps.HasSquare.of_projectiveSum`.
-/

noncomputable section

open TopComb.Cech

namespace TopComb.NerveMaps

universe u

variable {F : Type u} [TopologicalSpace F]

/-- **Classes with a nonzero square and no cohomology between.** There is a class
`x ∈ Ȟ^q(F; ℤ/2)` with `x² ≠ 0`, and `Ȟⁱ(F; ℤ/2) = 0` for `q < i < 2q`. -/
def HasSquare (F : Type u) [TopologicalSpace F] (q : ℕ) : Prop :=
  (∃ x : Cech.CohomologyGroup (ZMod 2) F q, ringCup (rfl : q + q = q + q) x x ≠ 0) ∧
    ∀ i, q < i → i < 2 * q → Subsingleton (Cech.CohomologyGroup (ZMod 2) F i)

/-- **The degrees of classes with a nonzero square**, reduced to two properties of spheres. Let
`q ≥ 1`, let `Ȟⁱ(F; ℤ/2) = 0` for `q < i < 2q`, and let `x² ≠ 0` for some `x ∈ Ȟ^q(F; ℤ/2)`. If
`q ∉ {2, 4, 8}` is even, suppose that no map `S^{2q-1} → S^q` has odd Hopf invariant and that the
`q`-sphere has a model with finite homotopy groups. Then `q` is `1`, `2`, `4` or `8`. -/
theorem eq_of_ringCup_self_ne_zero {q : ℕ} (h1 : 1 ≤ q)
    (hcone : Even q → q ≠ 2 → q ≠ 4 → q ≠ 8 → IsConeSquareZero q)
    (hS : Even q → q ≠ 2 → q ≠ 4 → q ≠ 8 → Nonempty (SphereModel q)) (hF : HasSquare F q) :
    q = 1 ∨ q = 2 ∨ q = 4 ∨ q = 8 := by
  obtain ⟨⟨x, hx⟩, hF⟩ := hF
  by_contra h
  simp only [not_or] at h
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 2 := ⟨q - 2, by omega⟩
  refine hx ?_
  rcases Nat.even_or_odd (n + 2) with he | ho
  · obtain ⟨S⟩ := hS he h.2.1 h.2.2.1 h.2.2.2
    exact ringCup_self_eq_zero (by simpa [parity_simps] using he)
      (hcone he h.2.1 h.2.2.1 h.2.2.2) S (fun i h h' => hF i h (by omega)) x
  · exact ringCup_self_eq_zero_of_odd ho (by omega) rfl hF x

/-- A homogeneous basis without elements of degree `i` forces the degree `i` to vanish. -/
theorem subsingleton_of_basis {q : ℕ} {ι : Type} [Fintype ι]
    {x : ι → Cech.CohomologyRing (ZMod 2) F} {d : ι → ℕ}
    (hx : ∀ j, ∃ e, x j = DirectSum.of (Cech.CohomologyGroup (ZMod 2) F) (d j) e)
    (hb : Function.Bijective fun c : ι → ZMod 2 => ∑ j, c j • x j)
    (hd : ∀ j, d j ≤ q ∨ 2 * q ≤ d j) (i : ℕ) (h : q < i) (h' : i < 2 * q) :
    Subsingleton (Cech.CohomologyGroup (ZMod 2) F i) := by
  classical
  refine subsingleton_of_forall_eq 0 fun v => ?_
  have h1 := mem_of_homogeneous_basis (d := d) hb
    (fun i => if q < i ∧ i < 2 * q then ⊥ else ⊤) (fun j => ?_) v
  · rwa [ite_eq_left ⟨h, h'⟩, Submodule.mem_bot] at h1
  · obtain ⟨e, he⟩ := hx j
    refine ⟨e, ?_, he⟩
    rw [ite_eq_right (by have := hd j; omega)]
    trivial

theorem ne_zero_of_basis {ι : Type} [Fintype ι] {x : ι → Cech.CohomologyRing (ZMod 2) F}
    (hb : Function.Bijective fun c : ι → ZMod 2 => ∑ j, c j • x j) (j : ι) : x j ≠ 0 := by
  classical
  intro h
  have h1 := hb.1 (a₁ := (Pi.single j 1 : ι → ZMod 2)) (a₂ := 0) (by
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i = j
    · rw [hi, h, smul_zero]
    · rw [Pi.single_eq_of_ne hi, zero_smul])
  have h2 := congrFun h1 j
  rw [Pi.single_eq_same] at h2
  exact (by decide : (1 : ZMod 2) ≠ 0) h2

/-- The generator of the cohomology ring of a projective space `Pʰ(q)`, `h ≥ 2`, has a nonzero
square. -/
theorem HasSquare.of_projectiveSpace {h q : ℕ} (hh : 2 ≤ h) (hq : 1 ≤ q)
    (hF : IsCohomologyProjectiveSpace (ZMod 2) F h q) : HasSquare F q := by
  obtain ⟨a, ha⟩ := (isTruncatedPolynomial_iff hq).1 hF
  have h1 := ne_zero_of_basis ha ⟨2, by omega⟩
  have h2 : ∀ j : Fin (h + 1), j.1 * q ≤ q ∨ 2 * q ≤ j.1 * q := fun j => by
    rcases Nat.lt_or_ge j.1 2 with h2 | h2
    · exact .inl ((Nat.mul_le_mul_right q (Nat.le_of_lt_succ h2)).trans (one_mul q).le)
    · exact .inr (Nat.mul_le_mul_right q h2)
  refine ⟨⟨a, fun h0 => h1 ?_⟩, subsingleton_of_basis (d := fun j : Fin (h + 1) => j.1 • q)
    (fun j => ⟨_, DirectSum.ofPow _ a j.1⟩) ha h2⟩
  simp only
  rw [pow_two, of_mul_of_eq rfl a a, h0, map_zero]

/-- The generators of the cohomology ring of `P²(q) # −P²(q)` have a nonzero square. -/
theorem HasSquare.of_projectiveSum {q : ℕ} (hF : IsCohomologyProjectiveSum (ZMod 2) F q) :
    HasSquare F q := by
  obtain ⟨u, v, hb, -, -⟩ := hF
  refine ⟨⟨u, fun h0 => ne_zero_of_basis hb 3 ?_⟩,
    subsingleton_of_basis (d := ![0, q, q, q + q]) (fun j => ?_) hb fun j => ?_⟩
  · exact (of_mul_of_eq rfl u u).trans (by rw [h0, map_zero])
  · fin_cases j
    · exact ⟨_, rfl⟩
    · exact ⟨u, rfl⟩
    · exact ⟨v, rfl⟩
    · exact ⟨_, of_mul_of_eq rfl u u⟩
  · fin_cases j
    · exact .inl (Nat.zero_le _)
    · exact .inl le_rfl
    · exact .inl le_rfl
    · exact .inr (two_mul q).le

end TopComb.NerveMaps
