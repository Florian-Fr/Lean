module

public import TopComb.Por.Main
public import TopComb.Por.StretchedConverse

@[expose] public section

/-!
# Pór's theorem: both halves

Pór's Theorem 1.6 of arXiv:1805.07197 (Theorem 9.1 of arXiv:2612.02152, Conjecture 2.3 of
arXiv:1702.05466, conjectured by Bukh–Loh–Nivasch). A sequence `x : Fin N → Fin d → ℝ` is
*generic* if its lift `(1, xᵢ)` is in general position: `∀ p ≤ d + 1, GP p (lift x)`.

* `por_occurs`: every colorful partition occurs as a Tverberg partition in every generic sequence
  of length at least some `M`. A generic sequence of length `N ≥ M` restricts to a generic
  sequence of its first `M` points, to which `occurs_of_generic` applies.
* `por_not_occurs`: every partition that is not colorful fails to occur in some generic sequence
  of every length. It does not occur on the stretched moment curve
  (`colorful_of_occurs_stretchedPts`); the sequences in which it occurs form a closed set
  (`isClosed_occurs`), and generic sequences are dense (`dense_generic`), so some generic sequence
  near the stretched moment curve avoids it too.
-/

noncomputable section

namespace TopComb

/-- General position of a lifted sequence passes to subsequences. -/
theorem GP.comp_injective {p N M : ℕ} {u : Fin N → ℕ → ℝ} (h : GP p u) {e : Fin M → Fin N}
    (he : Function.Injective e) : GP p (u ∘ e) :=
  fun s hs => h (e ∘ s) (he.comp hs)

theorem lift_comp {M N d : ℕ} (x : Fin N → Fin d → ℝ) (e : Fin M → Fin N) :
    lift (x ∘ e) = lift x ∘ e :=
  rfl

/-- A partition that occurs in a subsequence occurs in the sequence. -/
theorem Occurs.of_comp {r n M N d : ℕ} {c : Fin n → Fin r} {x : Fin N → Fin d → ℝ}
    (e : Fin M ↪o Fin N) (h : Occurs c (x ∘ e)) : Occurs c x := by
  obtain ⟨e', y, hy⟩ := h
  exact ⟨e'.trans e, y, hy⟩

/-- **Pór's theorem, first half** (Theorem 1.6 of arXiv:1805.07197; Theorem 9.1 of
arXiv:2612.02152, first sentence): for `r ≥ 2`, every colorful partition of
`{0, …, (r-1)(d+1)}` occurs as a Tverberg partition in every sufficiently long generic sequence of
points of `ℝ^d`. -/
theorem por_occurs {r d : ℕ} (hr : 2 ≤ r) {c : Fin ((r - 1) * (d + 1) + 1) → Fin r}
    (hc : Colorful r d c) :
    ∃ M, ∀ N ≥ M, ∀ x : Fin N → Fin d → ℝ, (∀ p ≤ d + 1, GP p (lift x)) → Occurs c x := by
  obtain ⟨M, hM⟩ := occurs_of_generic hr hc
  refine ⟨M, fun N hN x hx => ?_⟩
  let e : Fin M ↪o Fin N := Fin.castLEOrderEmb hN
  refine Occurs.of_comp e (hM _ fun p hp => ?_)
  rw [lift_comp]
  exact (hx p hp).comp_injective e.injective

/-- **Pór's theorem, second half** (Theorem 1.6 of arXiv:1805.07197; Theorem 9.1 of
arXiv:2612.02152, second sentence): every partition of `{0, …, (r-1)(d+1)}` into `r` classes that
is not colorful fails to occur as a Tverberg partition in arbitrarily long generic sequences of
points of `ℝ^d`; here in generic sequences of every length. -/
theorem por_not_occurs_of_length {r d : ℕ} {c : Fin ((r - 1) * (d + 1) + 1) → Fin r}
    (hc : ¬ Colorful r d c) (N : ℕ) :
    ∃ x : Fin N → Fin d → ℝ, (∀ p ≤ d + 1, GP p (lift x)) ∧ ¬ Occurs c x := by
  have hopen : IsOpen {x : Fin N → Fin d → ℝ | ¬ Occurs c x} :=
    (isClosed_occurs c N d).isOpen_compl
  obtain ⟨x, hx, hgen⟩ := (dense_generic N d).inter_open_nonempty _ hopen
    ⟨stretchedPts d N, fun h => hc (colorful_of_occurs_stretchedPts h)⟩
  exact ⟨x, hgen, hx⟩

/-- **Pór's theorem, second half**, in the printed form: for every partition that is not
colorful there are arbitrarily long generic sequences in which it does not occur. -/
theorem por_not_occurs {r d : ℕ} {c : Fin ((r - 1) * (d + 1) + 1) → Fin r}
    (hc : ¬ Colorful r d c) (M : ℕ) :
    ∃ N ≥ M, ∃ x : Fin N → Fin d → ℝ, (∀ p ≤ d + 1, GP p (lift x)) ∧ ¬ Occurs c x :=
  ⟨M, le_rfl, por_not_occurs_of_length hc M⟩

/-- **Pór's theorem** (Theorem 1.6 of arXiv:1805.07197; Theorem 9.1 of arXiv:2612.02152), both
halves: for `r ≥ 2`, a partition of `{0, …, (r-1)(d+1)}` into `r` classes occurs as a Tverberg
partition in every sufficiently long generic sequence of points of `ℝ^d` if and only if it is
colorful. -/
theorem por_iff {r d : ℕ} (hr : 2 ≤ r) (c : Fin ((r - 1) * (d + 1) + 1) → Fin r) :
    (∃ M, ∀ N ≥ M, ∀ x : Fin N → Fin d → ℝ, (∀ p ≤ d + 1, GP p (lift x)) → Occurs c x) ↔
      Colorful r d c := by
  refine ⟨fun ⟨M, hM⟩ => ?_, por_occurs hr⟩
  by_contra hc
  obtain ⟨x, hx, hnot⟩ := por_not_occurs_of_length hc M
  exact hnot (hM M le_rfl x hx)

end TopComb

end
