module

public import TopComb.ConvexEquipartitions.FairZeroProperty
public import TopComb.ConvexEquipartitions.PrimePowerMaps

@[expose] public section

/-!
# The zero property for prime powers

`zeroProperty_of_isPrimePow`: for `d ≥ 2` and a prime power `n` the property `ZeroProperty d n`
holds. A pair `(g, φ)` of an `n`-tuple of vectors of `ℝ^(d-2)` and an `n`-tuple of numbers is an
`n`-tuple of vectors of `ℝ^(d-1)`; its component in `W_n^{⊕(d-1)}` and the sum of the numbers are
the two maps of `exists_eq_zero_of_family`.

## References

* A. Akopyan, S. Avvakumov, R. Karasev, *Convex fair partitions into an arbitrary number of pieces*,
  Adv. Math. (2026) (arXiv:1804.03057).
* P. V. M. Blagojević, G. M. Ziegler, *Convex equipartitions via equivariant obstruction theory*,
  Israel J. Math. 200 (2014), 49–77.
-/

namespace TopComb.ConvexEquipartitions

/-- **The zero property holds for prime powers**: let `d ≥ 2` and let `n` be a prime power. If `g`
and `φ` are continuous and equivariant on the product of the complex of cells of `F(ℝ^d, n)` and
`[0, 1]`, with values in the `n`-tuples of vectors of `ℝ^(d-2)` and of numbers, and all coordinates
of `φ` are negative at the time `0` and positive at the time `1`, then at some point the `n` vectors
of `g` are equal and `φ` is zero. This is the topological part of the theorem of A. Akopyan,
S. Avvakumov and R. Karasev, *Convex fair partitions into an arbitrary number of pieces*, for a
prime power number of parts. -/
theorem zeroProperty_of_isPrimePow {d n : ℕ} (hd : 2 ≤ d) (hn : IsPrimePow n) :
    ZeroProperty d n := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  intro g φ hg hφ hge hφe h0 h1
  have : NeZero n := ⟨hn.ne_zero⟩
  let G : (Cell (m + 2) n → ℝ) × ℝ → Fin n → Fin (m + 1) → ℝ :=
    fun x i => Fin.snoc (α := fun _ => ℝ) (g x.1 x.2 i) (φ x.1 x.2 i)
  have hG : ContinuousOn G (Realization (cellComplex (m + 2) n) ×ˢ Set.Icc 0 1) := by
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [G, Fin.snoc_last]
      exact continuousOn_pi.1 hφ i
    · simp only [G, Fin.snoc_castSucc]
      exact continuousOn_pi.1 (continuousOn_pi.1 hg i) j
  obtain ⟨q, hq, s, hs, hw, ha⟩ := exists_eq_zero_of_family (c := m + 1) hn (by omega)
    (w := fun x => pr (G x)) (a := fun x => ∑ i, φ x.1 x.2 i)
    (continuous_pr.comp_continuousOn hG)
    (continuousOn_finsetSum _ fun i _ => continuousOn_pi.1 hφ i)
    (fun x => pr_mem_W _)
    (fun σ q hq s hs => by
      rw [← pr_tupAct]
      refine congrArg pr (funext fun i => ?_)
      simp only [G, hge σ q hq s hs, hφe σ q hq s hs, tupAct])
    (fun σ q hq s hs => by
      simp only [hφe σ q hq s hs]
      exact σ.symm.sum_comp fun i => φ q s i)
    (fun q hq => Finset.sum_neg (fun i _ => h0 q hq i) Finset.univ_nonempty)
    (fun q hq => Finset.sum_pos (fun i _ => h1 q hq i) Finset.univ_nonempty)
  have key := pr_eq_zero_iff.1 hw
  refine ⟨q, hq, s, hs, fun i j => funext fun k => ?_, funext fun i => ?_⟩
  · simpa [G] using congrFun (key i j) k.castSucc
  · have h2 : ∀ j, φ q s j = φ q s i := fun j => by
      simpa [G] using congrFun (key j i) (Fin.last _)
    simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at ha
    exact (mul_eq_zero.1 ha).resolve_left (Nat.cast_ne_zero.2 hn.ne_zero)

end TopComb.ConvexEquipartitions
