module

public import TopComb.Index.HomOddCycle

/-!
# Stiefel–Whitney classes of `Hom(C_{2r+1}, G)` and colourings

Let `r ≥ 1`, and let `v_0, …, v_{2r}` be the vertices of the cycle `C_{2r+1}` in cyclic order. The
reflection `v_i ↦ v_{2r-i}` flips the edge `{v_0, v_{2r}}` and gives a free action of `ℤ/2` on the
complex `Hom(C_{2r+1}, G)` of every finite graph `G`. Let `w₁` be the first Stiefel–Whitney class of
this action.

* `TopComb.HomComplex.w₁Power_oddCycleReflection_completeGraph`:
  `w₁^n(Hom(C_{2r+1}, K_{n+2})) = 0` for all `n ≥ 0`. This was conjectured by Babson and Kozlov and
  proved by Schultz.
* `TopComb.HomComplex.not_colorable_of_w₁Power_oddCycleReflection_ne_zero`: if
  `w₁^n(Hom(C_{2r+1}, G)) ≠ 0`, then `G` has no colouring with `n + 2` colours.
* `TopComb.HomComplex.not_colorable_of_connGE_oddCycle`: the same if `Hom(C_{2r+1}, G)` is
  `(n - 1)`-connected.

The class `w₁^0` is the unit of `H^0(Hom(C_{2r+1}, G) / ℤ₂; 𝔽₂)`; it is zero if and only if there is
no homomorphism `C_{2r+1} → G`.

The proof uses the inequality of the heights of `Hom(C_{2r+1}, G)` and `Hom(K₂, G)` in
`TopComb.Index.HomOddCycle`.

## References

* C. Schultz, *A short proof of `w₁ⁿ(Hom(C_{2r+1}, K_{n+2})) = 0` for all `n` and a graph colouring
  theorem by Babson and Kozlov*, arXiv:math/0507346.
* E. Babson, D. N. Kozlov, *Proof of the Lovász conjecture*, Ann. of Math. 165 (2007), 965–1007.
-/

@[expose] public section

noncomputable section

namespace TopComb.HomComplex

/-- The reflection `v_i ↦ v_{2r-i}` of the cycle `C_{2r+1}` with the vertices `v_0, …, v_{2r}`. -/
def oddCycleReflection (r : ℕ) : RelInvolution (SimpleGraph.cycleGraph (2 * r + 1)).Adj where
  toFun := Fin.rev
  map_rel' {a b} h := by
    have key (a b : Fin (2 * r + 1)) : Fin.rev a - Fin.rev b = b - a := by
      have h (c : Fin (2 * r + 1)) : Fin.rev c = Fin.last (2 * r) - c :=
        Fin.ext (by rw [Fin.val_rev, Fin.last_sub]; simp)
      rw [h, h, sub_sub_sub_cancel_left]
    rw [SimpleGraph.cycleGraph_adj'] at h ⊢
    rw [key, key]
    exact h.symm
  involutive := Fin.rev_rev

/-- The reflection takes `v_i` to `v_{2r-i}`. -/
@[simp] theorem val_oddCycleReflection (r : ℕ) (i : Fin (2 * r + 1)) :
    (oddCycleReflection r i : ℕ) = 2 * r - i := by
  change (Fin.rev i : ℕ) = 2 * r - i
  rw [Fin.val_rev]
  omega

variable (r : ℕ) [NeZero r]

/-- The reflection flips the edge `{v_0, v_{2r}}`. -/
instance : (oddCycleReflection r).FlipsEdge :=
  ⟨0, oddCycle_adj_iff.2 (.inr (.inr (.inl ⟨rfl, by simp⟩)))⟩

omit [NeZero r] in
/-- The reflection fixes the vertex `v_r`. -/
theorem oddCycleReflection_mid : oddCycleReflection r ⟨r, by omega⟩ = ⟨r, by omega⟩ :=
  Fin.ext (by rw [val_oddCycleReflection]; dsimp only; omega)

/-- **`w₁^n(Hom(C_{2r+1}, K_{n+2})) = 0`** for all `r ≥ 1` and `n ≥ 0`, for the action of `ℤ/2` that
is given by the reflection of the cycle (Theorem 1.3 of C. Schultz, arXiv:math/0507346; a conjecture
of Babson and Kozlov). For `n = 0` this says that the complex is empty. -/
theorem w₁Power_oddCycleReflection_completeGraph (n : ℕ) :
    Z2.w₁Power (HomInv (oddCycleReflection r) (SimpleGraph.completeGraph (Fin (n + 2))).Adj) n =
      0 := by
  by_contra hc
  have h1 := (Z2.w₁Power_ne_zero_iff.mp hc).le_ht
  have h2 := (add_le_add_left h1 1).trans (ht_completeGraph_add_one_le_of_fixed
    (oddCycleReflection r) SimpleGraph.connected_cycleGraph_add_one (oddCycleReflection_mid r) n)
  have h3 : n + 1 ≤ n := by exact_mod_cast h2
  omega

variable {W : Type} [Fintype W] {G : SimpleGraph W}

/-- **A graph colouring theorem** (Theorem 1.4 of C. Schultz, arXiv:math/0507346; announced by Babson
and Kozlov): if `w₁^n(Hom(C_{2r+1}, G)) ≠ 0` for some `r ≥ 1`, then the finite graph `G` has no
colouring with `n + 2` colours. -/
theorem not_colorable_of_w₁Power_oddCycleReflection_ne_zero {n : ℕ}
    (h : Z2.w₁Power (HomInv (oddCycleReflection r) G.Adj) n ≠ 0) : ¬G.Colorable (n + 2) := by
  rintro ⟨c⟩
  have h1 := (Z2.w₁Power_ne_zero_iff.mp h).le_ht.trans
    (HomInv.ht_le_of_relHom (γ := oddCycleReflection r) c)
  exact (Z2.w₁Power_eq_zero_iff.mp (w₁Power_oddCycleReflection_completeGraph r n)).not_ge h1

/-- **The theorem of Babson and Kozlov** (Theorem 1.1 of arXiv:math/0507346; the conjecture of
Lovász): if `Hom(C_{2r+1}, G)` is `(n - 1)`-connected for some `r ≥ 1`, then the finite graph `G` has
no colouring with `n + 2` colours. Every nonempty space is `(-1)`-connected. -/
theorem not_colorable_of_connGE_oddCycle {n : ℕ}
    (h : ConnGE (HomSp (SimpleGraph.cycleGraph (2 * r + 1)).Adj G.Adj) ((n : ℤ) - 1)) :
    ¬G.Colorable (n + 2) :=
  not_colorable_of_w₁Power_oddCycleReflection_ne_zero r <| Z2.w₁Power_ne_zero_iff.mpr <|
    ConnGE.heightGE (X := HomInv (oddCycleReflection r) G.Adj) h

end TopComb.HomComplex
