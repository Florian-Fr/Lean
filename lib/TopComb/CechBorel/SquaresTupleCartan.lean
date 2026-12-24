module

public import TopComb.CechBorel.SquaresTuple

@[expose] public section

/-!
# The Cartan formula in equivariant tuple cohomology

For classes `x ∈ Hᵖ_G(K, L₁; ℤ₂)` and `y ∈ H^q_G(K, L₂; ℤ₂)`,
`Sqᵏ(x ∪ y) = ∑ᵢ Sqⁱ x ∪ Sqᵏ⁻ⁱ y` in the cohomology of `(K, L₃)`, `L₃ ⊆ L₁ ∪ L₂`
(`CechBorel.tupleSq_cup`). It follows from the Cartan formula for cochains,
`Steenrod.cobd_cartanHtpy`; the terms `(a ∪ₛ a) ∪ (c ∪ₜ c)` with `s > p` or `t > q` vanish.
-/

noncomputable section

open CategoryTheory Finset TopComb.Smith Simplicial Opposite

namespace TopComb.CechBorel

universe u

/-- The change of index `s = p - i`, `t = q - (k - i)` in the Cartan formula. -/
theorem sum_antidiagonal_eq_sum_fin {M : Type*} [AddCommMonoid M] {p q k : ℕ} (hk : k ≤ p + q)
    (F : ℕ × ℕ → M) (hF : ∀ s : ℕ × ℕ, p < s.1 ∨ q < s.2 → F s = 0) :
    ∑ s ∈ antidiagonal (p + q - k), F s = ∑ i : Fin (k + 1),
      if (i : ℕ) ≤ p ∧ k - i ≤ q then F (p - i, q - (k - i)) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i ≤ p ∧ k - i ≤ q then F (p - i, q - (k - i)) else 0),
    ← sum_filter, ← sum_filter_of_ne (p := fun s : ℕ × ℕ => s.1 ≤ p ∧ s.2 ≤ q) fun s _ h =>
      by_contra fun h' => h (hF s (by omega))]
  refine sum_nbij' (fun s => p - s.1) (fun i => (p - i, q - (k - i))) (fun s hs => ?_)
    (fun i hi => ?_) (fun s hs => ?_) (fun i hi => ?_) fun s hs => ?_
  · rw [mem_filter, mem_antidiagonal] at hs
    rw [mem_filter, mem_range]
    omega
  · rw [mem_filter, mem_range] at hi
    rw [mem_filter, mem_antidiagonal]
    dsimp only
    omega
  · rw [mem_filter, mem_antidiagonal] at hs
    exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
  · rw [mem_filter, mem_range] at hi
    dsimp only
    omega
  · rw [mem_filter, mem_antidiagonal] at hs
    exact congrArg F (Prod.ext (by dsimp only; omega) (by dsimp only; omega))

variable {W : Type u} {G : Type} [Group G] [MulAction G W]
  {K L₁ L₂ L₃ : PreAbstractSimplicialComplex W}

theorem famSelf_degree {n i j : ℕ} {a : invariantCocycles G K L₁} (ha : ∀ m ≠ n, a.1 m = 0)
    (h : i + j = n) : ∀ m ≠ i + n, (famSelf j a).1 m = 0 := fun m hm =>
  Steenrod.cupWith_ndiag_degree ha ha (by omega)

/-- The right side of the Cartan formula for cochains is the sum of the products. -/
theorem sum_famCup_val (hL : CupSpans L₁ L₂ L₃) (N : ℕ) (a : invariantCocycles G K L₁)
    (c : invariantCocycles G K L₂) :
    (∑ s ∈ antidiagonal N, famCup hL (famSelf s.1 a) (famSelf s.2 c)).1 =
      ∑ s ∈ antidiagonal N, Steenrod.cup 0 (Steenrod.cupWith Steenrod.ndiag s.1 a.1 a.1)
        (Steenrod.cupWith Steenrod.ndiag s.2 c.1 c.1) :=
  map_sum (invariantCocycles G K L₃).subtype _ _

/-- **The Cartan formula**, on the classes of the cochains. -/
theorem famClass_famSelf_famCup (hL : CupSpans L₁ L₂ L₃) (m N : ℕ) (a : invariantCocycles G K L₁)
    (c : invariantCocycles G K L₂) : famClass.{u} m (famSelf N (famCup hL a c)) =
      ∑ s ∈ antidiagonal N, famClass m (famCup hL (famSelf s.1 a) (famSelf s.2 c)) := by
  rw [← map_sum]
  refine famClass_eq_of_add (cartanHtpy_mem Steenrod.ndiag N hL a.2.1 c.2.1) ?_
  rw [sum_famCup_val, Steenrod.cobd_cartanHtpy Steenrod.isHigherDiagonals_ndiag N a.1 c.1 a.2.2
    c.2.2]
  rfl

/-- **The Cartan formula** `Sqᵏ(x ∪ y) = ∑ᵢ Sqⁱ x ∪ Sqᵏ⁻ⁱ y`. -/
theorem tupleSq_cup (hL : CupSpans L₁ L₂ L₃) {p q n k m : ℕ} (hn : p + q = n) (hm : k + n = m)
    (x : tupleCohomology K L₁ (twoCoeff.{u} G) p) (y : tupleCohomology K L₂ (twoCoeff.{u} G) q) :
    (tupleSq K L₃ k n m hm).hom (tupleCohomologyCup (scalarPairing (twoCoeff.{u} G)) hL hn x y) =
      ∑ i : Fin (k + 1), tupleCohomologyCup (scalarPairing (twoCoeff.{u} G)) hL
        (show (i + p) + ((k - i) + q) = m by omega)
          ((tupleSq K L₁ i p (i + p) rfl).hom x)
          ((tupleSq K L₂ (k - i) q (k - i + q) rfl).hom y) := by
  subst hn
  obtain ⟨a, ha, rfl⟩ := exists_famClass x
  obtain ⟨c, hc, rfl⟩ := exists_famClass y
  rw [← famClass_cup hL rfl a c ha]
  have hzero : ∀ i : Fin (k + 1), ¬ ((i : ℕ) ≤ p ∧ k - i ≤ q) →
      tupleCohomologyCup (scalarPairing (twoCoeff.{u} G)) hL
        (show (i + p) + ((k - i) + q) = m by omega)
          ((tupleSq K L₁ i p (i + p) rfl).hom (famClass p a))
          ((tupleSq K L₂ (k - i) q (k - i + q) rfl).hom (famClass q c)) = 0 := fun i hi => by
    by_cases h : (i : ℕ) ≤ p
    · rw [tupleSq_eq_zero (K := K) (L := L₂) (G := G) (i := k - i) (n := q) rfl (by omega)]
      exact map_zero _
    · rw [tupleSq_eq_zero (K := K) (L := L₁) (G := G) (i := i) (n := p) rfl (by omega),
        ModuleCat.hom_zero, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
  by_cases hk : k ≤ p + q
  · rw [tupleSq_famClass hm hk fun j hj => Steenrod.cup_zero_degree ha hc hj.symm,
      famClass_famSelf_famCup, sum_antidiagonal_eq_sum_fin hk _ fun s hs => ?_]
    · refine sum_congr rfl fun i _ => ?_
      split_ifs with hi
      · rw [tupleSq_famClass rfl hi.1 ha, tupleSq_famClass rfl hi.2 hc]
        exact famClass_cup hL _ _ _ (famSelf_degree ha (Nat.add_sub_of_le hi.1))
      · exact (hzero i hi).symm
    · refine famClass_eq_zero (congrFun (g := (0 : Steenrod.Cochains (tupleSet K))) ?_ m)
      change Steenrod.cup 0 (Steenrod.cupWith Steenrod.ndiag s.1 a.1 a.1)
        (Steenrod.cupWith Steenrod.ndiag s.2 c.1 c.1) = 0
      rcases hs with hs | hs
      · rw [Steenrod.cupWith_ndiag_eq_zero ha ha (Or.inl hs), Steenrod.cup_zero_left]
      · rw [Steenrod.cupWith_ndiag_eq_zero hc hc (Or.inl hs), Steenrod.cup_zero_right]
  · rw [tupleSq_eq_zero hm (not_le.1 hk), ModuleCat.hom_zero, LinearMap.zero_apply]
    exact (sum_eq_zero fun i _ => hzero i (by omega)).symm

end TopComb.CechBorel
