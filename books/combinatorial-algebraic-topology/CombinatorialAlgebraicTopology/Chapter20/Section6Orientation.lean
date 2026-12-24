module

public import TopComb.Hom.CellOrientation
public import TopComb.Hom.CellularCohomology

/-!
# Chapter 20, Section 6: the cellular cochain complex of `Hom(T, G)` with integer coefficients

D. N. Kozlov, *Combinatorial Algebraic Topology*, Subsection 20.6.1, p. 369.

Graphs `T` and `G` are relations on finite linearly ordered sets `V` and `W`, so loops are allowed.
A cell `η` of `Hom(T, G)` is a family of nonempty subsets `η v` of `W`; it is the product of the
simplices with vertex sets `η v`. The standard orientation orders the vertices of each simplex as in
`W` and the factors as in `V`. The element `cellChain ℤ K n η` is the oriented cell in the cellular
chain complex, `incidence θ η` is the coefficient of `θ` in the boundary of `η`.
-/

@[expose] public section

open Finset CategoryTheory TauCeti
open TopComb TopComb.HomComplex TopComb.ProductComplex

namespace CombinatorialAlgebraicTopology

variable {V W : Type} [Fintype V] [LinearOrder V] [LinearOrder W]

/-- **Display (20.15)** (p. 369). Let `η` be obtained from the cell `η'` by deleting `w` from
`η' v`, so that `η'` is obtained from `η` by adding `w`. Then `[η : η'] = (-1)^(k + d - 1)`, where
`k` is the position of `w` in `η' v` and `d` is the dimension of the product of the simplices
`η u` with `u < v`. -/
theorem display_20_15 {η' : V → NonemptyFinset W} {v : V} {w : W} (h : 1 < #(η' v).1)
    (hw : w ∈ (η' v).1) {k d : ℕ} (hk : k = #{x ∈ (η' v).1 | x ≤ w})
    (hd : d = ∑ u with u < v, (#(η' u).1 - 1)) :
    incidence (del η' v w) η' = (-1) ^ (k + d - 1) := by
  have h₁ : {x ∈ (η' v).1 | x ≤ w} = insert w {x ∈ (η' v).1 | x < w} := by
    ext x
    simp only [mem_filter, mem_insert, le_iff_eq_or_lt]
    constructor
    · rintro ⟨hx, rfl | hx'⟩
      exacts [Or.inl rfl, Or.inr ⟨hx, hx'⟩]
    · rintro (rfl | ⟨hx, hx'⟩)
      exacts [⟨hw, Or.inl rfl⟩, ⟨hx, Or.inr hx'⟩]
  rw [h₁, card_insert_of_notMem (by simp)] at hk
  rw [incidence_del h hw, facetSign, facetExponent, hk, hd]
  congr 1
  omega

omit [LinearOrder W] in
/-- The dimension `d` in display (20.15) (p. 369): if `v` has position `t` in `V`, then
`d = 1 - t + ∑ |η u|`, the sum over `u < v`. -/
theorem display_20_15_dim (η : V → NonemptyFinset W) (v : V) {t : ℕ} (ht : t = #{u : V | u ≤ v}) :
    ((∑ u with u < v, (#(η u).1 - 1) : ℕ) : ℤ) = 1 - t + ∑ u with u < v, (#(η u).1 : ℤ) := by
  have h₁ : univ.filter (fun u : V => u ≤ v) = insert v (univ.filter fun u : V => u < v) := by
    ext x
    simp [le_iff_eq_or_lt]
  have h₂ : ∀ u, ((#(η u).1 - 1 : ℕ) : ℤ) = #(η u).1 - 1 := fun u => by
    have := (η u).2.card_pos
    omega
  rw [h₁, card_insert_of_notMem (by simp)] at ht
  push_cast [ht]
  simp only [h₂, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
  ring

/-- **The incidence numbers** (p. 369): the coefficient of `θ` in the boundary of the oriented cell
`η` is not `0` if and only if `θ` is a face of `η` of codimension `1`. -/
theorem incidence_ne_zero {θ η : V → NonemptyFinset W} :
    incidence θ η ≠ 0 ↔ θ ≤ η ∧ dim θ + 1 = dim η := incidence_ne_zero_iff

/-- **The cochain complex `C^*(Hom(T, G))`** (p. 369): the value of the coboundary of `x` on a cell
`η` of dimension `n + 1` is the sum of `[θ : η] x(θ)` over the cells `θ` of dimension `n`. -/
theorem cochains_coboundary {T : V → V → Prop} {G : W → W → Prop} {n : ℕ}
    [Fintype ((homCells T G).Cell n)] (x : (homCells T G).Cell n → ℤ)
    (η : (homCells T G).Cell (n + 1)) :
    ((HomSp.cochains T G (ModuleCat.of ℤ ℤ)).d n (n + 1) x : (homCells T G).Cell (n + 1) → ℤ) η =
      ∑ θ : (homCells T G).Cell n, incidence θ.1 η.1 * x θ :=
  (congrFun (cellCochainComplex_d_apply (M := ModuleCat.of ℤ ℤ) x) η).trans
    (cellCoboundary_apply_eq_sum_incidence (M := ModuleCat.of ℤ ℤ) x η)

omit [LinearOrder V] in
/-- **Permutation of the vertices** (p. 369). A permutation `σ` of the vertices that maps the
simplices `η u` with `u ≠ v` identically and `η v` onto itself changes the orientation of the cell
`η` by the sign of the permutation of `η v`: the induced map of oriented chains multiplies the cell
by `sgn σ`. -/
theorem orientation_permutation {K : ProductComplex V W} {n : ℕ} (σ : Equiv.Perm W)
    {η : V → NonemptyFinset W} {v : V} (hσ : ∀ x, σ x ∈ (η v).1 ↔ x ∈ (η v).1)
    (hσ' : ∀ u ≠ v, ∀ x ∈ (η u).1, σ x = x) (hη : η ∈ K) (hd : dim η = n) :
    mapChainLin ℤ K K σ n (cellChain ℤ K n η) =
      (Equiv.Perm.sign (σ.subtypePerm hσ) : ℤ) • cellChain ℤ K n η := by
  have h : ∀ u x, σ x ∈ (η u).1 ↔ x ∈ (η u).1 := fun u x => by
    rcases eq_or_ne u v with rfl | hu
    · exact hσ x
    · refine ⟨fun hx => ?_, fun hx => (hσ' u hu x hx).symm ▸ hx⟩
      rwa [σ.injective (hσ' u hu _ hx)] at hx
  have hcell : mapCell V σ η = η := funext fun u => Subtype.ext <| by
    rw [mapCell_apply, NonemptyFinset.coe_image]
    refine eq_of_subset_of_card_le (image_subset_iff.2 fun x hx => (h u x).2 hx) ?_
    rw [card_image_of_injective _ σ.injective]
  rw [mapChainLin_cellChain hη hd, hcell, mapSign_perm σ η h, prod_eq_single v]
  · intro u _ hu
    rw [show σ.subtypePerm (h u) = 1 from Equiv.ext fun x => Subtype.ext (hσ' u hu x.1 x.2),
      Equiv.Perm.sign_one, Units.val_one]
  · exact fun h' => absurd (mem_univ v) h'

omit [LinearOrder W] in
/-- **Exchange of two adjacent factors** (p. 369): if `v'` follows `v` in the order of `V`, the
exchange of the factors `η v` and `η v'` sends the oriented cell `η` to `(-1)^(a * b)` times the
oriented cell with the two factors exchanged, where `a` and `b` are the dimensions of `η v` and
`η v'`. -/
theorem orientation_swap {K L : ProductComplex V W} {n : ℕ} {v v' : V} (hv : v ⋖ v')
    {η : V → NonemptyFinset W} (hη : η ∈ K) (hd : dim η = n) :
    comapChainLin ℤ K L (Equiv.swap v v') n (cellChain ℤ K n η) =
      ((-1) ^ ((#(η v).1 - 1) * (#(η v').1 - 1)) : ℤ) •
        cellChain ℤ L n (η ∘ Equiv.swap v v') := by
  rw [comapChainLin_cellChain hη hd, comapSign_swap hv]
  rfl

/-- **The cohomology of `C^*(Hom(T, G))`** (p. 369) is the singular cohomology of the space
`Hom(T, G)` with integer coefficients. -/
theorem cohomology_cochains [Fintype W] (T : V → V → Prop) (G : W → W → Prop) (n : ℕ) :
    Nonempty (Postnikov.H (HomSp T G) (ModuleCat.of ℤ ℤ) n ≅
      (HomSp.cochains T G (ModuleCat.of ℤ ℤ)).homology n) :=
  ⟨HomSp.cohomologyIso T G (ModuleCat.of ℤ ℤ) n⟩

end CombinatorialAlgebraicTopology
