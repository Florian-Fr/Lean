module

public import TopComb.PosetProducts.SegreProduct
public import TopComb.CohenMacaulay.Purity

/-!
# Rees products of posets

Let `P` and `Q` be posets with functions `r : P → ℕ` and `s : Q → ℕ`. The *Rees product* is the set
of the pairs `(p, q)` with `s q ≤ r p`, where `(p, q) ≤ (p', q')` if `p ≤ p'`, `q ≤ q'` and
`r p' - r p ≥ s q' - s q`. The order can be smaller than that of `P × Q`.

* `TopComb.PosetProducts.ReesProduct r s`: the Rees product.
* `TopComb.PosetProducts.reesIso`: the Rees product is the Segre product of `P` with the poset of
  the elements of rank at most `n` in the product of `Q` with a chain of `n + 1` elements, if
  `r p ≤ n` for all `p`.
* `TopComb.PosetProducts.isCohenMacaulay_orderComplex_reesProduct`,
  `TopComb.PosetProducts.isHomotopyCohenMacaulay_orderComplex_reesProduct` (Björner, Welker): let
  `P` and `Q` be finite pure Cohen–Macaulay posets with the rank functions `r` and `s`. If `Q` is
  acyclic, or contractible in the homotopy version, the Rees product is Cohen–Macaulay.

## References

* A. Björner, V. Welker, *Segre and Rees products of posets, with ring-theoretic applications*,
  J. Pure Appl. Algebra 198 (2005), 43–55, arXiv:math/0312516, Corollary 2.
-/

@[expose] public section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti TopComb.Nerve
  TauCeti.AbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex TauCeti.SetLike
  TopologicalSpace

universe u w

namespace TopComb.PosetProducts

/-- The **Rees product** of two posets `P` and `Q` with functions `r : P → ℕ` and `s : Q → ℕ`: the
pairs `(p, q)` with `s q ≤ r p`. -/
def ReesProduct {P Q : Type*} (r : P → ℕ) (s : Q → ℕ) : Type _ := {x : P × Q // s x.2 ≤ r x.1}

section Order

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q] {r : P → ℕ} {s : Q → ℕ}

/-- The order of the Rees product: `(p, q) ≤ (p', q')` if `p ≤ p'`, `q ≤ q'` and
`r p' - r p ≥ s q' - s q`. -/
instance : PartialOrder (ReesProduct r s) where
  le x y := x.1.1 ≤ y.1.1 ∧ x.1.2 ≤ y.1.2 ∧ r x.1.1 + s y.1.2 ≤ r y.1.1 + s x.1.2
  le_refl _ := ⟨le_rfl, le_rfl, le_rfl⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, by
    have h₁ := h.2.2
    have h₂ := h'.2.2
    omega⟩
  le_antisymm _ _ h h' := Subtype.ext (Prod.ext (h.1.antisymm h'.1) (h.2.1.antisymm h'.2.1))

theorem reesProduct_le_iff {x y : ReesProduct r s} : x ≤ y ↔
    x.1.1 ≤ y.1.1 ∧ x.1.2 ≤ y.1.2 ∧ r x.1.1 + s y.1.2 ≤ r y.1.1 + s x.1.2 :=
  Iff.rfl

instance [Finite P] [Finite Q] : Finite (ReesProduct r s) :=
  inferInstanceAs (Finite {x : P × Q // s x.2 ≤ r x.1})

instance [DecidableEq P] [DecidableEq Q] : DecidableEq (ReesProduct r s) :=
  inferInstanceAs (DecidableEq {x : P × Q // s x.2 ≤ r x.1})

/-- The rank of an element of the product of `Q` and a chain. -/
def chainRank (s : Q → ℕ) (n : ℕ) (x : Q × ULift.{w} (Fin (n + 1))) : ℕ := s x.1 + x.2.down.1

theorem strictMono_chainRank (hs : StrictMono s) (n : ℕ) :
    StrictMono (chainRank.{w, _} s n) := by
  intro x y h
  have hle : x ≤ y := h.le
  have h₁ : s x.1 ≤ s y.1 := hs.monotone hle.1
  have h₂ : x.2.down.1 ≤ y.2.down.1 := hle.2
  refine lt_of_le_of_ne (Nat.add_le_add h₁ h₂) fun he => ?_
  have he' : s x.1 + x.2.down.1 = s y.1 + y.2.down.1 := he
  have h₃ : s x.1 = s y.1 := by omega
  have h₄ : x.2.down.1 = y.2.down.1 := by omega
  refine h.ne (Prod.ext ?_ (ULift.ext (Fin.ext h₄)))
  by_contra hne
  exact (hs (lt_of_le_of_ne hle.1 hne)).ne h₃

/-- **Rees products as Segre products.** If `r p ≤ n` for all `p`, the Rees product of `P` and `Q`
is the Segre product of `P` with the set of the elements of rank at most `n` in the product of `Q`
with a chain of `n + 1` elements. The isomorphism maps `(p, q)` to `(p, (q, r p - s q))`. -/
def reesIso (r : P → ℕ) (s : Q → ℕ) (n : ℕ) (hr : ∀ p, r p ≤ n) :
    ReesProduct r s ≃o segreProduct r
      (fun x : (chainRank.{w, _} s n) ⁻¹' Set.Iic n => chainRank s n x.1) where
  toFun x := ⟨(x.1.1, ⟨(x.1.2, ⟨⟨r x.1.1 - s x.1.2, by
      have := hr x.1.1
      omega⟩⟩), by
      have := hr x.1.1
      have h := x.2
      change s x.1.2 + (r x.1.1 - s x.1.2) ≤ n
      omega⟩), by
      have h := x.2
      change r x.1.1 = s x.1.2 + (r x.1.1 - s x.1.2)
      omega⟩
  invFun y := ⟨(y.1.1, y.1.2.1.1), by
    have h : r y.1.1 = s y.1.2.1.1 + y.1.2.1.2.down.1 := y.2
    change s y.1.2.1.1 ≤ r y.1.1
    omega⟩
  left_inv _ := rfl
  right_inv y := by
    have h : r y.1.1 = s y.1.2.1.1 + y.1.2.1.2.down.1 := y.2
    refine Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext rfl (ULift.ext (Fin.ext ?_)))))
    change r y.1.1 - s y.1.2.1.1 = y.1.2.1.2.down.1
    omega
  map_rel_iff' {x y} := by
    have h₁ : s x.1.2 ≤ r x.1.1 := x.2
    have h₂ : s y.1.2 ≤ r y.1.1 := y.2
    change x.1.1 ≤ y.1.1 ∧ x.1.2 ≤ y.1.2 ∧ r x.1.1 - s x.1.2 ≤ r y.1.1 - s y.1.2 ↔
      x.1.1 ≤ y.1.1 ∧ x.1.2 ≤ y.1.2 ∧ r x.1.1 + s y.1.2 ≤ r y.1.1 + s x.1.2
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    omega

/-- A finite pure poset with rank function `s` and rank `e` has, multiplied by a chain of `n + 1`
elements, a chain with `e + n + 1` elements. -/
theorem exists_chain_prod_chain [Nonempty Q] {e : ℕ}
    (hQ : IsPure (orderComplex Q).toPreAbstractSimplicialComplex e) (hs : StrictMono s)
    (hse : ∀ q, s q ≤ e) (n : ℕ) :
    ∃ τ ∈ (orderComplex (Q × ULift.{w} (Fin (n + 1)))).toPreAbstractSimplicialComplex,
      e + n + 1 ≤ τ.card := by
  classical
  obtain ⟨q₀⟩ := ‹Nonempty Q›
  obtain ⟨C, hC, -, hCs⟩ := (injOn_and_exists_image_eq_range hQ hs hse).2 {q₀}
    ((orderComplex Q).singleton_mem q₀)
  have hC' := (mem_orderComplex_iff'.1 hC).2
  obtain ⟨m, hm, hme⟩ : ∃ m ∈ C, s m = e := by
    rw [← Finset.mem_image, hCs]
    exact Finset.self_mem_range_succ e
  have hle (c : Q) (hc : c ∈ C) : c ≤ m := by
    rcases hC' c hc m hm with h | h
    · exact h
    · refine le_of_eq ?_
      by_contra hne
      have := hs (lt_of_le_of_ne h (Ne.symm hne))
      have := hse c
      omega
  let D : Finset (Q × ULift.{w} (Fin (n + 1))) := C.image (fun c => (c, ⟨0⟩)) ∪
    Finset.univ.image fun i : Fin (n + 1) => (m, ⟨i⟩)
  refine ⟨D, mem_orderComplex_iff'.2 ⟨⟨(m, ⟨0⟩), Finset.mem_union_left _
    (Finset.mem_image.2 ⟨m, hm, rfl⟩)⟩, ?_⟩, ?_⟩
  · intro x hx y hy
    rcases Finset.mem_union.1 hx with hx | hx <;> rcases Finset.mem_union.1 hy with hy | hy
    all_goals
      obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨y, hy', rfl⟩ := Finset.mem_image.1 hy
    · exact (hC' x hx' y hy').imp (fun h => ⟨h, le_rfl⟩) fun h => ⟨h, le_rfl⟩
    · exact .inl ⟨hle x hx', Fin.zero_le y⟩
    · exact .inr ⟨hle y hy', Fin.zero_le x⟩
    · exact (le_total x y).imp (fun h => ⟨le_rfl, h⟩) fun h => ⟨le_rfl, h⟩
  · have hsub : Finset.range (e + n + 1) ⊆ D.image (chainRank s n) := by
      intro k hk
      rw [Finset.mem_range] at hk
      rcases le_or_gt k e with hke | hke
      · have hk' : k ∈ C.image s := hCs ▸ Finset.mem_range_succ_iff.2 hke
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hk'
        exact Finset.mem_image.2 ⟨(c, ⟨0⟩), Finset.mem_union_left _
          (Finset.mem_image.2 ⟨c, hc, rfl⟩), rfl⟩
      · refine Finset.mem_image.2 ⟨(m, ⟨⟨k - e, by omega⟩⟩), Finset.mem_union_right _
          (Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩), ?_⟩
        change s m + (k - e) = k
        omega
    calc e + n + 1 = (Finset.range (e + n + 1)).card := (Finset.card_range _).symm
      _ ≤ (D.image (chainRank s n)).card := Finset.card_le_card hsub
      _ ≤ D.card := Finset.card_image_le

end Order

/-! ### Chains -/

section Chain

/-- A finite poset in which every two elements are comparable is Cohen–Macaulay over `R`. -/
theorem isCohenMacaulay_orderComplex_of_total {R : Type w} [CommRing R] {X : Type u}
    [PartialOrder X] [Finite X] [DecidableEq X] (h : ∀ x y : X, x ≤ y ∨ y ≤ x) :
    IsCohenMacaulay R (orderComplex X).toPreAbstractSimplicialComplex := by
  have key (S : Set X) : IsAcyclicBelowDim R (orderComplex S).toPreAbstractSimplicialComplex := by
    rcases isEmpty_or_nonempty S with hS | hS
    · exact fun τ hτ => hS.elim (mem_orderComplex_iff.1 hτ).1.choose
    obtain ⟨b, -, hb⟩ := Set.finite_univ.exists_minimal (Set.univ_nonempty (α := S))
    let _ : OrderBot S :=
      { bot := b
        bot_le := fun x => (h b.1 x.1).elim id fun h' => hb trivial h' }
    exact fun τ _ => isAcyclicBelow_orderComplex_of_orderBot S τ.card
  refine isCohenMacaulay_orderComplex_of_intervals ?_ (fun x => key (Set.Iio x))
    (fun x => key (Set.Ioi x)) fun x y _ => key (Set.Ioo x y)
  exact (isAcyclicBelowDim_orderComplex_congr OrderIso.Set.univ).1 (key Set.univ)

end Chain

/-! ### Cohen–Macaulay Rees products -/

section CohenMacaulay

/-- **The theorem of Björner and Welker on Rees products.** Let `P` and `Q` be finite posets that
are Cohen–Macaulay over `R`. Suppose that `P` is pure of dimension `n` with the rank function `r`,
that `Q` is pure of dimension `e` with the rank function `s`, and that the order complex of `Q` is
acyclic over `R`. Then the Rees product of `P` and `Q` is Cohen–Macaulay over `R`. -/
theorem isCohenMacaulay_orderComplex_reesProduct
    {P Q : Type u} [PartialOrder P] [PartialOrder Q] [Finite P] [Finite Q]
    [DecidableEq P] [DecidableEq Q] {r : P → ℕ} {s : Q → ℕ} {n e : ℕ}
    {R : Type w} [CommRing R]
    (hP : IsCohenMacaulay R (orderComplex P).toPreAbstractSimplicialComplex)
    (hQ : IsCohenMacaulay R (orderComplex Q).toPreAbstractSimplicialComplex)
    (hQ₀ : ∀ n, IsAcyclicBelow R (orderComplex Q).toPreAbstractSimplicialComplex n)
    (hn : IsPure (orderComplex P).toPreAbstractSimplicialComplex n) (hr : StrictMono r)
    (hrn : ∀ p, r p ≤ n) (he : IsPure (orderComplex Q).toPreAbstractSimplicialComplex e)
    (hs : StrictMono s) (hse : ∀ q, s q ≤ e) :
    IsCohenMacaulay R (orderComplex (ReesProduct r s)).toPreAbstractSimplicialComplex := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact isCohenMacaulay_of_subsingleton
  have := Fintype.ofFinite Q
  rw [isCohenMacaulay_orderComplex_congr (reesIso.{u, _, _} r s n hrn)]
  have hprod : IsCohenMacaulay R
      (orderComplex (Q × ULift.{u} (Fin (n + 1)))).toPreAbstractSimplicialComplex :=
    isCohenMacaulay_orderComplex_prod hQ
        (isCohenMacaulay_orderComplex_of_total fun x y => le_total x.down y.down) hQ₀
          (isAcyclicBelow_orderComplex_of_orderBot _)
  have hg := strictMono_chainRank.{u, _} hs n
  refine isCohenMacaulay_orderComplex_segreProduct hP ?_ hn hr hrn
    (fun x y h => hg h) fun x => x.2
  rcases isEmpty_or_nonempty Q with hQ' | hQ'
  · have : IsEmpty (Q × ULift.{u} (Fin (n + 1))) := ⟨fun x => hQ'.elim x.1⟩
    exact isCohenMacaulay_orderComplex_of_strictMono (d := 0) hprod
      (isPure_iff.2 fun τ hτ => isEmptyElim (mem_orderComplex_iff.1 hτ).1.choose) hg isEmptyElim _
  obtain ⟨d, hd⟩ := hprod.exists_isPure fun τ _ => τ.card_le_univ
  obtain ⟨τ, hτ, hcard⟩ := exists_chain_prod_chain.{u, _} he hs hse n
  refine isCohenMacaulay_orderComplex_of_strictMono hprod hd hg (fun x => ?_) _
  obtain ⟨ρ, hρ, hτρ, hρd⟩ := hd.exists_coface hτ
  have h₁ := Finset.card_le_card hτρ
  have h₂ := hse x.1
  have h₃ := x.2.down.2
  change s x.1 + x.2.down.1 ≤ d
  omega

/-- **The theorem of Björner and Welker on Rees products, homotopy version.** Let `P` and `Q` be
finite posets that are homotopy Cohen–Macaulay. Suppose that `P` is pure of dimension `n` with the
rank function `r`, that `Q` is pure of dimension `e` with the rank function `s`, and that the order
complex of `Q` is contractible. Then the Rees product of `P` and `Q` is homotopy Cohen–Macaulay. -/
theorem isHomotopyCohenMacaulay_orderComplex_reesProduct
    {P Q : Type} [PartialOrder P] [PartialOrder Q] [Finite P] [Finite Q]
    [DecidableEq P] [DecidableEq Q] {r : P → ℕ} {s : Q → ℕ} {n e : ℕ}
    (hP : IsHomotopyCohenMacaulay (orderComplex P).toPreAbstractSimplicialComplex)
    (hQ : IsHomotopyCohenMacaulay (orderComplex Q).toPreAbstractSimplicialComplex)
    [ContractibleSpace (orderComplex Q).Realization]
    (hn : IsPure (orderComplex P).toPreAbstractSimplicialComplex n) (hr : StrictMono r)
    (hrn : ∀ p, r p ≤ n) (he : IsPure (orderComplex Q).toPreAbstractSimplicialComplex e)
    (hs : StrictMono s) (hse : ∀ q, s q ≤ e) :
    IsHomotopyCohenMacaulay (orderComplex (ReesProduct r s)).toPreAbstractSimplicialComplex := by
  have := Fintype.ofFinite Q
  rw [isHomotopyCohenMacaulay_orderComplex_congr (reesIso.{0, _, _} r s n hrn)]
  have hprod : IsHomotopyCohenMacaulay
      (orderComplex (Q × ULift.{0} (Fin (n + 1)))).toPreAbstractSimplicialComplex :=
    by
    have := contractibleSpace_orderComplex_of_orderBot (ULift (Fin (n + 1)))
    exact isHomotopyCohenMacaulay_orderComplex_prod_of_contractibleSpace hQ
      (isHomotopyCohenMacaulay_orderComplex_of_total fun x y => le_total x.down y.down)
  have hg := strictMono_chainRank.{0, _} hs n
  refine isHomotopyCohenMacaulay_orderComplex_segreProduct hP ?_ hn hr hrn
    (fun x y h => hg h) fun x => x.2
  rcases isEmpty_or_nonempty Q with hQ' | hQ'
  · have : IsEmpty (Q × ULift.{0} (Fin (n + 1))) := ⟨fun x => hQ'.elim x.1⟩
    exact isHomotopyCohenMacaulay_orderComplex_of_strictMono (d := 0) hprod
      (isPure_iff.2 fun τ hτ => isEmptyElim (mem_orderComplex_iff.1 hτ).1.choose) hg isEmptyElim _
  obtain ⟨d, hd⟩ := (hprod.isCohenMacaulay (R := ℤ)).exists_isPure fun τ _ => τ.card_le_univ
  obtain ⟨τ, hτ, hcard⟩ := exists_chain_prod_chain.{0, _} he hs hse n
  refine isHomotopyCohenMacaulay_orderComplex_of_strictMono hprod hd hg (fun x => ?_) _
  obtain ⟨ρ, hρ, hτρ, hρd⟩ := hd.exists_coface hτ
  have h₁ := Finset.card_le_card hτρ
  have h₂ := hse x.1
  have h₃ := x.2.down.2
  change s x.1 + x.2.down.1 ≤ d
  omega

end CohenMacaulay

end TopComb.PosetProducts
