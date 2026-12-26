module

public import TopComb.CohenMacaulay.Poset
public import TopComb.Connectivity.NerveConn
public import TopComb.GraphComplexes.MatchingZModThree
public import TopComb.PosetFibers.ProductProperPart
public import TopComb.PosetProducts.SimplicialJoin
public import TopComb.SubgroupComplexes.Products

/-!
# The homology of ordinal sums and products of posets

Let `P` and `Q` be posets and `R` a commutative ring. The order complex of a poset `P` is `Δ(P)`. In
the first three theorems the reduced homology of the factor `P` is assumed to be projective over
`R`; this holds for every field.

* `TopComb.PosetProducts.nonempty_simplicialRedHom_sumLex_equiv`: the ordinal sum,
  `H̃_{d + 1}(Δ(P ⊕ Q)) ≅ ⨁_{p + q = d} H̃_p(Δ(P)) ⊗ H̃_q(Δ(Q))`.
* `TopComb.PosetProducts.nonempty_simplicialRedHom_prod_ne_bot_equiv`: the same formula for
  `Δ((P × Q) ∖ {0})` and `Δ(P ∖ {0})`, `Δ(Q ∖ {0})`, if `P` and `Q` have a least element.
* `TopComb.PosetProducts.nonempty_simplicialRedHom_prod_Ioo_equiv`: for finite bounded posets,
  `H̃_{d + 2}` of the proper part of `P × Q` is `⨁_{p + q = d} H̃_p ⊗ H̃_q` of the proper parts of
  `P` and `Q`; the homology in the degrees `0` and `1` vanishes
  (`TopComb.PosetProducts.isAcyclicBelow_orderComplex_prod_Ioo`).
* `TopComb.PosetProducts.nonempty_simplicialRedHom_equiv_of_homotopyEquiv`: homotopy equivalent
  complexes have isomorphic reduced homology in positive degrees.

The theorems for the products use the homotopy equivalences
`TopComb.nonempty_homotopyEquiv_join_of_orderBot` and
`TopComb.nonempty_homotopyEquiv_suspension_join_prod`. For the Möbius function of a product see
`IncidenceAlgebra.mu_prod_mu`.

## References

* D. Quillen, *Homotopy properties of the poset of nontrivial `p`-subgroups of a group*, Adv. Math.
  28 (1978), 101–128.
* J. W. Walker, *Canonical homeomorphisms of posets*, European J. Combin. 9 (1988), 97–107.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti TopComb.Nerve
  TauCeti.AbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex
open TopologicalSpace
open scoped TensorProduct DirectSum ContinuousMap

universe u v w

namespace TopComb.PosetProducts

/-! ### Homotopy invariance -/

/-- **Homotopy invariance.** If the polyhedra of two simplicial complexes are homotopy equivalent,
the complexes have isomorphic reduced homology in every positive degree. -/
theorem nonempty_simplicialRedHom_equiv_of_homotopyEquiv {α β R : Type} [CommRing R]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (e : Nerve.Poly K ≃ₕ Nerve.Poly L) (d : ℕ) :
    Nonempty (simplicialRedHom R K (d + 1) ≃ₗ[R] simplicialRedHom R L (d + 1)) := by
  let oα := Classical.choice (exists_linearOrder α)
  let oβ := Classical.choice (exists_linearOrder β)
  obtain ⟨e₁⟩ := GraphComplexes.nonempty_redHom_equiv_singularHomology R K d
  obtain ⟨e₂⟩ := GraphComplexes.nonempty_redHom_equiv_singularHomology R L d
  let i := e.reducedSingularHomologyIso (ModuleCat.of R R) (d + 1)
  rw [reducedSingularHomologyFunctor_succ] at i
  exact ⟨e₁.trans (i.toLinearEquiv.trans e₂.symm)⟩

variable {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]

/-- The homology of the order complex of a subset, as a full subcomplex. -/
theorem nonempty_simplicialRedHom_coe_equiv {R : Type*} [CommRing R] (S : Set P) (d : ℕ) :
    Nonempty (simplicialRedHom R (orderComplex S).toPreAbstractSimplicialComplex d ≃ₗ[R]
      simplicialRedHom R (fullSub (orderComplex P).toPreAbstractSimplicialComplex S) d) := by
  classical
  have h : (orderComplex S).toPreAbstractSimplicialComplex.map Subtype.val =
      fullSub (orderComplex P).toPreAbstractSimplicialComplex S := by
    rw [← restrict_orderComplex]
    exact SetLike.ext fun τ => mem_map_restrict_iff _ S τ
  rw [← h]
  exact nonempty_simplicialRedHom_map_equiv _ Subtype.val_injective d

theorem orderComplex_ne_bot [h : Nonempty P] : (orderComplex P).toPreAbstractSimplicialComplex
    ≠ ⊥ :=
  fun hP => by
    obtain ⟨x⟩ := h
    have : ({x} : Finset P) ∈ (orderComplex P).toPreAbstractSimplicialComplex :=
      (orderComplex P).singleton_mem x
    rw [hP] at this
    exact this

/-! ### Ordinal sums -/

/-- **The homology of an ordinal sum** `P ⊕ Q` of two nonempty posets, where the homology of `Δ(P)`
is projective over `R`:
`H̃_{d + 1}(Δ(P ⊕ Q); R) ≅ ⨁_{p + q = d} H̃_p(Δ(P); R) ⊗ H̃_q(Δ(Q); R)`. -/
theorem nonempty_simplicialRedHom_sumLex_equiv {R : Type w} [CommRing R] [Small.{w} P] [Small.{w} Q]
    [Nonempty P] [Nonempty Q] (hproj : ∀ p, Module.Projective R
      (simplicialRedHom R (orderComplex P).toPreAbstractSimplicialComplex p)) (d : ℕ) :
    Nonempty ((⨁ x : Finset.antidiagonal d,
      simplicialRedHom R (orderComplex P).toPreAbstractSimplicialComplex x.1.1 ⊗[R]
        simplicialRedHom R (orderComplex Q).toPreAbstractSimplicialComplex x.1.2) ≃ₗ[R]
          simplicialRedHom R (orderComplex (P ⊕ₗ Q)).toPreAbstractSimplicialComplex (d + 1)) := by
  classical
  obtain ⟨e⟩ := nonempty_simplicialRedHom_join_equiv (R := R) (orderComplex_ne_bot (P := P))
    (orderComplex_ne_bot (P := Q)) hproj d
  obtain ⟨e'⟩ := nonempty_simplicialRedHom_map_equiv (R := R)
    ((orderComplex P).toPreAbstractSimplicialComplex.join
      (orderComplex Q).toPreAbstractSimplicialComplex) toLex.injective (d + 1)
  rw [map_join_orderComplex_sumLex] at e'
  exact ⟨e.trans e'⟩

/-! ### Products of posets with a least element -/

/-- **The homology of `(P × Q) ∖ {0}`** for posets `P` and `Q` with least elements and further
elements, where the homology of `Δ(P ∖ {0})` is projective over `R`: the group `H̃_{d + 1}` is
`⨁_{p + q = d} H̃_p(Δ(P ∖ {0}); R) ⊗ H̃_q(Δ(Q ∖ {0}); R)`. -/
theorem nonempty_simplicialRedHom_prod_ne_bot_equiv {P Q R : Type} [CommRing R] [PartialOrder P]
    [PartialOrder Q] [OrderBot P] [OrderBot Q] [Nontrivial P] [Nontrivial Q]
    (hproj : ∀ p, Module.Projective R
      (simplicialRedHom R (orderComplex {x : P // x ≠ ⊥}).toPreAbstractSimplicialComplex p))
    (d : ℕ) :
    Nonempty ((⨁ x : Finset.antidiagonal d,
      simplicialRedHom R (orderComplex {x : P // x ≠ ⊥}).toPreAbstractSimplicialComplex x.1.1 ⊗[R]
        simplicialRedHom R (orderComplex {y : Q // y ≠ ⊥}).toPreAbstractSimplicialComplex x.1.2)
          ≃ₗ[R] simplicialRedHom R
            (orderComplex {z : P × Q // z ≠ ⊥}).toPreAbstractSimplicialComplex (d + 1)) := by
  obtain ⟨a, ha⟩ := exists_ne (⊥ : P)
  obtain ⟨b, hb⟩ := exists_ne (⊥ : Q)
  have : Nonempty {x : P // x ≠ ⊥} := ⟨⟨a, ha⟩⟩
  have : Nonempty {y : Q // y ≠ ⊥} := ⟨⟨b, hb⟩⟩
  obtain ⟨e⟩ := nonempty_simplicialRedHom_join_equiv (R := R)
    (orderComplex_ne_bot (P := {x : P // x ≠ ⊥})) (orderComplex_ne_bot (P := {y : Q // y ≠ ⊥}))
      hproj d
  obtain ⟨f⟩ := nonempty_homotopyEquiv_join_of_orderBot (P := P) (Q := Q)
  obtain ⟨e'⟩ := nonempty_simplicialRedHom_equiv_of_homotopyEquiv (R := R)
    (((realizationHomeomorph _).symm.toHomotopyEquiv.trans f).trans
      (realizationHomeomorph _).toHomotopyEquiv) d
  rw [AbstractSimplicialComplex.join_toPreAbstractSimplicialComplex] at e'
  exact ⟨e.trans e'⟩

/-! ### The proper part of a product of bounded posets -/

theorem setOf_ne_bot_ne_top_eq_Ioo {P : Type*} [PartialOrder P] [BoundedOrder P] :
    {x : P | x ≠ ⊥ ∧ x ≠ ⊤} = Set.Ioo ⊥ ⊤ :=
  Set.ext fun _ => and_congr bot_lt_iff_ne_bot.symm lt_top_iff_ne_top.symm

section ProperPart

variable {P Q : Type} [PartialOrder P] [PartialOrder Q] [BoundedOrder P] [BoundedOrder Q]
  [Finite P] [Finite Q]

/-- The proper part of a product of finite bounded posets, up to homotopy: the suspension of the
join of the order complexes of the proper parts. -/
theorem nonempty_homotopyEquiv_suspension_join_Ioo [Nontrivial P] [Nontrivial Q] :
    Nonempty (Poly (orderComplex (Set.Ioo (⊥ : P × Q) ⊤)).toPreAbstractSimplicialComplex ≃ₕ
      Poly (suspension ((orderComplex (Set.Ioo (⊥ : P) ⊤)).toPreAbstractSimplicialComplex.join
        (orderComplex (Set.Ioo (⊥ : Q) ⊤)).toPreAbstractSimplicialComplex))) := by
  classical
  have h {X : Type} [PartialOrder X] [DecidableEq X] (S : Set X) :
      (orderComplex S).toPreAbstractSimplicialComplex.map (Function.Embedding.subtype (· ∈ S)) =
        fullSub (orderComplex X).toPreAbstractSimplicialComplex S := by
    rw [← restrict_orderComplex]
    exact SetLike.ext fun τ => mem_map_restrict_iff _ S τ
  obtain ⟨e⟩ := nonempty_homotopyEquiv_suspension_join_prod (P := P) (Q := Q)
  have h' : (suspension ((orderComplex (Set.Ioo (⊥ : P) ⊤)).toPreAbstractSimplicialComplex.join
      (orderComplex (Set.Ioo (⊥ : Q) ⊤)).toPreAbstractSimplicialComplex)).map
        (((Function.Embedding.subtype (· ∈ Set.Ioo (⊥ : P) ⊤)).sumMap
          (Function.Embedding.subtype (· ∈ Set.Ioo (⊥ : Q) ⊤))).sumMap
            (Function.Embedding.refl Bool)) =
      suspension ((fullSub (orderComplex P).toPreAbstractSimplicialComplex (Set.Ioo ⊥ ⊤)).join
        (fullSub (orderComplex Q).toPreAbstractSimplicialComplex (Set.Ioo ⊥ ⊤))) := by
    rw [map_suspension, map_join_sumMap, h, h]
  rw [setOf_ne_bot_ne_top_eq_Ioo, ← h, ← h'] at e
  exact ⟨((relabelHomeomorph _ _).toHomotopyEquiv.trans e).trans
    (relabelHomeomorph _ _).symm.toHomotopyEquiv⟩

/-- **The homology of the proper part of a product.** Let `P` and `Q` be finite bounded posets with
more than two elements, such that the homology of the proper part `Δ(P̄)` of `P` is projective over
`R`. The group `H̃_{d + 2}` of the proper part of `P × Q` is
`⨁_{p + q = d} H̃_p(Δ(P̄); R) ⊗ H̃_q(Δ(Q̄); R)`. -/
theorem nonempty_simplicialRedHom_prod_Ioo_equiv {R : Type} [CommRing R]
    (hP : (Set.Ioo (⊥ : P) ⊤).Nonempty) (hQ : (Set.Ioo (⊥ : Q) ⊤).Nonempty)
    (hproj : ∀ p, Module.Projective R
      (simplicialRedHom R (orderComplex (Set.Ioo (⊥ : P) ⊤)).toPreAbstractSimplicialComplex p))
    (d : ℕ) :
    Nonempty ((⨁ x : Finset.antidiagonal d, simplicialRedHom R
      (orderComplex (Set.Ioo (⊥ : P) ⊤)).toPreAbstractSimplicialComplex x.1.1 ⊗[R]
        simplicialRedHom R
          (orderComplex (Set.Ioo (⊥ : Q) ⊤)).toPreAbstractSimplicialComplex x.1.2) ≃ₗ[R]
            simplicialRedHom R
              (orderComplex (Set.Ioo (⊥ : P × Q) ⊤)).toPreAbstractSimplicialComplex (d + 2)) := by
  have := hP.to_subtype
  have := hQ.to_subtype
  obtain ⟨a, ha⟩ := hP
  obtain ⟨b, hb⟩ := hQ
  have : Nontrivial P := ⟨a, ⊥, ha.1.ne'⟩
  have : Nontrivial Q := ⟨b, ⊥, hb.1.ne'⟩
  obtain ⟨f⟩ := nonempty_homotopyEquiv_suspension_join_Ioo (P := P) (Q := Q)
  obtain ⟨e₁⟩ := nonempty_simplicialRedHom_equiv_of_homotopyEquiv (R := R) f (d + 1)
  have hP' := orderComplex_ne_bot (P := Set.Ioo (⊥ : P) ⊤)
  have hQ' := orderComplex_ne_bot (P := Set.Ioo (⊥ : Q) ⊤)
  obtain ⟨e₂⟩ := nonempty_simplicialRedHom_suspension_equiv (R := R)
    (join_ne_bot (L := (orderComplex (Set.Ioo (⊥ : Q) ⊤)).toPreAbstractSimplicialComplex)
      hP') (d + 1)
  obtain ⟨e₃⟩ := nonempty_simplicialRedHom_join_equiv (R := R) hP' hQ' hproj d
  exact ⟨e₃.trans (e₂.symm.trans e₁.symm)⟩

/-- The proper part of a product of finite bounded posets with more than two elements is simply
connected; in particular the homology of its order complex vanishes in the degrees `0` and `1`. -/
theorem isConnBelow_orderComplex_prod_Ioo (hP : (Set.Ioo (⊥ : P) ⊤).Nonempty)
    (hQ : (Set.Ioo (⊥ : Q) ⊤).Nonempty) : IsConnBelow 2
      (Poly (orderComplex (Set.Ioo (⊥ : P × Q) ⊤)).toPreAbstractSimplicialComplex) := by
  classical
  obtain ⟨a, ha⟩ := hP
  obtain ⟨b, hb⟩ := hQ
  have : Nontrivial P := ⟨a, ⊥, ha.1.ne'⟩
  have : Nontrivial Q := ⟨b, ⊥, hb.1.ne'⟩
  obtain ⟨f⟩ := nonempty_homotopyEquiv_suspension_join_Ioo (P := P) (Q := Q)
  have key {α β : Type} [Finite α] [Finite β] [DecidableEq α] [DecidableEq β] {m n : ℕ}
      {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
      (hK : IsConnBelow m (Poly K)) (hL : IsConnBelow n (Poly L)) :
      IsConnBelow (m + n + 1) (Poly (K.join L)) := by
    refine (IsConnBelow.homeomorph_iff (polyHomeomorph (K.join L) ?_) _).2
      (isConnBelow_poly_join ⊤ ⊤ (PreAbstractSimplicialComplex.le_top K)
        (PreAbstractSimplicialComplex.le_top L) hK hL)
    rw [AbstractSimplicialComplex.join_toPreAbstractSimplicialComplex]
    exact join_mono (PreAbstractSimplicialComplex.le_top K) (PreAbstractSimplicialComplex.le_top L)
  have h₀ {α : Type} {K : PreAbstractSimplicialComplex α} {σ : Finset α} (hσ : σ ∈ K) :
      IsConnBelow 0 (Poly K) := (isConnBelow_zero _).2 (NerveConn.nonempty_poly_of_mem hσ)
  refine (IsConnBelow.homotopyEquiv_iff f 2).2 (key
    (key (h₀ ((orderComplex (Set.Ioo (⊥ : P) ⊤)).singleton_mem ⟨a, ha⟩))
    (h₀ ((orderComplex (Set.Ioo (⊥ : Q) ⊤)).singleton_mem ⟨b, hb⟩)))
      (h₀ (mem_sphereZero.2 (.inr rfl))))

/-- The homology of the proper part of a product of finite bounded posets with more than two
elements vanishes in the degrees `0` and `1`. -/
theorem isAcyclicBelow_orderComplex_prod_Ioo {R : Type*} [CommRing R]
    (hP : (Set.Ioo (⊥ : P) ⊤).Nonempty) (hQ : (Set.Ioo (⊥ : Q) ⊤).Nonempty) :
    IsAcyclicBelow R (orderComplex (Set.Ioo (⊥ : P × Q) ⊤)).toPreAbstractSimplicialComplex 3 :=
  isAcyclicBelow_of_isConnBelow (isConnBelow_orderComplex_prod_Ioo hP hQ)

/-- **The Betti numbers of the proper part of a product** of finite bounded posets with more than
two elements over a field: `dim H̃_{d + 2} = ∑_{p + q = d} dim H̃_p(Δ(P̄)) · dim H̃_q(Δ(Q̄))`. -/
theorem finrank_simplicialRedHom_prod_Ioo {k : Type} [Field k]
    (hP : (Set.Ioo (⊥ : P) ⊤).Nonempty) (hQ : (Set.Ioo (⊥ : Q) ⊤).Nonempty) (d : ℕ) :
    Module.finrank k (simplicialRedHom k
      (orderComplex (Set.Ioo (⊥ : P × Q) ⊤)).toPreAbstractSimplicialComplex (d + 2)) =
      ∑ x ∈ Finset.antidiagonal d, Module.finrank k (simplicialRedHom k
          (orderComplex (Set.Ioo (⊥ : P) ⊤)).toPreAbstractSimplicialComplex x.1) *
        Module.finrank k (simplicialRedHom k
          (orderComplex (Set.Ioo (⊥ : Q) ⊤)).toPreAbstractSimplicialComplex x.2) := by
  obtain ⟨e⟩ := nonempty_simplicialRedHom_prod_Ioo_equiv (R := k) hP hQ (fun p => inferInstance) d
  exact e.finrank_eq.symm.trans (finrank_directSum_simplicialRedHom
    (fun _ => inferInstance) (fun _ => inferInstance) d)

end ProperPart

end TopComb.PosetProducts
