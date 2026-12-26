module

public import TopComb.PosetFibers.HomologyCohenMacaulay
public import TopComb.PosetFibers.QuillenCohenMacaulay
public import TopComb.PosetProducts.ProductIntervals

/-!
# Products of Cohen–Macaulay posets

Let `P` and `Q` be finite posets that are Cohen–Macaulay over the commutative ring `R`.

* `TopComb.PosetProducts.isCohenMacaulay_orderComplex_prod`: if the homology of the order complexes
  of `P` and `Q` with coefficients in `R` vanishes in all degrees, `P × Q` is Cohen–Macaulay over
  `R`. The version for homotopy Cohen–Macaulay posets with contractible order complexes is
  `TopComb.PosetProducts.isHomotopyCohenMacaulay_orderComplex_prod_of_contractibleSpace`.
* `TopComb.PosetProducts.isCohenMacaulay_orderComplex_prod_of_orderBot`: in particular, `P × Q` is
  Cohen–Macaulay if `P` and `Q` have least elements.
* `TopComb.PosetProducts.isCohenMacaulay_orderComplex_prod_Ioo_iff`: for bounded posets, the proper
  part of `P × Q` is Cohen–Macaulay if and only if the proper parts of `P` and `Q` are.

Without the condition on the homology of `P` and `Q` the first statement does not hold: the product
of a chain of two elements with an antichain of two elements has a disconnected order complex of
dimension one.

## References

* K. Baclawski, *Cohen–Macaulay ordered sets*, J. Algebra 63 (1980), 226–258.
* A. Björner, *Shellable and Cohen–Macaulay partially ordered sets*, Trans. Amer. Math. Soc. 260
  (1980), 159–183.
* A. Björner, V. Welker, *Segre and Rees products of posets, with ring-theoretic applications*,
  J. Pure Appl. Algebra 198 (2005), 43–55.
-/

@[expose] public section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti TopComb.Nerve
  TauCeti.AbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex TopologicalSpace

universe u w

namespace TopComb.PosetProducts

variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]

/-! ### Intervals with one constant coordinate -/

/-- An open interval of a product between elements with the same first coordinate. -/
def iooProdLeftIso (a : P) (b q : Q) : Set.Ioo b q ≃o Set.Ioo (a, b) (a, q) where
  toFun y := ⟨(a, y.1), Prod.mk_lt_mk.2 (.inr ⟨le_rfl, y.2.1⟩),
    Prod.mk_lt_mk.2 (.inr ⟨le_rfl, y.2.2⟩)⟩
  invFun z := ⟨z.1.2, by
    have h₁ : z.1.1 = a := le_antisymm z.2.2.le.1 z.2.1.le.1
    exact ⟨lt_of_le_of_ne z.2.1.le.2 fun h => z.2.1.ne (Prod.ext h₁.symm h),
      lt_of_le_of_ne z.2.2.le.2 fun h => z.2.2.ne (Prod.ext h₁ h)⟩⟩
  left_inv _ := rfl
  right_inv z := Subtype.ext (Prod.ext (le_antisymm z.2.1.le.1 z.2.2.le.1) rfl)
  map_rel_iff' := ⟨fun h => h.2, fun h => ⟨le_rfl, h⟩⟩

/-- An open interval of a product between elements with the same second coordinate. -/
def iooProdRightIso (a p : P) (b : Q) : Set.Ioo a p ≃o Set.Ioo (a, b) (p, b) where
  toFun x := ⟨(x.1, b), Prod.mk_lt_mk.2 (.inl ⟨x.2.1, le_rfl⟩),
    Prod.mk_lt_mk.2 (.inl ⟨x.2.2, le_rfl⟩)⟩
  invFun z := ⟨z.1.1, by
    have h₁ : z.1.2 = b := le_antisymm z.2.2.le.2 z.2.1.le.2
    exact ⟨lt_of_le_of_ne z.2.1.le.1 fun h => z.2.1.ne (Prod.ext h h₁.symm),
      lt_of_le_of_ne z.2.2.le.1 fun h => z.2.2.ne (Prod.ext h h₁)⟩⟩
  left_inv _ := rfl
  right_inv z := Subtype.ext (Prod.ext rfl (le_antisymm z.2.1.le.2 z.2.2.le.2))
  map_rel_iff' := ⟨fun h => h.1, fun h => ⟨h, le_rfl⟩⟩

theorem isAcyclicBelowDim_orderComplex_congr {R X Y : Type*} [CommRing R] [PartialOrder X]
    [PartialOrder Y] (e : X ≃o Y) :
    IsAcyclicBelowDim R (orderComplex X).toPreAbstractSimplicialComplex ↔
      IsAcyclicBelowDim R (orderComplex Y).toPreAbstractSimplicialComplex := by
  classical
  rw [← map_orderComplex_orderIso e, isAcyclicBelowDim_map_iff e.injective]

/-! ### Products of acyclic and of contractible posets -/

/-- The fibers of the projection from `P × Q_{≤ q}` to `P` are contractible. -/
theorem contractibleSpace_prod_Iic_fiber (q : Q) (p : P) : ContractibleSpace
    (orderComplex {z : {z : P × Q | z.2 ≤ q} // z.1.1 ≤ p}).Realization :=
  contractibleSpace_realization_orderComplex_of_forall_le
    (⟨⟨(p, q), le_refl q⟩, le_refl p⟩ : {z : {z : P × Q | z.2 ≤ q} // z.1.1 ≤ p})
      fun z => ⟨z.2, z.1.2⟩

variable [Finite P] [Finite Q]

/-- If the reduced homology of the order complexes of `P` and `Q` vanishes, the same holds for
`P × Q`. -/
theorem isAcyclicBelow_orderComplex_prod {R : Type w} [CommRing R]
    (hP : ∀ n, IsAcyclicBelow R (orderComplex P).toPreAbstractSimplicialComplex n)
    (hQ : ∀ n, IsAcyclicBelow R (orderComplex Q).toPreAbstractSimplicialComplex n) (n : ℕ) :
    IsAcyclicBelow R (orderComplex (P × Q)).toPreAbstractSimplicialComplex n :=
  (isAcyclicBelow_iff_of_acyclic_fibers (⟨Prod.snd, monotone_snd⟩ : P × Q →o Q) (fun q m =>
    ((sameConnectivity_of_contractible_fibers
      (⟨fun z => z.1.1, fun _ _ h => h.1⟩ : {z : P × Q | z.2 ≤ q} →o P)
        (contractibleSpace_prod_Iic_fiber q) m).2 R).2 (hP m)) n).2 (hQ n)

/-- The product of finite posets with contractible order complexes has a contractible order
complex. -/
theorem contractibleSpace_orderComplex_prod [ContractibleSpace (orderComplex P).Realization]
    [ContractibleSpace (orderComplex Q).Realization] :
    ContractibleSpace (orderComplex (P × Q)).Realization := by
  classical
  obtain ⟨e, -⟩ := exists_homotopyEquiv_orderComplexMap
    (⟨Prod.snd, monotone_snd⟩ : P × Q →o Q) fun q => by
      obtain ⟨e, -⟩ := exists_homotopyEquiv_orderComplexMap
        (⟨fun z => z.1.1, fun _ _ h => h.1⟩ : {z : P × Q | z.2 ≤ q} →o P)
          (contractibleSpace_prod_Iic_fiber q)
      exact e.contractibleSpace
  exact e.contractibleSpace

variable [DecidableEq P] [DecidableEq Q]

/-! ### Cohen–Macaulay products -/

/-- **Products of Cohen–Macaulay posets.** Let `P` and `Q` be finite posets that are Cohen–Macaulay
over `R` and whose order complexes have vanishing reduced homology with coefficients in `R`. Then
`P × Q` is Cohen–Macaulay over `R`. -/
theorem isCohenMacaulay_orderComplex_prod {R : Type w} [CommRing R]
    (hP : IsCohenMacaulay R (orderComplex P).toPreAbstractSimplicialComplex)
    (hQ : IsCohenMacaulay R (orderComplex Q).toPreAbstractSimplicialComplex)
    (hP₀ : ∀ n, IsAcyclicBelow R (orderComplex P).toPreAbstractSimplicialComplex n)
    (hQ₀ : ∀ n, IsAcyclicBelow R (orderComplex Q).toPreAbstractSimplicialComplex n) :
    IsCohenMacaulay R (orderComplex (P × Q)).toPreAbstractSimplicialComplex := by
  have := Fintype.ofFinite P
  have := Fintype.ofFinite Q
  obtain ⟨-, h₁, h₂, h₃⟩ := (isCohenMacaulay_orderComplex_iff fun τ _ => τ.card_le_univ).1 hP
  obtain ⟨-, k₁, k₂, k₃⟩ := (isCohenMacaulay_orderComplex_iff fun τ _ => τ.card_le_univ).1 hQ
  refine isCohenMacaulay_orderComplex_of_intervals
    (fun τ _ => isAcyclicBelow_orderComplex_prod hP₀ hQ₀ τ.card)
    (fun x => isAcyclicBelowDim_prod_Iio _ _ (h₁ x.1) (k₁ x.2))
    (fun x => isAcyclicBelowDim_prod_Ioi _ _ (h₂ x.1) (k₂ x.2)) ?_
  rintro ⟨a, b⟩ ⟨p, q⟩ h
  have hle : (a, b) ≤ (p, q) := h.le
  rcases eq_or_lt_of_le hle.1 with rfl | hap
  · exact (isAcyclicBelowDim_orderComplex_congr (iooProdLeftIso a b q)).1
      (k₃ b q (by simpa using h))
  rcases eq_or_lt_of_le hle.2 with rfl | hbq
  · exact (isAcyclicBelowDim_orderComplex_congr (iooProdRightIso a p b)).1 (h₃ a p hap)
  · exact isAcyclicBelowDim_prod_Ioo hap hbq (h₃ a p hap) (k₃ b q hbq)

/-- **Products of homotopy Cohen–Macaulay posets.** If `P` and `Q` are finite homotopy
Cohen–Macaulay posets with contractible order complexes, `P × Q` is homotopy Cohen–Macaulay. -/
theorem isHomotopyCohenMacaulay_orderComplex_prod_of_contractibleSpace
    [ContractibleSpace (orderComplex P).Realization]
    [ContractibleSpace (orderComplex Q).Realization]
    (hP : IsHomotopyCohenMacaulay (orderComplex P).toPreAbstractSimplicialComplex)
    (hQ : IsHomotopyCohenMacaulay (orderComplex Q).toPreAbstractSimplicialComplex) :
    IsHomotopyCohenMacaulay (orderComplex (P × Q)).toPreAbstractSimplicialComplex := by
  obtain ⟨-, h₁, h₂, h₃⟩ := isHomotopyCohenMacaulay_orderComplex_iff.1 hP
  obtain ⟨-, k₁, k₂, k₃⟩ := isHomotopyCohenMacaulay_orderComplex_iff.1 hQ
  have := contractibleSpace_orderComplex_prod (P := P) (Q := Q)
  have := (realizationHomeomorph (orderComplex (P × Q))).symm.contractibleSpace
  refine isHomotopyCohenMacaulay_orderComplex_of_intervals
    (fun τ _ => IsConnBelow.of_contractibleSpace _)
    (fun x => isConnBelowDim_prod_Iio _ _ (h₁ x.1) (k₁ x.2))
    (fun x => isConnBelowDim_prod_Ioi _ _ (h₂ x.1) (k₂ x.2)) ?_
  rintro ⟨a, b⟩ ⟨p, q⟩ h
  have hle : (a, b) ≤ (p, q) := h.le
  rcases eq_or_lt_of_le hle.1 with rfl | hap
  · exact (isConnBelowDim_orderComplex_congr (iooProdLeftIso a b q)).1
      (k₃ b q (by simpa using h))
  rcases eq_or_lt_of_le hle.2 with rfl | hbq
  · exact (isConnBelowDim_orderComplex_congr (iooProdRightIso a p b)).1 (h₃ a p hap)
  · exact isConnBelowDim_prod_Ioo hap hbq (h₃ a p hap) (k₃ b q hbq)

/-! ### Posets with a least element and bounded posets -/

theorem contractibleSpace_orderComplex_of_orderBot (X : Type*) [PartialOrder X] [OrderBot X] :
    ContractibleSpace (orderComplex X).Realization :=
  contractibleSpace_realization_orderComplex_of_zigzag' OrderHom.id (OrderHom.const X ⊥) ⊥ le_rfl
    (fun _ => bot_le) le_rfl

theorem isAcyclicBelow_orderComplex_of_orderBot {R : Type w} [CommRing R] (X : Type u)
    [PartialOrder X] [OrderBot X] [Finite X] (n : ℕ) :
    IsAcyclicBelow R (orderComplex X).toPreAbstractSimplicialComplex n :=
  have := contractibleSpace_orderComplex_of_orderBot X
  isAcyclicBelow_of_contractibleSpace (orderComplex X) n

/-- The product of two finite Cohen–Macaulay posets with least elements is Cohen–Macaulay. -/
theorem isCohenMacaulay_orderComplex_prod_of_orderBot [OrderBot P] [OrderBot Q] {R : Type w}
    [CommRing R] (hP : IsCohenMacaulay R (orderComplex P).toPreAbstractSimplicialComplex)
    (hQ : IsCohenMacaulay R (orderComplex Q).toPreAbstractSimplicialComplex) :
    IsCohenMacaulay R (orderComplex (P × Q)).toPreAbstractSimplicialComplex :=
  isCohenMacaulay_orderComplex_prod hP hQ (isAcyclicBelow_orderComplex_of_orderBot P)
    (isAcyclicBelow_orderComplex_of_orderBot Q)

/-- The product of two finite homotopy Cohen–Macaulay posets with least elements is homotopy
Cohen–Macaulay. -/
theorem isHomotopyCohenMacaulay_orderComplex_prod_of_orderBot [OrderBot P] [OrderBot Q]
    (hP : IsHomotopyCohenMacaulay (orderComplex P).toPreAbstractSimplicialComplex)
    (hQ : IsHomotopyCohenMacaulay (orderComplex Q).toPreAbstractSimplicialComplex) :
    IsHomotopyCohenMacaulay (orderComplex (P × Q)).toPreAbstractSimplicialComplex :=
  have := contractibleSpace_orderComplex_of_orderBot P
  have := contractibleSpace_orderComplex_of_orderBot Q
  isHomotopyCohenMacaulay_orderComplex_prod_of_contractibleSpace hP hQ

/-- The proper part of a finite bounded poset `X` is Cohen–Macaulay over `R` if and only if the
homology of the order complexes of all open intervals of `X` vanishes below the dimension. -/
theorem isCohenMacaulay_orderComplex_Ioo_iff {R : Type w} [CommRing R]
    {X : Type*} [PartialOrder X] [BoundedOrder X]
    [Finite X] [DecidableEq X] :
    IsCohenMacaulay R (orderComplex (Set.Ioo (⊥ : X) ⊤)).toPreAbstractSimplicialComplex ↔
      ∀ x y : X, x < y →
        IsAcyclicBelowDim R (orderComplex (Set.Ioo x y)).toPreAbstractSimplicialComplex := by
  have := Fintype.ofFinite (Set.Ioo (⊥ : X) ⊤)
  have key {A C : Set X} {B : Set A} (h : Subtype.val '' B = C) :
      IsAcyclicBelowDim R (orderComplex B).toPreAbstractSimplicialComplex ↔
        IsAcyclicBelowDim R (orderComplex C).toPreAbstractSimplicialComplex :=
    (isAcyclicBelowDim_orderComplex_coe_coe_iff h).trans isAcyclicBelowDim_orderComplex_coe_iff.symm
  have k₁ (x : Set.Ioo (⊥ : X) ⊤) : Subtype.val '' Set.Iio x = Set.Ioo ⊥ x.1 := Set.ext fun z =>
    ⟨fun ⟨w, hw, hz⟩ => hz ▸ ⟨w.2.1, hw⟩, fun hz => ⟨⟨z, hz.1, hz.2.trans x.2.2⟩, hz.2, rfl⟩⟩
  have k₂ (x : Set.Ioo (⊥ : X) ⊤) : Subtype.val '' Set.Ioi x = Set.Ioo x.1 ⊤ := Set.ext fun z =>
    ⟨fun ⟨w, hw, hz⟩ => hz ▸ ⟨hw, w.2.2⟩, fun hz => ⟨⟨z, x.2.1.trans hz.1, hz.2⟩, hz.1, rfl⟩⟩
  have k₃ (x y : Set.Ioo (⊥ : X) ⊤) : Subtype.val '' Set.Ioo x y = Set.Ioo x.1 y.1 :=
    Set.ext fun z => ⟨fun ⟨w, hw, hz⟩ => hz ▸ hw,
      fun hz => ⟨⟨z, x.2.1.trans hz.1, hz.2.trans y.2.2⟩, hz, rfl⟩⟩
  constructor
  · intro h x y hxy
    obtain ⟨h₀, h₁, h₂, h₃⟩ := (isCohenMacaulay_orderComplex_iff fun τ _ => τ.card_le_univ).1 h
    rcases eq_bot_or_bot_lt x with rfl | hx <;> rcases eq_top_or_lt_top y with rfl | hy
    · exact h₀
    · exact (key (k₁ ⟨y, hxy, hy⟩)).1 (h₁ _)
    · exact (key (k₂ ⟨x, hx, hxy⟩)).1 (h₂ _)
    · exact (key (k₃ ⟨x, hx, hxy.trans hy⟩ ⟨y, hx.trans hxy, hy⟩)).1 (h₃ _ _ hxy)
  · intro h
    by_cases h₀ : (⊥ : X) < ⊤
    · exact isCohenMacaulay_orderComplex_of_intervals (h _ _ h₀)
        (fun x => (key (k₁ x)).2 (h _ _ x.2.1)) (fun x => (key (k₂ x)).2 (h _ _ x.2.2))
        fun x y hxy => (key (k₃ x y)).2 (h _ _ hxy)
    · have he (x : Set.Ioo (⊥ : X) ⊤) : False := h₀ (x.2.1.trans x.2.2)
      exact isCohenMacaulay_orderComplex_of_intervals
        (fun τ hτ => (he (mem_orderComplex_iff.1 hτ).1.choose).elim) (fun x => (he x).elim)
        (fun x => (he x).elim) fun x => (he x).elim

/-- **Proper parts of products.** Let `P` and `Q` be finite bounded posets. The proper part of
`P × Q` is Cohen–Macaulay over `R` if and only if the proper parts of `P` and
of `Q` are. -/
theorem isCohenMacaulay_orderComplex_prod_Ioo_iff [BoundedOrder P] [BoundedOrder Q]
    {R : Type w} [CommRing R] :
    IsCohenMacaulay R (orderComplex (Set.Ioo (⊥ : P × Q) ⊤)).toPreAbstractSimplicialComplex ↔
      IsCohenMacaulay R (orderComplex (Set.Ioo (⊥ : P) ⊤)).toPreAbstractSimplicialComplex ∧
        IsCohenMacaulay R (orderComplex (Set.Ioo (⊥ : Q) ⊤)).toPreAbstractSimplicialComplex := by
  rw [isCohenMacaulay_orderComplex_Ioo_iff, isCohenMacaulay_orderComplex_Ioo_iff,
    isCohenMacaulay_orderComplex_Ioo_iff]
  constructor
  · exact fun h => ⟨fun a p hap => (isAcyclicBelowDim_orderComplex_congr (iooProdRightIso a p ⊥)).2
      (h _ _ (Prod.mk_lt_mk.2 (.inl ⟨hap, le_rfl⟩))),
      fun b q hbq => (isAcyclicBelowDim_orderComplex_congr (iooProdLeftIso ⊥ b q)).2
        (h _ _ (Prod.mk_lt_mk.2 (.inr ⟨le_rfl, hbq⟩)))⟩
  · rintro ⟨h₃, k₃⟩ ⟨a, b⟩ ⟨p, q⟩ h
    have hle : (a, b) ≤ (p, q) := h.le
    rcases eq_or_lt_of_le hle.1 with rfl | hap
    · exact (isAcyclicBelowDim_orderComplex_congr (iooProdLeftIso a b q)).1
        (k₃ b q (by simpa using h))
    rcases eq_or_lt_of_le hle.2 with rfl | hbq
    · exact (isAcyclicBelowDim_orderComplex_congr (iooProdRightIso a p b)).1 (h₃ a p hap)
    · exact isAcyclicBelowDim_prod_Ioo hap hbq (h₃ a p hap) (k₃ b q hbq)

/-- The proper part of a finite bounded poset `X` is homotopy Cohen–Macaulay if and only if the
order complexes of all open intervals of `X` are connected up to the dimension. -/
theorem isHomotopyCohenMacaulay_orderComplex_Ioo_iff {X : Type*} [PartialOrder X] [BoundedOrder X]
    [Finite X] [DecidableEq X] :
    IsHomotopyCohenMacaulay (orderComplex (Set.Ioo (⊥ : X) ⊤)).toPreAbstractSimplicialComplex ↔
      ∀ x y : X, x < y →
        IsConnBelowDim (orderComplex (Set.Ioo x y)).toPreAbstractSimplicialComplex := by
  have := Fintype.ofFinite (Set.Ioo (⊥ : X) ⊤)
  have key {A C : Set X} {B : Set A} (h : Subtype.val '' B = C) :
      IsConnBelowDim (orderComplex B).toPreAbstractSimplicialComplex ↔
        IsConnBelowDim (orderComplex C).toPreAbstractSimplicialComplex :=
    (isConnBelowDim_orderComplex_coe_coe_iff h).trans isConnBelowDim_orderComplex_coe_iff.symm
  have k₁ (x : Set.Ioo (⊥ : X) ⊤) : Subtype.val '' Set.Iio x = Set.Ioo ⊥ x.1 := Set.ext fun z =>
    ⟨fun ⟨w, hw, hz⟩ => hz ▸ ⟨w.2.1, hw⟩, fun hz => ⟨⟨z, hz.1, hz.2.trans x.2.2⟩, hz.2, rfl⟩⟩
  have k₂ (x : Set.Ioo (⊥ : X) ⊤) : Subtype.val '' Set.Ioi x = Set.Ioo x.1 ⊤ := Set.ext fun z =>
    ⟨fun ⟨w, hw, hz⟩ => hz ▸ ⟨hw, w.2.2⟩, fun hz => ⟨⟨z, x.2.1.trans hz.1, hz.2⟩, hz.1, rfl⟩⟩
  have k₃ (x y : Set.Ioo (⊥ : X) ⊤) : Subtype.val '' Set.Ioo x y = Set.Ioo x.1 y.1 :=
    Set.ext fun z => ⟨fun ⟨w, hw, hz⟩ => hz ▸ hw,
      fun hz => ⟨⟨z, x.2.1.trans hz.1, hz.2.trans y.2.2⟩, hz, rfl⟩⟩
  constructor
  · intro h x y hxy
    obtain ⟨h₀, h₁, h₂, h₃⟩ := isHomotopyCohenMacaulay_orderComplex_iff.1 h
    rcases eq_bot_or_bot_lt x with rfl | hx <;> rcases eq_top_or_lt_top y with rfl | hy
    · exact h₀
    · exact (key (k₁ ⟨y, hxy, hy⟩)).1 (h₁ _)
    · exact (key (k₂ ⟨x, hx, hxy⟩)).1 (h₂ _)
    · exact (key (k₃ ⟨x, hx, hxy.trans hy⟩ ⟨y, hx.trans hxy, hy⟩)).1 (h₃ _ _ hxy)
  · intro h
    by_cases h₀ : (⊥ : X) < ⊤
    · exact isHomotopyCohenMacaulay_orderComplex_of_intervals (h _ _ h₀)
        (fun x => (key (k₁ x)).2 (h _ _ x.2.1)) (fun x => (key (k₂ x)).2 (h _ _ x.2.2))
        fun x y hxy => (key (k₃ x y)).2 (h _ _ hxy)
    · have he (x : Set.Ioo (⊥ : X) ⊤) : False := h₀ (x.2.1.trans x.2.2)
      exact isHomotopyCohenMacaulay_orderComplex_of_intervals
        (fun τ hτ => (he (mem_orderComplex_iff.1 hτ).1.choose).elim) (fun x => (he x).elim)
        (fun x => (he x).elim) fun x => (he x).elim

/-- **Proper parts of products.** Let `P` and `Q` be finite bounded posets. The proper part of
`P × Q` is homotopy Cohen–Macaulay if and only if the proper parts of `P` and
of `Q` are. -/
theorem isHomotopyCohenMacaulay_orderComplex_prod_Ioo_iff [BoundedOrder P] [BoundedOrder Q] :
    IsHomotopyCohenMacaulay (orderComplex (Set.Ioo (⊥ : P × Q) ⊤)).toPreAbstractSimplicialComplex ↔
      IsHomotopyCohenMacaulay (orderComplex (Set.Ioo (⊥ : P) ⊤)).toPreAbstractSimplicialComplex ∧
        IsHomotopyCohenMacaulay (orderComplex (Set.Ioo (⊥ : Q) ⊤)).toPreAbstractSimplicialComplex
        := by
  rw [isHomotopyCohenMacaulay_orderComplex_Ioo_iff, isHomotopyCohenMacaulay_orderComplex_Ioo_iff,
    isHomotopyCohenMacaulay_orderComplex_Ioo_iff]
  constructor
  · exact fun h => ⟨fun a p hap => (isConnBelowDim_orderComplex_congr (iooProdRightIso a p ⊥)).2
      (h _ _ (Prod.mk_lt_mk.2 (.inl ⟨hap, le_rfl⟩))),
      fun b q hbq => (isConnBelowDim_orderComplex_congr (iooProdLeftIso ⊥ b q)).2
        (h _ _ (Prod.mk_lt_mk.2 (.inr ⟨le_rfl, hbq⟩)))⟩
  · rintro ⟨h₃, k₃⟩ ⟨a, b⟩ ⟨p, q⟩ h
    have hle : (a, b) ≤ (p, q) := h.le
    rcases eq_or_lt_of_le hle.1 with rfl | hap
    · exact (isConnBelowDim_orderComplex_congr (iooProdLeftIso a b q)).1
        (k₃ b q (by simpa using h))
    rcases eq_or_lt_of_le hle.2 with rfl | hbq
    · exact (isConnBelowDim_orderComplex_congr (iooProdRightIso a p b)).1 (h₃ a p hap)
    · exact isConnBelowDim_prod_Ioo hap hbq (h₃ a p hap) (k₃ b q hbq)

end TopComb.PosetProducts
