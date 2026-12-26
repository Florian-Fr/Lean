module

public import TopComb.PosetProducts.FacePoset

/-!
# Segre products of posets

Let `r : P → ℕ` and `g : Q → ℕ` be functions on posets. The *Segre product* is the subposet of the
pairs `(p, q)` in `P × Q` with `r p = g q`.

* `TopComb.PosetProducts.segreProduct r g`: the Segre product, as a subset of `P × Q`.
* `TopComb.PosetProducts.isCohenMacaulay_orderComplex_segreProduct`,
  `TopComb.PosetProducts.isHomotopyCohenMacaulay_orderComplex_segreProduct` (Björner, Welker): let
  `P` and `Q` be finite Cohen–Macaulay posets, where `P` is pure and has the rank function `r`, and
  let `g` be strictly monotone with values among the ranks of `P`. Then the Segre product is
  Cohen–Macaulay.

The proof is that of the paper. The projection from the nonempty chains of the Segre product to the
nonempty chains of `Q` is strictly monotone. The part of the Segre product over a chain `τ` of `Q`
is isomorphic to the subposet of the elements of `P` with ranks in `g(τ)`. This is a Cohen–Macaulay
poset by rank selection, and the theorem on Cohen–Macaulay posets and fibers applies.

## References

* A. Björner, V. Welker, *Segre and Rees products of posets, with ring-theoretic applications*,
  J. Pure Appl. Algebra 198 (2005), 43–55, arXiv:math/0312516, Theorem 1.
-/

@[expose] public section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti TopComb.Nerve
  TauCeti.AbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex TauCeti.SetLike
  TopologicalSpace

universe u w

namespace TopComb.PosetProducts

/-- The **Segre product** of two posets `P` and `Q` with functions `r : P → ℕ` and `g : Q → ℕ`: the
set of the pairs `(p, q)` with `r p = g q`, with the order of `P × Q`. -/
def segreProduct {P Q : Type*} (r : P → ℕ) (g : Q → ℕ) : Set (P × Q) :=
  {x | r x.1 = g x.2}

open Classical in
/-- The chains of a poset in a subset `Y` are the chains of `Y`. -/
noncomputable def faceFiberIso {X : Type*} [PartialOrder X] (Y : Set X) :
    {σ : Face (orderComplex X).toPreAbstractSimplicialComplex | ∀ x ∈ σ.1, x ∈ Y} ≃o
      Face (orderComplex Y).toPreAbstractSimplicialComplex where
  toFun σ := ⟨σ.1.1.subtype (· ∈ Y), by
    obtain ⟨⟨x, hx⟩, hch⟩ := mem_orderComplex_iff.1 σ.1.2
    exact mem_orderComplex_iff.2 ⟨⟨⟨x, σ.2 x hx⟩, Finset.mem_subtype.2 hx⟩, isChain_subtype hch⟩⟩
  invFun π := ⟨⟨π.1.map (Function.Embedding.subtype _), by
      obtain ⟨hne, hch⟩ := mem_orderComplex_iff'.1 π.2
      refine mem_orderComplex_iff'.2 ⟨hne.map, ?_⟩
      intro x hx y hy
      obtain ⟨x, hx', rfl⟩ := Finset.mem_map.1 hx
      obtain ⟨y, hy', rfl⟩ := Finset.mem_map.1 hy
      exact hch x hx' y hy'⟩, by
    intro x hx
    obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 hx
    exact x.2⟩
  left_inv σ := Subtype.ext (Subtype.ext (Finset.subtype_map_of_mem σ.2))
  right_inv π := Subtype.ext (by ext x; simp)
  map_rel_iff' {σ σ'} := by
    constructor
    · intro h x hx
      have h' := h (Finset.mem_subtype.2 hx : (⟨x, σ.2 x hx⟩ : Y) ∈ _)
      exact Finset.mem_subtype.1 h'
    · intro h x hx
      exact Finset.mem_subtype.2 (h (Finset.mem_subtype.1 hx))

section Segre

variable {P Q : Type u} [PartialOrder P] [PartialOrder Q] {r : P → ℕ} {g : Q → ℕ}

/-- The projection of the Segre product to `Q` is strictly monotone. -/
theorem strictMono_snd_segreProduct (hr : StrictMono r) :
    StrictMono fun x : segreProduct r g => x.1.2 := by
  intro x y h
  have hle : x.1 ≤ y.1 := h.le
  refine lt_of_le_of_ne hle.2 fun he => h.ne (Subtype.ext (Prod.ext ?_ he))
  by_contra hne
  have h₁ : r x.1.1 = g x.1.2 := x.2
  have h₂ : r y.1.1 = g y.1.2 := y.2
  exact (hr (lt_of_le_of_ne hle.1 hne)).ne (h₁.trans ((congrArg g he).trans h₂.symm))

/-- The part of the Segre product over a chain `τ` of `Q` is isomorphic to the set of the elements
of `P` with ranks in `g(τ)`. -/
noncomputable def segreFiberIso (hr : StrictMono r) (hg : StrictMono g) {τ : Set Q}
    (hτ : IsChain (· ≤ ·) τ) :
    {x : segreProduct r g | x.1.2 ∈ τ} ≃o (r ⁻¹' (g '' τ) : Set P) where
  toFun x := ⟨x.1.1.1, x.1.1.2, x.2, x.1.2.symm⟩
  invFun p := ⟨⟨(p.1, p.2.choose), p.2.choose_spec.2.symm⟩, p.2.choose_spec.1⟩
  left_inv x := by
    refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
    have hx : ∃ q, q ∈ τ ∧ g q = r x.1.1.1 := ⟨x.1.1.2, x.2, x.1.2.symm⟩
    change hx.choose = x.1.1.2
    have h : g hx.choose = g x.1.1.2 := hx.choose_spec.2.trans x.1.2
    by_contra hne
    exact (hτ hx.choose_spec.1 x.2 hne).elim (fun h' => (hg (lt_of_le_of_ne h' hne)).ne h)
      fun h' => (hg (lt_of_le_of_ne h' (Ne.symm hne))).ne' h
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    refine ⟨fun h => ⟨h, ?_⟩, fun h => (show x.1.1 ≤ y.1.1 from h).1⟩
    have h₁ : g x.1.1.2 ≤ g y.1.1.2 := x.1.2.symm.trans_le ((hr.monotone h).trans_eq y.1.2)
    rcases eq_or_ne x.1.1.2 y.1.1.2 with he | hne
    · exact he.le
    · exact (hτ x.2 y.2 hne).resolve_right fun h' =>
        absurd h₁ (not_le_of_gt (hg (lt_of_le_of_ne h' (Ne.symm hne))))

variable [DecidableEq Q]

/-- The projection from the chains of the Segre product to the chains of `Q`. -/
def segreChainMap (r : P → ℕ) (g : Q → ℕ) :
    Face (orderComplex (segreProduct r g)).toPreAbstractSimplicialComplex →o
      Face (orderComplex Q).toPreAbstractSimplicialComplex where
  toFun σ := ⟨σ.1.image fun x => x.1.2, by
    obtain ⟨hne, hch⟩ := mem_orderComplex_iff'.1 σ.2
    refine mem_orderComplex_iff'.2 ⟨hne.image _, fun x hx y hy => ?_⟩
    obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨y, hy', rfl⟩ := Finset.mem_image.1 hy
    exact (hch x hx' y hy').imp (fun h => (show x.1 ≤ y.1 from h).2)
      fun h => (show y.1 ≤ x.1 from h).2⟩
  monotone' _ _ h := Finset.image_subset_image h

theorem strictMono_segreChainMap (hr : StrictMono r) : StrictMono (segreChainMap r g) := by
  intro σ τ h
  refine lt_of_le_of_ne ((segreChainMap r g).monotone h.le) fun he => ?_
  have hinj (ρ : Face (orderComplex (segreProduct r g)).toPreAbstractSimplicialComplex) :
      (ρ.1.image fun x => x.1.2).card = ρ.1.card := by
    refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
    by_contra hne
    rcases (mem_orderComplex_iff.1 ρ.2).2 hx hy hne with h | h
    · exact (strictMono_snd_segreProduct hr (lt_of_le_of_ne h hne)).ne hxy
    · exact (strictMono_snd_segreProduct hr (lt_of_le_of_ne h (Ne.symm hne))).ne' hxy
  have hc : σ.1.card = τ.1.card :=
    (hinj σ).symm.trans ((congrArg (fun ρ => Finset.card ρ.1) he).trans (hinj τ))
  exact h.ne (Subtype.ext (Finset.eq_of_subset_of_card_le h.le hc.ge))

/-- The chains of the Segre product over a face of a chain `τ` of `Q`. -/
theorem segreChainMap_le_iff {τ : Face (orderComplex Q).toPreAbstractSimplicialComplex}
    {σ : Face (orderComplex (segreProduct r g)).toPreAbstractSimplicialComplex} :
    segreChainMap r g σ ≤ τ ↔ ∀ x ∈ σ.1, x ∈ {x : segreProduct r g | x.1.2 ∈ (τ.1 : Set Q)} :=
  Finset.image_subset_iff

variable [DecidableEq P] {T : Finset ℕ}

/-- Every chain in the part `Q_{≤ τ}` of the poset of the chains of `Q` has at most as many elements
as some chain in the fiber. -/
theorem exists_card_le_segreChainMap [Nonempty P] (hr : StrictMono r)
    (hT : ∀ σ ∈ (orderComplex P).toPreAbstractSimplicialComplex,
      ∃ ρ ∈ (orderComplex P).toPreAbstractSimplicialComplex, σ ⊆ ρ ∧ ρ.image r = T)
    (hgT : ∀ q, g q ∈ T) (hg : StrictMono g)
    (τ : Face (orderComplex Q).toPreAbstractSimplicialComplex)
    (ρ : Finset (Face (orderComplex Q).toPreAbstractSimplicialComplex))
    (hρ : ρ ∈ fullSub (orderComplex
      (Face (orderComplex Q).toPreAbstractSimplicialComplex)).toPreAbstractSimplicialComplex
        (Set.Iic τ)) :
    ∃ σ ∈ fullSub (orderComplex (Face (orderComplex
      (segreProduct r g)).toPreAbstractSimplicialComplex)).toPreAbstractSimplicialComplex
        {σ | segreChainMap r g σ ≤ τ}, ρ.card ≤ σ.card := by
  classical
  obtain ⟨σ₀, hσ₀, hle⟩ := exists_card_le_of_chain_face hρ.1
  have hle' : ρ.card ≤ τ.1.card := hle.trans (Finset.card_le_card (hρ.2 hσ₀))
  obtain ⟨p₀⟩ := ‹Nonempty P›
  obtain ⟨C, hC, -, hCT⟩ := hT {p₀} ((orderComplex P).singleton_mem p₀)
  have hp (q : Q) : ∃ p ∈ C, r p = g q := by
    have := hgT q
    rwa [← hCT, Finset.mem_image] at this
  choose p hpC hpg using hp
  let e : Q → segreProduct r g := fun q => ⟨(p q, q), hpg q⟩
  have hB : τ.1.image e ∈ (orderComplex (segreProduct r g)).toPreAbstractSimplicialComplex := by
    obtain ⟨hne, hch⟩ := mem_orderComplex_iff'.1 τ.2
    have key (x y : Q) (h : x ≤ y) : e x ≤ e y := by
      refine ⟨?_, h⟩
      rcases (mem_orderComplex_iff'.1 hC).2 (p x) (hpC x) (p y) (hpC y) with h' | h'
      · exact h'
      · refine le_of_eq ?_
        by_contra hne
        have := hr (lt_of_le_of_ne h' (Ne.symm hne))
        rw [hpg, hpg] at this
        exact absurd (hg.monotone h) (not_le_of_gt this)
    refine mem_orderComplex_iff'.2 ⟨hne.image _, fun x hx y hy => ?_⟩
    obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨y, hy', rfl⟩ := Finset.mem_image.1 hy
    exact (hch x hx' y hy').imp (key x y) (key y x)
  obtain ⟨σ, hσ, hσc, hσB⟩ := exists_chain_face hB
  refine ⟨σ, ⟨hσ, fun π hπ => segreChainMap_le_iff.2 fun x hx => ?_⟩, ?_⟩
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (hσB π hπ hx)
    exact hq
  · rw [hσc, Finset.card_image_of_injective _ fun x y h => (Prod.ext_iff.1 (Subtype.ext_iff.1 h)).2]
    exact hle'

end Segre

/-! ### The homology of the Segre product -/

/-- The homology below the dimension of the order complex of the Segre product. The set `T` of
numbers is the set of the ranks of `P`: every chain of `P` lies in a chain with the ranks `T`. -/
theorem isAcyclicBelowDim_segreProduct {P Q : Type u} [PartialOrder P] [PartialOrder Q] [Finite P]
    [Finite Q] [DecidableEq P] [DecidableEq Q] {r : P → ℕ} {g : Q → ℕ} {T : Finset ℕ} {R : Type w}
    [CommRing R]
    (hP : IsCohenMacaulay R (orderComplex P).toPreAbstractSimplicialComplex)
    (hQ : IsCohenMacaulay R (orderComplex Q).toPreAbstractSimplicialComplex)
    (hr : StrictMono r) (hT : ∀ σ ∈ (orderComplex P).toPreAbstractSimplicialComplex,
      ∃ ρ ∈ (orderComplex P).toPreAbstractSimplicialComplex, σ ⊆ ρ ∧ ρ.image r = T)
    (hg : StrictMono g) (hgT : ∀ q, g q ∈ T) :
    IsAcyclicBelowDim R (orderComplex (segreProduct r g)).toPreAbstractSimplicialComplex := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact isCohenMacaulay_of_subsingleton.isAcyclicBelowDim
  rcases isEmpty_or_nonempty P with hP₀ | hP₀
  · exact fun τ hτ => hP₀.elim (mem_orderComplex_iff.1 hτ).1.choose.1.1
  rw [← isAcyclicBelowDim_orderComplex_face_iff]
  refine isAcyclicBelowDim_of_fibers (segreChainMap r g) (strictMono_segreChainMap hr)
    (isCohenMacaulay_orderComplex_face hQ) (fun τ => ?_)
      (exists_card_le_segreChainMap hr hT hgT hg)
  rw [← isAcyclicBelowDim_orderComplex_coe_iff,
    show {σ | segreChainMap r g σ ≤ τ} = {σ : Face (orderComplex
      (segreProduct r g)).toPreAbstractSimplicialComplex | ∀ x ∈ σ.1,
        x ∈ {x : segreProduct r g | x.1.2 ∈ (τ.1 : Set Q)}} from
      Set.ext fun σ => segreChainMap_le_iff,
    isAcyclicBelowDim_orderComplex_congr (faceFiberIso _), isAcyclicBelowDim_orderComplex_face_iff,
    isAcyclicBelowDim_orderComplex_congr (segreFiberIso hr hg (mem_orderComplex_iff.1 τ.2).2),
    ← restrict_orderComplex]
  refine (hP.colorSelection (fun σ hσ x hx y hy hxy => ?_) hT _).isAcyclicBelowDim
  by_contra hne
  rcases (mem_orderComplex_iff.1 hσ).2 hx hy hne with h | h
  · exact (hr (lt_of_le_of_ne h hne)).ne hxy
  · exact (hr (lt_of_le_of_ne h (Ne.symm hne))).ne' hxy

/-- The connectivity up to the dimension of the order complex of the Segre product. The set `T` of
numbers is the set of the ranks of `P`: every chain of `P` lies in a chain with the ranks `T`. -/
theorem isConnBelowDim_segreProduct {P Q : Type} [PartialOrder P] [PartialOrder Q] [Finite P]
    [Finite Q] [DecidableEq P] [DecidableEq Q] {r : P → ℕ} {g : Q → ℕ} {T : Finset ℕ}
    (hP : IsHomotopyCohenMacaulay (orderComplex P).toPreAbstractSimplicialComplex)
    (hQ : IsHomotopyCohenMacaulay (orderComplex Q).toPreAbstractSimplicialComplex)
    (hr : StrictMono r) (hT : ∀ σ ∈ (orderComplex P).toPreAbstractSimplicialComplex,
      ∃ ρ ∈ (orderComplex P).toPreAbstractSimplicialComplex, σ ⊆ ρ ∧ ρ.image r = T)
    (hg : StrictMono g) (hgT : ∀ q, g q ∈ T) :
    IsConnBelowDim (orderComplex (segreProduct r g)).toPreAbstractSimplicialComplex := by
  rcases isEmpty_or_nonempty P with hP₀ | hP₀
  · exact fun τ hτ => hP₀.elim (mem_orderComplex_iff.1 hτ).1.choose.1.1
  rw [← isConnBelowDim_orderComplex_face_iff]
  refine isConnBelowDim_of_fibers (segreChainMap r g) (strictMono_segreChainMap hr)
    (isHomotopyCohenMacaulay_orderComplex_face hQ) (fun τ => ?_)
      (exists_card_le_segreChainMap hr hT hgT hg)
  rw [← isConnBelowDim_orderComplex_coe_iff,
    show {σ | segreChainMap r g σ ≤ τ} = {σ : Face (orderComplex
      (segreProduct r g)).toPreAbstractSimplicialComplex | ∀ x ∈ σ.1,
        x ∈ {x : segreProduct r g | x.1.2 ∈ (τ.1 : Set Q)}} from
      Set.ext fun σ => segreChainMap_le_iff,
    isConnBelowDim_orderComplex_congr (faceFiberIso _), isConnBelowDim_orderComplex_face_iff,
    isConnBelowDim_orderComplex_congr (segreFiberIso hr hg (mem_orderComplex_iff.1 τ.2).2),
    ← restrict_orderComplex]
  refine (hP.colorSelection (fun σ hσ x hx y hy hxy => ?_) hT _).isConnBelowDim
  by_contra hne
  rcases (mem_orderComplex_iff.1 hσ).2 hx hy hne with h | h
  · exact (hr (lt_of_le_of_ne h hne)).ne hxy
  · exact (hr (lt_of_le_of_ne h (Ne.symm hne))).ne' hxy

/-! ### Intervals of Segre products -/

section Intervals

variable {P Q : Type u} [PartialOrder P] [PartialOrder Q] {r : P → ℕ} {g : Q → ℕ}

/-- The elements of the Segre product with coordinates in given subsets `A` and `B` are the Segre
product of `A` and `B`. -/
def segreSubsetIso (I : Set (segreProduct r g)) (A : Set P) (B : Set Q)
    (hI : ∀ x, x ∈ I ↔ x.1.1 ∈ A ∧ x.1.2 ∈ B) :
    I ≃o segreProduct (fun a : A => r a.1) (fun b : B => g b.1) where
  toFun x := ⟨(⟨x.1.1.1, ((hI x.1).1 x.2).1⟩, ⟨x.1.1.2, ((hI x.1).1 x.2).2⟩), x.1.2⟩
  invFun y := ⟨⟨(y.1.1.1, y.1.2.1), y.2⟩, (hI _).2 ⟨y.1.1.2, y.1.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Elements `x < y` of the Segre product have different coordinates. -/
theorem segreProduct_lt_iff (hr : StrictMono r) (hg : StrictMono g) {x y : segreProduct r g} :
    x < y ↔ x.1.1 < y.1.1 ∧ x.1.2 < y.1.2 := by
  constructor
  · intro h
    have h₂ : x.1.2 < y.1.2 := strictMono_snd_segreProduct hr h
    refine ⟨lt_of_le_of_ne (show x.1 ≤ y.1 from h.le).1 fun he => ?_, h₂⟩
    exact (hg h₂).ne (x.2.symm.trans ((congrArg r he).trans y.2))
  · exact fun h => lt_of_le_of_ne ⟨h.1.le, h.2.le⟩ fun he =>
      h.1.ne (congrArg (fun z : segreProduct r g => z.1.1) he)

/-- If every chain of `P` lies in a chain with the ranks `T`, then every chain in a suitable subset
`A` lies in a chain of `A` with the ranks in `T` that belong to `A`. -/
theorem exists_image_eq_filter [DecidableEq P] {T : Finset ℕ} (A : Set P) (C : Finset P)
    (U : ℕ → Prop) [DecidablePred U]
    (hT : ∀ σ ∈ (orderComplex P).toPreAbstractSimplicialComplex,
      ∃ ρ ∈ (orderComplex P).toPreAbstractSimplicialComplex, σ ⊆ ρ ∧ ρ.image r = T)
    (hC : ∀ x ∈ C, ∀ y ∈ C, x ≤ y ∨ y ≤ x) (hAC : ∀ a ∈ A, ∀ x ∈ C, a ≤ x ∨ x ≤ a)
    (hU : ∀ ρ ∈ (orderComplex P).toPreAbstractSimplicialComplex, C ⊆ ρ →
      ∀ x ∈ ρ, x ∈ A ↔ U (r x)) :
    ∀ σ ∈ (orderComplex A).toPreAbstractSimplicialComplex,
      ∃ ρ ∈ (orderComplex A).toPreAbstractSimplicialComplex, σ ⊆ ρ ∧
        ρ.image (fun a : A => r a.1) = T.filter U := by
  classical
  intro σ hσ
  obtain ⟨hne, hch⟩ := mem_orderComplex_iff'.1 hσ
  have hσC : σ.map (Function.Embedding.subtype _) ∪ C ∈
      (orderComplex P).toPreAbstractSimplicialComplex := by
    refine mem_orderComplex_iff'.2 ⟨hne.map.mono Finset.subset_union_left, fun x hx y hy => ?_⟩
    rcases Finset.mem_union.1 hx with hx | hx <;> rcases Finset.mem_union.1 hy with hy | hy
    · obtain ⟨x, hx', rfl⟩ := Finset.mem_map.1 hx
      obtain ⟨y, hy', rfl⟩ := Finset.mem_map.1 hy
      exact hch x hx' y hy'
    · obtain ⟨x, hx', rfl⟩ := Finset.mem_map.1 hx
      exact hAC x.1 x.2 y hy
    · obtain ⟨y, hy', rfl⟩ := Finset.mem_map.1 hy
      exact (hAC y.1 y.2 x hx).symm
    · exact hC x hx y hy
  obtain ⟨ρ, hρ, hσρ, hρT⟩ := hT _ hσC
  have hCρ : C ⊆ ρ := Finset.subset_union_right.trans hσρ
  have hle : σ ⊆ ρ.subtype (· ∈ A) := fun x hx => Finset.mem_subtype.2
    (hσρ (Finset.mem_union_left _ (Finset.mem_map.2 ⟨x, hx, rfl⟩)))
  refine ⟨ρ.subtype (· ∈ A), mem_orderComplex_iff.2 ⟨hne.mono hle,
    isChain_subtype (mem_orderComplex_iff.1 hρ).2⟩, hle, ?_⟩
  ext k
  rw [← hρT]
  simp only [Finset.mem_image, Finset.mem_subtype, Finset.mem_filter]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a.1, ha, rfl⟩, (hU ρ hρ hCρ a.1 ha).1 a.2⟩
  · rintro ⟨⟨x, hx, rfl⟩, hUx⟩
    exact ⟨⟨x, (hU ρ hρ hCρ x hx).2 hUx⟩, hx, rfl⟩

/-- For elements of a chain, the order is determined by a strictly monotone function. -/
theorem lt_iff_of_mem_chain (hr : StrictMono r) {ρ : Finset P}
    (hρ : ρ ∈ (orderComplex P).toPreAbstractSimplicialComplex) {x y : P} (hx : x ∈ ρ)
    (hy : y ∈ ρ) : x < y ↔ r x < r y := by
  refine ⟨fun h => hr h, fun h => ?_⟩
  rcases (mem_orderComplex_iff'.1 hρ).2 x hx y hy with h' | h'
  · exact lt_of_le_of_ne h' fun he => h.ne (congrArg r he)
  · exact absurd (hr.monotone h') (not_le_of_gt h)

end Intervals

/-! ### Cohen–Macaulay Segre products -/

section CohenMacaulay

/-- **Segre products of Cohen–Macaulay posets.** Let `r : P → ℕ` and `g : Q → ℕ` be strictly
monotone functions on finite posets that are Cohen–Macaulay over `R`, and `T` a finite set of
numbers. Suppose that every nonempty chain of `P` lies in a chain on which `r` takes exactly the
values in `T`, and that `g` has values in `T`. Then the Segre product is Cohen–Macaulay over `R`. -/
theorem isCohenMacaulay_orderComplex_segreProduct_of_image_eq
    {P Q : Type u} [PartialOrder P] [PartialOrder Q] [Finite P] [Finite Q]
    [DecidableEq P] [DecidableEq Q] {r : P → ℕ} {g : Q → ℕ} {T : Finset ℕ} {R : Type w} [CommRing R]
    (hP : IsCohenMacaulay R (orderComplex P).toPreAbstractSimplicialComplex)
    (hQ : IsCohenMacaulay R (orderComplex Q).toPreAbstractSimplicialComplex)
    (hr : StrictMono r) (hT : ∀ σ ∈ (orderComplex P).toPreAbstractSimplicialComplex,
      ∃ ρ ∈ (orderComplex P).toPreAbstractSimplicialComplex, σ ⊆ ρ ∧ ρ.image r = T)
    (hg : StrictMono g) (hgT : ∀ q, g q ∈ T) :
    IsCohenMacaulay R (orderComplex (segreProduct r g)).toPreAbstractSimplicialComplex := by
  have := Fintype.ofFinite P
  have := Fintype.ofFinite Q
  refine isCohenMacaulay_orderComplex_of_intervals
    (isAcyclicBelowDim_segreProduct hP hQ hr hT hg hgT) (fun x => ?_) (fun x => ?_)
      fun x y hxy => ?_
  · refine (isAcyclicBelowDim_orderComplex_congr (segreSubsetIso (Set.Iio x) (Set.Iio x.1.1)
      (Set.Iio x.1.2) fun z => segreProduct_lt_iff hr hg)).2 ?_
    refine isAcyclicBelowDim_segreProduct (T := T.filter (· < r x.1.1))
      (isCohenMacaulay_orderComplex_Iio (fun τ _ => τ.card_le_univ) hP _)
      (isCohenMacaulay_orderComplex_Iio (fun τ _ => τ.card_le_univ) hQ _)
      (fun _ _ h => hr h) ?_ (fun _ _ h => hg h) fun b => ?_
    · refine exists_image_eq_filter _ {x.1.1} _ hT (by simp)
        (fun a ha y hy => .inl (Finset.mem_singleton.1 hy ▸ le_of_lt ha)) fun ρ hρ hC z hz => ?_
      exact lt_iff_of_mem_chain hr hρ hz (hC (Finset.mem_singleton_self _))
    · refine Finset.mem_filter.2 ⟨hgT _, ?_⟩
      rw [show r x.1.1 = g x.1.2 from x.2]
      exact hg b.2
  · refine (isAcyclicBelowDim_orderComplex_congr (segreSubsetIso (Set.Ioi x) (Set.Ioi x.1.1)
      (Set.Ioi x.1.2) fun z => segreProduct_lt_iff hr hg)).2 ?_
    refine isAcyclicBelowDim_segreProduct (T := T.filter (r x.1.1 < ·))
      (isCohenMacaulay_orderComplex_Ioi (fun τ _ => τ.card_le_univ) hP _)
      (isCohenMacaulay_orderComplex_Ioi (fun τ _ => τ.card_le_univ) hQ _)
      (fun _ _ h => hr h) ?_ (fun _ _ h => hg h) fun b => ?_
    · refine exists_image_eq_filter _ {x.1.1} _ hT (by simp)
        (fun a ha y hy => .inr (Finset.mem_singleton.1 hy ▸ le_of_lt ha)) fun ρ hρ hC z hz => ?_
      exact lt_iff_of_mem_chain hr hρ (hC (Finset.mem_singleton_self _)) hz
    · refine Finset.mem_filter.2 ⟨hgT _, ?_⟩
      rw [show r x.1.1 = g x.1.2 from x.2]
      exact hg b.2
  · obtain ⟨h₁, h₂⟩ := (segreProduct_lt_iff hr hg).1 hxy
    refine (isAcyclicBelowDim_orderComplex_congr (segreSubsetIso (Set.Ioo x y)
      (Set.Ioo x.1.1 y.1.1) (Set.Ioo x.1.2 y.1.2) fun z => ?_)).2 ?_
    · exact (and_congr (segreProduct_lt_iff hr hg) (segreProduct_lt_iff hr hg)).trans
        and_and_and_comm
    refine isAcyclicBelowDim_segreProduct (T := T.filter fun k => r x.1.1 < k ∧ k < r y.1.1)
      (isCohenMacaulay_orderComplex_Ioo (fun τ _ => τ.card_le_univ) hP h₁)
      (isCohenMacaulay_orderComplex_Ioo (fun τ _ => τ.card_le_univ) hQ h₂)
      (fun _ _ h => hr h) ?_ (fun _ _ h => hg h) fun b => ?_
    · refine exists_image_eq_filter _ {x.1.1, y.1.1} _ hT ?_ ?_ fun ρ hρ hC z hz => ?_
      · intro a ha b hb
        rw [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        exacts [.inl le_rfl, .inl h₁.le, .inr h₁.le, .inl le_rfl]
      · intro a ha b hb
        rw [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl
        exacts [.inr (le_of_lt ha.1), .inl (le_of_lt ha.2)]
      · exact and_congr (lt_iff_of_mem_chain hr hρ (hC (by simp)) hz)
          (lt_iff_of_mem_chain hr hρ hz (hC (by simp)))
    · refine Finset.mem_filter.2 ⟨hgT _, ?_⟩
      rw [show r x.1.1 = g x.1.2 from x.2, show r y.1.1 = g y.1.2 from y.2]
      exact ⟨hg b.2.1, hg b.2.2⟩

/-- **The theorem of Björner and Welker on Segre products.** Let `P` and `Q` be finite posets
that are Cohen–Macaulay over `R`. Suppose that `P` is pure of dimension `d` with the rank function
`r : P → {0, …, d}`, and let `g : Q → {0, …, d}` be strictly monotone. Then the Segre product
`{(p, q) | r p = g q}` is Cohen–Macaulay over `R`. -/
theorem isCohenMacaulay_orderComplex_segreProduct
    {P Q : Type u} [PartialOrder P] [PartialOrder Q] [Finite P] [Finite Q]
    [DecidableEq P] [DecidableEq Q] {r : P → ℕ} {g : Q → ℕ} {d : ℕ} {R : Type w} [CommRing R]
    (hP : IsCohenMacaulay R (orderComplex P).toPreAbstractSimplicialComplex)
    (hQ : IsCohenMacaulay R (orderComplex Q).toPreAbstractSimplicialComplex)
    (hd : IsPure (orderComplex P).toPreAbstractSimplicialComplex d) (hr : StrictMono r)
    (hrd : ∀ p, r p ≤ d) (hg : StrictMono g) (hgd : ∀ q, g q ≤ d) :
    IsCohenMacaulay R (orderComplex (segreProduct r g)).toPreAbstractSimplicialComplex :=
  isCohenMacaulay_orderComplex_segreProduct_of_image_eq hP hQ hr
    (injOn_and_exists_image_eq_range hd hr hrd).2 hg
      fun q => Finset.mem_range_succ_iff.2 (hgd q)

/-- **Segre products of homotopy Cohen–Macaulay posets.** Let `r : P → ℕ` and `g : Q → ℕ` be
strictly monotone functions on finite posets that are homotopy Cohen–Macaulay, and `T` a finite set
of numbers. Suppose that every nonempty chain of `P` lies in a chain on which `r` takes exactly the
values in `T`, and that `g` has values in `T`. Then the Segre product is homotopy Cohen–Macaulay. -/
theorem isHomotopyCohenMacaulay_orderComplex_segreProduct_of_image_eq
    {P Q : Type} [PartialOrder P] [PartialOrder Q] [Finite P] [Finite Q]
    [DecidableEq P] [DecidableEq Q] {r : P → ℕ} {g : Q → ℕ} {T : Finset ℕ}
    (hP : IsHomotopyCohenMacaulay (orderComplex P).toPreAbstractSimplicialComplex)
    (hQ : IsHomotopyCohenMacaulay (orderComplex Q).toPreAbstractSimplicialComplex)
    (hr : StrictMono r) (hT : ∀ σ ∈ (orderComplex P).toPreAbstractSimplicialComplex,
      ∃ ρ ∈ (orderComplex P).toPreAbstractSimplicialComplex, σ ⊆ ρ ∧ ρ.image r = T)
    (hg : StrictMono g) (hgT : ∀ q, g q ∈ T) :
    IsHomotopyCohenMacaulay (orderComplex (segreProduct r g)).toPreAbstractSimplicialComplex := by
  have := Fintype.ofFinite P
  have := Fintype.ofFinite Q
  refine isHomotopyCohenMacaulay_orderComplex_of_intervals
    (isConnBelowDim_segreProduct hP hQ hr hT hg hgT) (fun x => ?_) (fun x => ?_) fun x y hxy => ?_
  · refine (isConnBelowDim_orderComplex_congr (segreSubsetIso (Set.Iio x) (Set.Iio x.1.1)
      (Set.Iio x.1.2) fun z => segreProduct_lt_iff hr hg)).2 ?_
    refine isConnBelowDim_segreProduct (T := T.filter (· < r x.1.1))
      (isHomotopyCohenMacaulay_orderComplex_Iio (fun τ _ => τ.card_le_univ) hP _)
      (isHomotopyCohenMacaulay_orderComplex_Iio (fun τ _ => τ.card_le_univ) hQ _)
      (fun _ _ h => hr h) ?_ (fun _ _ h => hg h) fun b => ?_
    · refine exists_image_eq_filter _ {x.1.1} _ hT (by simp)
        (fun a ha y hy => .inl (Finset.mem_singleton.1 hy ▸ le_of_lt ha)) fun ρ hρ hC z hz => ?_
      exact lt_iff_of_mem_chain hr hρ hz (hC (Finset.mem_singleton_self _))
    · refine Finset.mem_filter.2 ⟨hgT _, ?_⟩
      rw [show r x.1.1 = g x.1.2 from x.2]
      exact hg b.2
  · refine (isConnBelowDim_orderComplex_congr (segreSubsetIso (Set.Ioi x) (Set.Ioi x.1.1)
      (Set.Ioi x.1.2) fun z => segreProduct_lt_iff hr hg)).2 ?_
    refine isConnBelowDim_segreProduct (T := T.filter (r x.1.1 < ·))
      (isHomotopyCohenMacaulay_orderComplex_Ioi (fun τ _ => τ.card_le_univ) hP _)
      (isHomotopyCohenMacaulay_orderComplex_Ioi (fun τ _ => τ.card_le_univ) hQ _)
      (fun _ _ h => hr h) ?_ (fun _ _ h => hg h) fun b => ?_
    · refine exists_image_eq_filter _ {x.1.1} _ hT (by simp)
        (fun a ha y hy => .inr (Finset.mem_singleton.1 hy ▸ le_of_lt ha)) fun ρ hρ hC z hz => ?_
      exact lt_iff_of_mem_chain hr hρ (hC (Finset.mem_singleton_self _)) hz
    · refine Finset.mem_filter.2 ⟨hgT _, ?_⟩
      rw [show r x.1.1 = g x.1.2 from x.2]
      exact hg b.2
  · obtain ⟨h₁, h₂⟩ := (segreProduct_lt_iff hr hg).1 hxy
    refine (isConnBelowDim_orderComplex_congr (segreSubsetIso (Set.Ioo x y)
      (Set.Ioo x.1.1 y.1.1) (Set.Ioo x.1.2 y.1.2) fun z => ?_)).2 ?_
    · exact (and_congr (segreProduct_lt_iff hr hg) (segreProduct_lt_iff hr hg)).trans
        and_and_and_comm
    refine isConnBelowDim_segreProduct (T := T.filter fun k => r x.1.1 < k ∧ k < r y.1.1)
      (isHomotopyCohenMacaulay_orderComplex_Ioo (fun τ _ => τ.card_le_univ) hP h₁)
      (isHomotopyCohenMacaulay_orderComplex_Ioo (fun τ _ => τ.card_le_univ) hQ h₂)
      (fun _ _ h => hr h) ?_ (fun _ _ h => hg h) fun b => ?_
    · refine exists_image_eq_filter _ {x.1.1, y.1.1} _ hT ?_ ?_ fun ρ hρ hC z hz => ?_
      · intro a ha b hb
        rw [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        exacts [.inl le_rfl, .inl h₁.le, .inr h₁.le, .inl le_rfl]
      · intro a ha b hb
        rw [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl
        exacts [.inr (le_of_lt ha.1), .inl (le_of_lt ha.2)]
      · exact and_congr (lt_iff_of_mem_chain hr hρ (hC (by simp)) hz)
          (lt_iff_of_mem_chain hr hρ hz (hC (by simp)))
    · refine Finset.mem_filter.2 ⟨hgT _, ?_⟩
      rw [show r x.1.1 = g x.1.2 from x.2, show r y.1.1 = g y.1.2 from y.2]
      exact ⟨hg b.2.1, hg b.2.2⟩

/-- **The theorem of Björner and Welker on Segre products, homotopy version.** Let `P` and `Q` be
finite posets that are homotopy Cohen–Macaulay. Suppose that `P` is pure of dimension `d` with the
rank function `r : P → {0, …, d}`, and let `g : Q → {0, …, d}` be strictly monotone. Then the Segre
product `{(p, q) | r p = g q}` is homotopy Cohen–Macaulay. -/
theorem isHomotopyCohenMacaulay_orderComplex_segreProduct
    {P Q : Type} [PartialOrder P] [PartialOrder Q] [Finite P] [Finite Q]
    [DecidableEq P] [DecidableEq Q] {r : P → ℕ} {g : Q → ℕ} {d : ℕ}
    (hP : IsHomotopyCohenMacaulay (orderComplex P).toPreAbstractSimplicialComplex)
    (hQ : IsHomotopyCohenMacaulay (orderComplex Q).toPreAbstractSimplicialComplex)
    (hd : IsPure (orderComplex P).toPreAbstractSimplicialComplex d) (hr : StrictMono r)
    (hrd : ∀ p, r p ≤ d) (hg : StrictMono g) (hgd : ∀ q, g q ≤ d) :
    IsHomotopyCohenMacaulay (orderComplex (segreProduct r g)).toPreAbstractSimplicialComplex :=
  isHomotopyCohenMacaulay_orderComplex_segreProduct_of_image_eq hP hQ hr
    (injOn_and_exists_image_eq_range hd hr hrd).2 hg
      fun q => Finset.mem_range_succ_iff.2 (hgd q)

end CohenMacaulay

end TopComb.PosetProducts
