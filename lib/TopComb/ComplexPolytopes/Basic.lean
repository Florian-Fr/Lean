module

public import TopComb.ComplexClasses.ConnectedLinks
public import TopComb.StrictImplications.TwoDimensional
public import TopComb.CohenMacaulay.Poset
public import TopComb.Connectivity.NerveConn
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Regular complex polytopes

A complex polytope is a finite family of affine subspaces of a finite-dimensional complex inner
product space `V`, the faces, ordered by inclusion, with the following properties: the empty set and
`V` are faces; if `F ⊂ G` are faces with `dim G - dim F ≥ 3`, the Hasse diagram of the faces
strictly between `F` and `G` is connected; if `dim G - dim F ≥ 2`, there are at least two faces of
each dimension `k` with `dim F < k < dim G` strictly between `F` and `G`. The polytope is regular if
the unitary affine maps of `V` that permute the faces act transitively on the flags, the maximal
chains of faces. There is no convex hull in this definition. In particular the real regular
star polytopes define regular complex polytopes.

* `TopComb.ComplexPolytopes.IsComplexPolytope`,
  `TopComb.ComplexPolytopes.IsRegularComplexPolytope`: the definitions. The dimension is given by
  `affineRank F = dim F + 1`, and `affineRank ∅ = 0`.
* `TopComb.ComplexPolytopes.flagComplex`: the order complex of the poset of the proper faces.
* `TopComb.ComplexPolytopes.IsComplexPolytope.isPure_flagComplex`: every flag contains one face of
  each dimension.
* `TopComb.ComplexPolytopes.IsComplexPolytope.isHomotopyCohenMacaulay_of_finrank_le_two`: **the flag
  complex of a complex polytope of dimension at most two is homotopy Cohen–Macaulay**. It is a
  connected graph if the dimension is two.
* `TopComb.ComplexPolytopes.isConnBelow_one_orderComplex_iff`: the order complex of a finite poset
  is path-connected if and only if the Hasse diagram is a connected graph.

## References

* H. S. M. Coxeter, *Regular complex polytopes*, 1974.
* A. R. Miller, *Reflection arrangements and ribbon representations*, arXiv:1108.1429, Section 9.
* G. C. Shephard, *Regular complex polytopes*, 1952.
-/

@[expose] public section

open Finset Module PreAbstractSimplicialComplex TauCeti TauCeti.AbstractSimplicialComplex
  TauCeti.PreAbstractSimplicialComplex TopologicalSpace

namespace TopComb.ComplexPolytopes

/-! ### Connected posets -/

section Connected

variable {Y : Type*} [PartialOrder Y] [Finite Y]

/-- Comparable elements of a finite poset are connected in the Hasse diagram. -/
theorem reachable_hasse_of_le {a b : Y} (h : a ≤ b) : (SimpleGraph.hasse Y).Reachable a b := by
  classical
  have := Fintype.ofFinite Y
  have := Fintype.toLocallyFiniteOrder (α := Y)
  induction le_iff_reflTransGen_covBy.1 h with
  | refl => rfl
  | tail _ hbc ih =>
    exact (ih (le_iff_reflTransGen_covBy.2 ‹_›)).trans
      (SimpleGraph.Adj.reachable (SimpleGraph.hasse_adj.2 (.inl hbc)))

/-- The order complex of a finite poset is path-connected if and only if the Hasse diagram of the
poset is a connected graph. -/
theorem isConnBelow_one_orderComplex_iff :
    IsConnBelow 1 (Nerve.Poly (orderComplex Y).toPreAbstractSimplicialComplex) ↔
      (SimpleGraph.hasse Y).Connected := by
  classical
  have hpair (a b : Y) : ({a, b} : Finset Y) ∈ (orderComplex Y).toPreAbstractSimplicialComplex ↔
      a ≤ b ∨ b ≤ a := by
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_orderComplex_iff']
    constructor
    · exact fun h => h.2 a (by simp) b (by simp)
    · refine fun h => ⟨by simp, ?_⟩
      simp only [mem_insert, mem_singleton]
      rintro p (rfl | rfl) q (rfl | rfl)
      exacts [.inl le_rfl, h, h.symm, .inl le_rfl]
  have hvert (a : Y) : ({a} : Finset Y) ∈ (orderComplex Y).toPreAbstractSimplicialComplex := by
    simp
  have hle {a b : Y} (h : a ≤ b) : (SimpleGraph.hasse Y).Reachable a b := reachable_hasse_of_le h
  constructor
  · intro h
    have hc : ConnectedSpace (Nerve.Poly (orderComplex Y).toPreAbstractSimplicialComplex) :=
      have := ((isConnBelow_one_iff _).1 h).2
      inferInstance
    obtain ⟨⟨v, -⟩, h'⟩ := ComplexClasses.connectedSpace_poly_iff.1 hc
    refine (SimpleGraph.connected_iff _).2 ⟨fun a b => ?_, ⟨v⟩⟩
    induction h' a b (hvert a) (hvert b) with
    | refl => rfl
    | tail _ hbc ih => exact ih.trans (((hpair _ _).1 hbc).elim hle fun h => (hle h).symm)
  · intro h
    obtain ⟨v⟩ := h.nonempty
    refine StrictImplications.isConnBelow_one_poly ⟨v, hvert v⟩ fun a b _ _ => ?_
    obtain ⟨w⟩ := h.preconnected a b
    induction w with
    | nil => exact .refl
    | cons hadj _ ih =>
      exact .head ((hpair _ _).2 ((SimpleGraph.hasse_adj.1 hadj).imp CovBy.le CovBy.le))
        (ih (hvert _) (hvert _))

end Connected

/-! ### The definitions -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

open scoped Classical in
/-- The rank of an affine subspace: `dim F + 1`, and `0` for the empty subspace. -/
noncomputable def affineRank (F : AffineSubspace ℂ V) : ℕ :=
  if F = ⊥ then 0 else finrank ℂ F.direction + 1

@[simp] theorem affineRank_bot : affineRank (⊥ : AffineSubspace ℂ V) = 0 := by simp [affineRank]

theorem affineRank_of_ne_bot {F : AffineSubspace ℂ V} (h : F ≠ ⊥) :
    affineRank F = finrank ℂ F.direction + 1 := by simp [affineRank, h]

@[simp] theorem affineRank_top : affineRank (⊤ : AffineSubspace ℂ V) = finrank ℂ V + 1 := by
  rw [affineRank_of_ne_bot (AffineSubspace.bot_ne_top ℂ V V).symm, AffineSubspace.direction_top,
    finrank_top]

theorem affineRank_strictMono [FiniteDimensional ℂ V] :
    StrictMono (affineRank : AffineSubspace ℂ V → ℕ) := by
  intro F G h
  rw [affineRank_of_ne_bot (ne_bot_of_gt h)]
  rcases eq_or_ne F ⊥ with rfl | hF
  · simp
  · rw [affineRank_of_ne_bot hF]
    have := Submodule.finrank_lt_finrank_of_lt
      (AffineSubspace.direction_lt_of_nonempty h ((AffineSubspace.nonempty_iff_ne_bot F).2 hF))
    omega

/-- **A complex polytope**: a finite family `P` of affine subspaces of `V`, ordered by inclusion,
with the following properties. The empty set and `V` are in `P`. If `F ⊂ G` are in `P` and
`dim G - dim F ≥ 3`, the Hasse diagram of the elements of `P` strictly between `F` and `G` is
connected. If `F ⊂ G` are in `P` and `dim F < k < dim G`, then `P` has at least two elements of
dimension `k` strictly between `F` and `G`. -/
structure IsComplexPolytope (P : Set (AffineSubspace ℂ V)) : Prop where
  finite : P.Finite
  bot_mem : ⊥ ∈ P
  top_mem : ⊤ ∈ P
  connected : ∀ F ∈ P, ∀ G ∈ P, F < G → affineRank F + 3 ≤ affineRank G →
    (SimpleGraph.hasse {H : AffineSubspace ℂ V // H ∈ P ∧ F < H ∧ H < G}).Connected
  exists_two : ∀ F ∈ P, ∀ G ∈ P, F < G → ∀ k, affineRank F < k → k < affineRank G →
    ∃ H ∈ P, ∃ H' ∈ P, H ≠ H' ∧ (F < H ∧ H < G ∧ affineRank H = k) ∧
      (F < H' ∧ H' < G ∧ affineRank H' = k)

/-- **A flag** of a family of affine subspaces: a maximal chain. The flags of a complex polytope
contain the empty set and the whole space. -/
def IsFlag (P Φ : Set (AffineSubspace ℂ V)) : Prop :=
  Φ ⊆ P ∧ IsChain (· ≤ ·) Φ ∧ ∀ Φ' ⊆ P, IsChain (· ≤ ·) Φ' → Φ ⊆ Φ' → Φ = Φ'

/-- **A regular complex polytope**: a complex polytope such that for any two flags a unitary affine
map of the space permutes the faces and maps the first flag to the second. -/
def IsRegularComplexPolytope (P : Set (AffineSubspace ℂ V)) : Prop :=
  IsComplexPolytope P ∧ ∀ Φ Ψ, IsFlag P Φ → IsFlag P Ψ →
    ∃ g : V ≃ᵃⁱ[ℂ] V, (AffineSubspace.map g.toAffineEquiv.toAffineMap) '' P = P ∧
      (AffineSubspace.map g.toAffineEquiv.toAffineMap) '' Φ = Ψ

/-- The poset of the proper faces: the faces different from the empty set and the whole space. -/
abbrev ProperFace (P : Set (AffineSubspace ℂ V)) : Type _ :=
  {F : AffineSubspace ℂ V // F ∈ P ∧ F ≠ ⊥ ∧ F ≠ ⊤}

/-- **The flag complex**: the order complex of the poset of the proper faces. -/
noncomputable abbrev flagComplex (P : Set (AffineSubspace ℂ V)) :
    PreAbstractSimplicialComplex (ProperFace P) :=
  (orderComplex (ProperFace P)).toPreAbstractSimplicialComplex

/-! ### First properties -/

section

variable [FiniteDimensional ℂ V] {P : Set (AffineSubspace ℂ V)}

/-- The rank of a proper face is between `1` and `dim V`. -/
theorem affineRank_mem_Icc (F : ProperFace P) : affineRank F.1 ∈ Finset.Icc 1 (finrank ℂ V) := by
  have h₁ := affineRank_strictMono (bot_lt_iff_ne_bot.2 F.2.2.1)
  have h₂ := affineRank_strictMono (lt_top_iff_ne_top.2 F.2.2.2)
  rw [affineRank_bot] at h₁
  rw [affineRank_top] at h₂
  exact Finset.mem_Icc.2 ⟨h₁, by omega⟩

/-- The faces of a chain have different dimensions. -/
theorem injOn_affineRank {σ : Finset (ProperFace P)} (hσ : σ ∈ flagComplex P) :
    Set.InjOn (fun F : ProperFace P => affineRank F.1) σ := by
  have hch := (mem_orderComplex_iff'.1 hσ).2
  intro F hF G hG h
  rcases hch F hF G hG with h' | h'
  · exact h'.eq_of_not_lt fun hlt => (affineRank_strictMono hlt).ne h
  · exact (h'.eq_of_not_lt fun hlt => (affineRank_strictMono hlt).ne h.symm).symm

/-- The faces of the flag complex have at most `dim V` vertices. -/
theorem card_le_finrank {σ : Finset (ProperFace P)} (hσ : σ ∈ flagComplex P) :
    σ.card ≤ finrank ℂ V := by
  rw [← card_image_of_injOn (injOn_affineRank hσ)]
  refine (card_le_card (image_subset_iff.2 fun F _ => affineRank_mem_Icc F)).trans ?_
  simp

end

namespace IsComplexPolytope

variable {P : Set (AffineSubspace ℂ V)} (hP : IsComplexPolytope P)
include hP

theorem finite_properFace : Finite (ProperFace P) :=
  Set.Finite.to_subtype (s := {F | F ∈ P ∧ F ≠ ⊥ ∧ F ≠ ⊤}) (hP.finite.subset fun _ h => h.1)

/-- The faces strictly between two faces whose dimensions differ by at least two. -/
theorem exists_between {F G : AffineSubspace ℂ V} (hF : F ∈ P) (hG : G ∈ P) (h : F < G) {k : ℕ}
    (hFk : affineRank F < k) (hkG : k < affineRank G) :
    ∃ H ∈ P, F < H ∧ H < G ∧ affineRank H = k := by
  obtain ⟨H, hH, -, -, -, h, -⟩ := hP.exists_two F hF G hG h k hFk hkG
  exact ⟨H, hH, h⟩

variable [FiniteDimensional ℂ V]

/-- A maximal chain of proper faces contains a face of each dimension. -/
theorem exists_affineRank_eq {σ : Finset (ProperFace P)} (hσ : Maximal (· ∈ flagComplex P) σ)
    {k : ℕ} (hk : k ∈ Finset.Icc 1 (finrank ℂ V)) : ∃ F ∈ σ, affineRank F.1 = k := by
  classical
  by_contra! hcon
  obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.1 hk
  have hch := (mem_orderComplex_iff'.1 hσ.1).2
  -- the faces of the chain, with the empty set and the whole space
  let τ : Finset (AffineSubspace ℂ V) := insert ⊥ (insert ⊤ (σ.image Subtype.val))
  have hτ {X : AffineSubspace ℂ V} : X ∈ τ ↔ X = ⊥ ∨ X = ⊤ ∨ ∃ h, (⟨X, h⟩ : ProperFace P) ∈ σ := by
    simp [τ]
  have hτP {X : AffineSubspace ℂ V} (hX : X ∈ τ) : X ∈ P := by
    rcases hτ.1 hX with rfl | rfl | ⟨h, -⟩
    exacts [hP.bot_mem, hP.top_mem, h.1]
  have hτc {X Y : AffineSubspace ℂ V} (hX : X ∈ τ) (hY : Y ∈ τ) : X ≤ Y ∨ Y ≤ X := by
    rcases hτ.1 hX with rfl | rfl | ⟨h, hX'⟩
    · exact .inl bot_le
    · exact .inr le_top
    · rcases hτ.1 hY with rfl | rfl | ⟨h', hY'⟩
      · exact .inr bot_le
      · exact .inl le_top
      · exact hch _ hX' _ hY'
  have hτk {X : AffineSubspace ℂ V} (hX : X ∈ τ) : affineRank X ≠ k := by
    rcases hτ.1 hX with rfl | rfl | ⟨h, hX'⟩
    · rw [affineRank_bot]
      omega
    · rw [affineRank_top]
      omega
    · exact hcon _ hX'
  have hτle {X Y : AffineSubspace ℂ V} (hX : X ∈ τ) (hY : Y ∈ τ) (h : affineRank X ≤ affineRank Y) :
      X ≤ Y := by
    rcases hτc hX hY with h' | h'
    · exact h'
    · exact (h'.eq_of_not_lt fun hlt => (affineRank_strictMono hlt).not_ge h).ge
  obtain ⟨F, hF, hFmax⟩ := (τ.filter (affineRank · < k)).exists_max_image affineRank
    ⟨⊥, mem_filter.2 ⟨hτ.2 (.inl rfl), by rw [affineRank_bot]; omega⟩⟩
  obtain ⟨G, hG, hGmin⟩ := (τ.filter (k < affineRank ·)).exists_min_image affineRank
    ⟨⊤, mem_filter.2 ⟨hτ.2 (.inr (.inl rfl)), by rw [affineRank_top]; omega⟩⟩
  rw [mem_filter] at hF hG
  have hFG : F < G := (hτle hF.1 hG.1 (hF.2.trans hG.2).le).lt_of_ne fun h => by
    rw [h] at hF
    exact absurd (hF.2.trans hG.2) (lt_irrefl _)
  obtain ⟨H, hH, hFH, hHG, hHk⟩ := hP.exists_between (hτP hF.1) (hτP hG.1) hFG hF.2 hG.2
  let H' : ProperFace P := ⟨H, hH, ne_bot_of_gt hFH, ne_top_of_lt hHG⟩
  have hcomp (X : ProperFace P) (hX : X ∈ σ) : X ≤ H' ∨ H' ≤ X := by
    have hXτ : X.1 ∈ τ := hτ.2 (.inr (.inr ⟨X.2, hX⟩))
    rcases lt_or_gt_of_ne (hτk hXτ) with h | h
    · exact .inl ((hτle hXτ hF.1 (hFmax _ (mem_filter.2 ⟨hXτ, h⟩))).trans hFH.le)
    · exact .inr (hHG.le.trans (hτle hG.1 hXτ (hGmin _ (mem_filter.2 ⟨hXτ, h⟩))))
  have hins : insert H' σ ∈ flagComplex P := by
    refine mem_orderComplex_iff'.2 ⟨insert_nonempty _ _, fun X hX Y hY => ?_⟩
    rcases mem_insert.1 hX with rfl | hX <;> rcases mem_insert.1 hY with rfl | hY
    exacts [.inl le_rfl, (hcomp Y hY).symm, hcomp X hX, hch X hX Y hY]
  exact hcon H' (hσ.2 hins (subset_insert _ _) (mem_insert_self _ _)) hHk

/-- **Every maximal chain of proper faces contains one face of each dimension.** So the flag complex
of a complex polytope of dimension `n + 1` is pure of dimension `n`. -/
theorem isPure_flagComplex {n : ℕ} (hn : finrank ℂ V = n + 1) : (flagComplex P).IsPure n := by
  classical
  refine isPure_iff.2 fun ρ hρ => ?_
  obtain ⟨σ, hρσ, hσ'⟩ := exists_maximal_of_card_le (fun τ hτ => card_le_finrank hτ) hρ
  refine ⟨σ, hσ'.1, hρσ, ?_⟩
  rw [← card_image_of_injOn (injOn_affineRank hσ'.1)]
  have he : σ.image (fun F : ProperFace P => affineRank F.1) = Finset.Icc 1 (n + 1) := by
    refine Subset.antisymm (image_subset_iff.2 fun F _ => hn ▸ affineRank_mem_Icc F) fun k hk => ?_
    obtain ⟨F, hF, h⟩ := hP.exists_affineRank_eq hσ' (hn.symm ▸ hk)
    exact mem_image.2 ⟨F, hF, h⟩
  rw [he, Nat.card_Icc, Nat.add_sub_cancel]

/-- **Complex polytopes of dimension at most two.** The flag complex is homotopy Cohen–Macaulay. In
dimension two it is a connected graph, in dimension one a finite set of points. -/
theorem isHomotopyCohenMacaulay_of_finrank_le_two [DecidableEq (ProperFace P)]
    (h2 : finrank ℂ V ≤ 2) : IsHomotopyCohenMacaulay (flagComplex P) := by
  have := hP.finite_properFace
  intro σ hσ τ hτ
  have hle := StrictImplications.card_add_card_le_of_mem_link (fun σ hσ => card_le_finrank hσ) hτ
  rcases Nat.lt_or_ge τ.card 2 with h | h
  · rw [show τ.card - 1 = 0 by omega]
    exact ⟨NerveConn.nonempty_poly_of_mem hτ, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  · have hσ0 : σ = ∅ := card_eq_zero.1 (by omega)
    subst hσ0
    rw [link_empty, show τ.card - 1 = 1 by omega, isConnBelow_one_orderComplex_iff]
    have hc := hP.connected ⊥ hP.bot_mem ⊤ hP.top_mem (bot_lt_top) (by
      rw [affineRank_bot, affineRank_top]
      omega)
    have key : ∀ p q : AffineSubspace ℂ V → Prop, p = q →
        (SimpleGraph.hasse {H // p H}).Connected → (SimpleGraph.hasse {H // q H}).Connected := by
      rintro p _ rfl h
      exact h
    exact key _ _ (funext fun H => by rw [bot_lt_iff_ne_bot, lt_top_iff_ne_top]) hc

end IsComplexPolytope

end TopComb.ComplexPolytopes
