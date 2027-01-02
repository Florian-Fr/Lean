module

public import RipsApproximation.HomotopyApproximations
public import RipsApproximation.Exponential

@[expose] public section

/-!
# Lower bounds for bifiltrations

* `RipsApproximation.slice`: the restriction of a functor on `T × [0, ∞)` to `{t₀} × [0, ∞)`.
* `RipsApproximation.lemma_3_13`: Lemma 3.13 of arXiv:2607.06524. The slice of a finitely presented
  `c`-approximation is a finitely presented `c`-approximation of the slice, and its size is not
  larger.
* `RipsApproximation.ContainsSlice`: a functor on `T × [0, ∞)` contains a functor on `[0, ∞)` as a
  slice if one of its slices is weakly equivalent to it.
* `RipsApproximation.corollary_3_14_X`, `RipsApproximation.corollary_3_14_Y`: Corollary 3.14, the
  exponential bounds for bifiltrations.

The structure maps of the functor `B : T × [0, ∞) ⥤ SCpx` need not be inclusions, and the order of
`T` need not be total.
-/

open CategoryTheory TopComb TopComb.PersistenceModules
open scoped NNReal

namespace RipsApproximation

universe u

attribute [local instance 2000] Preorder.smallCategory

variable {T : Type*} [Preorder T]

/-- The inclusion of the slice `{t₀} × [0, ∞)`. -/
def sliceMap (t₀ : T) : ℝ≥0 →o T × ℝ≥0 where
  toFun r := (t₀, r)
  monotone' _ _ h := ⟨le_rfl, h⟩

/-- The slice of a functor on `T × [0, ∞)` at `t₀`. -/
abbrev slice {C : Type*} [Category* C] (F : T × ℝ≥0 ⥤ C) (t₀ : T) : ℝ≥0 ⥤ C :=
  (sliceMap t₀).monotone.functor ⋙ F

section

variable {k : Type u} [Field k]

/-- The restriction of a presentation to a slice: the generators and relations with births `(t, r)`,
`t ≤ t₀`, are born at `r`. -/
noncomputable def sliceRestrict {M : T × ℝ≥0 ⥤ ModuleCat.{u} k} {ι₁ ι₀ : Type}
    (p : FreePresentation M ι₁ ι₀) (t₀ : T) :
    FreePresentation (slice M t₀) {i // (p.births₁ i).1 ≤ t₀} {i // (p.births₀ i).1 ≤ t₀} :=
  p.restrict (sliceMap t₀) (b₁ := fun i => (p.births₁ i.1).2) (b₀ := fun i => (p.births₀ i.1).2)
    Subtype.val Subtype.val Subtype.val_injective Subtype.val_injective
    (fun i _ => ⟨fun h => ⟨i.2, h⟩, fun h => h.2⟩) (fun i _ => ⟨fun h => ⟨i.2, h⟩, fun h => h.2⟩)
    (fun i _ h => ⟨⟨i, h.1⟩, rfl⟩) fun i _ h => ⟨⟨i, h.1⟩, rfl⟩

theorem isFinitelyPresented_slice {M : T × ℝ≥0 ⥤ ModuleCat.{u} k}
    (h : PersistenceModules.IsFinitelyPresented M) (t₀ : T) :
    PersistenceModules.IsFinitelyPresented (slice M t₀) := by
  obtain ⟨m, n, ⟨p⟩⟩ := h
  exact (sliceRestrict p t₀).isFinitelyPresented

theorem betti₀_slice_le {M : T × ℝ≥0 ⥤ ModuleCat.{u} k}
    (h : PersistenceModules.IsFinitelyPresented M) (t₀ : T) : betti₀ (slice M t₀) ≤ betti₀ M := by
  obtain ⟨m, ⟨p⟩⟩ := h.exists_betti₀
  refine (sliceRestrict p t₀).betti₀_le.trans ?_
  exact (Nat.card_le_card_of_injective _ Subtype.val_injective).trans_eq (Nat.card_fin _)

theorem betti₁_slice_le {M : T × ℝ≥0 ⥤ ModuleCat.{u} k}
    (h : PersistenceModules.IsFinitelyPresented M) (t₀ : T) : betti₁ (slice M t₀) ≤ betti₁ M := by
  obtain ⟨m, ⟨p⟩⟩ := h.exists_betti₁
  refine (sliceRestrict p t₀).betti₁_le.trans ?_
  exact (Nat.card_le_card_of_injective _ Subtype.val_injective).trans_eq (Nat.card_fin _)

/-- **Lemma 3.13 of arXiv:2607.06524**. Let `F` be a finitely presented `c`-approximation to a
functor `B` on `T × [0, ∞)`. Then for every `t₀` the slice of `F` at `t₀` is a finitely presented
`c`-approximation to the slice of `B` at `t₀`, and its size is at most the size of `F`. -/
theorem lemma_3_13 {c : ℝ≥0} {hc : 1 ≤ c} {F B : T × ℝ≥0 ⥤ SCpx} (hF : IsFinitelyPresented k F)
    (h : IsApproximation₂ k hc F B) (t₀ : T) :
    IsFinitelyPresented k (slice F t₀) ∧ IsApproximation k hc (slice F t₀) (slice B t₀) ∧
      size k (slice F t₀) ≤ size k F := by
  have h₁ : IsFinitelyPresented k (slice F t₀) :=
    ⟨fun i => isFinitelyPresented_slice (hF.1 i) t₀, hF.2.imp fun _ hN i hi r => hN i hi (t₀, r)⟩
  refine ⟨h₁, fun i => (h i).precomp (sliceMap t₀) fun _ => le_rfl, ?_⟩
  refine Nat.add_le_add (betti₁_slice_le (hF.1 0) t₀) ?_
  exact finsum_le_finsum h₁.finite_support_betti₀ hF.finite_support_betti₀ fun i =>
    betti₀_slice_le (hF.1 i) t₀

end

/-- A functor `B` on `T × [0, ∞)` **contains `G` as a slice** if there is `t₀` such that the slice
of `B` at `t₀` is weakly equivalent to `G`. -/
def ContainsSlice (B : T × ℝ≥0 ⥤ SCpx) (G : ℝ≥0 ⥤ SCpx) : Prop :=
  ∃ t₀, WeaklyEquivalent (realization (slice B t₀)) (realization G)

variable (k : Type) [Field k]

/-- The rank of a structure map of the homology of a slice of `B` is a lower bound for the size of
the finitely presented `c`-approximations to `B`. -/
theorem ContainsSlice.structureRank_le {B : T × ℝ≥0 ⥤ SCpx} {G : ℝ≥0 ⥤ SCpx}
    (hB : ContainsSlice B G) {c : ℝ≥0} {hc : 1 ≤ c} {F : T × ℝ≥0 ⥤ SCpx}
    (hF : IsFinitelyPresented k F)
    (h : IsApproximation₂ k hc F B) (i : ℕ) (r : ℝ≥0) :
    structureRank (homology k G i) (le_sq_mul hc r) ≤ size k F := by
  obtain ⟨t₀, ht⟩ := hB
  obtain ⟨h₁, h₂, h₃⟩ := lemma_3_13 hF h t₀
  obtain ⟨e⟩ := nonempty_homology_iso k ht i
  have h₄ := lemma_3_1 hc h₁ i ((h₂ i).of_iso (Iso.refl _) e) r
  exact h₄.1.trans (h₄.2.1.trans (h₄.2.2.trans h₃))

/-- **Corollary 3.14 of arXiv:2607.06524** for the spaces `X_n`. Let `c ∈ [1, √2)` and `n ≥ 2`. If
`B` contains the Vietoris–Rips filtration or the intrinsic Čech filtration of `X_n` as a slice, then
every finitely presented `c`-approximation to `B` has size at least `4^(|X_n|/5)`. -/
theorem corollary_3_14_X {c : ℝ≥0} (hc : 1 ≤ c) (hc' : c < NNReal.sqrt 2) {n : ℕ} (hn : 2 ≤ n)
    {B : T × ℝ≥0 ⥤ SCpx}
    (hB : ContainsSlice B (rips (spaceX n)) ∨ ContainsSlice B (cech (spaceX n)))
    {F : T × ℝ≥0 ⥤ SCpx} (hF : IsFinitelyPresented k F) (h : IsApproximation₂ k hc F B) :
    (4 : ℝ) ^ (((spaceX n).card : ℝ) / 5) ≤ size k F := by
  rcases hB with hB | hB
  · exact (le_structureRank_rips_spaceX k hn hc hc').trans
      (Nat.cast_le.2 (hB.structureRank_le k hF h _ 1))
  · exact (le_structureRank_cech_spaceX k hn hc hc').trans
      (Nat.cast_le.2 (hB.structureRank_le k hF h _ 1))

/-- **Corollary 3.14 of arXiv:2607.06524** for the spaces `Y_n`. Let `c ∈ [1, √2)`, `i ≥ 1` and
`n ≥ 1`. If `B` contains the Vietoris–Rips filtration or the intrinsic Čech filtration of `Y_n` as a
slice, then every finitely presented `c`-approximation to `B` has size at least
`(|Y_n| / (i + 1) - 1)^(i + 1)`. -/
theorem corollary_3_14_Y {c : ℝ≥0} (hc : 1 ≤ c) (hc' : c < NNReal.sqrt 2) {i n : ℕ} (hi : 1 ≤ i)
    (hn : 1 ≤ n) {B : T × ℝ≥0 ⥤ SCpx}
    (hB : ContainsSlice B (rips (spaceY i n)) ∨ ContainsSlice B (cech (spaceY i n)))
    {F : T × ℝ≥0 ⥤ SCpx} (hF : IsFinitelyPresented k F) (h : IsApproximation₂ k hc F B) :
    (((spaceY i n).card : ℝ) / (i + 1) - 1) ^ (i + 1) ≤ size k F := by
  rcases hB with hB | hB
  · exact (le_structureRank_rips_spaceY k hi hn hc hc').trans
      (Nat.cast_le.2 (hB.structureRank_le k hF h _ 1))
  · exact (le_structureRank_cech_spaceY k hi hn hc hc').trans
      (Nat.cast_le.2 (hB.structureRank_le k hF h _ 1))

end RipsApproximation
