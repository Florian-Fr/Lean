module

public import TopComb.SerreGeneralGroups.BaseProducts
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate

/-!
# Normalized cochains

A cochain of a simplicial set `B` with values in a commutative ring `k` is normalized if it vanishes
on the degenerate simplices. The projection of the chains to the normalized chains gives a
projection of the cochains onto the normalized cochains (`TopComb.normalizeCochain`), which commutes
with the coboundary. Every cocycle is cohomologous to a normalized cocycle
(`TopComb.exists_isNormalizedCochain`), and a normalized coboundary is the coboundary of a
normalized cochain (`TopComb.exists_isNormalizedCochain_cobd`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex

namespace TopComb

variable {k : Type} [CommRing k] {B : SSet.{0}} {p : ℕ}

local notation "kk" => ModuleCat.of k k

variable (B k) in
/-- The projection of the chains onto the normalized chains. -/
def normalizationMap : B.chainComplex kk ⟶ B.chainComplex kk :=
  B.toNormalizedChainComplex kk ≫ B.fromNormalizedChainComplex kk

/-- The normalized cochain of a cochain. -/
def normalizeCochain (a : B _⦋p⦌ → k) : B _⦋p⦌ → k := fun σ ↦
  chainEval a (B.ιChainComplex σ ≫ (normalizationMap k B).f p)

theorem isNormalizedCochain_normalizeCochain (a : B _⦋p⦌ → k) :
    IsNormalizedCochain (normalizeCochain a) := by
  intro σ hσ
  have h : B.ιChainComplex σ ≫ (normalizationMap k B).f p = 0 := by
    rw [normalizationMap, HomologicalComplex.comp_f, ← Category.assoc,
      ιChainComplex_toNormalizedChainComplex_f, B.ιNormalizedChainComplex_eq_zero σ hσ, zero_comp]
  rw [normalizeCochain, h, chainEval, zero_comp]
  rfl

/-- Normalization commutes with the coboundary. -/
theorem normalizeCochain_cobd (a : B _⦋p⦌ → k) :
    normalizeCochain (simplexCobd B p a) = simplexCobd B p (normalizeCochain a) := by
  funext σ
  rw [normalizeCochain, ← chainEval_d, Category.assoc, (normalizationMap k B).comm,
    ← Category.assoc, chainEval_comp a (normalizeCochain a) _ (fun _ ↦ rfl), chainEval_d,
    chainEval_ι]

/-- A normalized cochain is its own normalization. -/
theorem normalizeCochain_eq {a : B _⦋p⦌ → k} (ha : IsNormalizedCochain a) :
    normalizeCochain a = a := by
  let g : (B.chainComplex kk).X p ⟶ kk := (cochainValuesEquiv k kk B p).symm a
  let g' : (B.normalizedChainComplex kk).X p ⟶ kk :=
    (B.isColimitCofanNormalizedChainComplex kk p).desc
      (Cofan.mk _ fun x ↦ B.ιChainComplex x.1 ≫ g)
  have hg : (B.toNormalizedChainComplex kk).f p ≫ g' = g := by
    refine B.chainComplex_hom_ext fun σ ↦ ?_
    by_cases hσ : σ ∈ B.degenerate p
    · rw [ιChainComplex_toNormalizedChainComplex_f_assoc, B.ιNormalizedChainComplex_eq_zero σ hσ,
        zero_comp]
      refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
      exact ((chainEval_ι a σ).trans (ha σ hσ)).symm
    · rw [ιChainComplex_toNormalizedChainComplex_f_assoc]
      exact (B.isColimitCofanNormalizedChainComplex kk p).fac _ ⟨⟨σ, hσ⟩⟩
  have hP : (normalizationMap k B).f p ≫ g = g := by
    rw [← hg, normalizationMap, HomologicalComplex.comp_f, Category.assoc,
      fromNormalizedChainComplex_f_toNormalizedChainComplex_f_assoc]
  funext σ
  refine Eq.trans ?_ (chainEval_ι a σ)
  change ((B.ιChainComplex σ ≫ (normalizationMap k B).f p) ≫ g) (1 : k) =
    (B.ιChainComplex σ ≫ g) (1 : k)
  rw [Category.assoc, hP]

/-- **Normalized cocycles.** Every cocycle is cohomologous to a normalized cocycle. -/
theorem exists_isNormalizedCochain {a : B _⦋p⦌ → k} (ha : simplexCobd B p a = 0) :
    ∃ a' : B _⦋p⦌ → k, IsNormalizedCochain a' ∧ simplexCobd B p a' = 0 ∧
      IsRelCobd (⊥ : B.Subcomplex) (a - a') := by
  cases p with
  | zero =>
    refine ⟨a, fun σ hσ ↦ ?_, ha, by rw [sub_self]; exact isRelCobd_zero _⟩
    rw [B.degenerate_zero] at hσ
    exact hσ.elim
  | succ p =>
    let H : Homotopy (normalizationMap k B) (𝟙 _) :=
      (B.homotopyEquivNormalizedChainComplex kk).homotopyHomInvId
    let w : B _⦋p⦌ → k := fun σ ↦ chainEval a (B.ιChainComplex σ ≫ H.hom p (p + 1))
    have hw : normalizeCochain a = simplexCobd B p w + a := by
      funext σ
      have h := congrArg (fun u ↦ chainEval a (B.ιChainComplex σ ≫ u)) (H.comm (p + 1))
      have h₁ : chainEval a (B.ιChainComplex σ ≫ prevD (p + 1) H.hom) = 0 := by
        rw [Homotopy.prevD_chainComplex, ← Category.assoc, chainEval_d, ha]
        exact chainEval_eq_zero (fun _ ↦ rfl) _
      have h₂ : chainEval a (B.ιChainComplex σ ≫ dNext (p + 1) H.hom) = simplexCobd B p w σ := by
        rw [Homotopy.dNext_succ_chainComplex, ← Category.assoc,
          chainEval_comp a w _ (fun _ ↦ rfl), chainEval_d, chainEval_ι]
      refine h.trans ?_
      rw [Preadditive.comp_add, Preadditive.comp_add, chainEval_add, chainEval_add, h₁, h₂,
        HomologicalComplex.id_f, Category.comp_id, chainEval_ι, add_zero]
      rfl
    refine ⟨normalizeCochain a, isNormalizedCochain_normalizeCochain a, ?_, -w,
      fun σ hσ ↦ hσ.elim, ?_⟩
    · rw [← normalizeCochain_cobd, ha]
      exact funext fun σ ↦ chainEval_eq_zero (fun _ ↦ rfl) _
    · rw [hw, map_neg]
      abel

/-- **Normalized coboundaries.** If a normalized cochain is a coboundary, it is the coboundary of a
normalized cochain. -/
theorem exists_isNormalizedCochain_cobd {a : B _⦋p + 1⦌ → k} (ha : IsNormalizedCochain a)
    {b : B _⦋p⦌ → k} (hb : simplexCobd B p b = a) :
    ∃ b' : B _⦋p⦌ → k, IsNormalizedCochain b' ∧ simplexCobd B p b' = a :=
  ⟨normalizeCochain b, isNormalizedCochain_normalizeCochain b, by
    rw [← normalizeCochain_cobd, hb, normalizeCochain_eq ha]⟩

end TopComb
