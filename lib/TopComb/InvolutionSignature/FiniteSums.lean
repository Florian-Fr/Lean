module

public import TopComb.InvolutionSignature.TwistedIndex

@[expose] public section

/-!
# The index of the form of a finite disjoint union

The form of a piece on the disjoint union of finitely many invariant open sets has the sum of the
indices of the forms of these sets as its index
(`TopComb.InvolutionSignature.Piece.quadIndex_form_sum`). For example, a tube of the double of a
bundle over a space `Y` is the union of the tubes over the parts of `Y` where the rank is constant.
-/

noncomputable section

open Set Topology TauCeti Module Function TopologicalSpace
open TopComb.FramedManifolds

namespace TopComb.InvolutionSignature.Piece

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n j : ℕ}
  (hn : finrank ℝ E = n + 1)

/-- The compactness condition for the preimage of a piece under an open embedding with closed
image. -/
theorem isCompact_preimage {X U : Type} [TopologicalSpace X] [TopologicalSpace U] (P : Piece X)
    {ι : C(U, X)} (hι : IsOpenEmbedding ι) (hcl : IsClosed (range ι)) :
    IsCompact (ι ⁻¹' (P.low ∪ P.up))ᶜ := by
  convert hι.isInducing.isCompact_preimage' (P.isCompact.inter_right hcl) inter_subset_right using 1
  ext x
  exact ⟨fun hx ↦ ⟨hx, mem_range_self x⟩, fun hx ↦ hx.1⟩

theorem quadIndex_form_sum_fin (h : (j + 1) + (j + 1) = n + 1) (N : ℕ) {X : Type}
    [TopologicalSpace X] [T2Space X] [ChartedSpace E X] (o : HomologicalOrientation X E (n + 1))
    (P : Piece X) {U : Fin N → Type} [∀ i, TopologicalSpace (U i)] [∀ i, T2Space (U i)]
    [∀ i, ChartedSpace E (U i)] {ι : ∀ i, C(U i, X)} {T : ∀ i, C(U i, U i)}
    (hT : ∀ i x, ι i (T i x) = P.T (ι i x))
    (hK : ∀ i, IsCompact (ι i ⁻¹' (P.low ∪ P.up))ᶜ) (hι : ∀ i, IsOpenEmbedding (ι i))
    (hc : ⋃ i, range (ι i) = univ) (hd : Pairwise (Disjoint on fun i ↦ range (ι i)))
    [FiniteDimensional ℝ (PairH ℝ X P.low (j + 1))] :
    quadIndex (LinearMap.BilinMap.toQuadraticMap (P.form (k := ℝ) o hn h)) =
      ∑ i, quadIndex (LinearMap.BilinMap.toQuadraticMap
        ((P.comap (ι i) (T i) (hT i) (hK i)).form (k := ℝ) (o.comap (hι i)) hn h)) := by
  induction N generalizing X with
  | zero =>
    have : IsEmpty X := ⟨fun x ↦ by
      obtain ⟨i, -⟩ := mem_iUnion.1 (hc.superset (mem_univ x))
      exact i.elim0⟩
    have := subsingleton_pairH_of_isEmpty (k := ℝ) P.low (j + 1)
    rw [quadIndex_of_subsingleton, Fin.sum_univ_zero]
  | succ N ih =>
    let W : Opens X := ⟨⋃ i : Fin N, range (ι i.succ),
      isOpen_iUnion fun i ↦ (hι i.succ).isOpen_range⟩
    let κ : C(W, X) := inclMap (W : Set X)
    have hκ : IsOpenEmbedding κ := W.isOpen.isOpenEmbedding_subtypeVal
    have hr : range κ = ⋃ i : Fin N, range (ι i.succ) := Subtype.range_val
    have hd₀ : Disjoint (range (ι 0)) (range κ) := by
      rw [hr, disjoint_iUnion_right]
      exact fun i ↦ hd (Fin.succ_ne_zero i).symm
    have hc₀ : range (ι 0) ∪ range κ = univ := by
      rw [hr, ← hc]
      ext x
      simp only [mem_union, mem_iUnion, Fin.exists_fin_succ]
    have hcl : IsClosed (range κ) := by
      have h₁ : range κ = (range (ι 0))ᶜ :=
        (isCompl_iff.2 ⟨hd₀, codisjoint_iff.2 hc₀⟩).symm.eq_compl
      rw [h₁]
      exact (hι 0).isOpen_range.isClosed_compl
    have hTW : ∀ x : W, P.T x ∈ W := fun x ↦ by
      obtain ⟨i, y, hy⟩ := mem_iUnion.1 x.2
      exact mem_iUnion.2 ⟨i, T i.succ y, by rw [hT, hy]⟩
    let S : C(W, W) := ⟨fun x ↦ ⟨P.T x, hTW x⟩, by fun_prop⟩
    have hS : ∀ x, κ (S x) = P.T (κ x) := fun _ ↦ rfl
    have hKW := P.isCompact_preimage hκ hcl
    let P' := P.comap κ S hS hKW
    let ι' (i : Fin N) : C(U i.succ, W) :=
      ⟨fun x ↦ ⟨ι i.succ x, mem_iUnion.2 ⟨i, mem_range_self x⟩⟩, by fun_prop⟩
    have hι' (i) : IsOpenEmbedding (ι' i) := .of_comp _ hκ (hι i.succ)
    let e := LinearEquiv.ofBijective _
      (bijective_prod (k := ℝ) (hι 0) hκ hc₀ hd₀ P.isOpen_low j)
    have : FiniteDimensional ℝ (PairH ℝ (U 0) (ι 0 ⁻¹' P.low) (j + 1) ×
      PairH ℝ W P'.low (j + 1)) := e.finiteDimensional
    have : FiniteDimensional ℝ (PairH ℝ W P'.low (j + 1)) :=
      Module.Finite.of_surjective
        (LinearMap.snd ℝ (PairH ℝ (U 0) (ι 0 ⁻¹' P.low) (j + 1)) (PairH ℝ W P'.low (j + 1)))
        LinearMap.snd_surjective
    have h₁ := ih (o.comap hκ) P' (ι := ι') (T := fun i ↦ T i.succ)
      (fun i x ↦ Subtype.ext (hT i.succ x)) (fun i ↦ hK i.succ) hι'
      (eq_univ_of_forall fun x ↦ by
        obtain ⟨i, y, hy⟩ := mem_iUnion.1 x.2
        exact mem_iUnion.2 ⟨i, y, Subtype.ext hy⟩)
      (fun i i' hi ↦ by
        refine disjoint_left.2 ?_
        rintro _ ⟨y, rfl⟩ ⟨z, hz⟩
        exact disjoint_left.1 (hd ((Fin.succ_injective _).ne hi)) (mem_range_self y)
          ⟨z, congrArg Subtype.val hz⟩)
    rw [P.quadIndex_form_add o hn (hT 0) hS (hK 0) hKW (hι 0) hκ hc₀ hd₀ h, Fin.sum_univ_succ, h₁]
    refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [o.comap_comap_of_comp_eq hκ (hι' i) (hι i.succ) rfl]
    rfl

/-- **The index of the form of a finite disjoint union**: if `X` is the disjoint union of finitely
many invariant open sets, then the index of the form of a piece on `X` is the sum of the indices of
the forms of these sets. -/
theorem quadIndex_form_sum (h : (j + 1) + (j + 1) = n + 1) {X : Type} [TopologicalSpace X]
    [T2Space X] [ChartedSpace E X] (o : HomologicalOrientation X E (n + 1)) (P : Piece X)
    {I : Type*} [Fintype I] {U : I → Type} [∀ i, TopologicalSpace (U i)] [∀ i, T2Space (U i)]
    [∀ i, ChartedSpace E (U i)] {ι : ∀ i, C(U i, X)} {T : ∀ i, C(U i, U i)}
    (hT : ∀ i x, ι i (T i x) = P.T (ι i x))
    (hK : ∀ i, IsCompact (ι i ⁻¹' (P.low ∪ P.up))ᶜ) (hι : ∀ i, IsOpenEmbedding (ι i))
    (hc : ⋃ i, range (ι i) = univ) (hd : Pairwise (Disjoint on fun i ↦ range (ι i)))
    [FiniteDimensional ℝ (PairH ℝ X P.low (j + 1))] :
    quadIndex (LinearMap.BilinMap.toQuadraticMap (P.form (k := ℝ) o hn h)) =
      ∑ i, quadIndex (LinearMap.BilinMap.toQuadraticMap
        ((P.comap (ι i) (T i) (hT i) (hK i)).form (k := ℝ) (o.comap (hι i)) hn h)) := by
  let e := (Fintype.equivFin I).symm
  rw [← e.sum_comp]
  exact quadIndex_form_sum_fin hn h _ o P (fun i ↦ hT (e i)) (fun i ↦ hK (e i))
    (fun i ↦ hι (e i)) ((e.surjective.iUnion_comp _).trans hc) fun _ _ hi ↦ hd (e.injective.ne hi)

end TopComb.InvolutionSignature.Piece
