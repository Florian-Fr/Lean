module

public import TopComb.MW.Main.LMLDisks
public import TopComb.Unknot.LMLHudsonSuccessor

@[expose] public section

/-!
# Rank induction on complementary-product unknotting

Transport the first embedding into the target ball along its prescribed
ambient identification. At a successor rank, move the entire north meridian
into place, apply the lower-rank theorem on the cut face, and glue the halves.
The two-disk theorem starts the induction at rank one.
-/

noncomputable section

open Set Metric TauCeti

namespace TopComb.MW.LML

/-- Transport a boundary-fixed unknotting theorem for embeddings in the same ball to
any two balls and any prescribed ambient boundary identification. -/
theorem fixedBoundaryProductAt_of_sameBall {k p n : ℕ}
    (move : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (B X Y : Set E), IsPLBallE n B → ∀ (hX : X ⊆ B) (_hY : Y ⊆ B)
      (i : PLEquiv (complementaryProduct k p) X) (j : PLEquiv (complementaryProduct k p) Y),
      (∀ z, (i.toHomeomorph z : E) ∈ plBoundary n B ↔ z.val.1 ∈ sphere 0 1) →
      (∀ z, (j.toHomeomorph z : E) ∈ plBoundary n B ↔ z.val.1 ∈ sphere 0 1) →
      (∀ z, z.val.1 ∈ sphere 0 1 → (i.toHomeomorph z : E) = j.toHomeomorph z) →
      ∃ U : PLEquiv B B, (∀ x : B, x.val ∈ plBoundary n B → U.toHomeomorph x = x) ∧
        ∀ z, (U.toHomeomorph ⟨i.toHomeomorph z,hX (i.toHomeomorph z).2⟩ : E) = j.toHomeomorph z) :
    FixedBoundaryProductAt k p n := by
  intro E F _ _ _ _ _ _ B X C Y hB hC hX hY i j v hi hj agree
  let X' := chartImage v X
  have hX' : X' ⊆ C := v.image_subset X
  let i' := i.trans (v.restrictPair hX hX' (v.mapsPair_image X))
  have iv (z) : (i'.toHomeomorph z : F) = v.toHomeomorph ⟨i.toHomeomorph z,hX (i.toHomeomorph z).2⟩ :=
    PLEquiv.restrictPair_apply v hX hX' (v.mapsPair_image X) _
  obtain ⟨U,hUb,hU⟩ := move F C X' Y hC hX' hY i' j (fun z => by
    rw [iv,v.image_plBoundary hB]
    exact hi z) hj (fun z hz => (iv z).trans (agree z hz))
  refine ⟨v.trans U,fun x hx => hUb _ ((v.image_plBoundary hB x).2 hx),fun z => ?_⟩
  exact (congrArg (fun y : C => (U.toHomeomorph y : F)) (Subtype.ext (iv z).symm)).trans (hU z)

/-- The complete two-ball, prescribed-boundary version at rank one. -/
theorem fixedBoundaryProductAt_one (k n : ℕ) (range : 2*k+4 ≤ n) : FixedBoundaryProductAt k 1 n := by
  apply fixedBoundaryProductAt_of_sameBall
  intro E _ _ _ B X Y hB hX hY i j hi hj agree
  exact fixedBoundaryProduct_one hB (by omega) hX hY i j hi hj agree

/-- A single rank step. Apply the cut construction only after the two parametrizations
agree both on the old boundary and on the entire north meridian. -/
theorem fixedBoundaryProductAt_succ {k m a : ℕ} (range : 2*k+(m+2)+3 ≤ a+2)
    (cuts : ProductCutConstruction k m a) (ih : FixedBoundaryProductAt k (m+1) (a+1)) :
    FixedBoundaryProductAt k (m+2) (a+2) := by
  apply fixedBoundaryProductAt_of_sameBall
  intro E _ _ _ B X Y hB hX hY i j hi hj agree
  let θ := northMeridian (m+1)
  obtain ⟨V,vb,vθ⟩ := exists_match_meridian hB (by omega) hX hY i j hi hj agree θ
  let X' := chartImage V X
  have hX' : X' ⊆ B := V.image_subset X
  let i' := i.trans (V.restrictPair hX hX' (V.mapsPair_image X))
  have iv (z) : (i'.toHomeomorph z : E) = V.toHomeomorph ⟨i.toHomeomorph z,hX (i.toHomeomorph z).2⟩ :=
    PLEquiv.restrictPair_apply V hX hX' (V.mapsPair_image X) _
  have i'b (z) : (i'.toHomeomorph z : E) ∈ plBoundary (a+2) B ↔ z.val.1 ∈ sphere 0 1 := by
    rw [iv,V.image_plBoundary hB]
    exact hi z
  have i'fix (z) (h : z.val.1 ∈ sphere 0 1) : (i'.toHomeomorph z : E) = j.toHomeomorph z :=
    (iv z).trans ((congrArg Subtype.val (vb _ ((hi z).2 h))).trans (agree z h))
  obtain ⟨D⟩ := cuts E B X' Y hB hX' hY i' j i'b hj i'fix (fun x => (iv _).trans (vθ x))
  let g := i'.symm.trans j
  have ig (z) : g.toHomeomorph (i'.toHomeomorph z) = j.toHomeomorph z :=
    congrArg j.toHomeomorph (i'.toHomeomorph.symm_apply_apply z)
  have gfix (x : X') (hx : x.val ∈ plBoundary (a+2) B) : (g.toHomeomorph x : E) = x := by
    obtain ⟨z,rfl⟩ := i'.toHomeomorph.surjective x
    exact (congrArg Subtype.val (ig z)).trans (i'fix z ((i'b z).1 hx)).symm
  obtain ⟨W,wb,wx⟩ := D.source.extend_of_recursive_cut D.target (by omega) (by omega) (unknotBallStmt_all' _)
    ih hX' g D.pieces gfix D.outside D.lowerSource D.lowerTarget D.sourceProper D.targetProper D.agree
  refine ⟨V.trans W,fun x hx => (congrArg W.toHomeomorph (vb x hx)).trans (wb x hx),fun z => ?_⟩
  exact (congrArg (fun y : B => (W.toHomeomorph y : E)) (Subtype.ext (iv z).symm)).trans
    ((wx (i'.toHomeomorph z)).trans (congrArg Subtype.val (ig z)))

/-- The two-disk base and successor move establish every positive rank for a fixed
surgery dimension once its north-meridian cuts are available. -/
theorem fixedBoundaryProductAt_of_productCuts (k r n : ℕ) (range : 2*k+(r+1)+3 ≤ n)
    (cuts : ∀ m a, 2*k+(m+2)+3 ≤ a+2 → ProductCutConstruction k m a) :
    FixedBoundaryProductAt k (r+1) n := by
  induction r generalizing n with
  | zero => exact fixedBoundaryProductAt_one k n (by omega)
  | succ m ih =>
    obtain ⟨a,rfl⟩ : ∃ a, n = a+2 := ⟨n-2,by omega⟩
    exact fixedBoundaryProductAt_succ (by omega) (cuts m a (by omega)) (ih _ (by omega))

/-- Hudson's complementary product in the exact LML range, from the construction
of the two north-meridian cuts. -/
theorem fixedBoundaryProductStmt_of_productCuts
    (cuts : ∀ k m a, 2*k+(m+2)+3 ≤ a+2 → ProductCutConstruction k m a) : FixedBoundaryProductStmt := by
  intro k p n hp _ hconn
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
  exact fixedBoundaryProductAt_of_productCuts k r n (by omega) (cuts k)

end TopComb.MW.LML
