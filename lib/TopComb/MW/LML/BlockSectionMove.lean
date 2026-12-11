module

public import TopComb.MW.LML.BlockPoleIsotopy
public import TopComb.MW.LML.BlockHorn

@[expose] public section

/-! # Straightening a parametrized pole section in one block

Once a boundary concordance has aligned the meridian on the boundary of a
simplex, a supported isotopy supplies its pointwise extension over that simplex.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti UKCollar
open TopComb.MW.LML.BlockHorn

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A section with the prescribed boundary values can be straightened by a PL
isotopy fixed on the entire wall. -/
theorem exists_straighten_block_section {d m : ℕ} (hlt : d ≤ m) (hc : 3 ≤ m+1)
    {B : Set E} {S : Set F} (hB : IsPLBallE d B) (hS : IsPLSphere (m+1) S)
    {p : F} (hp : p ∈ S) (g : PLEquiv (B ×ˢ S) (B ×ˢ S))
    (side : g.MapsPair (plBoundary d B ×ˢ S) (plBoundary d B ×ˢ S))
    (fixed : ∀ x : B, x.val ∈ plBoundary d B → (g.toHomeomorph ⟨(x.val,p),x.2,hp⟩).val = (x.val,p)) :
    ∃ H : PLEquiv ((B ×ˢ S) ×ˢ times) ((B ×ˢ S) ×ˢ times),
      (∀ z : (B ×ˢ S) ×ˢ times, (H.toHomeomorph z).val.2 = z.val.2) ∧
      (∀ z : (B ×ˢ S) ×ˢ times, z.val.2 = 0 → H.toHomeomorph z = z) ∧
      (∀ z : (B ×ˢ S) ×ˢ times, z.val.1.1 ∈ plBoundary d B → H.toHomeomorph z = z) ∧
      ∀ x : B, let u := g.toHomeomorph ⟨(x.val,p),x.2,hp⟩
        (H.toHomeomorph ⟨(u.val,1),u.2,zero_le_one,le_rfl⟩).val.1 = (x.val,p) := by
  let Y := B ×ˢ {p}
  let X := {z | ∃ x : B ×ˢ S, x.val ∈ Y ∧ z = (g.toHomeomorph x).val}
  have sub : Y ⊆ B ×ˢ S := fun _ h => ⟨h.1,(show _ = p from h.2).symm ▸ hp⟩
  have sub' : X ⊆ B ×ˢ S := g.image_subset Y
  let e := g.restrictPair sub sub' (g.mapsPair_image Y)
  have ef (x : Y) : (e.toHomeomorph x).val = (g.toHomeomorph ⟨x.val,sub x.2⟩).val :=
    g.restrictPair_apply _ _ _ x
  obtain ⟨hY,byd⟩ := blockProduct_ball_boundary hB (UKCollar.isPLBall_singleton p)
  have wy (y : Y) : y.val ∈ plBoundary d Y ↔ y.val.1 ∈ plBoundary d B := by
    have h := byd y
    rw [plBoundary_zero] at h
    exact h.trans (or_iff_left (notMem_empty _))
  change IsPLBallE d Y at hY
  have hX := hY.of_plEquiv e
  have ws (z : B ×ˢ S) : (g.toHomeomorph z).val.1 ∈ plBoundary d B ↔ z.val.1 ∈ plBoundary d B :=
    (and_iff_left (g.toHomeomorph z).2.2).symm.trans ((side z).trans (and_iff_left z.2.2))
  have wx (z : X) : z.val ∈ plBoundary d X ↔ z.val.1 ∈ plBoundary d B := by
    obtain ⟨y,rfl⟩ := e.toHomeomorph.surjective z
    exact (e.image_plBoundary hY y).trans ((wy y).trans (by rw [ef];exact (ws ⟨y.val,sub y.2⟩).symm))
  have bfix (x : X) (hx : x.val.1 ∈ plBoundary d B) : (e.symm.toHomeomorph x).val = x.val := by
    obtain ⟨y,rfl⟩ := e.toHomeomorph.surjective x
    change (e.toHomeomorph.symm (e.toHomeomorph y)).val = _
    rw [Homeomorph.symm_apply_apply,ef]
    have hb := (ws ⟨y.val,sub y.2⟩).1 ((congrArg Prod.fst (ef y)) ▸ hx)
    have ey : (⟨y.val,sub y.2⟩ : B ×ˢ S) = ⟨(y.val.1,p),y.2.1,hp⟩ := Subtype.ext (Prod.ext rfl y.2.2)
    rw [ey]
    exact (show y.val = (y.val.1,p) from Prod.ext rfl y.2.2).trans (fixed ⟨y.val.1,y.2.1⟩ hb).symm
  obtain ⟨H,ht,h₀,hb,h₁⟩ := exists_block_pole_isotopy hlt hc hB hS hX hY sub' sub wx wy e.symm bfix
  refine ⟨H,ht,h₀,hb,fun x => ?_⟩
  let y : Y := ⟨(x.val,p),x.2,rfl⟩
  let z := e.toHomeomorph y
  have hi : (⟨(z.val,1),sub' z.2,zero_le_one,le_rfl⟩ : (B ×ˢ S) ×ˢ times) =
      ⟨((g.toHomeomorph ⟨(x.val,p),x.2,hp⟩).val,1),(g.toHomeomorph _).2,zero_le_one,le_rfl⟩ :=
    Subtype.ext (Prod.ext (ef y) rfl)
  exact (congrArg (fun a => (H.toHomeomorph a).val.1) hi.symm).trans
    ((h₁ z).trans (congrArg Subtype.val (e.toHomeomorph.symm_apply_apply y)))

end TopComb.MW.LinearFrame.LML
