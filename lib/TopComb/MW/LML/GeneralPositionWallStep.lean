module

public import TopComb.MW.LML.UpperWall
public import TopComb.MW.LML.GeneralPositionRectangle

@[expose] public section

/-!
# A vertical prism meeting the moving-sheet wall

The inverse sheet parameters may bend a prism. A single wall chart in which
its full cylinder has an affine formula restores the canonical prism model.
-/

noncomputable section

open Set Metric TauCeti

namespace TopComb.MW.LML

open LinearFrame.LML

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
local notation "V" => Fin n → ℝ

/-- Expansion invariance for a specified straight collar cell viewed in
moving-sheet parameters. -/
theorem expansion_strip_prism {M : Set V} {height : V → ℝ} (H : WallCoordinates M height)
    (hM : IsCompactPolyhedron M) {X Y : Set (E × F)} {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E))
    (hne : s.Nonempty) {v u : F} (hnevu : u ≠ v) {j : E × F → V}
    (hj : InjOn j X) (hY : IsCompactPolyhedron (j '' Y)) (hXM : j '' X ⊆ M)
    (hXY : X = Y ∪ stripMap v u '' cell (AffineMap.const ℝ E 0) (AffineMap.const ℝ E 1) s)
    (hkeep : (stripMap v u '' cell (AffineMap.const ℝ E 0) (AffineMap.const ℝ E 1) s) ∩ Y =
      stripMap v u '' cellKept (AffineMap.const ℝ E 0) (AffineMap.const ℝ E 1) s)
    (A : E × ℝ →ᵃ[ℝ] V)
    (hA : ∀ q ∈ cell (AffineMap.const ℝ E 0) (AffineMap.const ℝ E 1) s,
      H.chart (j (stripMap v u q)) = A q)
    (hW : ∀ q ∈ cell (AffineMap.const ℝ E 0) (AffineMap.const ℝ E 1) s,
      j (stripMap v u q) ∈ H.window) {μ : ℝ} (hμ : 0 < μ)
    (hlevel : ∀ q ∈ cell (AffineMap.const ℝ E 0) (AffineMap.const ℝ E 1) s,
      H.level (H.chart (j (stripMap v u q))) = μ * (1 - q.2)) :
    ExpansionInv M (j '' X) (j '' Y) ∅ := by
  let lo := AffineMap.const ℝ E (0:ℝ)
  let hi := AffineMap.const ℝ E (1:ℝ)
  let f := stripMap (E := E) v u
  obtain ⟨m,p,hp,_,hB,hT⟩ := exists_rectPrism hs hne
  let a := AffineMap.const ℝ (Fin (m+1) → ℝ) (0:ℝ)
  let b := AffineMap.const ℝ (Fin (m+1) → ℝ) (1:ℝ)
  let φ := A.comp (prismMap p)
  have hb {z} (hz : z ∈ prism a b) : prismMap p z ∈ cell lo hi s :=
    hB.subset (mem_image_of_mem _ hz)
  have hφ {z} (hz : z ∈ prism a b) : φ z = H.chart (j (f (prismMap p z))) := (hA _ (hb hz)).symm
  have hi {z} (hz : z ∈ prism a b) : f (prismMap p z) ∈ X := hXY ▸ Or.inr ⟨_,hb hz,rfl⟩
  have hφinj : InjOn φ (prism a b) := by
    intro z hz w hw he
    rw [hφ hz,hφ hw] at he
    have hh := stripMap_injective hnevu (hj (hi hz) (hi hw) (H.chart.injective he))
    simp only [prismMap_apply,Prod.mk.injEq] at hh
    exact Prod.ext (injOn_simplexBaryMap hp hz.1 hw.1 hh.1) hh.2
  have him {Z : Set ((Fin (m+1) → ℝ) × ℝ)} (hZ : Z ⊆ prism a b) :
      φ '' Z = H.chart '' (j '' (f '' (prismMap p '' Z))) := by
    simp only [image_image]
    exact image_congr fun z hz => hφ (hZ hz)
  have himB := him (Z := prism a b) Subset.rfl
  have himT := him (Z := prismKept a b) (prismKept_subset_prism _ _)
  rw [hB] at himB
  rw [hT] at himT
  apply H.expansion_of_top hM hY isCompactPolyhedron_empty (empty_subset _) hXM
    (φ := φ) (a := a) (b := b)
  · refine ⟨⟨fun _ _ => zero_le_one,fun _ _ _ => zero_lt_one⟩,hφinj,
      (hY.image (H.forward_pl.mono (subset_univ _))).isClosed,?_,?_⟩
    · rw [hXY,image_union,image_union,himB]
    · rw [himB,himT,← image_inter H.chart.injective,← hkeep]
      congr 1
      apply Subset.antisymm _ (image_inter_subset _ _ _)
      rintro z ⟨⟨x,hx,rfl⟩,y,hy,he⟩
      have h := hj (hXY ▸ Or.inl hy) (hXY ▸ Or.inr hx) he
      exact ⟨x,⟨hx,h ▸ hy⟩,rfl⟩
  · rintro z ⟨q,hq,rfl⟩
    exact ⟨_,hW _ (hb hq), (hφ hq).symm⟩
  · intro x hx
    have hq : (x,b x) ∈ prism a b := ⟨hx,zero_le_one,le_rfl⟩
    rw [hφ hq,hlevel _ (hb hq)]
    simp [prismMap_apply,b]
  · let x : Fin (m+1) → ℝ := Pi.single 0 1
    have hx : x ∈ modelSimplex m := single_mem_modelSimplex 0
    have hq : (x,a x) ∈ prism a b := ⟨hx,le_rfl,zero_le_one⟩
    refine ⟨x,hx,zero_lt_one,?_⟩
    rw [hφ hq,hlevel _ (hb hq)]
    simpa [prismMap_apply,a] using hμ

end TopComb.MW.LML
