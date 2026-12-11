module

public import TopComb.MW.LML.BlockStabilityZero
public import TopComb.Unknot.Standard

@[expose] public section

/-!
# Extending the middle concordance across the two outer columns

The two meridians of the fixed chart are at longitudinal levels minus one
and one inside a box twice as long. Continue the end maps constantly over
the two remaining intervals. The map on the complete box still realizes both
prescribed maps on their original interior slices.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti
local notation "V" => fun n : ℕ => Fin n → ℝ

/-- The complete fixed longitudinal interval, in disk-first column coordinates. -/
def longColumn (n : ℕ) : Set (V n × ℝ) := Cube n ×ˢ Icc (-2) 2

private theorem glue_columns {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A B : Set E} (hA : IsCompactPolyhedron A) (hB : IsCompactPolyhedron B)
    (f : PLEquiv A A) (g : PLEquiv B B) (hf : f.MapsPair B B)
    (agree : ∀ x (ha : x ∈ A) (hb : x ∈ B), (f.toHomeomorph ⟨x,ha⟩ : E) = g.toHomeomorph ⟨x,hb⟩) :
    ∃ H : PLEquiv (A∪B) (A∪B),
      (∀ x (hx : x ∈ A), (H.toHomeomorph ⟨x,Or.inl hx⟩ : E) = f.toHomeomorph ⟨x,hx⟩) ∧
      ∀ x (hx : x ∈ B), (H.toHomeomorph ⟨x,Or.inr hx⟩ : E) = g.toHomeomorph ⟨x,hx⟩ := by
  apply PLEquiv.exists_union hA hB f g agree
  intro y hy
  let x := f.toHomeomorph.symm ⟨y,hy.1⟩
  exact ⟨x,x.2,(hf.symm ⟨y,hy.1⟩).2 hy.2,(congrArg Subtype.val (f.toHomeomorph.apply_symm_apply ⟨y,hy.1⟩)).symm⟩

/-- Concordant normalized end maps extend over the full fixed-chart column
while keeping their values precisely on its two marked inner slices. -/
theorem exists_longColumn {n : ℕ} {f g : PLEquiv (Cube n) (Cube n)} (con : DiskConcordant f g) :
    ∃ H : PLEquiv (longColumn n) (longColumn n),
      (∀ x : Cube n, (H.toHomeomorph ⟨(x.val,-1),x.2,by norm_num,by norm_num⟩ : V n × ℝ) =
        ((f.toHomeomorph x : V n),-1)) ∧
      ∀ x : Cube n, (H.toHomeomorph ⟨(x.val,1),x.2,by norm_num,by norm_num⟩ : V n × ℝ) =
        ((g.toHomeomorph x : V n),1) := by
  let L := Cube n ×ˢ Icc (-2 : ℝ) (-1)
  let R := Cube n ×ˢ Icc (1 : ℝ) 2
  let M := symmetricColumn n
  have hc (a b : ℝ) : IsCompactPolyhedron (Cube n ×ˢ Icc a b) :=
    UKCollar.isCompactPolyhedron_prod (isCell_closedBall n).isCompactPolyhedron (UKCollar.isCompactPolyhedron_Icc a b)
  have hM : IsCompactPolyhedron M := by rw [show M = _ from symmetricColumn_eq_prod]; exact hc (-1) 1
  obtain ⟨m,hm0,hm1⟩ := con
  obtain ⟨l,hl⟩ := exists_product_map f (PLEquiv.refl (Icc (-2 : ℝ) (-1)))
  obtain ⟨r,hr⟩ := exists_product_map g (PLEquiv.refl (Icc (1 : ℝ) 2))
  have hlM : l.MapsPair M M := by
    intro z
    change (l.toHomeomorph z : V n × ℝ) ∈ symmetricColumn n ↔ z.val ∈ symmetricColumn n
    rw [hl,symmetricColumn_eq_prod]
    exact ⟨fun hh => ⟨z.2.1,hh.2⟩,fun hh => ⟨(f.toHomeomorph _).2,hh.2⟩⟩
  obtain ⟨u,hul,hum⟩ := glue_columns (hc (-2) (-1)) hM l m hlM (by
    rintro ⟨x,t⟩ hL hmem
    have hmem' : (x,t) ∈ Cube n ×ˢ Icc (-1:ℝ) 1 := (show M = _ from symmetricColumn_eq_prod) ▸ hmem
    have ht : t = -1 := le_antisymm hL.2.2 hmem'.2.1
    subst t
    exact (hl _).trans (hm0 ⟨x,hL.1⟩).symm)
  have hrU : r.MapsPair (L∪M) (L∪M) := by
    intro z
    rw [hr]
    have hU {w : V n × ℝ} (hw : w.1 ∈ Cube n) : w ∈ L∪M ↔ w.2 ∈ Icc (-2:ℝ) 1 := by
      change (w ∈ Cube n ×ˢ Icc (-2:ℝ) (-1) ∨ w ∈ symmetricColumn n) ↔ _
      rw [symmetricColumn_eq_prod]
      simp only [mem_prod,hw,true_and,mem_Icc]
      constructor
      · rintro (⟨h₀,h₁⟩|⟨h₀,h₁⟩) <;> constructor <;> linarith
      · rintro ⟨h₀,h₁⟩
        by_cases h : w.2 ≤ -1
        · exact Or.inl ⟨h₀,h⟩
        · exact Or.inr ⟨(not_le.1 h).le,h₁⟩
    rw [hU (g.toHomeomorph _).2,hU z.2.1]
    rfl
  obtain ⟨v,hvr,hvu⟩ := glue_columns (hc 1 2) ((hc (-2) (-1)).union hM) r u hrU (by
    rintro ⟨x,t⟩ hR (hL|hM')
    · have : False := by linarith [hR.2.1,hL.2.2]
      exact this.elim
    · rw [hum _ hM']
      have hm : (x,t) ∈ Cube n ×ˢ Icc (-1:ℝ) 1 := (show M = _ from symmetricColumn_eq_prod) ▸ hM'
      have ht : t = 1 := le_antisymm hm.2.2 hR.2.1
      subst t
      exact (hr _).trans (hm1 ⟨x,hR.1⟩).symm)
  have eq : R ∪ (L∪M) = longColumn n := by
    ext z
    change (z ∈ Cube n ×ˢ Icc 1 2 ∨ z ∈ Cube n ×ˢ Icc (-2) (-1) ∨ z ∈ symmetricColumn n) ↔ _
    rw [symmetricColumn_eq_prod]
    simp only [longColumn,mem_prod,mem_Icc]
    constructor
    · rintro (⟨hx,h₀,h₁⟩|⟨hx,h₀,h₁⟩|⟨hx,h₀,h₁⟩) <;> refine ⟨hx,?_,?_⟩ <;> linarith
    · rintro ⟨hx,h₀,h₁⟩
      by_cases h : 1 ≤ z.2
      · exact Or.inl ⟨hx,h,h₁⟩
      · by_cases h' : z.2 ≤ -1
        · exact Or.inr (Or.inl ⟨hx,h₀,h'⟩)
        · exact Or.inr (Or.inr ⟨hx,(not_le.1 h').le,(not_le.1 h).le⟩)
  refine ⟨v.cast eq eq,?_,?_⟩
  · intro x
    have hx : (x.val,-1) ∈ M := diskEndMem x _ (by norm_num)
    rw [PLEquiv.cast_apply,hvu _ (Or.inr hx),hum _ hx,hm0 x]
  · intro x
    have hx : (x.val,1) ∈ M := diskEndMem x _ (by norm_num)
    rw [PLEquiv.cast_apply,hvu _ (Or.inr hx),hum _ hx,hm1 x]

end TopComb.MW.LinearFrame.LML
