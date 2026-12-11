module

public import TopComb.MW.LML.BlockPrismHorn
public import TopComb.MW.LML.BlockSectionMove

@[expose] public section

/-! # Extending the corrected section over a simplex relative to its boundary -/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set TauCeti
open TopComb.MW.LML.BlockHorn

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {d m : ℕ} {B : Set E} {S : Set F} {p : F} {γ : E → E × F}

private def flipPrism (z : (E × ℝ) × F) : (E × F) × ℝ := ((z.1.1,z.2),z.1.2)
private def unflipPrism (z : (E × F) × ℝ) : (E × ℝ) × F := ((z.1.1,z.2),z.1.2)

private theorem straighten_prism_section (hlt : d ≤ m) (hc : 3 ≤ m+1)
    (hB : IsPLBallE d B) (hS : IsPLSphere (m+1) S) (hp : p ∈ S)
    (g : PLEquiv (B ×ˢ S) (B ×ˢ S))
    (side : g.MapsPair (plBoundary d B ×ˢ S) (plBoundary d B ×ˢ S))
    (fixed : ∀ x : B, x.val ∈ plBoundary d B → (g.toHomeomorph ⟨(x.val,p),x.2,hp⟩).val = (x.val,p)) :
    ∃ K : PLEquiv (blockPrism B S) (blockPrism B S),
      (∀ z : blockPrism B S, (K.toHomeomorph z).val.1.2 = z.val.1.2) ∧
      (∀ z : blockPrism B S, z.val.1.2 = 0 → K.toHomeomorph z = z) ∧
      (∀ z : blockPrism B S, z.val.1.1 ∈ plBoundary d B → K.toHomeomorph z = z) ∧
      ∀ x : B, let u := g.toHomeomorph ⟨(x.val,p),x.2,hp⟩
        (K.toHomeomorph ⟨atPrismTop u.val,atPrismTop_mem u.2⟩).val = atPrismTop (x.val,p) := by
  obtain ⟨a,ht,h₀,hb,h₁⟩ := exists_straighten_block_section hlt hc hB hS hp g side fixed
  obtain ⟨s,sf⟩ := TopComb.MW.LML.BlockHorn.exists_swap B times S
  have inv (w : (B ×ˢ S) ×ˢ times) : (s.toHomeomorph.symm w).val = unflipPrism w.val := by
    obtain ⟨z,rfl⟩ := s.toHomeomorph.surjective w
    rw [Homeomorph.symm_apply_apply,sf];rfl
  let K := s.trans (a.trans s.symm)
  have form (z : blockPrism B S) : (K.toHomeomorph z).val = unflipPrism (a.toHomeomorph (s.toHomeomorph z)).val :=
    inv _
  have eqif (z : blockPrism B S) (h : a.toHomeomorph (s.toHomeomorph z) = s.toHomeomorph z) : K.toHomeomorph z = z := by
    exact (congrArg s.toHomeomorph.symm h).trans (s.toHomeomorph.symm_apply_apply z)
  refine ⟨K,fun z => ?_,fun z h => eqif z (h₀ _ ((congrArg Prod.snd (sf z)).trans h)),
    fun z h => eqif z (hb _ ((congrArg (fun w => w.1.1) (sf z)) ▸ h)),fun x => ?_⟩
  · exact (congrArg (fun z => z.1.2) (form z)).trans ((ht _).trans (congrArg Prod.snd (sf z)))
  · let u := g.toHomeomorph ⟨(x.val,p),x.2,hp⟩
    let z : blockPrism B S := ⟨atPrismTop u.val,atPrismTop_mem u.2⟩
    have ez : s.toHomeomorph z = ⟨(u.val,1),u.2,zero_le_one,le_rfl⟩ := Subtype.ext (sf z)
    have et : (a.toHomeomorph (s.toHomeomorph z)).val = ((x.val,p),1) :=
      Prod.ext ((congrArg (fun z => (a.toHomeomorph z).val.1) ez).trans (h₁ x))
        ((ht _).trans (show (s.toHomeomorph z).val.2 = (1:ℝ) from congrArg (fun w : (E × F) × ℝ => w.2) (sf z)))
    exact (form z).trans (congrArg unflipPrism et)

/-- Extend a boundary section motion over a single simplex. The restriction to its
entire wall is exactly the prescribed concordance. -/
theorem SectionMotion.exists_fill (W : SectionMotion (plBoundary d B) S p γ)
    (hlt : d ≤ m) (hc : 3 ≤ m+1) (hB : IsPLBallE d B) (hS : IsPLSphere (m+1) S) (hp : p ∈ S)
    (g : PLEquiv (B ×ˢ S) (B ×ˢ S))
    (side : g.MapsPair (plBoundary d B ×ˢ S) (plBoundary d B ×ˢ S))
    (onp : ∀ x : B, (g.toHomeomorph ⟨(x.val,p),x.2,hp⟩).val = γ x) :
    ∃ U : SectionMotion B S p γ, ∀ z : blockPrism (plBoundary d B) S,
      (U.map.toHomeomorph ⟨z.val,prism_subset (plBoundary_subset _ _) z.2⟩).val = (W.map.toHomeomorph z).val := by
  obtain ⟨V,vt,v₀,vw⟩ := exists_extend_block_wall hB hS.isPLManifold.1 W
  obtain ⟨t,tf⟩ := exists_block_top V vt
  have vmark := TopComb.MW.LML.mapsPair_of_extends V W.map (prism_subset (plBoundary_subset _ _)) (fun z h => vw ⟨z,h⟩)
  have tmark : t.MapsPair (plBoundary d B ×ˢ S) (plBoundary d B ×ˢ S) := by
    intro x
    have h := vmark ⟨atPrismTop x.val,atPrismTop_mem x.2⟩
    rw [tf x] at h
    have eq (y : B ×ˢ S) : atPrismTop y.val ∈ blockPrism (plBoundary d B) S ↔ y.val ∈ plBoundary d B ×ˢ S :=
      ⟨fun hy => ⟨hy.1.1,hy.2⟩,atPrismTop_mem⟩
    exact (eq _).symm.trans (h.trans (eq x))
  let b := g.trans t
  have bs : b.MapsPair (plBoundary d B ×ˢ S) (plBoundary d B ×ˢ S) := fun z => (tmark _).trans (side z)
  have tr (x) (hx : x ∈ B) : γ x ∈ B ×ˢ S := onp ⟨x,hx⟩ ▸ (g.toHomeomorph ⟨(x,p),hx,hp⟩).2
  have bt (x : B) : (V.toHomeomorph ⟨atPrismTop (γ x),atPrismTop_mem (tr x x.2)⟩).val =
      atPrismTop (b.toHomeomorph ⟨(x.val,p),x.2,hp⟩).val := by
    let z := g.toHomeomorph ⟨(x.val,p),x.2,hp⟩
    have h : (⟨atPrismTop (γ x),atPrismTop_mem (tr x x.2)⟩ : blockPrism B S) =
      ⟨atPrismTop z.val,atPrismTop_mem z.2⟩ := Subtype.ext (congrArg atPrismTop (onp x).symm)
    exact (congrArg (fun z => (V.toHomeomorph z).val) h).trans (tf z)
  have fixed (x : B) (hx : x.val ∈ plBoundary d B) : (b.toHomeomorph ⟨(x.val,p),x.2,hp⟩).val = (x.val,p) := by
    let w : blockPrism (plBoundary d B) S := ⟨atPrismTop (γ x),atPrismTop_mem (W.track x hx)⟩
    exact congrArg (fun z => (z.1.1,z.2)) ((bt x).symm.trans ((vw w).trans (W.section_top x hx)))
  obtain ⟨a,ah,a₀,ab,ap⟩ := straighten_prism_section hlt hc hB hS hp b bs fixed
  let U := V.trans a
  refine ⟨⟨U,fun z => ?_,fun z h => ?_,tr,fun x hx => ?_⟩,fun z => ?_⟩
  · change (a.toHomeomorph (V.toHomeomorph z)).val.1.2 = 1 ↔ _
    rw [ah,vt]
  · change a.toHomeomorph (V.toHomeomorph z) = z
    rw [v₀ z h,a₀ z h]
  · let y : B := ⟨x,hx⟩
    let z : blockPrism B S := ⟨atPrismTop (γ x),atPrismTop_mem (tr x hx)⟩
    let v := b.toHomeomorph ⟨(x,p),hx,hp⟩
    have e : V.toHomeomorph z = ⟨atPrismTop v.val,atPrismTop_mem v.2⟩ := Subtype.ext (bt y)
    exact (congrArg (fun z => (a.toHomeomorph z).val) e).trans (ap y)
  · let y : blockPrism B S := ⟨z.val,prism_subset (plBoundary_subset _ _) z.2⟩
    have mark := (vmark y).2 z.2
    exact (congrArg Subtype.val (ab (V.toHomeomorph y) mark.1.1)).trans (vw z)

end TopComb.MW.LinearFrame.LML
