module

public import TopComb.MW.LML.BlockPrismInduction
public import TopComb.MW.LML.BlockFraming

@[expose] public section

/-! # A pole-straightening concordance for the corner of a genuine block change -/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric Geometry TauCeti Module

local notation "V" => fun n : ℕ => Fin n → ℝ

/-- Simultaneously straighten the pole on all base blocks. The displayed
triangulation witnesses the original change, and is retained by the concordance. -/
theorem exists_block_corner_motion {k n : ℕ} (hd : k+1 ≤ n) (hc : 3 ≤ n+1)
    (δ : BlockRim k (n+2)) (p : CubeBd (n+2)) (K : SimplicialComplex ℝ (V (k+1)))
    (tri : Triangulates K (CubeBd (k+1)))
    (blocks : ∀ σ ∈ K.faces, δ.val.MapsPair (blockCell σ ×ˢ Cube (n+2)) (blockCell σ ×ˢ Cube (n+2))) :
    ∃ (γ : V (k+1) → V (k+1) × V (n+2)) (W : SectionMotion (CubeBd (k+1)) (CubeBd (n+2)) p.val γ),
      (∀ x : CubeBd (k+1), γ x = (δ.val.toHomeomorph ⟨(x.val,p.val),x.2,sphere_subset_closedBall p.2⟩).val) ∧
      ∀ σ ∈ K.faces, W.map.MapsPair (blockPrism (blockCell σ) (CubeBd (n+2))) (blockPrism (blockCell σ) (CubeBd (n+2))) := by
  classical
  let S := CubeBd (n+2)
  let P := CubeBd (k+1)
  let γ (x : V (k+1)) := if h : x ∈ P then (δ.val.toHomeomorph ⟨(x,p.val),h,sphere_subset_closedBall p.2⟩).val else (x,p.val)
  have onpole (x : P) : γ x = (δ.val.toHomeomorph ⟨(x.val,p.val),x.2,sphere_subset_closedBall p.2⟩).val := dite_eq_left x.2
  have dim (σ : Finset (V (k+1))) (h : σ ∈ K.faces) : σ.card-1 ≤ n := by
    have bound := (K.indep h).card_le_finrank_succ
    have le := Submodule.finrank_le (vectorSpan ℝ (range ((↑) : σ → V (k+1))))
    simp only [Fintype.card_coe] at bound
    simp only [finrank_pi,Fintype.card_fin] at le
    omega
  have subP (σ : Finset (V (k+1))) (hσ : σ ∈ K.faces) : blockCell σ ⊆ P :=
    (K.convexHull_subset_space hσ).trans tri.2.le
  have bx (σ : Finset (V (k+1))) (hσ : σ ∈ K.faces) (z : diskRim k (n+2)) :
      (δ.val.toHomeomorph z).val.1 ∈ blockCell σ ↔ z.val.1 ∈ blockCell σ :=
    (and_iff_left (δ.val.toHomeomorph z).2.2).symm.trans ((blocks σ hσ z).trans (and_iff_left z.2.2))
  have oncell (σ : Finset (V (k+1))) (hσ : σ ∈ K.faces) :
      ∃ g : PLEquiv (blockCell σ ×ˢ S) (blockCell σ ×ˢ S),
        g.MapsPair (plBoundary (σ.card-1) (blockCell σ) ×ˢ S) (plBoundary (σ.card-1) (blockCell σ) ×ˢ S) ∧
        ∀ x : blockCell σ, (g.toHomeomorph ⟨(x.val,p.val),x.2,p.2⟩).val = γ x := by
    let D := blockCell σ ×ˢ S
    have incl : D ⊆ diskRim k (n+2) := fun _ h => ⟨subP σ hσ h.1,sphere_subset_closedBall h.2⟩
    have cs (z : diskRim k (n+2)) : (δ.val.toHomeomorph z).val.2 ∈ S ↔ z.val.2 ∈ S :=
      (and_iff_right (δ.val.toHomeomorph z).2.1).symm.trans ((δ.property.side z).trans (and_iff_right z.2.1))
    have mark : δ.val.MapsPair D D := fun z => (bx σ hσ z).and (cs z)
    let g := δ.val.restrictPair incl incl mark
    have form (z : D) : (g.toHomeomorph z).val = (δ.val.toHomeomorph ⟨z.val,incl z.2⟩).val :=
      δ.val.restrictPair_apply incl incl mark z
    have subg (τ : Finset (V (k+1))) (ht : τ ∈ K.faces) (z : D) : (g.toHomeomorph z).val.1 ∈ blockCell τ ↔
        z.val.1 ∈ blockCell τ := by rw [form];exact bx τ ht _
    refine ⟨g,fun z => ?_,fun x => (form _).trans (onpole ⟨x.val,subP σ hσ x.2⟩).symm⟩
    have bd := (blockCell_boundary hσ).2
    refine (and_iff_left (g.toHomeomorph z).2.2).trans (Iff.trans ?_ (and_iff_left z.2.2).symm)
    rw [bd,bd]
    constructor
    · rintro ⟨t,ht,h,hz⟩
      exact ⟨t,ht,h,(subg t ht z).1 hz⟩
    · rintro ⟨t,ht,h,hz⟩
      exact ⟨t,ht,h,(subg t ht z).2 hz⟩
  let L := tri.1.toFinset
  have good : FaceSetIn K L := ⟨fun _ h => tri.1.mem_toFinset.1 h,fun _ _ _ h _ => tri.1.mem_toFinset.2 h⟩
  have space : blockSpace L = P := by
    refine (Set.ext (fun x => ?_)).trans tri.2
    constructor
    · intro h
      obtain ⟨t,ht,hx⟩ := mem_iUnion₂.1 h
      exact SimplicialComplex.mem_space_iff.2 ⟨t,tri.1.mem_toFinset.1 ht,hx⟩
    · intro h
      obtain ⟨t,ht,hx⟩ := SimplicialComplex.mem_space_iff.1 h
      exact blockCell_subset (tri.1.mem_toFinset.2 ht) hx
  have hw := exists_face_sectionMotion (isPLSphere_sphere (n+1)) p.2 hc dim oncell L good
  rw [space] at hw
  obtain ⟨W,wm⟩ := hw
  exact ⟨γ,W,onpole,fun t ht => wm t (tri.1.mem_toFinset.2 ht)⟩

end TopComb.MW.LinearFrame.LML
