module

public import TopComb.MW.LML.BlockFaceSet
public import TopComb.MW.LML.BlockPrismFill

@[expose] public section

/-! # Finite base-block induction for a parametrized meridian

A prescribed block change supplies a meridian in each simplex. The horn
extension and relative meridian isotopy fill one simplex at a time. The final
concordance respects every original base block.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Geometry TauCeti
open TopComb.MW.LML.BlockHorn

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : SimplicialComplex ℝ E} {B A : Set E} {S : Set F} {p : F} {γ : E → E × F}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem prism_maps_iff (V : PLEquiv (blockPrism B S) (blockPrism B S)) (A : Set E) :
    V.MapsPair (blockPrism A S) (blockPrism A S) ↔
      ∀ z : blockPrism B S, (V.toHomeomorph z).val.1.1 ∈ A ↔ z.val.1.1 ∈ A := by
  have eq (z : blockPrism B S) : z.val ∈ blockPrism A S ↔ z.val.1.1 ∈ A :=
    ⟨fun h => h.1.1,fun h => ⟨⟨h,z.2.1.2⟩,z.2.2⟩⟩
  exact ⟨fun h z => (eq _).symm.trans ((h z).trans (eq z)),
    fun h z => (eq _).trans ((h z).trans (eq z).symm)⟩

/-- Section correction on every finite subcomplex, including the empty complex. -/
theorem exists_face_sectionMotion {m : ℕ} (hS : IsPLSphere (m+1) S) (hp : p ∈ S) (hc : 3 ≤ m+1)
    (hdim : ∀ σ ∈ K.faces, σ.card-1 ≤ m)
    (changeOn : ∀ σ ∈ K.faces, ∃ g : PLEquiv (blockCell σ ×ˢ S) (blockCell σ ×ˢ S),
      g.MapsPair (plBoundary (σ.card-1) (blockCell σ) ×ˢ S) (plBoundary (σ.card-1) (blockCell σ) ×ˢ S) ∧
      ∀ x : blockCell σ, (g.toHomeomorph ⟨(x.val,p),x.2,hp⟩).val = γ x)
    (L : Finset (Finset E)) (hL : FaceSetIn K L) :
    ∃ W : SectionMotion (blockSpace L) S p γ,
      ∀ σ ∈ L, W.map.MapsPair (blockPrism (blockCell σ) S) (blockPrism (blockCell σ) S) := by
  classical
  induction L using Finset.strongInduction with
  | H L ih =>
    by_cases hne : L.Nonempty
    swap
    · have h : L = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
      subst L
      have no : ∀ x, x ∉ blockSpace (∅ : Finset (Finset E)) := by simp [blockSpace]
      exact ⟨⟨PLEquiv.refl _,fun _ => Iff.rfl,fun _ _ => rfl,fun x hx => False.elim (no x hx),
        fun x hx => False.elim (no x hx)⟩,by simp⟩
    obtain ⟨σ,hσ,hmax⟩ := L.exists_max_image Finset.card hne
    let J := L.erase σ
    let P := blockSpace J
    let B := blockCell σ
    let D := plBoundary (σ.card-1) B
    have hsK := hL.mem σ hσ
    have hd := (blockCell_boundary hsK).2
    have inter : P ∩ B = D := hL.erase_inter hσ hmax
    have dP : D ⊆ P := inter.ge.trans inter_subset_left
    have dB : D ⊆ B := plBoundary_subset _ _
    have old {t : Finset E} (ht : t ∈ K.faces) (h : t ⊂ σ) : t ∈ J :=
      Finset.mem_erase.2 ⟨h.ne,hL.down σ hσ t ht h.le⟩
    obtain ⟨W,wm⟩ := ih J (Finset.erase_ssubset hσ) (hL.erase_max hσ hmax)
    have wd : W.map.MapsPair (blockPrism D S) (blockPrism D S) := by
      apply (prism_maps_iff _ _).2
      intro z
      rw [show (W.map.toHomeomorph z).val.1.1 ∈ D ↔ _ from hd _,show z.val.1.1 ∈ D ↔ _ from hd _]
      constructor
      · rintro ⟨t,ht,proper,hz⟩
        exact ⟨t,ht,proper,((prism_maps_iff _ _).1 (wm t (old ht proper)) z).1 hz⟩
      · rintro ⟨t,ht,proper,hz⟩
        exact ⟨t,ht,proper,((prism_maps_iff _ _).1 (wm t (old ht proper)) z).2 hz⟩
    have track (x) (hx : x ∈ D) : γ x ∈ D ×ˢ S := by
      obtain ⟨t,ht,proper,tx⟩ := (hd x).1 hx
      obtain ⟨g,_,hg⟩ := changeOn t ht
      have hz : γ x ∈ blockCell t ×ˢ S := hg ⟨x,tx⟩ ▸ (g.toHomeomorph ⟨(x,p),tx,hp⟩).2
      exact ⟨(hd _).2 ⟨t,ht,proper,hz.1⟩,hz.2⟩
    let W' := W.restrict dP wd track
    obtain ⟨g,gs,gh⟩ := changeOn σ hsK
    obtain ⟨V,vw⟩ := W'.exists_fill (hdim σ hsK) hc (blockCell_boundary hsK).1 hS hp g gs gh
    have share : W.map.MapsPair (blockPrism B S) (blockPrism B S) := by
      apply (prism_maps_iff _ _).2
      intro z
      have eqv (u : blockPrism P S) : u.val.1.1 ∈ B ↔ u.val.1.1 ∈ D :=
        ⟨fun h => inter.le ⟨u.2.1.1,h⟩,fun h => (inter.ge h).2⟩
      exact (eqv _).trans (((prism_maps_iff _ _).1 wd z).trans (eqv _).symm)
    have agree (z) (hz : z ∈ blockPrism P S) (hv : z ∈ blockPrism B S) :
        (W.map.toHomeomorph ⟨z,hz⟩).val = (V.map.toHomeomorph ⟨z,hv⟩).val := by
      let a : blockPrism D S := ⟨z,⟨inter.le ⟨hz.1.1,hv.1.1⟩,hz.1.2⟩,hz.2⟩
      exact (W.map.restrictPair_apply (prism_subset dP) (prism_subset dP) wd a).symm.trans (vw a).symm
    obtain ⟨N,nw,nv⟩ := W.exists_union V (blockSpace_poly J) (isCompactPolyhedron_convexHull_finset σ) hS.isPLManifold.1 agree share
    have join : P ∪ B = blockSpace L := blockSpace_erase_union hσ
    rw [← join]
    refine ⟨N,fun t ht => ?_⟩
    by_cases he : t = σ
    · subst t
      exact TopComb.MW.LML.mapsPair_of_extends N.map V.map (prism_subset subset_union_right) (fun z h => nv ⟨z,h⟩)
    · have hj : t ∈ J := Finset.mem_erase.2 ⟨he,ht⟩
      have sub := prism_subset (S := S) (blockCell_subset hj)
      let u := W.map.restrictPair sub sub (wm t hj)
      exact TopComb.MW.LML.mapsPair_of_extends N.map u (sub.trans (prism_subset subset_union_left))
        (fun z h => (nw ⟨z,sub h⟩).trans (W.map.restrictPair_apply sub sub (wm t hj) ⟨z,h⟩).symm)

end TopComb.MW.LinearFrame.LML
