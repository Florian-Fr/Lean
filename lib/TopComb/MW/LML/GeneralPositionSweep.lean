module

public import TopComb.MW.LML.GeneralPositionSpine
public import TopComb.Unknot.BallCollapse
public import TopComb.Unknot.LocatedBasic

@[expose] public section

/-!
# The collapse off the top wall

The free facet of each prism in the moving collar is its top at time one.
The triangulation of the seam can be chosen in advance.
-/

noncomputable section

open Set Metric Geometry TauCeti

namespace TopComb.MW.LML

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The affine parametrization of a straight collar, from its cap to its seam. -/
def stripMap (v u : F) : E × ℝ →ᵃ[ℝ] E × F :=
  (LinearMap.fst ℝ E ℝ).toAffineMap.prod
    (AffineMap.const ℝ (E × ℝ) v + ((LinearMap.snd ℝ E ℝ).smulRight (u-v)).toAffineMap)

@[simp] theorem stripMap_apply (v u : F) (z : E × ℝ) :
    stripMap v u z = (z.1, v + z.2 • (u-v)) := rfl

theorem stripMap_injective {u v : F} (h : u ≠ v) :
    Function.Injective (stripMap (E := E) v u) := by
  intro x y he
  simp only [stripMap_apply,Prod.mk.injEq] at he
  exact Prod.ext he.1 (smul_left_injective ℝ (sub_ne_zero.2 h) (add_left_cancel he.2))

theorem image_stripMap (S : Set E) (v u : F) :
    stripMap v u '' (S ×ˢ Icc 0 1) = descendingStrip S v u := by
  ext ⟨x,z⟩
  constructor
  · rintro ⟨⟨y,t⟩,⟨hy,ht⟩,he⟩
    change (y, v + t • (u-v)) = (x,z) at he
    exact ⟨(Prod.mk.inj he).1 ▸ hy,t,ht,(Prod.mk.inj he).2.symm⟩
  · rintro ⟨hx,t,ht,he⟩
    exact ⟨(x,t),⟨hx,ht⟩,Prod.ext rfl he.symm⟩

/-- The cell and the retained part of a strip prism are specified by the
same simplex. Its kept part is its bottom and the vertical sides. -/
def StripPrism (L : SimplicialComplex ℝ E) (v u : F) (B K : Set (E × F)) : Prop :=
  ∃ s ∈ L.faces, B = stripMap v u '' cell (AffineMap.const ℝ E 0) (AffineMap.const ℝ E 1) s ∧
    K = stripMap v u '' cellKept (AffineMap.const ℝ E 0) (AffineMap.const ℝ E 1) s

/-- Sweep a straight collar off its cap. Every step identifies the free top
and keeps its sides over the boundary of a simplex of the prescribed
triangulation. -/
theorem collapsesIn_straightStrip [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (L : SimplicialComplex ℝ E) (hL : L.faces.Finite) {v u : F} (hne : u ≠ v)
    {K : Set (E × F)} (hK : IsClosed K)
    (htrace : K ∩ descendingStrip L.space v u = L.space ×ˢ {v}) :
    CollapsesIn (StripPrism L v u) (K ∪ descendingStrip L.space v u) K := by
  classical
  let lo := AffineMap.const ℝ E (0 : ℝ)
  let hi := AffineMap.const ℝ E (1 : ℝ)
  let f := stripMap (E := E) v u
  let B (s : L.faces) := f '' cell lo hi s.1
  let T (s : L.faces) := f '' cellKept lo hi s.1
  have := hL.to_subtype
  have hfi := stripMap_injective (E := E) hne
  have hC (s : L.faces) : IsCollapseCell (B s) (T s) := isCollapseCell_image_cell
    (L.indep s.2) (L.nonempty_of_mem_faces s.2) (fun _ _ => zero_le_one) (fun _ _ => zero_lt_one) f hfi.injOn
  have hstrip (s : L.faces) {q : E × ℝ} (hq : q ∈ cell lo hi s.1) :
      f q ∈ descendingStrip L.space v u := (image_stripMap _ _ _).subset
        ⟨q,⟨L.convexHull_subset_space s.2 hq.1,hq.2⟩,rfl⟩
  have hfloor {x : E} (hx : x ∈ L.space) : (x,v) ∈ K :=
    ((htrace.symm ▸ show (x,v) ∈ L.space ×ˢ {v} from ⟨hx,rfl⟩) : _ ∈ K ∩ _).1
  have hpr := collapsesIn_iUnion_cells (D := StripPrism L v u) B T (fun s => s.1.card) hC
    (fun s => (⟨s.1,s.2,rfl,rfl⟩ : StripPrism L v u (B s) (T s))) hK ?_ ?_ ?_
  · convert hpr using 1
    congr 1
    apply Subset.antisymm
    · intro q hq
      obtain ⟨z,hz,rfl⟩ := (image_stripMap L.space v u).symm.subset hq
      obtain ⟨s,hs,hxs⟩ := SimplicialComplex.mem_space_iff.1 hz.1
      exact mem_iUnion.2 ⟨⟨s,hs⟩,z,⟨hxs,hz.2⟩,rfl⟩
    · rintro q hq
      obtain ⟨s,z,hz,rfl⟩ := mem_iUnion.1 hq
      exact hstrip s hz
  · rintro s p ⟨q,⟨hq,he|hno⟩,rfl⟩
    · left
      change q.2 = 0 at he
      simpa [f,he] using hfloor (L.convexHull_subset_space s.2 hq.1)
    · right
      obtain ⟨t,ht,hqt⟩ := (not_mem_openFace_iff hq.1).1 hno
      have hne' : t.Nonempty := Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨_,hqt⟩)
      exact mem_iUnion₂.2 ⟨⟨t,L.down_closed s.2 ht.le hne'⟩,Finset.card_lt_card ht,q,⟨hqt,hq.2⟩,rfl⟩
  · intro s t hts hcard
    apply eq_empty_iff_forall_notMem.2
    rintro p ⟨⟨⟨q,hq,rfl⟩,hn⟩,⟨q',hq',he⟩⟩
    have he' : q' = q := hfi he
    subst q'
    have hopen : q.1 ∈ openHull s.1 := by
      by_contra h
      exact hn ⟨q,⟨hq,Or.inr h⟩,rfl⟩
    have hsub := subset_of_openFace_inter s.2 t.2 hopen hq'.1
    exact hts (Subtype.ext (Finset.eq_of_subset_of_card_le hsub hcard).symm)
  · intro s
    apply eq_empty_iff_forall_notMem.2
    rintro p ⟨⟨⟨q,hq,rfl⟩,hn⟩,hfk⟩
    have hfv := ((htrace ▸ show f q ∈ K ∩ descendingStrip L.space v u from ⟨hfk,hstrip s hq⟩) :
      f q ∈ L.space ×ˢ {v}).2
    have he : f q = f (q.1,0) := Prod.ext rfl (by simpa [f] using (mem_singleton_iff.1 hfv))
    exact hn ⟨q,⟨hq, Or.inl (congrArg Prod.snd (hfi he))⟩,rfl⟩

end TopComb.MW.LML
