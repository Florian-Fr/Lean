import HananiTutteGenusThree.CorollaryDefs
import HananiTutteGenusThree.UpperEmbeds

/-!
# From an embedding drawing of `K_k` to a topological embedding of its graph complex

This is the construction of `UpperEmbeds` for the disjoint union `K_k`: the half-edge of a dart
of the realization `graphComplex kkTail kkEdge` is sent to the corresponding half of the arc of
its edge. For a drawing in which distinct edges meet only at common ends, the map is continuous
and injective.
-/

namespace HananiTutteGenusThree.Corollary

open HananiTutteGenusThree.Grid HananiTutteGenusThree.Ribbon HananiTutteGenusThree.Upper Set
open TopComb.Nerve AbstractSimplicialComplex PreAbstractSimplicialComplex

set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {k : ℕ}

local notation "GC" => graphComplex (kkTail : KkDart k → KkVertex k) (kkEdge : KkDart k → KkEdge k)
local notation "GW" => KkVertex k ⊕ KkEdge k

/-- The closed half-edge of a dart. -/
def kkCellOf (d : KkDart k) : Set (Poly GC) :=
  {x | ∀ w, w ≠ (.inl (kkTail d) : GW) → w ≠ .inr (kkEdge d) → x.val.val w = 0}

theorem kk_exists_cell (x : Poly GC) : ∃ d, x ∈ kkCellOf d := by
  have hx : x.val.val.support ∈ GC := x.prop
  obtain ⟨-,q,⟨d,rfl⟩,hsub⟩ := TopComb.Nerve.mem_generated.1 hx
  refine ⟨d,fun w h1 h2 => ?_⟩
  apply Finsupp.notMem_support_iff.1
  intro hw
  have := hsub hw
  simp only [Finset.mem_insert,Finset.mem_singleton] at this
  rcases this with h|h
  · exact h1 h
  · exact h2 h

theorem kk_isClosed_cellOf (d : KkDart k) : IsClosed (kkCellOf d) := by
  have hc : ∀ w : GW, Continuous fun x : Poly GC => x.val.val w :=
    fun w => (continuous_apply w).comp (coord_closedEmbedding GC).continuous
  have : kkCellOf d = ⋂ w : GW, ⋂ (_ : w ≠ .inl (kkTail d)), ⋂ (_ : w ≠ .inr (kkEdge d)),
      {x : Poly GC | x.val.val w = 0} := by
    ext x; simp [kkCellOf]
  rw [this]
  exact isClosed_iInter fun w => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_eq (hc w) continuous_const

/-- The coordinate of a point at the midpoint of the edge of a dart. -/
def kkTco (d : KkDart k) (x : Poly GC) : ℝ := x.val.val (.inr (kkEdge d))

theorem kk_tail_ne_edge (d : KkDart k) : (.inl (kkTail d) : GW) ≠ .inr (kkEdge d) := by simp

theorem kk_cell_coords {d : KkDart k} {x : Poly GC} (hx : x ∈ kkCellOf d) :
    x.val.val = Finsupp.single (.inl (kkTail d)) (1 - kkTco d x) +
      Finsupp.single (.inr (kkEdge d)) (kkTco d x) := by
  have hsub : x.val.val.support ⊆ {.inl (kkTail d),.inr (kkEdge d)} := by
    intro w hw
    by_contra hh
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hh
    exact Finsupp.mem_support_iff.1 hw (hx w hh.1 hh.2)
  have hs := Realization.sum_eq_one _ x.val
  rw [Finsupp.sum_of_support_subset _ hsub _ (fun _ _ => rfl),
    Finset.sum_pair (kk_tail_ne_edge d)] at hs
  ext w
  simp only [Finsupp.add_apply,Finsupp.single_apply,kkTco]
  by_cases h1 : (.inl (kkTail d) : GW) = w
  · subst h1; simp; linarith
  by_cases h2 : (.inr (kkEdge d) : GW) = w
  · subst h2; simp
  simp only [h1,h2,ite_false,add_zero]
  exact hx w (Ne.symm h1) (Ne.symm h2)

theorem kk_tco_mem {d : KkDart k} (x : Poly GC) : kkTco d x ∈ Icc (0:ℝ) 1 :=
  ⟨Realization.nonneg _ x.val _,Realization.le_one _ x.val _⟩

/-- The parameter on the arc of the edge of a dart. -/
noncomputable def kkParamOf (d : KkDart k) (x : Poly GC) : unitInterval :=
  projIcc 0 1 zero_le_one (if d.2.2 then 1 - kkTco d x / 2 else kkTco d x / 2)

theorem kkParamOf_val (d : KkDart k) (x : Poly GC) :
    (kkParamOf d x : ℝ) = if d.2.2 then 1 - kkTco d x / 2 else kkTco d x / 2 := by
  have h := kk_tco_mem (d := d) x
  unfold kkParamOf
  rw [projIcc_of_mem]
  split_ifs <;> constructor <;> linarith [h.1,h.2]

variable {X : Type} [TopologicalSpace X] (Dr : KkDrawing k X)

/-- The map on the half-edge of a dart. -/
noncomputable def kkHalfMap (d : KkDart k) (x : Poly GC) : X := Dr.arc (kkEdge d) (kkParamOf d x)

theorem continuous_kkHalfMap (d : KkDart k) : Continuous (kkHalfMap Dr d) := by
  have hc : Continuous fun x : Poly GC => kkTco d x :=
    (continuous_apply _).comp (coord_closedEmbedding GC).continuous
  unfold kkHalfMap kkParamOf
  apply (Dr.arc (kkEdge d)).continuous.comp
  apply continuous_projIcc.comp
  split_ifs
  · exact continuous_const.sub (hc.div_const 2)
  · exact hc.div_const 2

theorem kkHalfMap_zero (d : KkDart k) (x : Poly GC) (h : kkTco d x = 0) :
    kkHalfMap Dr d x = Dr.site (kkTail d) := by
  obtain ⟨i,e,b⟩ := d
  have hp : (kkParamOf (i,e,b) x : ℝ) = if b then 1 else 0 := by
    rw [kkParamOf_val,h]; simp
  cases b
  · have : kkParamOf (i,e,false) x = 0 := Subtype.ext (by rw [hp]; rfl)
    unfold kkHalfMap; rw [this,Dr.arc_zero]; rfl
  · have : kkParamOf (i,e,true) x = 1 := Subtype.ext (by rw [hp]; rfl)
    unfold kkHalfMap; rw [this,Dr.arc_one]; rfl

theorem kkHalfMap_agree {d d' : KkDart k} {x : Poly GC} (hd : x ∈ kkCellOf d)
    (hd' : x ∈ kkCellOf d') : kkHalfMap Dr d x = kkHalfMap Dr d' x := by
  have c := kk_cell_coords hd
  by_cases he : kkEdge d = kkEdge d'
  · obtain ⟨i,e,b⟩ := d
    obtain ⟨i',e',b'⟩ := d'
    simp only [kkEdge,Prod.mk.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    by_cases hb : b = b'
    · subst hb; rfl
    · -- opposite darts of one edge: the point is the midpoint
      have htne : kkTail (i,e,b) ≠ kkTail (i,e,b') := by
        have := K_tail_rev_ne (e,b)
        have hb' : b' = !b := by cases b <;> cases b' <;> simp_all
        subst hb'
        exact fun h => this (congrArg Prod.snd h).symm
      have h0 : x.val.val (.inl (kkTail (i,e,b))) = 0 :=
        hd' _ (by simpa using htne) (by simp)
      have h1 := congrArg (fun f => f (.inl (kkTail (i,e,b)))) c
      simp only [Finsupp.add_apply,Finsupp.single_apply,ite_true,reduceCtorEq,ite_false,
        add_zero] at h1
      have ht : kkTco (i,e,b) x = 1 := by linarith
      have ht' : kkTco (i,e,b') x = 1 := ht
      have hp : kkParamOf (i,e,b) x = kkParamOf (i,e,b') x := by
        apply Subtype.ext
        rw [kkParamOf_val,kkParamOf_val,ht,ht']
        cases b <;> cases b' <;> simp_all <;> norm_num
      unfold kkHalfMap; rw [hp]; rfl
  · -- different edges: the point is a common vertex
    have h0 : kkTco d x = 0 := hd' _ (by simp) (by simpa using he)
    have h0' : kkTco d' x = 0 := hd _ (by simp) (by simpa using Ne.symm he)
    have h1 := congrArg (fun f => f (.inl (kkTail d))) c
    simp only [Finsupp.add_apply,Finsupp.single_apply,ite_true,reduceCtorEq,ite_false,
      add_zero,h0,sub_zero] at h1
    have htt : kkTail d = kkTail d' := by
      by_contra hne
      have := hd' (.inl (kkTail d)) (by simpa using hne) (by simp)
      rw [h1] at this
      norm_num at this
    rw [kkHalfMap_zero Dr d x h0,kkHalfMap_zero Dr d' x h0',htt]

/-- The map of the graph complex of `K_k` into the space of the drawing. -/
noncomputable def kkGraphMap (x : Poly GC) : X :=
  kkHalfMap Dr (Classical.choose (kk_exists_cell x)) x

theorem kkGraphMap_eq {d : KkDart k} {x : Poly GC} (hd : x ∈ kkCellOf d) :
    kkGraphMap Dr x = kkHalfMap Dr d x :=
  kkHalfMap_agree Dr (Classical.choose_spec (kk_exists_cell x)) hd

theorem continuous_kkGraphMap : Continuous (kkGraphMap Dr) := by
  apply (locallyFinite_of_finite kkCellOf).continuous
  · ext x; simp only [mem_iUnion,mem_univ,iff_true]; exact kk_exists_cell x
  · exact kk_isClosed_cellOf
  · intro d
    exact (continuous_kkHalfMap Dr d).continuousOn.congr fun x hx => kkGraphMap_eq Dr hx

theorem kk_poly_eq_of_coords {x y : Poly GC} (h : x.val.val = y.val.val) : x = y :=
  Subtype.ext (Subtype.ext h)

/-- The arc of an edge meets a vertex point only at its ends. -/
theorem kk_arc_eq_site (e : KkEdge k) (t : unitInterval) (v : KkVertex k)
    (h : Dr.arc e t = Dr.site v) :
    (t = 0 ∧ v = (kkEnds e).1) ∨ (t = 1 ∧ v = (kkEnds e).2) := by
  rcases Dr.arc_vertex e v t h with rfl|rfl
  · left; refine ⟨(Dr.arc_embedding e).injective (h.trans (Dr.arc_zero e).symm),rfl⟩
  · right; refine ⟨(Dr.arc_embedding e).injective (h.trans (Dr.arc_one e).symm),rfl⟩

theorem kkGraphMap_injective (hemb : Dr.IsEmbedding) : Function.Injective (kkGraphMap Dr) := by
  intro x y hxy
  obtain ⟨d,hd⟩ := kk_exists_cell x
  obtain ⟨d',hd'⟩ := kk_exists_cell y
  rw [kkGraphMap_eq Dr hd,kkGraphMap_eq Dr hd'] at hxy
  have cx := kk_cell_coords hd
  have cy := kk_cell_coords hd'
  have tx := kk_tco_mem (d := d) x
  have ty := kk_tco_mem (d := d') y
  -- a point of a half-edge mapped to a vertex point is the vertex
  have atVertex : ∀ (d : KkDart k) (x : Poly GC) (v : KkVertex k),
      kkHalfMap Dr d x = Dr.site v → kkTco d x = 0 ∧ v = kkTail d := by
    intro d x v h
    obtain ⟨hm1,hm2⟩ := kk_tco_mem (d := d) x
    rcases kk_arc_eq_site Dr (kkEdge d) _ v h with ⟨h0,hv⟩|⟨h1,hv⟩
    · have := congrArg Subtype.val h0
      rw [kkParamOf_val] at this
      obtain ⟨i,e,b⟩ := d
      cases b
      · simp at this; refine ⟨by linarith,?_⟩; rw [hv]; rfl
      · simp at this; linarith
    · have := congrArg Subtype.val h1
      rw [kkParamOf_val] at this
      obtain ⟨i,e,b⟩ := d
      cases b
      · simp at this; linarith
      · simp at this; refine ⟨by linarith,?_⟩; rw [hv]; rfl
  by_cases he : kkEdge d = kkEdge d'
  · obtain ⟨i,e,b⟩ := d
    obtain ⟨i',e',b'⟩ := d'
    simp only [kkEdge,Prod.mk.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    have hp := (Dr.arc_embedding (i,e)).injective hxy
    have hv := congrArg Subtype.val hp
    rw [kkParamOf_val,kkParamOf_val] at hv
    apply kk_poly_eq_of_coords
    rw [cx,cy]
    by_cases hb : b = b'
    · subst hb
      have ht : kkTco (i,e,b) x = kkTco (i,e,b) y := by cases b <;> simp at hv <;> linarith
      rw [ht]
    · have hb' : b' = !b := by cases b <;> cases b' <;> simp_all
      subst hb'
      obtain ⟨tx1,tx2⟩ := tx
      obtain ⟨ty1,ty2⟩ := ty
      have ht : kkTco (i,e,b) x = 1 ∧ kkTco (i,e,!b) y = 1 := by
        cases b <;> simp only [Bool.not_false,Bool.not_true] at hv ty1 ty2 ⊢ <;> simp at hv <;>
          constructor <;> linarith
      rw [ht.1,ht.2]
      simp [kkTco,kkEdge]
  · -- different edges meet only at common ends
    have hcommon := hemb (kkEdge d) (kkEdge d') he
    have hmem : kkHalfMap Dr d x ∈ range (Dr.arc (kkEdge d)) ∩ range (Dr.arc (kkEdge d')) :=
      ⟨⟨_,rfl⟩,by rw [hxy]; exact ⟨_,rfl⟩⟩
    rw [hcommon] at hmem
    obtain ⟨v,-,hv⟩ := hmem
    obtain ⟨h0,hvx⟩ := atVertex d x v hv.symm
    obtain ⟨h0',hvy⟩ := atVertex d' y v (hxy ▸ hv.symm)
    apply kk_poly_eq_of_coords
    rw [cx,cy,h0,h0',← hvx,← hvy]
    simp [kkTco]

/-- **An embedding drawing of `K_k` gives a topological embedding of its graph complex.** -/
theorem kk_embedsIn_of_drawing (hemb : Dr.IsEmbedding) :
    ∃ f : Poly GC → X, Continuous f ∧ Function.Injective f :=
  ⟨kkGraphMap Dr,continuous_kkGraphMap Dr,kkGraphMap_injective Dr hemb⟩

/-- An embedding drawing of `K_k` on the closed orientable surface of genus `g` is a topological
embedding of `K_k` there. -/
theorem kk_embedsInOrientable_of_drawing {g : ℕ} (Dr : KkDrawing k (OrientableSurface g))
    (hemb : Dr.IsEmbedding) :
    EmbedsInOrientable (kkTail : KkDart k → KkVertex k) (kkEdge : KkDart k → KkEdge k) g :=
  kk_embedsIn_of_drawing Dr hemb

end HananiTutteGenusThree.Corollary
