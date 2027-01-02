import HananiTutteGenusThree.UpperMain
import HananiTutteGenusThree.LowerGenus

/-!
# From an embedding drawing to a topological embedding of the graph complex

The topological realization `graphComplex tail Prod.fst` of `K` (the barycentric subdivision:
a segment from each vertex to the midpoint of each incident edge) is mapped into a space
carrying a drawing of `K` in which distinct edges meet only at common ends: the half-edge of a
dart is sent to the corresponding half of the arc of its edge. The map is continuous and
injective. Consequently `K` embeds in the closed orientable surface of genus four in the sense
of `EmbedsInOrientable`.
-/

namespace HananiTutteGenusThree.Upper

open HananiTutteGenusThree.Grid HananiTutteGenusThree.Ribbon Set
open TopComb.Nerve AbstractSimplicialComplex PreAbstractSimplicialComplex

set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

local notation "GC" => graphComplex (tail : Dart → KVertex) (Prod.fst : Dart → KEdge)
local notation "GW" => KVertex ⊕ KEdge

/-- The closed half-edge of a dart. -/
def cellOf (d : Dart) : Set (Poly GC) :=
  {x | ∀ w, w ≠ (.inl (tail d) : GW) → w ≠ .inr d.1 → x.val.val w = 0}

theorem exists_cell (x : Poly GC) : ∃ d, x ∈ cellOf d := by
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

theorem isClosed_cellOf (d : Dart) : IsClosed (cellOf d) := by
  have hc : ∀ w : GW, Continuous fun x : Poly GC => x.val.val w :=
    fun w => (continuous_apply w).comp (coord_closedEmbedding GC).continuous
  have : cellOf d = ⋂ w : GW, ⋂ (_ : w ≠ .inl (tail d)), ⋂ (_ : w ≠ .inr d.1),
      {x : Poly GC | x.val.val w = 0} := by
    ext x; simp [cellOf]
  rw [this]
  exact isClosed_iInter fun w => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_eq (hc w) continuous_const

/-- The coordinate of a point at the midpoint of the edge of a dart. -/
def tco (d : Dart) (x : Poly GC) : ℝ := x.val.val (.inr d.1)

theorem tail_ne_edge (d : Dart) : (.inl (tail d) : GW) ≠ .inr d.1 := by simp

theorem cell_coords {d : Dart} {x : Poly GC} (hx : x ∈ cellOf d) :
    x.val.val = Finsupp.single (.inl (tail d)) (1 - tco d x) +
      Finsupp.single (.inr d.1) (tco d x) := by
  have hsub : x.val.val.support ⊆ {.inl (tail d),.inr d.1} := by
    intro w hw
    by_contra hh
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hh
    exact Finsupp.mem_support_iff.1 hw (hx w hh.1 hh.2)
  have hs := Realization.sum_eq_one _ x.val
  rw [Finsupp.sum_of_support_subset _ hsub _ (fun _ _ => rfl),
    Finset.sum_pair (tail_ne_edge d)] at hs
  ext w
  simp only [Finsupp.add_apply,Finsupp.single_apply,tco]
  by_cases h1 : (.inl (tail d) : GW) = w
  · subst h1; simp; linarith
  by_cases h2 : (.inr d.1 : GW) = w
  · subst h2; simp
  simp only [h1,h2,ite_false,add_zero]
  exact hx w (Ne.symm h1) (Ne.symm h2)

theorem tco_mem {d : Dart} (x : Poly GC) : tco d x ∈ Icc (0:ℝ) 1 :=
  ⟨Realization.nonneg _ x.val _,Realization.le_one _ x.val _⟩

/-- The parameter on the arc of the edge of a dart. -/
noncomputable def paramOf (d : Dart) (x : Poly GC) : unitInterval :=
  projIcc 0 1 zero_le_one (if d.2 then 1 - tco d x / 2 else tco d x / 2)

theorem paramOf_val (d : Dart) (x : Poly GC) :
    (paramOf d x : ℝ) = if d.2 then 1 - tco d x / 2 else tco d x / 2 := by
  have h := tco_mem (d := d) x
  unfold paramOf
  rw [projIcc_of_mem]
  split_ifs <;> constructor <;> linarith [h.1,h.2]

variable {X : Type} [TopologicalSpace X] (Dr : KDrawing X)

/-- The map on the half-edge of a dart. -/
noncomputable def halfMap (d : Dart) (x : Poly GC) : X := Dr.arc d.1 (paramOf d x)

theorem continuous_halfMap (d : Dart) : Continuous (halfMap Dr d) := by
  have hc : Continuous fun x : Poly GC => tco d x :=
    (continuous_apply _).comp (coord_closedEmbedding GC).continuous
  unfold halfMap paramOf
  apply (Dr.arc d.1).continuous.comp
  apply continuous_projIcc.comp
  split_ifs
  · exact continuous_const.sub (hc.div_const 2)
  · exact hc.div_const 2

theorem halfMap_zero (d : Dart) (x : Poly GC) (h : tco d x = 0) :
    halfMap Dr d x = Dr.site (tail d) := by
  obtain ⟨e,b⟩ := d
  have hp : (paramOf (e,b) x : ℝ) = if b then 1 else 0 := by
    rw [paramOf_val,h]; simp
  cases b
  · have : paramOf (e,false) x = 0 := Subtype.ext (by rw [hp]; rfl)
    unfold halfMap; rw [this,Dr.arc_zero]; rfl
  · have : paramOf (e,true) x = 1 := Subtype.ext (by rw [hp]; rfl)
    unfold halfMap; rw [this,Dr.arc_one]; rfl

theorem halfMap_agree {d d' : Dart} {x : Poly GC} (hd : x ∈ cellOf d) (hd' : x ∈ cellOf d') :
    halfMap Dr d x = halfMap Dr d' x := by
  have c := cell_coords hd
  have c' := cell_coords hd'
  by_cases he : d.1 = d'.1
  · obtain ⟨e,b⟩ := d
    obtain ⟨e',b'⟩ := d'
    simp only at he
    subst he
    by_cases hb : b = b'
    · subst hb; rfl
    · -- opposite darts of one edge: the point is the midpoint
      have htne : tail (e,b) ≠ tail (e,b') := by
        have := K_tail_rev_ne (e,b)
        have hb' : b' = !b := by cases b <;> cases b' <;> simp_all
        subst hb'
        exact fun h => this h.symm
      have h0 : x.val.val (.inl (tail (e,b))) = 0 :=
        hd' _ (by simpa using htne) (by simp)
      have h1 := congrArg (fun f => f (.inl (tail (e,b)))) c
      simp only [Finsupp.add_apply,Finsupp.single_apply,ite_true,reduceCtorEq,ite_false,
        add_zero] at h1
      have ht : tco (e,b) x = 1 := by linarith
      have ht' : tco (e,b') x = 1 := ht
      have hp : paramOf (e,b) x = paramOf (e,b') x := by
        apply Subtype.ext
        rw [paramOf_val,paramOf_val,ht,ht']
        cases b <;> cases b' <;> simp_all <;> norm_num
      unfold halfMap; rw [hp]
  · -- different edges: the point is a common vertex
    have h0 : tco d x = 0 := hd' _ (by simp) (by simpa using he)
    have h0' : tco d' x = 0 := hd _ (by simp) (by simpa using Ne.symm he)
    have h1 := congrArg (fun f => f (.inl (tail d))) c
    simp only [Finsupp.add_apply,Finsupp.single_apply,ite_true,reduceCtorEq,ite_false,
      add_zero,h0,sub_zero] at h1
    have htt : tail d = tail d' := by
      by_contra hne
      have := hd' (.inl (tail d)) (by simpa using hne) (by simp)
      rw [h1] at this
      norm_num at this
    rw [halfMap_zero Dr d x h0,halfMap_zero Dr d' x h0',htt]

/-- The map of the graph complex into the space of the drawing. -/
noncomputable def graphMap (x : Poly GC) : X := halfMap Dr (Classical.choose (exists_cell x)) x

theorem graphMap_eq {d : Dart} {x : Poly GC} (hd : x ∈ cellOf d) : graphMap Dr x = halfMap Dr d x :=
  halfMap_agree Dr (Classical.choose_spec (exists_cell x)) hd

theorem continuous_graphMap : Continuous (graphMap Dr) := by
  apply (locallyFinite_of_finite cellOf).continuous
  · ext x; simp only [mem_iUnion,mem_univ,iff_true]; exact exists_cell x
  · exact isClosed_cellOf
  · intro d
    exact (continuous_halfMap Dr d).continuousOn.congr fun x hx => graphMap_eq Dr hx

theorem poly_eq_of_coords {x y : Poly GC} (h : x.val.val = y.val.val) : x = y :=
  Subtype.ext (Subtype.ext h)

/-- The arc of an edge meets a vertex point only at its ends. -/
theorem arc_eq_site (e : KEdge) (t : unitInterval) (v : KVertex) (h : Dr.arc e t = Dr.site v) :
    (t = 0 ∧ v = (ends e).1) ∨ (t = 1 ∧ v = (ends e).2) := by
  rcases Dr.arc_vertex e v t h with rfl|rfl
  · left; refine ⟨(Dr.arc_embedding e).injective (h.trans (Dr.arc_zero e).symm),rfl⟩
  · right; refine ⟨(Dr.arc_embedding e).injective (h.trans (Dr.arc_one e).symm),rfl⟩

theorem tail_eq_ends (d : Dart) : tail d = if d.2 then (ends d.1).2 else (ends d.1).1 := rfl

theorem ends_ne (e : KEdge) : (ends e).1 ≠ (ends e).2 := by
  have := tail_ne_head (e,false)
  simpa [tail,head,rev] using this

theorem graphMap_injective (hemb : Dr.IsEmbedding) : Function.Injective (graphMap Dr) := by
  intro x y hxy
  obtain ⟨d,hd⟩ := exists_cell x
  obtain ⟨d',hd'⟩ := exists_cell y
  rw [graphMap_eq Dr hd,graphMap_eq Dr hd'] at hxy
  have cx := cell_coords hd
  have cy := cell_coords hd'
  have tx := tco_mem (d := d) x
  have ty := tco_mem (d := d') y
  -- a point of a half-edge mapped to a vertex point is the vertex
  have atVertex : ∀ (d : Dart) (x : Poly GC) (v : KVertex), halfMap Dr d x = Dr.site v →
      tco d x = 0 ∧ v = tail d := by
    intro d x v h
    obtain ⟨hm1,hm2⟩ := tco_mem (d := d) x
    rcases arc_eq_site Dr d.1 _ v h with ⟨h0,hv⟩|⟨h1,hv⟩
    · have := congrArg Subtype.val h0
      rw [paramOf_val] at this
      obtain ⟨e,b⟩ := d
      cases b
      · simp at this; refine ⟨by linarith,?_⟩; rw [hv]; rfl
      · simp at this; linarith
    · have := congrArg Subtype.val h1
      rw [paramOf_val] at this
      obtain ⟨e,b⟩ := d
      cases b
      · simp at this; linarith
      · simp at this; refine ⟨by linarith,?_⟩; rw [hv]; rfl
  by_cases he : d.1 = d'.1
  · obtain ⟨e,b⟩ := d
    obtain ⟨e',b'⟩ := d'
    simp only at he
    subst he
    have hp := (Dr.arc_embedding e).injective hxy
    have hv := congrArg Subtype.val hp
    rw [paramOf_val,paramOf_val] at hv
    apply poly_eq_of_coords
    rw [cx,cy]
    by_cases hb : b = b'
    · subst hb
      have ht : tco (e,b) x = tco (e,b) y := by cases b <;> simp at hv <;> linarith
      rw [ht]
    · have hb' : b' = !b := by cases b <;> cases b' <;> simp_all
      subst hb'
      obtain ⟨tx1,tx2⟩ := tx
      obtain ⟨ty1,ty2⟩ := ty
      have ht : tco (e,b) x = 1 ∧ tco (e,!b) y = 1 := by
        cases b <;> simp only [Bool.not_false,Bool.not_true] at hv ty1 ty2 ⊢ <;> simp at hv <;>
          constructor <;> linarith
      rw [ht.1,ht.2]
      simp [tco]
  · -- different edges meet only at common ends
    have hcommon := hemb d.1 d'.1 he
    have hmem : halfMap Dr d x ∈ range (Dr.arc d.1) ∩ range (Dr.arc d'.1) :=
      ⟨⟨_,rfl⟩,by rw [hxy]; exact ⟨_,rfl⟩⟩
    rw [hcommon] at hmem
    obtain ⟨v,-,hv⟩ := hmem
    obtain ⟨h0,hvx⟩ := atVertex d x v hv.symm
    obtain ⟨h0',hvy⟩ := atVertex d' y v (hxy ▸ hv.symm)
    apply poly_eq_of_coords
    rw [cx,cy,h0,h0',← hvx,← hvy]
    simp [tco]

/-- **An embedding drawing gives a topological embedding of the graph complex.** -/
theorem embedsIn_of_drawing (hemb : Dr.IsEmbedding) :
    ∃ f : Poly GC → X, Continuous f ∧ Function.Injective f :=
  ⟨graphMap Dr,continuous_graphMap Dr,graphMap_injective Dr hemb⟩

/-- **`K` embeds topologically in the closed orientable surface of genus four.** -/
theorem K_embedsInOrientable_four :
    EmbedsInOrientable (tail : Dart → KVertex) (Prod.fst : Dart → KEdge) 4 := by
  obtain ⟨Dr,hDr⟩ := K_embedding_genus_four
  exact embedsIn_of_drawing Dr hDr

end HananiTutteGenusThree.Upper
