import RandomThresholds.PlanarEnumerationAlphabet
import RandomThresholds.EntropyFusyTransfer
import RandomThresholds.EntropyTreeCount
import RandomThresholds.EntropyEncoding
import Mathlib.Data.Finset.Dedup

/-! Ordered-root block catalogue: quotient by arbitrary vertex relabelings
preserving the ordered root triangle. Representatives are selected by
Classical.choice; no cardinality formula is assumed. -/

namespace RandomThresholds.PlanarEnumeration

open Finset PreAbstractSimplicialComplex RandomThresholds.Pruning

variable {V : Type} [LinearOrder V] [Finite V]

structure OrderedBlock (V : Type) [LinearOrder V] where
  block : IrredBlock V
  order : List V
  order_length : order.length = 3
  order_set : order.toFinset = block.root

def OrderedBlock.Rel (b c : OrderedBlock V) : Prop :=
  ∃ e : Equiv.Perm V, b.block.sphere.map e = c.block.sphere ∧ b.order.map e = c.order

instance orderedBlockSetoid : Setoid (OrderedBlock V) where
  r := OrderedBlock.Rel
  iseqv := by
    refine ⟨?_,?_,?_⟩
    · intro a
      exact ⟨Equiv.refl _,by simp [PreAbstractSimplicialComplex.map_id],by simp⟩
    · rintro a b ⟨e,he,hr⟩
      refine ⟨e.symm,?_ ,?_⟩
      · rw [← he,PreAbstractSimplicialComplex.map_map]
        have hc : (e.symm : V→V) ∘ e = id := by funext v; simp
        rw [hc,PreAbstractSimplicialComplex.map_id]
      · rw [← hr,List.map_map]
        simp
    · rintro a b c ⟨e,he,hr⟩ ⟨f,hf,hs⟩
      refine ⟨e.trans f,?_ ,?_⟩
      · change a.block.sphere.map (f ∘ e) = _
        rw [← PreAbstractSimplicialComplex.map_map,he,hf]
      · change a.order.map (f ∘ e) = _
        rw [← List.map_map,hr,hs]

abbrev OrderedShape (V : Type) [LinearOrder V] := Quotient (orderedBlockSetoid (V:=V))
noncomputable def shapeOf (B : OrderedBlock V) : OrderedShape V := Quotient.mk _ B
noncomputable def shapeRepresentative (q : OrderedShape V) : OrderedBlock V := q.out

omit [Finite V] in theorem shape_has_chart (B : OrderedBlock V) :
    ∃ e : Equiv.Perm V,
      (shapeRepresentative (shapeOf B)).block.sphere.map e = B.block.sphere ∧
      (shapeRepresentative (shapeOf B)).order.map e = B.order := by
  exact Quotient.exact (Quotient.out_eq (shapeOf B))

omit [Finite V] in
/-- Chart relabeling preserves the actual vertex set. -/
theorem vertices_map_perm (K : PC V) (e : Equiv.Perm V) :
    (K.map e).vertices = e '' K.vertices := by
  ext v
  rw [mem_vertices,mem_map_iff]
  constructor
  · rintro ⟨s,hm,he⟩
    have hc : s.card=1 := by
      have h' := congrArg Finset.card he
      rw [Finset.card_image_of_injective s e.injective,card_singleton] at h'
      exact h'
    obtain ⟨u,rfl⟩ := card_eq_one.mp hc
    have hev : e u=v := by simpa using he
    exact ⟨u,hm,hev⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨{u},hu,by simp⟩

omit [Finite V] in theorem chart_roots_map {b c : OrderedBlock V} {e : Equiv.Perm V}
    (hr : b.order.map e = c.order) : b.block.root.map e.toEmbedding = c.block.root := by
  classical
  rw [← b.order_set,← c.order_set,← hr]
  ext v
  simp [List.mem_map]
  constructor
  · exact fun h => ⟨e.symm v,h,e.apply_symm_apply _⟩
  · rintro ⟨a,ha,rfl⟩; simpa using ha

omit [Finite V] in theorem chart_weight_eq {b c : OrderedBlock V} {e : Equiv.Perm V}
    (he : b.block.sphere.map e = c.block.sphere) : b.block.weight = c.block.weight := by
  unfold IrredBlock.weight
  have hv := congrArg PreAbstractSimplicialComplex.vertices he
  rw [vertices_map_perm] at hv
  rw [← hv,Set.ncard_image_of_injective _ e.injective]

theorem chart_introduced_perm {b c : OrderedBlock V} {e : Equiv.Perm V}
    (he : b.block.sphere.map e = c.block.sphere)
    (hr : b.order.map e = c.order) :
    (b.block.introduced.map e).Perm c.block.introduced := by
  classical
  have hb : b.block.introduced.Nodup := by simp [IrredBlock.introduced,Finset.sort_nodup]
  have hc : c.block.introduced.Nodup := by simp [IrredBlock.introduced,Finset.sort_nodup]
  apply List.perm_of_nodup_nodup_toFinset_eq (hb.map e.injective) hc
  ext v
  rw [List.mem_toFinset,List.mem_toFinset,List.mem_map,mem_introduced_iff]
  have hvertices := congrArg PreAbstractSimplicialComplex.vertices he
  rw [vertices_map_perm] at hvertices
  have hroot := chart_roots_map hr
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨hvm,hn⟩ := mem_introduced_iff.mp hu
    refine ⟨hvertices ▸ ⟨u,hvm,rfl⟩,fun hm => hn ?_⟩
    rw [← hroot] at hm
    obtain ⟨w,hw,hew⟩ := Finset.mem_map.mp hm
    exact e.injective hew ▸ hw
  · rintro ⟨hv,hn⟩
    rw [← hvertices] at hv
    obtain ⟨u,hu,rfl⟩ := hv
    exact ⟨u,mem_introduced_iff.mpr ⟨hu,fun hm => hn
      (hroot ▸ Finset.mem_map.mpr ⟨u,hm,rfl⟩)⟩,rfl⟩

/-- Rooted shape alphabet and normalized child exit slot. -/
abbrev ShapeTree (V : Type) [LinearOrder V] :=
  SepTree (OrderedShape V) (Finset V)
abbrev ShapeForest (V : Type) [LinearOrder V] :=
  SepForest (OrderedShape V) (Finset V)

noncomputable def shapeWeight (q : OrderedShape V) : ℕ := (shapeRepresentative q).block.weight

noncomputable def shapeValidExit (p : OrderedShape V × Finset V) : Prop :=
  p.2 ∈ (shapeRepresentative p.1).block.exits

theorem shapeWeight_positive (q : OrderedShape V) : 1 ≤ shapeWeight q :=
  block_weight_positive _

theorem shapeValidExit_card (q : OrderedShape V) :
    Nat.card {f : Finset V // shapeValidExit (q,f)} = 2 * shapeWeight q + 1 := by
  change (shapeRepresentative q).block.exits.ncard = _
  exact block_exit_card _



/- Evidence of normalization, with the exact list of introduced labels.
A child inherits the order of its entry triple from the canonical ordering
of the parent's representative exit. -/
mutual

inductive TreeNorm : BlockTree V → List V → ShapeTree V → List V → Prop
  | node (B : OrderedBlock V) (mark : Bool) (ch : BlockForest V)
      (q : OrderedShape V) (e : Equiv.Perm V) (ch' : ShapeForest V) (ys : List V)
      (hq : q = shapeOf B)
      (hmap : (shapeRepresentative q).block.sphere.map e = B.block.sphere)
      (horder : (shapeRepresentative q).order.map e = B.order)
      (hch : ForestNorm q e ch ch' ys) :
      TreeNorm (.node B.block mark ch) B.order (.node q mark ch')
        ((shapeRepresentative q).block.introduced.map e ++ ys)

inductive ForestNorm : OrderedShape V → Equiv.Perm V →
    BlockForest V → ShapeForest V → List V → Prop
  | nil (q : OrderedShape V) (e : Equiv.Perm V) : ForestNorm q e .nil .nil []
  | cons (q : OrderedShape V) (e : Equiv.Perm V) (x : Finset V) (T : BlockTree V) (ch : BlockForest V)
      (T' : ShapeTree V) (ch' : ShapeForest V) (ys zs : List V)
      (hslot : shapeValidExit (q,x))
      (ht : TreeNorm T (x.sort (·≤·) |>.map e) T' ys)
      (hc : ForestNorm q e ch ch' zs) :
      ForestNorm q e (.cons (x.map e.toEmbedding) T ch) (.cons x T' ch') (ys++zs)

end

omit [Finite V] in theorem chart_mem_pullback {b c : PC V} {e : Equiv.Perm V} (he : b.map e = c)
    {f : Finset V} (hf : f∈c) : f.map e.symm.toEmbedding ∈ b := by
  rw [← he] at hf
  obtain ⟨s,hs,hEq⟩ := mem_map_iff.mp hf
  have hm : s.map e.toEmbedding = f := by simpa only [Finset.map_eq_image,Equiv.coe_toEmbedding] using hEq
  have hm' := congrArg (Finset.map e.symm.toEmbedding) hm
  rw [Finset.map_map] at hm'
  have hId : e.toEmbedding.trans e.symm.toEmbedding = Function.Embedding.refl V := by
    ext v; simp
  rw [hId,Finset.map_refl] at hm'
  exact hm' ▸ hs

omit [Finite V] in theorem chart_map_root_list (e : Equiv.Perm V) (x : Finset V) :
    (((x.map e.symm.toEmbedding).sort (·≤·)).map e).toFinset = x := by
  classical
  ext v
  simp [List.mem_map]
  constructor
  · rintro ⟨a,ha,rfl⟩; exact ha
  · intro h; exact ⟨e.symm v,by simpa using h,by simp⟩

omit [Finite V] in theorem chart_map_root_length (e : Equiv.Perm V) (x : Finset V) :
    (((x.map e.symm.toEmbedding).sort (·≤·)).map e).length = x.card := by
  simp

mutual

theorem exists_normalization (T : BlockTree V) (hT : ValidTree T) (order : List V)
    (ho : order.toFinset = treeRoot T) (hl : order.length=3) :
    ∃ T' ys, TreeNorm T order T' ys := by
  classical
  cases T with
  | node b mark ch =>
    let B : OrderedBlock V := ⟨b,order,hl,ho⟩
    let q := shapeOf B
    obtain ⟨e,hmap,horder⟩ := shape_has_chart B
    obtain ⟨ch',ys,hnorm⟩ := exists_forest_normalization B q e hmap horder ch hT
    exact ⟨.node q mark ch',_,TreeNorm.node B mark ch q e ch' ys rfl hmap horder hnorm⟩

theorem exists_forest_normalization (B : OrderedBlock V) (q : OrderedShape V) (e : Equiv.Perm V)
    (hmap : (shapeRepresentative q).block.sphere.map e = B.block.sphere)
    (horder : (shapeRepresentative q).order.map e = B.order)
    (ch : BlockForest V) (hch : ValidForest B.block ch) :
    ∃ ch' ys, ForestNorm q e ch ch' ys := by
  classical
  cases ch with
  | nil => exact ⟨.nil,[],ForestNorm.nil q e⟩
  | cons x T ch =>
    change x∈B.block.sphere ∧ x.card=3 ∧ x≠B.block.root ∧ treeRoot T=x ∧
      ValidTree T ∧ ValidForest B.block ch at hch
    obtain ⟨hx,hxc,hxne,htr,hvt,hvc⟩ := hch
    have hslot : shapeValidExit (q,x.map e.symm.toEmbedding) := by
      have hm := chart_mem_pullback hmap hx
      have hroot := chart_roots_map horder
      refine ⟨hm,by simpa using hxc,?_⟩
      intro he
      have h' := congrArg (Finset.map e.toEmbedding) he
      rw [Finset.map_map] at h'
      have hId : e.symm.toEmbedding.trans e.toEmbedding = Function.Embedding.refl V := by
        ext v; simp
      rw [hId,Finset.map_refl,hroot] at h'
      exact hxne h'
    have hlen := chart_map_root_length e x
    obtain ⟨T',ys,htnorm⟩ := exists_normalization T hvt
      (((x.map e.symm.toEmbedding).sort (·≤·)).map e)
      ((chart_map_root_list e x).trans htr.symm) (hlen.trans hxc)
    obtain ⟨ch',zs,hchnorm⟩ := exists_forest_normalization B q e hmap horder ch hvc
    have heq : (x.map e.symm.toEmbedding).map e.toEmbedding = x := by
      rw [Finset.map_map]
      have hId : e.symm.toEmbedding.trans e.toEmbedding = Function.Embedding.refl V := by
        ext v; simp
      rw [hId,Finset.map_refl]
    refine ⟨.cons (x.map e.symm.toEmbedding) T' ch',ys++zs,?_⟩
    have hh := ForestNorm.cons q e (x.map e.symm.toEmbedding) T ch T' ch' ys zs hslot htnorm hchnorm
    rwa [heq] at hh

end

mutual

theorem normalization_perm {T : BlockTree V} {order : List V} {T' : ShapeTree V} {ys : List V}
    (h : TreeNorm T order T' ys) : ys.Perm (treeIntroduced T) := by
  cases h with
  | node B mark ch q e ch' ys hq hmap horder hch =>
    exact (chart_introduced_perm hmap horder).append (normalization_forest_perm hch)

theorem normalization_forest_perm {q : OrderedShape V} {e : Equiv.Perm V}
    {ch : BlockForest V} {ch' : ShapeForest V} {ys : List V}
    (h : ForestNorm q e ch ch' ys) : ys.Perm (forestIntroduced ch) := by
  cases h with
  | nil => rfl
  | cons q e x T ch T' ch' ys zs hslot ht hc =>
    exact (normalization_perm ht).append (normalization_forest_perm hc)

end

mutual

theorem normalization_label_length {T : BlockTree V} {order : List V} {T' : ShapeTree V}
    {ys : List V} (h : TreeNorm T order T' ys) : ys.length = T'.totalSize shapeWeight := by
  cases h with
  | node B mark ch q e ch' ys hq hmap horder hch =>
    simp [List.length_append,List.length_map,introduced_length,SepTree.totalSize,shapeWeight,
      normalization_forest_label_length hch]

theorem normalization_forest_label_length {q : OrderedShape V} {e : Equiv.Perm V}
    {ch : BlockForest V} {ch' : ShapeForest V} {ys : List V}
    (h : ForestNorm q e ch ch' ys) : ys.length = ch'.totalSize shapeWeight := by
  cases h with
  | nil => rfl
  | cons q e x T ch T' ch' ys zs hslot ht hc =>
    simp [List.length_append,SepForest.totalSize,normalization_label_length ht,
      normalization_forest_label_length hc]

end

theorem normalization_size {T : BlockTree V} {order : List V} {T' : ShapeTree V}
    {ys : List V} (h : TreeNorm T order T' ys) :
    T'.totalSize shapeWeight = T.totalSize IrredBlock.weight :=
  (normalization_label_length h).symm.trans ((normalization_perm h).length_eq.trans
    (treeIntroduced_length T))

theorem normalization_root_order {T : BlockTree V} {order : List V} {T' : ShapeTree V}
    {ys : List V} (h : TreeNorm T order T' ys) :
    order.length=3 ∧ order.toFinset=treeRoot T := by
  cases h with
  | node B mark ch q e ch' ys hq hmap horder hch => exact ⟨B.order_length,B.order_set⟩

theorem normalization_root_perm {T : BlockTree V} {order : List V} {T' : ShapeTree V}
    {ys : List V} (h : TreeNorm T order T' ys) :
    (order ++ ys).Perm (introducedWithRoot T) := by
  classical
  have ho := normalization_root_order h
  have hc : (treeRoot T).card=3 := by
    cases h with
    | node B _ _ _ _ _ _ _ _ _ _ => exact B.block.root_card
  have hlen : order.toFinset.card = order.length := by rw [ho.2,hc,ho.1]
  have hn : order.Nodup := List.nodup_iff_length_dedup_eq.mpr
    (by rwa [← List.card_toFinset])
  have hp : order.Perm ((treeRoot T).sort (·≤·)) :=
    List.perm_of_nodup_nodup_toFinset_eq hn (Finset.sort_nodup _ _) (by simp [ho.2])
  exact hp.append (normalization_perm h)

#print axioms exists_normalization
#print axioms normalization_size
#print axioms normalization_root_perm


omit [Finite V] in theorem chart_map_congr_vertices (K : PC V) {f g : V→V}
    (h : ∀ v∈K.vertices, f v = g v) : K.map f = K.map g := by
  apply SetLike.ext
  intro t
  rw [mem_map_iff,mem_map_iff]
  constructor <;> rintro ⟨s,hs,he⟩
  · exact ⟨s,hs,(Finset.image_congr (fun v hv => (h v (mem_vertices_of_mem hs hv)).symm)).trans he⟩
  · exact ⟨s,hs,(Finset.image_congr (fun v hv => h v (mem_vertices_of_mem hs hv))).trans he⟩

omit [Finite V] in theorem chart_face_indicator_map {A B : PC V} {e : Equiv.Perm V}
    (he : A.map e=B) (f : Finset V) :
    faceIndicator A f = faceIndicator B (f.map e.toEmbedding) := by
  classical
  have hm : f∈A ↔ f.map e.toEmbedding ∈ B := by
    rw [← he,mem_map_iff,Finset.map_eq_image]
    constructor
    · exact fun hf => ⟨f,hf,rfl⟩
    · rintro ⟨s,hs,hEq⟩
      have heq := Finset.image_injective e.injective hEq
      exact heq ▸ hs
  unfold faceIndicator
  rw [Finset.card_map,← hm]

/-- Matching the root and introduced-label sequence forces the local charts
to agree on every actual vertex of the representative block. -/
theorem local_charts_agree (q : OrderedShape V) (e₁ e₂ g : Equiv.Perm V)
    (hr : (((shapeRepresentative q).order.map e₁).map g) =
      (shapeRepresentative q).order.map e₂)
    (hi : (((shapeRepresentative q).block.introduced.map e₁).map g) =
      (shapeRepresentative q).block.introduced.map e₂) :
    ∀ v ∈ (shapeRepresentative q).block.sphere.vertices, g (e₁ v)=e₂ v := by
  rw [List.map_map] at hr hi
  have hroot := List.map_inj_left.mp hr
  have hnew := List.map_inj_left.mp hi
  intro v hv
  by_cases hvr : v ∈ (shapeRepresentative q).block.root
  · apply hroot v
    rw [← List.mem_toFinset,(shapeRepresentative q).order_set]
    exact hvr
  · exact hnew v (mem_introduced_iff.mpr ⟨hv,hvr⟩)

mutual

/-- Two labelled trees with the same normalized code and matched ordered
label ledger have precisely corresponding facet multiplicities. -/
theorem normalized_facet_compare
    {T U : BlockTree V} {o₁ o₂ : List V} {code : ShapeTree V} {ys zs : List V}
    (hT : TreeNorm T o₁ code ys) (hU : TreeNorm U o₂ code zs)
    (g : Equiv.Perm V) (ho : o₁.map g=o₂) (hy : ys.map g=zs) (f : Finset V) :
    treeFacetCount f T = treeFacetCount (f.map g.toEmbedding) U := by
  cases hT with
  | node B m ch q e ch' ys hq hmap horder hch =>
    cases hU with
    | node D _ dch _ e' _ zs hq' hmap' horder' hdch =>
      rw [List.map_append] at hy
      obtain ⟨hi,hrest⟩ := List.append_inj hy (by simp)
      have hr : ((shapeRepresentative q).order.map e).map g =
          (shapeRepresentative q).order.map e' := by
        rw [horder,horder',ho]
      have hag := local_charts_agree q e e' g hr hi
      have hB : B.block.sphere.map g = D.block.sphere := by
        rw [← hmap,PreAbstractSimplicialComplex.map_map,← hmap']
        exact chart_map_congr_vertices _ hag
      have h0 := chart_face_indicator_map hB f
      have hrest' := normalized_forest_facet_compare hch hdch g hag hrest f
      simp only [treeFacetCount,h0,hrest']

theorem normalized_forest_facet_compare
    {q : OrderedShape V} {e₁ e₂ : Equiv.Perm V}
    {ch1 ch2 : BlockForest V} {code : ShapeForest V} {ys zs : List V}
    (h1 : ForestNorm q e₁ ch1 code ys) (h2 : ForestNorm q e₂ ch2 code zs)
    (g : Equiv.Perm V)
    (hag : ∀ v ∈ (shapeRepresentative q).block.sphere.vertices, g (e₁ v)=e₂ v)
    (hy : ys.map g=zs) (f : Finset V) :
    forestFacetCount f ch1 = forestFacetCount (f.map g.toEmbedding) ch2 := by
  cases h1 with
  | nil => cases h2; rfl
  | cons q e x T ch T' ch' ys zs hslot ht hc =>
    cases h2 with
    | cons _ _ _ U dch _ _ us vs hslot' hu hd =>
      rw [List.map_append] at hy
      have hlen : (ys.map g).length=us.length := by
        rw [List.length_map,normalization_label_length ht,normalization_label_length hu]
      obtain ⟨hys,hrest⟩ := List.append_inj hy hlen
      have hord : ((x.sort (·≤·)).map e₁).map g = (x.sort (·≤·)).map e₂ := by
        rw [List.map_map]
        apply List.map_inj_left.mpr
        intro v hv
        exact hag v (mem_vertices_of_mem hslot.1 (by simpa using hv))
      have hT := normalized_facet_compare ht hu g hord hys f
      have hch := normalized_forest_facet_compare hc hd g hag hrest f
      simp only [forestFacetCount,hT,hch]

end

#print axioms normalized_facet_compare


mutual

theorem norm_valid_exits {T : BlockTree V} {o : List V} {C : ShapeTree V} {ys : List V}
    (h : TreeNorm T o C ys) : C.validExits shapeValidExit := by
  cases h with
  | node B m ch q e ch' ys hq hmap horder hf => simpa only [SepTree.validExits] using norm_forest_valid_exits hf

theorem norm_forest_valid_exits {q : OrderedShape V} {e : Equiv.Perm V}
    {ch : BlockForest V} {C : ShapeForest V} {ys : List V}
    (h : ForestNorm q e ch C ys) : C.validExits shapeValidExit q := by
  cases h with
  | nil => simp [SepForest.validExits]
  | cons q e x T ch T' ch' ys zs hslot ht hc =>
    simpa only [SepForest.validExits] using And.intro hslot (And.intro (norm_valid_exits ht) (norm_forest_valid_exits hc))

end

mutual

theorem norm_mark_count {T : BlockTree V} {o : List V} {C : ShapeTree V} {ys : List V}
    (h : TreeNorm T o C ys) : C.markCount = T.markCount := by
  cases h with
  | node B m ch q e ch' ys hq hmap horder hf =>
    simp only [SepTree.markCount,norm_forest_mark_count hf]

theorem norm_forest_mark_count {q : OrderedShape V} {e : Equiv.Perm V}
    {ch : BlockForest V} {C : ShapeForest V} {ys : List V}
    (h : ForestNorm q e ch C ys) : C.markCount = ch.markCount := by
  cases h with
  | nil => rfl
  | cons q e x T ch T' ch' ys zs hslot ht hc =>
    simp only [SepForest.markCount,norm_mark_count ht,norm_forest_mark_count hc]

end

mutual

theorem norm_leaves_marked {T : BlockTree V} {o : List V} {C : ShapeTree V} {ys : List V}
    (h : TreeNorm T o C ys) : T.leavesMarked → C.leavesMarked := by
  cases h with
  | node B m ch q e ch' ys hq hmap horder hf =>
    rintro ⟨hm,hch⟩
    refine ⟨?_,norm_forest_leaves_marked hf hch⟩
    rcases hm with hm | hpos
    · exact Or.inl hm
    · cases hf with
      | nil => exact False.elim (Nat.not_lt_zero _ hpos)
      | cons q e x T ch T' ch' ys zs hslot ht hc =>
        exact Or.inr (by simp [SepForest.childCount])

theorem norm_forest_leaves_marked {q : OrderedShape V} {e : Equiv.Perm V}
    {ch : BlockForest V} {C : ShapeForest V} {ys : List V}
    (h : ForestNorm q e ch C ys) : ch.leavesMarked → C.leavesMarked := by
  cases h with
  | nil => exact fun _ => trivial
  | cons q e x T ch T' ch' ys zs hslot ht hc =>
    exact fun hh => ⟨norm_leaves_marked ht hh.1,norm_forest_leaves_marked hc hh.2⟩

end

/-- Enumerate all of V once by a duplicate-free list. -/
noncomputable def enumEquiv (l : List V) (hn : l.Nodup) (hall : ∀ v : V, v∈l) :
    Fin l.length ≃ V :=
  Equiv.ofBijective l.get
    ⟨fun _ _ h => (List.Nodup.get_inj_iff hn).mp h,
      fun v => (List.mem_iff_get.mp (hall v))⟩

omit [LinearOrder V] [Finite V] in theorem enumEquiv_apply (l : List V) (hn : l.Nodup) (hall : ∀ v : V, v∈l)
    (i : Fin l.length) : enumEquiv l hn hall i = l.get i := rfl

omit [LinearOrder V] [Finite V] in
/-- Any two full enumerations of a finite vertex label set differ by one
global permutation, respecting the exact sequence order. -/
theorem permutation_matching_lists {l m : List V}
    (hl : l.Nodup) (hm : m.Nodup) (hfull : ∀ v : V, v∈l) (hfull' : ∀ v : V, v∈m) :
    ∃ g : Equiv.Perm V, l.map g = m := by
  classical
  let el := enumEquiv l hl hfull
  let em := enumEquiv m hm hfull'
  have hlen : l.length = m.length := by
    have hc := Nat.card_congr (el.trans em.symm)
    simpa using hc
  let g := el.symm.trans ((finCongr hlen).trans em)
  refine ⟨g,?_⟩
  apply List.ext_get (by simpa using hlen)
  intro i hi1 hi2
  have hn : i < l.length := by simpa using hi1
  simp only [List.get_eq_getElem,List.getElem_map]
  change g (l.get ⟨i,hn⟩) = m.get ⟨i,hi2⟩
  change em (finCongr hlen (el.symm (el ⟨i,hn⟩))) = _
  rw [el.symm_apply_apply]
  rfl

/-- Rooted spheres on a full fixed finite set of vertex labels. Root order
specifies a rooted oriented face. Quotienting these gives the usual
unlabelled rooted triangulation model. -/
structure OrderedSphere (V : Type) [LinearOrder V] where
  rooted : RootedSphere V
  order : List V
  order_length : order.length = 3
  order_set : order.toFinset = rooted.root
  full_vertices : rooted.sphere.vertices = Set.univ

def OrderedSphere.Rel (A B : OrderedSphere V) : Prop :=
  ∃ e : Equiv.Perm V, A.rooted.sphere.map e = B.rooted.sphere ∧ A.order.map e = B.order

instance orderedSphereSetoid : Setoid (OrderedSphere V) where
  r := OrderedSphere.Rel
  iseqv := by
    refine ⟨?_,?_,?_⟩
    · intro A
      exact ⟨Equiv.refl _,by simp [PreAbstractSimplicialComplex.map_id],by simp⟩
    · rintro A B ⟨e,he,hr⟩
      refine ⟨e.symm,?_ ,?_⟩
      · rw [← he,PreAbstractSimplicialComplex.map_map]
        have hc : (e.symm : V→V) ∘ e = id := by funext v; simp
        rw [hc,PreAbstractSimplicialComplex.map_id]
      · rw [← hr,List.map_map]
        simp
    · rintro A B C ⟨e,he,hr⟩ ⟨f,hf,hs⟩
      refine ⟨e.trans f,?_ ,?_⟩
      · change A.rooted.sphere.map (f ∘ e) = _
        rw [← PreAbstractSimplicialComplex.map_map,he,hf]
      · change A.order.map (f ∘ e) = _
        rw [← List.map_map,hr,hs]

abbrev RootedSphereClass (V : Type) [LinearOrder V] := Quotient (orderedSphereSetoid (V:=V))

/-- Normalization loses no unlabelled rooted-sphere information, because
the introduced label lists are bijective enumerations and the same shape
code with matched labels reconstructs the same facet parity. -/
theorem normalized_sphere_injective {A B : OrderedSphere V} {T U : BlockTree V}
    {code : ShapeTree V} {ys zs : List V}
    (ha : Represents A.rooted.sphere A.rooted.root T)
    (hb : Represents B.rooted.sphere B.rooted.root U)
    (hnA : TreeNorm T A.order code ys) (hnB : TreeNorm U B.order code zs) :
    OrderedSphere.Rel A B := by
  classical
  have hpa := normalization_root_perm hnA
  have hpb := normalization_root_perm hnB
  have hna := hpa.nodup_iff.mpr (represented_introduction_nodup A.rooted.isSphere
    A.rooted.root_mem A.rooted.root_card ha)
  have hnb := hpb.nodup_iff.mpr (represented_introduction_nodup B.rooted.isSphere
    B.rooted.root_mem B.rooted.root_card hb)
  have hfa : ∀ v : V, v∈A.order ++ ys := fun v => hpa.mem_iff.mpr
    ((represented_introduction_cover A.rooted.isSphere ha v).mpr (A.full_vertices ▸ Set.mem_univ v))
  have hfb : ∀ v : V, v∈B.order ++ zs := fun v => hpb.mem_iff.mpr
    ((represented_introduction_cover B.rooted.isSphere hb v).mpr (B.full_vertices ▸ Set.mem_univ v))
  obtain ⟨g,hg⟩ := permutation_matching_lists hna hnb hfa hfb
  rw [List.map_append] at hg
  obtain ⟨ho,hy⟩ := List.append_inj hg (by simp [A.order_length,B.order_length])
  refine ⟨g,?_,ho⟩
  have hAp := (isPure_map_iff g g.injective).mpr A.rooted.isSphere.isPure
  apply hAp.eq_of_facets_iff B.rooted.isSphere.isPure
  intro f hc
  have hc3 : f.card=3 := by omega
  let f' := f.map g.symm.toEmbedding
  have hc' : f'.card=3 := by simpa [f'] using hc3
  have he : f'.map g.toEmbedding=f := by
    rw [show f' = f.map g.symm.toEmbedding from rfl,Finset.map_map]
    have hid : g.symm.toEmbedding.trans g.toEmbedding=Function.Embedding.refl V := by ext v; simp
    rw [hid,Finset.map_refl]
  have hcnt := normalized_facet_compare hnA hnB g ho hy f'
  rw [he] at hcnt
  have hpa' := represented_facet_parity ha f' hc'
  have hpb' := represented_facet_parity hb f hc3
  have hAmap : f ∈ A.rooted.sphere.map g ↔ f' ∈ A.rooted.sphere := by
    constructor
    · exact chart_mem_pullback rfl
    · intro h
      exact mem_map_iff.mpr ⟨f',h,by simpa only [Finset.map_eq_image,Equiv.coe_toEmbedding] using he⟩
  rw [hAmap,hpa',hpb',hcnt]

/-- A choice of one normalization for each unlabelled rooted sphere class.
The source uses actual finite labelled sphere complexes, and the output
uses the actual block-catalogue quotient. -/
noncomputable def classShape (C : RootedSphereClass V) : ShapeTree V := by
  let A := C.out
  let T := decompose A.rooted
  have hT := decompose_represents A.rooted
  exact Classical.choose (exists_normalization T hT.valid A.order
    (A.order_set.trans hT.root.symm) A.order_length)

theorem classShape_normalization (C : RootedSphereClass V) :
    ∃ ys, TreeNorm (decompose C.out.rooted) C.out.order (classShape C) ys := by
  exact Classical.choose_spec (exists_normalization (decompose C.out.rooted)
    (decompose_represents C.out.rooted).valid C.out.order
    (C.out.order_set.trans (decompose_represents C.out.rooted).root.symm)
    C.out.order_length)

theorem classShape_injective : Function.Injective (classShape : RootedSphereClass V → ShapeTree V) := by
  intro A B he
  obtain ⟨ys,hA⟩ := classShape_normalization A
  obtain ⟨zs,hB⟩ := classShape_normalization B
  rw [← he] at hB
  have hrel := normalized_sphere_injective (decompose_represents A.out.rooted)
    (decompose_represents B.out.rooted) hA hB
  have hq : (⟦A.out⟧ : RootedSphereClass V) = ⟦B.out⟧ :=
    @Quotient.sound _ (orderedSphereSetoid (V:=V)) A.out B.out hrel
  exact (Quotient.out_eq A).symm.trans (hq.trans (Quotient.out_eq B))

#print axioms norm_valid_exits
#print axioms permutation_matching_lists
#print axioms normalized_sphere_injective
#print axioms classShape_injective


/-- Finite catalogue for a fixed finite ambient vertex set. The ordered
root list is represented by its three coordinates. -/
noncomputable def orderedBlockData (B : OrderedBlock V) :
    Set (Finset V) × (Fin 3 → V) :=
  (B.block.sphere.faces,fun i => B.order.get (Fin.cast B.order_length.symm i))

omit [Finite V] in theorem orderedBlockData_injective :
    Function.Injective (orderedBlockData : OrderedBlock V → _) := by
  intro A B he
  have hK : A.block.sphere = B.block.sphere :=
    PreAbstractSimplicialComplex.ext (congrArg Prod.fst he)
  have horder : A.order = B.order := by
    apply List.ext_get (A.order_length.trans B.order_length.symm)
    intro i hiA hiB
    have hi3 : i<3 := by simpa [A.order_length] using hiA
    have hget := congrFun (congrArg Prod.snd he) (⟨i,hi3⟩ : Fin 3)
    exact hget
  have hr : A.block.root=B.block.root := by
    rw [← A.order_set,← B.order_set,horder]
  cases A with
  | mk a oa ola osa =>
    cases B with
    | mk b ob olb osb =>
      cases a
      cases b
      cases hK
      cases hr
      cases horder
      rfl

instance finiteOrderedBlock : Finite (OrderedBlock V) :=
  Finite.of_injective _ orderedBlockData_injective

instance finiteOrderedShape : Finite (OrderedShape V) :=
  Finite.of_surjective shapeOf fun q => ⟨q.out,Quotient.out_eq q⟩

/-- Geometry condition supplied by a pruning argument: a represented sphere
with an actual set of marked original triangles hitting all leaves. -/
structure MarkedGeometry (C : RootedSphereClass V) (J : ℕ) where
  tree : BlockTree V
  marks : Finset (Finset V)
  represents : Represents C.out.rooted.sphere C.out.rooted.root tree
  marks_original : ∀ f∈marks, f∈C.out.rooted.sphere ∧ f.card=3
  mark_budget : marks.card ≤ J
  leaves_hit : LeavesHit marks tree

abbrev MarkedClass (V : Type) [LinearOrder V] [Finite V] (J : ℕ) :=
  {C : RootedSphereClass V // Nonempty (MarkedGeometry C J)}

noncomputable def chosenGeometry {J : ℕ} (C : MarkedClass V J) : MarkedGeometry C.1 J :=
  Classical.choice C.2

noncomputable def markedClassTree {J : ℕ} (C : MarkedClass V J) : BlockTree V :=
  markTree (chosenGeometry C).marks (chosenGeometry C).tree

theorem markedClass_represents {J : ℕ} (C : MarkedClass V J) :
    Represents C.1.out.rooted.sphere C.1.out.rooted.root (markedClassTree C) :=
  markTree_represents _ (chosenGeometry C).represents

theorem markedClass_normalization_exists {J : ℕ} (C : MarkedClass V J) :
    ∃ code ys, TreeNorm (markedClassTree C) C.1.out.order code ys :=
  exists_normalization _ (markedClass_represents C).valid _ (C.1.out.order_set.trans
    (markedClass_represents C).root.symm) C.1.out.order_length

noncomputable def markedClassCode {J : ℕ} (C : MarkedClass V J) : ShapeTree V :=
  Classical.choose (markedClass_normalization_exists C)

theorem markedClassCode_normalization {J : ℕ} (C : MarkedClass V J) :
    ∃ ys, TreeNorm (markedClassTree C) C.1.out.order (markedClassCode C) ys :=
  Classical.choose_spec (markedClass_normalization_exists C)

theorem markedClassCode_injective (J : ℕ) :
    Function.Injective (markedClassCode : MarkedClass V J → ShapeTree V) := by
  intro A B he
  obtain ⟨ys,hA⟩ := markedClassCode_normalization A
  obtain ⟨zs,hB⟩ := markedClassCode_normalization B
  rw [← he] at hB
  have hrel := normalized_sphere_injective (markedClass_represents A)
    (markedClass_represents B) hA hB
  have hq : (⟦A.1.out⟧ : RootedSphereClass V) = ⟦B.1.out⟧ :=
    @Quotient.sound _ (orderedSphereSetoid (V:=V)) A.1.out B.1.out hrel
  exact Subtype.ext ((Quotient.out_eq A.1).symm.trans (hq.trans (Quotient.out_eq B.1)))

/-- Actual marked rooted-sphere classes inject into precisely the entropy
compression alphabet, with the actual vertex excess and mark budget.
The pruning hypothesis remains explicit and geometric. -/
noncomputable def markedClassShape (J : ℕ) (C : MarkedClass V J) :
    MarkedSepTrees (shapeWeight (V:=V)) (shapeValidExit (V:=V)) J (Nat.card V - 3) := by
  have hn := Classical.choose_spec (markedClassCode_normalization C)
  have hrep := markedClass_represents C
  let hgeom := chosenGeometry C
  refine ⟨markedClassCode C,?_,norm_valid_exits hn,?_,?_⟩
  · rw [normalization_size hn,hrep.size,C.1.out.full_vertices,Set.ncard_univ]
  · exact norm_leaves_marked hn (leavesHit_marked _ _ hgeom.leaves_hit)
  · rw [norm_mark_count hn]
    exact (represented_mark_budget hgeom.marks hgeom.represents hgeom.marks_original).trans hgeom.mark_budget

theorem markedClassShape_injective (J : ℕ) :
    Function.Injective (markedClassShape (V:=V) J) := by
  intro A B he
  exact markedClassCode_injective J (congrArg Subtype.val he)

#print axioms orderedBlockData_injective
#print axioms markedClassShape
#print axioms markedClassShape_injective


/-- The actual geometric marked-sphere classes satisfy the entropy bound once
the classical enumeration of the ordered-root irreducible block alphabet
has been identified with the Fusy series. No arbitrary tree certificate is
left in this transfer. -/
theorem actual_marked_class_card_le_from_Fusy
    [Fintype V] [Fintype (OrderedShape V)] (a : ℕ→ℝ) (ha : ∀ n, 0 ≤ a n)
    (hcount : ∀ n, (blockCount (shapeWeight (V:=V)) n : ℝ) ≤ a n)
    {t r : ℝ} (ht : 0<t) (ht' : t<1/2) (hr' : fuseZ t < r)
    (hr : Summable (fun n : ℕ => a n*r^(n+1)))
    (hformula : ∀ u : ℝ, 0<u → u<1/2 → rootSeries a (fuseZ u) = fuseC u)
    (J : ℕ) :
    (Nat.card (MarkedClass V J):ℝ) ≤
      ((2*J+1:ℕ):ℝ) * ((64/27)^(2*J) / (fuseZ t)^(Nat.card V-3) *
        2^(2*J) * ((Fintype.card (Finset V):ℝ)+2)^(6*J)) := by
  classical
  let valid := shapeValidExit (V:=V)
  let size := shapeWeight (V:=V)
  let N := Nat.card V - 3
  have hexit : ∀ q : OrderedShape V, Fintype.card {f : Finset V // valid (q,f)} ≤ 2*size q+1 := by
    intro q
    rw [← Nat.card_eq_fintype_card]
    exact (shapeValidExit_card q).le
  have hfin (j : Fin (2*J+1)) : Finite (ExactCompressedTree size valid j.val N) :=
    Finite.of_injective _ (encodeExactFullTree_injective size valid shapeWeight_positive j.val N)
  let (j : Fin (2*J+1)) := Fintype.ofFinite (ExactCompressedTree size valid j.val N)
  have hf : Finite (MarkedSepTrees size valid J N) :=
    Finite.of_injective _ (compressMarkedTree_injective size valid J N)
  let : Finite (MarkedSepTrees size valid J N) := hf
  have hc : Nat.card (MarkedClass V J) ≤ Nat.card (MarkedSepTrees size valid J N) :=
    Nat.card_le_card_of_injective _ (markedClassShape_injective J)
  calc
    _ ≤ (Nat.card (MarkedSepTrees size valid J N) : ℝ) := by exact_mod_cast hc
    _ ≤ _ := markedSepTrees_card_le_from_Fusy size shapeWeight_positive valid hexit a ha hcount
      ht ht' hr' hr hformula J N

#print axioms actual_marked_class_card_le_from_Fusy

end RandomThresholds.PlanarEnumeration
