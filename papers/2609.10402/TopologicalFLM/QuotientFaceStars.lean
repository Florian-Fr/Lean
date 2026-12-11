module

public import TopologicalFLM.OrbitFaceOrder
public import TopComb.Simplicial.Stars

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.Sheets.FaceStars
open TopComb

open Set Topology AbstractSimplicialComplex TauCeti.SetLike
open FaceOrder (rank)
variable {V : Type} [LinearOrder V] {K : AbstractSimplicialComplex V} (t : Involution K)

/-- The image of the common open star of a set of vertices in the orbit space. -/
def projected (a : Finset V) : Set (QuotientSpace t) :=
  OrbitCover.projection t.map '' Stars.common K a

omit [LinearOrder V] in
theorem common_iff (a : Finset V) (x : K.Realization) :
    x ∈ Stars.common K a ↔ a ⊆ x.val.support :=
  ⟨fun h v hv => Finsupp.mem_support_iff.mpr (h v hv).ne',
    fun h _ hv => Realization.pos_of_mem_support K x (h hv)⟩

theorem support_flip (x : K.Realization) (v : V) :
    v ∈ (t.map x).val.support ↔ t.s v ∈ x.val.support := by
  simp only [Finsupp.mem_support_iff]
  change Neighborhood.coord K (t.map x) v ≠ 0 ↔ Neighborhood.coord K x (t.s v) ≠ 0
  rw [t.coord]
  rfl

theorem mem_projected (x : K.Realization) (a : Finset V) :
    OrbitCover.projection t.map x ∈ projected t a ↔
      a ⊆ x.val.support ∨ a.image t.s ⊆ x.val.support := by
  have flip : a ⊆ (t.map x).val.support ↔ a.image t.s ⊆ x.val.support := by
    simp only [Finset.image_subset_iff]
    exact forall_congr' fun v => imp_congr_right fun _ => support_flip t x v
  constructor
  · rintro ⟨y,hy,e⟩
    rcases (OrbitCover.same_fiber t.map t.map_involutive).1 e with rfl | rfl
    · exact Or.inl ((common_iff _ _).1 hy)
    · exact Or.inr (flip.1 ((common_iff _ _).1 hy))
  · rintro (h|h)
    · exact ⟨x,(common_iff _ _).2 h,rfl⟩
    · exact ⟨t.map x,(common_iff _ _).2 (flip.2 h),(OrbitCover.same_fiber _ t.map_involutive).2 (.inr rfl)⟩

theorem open_projected (a : Finset V) : IsOpen (projected t a) := by
  let := OrbitCover.signs t.map t.map_involutive
  apply t.principal_cover.isCoveringMap.isOpenMap
  have eq : Stars.common K a = ⋂ v ∈ a, Stars.star K v := by ext; simp [Stars.common,Stars.star]
  rw [eq]
  exact isOpen_biInter_finset fun v _ => Stars.open_star K v

private theorem rank_fiber {v w : V} (h : rank t.s v = rank t.s w) :
    v = w ∨ v = t.s w := by
  rcases le_total v (t.s v) with hv | hv <;> rcases le_total w (t.s w) with hw | hw
  · exact Or.inl (by simpa [rank,min_eq_left hv,min_eq_left hw] using h)
  · exact Or.inr (by simpa [rank,min_eq_left hv,min_eq_right hw] using h)
  · have he : t.s v = w := by simpa [rank,min_eq_right hv,min_eq_left hw] using h
    exact Or.inr (by rw [←he,t.ss v])
  · exact Or.inl (t.s.injective (by simpa [rank,min_eq_right hv,min_eq_right hw] using h))

theorem mem_vertex (x : K.Realization) (v : V) :
    OrbitCover.projection t.map x ∈ projected t {v} ↔
      rank t.s v ∈ x.val.support.image (rank t.s) := by
  rw [mem_projected]
  simp only [Finset.image_singleton,Finset.singleton_subset_iff]
  constructor
  · rintro (h|h)
    · exact Finset.mem_image_of_mem _ h
    · exact Finset.mem_image.mpr ⟨_,h,FaceOrder.rank_flip t v⟩
  · rintro h
    obtain ⟨w,hw,e⟩ := Finset.mem_image.mp h
    rcases rank_fiber t e with e | e
    · exact Or.inl (e ▸ hw)
    · exact Or.inr (e ▸ hw)

/-- The projected vertex stars cover the quotient. -/
theorem cover (b : QuotientSpace t) : ∃ v : V, b ∈ projected t {v} := by
  let := OrbitCover.signs t.map t.map_involutive
  obtain ⟨x,rfl⟩ := t.principal_cover.surjective b
  obtain ⟨v,hv⟩ := K.isRelLowerSet_faces.prop_of_mem (K.support_mem x)
  exact ⟨v,(mem_vertex t x v).2 (Finset.mem_image_of_mem _ hv)⟩

omit [LinearOrder V] in
private theorem nonempty_common (a : Finset V) (ha : a ∈ K) : (Stars.common K a).Nonempty := by
  let F : Face K := ⟨a,ha⟩
  let b : K.Realization := ⟨K.faceBarycenter F,mem_realization_iff.mpr ⟨a,ha,K.faceBarycenter_mem F⟩⟩
  refine ⟨b,fun v hv => ?_⟩
  change 0 < K.faceBarycenter F v
  simp only [faceBarycenter_apply,F,hv,ite_true]
  exact inv_pos.mpr (Nat.cast_pos.mpr (K.isRelLowerSet_faces.prop_of_mem ha).card_pos)

/-- The projection identifies each nonempty common star with its image. -/
def homeomorph (a : Finset V) (ha : a.Nonempty) : Stars.common K a ≃ₜ projected t a := by
  let := OrbitCover.signs t.map t.map_involutive
  let f (x : Stars.common K a) := OrbitCover.projection t.map x.val
  have op : IsOpen (Stars.common K a) := by
    rw [show Stars.common K a = ⋂ v ∈ a, Stars.star K v by ext; simp [Stars.common,Stars.star]]
    exact isOpen_biInter_finset fun v _ => Stars.open_star K v
  have hf : IsOpenEmbedding f := by
    apply isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    refine ⟨(OrbitCover.projection _).continuous.comp continuous_subtype_val,?_,
      t.principal_cover.isCoveringMap.isOpenMap.domRestrict op⟩
    intro x y eq
    rcases (OrbitCover.same_fiber _ t.map_involutive).1 eq with e | e
    · exact Subtype.ext e
    obtain ⟨v,hv⟩ := ha
    have hy := (common_iff a y.val).1 y.property hv
    have hx := (common_iff a x.val).1 x.property hv
    rw [e] at hx
    exact (t.noPair _ (K.support_mem y) v hy ((support_flip t y v).1 hx)).elim
  exact hf.toIsEmbedding.toHomeomorph.trans (Homeomorph.setCongr (Set.image_eq_range _ _).symm)

theorem contractible [Finite V] (a : Finset V) (ha : a ∈ K) : ContractibleSpace (projected t a) := by
  let hn := K.isRelLowerSet_faces.prop_of_mem ha
  let := Stars.contraction K a hn (nonempty_common a ha)
  exact (homeomorph t a hn).symm.contractibleSpace

private theorem same_subface {c a b : Finset V} (hc : c ∈ K) (ha : a ⊆ c) (hb : b ⊆ c)
    (e : a.image (rank t.s) = b.image (rank t.s)) : a = b := by
  have sub {d f : Finset V} (hd : d ⊆ c) (hf : f ⊆ c) (h : d.image (rank t.s) ⊆ f.image (rank t.s)) : d ⊆ f := by
    intro v hv
    obtain ⟨w,hw,eq⟩ := Finset.mem_image.mp (h (Finset.mem_image_of_mem _ hv))
    exact (FaceOrder.rank_inj t hc (hf hw) (hd hv) eq) ▸ hw
  exact Finset.Subset.antisymm (sub ha hb e.le) (sub hb ha e.ge)

theorem projected_flip (a : Finset V) : projected t (a.image t.s) = projected t a := by
  ext b
  induction b using Quot.ind with | _ x =>
    change OrbitCover.projection t.map x ∈ projected t (a.image t.s) ↔ OrbitCover.projection t.map x ∈ projected t a
    rw [mem_projected,mem_projected]
    rw [Finset.image_image,show t.s ∘ t.s = id from funext t.ss,Finset.image_id]
    exact or_comm

/-- Two pieces of the same vertex-star intersection meeting at a point have the same orbit key. -/
theorem key_eq_of_intersects {a b : Finset V} (e : a.image (rank t.s) = b.image (rank t.s))
    (h : (projected t a ∩ projected t b).Nonempty) : key t.s a = key t.s b := by
  obtain ⟨q,⟨x,hx,rfl⟩,hy⟩ := h
  have ha := (common_iff a x).1 hx
  apply (key_eq _ t.ss).2
  rcases (mem_projected t x b).1 hy with hb | hb
  · exact Or.inl (same_subface t (K.support_mem x) ha hb e)
  · apply Or.inr (same_subface t (K.support_mem x) ha hb _)
    rw [Finset.image_image,show rank t.s ∘ t.s = rank t.s from funext (FaceOrder.rank_flip t)]
    exact e

/-- Every nonempty family of projected vertex stars intersects in the union of the
face-orbit pieces with precisely those vertex orbits. -/
theorem intersection (T : Finset V) (hT : T.Nonempty) :
    (⋂ v ∈ T, projected t {v}) =
      ⋃ (a : Finset V) (_ : a ∈ K ∧ a.image (rank t.s) = T.image (rank t.s)), projected t a := by
  ext q
  simp only [Set.mem_iInter,Set.mem_iUnion]
  constructor
  · intro h
    induction q using Quot.ind with | _ x =>
      let A := T.image (rank t.s)
      have sub : A ⊆ x.val.support.image (rank t.s) := by
        intro i hi
        obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hi
        exact (mem_vertex t x v).1 (h v hv)
      let a := x.val.support.filter (fun v => rank t.s v ∈ A)
      have eq : a.image (rank t.s) = A := by
        ext i
        constructor
        · intro ha
          obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha
          exact (Finset.mem_filter.mp hv).2
        · intro hi
          obtain ⟨v,hv,e⟩ := Finset.mem_image.mp (sub hi)
          exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨hv,e ▸ hi⟩,e⟩
      have hA : A.Nonempty := hT.image (rank t.s)
      have ha : a.Nonempty := Finset.image_nonempty.mp (eq.symm ▸ hA)
      exact ⟨a,⟨K.isRelLowerSet_faces.mem_of_le (K.support_mem x) (Finset.filter_subset _ _) ha,eq⟩,
        (mem_projected t x a).2 (.inl (Finset.filter_subset _ _))⟩
  · rintro ⟨a,⟨_,eq⟩,x,hx,rfl⟩ v hv
    apply (mem_vertex t x v).2
    apply Finset.image_mono _ ((common_iff a x).1 hx)
    rw [eq]
    exact Finset.mem_image_of_mem _ hv

end TopologicalFLM.Algorithms.Sheets.FaceStars
