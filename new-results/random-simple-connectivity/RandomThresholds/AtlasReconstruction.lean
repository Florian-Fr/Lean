import RandomThresholds.OrdinaryAtlasEntropy
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Finset
open scoped Classical
namespace RandomThresholds
open PlanarEnumeration

/-- Explicitly encode actual removed triangle slots, preserving the
precise triangular faces rather than counting arbitrary subsets. -/
def encodeTriangleErasures {q b : ℕ} (E : Finset (Finset (Fin q)))
    (hE : ∀ g∈E,g.card=3) (hb : E.card≤b) : TriangleErasures q b :=
  ⟨E.attach.map ⟨fun (g : ↥E) => ⟨g.val,hE g.val g.property⟩,
    fun _ _ h => Subtype.ext (congrArg (fun x : {f : Finset (Fin q) // f.card=3} => x.val) h)⟩,
    by simpa using hb⟩

theorem encodeTriangleErasures_decode {q b : ℕ} (E : Finset (Finset (Fin q)))
    (hE : ∀ g∈E,g.card=3) (hb : E.card≤b) :
    (encodeTriangleErasures E hE hb).val.image Subtype.val=E := by
  ext f
  constructor
  · intro hf
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hf
    obtain ⟨u,_,hu⟩ := mem_map.mp hg
    exact (congrArg (fun t : {f : Finset (Fin q) // f.card=3} => t.val) hu) ▸ u.property
  · intro hf
    exact mem_image.mpr ⟨⟨f,hE f hf⟩,mem_map.mpr ⟨⟨f,hf⟩,mem_attach _ _,rfl⟩,rfl⟩

/-- A lost actual original triangle lifts to a triangle in chart role slots,
provided every actual vertex is represented. -/
theorem lift_actual_triangle {Q n : ℕ} (label : Fin Q→Fin n)
    (g : Finset (Fin n)) (hg : g.card=3)
    (hlabel : ∀ v∈g,∃ i,label i=v) :
    ∃ t : {f : Finset (Fin Q) // f.card=3},t.val.image label=g := by
  have h : ∀ v : g,∃ i,label i=v.val := fun v => hlabel v.val v.property
  choose a ha using h
  have hinj : Function.Injective a := fun u v h => Subtype.ext ((ha u).symm.trans ((congrArg label h).trans (ha v)))
  let T := g.attach.image a
  have hcard : T.card=3 := by rw [show T=g.attach.image a from rfl,card_image_of_injective _ hinj,card_attach,hg]
  refine ⟨⟨T,hcard⟩,?_⟩
  ext v
  constructor
  · intro hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    obtain ⟨u,_,rfl⟩ := mem_image.mp hi
    rw [ha u]
    exact u.property
  · intro hv
    exact mem_image.mpr ⟨a ⟨v,hv⟩,mem_image.mpr ⟨⟨v,hv⟩,mem_attach _ _,rfl⟩,ha _⟩

theorem lift_actual_lost_triangles {Q n R : ℕ} (label : Fin Q→Fin n)
    (L : Finset (Finset (Fin n))) (hL : ∀ g∈L,g.card=3)
    (hlabel : ∀ g∈L,∀ v∈g,∃ i,label i=v) (hR : L.card≤R) :
    ∃ T : TriangleErasures Q R,T.val.image (fun f => f.val.image label)=L := by
  have h : ∀ g : L,∃ t : {f : Finset (Fin Q) // f.card=3},t.val.image label=g.val :=
    fun g => lift_actual_triangle label g.val (hL g.val g.property) (hlabel g.val g.property)
  choose a ha using h
  let T := L.attach.image a
  have hcard : T.card≤R := (card_image_le.trans (by rw [card_attach]; exact hR))
  refine ⟨⟨T,hcard⟩,?_⟩
  ext g
  constructor
  · intro hg
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hg
    obtain ⟨u,_,rfl⟩ := mem_image.mp ht
    rw [ha u]; exact u.property
  · intro hg
    exact mem_image.mpr ⟨a ⟨g,hg⟩,mem_image.mpr ⟨⟨g,hg⟩,mem_attach _ _,rfl⟩,ha _⟩

/-- Flatten arbitrary actual chart role label maps and the extra lost
triangle labels without introducing any additional random labels. -/
def flattenAtlasLabels {m extra n : ℕ} (q : Fin m→ℕ)
    (labels : ∀ i,Fin (q i)→Fin n) (additional : Fin extra→Fin n) :
    Fin ((∑ i,q i)+extra)→Fin n :=
  fun v => (Sum.elim (fun p : Σ i : Fin m,Fin (q i) => labels p.1 p.2) additional)
    ((atlasRoleIndex m extra q).symm v)

theorem flattenAtlasLabels_chart {m extra n : ℕ} (q : Fin m→ℕ)
    (labels : ∀ i,Fin (q i)→Fin n) (additional : Fin extra→Fin n)
    (i : Fin m) (v : Fin (q i)) :
    flattenAtlasLabels q labels additional (atlasRoleIndex m extra q (.inl ⟨i,v⟩))=labels i v := by
  simp [flattenAtlasLabels]

theorem flattenAtlasLabels_extra {m extra n : ℕ} (q : Fin m→ℕ)
    (labels : ∀ i,Fin (q i)→Fin n) (additional : Fin extra→Fin n) (v : Fin extra) :
    flattenAtlasLabels q labels additional (atlasRoleIndex m extra q (.inr v))=additional v := by
  simp [flattenAtlasLabels]

/-- Actual marked chart data returned by the geometric catalogue theorem
is represented by the finite probability atlas code. Erasures may be
intersected with actual chart triangles without changing its support. -/
theorem marked_atlas_reconstruction {m extra n R : ℕ} (q J b : Fin m→ℕ)
    (C : ∀ i,MarkedClass (Fin (q i)) (J i))
    (labels : ∀ i,Fin (q i)→Fin n) (additional : Fin extra→Fin n)
    (E : ∀ i,Finset (Finset (Fin (q i)))) (hE : ∀ i,(E i).card≤b i)
    (L : Finset (Finset (Fin n))) (hL : ∀ g∈L,g.card=3)
    (hlabel : ∀ g∈L,∀ v∈g,∃ i,flattenAtlasLabels q labels additional i=v)
    (hR : L.card≤R) :
    let W := (univ.image (flattenAtlasLabels q labels additional)).card
    ∃ A : MarkedSheetAtlas m extra W n R q J b,
      A.2.1.val=flattenAtlasLabels q labels additional ∧ markedAtlasTriangles A =
      (univ.biUnion fun i : Fin m => (chartTriangles (C i) \ E i).image
        (fun f => f.image (labels i))) ∪ L := by
  let l := flattenAtlasLabels q labels additional
  let W := (univ.image l).card
  let E' (i : Fin m) := E i ∩ chartTriangles (C i)
  have hE' (i : Fin m) (g : Finset (Fin (q i))) (hg : g∈E' i) : g.card=3 :=
    (mem_chartTriangles (C i) g).mp (mem_inter.mp hg).2 |>.2
  have hb (i : Fin m) : (E' i).card≤b i := (card_le_card inter_subset_left).trans (hE i)
  obtain ⟨T,hT⟩ := lift_actual_lost_triangles l L hL hlabel hR
  let A : MarkedSheetAtlas m extra W n R q J b :=
    (fun i => (C i,encodeTriangleErasures (E' i) (hE' i) (hb i)),⟨l,rfl⟩,T)
  refine ⟨A,rfl,?_⟩
  unfold markedAtlasTriangles
  change (univ.biUnion fun i : Fin m => (chartTriangles (C i) \ ((encodeTriangleErasures (E' i)
    (hE' i) (hb i)).val.image Subtype.val)).image (fun f =>
    f.image (fun v => l (atlasRoleIndex m extra q (.inl ⟨i,v⟩)))))∪
      (T.val.image (fun f => f.val.image l)) = _
  rw [hT]
  congr 1
  apply Finset.biUnion_congr rfl
  intro i _
  rw [encodeTriangleErasures_decode]
  have hdiff : chartTriangles (C i) \ E' i=chartTriangles (C i) \ E i := by
    ext g
    simp [E']
  rw [hdiff]
  congr 1
  funext f
  congr 1
  funext v
  exact flattenAtlasLabels_chart q labels additional i v

theorem ordinary_atlas_reconstruction {m extra n R : ℕ} (q b : Fin m→ℕ)
    (C : ∀ i,RootedSphereClass (Fin (q i)))
    (labels : ∀ i,Fin (q i)→Fin n) (additional : Fin extra→Fin n)
    (E : ∀ i,Finset (Finset (Fin (q i)))) (hE : ∀ i,(E i).card≤b i)
    (L : Finset (Finset (Fin n))) (hL : ∀ g∈L,g.card=3)
    (hlabel : ∀ g∈L,∀ v∈g,∃ i,flattenAtlasLabels q labels additional i=v)
    (hR : L.card≤R) :
    let W := (univ.image (flattenAtlasLabels q labels additional)).card
    ∃ A : OrdinarySheetAtlas m extra W n R q b,
      A.2.1.val=flattenAtlasLabels q labels additional ∧ ordinaryAtlasTriangles A =
      (univ.biUnion fun i : Fin m => (ordinaryChartTriangles (C i) \ E i).image
        (fun f => f.image (labels i))) ∪ L := by
  let l := flattenAtlasLabels q labels additional
  let W := (univ.image l).card
  let E' (i : Fin m) := E i ∩ ordinaryChartTriangles (C i)
  have hE' (i : Fin m) (g : Finset (Fin (q i))) (hg : g∈E' i) : g.card=3 :=
    (mem_filter.mp (mem_inter.mp hg).2).2.2
  have hb (i : Fin m) : (E' i).card≤b i := (card_le_card inter_subset_left).trans (hE i)
  obtain ⟨T,hT⟩ := lift_actual_lost_triangles l L hL hlabel hR
  let A : OrdinarySheetAtlas m extra W n R q b :=
    (fun i => (C i,encodeTriangleErasures (E' i) (hE' i) (hb i)),⟨l,rfl⟩,T)
  refine ⟨A,rfl,?_⟩
  unfold ordinaryAtlasTriangles
  change (univ.biUnion fun i : Fin m => (ordinaryChartTriangles (C i) \ ((encodeTriangleErasures (E' i)
    (hE' i) (hb i)).val.image Subtype.val)).image (fun f =>
    f.image (fun v => l (atlasRoleIndex m extra q (.inl ⟨i,v⟩)))))∪
      (T.val.image (fun f => f.val.image l)) = _
  rw [hT]
  congr 1
  apply Finset.biUnion_congr rfl
  intro i _
  rw [encodeTriangleErasures_decode]
  have hdiff : ordinaryChartTriangles (C i) \ E' i=ordinaryChartTriangles (C i) \ E i := by
    ext g
    simp [E']
  rw [hdiff]
  congr 1
  funext f
  congr 1
  funext v
  exact flattenAtlasLabels_chart q labels additional i v

end RandomThresholds
