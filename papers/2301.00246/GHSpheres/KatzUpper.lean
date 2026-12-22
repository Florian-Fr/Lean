module

public import GHSpheres.KatzStrict
public import GHSpheres.KatzCompat
public import GHSpheres.KatzDecomposition

@[expose] public section

/-!
# A flag complex model for the upper part

A face of the strict Rips complex spanning the origin contains a tetrahedron
about the origin. Send each such face to all the tetrahedra it contains.
Conversely, send a family of mutually compatible tetrahedra to the union of
their vertices. These monotone maps induce homotopy equivalences of the two
order complexes, since one composite is increasing and the other decreasing
relative to the identity.
-/

noncomputable section
namespace GHSpheres.Katz

open TopComb TopComb.Rips Finset TauCeti.SetLike TauCeti.AbstractSimplicialComplex
open scoped RealInnerProductSpace ContinuousMap Classical

local notation "E" => EuclideanSpace ℝ (Fin 3)

variable {q : ℝ}

/-- The flag complex of compatible tetrahedra. -/
abbrev compatComplex (q : ℝ) (hb : q < cutoff) :=
  FlagComplex.complex (compatGraph q hb) (compatRefl q hb)

namespace Upper

/-- The four vertices as points of the unit sphere. -/
def verts (u : Unordered q) : Finset (S 2) :=
  ((points u).finite_toSet.preimage
    (Subtype.val_injective.injOn (s := (Subtype.val : S 2 → E) ⁻¹' ↑(points u)))).toFinset

theorem mem_verts (u : Unordered q) (x : S 2) :
    x ∈ verts u ↔ x.val ∈ points u := by
  rw [verts, Set.Finite.mem_toFinset]
  rfl

theorem image_verts (u : Unordered q) : (verts u).image Subtype.val = points u := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact (mem_verts _ _).mp hy
  intro hx
  let a : S 2 := ⟨x, by simpa using points_unit u x hx⟩
  exact mem_image.mpr ⟨a, (mem_verts u a).mpr hx, rfl⟩

theorem verts_injective (hb : q < cutoff) : Function.Injective (verts (q := q)) := by
  intro u v he
  exact points_injective hb (by rw [← image_verts, he, image_verts])

/-- The finite set of all admissible tetrahedra supported on a given face. -/
def within (hb : q < cutoff) (s : Finset (S 2)) : Finset (Unordered q) :=
  (s.powerset.finite_toSet.preimage (verts_injective hb).injOn).toFinset

theorem mem_within (hb : q < cutoff) (s : Finset (S 2)) (u : Unordered q) :
    u ∈ within hb s ↔ verts u ⊆ s := by
  rw [within, Set.Finite.mem_toFinset]
  exact mem_powerset

private theorem some_tetra (hb : q < cutoff) (s : Finset (S 2))
    (hd : ∀ x ∈ s, ∀ y ∈ s, -q < ⟪x.val, y.val⟫)
    (hz : (0 : E) ∈ convexHull ℝ (Subtype.val '' (s : Set (S 2)))) :
    (within hb s).Nonempty := by
  let A := s.image Subtype.val
  have hu (x : E) (hx : x ∈ A) : ‖x‖ = 1 := by
    obtain ⟨y, _, rfl⟩ := mem_image.mp hx
    exact Rips.unit y
  have hp (x : E) (hx : x ∈ A) (y : E) (hy : y ∈ A) : -q < ⟪x, y⟫ := by
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
    exact hd _ hv _ hw
  have ha : Small A := ⟨hu, fun x hx y hy => (neg_lt_neg hb).trans (hp x hx y hy)⟩
  obtain ⟨T, hT, hc, ht⟩ := exists_tetra hu ha.half (by rwa [show A = _ from rfl, coe_image])
  let e := (equivFinOfCardEq hc).symm
  let v := fun i => (e i).val
  have hr : Set.range v = (T : Set E) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (e i).property
    intro hx
    exact ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
  let w : Ordered q := ⟨v, fun i => hu _ (hT (e i).property),
    fun i j => hp _ (hT (e i).property) _ (hT (e j).property), by rw [hr]; exact ht⟩
  refine ⟨forget w, (mem_within _ _ _).mpr ?_⟩
  intro x hx
  have hmem := (mem_verts _ _).mp hx
  rw [points_forget] at hmem
  obtain ⟨i, _, he⟩ := mem_image.mp hmem
  have hx' : x.val ∈ A := he ▸ hT (e i).property
  obtain ⟨y, hy, he'⟩ := mem_image.mp hx'
  exact Subtype.val_injective he' ▸ hy

variable {r : ℝ} (hr : r < Real.pi) (h0 : 0 < r) (hb : -Real.cos r < cutoff)

local notation "R" => strictVR hr h0
local notation "F" => compatComplex (-Real.cos r) hb

abbrev UpperFace :=
  ↥((Split.low R (R ⊓ hemi).toPreAbstractSimplicialComplex)ᶜ : Set (Face R))

include hr h0 in
private theorem compatible_iff (u v : Unordered (-Real.cos r)) :
    Compatible u v ↔ ∀ a ∈ verts u, ∀ b ∈ verts v, θ a b < r := by
  simp only [angle_lt_iff hr h0]
  constructor
  · intro h a ha b hb
    simpa only [neg_neg] using h _ ((mem_verts _ _).mp ha) _ ((mem_verts _ _).mp hb)
  intro h a ha b hb
  rw [← image_verts] at ha hb
  obtain ⟨a', ha', rfl⟩ := mem_image.mp ha
  obtain ⟨b', hb', rfl⟩ := mem_image.mp hb
  rw [neg_neg]
  exact h _ ha' _ hb'

/-- The tetrahedra in a single upper face are pairwise compatible. -/
private def collect : UpperFace hr h0 →o Face F where
  toFun s := by
    refine ⟨within hb s.val.val, ?_⟩
    constructor
    · apply some_tetra hb _ _ ((mem_upper _).mp s.property)
      intro x hx y hy
      rw [neg_neg]
      exact (angle_lt_iff hr h0 x y).mp (s.val.property.2 _ hx _ hy)
    intro u hu v hv
    exact (compatible_iff hr h0 _ _).mpr fun x hx y hy =>
      s.val.property.2 _ ((mem_within _ _ _).mp hu hx) _ ((mem_within _ _ _).mp hv hy)
  monotone' := by
    intro s t h
    apply face_le_iff.mpr
    intro u hu
    exact (mem_within hb t.val.val u).mpr (((mem_within hb s.val.val u).mp hu).trans
      (face_le_iff.mp (show s.val ≤ t.val from h)))

private theorem union_zero (T : Face F) :
    (0 : E) ∈ convexHull ℝ (Subtype.val '' (T.val.biUnion verts : Set (S 2))) := by
  obtain ⟨u, hu⟩ := T.property.1
  apply convexHull_mono _ (points_zero u)
  rw [← image_verts, coe_image]
  exact Set.image_mono (coe_subset.mpr fun _ ha => mem_biUnion.mpr ⟨u, hu, ha⟩)

private theorem union_face (T : Face F) : T.val.biUnion verts ∈ R := by
  constructor
  · obtain ⟨u, hu⟩ := T.property.1
    have hn := points_nonempty u
    rw [← image_verts, image_nonempty] at hn
    obtain ⟨x, hx⟩ := hn
    exact ⟨x, mem_biUnion.mpr ⟨u, hu, hx⟩⟩
  intro a ha b hb
  obtain ⟨u, hu, ha'⟩ := mem_biUnion.mp ha
  obtain ⟨v, hv, hb'⟩ := mem_biUnion.mp hb
  exact (compatible_iff hr h0 _ _).mp (T.property.2 _ hu _ hv) a ha' b hb'

/-- A nonempty clique of tetrahedra spans one upper face. -/
private def gather : Face F →o UpperFace hr h0 where
  toFun T := ⟨⟨T.val.biUnion verts, union_face hr h0 hb T⟩,
    (mem_upper _).mpr (union_zero hb T)⟩
  monotone' := fun _ _ h =>
    show (⟨_, _⟩ : Face R) ≤ ⟨_, _⟩ from
      face_le_iff.mpr (biUnion_subset_biUnion_of_subset_left verts (face_le_iff.mp h))

private theorem gather_collect :
    (gather hr h0 hb).comp (collect hr h0 hb) ≤ OrderHom.id := by
  intro s
  change ((gather hr h0 hb) _).val ≤ s.val
  apply face_le_iff.mpr
  intro a ha
  change a ∈ (within hb s.val.val).biUnion verts at ha
  obtain ⟨v, hv, ha'⟩ := mem_biUnion.mp ha
  exact (mem_within _ _ _).mp hv ha'

private theorem collect_gather :
    OrderHom.id ≤ (collect hr h0 hb).comp (gather hr h0 hb) := by
  intro T
  apply face_le_iff.mpr
  intro u hu
  exact (mem_within hb (T.val.biUnion verts) u).mpr fun _ hx =>
    mem_biUnion.mpr ⟨u, hu, hx⟩

private theorem order_equiv {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (f : P →o Q) (g : Q →o P) (h : g.comp f ≤ OrderHom.id) (k : OrderHom.id ≤ f.comp g) :
    Nonempty ((orderComplex P).Realization ≃ₕ (orderComplex Q).Realization) := by
  refine ⟨⟨(orderComplexMap f).realizationMap, (orderComplexMap g).realizationMap, ?_, ?_⟩⟩
  · have he := PaperLib.AbstractSimplicialComplex.orderComplexMap_homotopic_of_le h
    rwa [orderComplexMap_id, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_id,
      orderComplexMap_comp, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp] at he
  · have he := (PaperLib.AbstractSimplicialComplex.orderComplexMap_homotopic_of_le k).symm
    rwa [orderComplexMap_id, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_id,
      orderComplexMap_comp, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp] at he

end Upper

/-- Upper part of the strict Rips complex in Remark 5.7 of arXiv:2301.00246.
The target is the flag complex on unordered spherical tetrahedra, with adjacency
given by the strict diameter bound on their union. -/
theorem upper_equiv {r : ℝ} (hr : r < Real.pi) (h0 : 0 < r) (hb : -Real.cos r < cutoff) :
    Nonempty ((upperPart (strictVR hr h0)).Realization ≃ₕ
      (compatComplex (-Real.cos r) hb).Realization) := by
  obtain ⟨e⟩ := Upper.order_equiv (Upper.collect hr h0 hb) (Upper.gather hr h0 hb)
    (Upper.gather_collect hr h0 hb) (Upper.collect_gather hr h0 hb)
  exact ⟨e.trans (baryHomeo (compatComplex _ hb)).toHomotopyEquiv⟩

end GHSpheres.Katz
