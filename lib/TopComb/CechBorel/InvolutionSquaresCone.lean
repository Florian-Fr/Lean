module

public import TopComb.Cech.UnitSpheres
public import TopComb.CechBorel.InvolutionSquaresSpheres

/-!
# Steenrod squares on the mapping cone

* `Cech.MapCone f`: the mapping cone `Y ∪_f CS` of a map `f : S → Y`, the quotient of the mapping
  cylinder in which the face `{0} × S` is identified to one point; it is a compact Hausdorff space
  for compact Hausdorff spaces `S` and `Y`.
* `Cech.sq_mapCone_ne_zero_iff`: for `k > 0` the square `Sqᵏ` is nonzero on `Ȟⁿ(Y ∪_f CS; ℤ₂)` if
  and only if it is nonzero on `Ȟⁿ(M_f, S; ℤ₂)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.Smith Set Topology
open TauCeti TauCeti.MappingCylinder TopComb.MappingCylinder

namespace TopComb.Cech

section Cone

variable {S Y : Type} [TopologicalSpace S] [TopologicalSpace Y] (f : C(S, Y))

/-- The relation on the mapping cylinder that identifies the points of the face `{0} × S`. -/
def mapConeSetoid : Setoid (MappingCylinder f) where
  r a b := a = b ∨ a ∈ range (incl f) ∧ b ∈ range (incl f)
  iseqv := by
    refine ⟨fun _ => Or.inl rfl, fun h => ?_, fun h h' => ?_⟩
    · exact h.imp Eq.symm And.symm
    · rcases h with rfl | h
      · exact h'
      · rcases h' with rfl | h'
        · exact Or.inr h
        · exact Or.inr ⟨h.1, h'.2⟩

/-- **The mapping cone** `Y ∪_f CS` of a map `f : S → Y`: the mapping cylinder of `f` with the face
`{0} × S` identified to one point. (For empty `S` this is `Y`, without a further point.) -/
def MapCone : Type := Quotient (mapConeSetoid f)

instance : TopologicalSpace (MapCone f) := inferInstanceAs (TopologicalSpace (Quotient _))

/-- The projection of the mapping cylinder onto the mapping cone. -/
def toMapCone : C(MappingCylinder f, MapCone f) := ⟨Quotient.mk _, continuous_quotient_mk'⟩

theorem toMapCone_eq_iff {a b : MappingCylinder f} : toMapCone f a = toMapCone f b ↔
    a = b ∨ a ∈ range (incl f) ∧ b ∈ range (incl f) :=
  Quotient.eq (r := mapConeSetoid f)

theorem surjective_toMapCone : Function.Surjective (toMapCone f) := Quotient.mk_surjective

theorem isQuotientMap_toMapCone : IsQuotientMap (toMapCone f) := isQuotientMap_quotient_mk'

/-- The image of the face `{0} × S` in the mapping cone: one point, or empty for empty `S`. -/
def mapConeVertex : Set (MapCone f) := toMapCone f '' range (incl f)

theorem toMapCone_preimage_vertex : toMapCone f ⁻¹' mapConeVertex f = range (incl f) := by
  refine (subset_preimage_image _ _).antisymm' fun a ⟨b, hb, h⟩ => ?_
  rcases (toMapCone_eq_iff f).1 h with rfl | h
  · exact hb
  · exact h.2

instance [CompactSpace S] [CompactSpace Y] : CompactSpace (MapCone f) :=
  have : CompactSpace (MappingCylinder f) := MappingCylinder.compactSpace f
  (surjective_toMapCone f).compactSpace (toMapCone f).continuous

theorem mem_range_incl_iff_height {a : MappingCylinder f} :
    a ∈ range (incl f) ↔ height f a = 0 := by
  induction a using ind with
  | cyl q => rw [height_mkCyl, ← q.eta, mkCyl_mem_range_incl_iff]
  | base y =>
    rw [height_mkBase]
    exact iff_of_false (mkBase_notMem_range_incl _) one_ne_zero

/-- The height on the mapping cone. -/
def mapConeHeight : C(MapCone f, unitInterval) :=
  ⟨Quotient.lift (height f) fun a b h => by
      rcases h with rfl | ⟨ha, hb⟩
      · rfl
      · exact ((mem_range_incl_iff_height f).1 ha).trans ((mem_range_incl_iff_height f).1 hb).symm,
    (height f).continuous.quotient_lift _⟩

theorem isOpen_image_toMapCone {U : Set (MappingCylinder f)} (hU : IsOpen U)
    (h : Disjoint U (range (incl f))) : IsOpen (toMapCone f '' U) := by
  rw [← (isQuotientMap_toMapCone f).isOpen_preimage]
  convert hU using 1
  refine (subset_preimage_image _ _).antisymm' fun a ⟨b, hb, hab⟩ => ?_
  rcases (toMapCone_eq_iff f).1 hab with rfl | hab
  · exact hb
  · exact absurd hab.1 (disjoint_left.1 h hb)

instance [T2Space S] [T2Space Y] : T2Space (MapCone f) := by
  refine ⟨fun x y hxy => ?_⟩
  by_cases hh : mapConeHeight f x = mapConeHeight f y
  · obtain ⟨a, rfl⟩ := surjective_toMapCone f x
    obtain ⟨b, rfl⟩ := surjective_toMapCone f y
    have hab : a ≠ b := fun h => hxy (congrArg _ h)
    have ha : a ∉ range (incl f) := fun ha => hxy ((toMapCone_eq_iff f).2 (Or.inr ⟨ha,
      (mem_range_incl_iff_height f).2 (hh.symm.trans ((mem_range_incl_iff_height f).1 ha))⟩))
    have hb : b ∉ range (incl f) := fun hb => hxy ((toMapCone_eq_iff f).2 (Or.inr
      ⟨(mem_range_incl_iff_height f).2 (hh.trans ((mem_range_incl_iff_height f).1 hb)), hb⟩))
    have hc : IsOpen (range (incl f))ᶜ :=
      (isClosedEmbedding_incl (f := f)).isClosed_range.isOpen_compl
    obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := t2_separation hab
    refine ⟨toMapCone f '' (U ∩ (range (incl f))ᶜ), toMapCone f '' (V ∩ (range (incl f))ᶜ),
      isOpen_image_toMapCone f (hU.inter hc) (disjoint_compl_left.mono_left inter_subset_right),
      isOpen_image_toMapCone f (hV.inter hc) (disjoint_compl_left.mono_left inter_subset_right),
      ⟨a, ⟨haU, ha⟩, rfl⟩, ⟨b, ⟨hbV, hb⟩, rfl⟩, disjoint_left.2 ?_⟩
    rintro _ ⟨c, hc, rfl⟩ ⟨d, hd, hcd⟩
    rcases (toMapCone_eq_iff f).1 hcd with rfl | hcd
    · exact disjoint_left.1 hUV hc.1 hd.1
    · exact hd.2 hcd.1
  · exact separated_by_continuous (mapConeHeight f).continuous hh

end Cone

section Squares

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- A map of pairs that induces bijections in the degrees `n` and `m` preserves and reflects the
property that `Sqⁱ` is not zero from degree `n` to degree `m`. -/
theorem sq_ne_zero_iff_of_bijective {g : X → Y} (hg : Continuous g) {A : Set X} {B : Set Y}
    (hAB : A ⊆ g ⁻¹' B) {i n m : ℕ} (h : i + n = m)
    (hb : ∀ j, j = n ∨ j = m → Function.Bijective (cohomologyMap (G := PUnit.{1}) .rel
      (fieldCoeff.{0, u} (ZMod 2)) j hg (fun _ _ => rfl) hAB).hom) :
    sq A i n m h ≠ 0 ↔ sq B i n m h ≠ 0 := by
  refine not_congr ⟨fun h0 => ModuleCat.hom_ext (LinearMap.ext fun x => ?_),
    fun h0 => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)⟩
  · refine (hb m (Or.inr rfl)).1 ((cohomologyMap_sq hg hAB i n m h x).trans ?_)
    rw [h0]
    exact (map_zero _).symm
  · obtain ⟨y, rfl⟩ := (hb n (Or.inl rfl)).2 x
    refine (cohomologyMap_sq hg hAB i n m h y).symm.trans ?_
    rw [h0]
    exact map_zero _

variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T] [CompactSpace S] [T2Space S]
  [CompactSpace T] [T2Space T] (f : C(S, T))

/-- **The squares on the mapping cone**: for `k > 0`, `Sqᵏ` is nonzero on `Ȟⁿ(T ∪_f CS; ℤ₂)` if and
only if it is nonzero on `Ȟⁿ(M_f, S; ℤ₂)`. -/
theorem sq_mapCone_ne_zero_iff {k n m : ℕ} (hk : 0 < k) (h : k + n = m) :
    sq (∅ : Set (MapCone f)) k n m h ≠ 0 ↔ sq (range (incl f)) k n m h ≠ 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact iff_of_false (fun h0 => h0 (sq_eq_zero h hk)) fun h0 => h0 (sq_eq_zero h hk)
  have : CompactSpace (MappingCylinder f) := MappingCylinder.compactSpace f
  rw [sq_ne_zero_iff_of_bijective (toMapCone f).continuous
    (toMapCone_preimage_vertex f).ge h fun j _ => bijective_cohomologyMap_of_relHomeomorph _ j
      (toMapCone f).continuous (surjective_toMapCone f) (toMapCone_preimage_vertex f)
      fun a ha b hb hab => ((toMapCone_eq_iff f).1 hab).resolve_right fun h => ha h.1]
  refine sq_ne_zero_iff_of_bijective continuous_id (empty_subset _) h fun j hj => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  rcases isEmpty_or_nonempty S with hS | ⟨⟨s⟩⟩
  · have h0 : mapConeVertex f = ∅ := by
      rw [mapConeVertex, range_eq_empty, image_empty]
    have key : ∀ {B : Set (MapCone f)} (hB : B = ∅), Function.Bijective (cohomologyMap
        (G := PUnit.{1}) .rel (fieldCoeff.{0, 0} (ZMod 2)) (j + 1) continuous_id (fun _ _ => rfl)
          (empty_subset (id ⁻¹' B))).hom := by
      rintro _ rfl
      rw [cohomologyMap_eq_id .rel _ _ _ _ rfl _]
      exact Function.bijective_id
    exact key h0
  · have h0 : mapConeVertex f = {toMapCone f (incl f s)} := by
      refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨_, ⟨s, rfl⟩, rfl⟩)
      rintro _ ⟨a, ha, rfl⟩
      exact (toMapCone_eq_iff f).2 (Or.inr ⟨ha, ⟨s, rfl⟩⟩)
    have h1 := bijective_restrictMap_singleton (fieldCoeff.{0, 0} (ZMod 2))
      (toMapCone f (incl f s)) j
    have key : ∀ {B : Set (MapCone f)} (hB : B = {toMapCone f (incl f s)}), Function.Bijective
        (cohomologyMap (G := PUnit.{1}) .rel (fieldCoeff.{0, 0} (ZMod 2)) (j + 1) continuous_id
          (fun _ _ => rfl) (empty_subset (id ⁻¹' B))).hom := by
      rintro _ rfl
      rw [cohomologyMap_id_eq_cohomologyMapOfSubset]
      exact h1
    exact key h0

end Squares

end TopComb.Cech
