import RandomThresholds.LocalGlobalRadialGluing

/-! Exact characterization of the fibers of the three-piece gluing
and the radial replacement. The only overlap is along either marked
rim, with the two old pieces disjoint. -/

namespace RandomThresholds.LocalGlobal
open Set Topology TopComb AbstractSimplicialComplex

noncomputable section

/-- Data for three compact pieces with the specified two seam maps.
The target is filled exactly, and each piece map is injective. -/
structure ThreePiece {L R J : Type*} [TopologicalSpace L] [TopologicalSpace R] [TopologicalSpace J]
    (l : J → L) (r : J → R) (Y : Type*) [TopologicalSpace Y] where
  left : L → Y
  right : R → Y
  collar : J × unitInterval → Y
  continuous_left : Continuous left
  continuous_right : Continuous right
  continuous_collar : Continuous collar
  injective_left : Function.Injective left
  injective_right : Function.Injective right
  injective_collar : Function.Injective collar
  left_right : ∀ a b, left a ≠ right b
  left_collar : ∀ a p, left a = collar p ↔ p.2=0 ∧ a=l p.1
  right_collar : ∀ a p, right a = collar p ↔ p.2=1 ∧ a=r p.1
  cover : ∀ y, y ∈ range left ∨ y ∈ range right ∨ y ∈ range collar

namespace ThreePiece
variable {L R J Y Z : Type*} [TopologicalSpace L] [TopologicalSpace R] [TopologicalSpace J]
  [TopologicalSpace Y] [TopologicalSpace Z] {l : J → L} {r : J → R}
  (P : ThreePiece l r Y) (Q : ThreePiece l r Z)

def allMap : L ⊕ (R ⊕ (J × unitInterval)) → Y :=
  Sum.elim P.left (Sum.elim P.right P.collar)

theorem continuous_allMap : Continuous P.allMap :=
  P.continuous_left.sumElim (P.continuous_right.sumElim P.continuous_collar)

theorem surjective_allMap : Function.Surjective P.allMap := by
  intro y
  rcases P.cover y with ⟨a,rfl⟩|⟨a,rfl⟩|⟨p,rfl⟩
  · exact ⟨Sum.inl a,rfl⟩
  · exact ⟨Sum.inr (Sum.inl a),rfl⟩
  · exact ⟨Sum.inr (Sum.inr p),rfl⟩

theorem allMap_sameFibers (x x' : L ⊕ (R ⊕ (J × unitInterval))) :
    P.allMap x = P.allMap x' ↔ Q.allMap x = Q.allMap x' := by
  rcases x with a|(a|a) <;> rcases x' with b|(b|b)
  all_goals simp only [allMap,Sum.elim_inl,Sum.elim_inr]
  · exact P.injective_left.eq_iff.trans Q.injective_left.eq_iff.symm
  · exact ⟨fun h => False.elim (P.left_right _ _ h),fun h => False.elim (Q.left_right _ _ h)⟩
  · exact (P.left_collar _ _).trans (Q.left_collar _ _).symm
  · exact ⟨fun h => False.elim (P.left_right _ _ h.symm),fun h => False.elim (Q.left_right _ _ h.symm)⟩
  · exact P.injective_right.eq_iff.trans Q.injective_right.eq_iff.symm
  · exact (P.right_collar _ _).trans (Q.right_collar _ _).symm
  · rw [eq_comm (a:=P.collar a),eq_comm (a:=Q.collar a)]
    exact (P.left_collar _ _).trans (Q.left_collar _ _).symm
  · rw [eq_comm (a:=P.collar a),eq_comm (a:=Q.collar a)]
    exact (P.right_collar _ _).trans (Q.right_collar _ _).symm
  · exact P.injective_collar.eq_iff.trans Q.injective_collar.eq_iff.symm

def homeo [CompactSpace L] [CompactSpace R] [CompactSpace J] [T2Space Y] [T2Space Z] :
    Y ≃ₜ Z :=
  homeoOfSameFibers P.allMap Q.allMap P.continuous_allMap Q.continuous_allMap
    P.surjective_allMap Q.surjective_allMap (P.allMap_sameFibers Q)

theorem homeo_left [CompactSpace L] [CompactSpace R] [CompactSpace J] [T2Space Y] [T2Space Z]
    (a : L) : P.homeo Q (P.left a) = Q.left a :=
  homeoOfSameFibers_apply _ _ _ _ _ _ _ (Sum.inl a)

theorem homeo_right [CompactSpace L] [CompactSpace R] [CompactSpace J] [T2Space Y] [T2Space Z]
    (a : R) : P.homeo Q (P.right a) = Q.right a :=
  homeoOfSameFibers_apply _ _ _ _ _ _ _ (Sum.inr (Sum.inl a))

theorem homeo_collar [CompactSpace L] [CompactSpace R] [CompactSpace J] [T2Space Y] [T2Space Z]
    (p : J × unitInterval) : P.homeo Q (P.collar p) = Q.collar p :=
  homeoOfSameFibers_apply _ _ _ _ _ _ _ (Sum.inr (Sum.inr p))

end ThreePiece

namespace RimGluing
variable {α β ι : Type*} [DecidableEq α] [DecidableEq β]
variable {A : AbstractSimplicialComplex α} {B : AbstractSimplicialComplex β}
variable {K : AbstractSimplicialComplex ι} {b : ℕ} (G : RimGluing A B K b)

/-- The actual ordered simplicial gluing is exactly a three-piece
space with the displayed marked seams. -/
def actualThreePiece :
    ThreePiece (fun x => (G.leftRimHomeo x).val) (fun x => (G.rightRimHomeo x).val)
      G.orderedGlue.Realization where
  left a := (G.leftHomeo a).val
  right b := (G.rightHomeo b).val
  collar p := (G.collarProductHomeo p).val
  continuous_left := continuous_subtype_val.comp G.leftHomeo.continuous
  continuous_right := continuous_subtype_val.comp G.rightHomeo.continuous
  continuous_collar := continuous_subtype_val.comp G.collarProductHomeo.continuous
  injective_left := Subtype.val_injective.comp G.leftHomeo.injective
  injective_right := Subtype.val_injective.comp G.rightHomeo.injective
  injective_collar := Subtype.val_injective.comp G.collarProductHomeo.injective
  left_right a b hab := G.leftPre_rightPre_disjoint _ ⟨(G.leftHomeo a).property,
    hab.symm ▸ (G.rightHomeo b).property⟩
  left_collar a p := by
    constructor
    · intro h
      have ht := (G.collarProductHomeo_left_iff p).mp (h ▸ (G.leftHomeo a).property)
      refine ⟨ht,G.leftHomeo.injective (Subtype.ext ?_)⟩
      rw [h,show p=(p.1,0) from Prod.ext rfl ht,G.collarProductHomeo_zero]
    · rintro ⟨ht,rfl⟩
      rw [show p=(p.1,0) from Prod.ext rfl ht,G.collarProductHomeo_zero]
  right_collar a p := by
    constructor
    · intro h
      have ht := (G.collarProductHomeo_right_iff p).mp (h ▸ (G.rightHomeo a).property)
      refine ⟨ht,G.rightHomeo.injective (Subtype.ext ?_)⟩
      rw [h,show p=(p.1,1) from Prod.ext rfl ht,G.collarProductHomeo_one]
    · rintro ⟨ht,rfl⟩
      rw [show p=(p.1,1) from Prod.ext rfl ht,G.collarProductHomeo_one]
  cover y := by
    rcases G.mem_orderedGlue.mp (G.orderedGlue.support_mem y) with h|h|h
    · exact Or.inl ⟨G.leftHomeo.symm ⟨y,h⟩,congrArg Subtype.val (G.leftHomeo.apply_symm_apply ⟨y,h⟩)⟩
    · exact Or.inr (Or.inl ⟨G.rightHomeo.symm ⟨y,h⟩,congrArg Subtype.val (G.rightHomeo.apply_symm_apply ⟨y,h⟩)⟩)
    · exact Or.inr (Or.inr ⟨G.collarProductHomeo.symm ⟨y,h⟩,
        congrArg Subtype.val (G.collarProductHomeo.apply_symm_apply ⟨y,h⟩)⟩)

end RimGluing

/-- The unit sphere viewed as part of the closed ball. -/
def sphereInDisk (x : DiskSphere) : DiskBall :=
  ⟨x.val,Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (sphere_norm_one x).le)⟩

theorem radialCollar_zero {J : Type*} [TopologicalSpace J] (u : J ≃ₜ DiskSphere) (x : J) :
    radialCollar u (x,0) = sphereInDisk (u x) := by
  apply Subtype.ext
  change (1-(0:ℝ)/2) • (u x).val = (u x).val
  norm_num

theorem radialCollar_one {J : Type*} [TopologicalSpace J] (u : J ≃ₜ DiskSphere) (x : J) :
    radialCollar u (x,1) = radialInner (sphereInDisk (u x)) := by
  apply Subtype.ext
  change (1-(1:ℝ)/2) • (u x).val = (1/2:ℝ) • (u x).val
  norm_num

/-- Radially insert a marked replacement disk and its collar into the
old disk. The two input maps describe an actual old disk and its
exterior, with precisely the exterior-to-disk boundary seam. -/
def radialThreePiece {L R J X : Type*} [TopologicalSpace L] [TopologicalSpace R]
    [TopologicalSpace J] [TopologicalSpace X] {l : J → L} {r : J → R}
    (u : J ≃ₜ DiskSphere) (h : R ≃ₜ DiskBall)
    (hr : ∀ x, h (r x) = sphereInDisk (u x))
    (outer : L → X) (old : DiskBall → X)
    (ho : Continuous outer) (hd : Continuous old) (hio : Function.Injective outer)
    (hid : Function.Injective old)
    (hseam : ∀ a z, outer a = old z ↔ ∃ x, a=l x ∧ z=sphereInDisk (u x))
    (hcover : ∀ y, y ∈ range outer ∨ y ∈ range old) :
    ThreePiece l r X where
  left := outer
  right := old ∘ radialInner ∘ h
  collar := old ∘ radialCollar u
  continuous_left := ho
  continuous_right := hd.comp (continuous_radialInner.comp h.continuous)
  continuous_collar := hd.comp (continuous_radialCollar u)
  injective_left := hio
  injective_right := hid.comp (radialInner_injective.comp h.injective)
  injective_collar := hid.comp (radialCollar_injective u)
  left_right a b hab := by
    obtain ⟨x,_,he⟩ := (hseam a _).mp hab
    have hn := congrArg (fun z : DiskBall => ‖z.val‖) he
    change ‖(radialInner (h b)).val‖=‖(u x).val‖ at hn
    rw [radialInner_norm] at hn
    change ‖(h b).val‖/2=‖(u x).val‖ at hn
    rw [sphere_norm_one] at hn
    linarith [ball_norm_le (h b)]
  left_collar a p := by
    constructor
    · intro h'
      obtain ⟨x,ha,hz⟩ := (hseam a _).mp h'
      have hn := congrArg (fun z : DiskBall => ‖z.val‖) hz
      rw [radialCollar_norm] at hn
      change 1-(p.2:ℝ)/2=‖(u x).val‖ at hn
      rw [sphere_norm_one] at hn
      have ht : p.2=0 := Subtype.ext (by change (p.2:ℝ)=0; linarith)
      have hx : p=(x,0) := (radialCollar_injective u) (hz.trans (radialCollar_zero u x).symm)
      exact ⟨ht,ha.trans (congrArg l (congrArg Prod.fst hx).symm)⟩
    · rintro ⟨ht,ha⟩
      exact (hseam a _).mpr ⟨p.1,ha,by rw [show p=(p.1,0) from Prod.ext rfl ht,radialCollar_zero]⟩
  right_collar a p := by
    constructor
    · intro he
      have hz := hid he
      change radialInner (h a) = radialCollar u p at hz
      have hn := congrArg (fun z : DiskBall => ‖z.val‖) hz
      rw [radialInner_norm,radialCollar_norm] at hn
      have ht : p.2=1 := Subtype.ext (by
        change (p.2:ℝ)=1
        have := ball_norm_le (h a)
        have := p.2.property.2
        linarith)
      refine ⟨ht,h.injective (radialInner_injective ?_)⟩
      rw [hr, hz,show p=(p.1,1) from Prod.ext rfl ht,radialCollar_one]
    · rintro ⟨ht,ha⟩
      change old (radialInner (h a)) = old (radialCollar u p)
      rw [show p=(p.1,1) from Prod.ext rfl ht,radialCollar_one,ha,hr]
  cover y := by
    rcases hcover y with hy|⟨z,rfl⟩
    · exact Or.inl hy
    · by_cases hz : ‖z.val‖≤(1/2:ℝ)
      · have hrange : z ∈ range radialInner := by rw [range_radialInner]; exact hz
        obtain ⟨a,ha⟩ := hrange
        exact Or.inr (Or.inl ⟨h.symm a,by simp [Function.comp_def,ha]⟩)
      · have hrange : z ∈ range (radialCollar u) := by rw [range_radialCollar]; exact le_of_not_ge hz
        obtain ⟨p,hp⟩ := hrange
        exact Or.inr (Or.inr ⟨p,congrArg old hp⟩)

end
end RandomThresholds.LocalGlobal
