module

public import TopComb.TransformationGroups.FundamentalOrbitComparison

/-!
# The Borel fibration

T. tom Dieck, *Transformation Groups*, I.(10.11). A section of the universal
principal bundle over a subset of the base provides a fibre coordinate for the
Borel projection. Milnor's countable partition gives a Hurewicz fibration.
-/

@[expose] public section

noncomputable section

open Topology TauCeti MulAction
open scoped unitInterval

universe u w

namespace TopComb.OrbitLoops

variable {W Z : Type u} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
  [TopologicalSpace Z] [MulAction W Z] [ContinuousSMul W Z]

variable (W Z) in
/-- The projection forgetting the fibre coordinate. -/
def bundle : C(Borel W Z, MilnorJoin.Base W) :=
  MilnorJoin.onOrbits ContinuousMap.fst (fun _ _ => rfl)

variable (Z) in
/-- Over a local section there is a continuous map recording the fibre
coordinate of every Borel point. -/
theorem fibre_coordinate (U : Set (MilnorJoin.Base W))
    (s : C(U, MilnorJoin W)) (hs : ∀ a, proj W (s a) = a.val) :
    ∃ b : C(bundle W Z ⁻¹' U,Z), ∀ a, proj W
      (s (U.restrictPreimage (bundle W Z) a), b a) = a.val := by
  let E := MilnorJoin W
  let q : E × Z → Borel W Z := Quotient.mk (orbitRel W _)
  let D := bundle W Z ⁻¹' U
  let T := q ⁻¹' D
  have hq : IsOpenQuotientMap q := isOpenQuotientMap_quotientMk
  let Q : C(T,D) := ⟨D.restrictPreimage q, (hq.restrictPreimage D).continuous⟩
  have hQ : IsQuotientMap Q := (hq.restrictPreimage D).isQuotientMap
  let f : T → U := fun t => ⟨proj W t.val.1, t.property⟩
  have hf : Continuous f := ((proj W).continuous.comp (continuous_fst.comp
    continuous_subtype_val)).subtype_mk _
  have hpr := MilnorJoin.principal (G := W) (ContinuousMap.id E) (fun _ _ => rfl)
  obtain ⟨d, hd, _⟩ := MilnorJoin.division hpr
  let k (t : T) := d ⟨(s (f t),t.val.1), hs (f t)⟩
  have hk (t : T) : k t • t.val.1 = s (f t) := hd _
  have hc : Continuous k := d.continuous.comp (((s.continuous.comp hf).prodMk
    (continuous_fst.comp continuous_subtype_val)).subtype_mk _)
  let v : C(T,Z) := ⟨fun t => k t • t.val.2, hc.smul (continuous_snd.comp continuous_subtype_val)⟩
  have he (t : T) : proj W (s (f t), v t) = q t.val := by
    rw [← hk]
    exact proj_smul W (k t) t.val
  have hv : Function.FactorsThrough v Q := by
    intro a b hab
    have h : f a = f b := congrArg (U.restrictPreimage (bundle W Z)) hab
    have e := (he a).trans ((congrArg Subtype.val hab).trans (he b).symm)
    rw [h] at e
    obtain ⟨g, hg⟩ := _root_.Quotient.exact e
    have h1 : g = 1 := hpr.eq_one_of_smul_eq (x := s (f b)) (congrArg Prod.fst hg)
    subst g
    simp only [one_smul] at hg
    exact (congrArg Prod.snd hg).symm
  let b := hQ.lift v hv
  refine ⟨b, fun a => ?_⟩
  obtain ⟨t, rfl⟩ := hQ.surjective a
  rw [show b (Q t) = v t from ContinuousMap.congr_fun (hQ.lift_comp v hv) t]
  exact he t

variable (Z) in
theorem local_fibration (U : Set (MilnorJoin.Base W))
    (s : C(U, MilnorJoin W)) (hs : ∀ a, proj W (s a) = a.val) :
    IsHurewiczFibration.{w} (U.restrictPreimage (bundle W Z)) := by
  obtain ⟨b, hb⟩ := fibre_coordinate Z U s hs
  refine isHurewiczFibration_iff.mpr
    ⟨((bundle W Z).continuous.comp continuous_subtype_val).subtype_mk _, fun A _ f H h => ?_⟩
  let L : I × A → Borel W Z := fun z => proj W (s (H z), b (f z.2))
  have hc : Continuous L := (proj W).continuous.comp ((s.continuous.comp H.continuous).prodMk
    (b.continuous.comp (f.continuous.comp continuous_snd)))
  have he (z) : bundle W Z (L z) = (H z).val := hs _
  have hm (z) : L z ∈ bundle W Z ⁻¹' U := by
    change bundle W Z (L z) ∈ U
    rw [he]
    exact (H z).property
  refine ⟨⟨fun z => ⟨L z, hm z⟩, hc.subtype_mk _⟩, funext fun z => Subtype.ext (he z), ?_⟩
  intro a
  apply Subtype.ext
  change proj W (s (H (0,a)), b (f a)) = _
  rw [show H (0,a) = U.restrictPreimage (bundle W Z) (f a) from h a]
  exact hb _

variable (W Z) in
/-- **I.(10.11)** The Borel projection is a Hurewicz fibration. -/
theorem bundle_fibration : IsHurewiczFibration.{w} (bundle W Z) := by
  let q : MilnorJoin W → MilnorJoin.Base W := Quotient.mk (orbitRel W _)
  have hq : IsOpenQuotientMap q := isOpenQuotientMap_quotientMk
  let v (n : ℕ) : C(MilnorJoin.Base W, ℝ) :=
    ⟨Quotient.lift (fun e => e.weight n) (by rintro a b ⟨g, rfl⟩; rfl),
      hq.isQuotientMap.continuous_iff.mpr (MilnorJoin.continuous_weight n)⟩
  have h0 : ∀ n a, 0 ≤ v n a := by rintro n ⟨e⟩; exact e.nonneg n
  have h1 : ∀ a, HasSum (fun n => v n a) 1 := by rintro ⟨e⟩; exact e.sum
  let U (n : ℕ) := {a | 0 < v n a}
  refine isHurewiczFibration_of_partitionOfUnity (bundle W Z).continuous (U := U)
    (doldPartition h0 h1) (fun n a ha =>
      (h0 n a).lt_of_ne (doldPartition_ne_zero h0 h1 ha).symm) (fun n => ?_)
  let T := q ⁻¹' U n
  let Q : C(T,U n) := ⟨(U n).restrictPreimage q, (hq.restrictPreimage _).continuous⟩
  have hQ : IsQuotientMap Q := (hq.restrictPreimage _).isQuotientMap
  have hp (t : T) : 0 < t.val.weight n := t.property
  let c : C(T,W) := ⟨fun t => t.val.label n (hp t),
    (MilnorJoin.continuous_label n).comp (continuous_subtype_val.subtype_mk hp)⟩
  let L : C(T,MilnorJoin W) := ⟨fun t => (c t)⁻¹ • t.val,
    c.continuous.inv.smul continuous_subtype_val⟩
  have e : Function.FactorsThrough L Q := by
    intro a b h
    obtain ⟨g, hg⟩ := Quotient.exact (show q a.val = q b.val from congrArg Subtype.val h)
    have ha : a = ⟨g • b.val, by rw [show g • b.val = a.val from hg]; exact a.property⟩ := Subtype.ext hg.symm
    change (c a)⁻¹ • a.val = (c b)⁻¹ • b.val
    rw [ha]
    change (g * c b)⁻¹ • (g • b.val) = _
    simp [mul_smul]
  apply local_fibration Z (U n) (hQ.lift L e)
  intro a
  obtain ⟨t, rfl⟩ := hQ.surjective a
  rw [show hQ.lift L e (Q t) = L t from ContinuousMap.congr_fun (hQ.lift_comp L e) t]
  exact proj_smul W (c t)⁻¹ t.val


variable (W Z) in
/-- Inclusion of the fibre over the chosen basepoint. -/
def includeFibre : C(Z, Borel W Z) :=
  ⟨basepoint W, (proj W).continuous.comp (continuous_const.prodMk continuous_id)⟩

variable (W Z) in
/-- The fibre inclusion identifies `Z` homeomorphically with the fibre. -/
def fibreHomeomorph :
    Z ≃ₜ bundle W Z ⁻¹' {proj W (vertex W)} := by
  let U := ({proj W (vertex W)} : Set (MilnorJoin.Base W))
  let D := bundle W Z ⁻¹' U
  let i : Z → D := fun z => ⟨includeFibre W Z z, rfl⟩
  have hi : Function.Injective i := by
    intro a b h
    obtain ⟨g, hg⟩ := Quotient.exact
      (show proj W (vertex W,a) = proj W (vertex W,b) from congrArg Subtype.val h)
    have hpr := MilnorJoin.principal (G := W) (ContinuousMap.id (MilnorJoin W)) (fun _ _ => rfl)
    have h1 : g = 1 := hpr.eq_one_of_smul_eq (x := vertex W) (congrArg Prod.fst hg)
    subst g
    simp only [one_smul] at hg
    exact (congrArg Prod.snd hg).symm
  let s := ContinuousMap.const U (vertex W)
  have hs (a : U) : proj W (s a) = a.val := (Set.mem_singleton_iff.mp a.property).symm
  let b := (fibre_coordinate Z U s hs).choose
  have he (a : D) : i (b a) = a := Subtype.ext ((fibre_coordinate Z U s hs).choose_spec a)
  exact ⟨⟨i, b, fun a => hi (he _), he⟩,
    (includeFibre W Z).continuous.subtype_mk _, b.continuous⟩

end TopComb.OrbitLoops
