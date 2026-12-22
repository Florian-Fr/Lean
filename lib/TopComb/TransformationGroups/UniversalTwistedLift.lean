module

public import TopComb.TransformationGroups.UniversalTwistedBorel
public import TopComb.TransformationGroups.DoldDeformation
public import TauCeti.Topology.Homotopy.HurewiczFibration.Numerable

/-!
# Equivariant covering homotopy for numerable principal spaces

For tom Dieck I(8.18), we need the lift of a homotopy of the orbit space starting at
the identity to be equivariant. First lift it as an ordinary homotopy. The space of lifts
of a single path with prescribed starting point contracts fibrewise, by shrinking the
path of differences from the chosen lift. Dold's gluing construction then supplies
equivariant lifts.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TauCeti
open scoped unitInterval

namespace TopComb.MilnorJoin

universe w

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- A space admitting an equivariant map to `EG` is principal. -/
theorem principal (l : C(X, MilnorJoin G)) (hl : ∀ (g : G) x, l (g • x) = g • l x) :
    HasEquivariantCharts G (Quotient.mk (orbitRel G X)) := by
  obtain ⟨π, hi, hs⟩ := numeration l hl
  apply hasEquivariantCharts_of_local_maps
  intro x
  obtain ⟨n, hn⟩ := π.exists_pos (mem_univ x)
  exact ⟨{y | 0 < π n y}, isOpen_lt continuous_const (π n).continuous, hn,
    fun g y hy => by change 0 < π n (g • y); rw [hi]; exact hy, hs n⟩

/-- The orbit map restricted to an open set with an equivariant coordinate is a fibration. -/
private theorem local_fibration {U : Set (orbitRel.Quotient G X)}
    (s : C(Quotient.mk (orbitRel G X) ⁻¹' U, G))
    (hs : ∀ (g : G) x (hx : Quotient.mk (orbitRel G X) (g • x.val) ∈ U),
      s ⟨g • x.val, hx⟩ = g * s x) :
    IsHurewiczFibration.{w} (U.restrictPreimage (Quotient.mk (orbitRel G X))) := by
  let q := Quotient.mk (orbitRel G X)
  let D := q ⁻¹' U
  have hq : IsOpenQuotientMap q := isOpenQuotientMap_quotientMk
  let Q : C(D, U) := ⟨U.restrictPreimage q, (hq.restrictPreimage U).continuous⟩
  have hQ : IsQuotientMap Q := (hq.restrictPreimage U).isQuotientMap
  let n : C(D, X) := ⟨fun x => (s x)⁻¹ • x.val, s.continuous.inv.smul continuous_subtype_val⟩
  have hn : Function.FactorsThrough n Q := by
    intro x y hxy
    obtain ⟨g, hg⟩ := Quotient.exact (show q x.val = q y.val from congrArg Subtype.val hxy)
    have hm : q (g • y.val) ∈ U := by rw [show g • y.val = x.val from hg]; exact x.property
    have hx : x = ⟨g • y.val, hm⟩ := Subtype.ext hg.symm
    change (s x)⁻¹ • x.val = (s y)⁻¹ • y.val
    rw [hx, hs]
    simp [mul_smul]
  let a := hQ.lift n hn
  have ha (x : D) : a (Q x) = (s x)⁻¹ • x.val := ContinuousMap.congr_fun (hQ.lift_comp n hn) x
  have hb (b : U) : q (a b) = b.val := by
    obtain ⟨x, rfl⟩ := hQ.surjective b
    rw [ha]
    exact Quotient.sound (mem_orbit _ _)
  refine isHurewiczFibration_iff.mpr ⟨hQ.continuous, fun A _ f H h => ?_⟩
  let F (z : I × A) := s (f z.2) • a (H z)
  have hF (z : I × A) : q (F z) = (H z).val :=
    (show q (F z) = q (a (H z)) from Quotient.sound (mem_orbit _ _)).trans (hb _)
  have he (z : I × A) : q (F z) ∈ U := (hF z).symm ▸ (H z).property
  have hc : Continuous F :=
    (s.continuous.comp (f.continuous.comp continuous_snd)).smul (a.continuous.comp H.continuous)
  refine ⟨⟨fun z => ⟨F z, he z⟩, hc.subtype_mk _⟩, funext fun z => Subtype.ext (hF z), ?_⟩
  intro x
  apply Subtype.ext
  change s (f x) • a (H (0, x)) = (f x).val
  rw [show H (0, x) = Q (f x) from h x, ha, smul_inv_smul]

/-- A numerable principal bundle is a Hurewicz fibration. -/
theorem orbit_fibration (l : C(X, MilnorJoin G)) (hl : ∀ (g : G) x, l (g • x) = g • l x) :
    IsHurewiczFibration.{w} (Quotient.mk (orbitRel G X)) := by
  let q := Quotient.mk (orbitRel G X)
  have hq : IsQuotientMap q := isQuotientMap_quotient_mk'
  let w (n : ℕ) : C(orbitRel.Quotient G X, ℝ) :=
    ⟨Quotient.lift (fun x => (l x).weight n) (by rintro x y ⟨g, rfl⟩; rw [hl, weight_smul]),
      hq.continuous_iff.mpr ((continuous_weight n).comp l.continuous)⟩
  have h0 : ∀ n x, 0 ≤ w n x := by rintro n ⟨x⟩; exact (l x).nonneg n
  have h1 : ∀ x, HasSum (fun n => w n x) 1 := by rintro ⟨x⟩; exact (l x).sum
  let U (n : ℕ) := {b | 0 < w n b}
  refine isHurewiczFibration_of_partitionOfUnity hq.continuous (U := U) (doldPartition h0 h1)
    (fun n b hb => (h0 n b).lt_of_ne (doldPartition_ne_zero h0 h1 hb).symm) (fun n => ?_)
  let D := q ⁻¹' U n
  have hp (x : D) : 0 < (l x.val).weight n := x.property
  refine local_fibration ⟨fun x => (l x.val).label n (hp x),
    (continuous_label n).comp ((l.continuous.comp continuous_subtype_val).subtype_mk hp)⟩ ?_
  intro g x hx
  have he {a b : MilnorJoin G} (h : a = b) (ha : 0 < a.weight n) (hb : 0 < b.weight n) :
      a.label n ha = b.label n hb := by subst b; rfl
  exact he (hl g x.val) (hp ⟨_, hx⟩) (hp x)

omit [ContinuousSMul G X] in
/-- The group element taking the second point of a fibre to the first is continuous. -/
theorem division (h : HasEquivariantCharts G (Quotient.mk (orbitRel G X))) :
    let q := Quotient.mk (orbitRel G X)
    ∃ d : C({z : X × X // q z.1 = q z.2}, G),
      (∀ z, d z • z.val.2 = z.val.1) ∧ ∀ x, d ⟨(x,x), rfl⟩ = 1 := by
  let q := Quotient.mk (orbitRel G X)
  let D := {z : X × X // q z.1 = q z.2}
  choose d hd using fun z : D => h.exists_smul_eq z.property.symm
  refine ⟨⟨d, continuous_of_forall_isOpen fun z => ?_⟩, hd, fun x => h.eq_one_of_smul_eq
    (hd ⟨(x,x), rfl⟩)⟩
  obtain ⟨c, hc, hz⟩ := h.exists_chart (q z.val.1)
  let W := {y : D | q y.val.1 ∈ c.base}
  refine ⟨W, c.isOpen_base.preimage
    (h.continuous_proj.comp continuous_subtype_val.fst), hz, ?_⟩
  have hw (y : W) : q y.val.val.2 ∈ c.base := y.val.property ▸ (show q y.val.val.1 ∈ _ from y.2)
  have ha : Continuous fun y : W => c.groupCoord y.val.val.1 :=
    c.continuousOn_groupCoord.comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val).fst (fun y => y.2)
  have hb : Continuous fun y : W => c.groupCoord y.val.val.2 :=
    c.continuousOn_groupCoord.comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val).snd hw
  apply (ha.mul hb.inv).congr
  intro y
  change c.groupCoord y.val.val.1 * (c.groupCoord y.val.val.2)⁻¹ = d y.val
  rw [← hd]
  obtain ⟨⟨k, u⟩, hku⟩ := c.exists_apply_eq _ (hw y)
  rw [← hku, ← hc]
  simp [BundleChart.groupCoord, c.inv_apply, c.proj_apply]

/-- **Equivariant covering homotopy.** A homotopy starting at the identity of the orbit
space of a numerable principal space lifts to an equivariant homotopy from the identity. -/
theorem lift_homotopy (l : C(X, MilnorJoin G)) (hl : ∀ (g : G) x, l (g • x) = g • l x)
    {f : C(orbitRel.Quotient G X, orbitRel.Quotient G X)}
    (H : (ContinuousMap.id _).Homotopy f) :
    let q := Quotient.mk (orbitRel G X)
    ∃ F : C(I × X, X), (∀ x, F (0, x) = x) ∧
      (∀ t (g : G) x, F (t, g • x) = g • F (t, x)) ∧ ∀ t x, q (F (t, x)) = H (t, q x) := by
  let q := Quotient.mk (orbitRel G X)
  obtain ⟨d, hd, hd0⟩ := division (principal l hl)
  obtain ⟨π, hi, hs⟩ := numeration l hl
  let U : C(I × X, orbitRel.Quotient G X) :=
    ⟨fun z => H (z.1, q z.2), H.continuous.comp
      (continuous_fst.prodMk (continuous_quotient_mk'.comp continuous_snd))⟩
  obtain ⟨L, hp, hL⟩ := (orbit_fibration l hl).hasHomotopyLiftingProperty X
    (ContinuousMap.id X) U (fun x => H.map_zero_left (q x))
  have hL0 (x : X) : L (0, x) = x := hL x
  have hqL (t x) : q (L (t, x)) = H (t, q x) := congrFun hp (t, x)
  let Z := {a : C(I, X) // ∀ t, q (a t) = H (t, q (a 0))}
  have hq (g : G) (x : X) : q (g • x) = q x := Quotient.sound (mem_orbit _ _)
  let : MulAction G Z := {
    smul := fun g z => ⟨g • z.val, fun t => by
      change q (g • z.val t) = H (t, q (g • z.val 0))
      rw [hq, hq, z.2]⟩
    one_smul := fun z => Subtype.ext (one_smul G z.val)
    mul_smul := fun g k z => Subtype.ext (mul_smul g k z.val) }
  have : ContinuousSMul G Z :=
    ⟨(continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  let v : Z → X := fun z => z.val 0
  have hv : Continuous v := continuous_subtype_val.eval continuous_const
  let s : X → Z := fun x => ⟨⟨fun t => L (t, x),
    L.continuous.comp (continuous_id.prodMk continuous_const)⟩,
    fun t => by change q (L (t,x)) = H (t, q (L (0,x))); rw [hL0, hqL]⟩
  have hvs (x : X) : v (s x) = x := hL0 x
  have hsc : Continuous s := by
    apply Continuous.subtype_mk
    exact ContinuousMap.continuous_of_continuous_uncurry _ (L.continuous.comp continuous_swap)
  let diff (p : I × Z) := d ⟨(p.2.val p.1, L (p.1, v p.2)), (p.2.2 p.1).trans (hqL _ _).symm⟩
  have hdc : Continuous diff := d.continuous.comp
    ((((continuous_subtype_val.comp continuous_snd).eval continuous_fst).prodMk
      (L.continuous.comp (continuous_fst.prodMk (hv.comp continuous_snd)))).subtype_mk _)
  have hd0' (z : Z) : diff (0,z) = 1 := by
    have h : L (0, v z) = z.val 0 := hL0 _
    exact (congrArg d (Subtype.ext (Prod.ext rfl h) :
      (⟨(z.val 0, L (0,v z)), (z.2 0).trans (hqL _ _).symm⟩ : {p : X × X // q p.1 = q p.2}) =
        ⟨(z.val 0,z.val 0),rfl⟩)).trans (hd0 _)
  let a (p : I × Z) (t : I) := diff (unitInterval.symm p.1 * t, p.2) • L (t, v p.2)
  have ha : Continuous (Function.uncurry a) := (hdc.comp
    (((unitInterval.continuous_symm.comp continuous_fst.fst).mul continuous_snd).prodMk
      continuous_fst.snd)).smul (L.continuous.comp (continuous_snd.prodMk (hv.comp continuous_fst.snd)))
  have ha0 (p : I × Z) : a p 0 = v p.2 := by simp [a, hd0', hL0]
  let D (p : I × Z) : Z :=
    ⟨⟨a p, ha.comp (continuous_const.prodMk continuous_id)⟩, fun t => by
      change q (a p t) = H (t, q (a p 0))
      rw [ha0, show q (a p t) = q (L (t, v p.2)) from hq _ _, hqL]⟩
  have hc : Continuous D :=
    (ContinuousMap.continuous_of_continuous_uncurry _ ha).subtype_mk _
  have hstart (z : Z) : D (0,z) = z := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    change diff (unitInterval.symm 0 * t, z) • L (t, v z) = z.val t
    rw [unitInterval.symm_zero, one_mul]
    exact hd _
  have hend (z w : Z) (hz : v z = v w) : D (1,z) = D (1,w) := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    change a (1,z) t = a (1,w) t
    simp [a, hd0', hz]
  obtain ⟨T, he, -, ht, hvT⟩ := Dold.contract π hi hs v (fun _ _ => rfl)
    ⟨D, hc⟩ hstart hend (fun t z => ha0 (t,z))
  let S (x : X) := T (1, x, s x)
  have hS : Continuous S := T.continuous.comp (continuous_const.prodMk (continuous_id.prodMk hsc))
  have hSv (x : X) : v (S x) = x := (hvT _ _ _).trans (hvs x)
  have heS (g : G) (x : X) : S (g • x) = g • S x := by
    have hh : v (s (g • x)) = v (g • s x) := (hvs _).trans (congrArg (g • ·) (hvs x).symm)
    exact (ht _ _ _ hh).trans (he _ _ _ _)
  refine ⟨⟨fun z => (S z.2).val z.1,
    (continuous_subtype_val.comp (hS.comp continuous_snd)).eval continuous_fst⟩, hSv,
    fun t g x => ?_, fun t x => ?_⟩
  · exact congrArg (fun z : Z => z.val t) (heS g x)
  · exact ((S x).2 t).trans (congrArg (fun y => H (t, q y)) (hSv x))

end TopComb.MilnorJoin
