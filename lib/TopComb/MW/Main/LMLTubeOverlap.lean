module

public import TopComb.MW.Main.LMLTubeHemisphere

@[expose] public section

/-!
# The actual change of annular normal coordinates on a thick equatorial overlap

The two charts act on the original angle and time variables. On their common
physical image the change of coordinates is PL in both directions, fixes the
zero section pointwise and has an angular, longitudinal and transverse margin.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric Filter Topology TauCeti
local notation "V" => fun n : ℕ => Fin n → ℝ

variable {k p n : ℕ} {J : (V (k+1)) × ℝ → V n} {X Y M : Set (V n)}

/-- Parameters of the part of the *given* annulus inside the physical base ball. -/
def NormalBallPatch.paramBase (P : NormalBallPatch k p X (J '' continuedBase k) M) : Set ((V (k+1)) × ℝ) :=
  continuedBase k ∩ J ⁻¹' P.base

/-- Pulling back the base of a normal product gives a PL homeomorphism onto its
whole physical ambient ball, with a pointwise formula in the original parameters. -/
theorem NormalBallPatch.exists_coordinates (P : NormalBallPatch k p X (J '' continuedBase k) M)
    (hJ : IsPiecewiseAffineOn J (continuedBase k)) (hi : InjOn J (continuedBase k)) :
    ∃ e : PLEquiv (P.paramBase ×ˢ Cube p) P.ambient, ∀ u : P.paramBase ×ˢ Cube p,
      (e.toHomeomorph u : V n) = P.chart.toHomeomorph ⟨(J u.val.1,u.val.2),u.2.1.2,u.2.2⟩ := by
  have hp := (continuedBase_poly k).inter_preimage hJ.isPLOn P.proper.1.2.1.isCompactPolyhedron'
  have him : J '' P.paramBase = P.base := by
    refine Subset.antisymm (fun _ ⟨_,hz,he⟩ => he ▸ hz.2) (fun y hy => ?_)
    obtain ⟨z,hz,rfl⟩ := (P.base_eq.ge hy).2
    exact ⟨z,⟨hz,hy⟩,rfl⟩
  let a := PLEquiv.ofInjOn' hp (hJ.isPLOn.mono inter_subset_left) (hi.mono inter_subset_left) him
  obtain ⟨b,hb⟩ := exists_product_map a (PLEquiv.refl (Cube p))
  refine ⟨b.trans P.chart,fun u => ?_⟩
  apply congrArg (fun x => (P.chart.toHomeomorph x : V n))
  exact Subtype.ext ((hb u).trans (Prod.ext (PLEquiv.ofInjOn'_apply _ _ _ _ _) rfl))

/-- The coordinates of a normal patch in the prescribed angular and time variables. -/
def NormalBallPatch.coordinates (P : NormalBallPatch k p X (J '' continuedBase k) M)
    (hJ : IsPiecewiseAffineOn J (continuedBase k)) (hi : InjOn J (continuedBase k)) :=
  (P.exists_coordinates hJ hi).choose

theorem NormalBallPatch.coordinates_zero (P : NormalBallPatch k p X (J '' continuedBase k) M)
    (hJ : IsPiecewiseAffineOn J (continuedBase k)) (hi : InjOn J (continuedBase k)) {z} (hz : z ∈ P.paramBase) :
    ((P.coordinates hJ hi).toHomeomorph ⟨(z,0),hz,mem_closedBall_self zero_le_one⟩ : V n) = J z :=
  ((P.exists_coordinates hJ hi).choose_spec _).trans (P.zero ⟨J z,hz.2⟩)

section CoordinateChange

variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {U : Set E} {W : Set E'} {N N' C T : Set F}

/-- The part of physical set `C` in chart coordinates. -/
def overlapDomain (e : PLEquiv U N) (C : Set F) : Set E :=
  {z | ∃ y : N, y.val ∈ C ∧ z = (e.toHomeomorph.symm y : E)}

/-- Two coordinate restrictions on the same physical set determine the actual
transition, with no projection or assumption about nearby angular parameters. -/
theorem exists_overlapChange (e : PLEquiv U N) (f : PLEquiv W N') (hc : C ⊆ N) (hc' : C ⊆ N') :
    ∃ g : PLEquiv (overlapDomain e C) (overlapDomain f C), ∀ x : overlapDomain e C,
      (e.toHomeomorph ⟨x.val,e.symm.image_subset C x.2⟩ : F) =
      f.toHomeomorph ⟨(g.toHomeomorph x).val,f.symm.image_subset C (g.toHomeomorph x).2⟩ := by
  let a := e.restrictPair (e.symm.image_subset C) hc (e.symm.mapsPair_image C).symm
  let b := f.restrictPair (f.symm.image_subset C) hc' (f.symm.mapsPair_image C).symm
  refine ⟨a.trans b.symm,fun x => ?_⟩
  let y := b.toHomeomorph.symm (a.toHomeomorph x)
  calc
    _ = (a.toHomeomorph x : F) := (e.restrictPair_apply _ _ _ x).symm
    _ = (b.toHomeomorph y : F) := congrArg Subtype.val (b.toHomeomorph.apply_symm_apply _).symm
    _ = _ := f.restrictPair_apply _ _ _ y

/-- Membership in the domain of a transition can be checked by evaluating the first chart. -/
theorem overlapDomain_iff (e : PLEquiv U N) (C : Set F) (u : U) :
    u.val ∈ overlapDomain e C ↔ (e.toHomeomorph u : F) ∈ C := ((e.symm.mapsPair_image C).symm u).symm

/-- The overlap is a compact polyhedron in either set of coordinates. -/
theorem overlapDomain_poly [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (e : PLEquiv U N)
    (hc : IsCompactPolyhedron C) (hs : C ⊆ N) : IsCompactPolyhedron (overlapDomain e C) :=
  (e.symm.restrictPair hs (e.symm.image_subset C) (e.symm.mapsPair_image C)).isCompactPolyhedron hc

/-- A relatively open physical chart overlap pulls back to a relatively open coordinate overlap. -/
theorem overlapDomain_mem_nhds (e : PLEquiv U N) (hn : N ⊆ T) (u : U) (hc : C ∈ 𝓝[T] (e.toHomeomorph u : F)) :
    overlapDomain e C ∈ 𝓝[U] (u : E) := by
  obtain ⟨a,_,ha,_,hm,_⟩ := e.exists_maps
  have hT : MapsTo a U T := fun x hx => (hm ⟨x,hx⟩).symm ▸ hn (e.toHomeomorph ⟨x,hx⟩).2
  have tend : Tendsto a (𝓝[U] (u:E)) (𝓝[T] (a u)) := tendsto_nhdsWithin_iff.2
    ⟨ha.continuousOn _ u.2,mem_of_superset self_mem_nhdsWithin hT⟩
  rw [← hm u] at hc
  filter_upwards [self_mem_nhdsWithin,tend hc] with x hx hc'
  exact (overlapDomain_iff e C ⟨x,hx⟩).2 ((hm ⟨x,hx⟩) ▸ hc')

end CoordinateChange

/-- A compact set of relative neighborhoods has one common metric margin. -/
theorem exists_relative_margin {E : Type*} [PseudoMetricSpace E] {S H T : Set E} (hs : IsCompact H)
    (h : ∀ x ∈ H, T ∈ 𝓝[S] x) : ∃ δ : ℝ, 0 < δ ∧ cthickening δ H ∩ S ⊆ T := by
  have sub : H ⊆ interior (Sᶜ ∪ T) := by
    intro x hx
    obtain ⟨W,hW,hrs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (h x hx)
    apply mem_interior_iff_mem_nhds.2 (mem_of_superset hW fun y hy => ?_)
    by_cases hys : y ∈ S
    · exact Or.inr (hrs ⟨hy,hys⟩)
    · exact Or.inl hys
  obtain ⟨δ,hδ,hδ'⟩ := hs.exists_cthickening_subset_open isOpen_interior sub
  exact ⟨δ,hδ,fun _ hx => (interior_subset (hδ' hx.1)).resolve_left (not_not_intro hx.2)⟩

/-- Each angular footprint has a parameter neighborhood in the entire continued annulus. -/
theorem NormalBallPatch.paramBase_around {H : Set (V (k+1))}
    (P : NormalBallPatch k p (rimFootprint J H) (J '' continuedBase k) M)
    (hJ : IsPiecewiseAffineOn J (continuedBase k)) (hs : H ⊆ CubeBd (k+1)) {x} (hx : x ∈ H) :
    P.paramBase ∈ 𝓝[continuedBase k] (x,1) := by
  have hz : (x,(1:ℝ)) ∈ continuedBase k := ⟨hs hx,by norm_num⟩
  have t : Tendsto J (𝓝[continuedBase k] (x,1)) (𝓝[J '' continuedBase k] (J (x,1))) :=
    tendsto_nhdsWithin_iff.2 ⟨hJ.continuousOn _ hz,mem_of_superset self_mem_nhdsWithin (fun _ hy => mem_image_of_mem J hy)⟩
  exact inter_mem self_mem_nhdsWithin (t (P.around _ ⟨x,hx,rfl⟩).2)

private theorem overlap_around {H : Set (V (k+1))} (P : NormalBallPatch k p (rimFootprint J H) (J '' continuedBase k) M)
    (hJ : IsPiecewiseAffineOn J (continuedBase k)) (hi : InjOn J (continuedBase k)) (hs : H ⊆ CubeBd (k+1))
    {x} (hx : x ∈ H) {C : Set (V n)} (hc : C ∈ 𝓝[M] (J (x,1))) :
    overlapDomain (P.coordinates hJ hi) C ∈ 𝓝[continuedBase k ×ˢ Cube p] ((x,1),0) := by
  have hb := P.paramBase_around hJ hs hx
  have hd := nhdsWithin_prod hb (@self_mem_nhdsWithin _ _ (0 : V p) (Cube p))
  have hz : (x,(1:ℝ)) ∈ P.paramBase := mem_of_mem_nhdsWithin (s := continuedBase k) ⟨hs hx,by norm_num⟩ hb
  let u : P.paramBase ×ˢ Cube p := ⟨((x,1),0),hz,mem_closedBall_self zero_le_one⟩
  have he : ((P.coordinates hJ hi).toHomeomorph u : V n) = J (x,1) := P.coordinates_zero hJ hi hz
  exact nhdsWithin_le_of_mem hd (overlapDomain_mem_nhds _ P.ambient_sub u (he ▸ hc))

/-- The central copy of the common boundary of the two angular balls. -/
def RibbonBaseCut.centralEquator (B : RibbonBaseCut k) (p : ℕ) : Set (((V (k+1)) × ℝ) × V p) :=
  ((B.main ∩ B.cap) ×ˢ ({1} : Set ℝ)) ×ˢ {0}

/-- Both coordinate domains contain an entire angular, time and transverse
neighborhood of the equator, with a common radius. The equivalence between
them is precisely the change of physical chart and fixes all common zero
parameters, including parameters displaced from the equator in angle or time. -/
theorem RibbonBaseCut.exists_transition (B : RibbonBaseCut k)
    (P : NormalBallPatch k p (rimFootprint J B.main) (J '' continuedBase k) M)
    (Q : NormalBallPatch k p (rimFootprint J B.cap) (J '' continuedBase k) M)
    (hJ : IsPiecewiseAffineOn J (continuedBase k)) (hi : InjOn J (continuedBase k)) :
    let e := P.coordinates hJ hi
    let f := Q.coordinates hJ hi
    let C := P.ambient ∩ Q.ambient
    let S := overlapDomain e C
    let T := overlapDomain f C
    ∃ δ : ℝ, 0 < δ ∧ cthickening δ (B.centralEquator p) ∩ (continuedBase k ×ˢ Cube p) ⊆ S ∩ T ∧
    ∃ g : PLEquiv S T,
      (∀ u : S, (e.toHomeomorph ⟨u.val,e.symm.image_subset C u.2⟩ : V n) =
        f.toHomeomorph ⟨(g.toHomeomorph u).val,f.symm.image_subset C (g.toHomeomorph u).2⟩) ∧
      ∀ z (hz : (z,0) ∈ S), (g.toHomeomorph ⟨(z,0),hz⟩).val = (z,0) := by
  let C := P.ambient ∩ Q.ambient
  let e := P.coordinates hJ hi
  let f := Q.coordinates hJ hi
  have compact : IsCompact (B.centralEquator p) := ((B.main_ball.isCompactPolyhedron'.isCompact.inter_right
    B.cap_ball.isCompactPolyhedron'.isCompact.isClosed).prod isCompact_singleton).prod isCompact_singleton
  obtain ⟨δ,hδ,hm⟩ := exists_relative_margin (S := continuedBase k ×ˢ Cube p)
    (T := overlapDomain e C ∩ overlapDomain f C) compact fun u hu => by
    obtain ⟨⟨x,t⟩,w⟩ := u
    obtain ⟨⟨⟨hx,hx'⟩,rfl : t=1⟩,rfl : w=0⟩ := hu
    have hC := inter_mem (P.around (J (x,1)) ⟨x,hx,rfl⟩).1 (Q.around (J (x,1)) ⟨x,hx',rfl⟩).1
    exact inter_mem (overlap_around P hJ hi B.main_sub hx hC) (overlap_around Q hJ hi B.cap_sub hx' hC)
  obtain ⟨g,he⟩ := exists_overlapChange e f (C:=C) inter_subset_left inter_subset_right
  refine ⟨δ,hδ,hm,g,he,fun z hz => ?_⟩
  let u : overlapDomain e C := ⟨(z,0),hz⟩
  have hu := e.symm.image_subset C hz
  have he₀ : (e.toHomeomorph ⟨(z,0),hu⟩ : V n) = J z := P.coordinates_zero hJ hi hu.1
  have hc := (overlapDomain_iff e C ⟨(z,0),hu⟩).1 hz
  rw [he₀] at hc
  have hq : z ∈ Q.paramBase := ⟨hu.1.1,Q.base_eq.le ⟨hc.2,mem_image_of_mem J hu.1.1⟩⟩
  let v : Q.paramBase ×ˢ Cube p := ⟨(z,0),hq,mem_closedBall_self zero_le_one⟩
  have hv : (f.toHomeomorph v : V n) = J z := Q.coordinates_zero hJ hi hq
  have eq := (he u).symm.trans (he₀.trans hv.symm)
  exact congrArg Subtype.val (f.toHomeomorph.injective (Subtype.ext eq))

end TopComb.MW.LinearFrame.LML
