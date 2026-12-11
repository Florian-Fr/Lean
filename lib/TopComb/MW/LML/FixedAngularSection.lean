module

public import TopComb.MW.LML.FixedAngularWall
public import TopComb.MW.LML.FixedHandlePieces

@[expose] public section

/-!
# Residual angular coordinates after successive cuts

A coordinate section records the original angular coordinates still free and the
coordinates already fixed at interior levels. Every further side and face is a
nonempty convex polyhedral cut in the *original* spanning-disk coordinates.
The cube boundary and the whole transverse ribbon parameter stay exact.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti TopComb.MW.LML

local notation "V" => fun n : ℕ => Fin n → ℝ

/-- An affine copy of a residual angular coordinate space in the original one,
with its left inverse and its cube and sphere traces. -/
structure AngularSection (m N : ℕ) where
  embed : V m →ᴬ[ℝ] V N
  project : V N →L[ℝ] V m
  left_inv : ∀ x, project (embed x) = x
  mask : Set (V N)
  mask_poly : IsConvexPolyhedron mask
  range_eq : range embed = mask
  cube : ∀ x, embed x ∈ Cube N ↔ x ∈ Cube m
  rim : ∀ x, embed x ∈ CubeBd N ↔ x ∈ CubeBd m

namespace AngularSection

variable {m N q : ℕ}

def full (N : ℕ) : AngularSection N N where
  embed := ContinuousAffineMap.id ℝ _
  project := ContinuousLinearMap.id ℝ _
  left_inv := fun _ => rfl
  mask := univ
  mask_poly := isConvexPolyhedron_univ
  range_eq := Set.range_id
  cube := fun _ => Iff.rfl
  rim := fun _ => Iff.rfl

def last (S : AngularSection (m+1) N) : V N →L[ℝ] ℝ := (ContinuousLinearMap.proj (Fin.last m)).comp S.project

theorem last_embed (S : AngularSection (m+1) N) (x : V (m+1)) : S.last (S.embed x) = x (Fin.last m) :=
  congrFun (S.left_inv x) _

theorem image_cube (S : AngularSection m N) : S.embed '' Cube m = Cube N ∩ S.mask := by
  rw [← S.range_eq]
  ext y
  exact ⟨fun ⟨x,hx,e⟩ => e ▸ ⟨(S.cube x).2 hx,⟨x,rfl⟩⟩,fun ⟨hy,x,e⟩ => ⟨x,(S.cube x).1 (e.symm ▸ hy),e⟩⟩

theorem image_rim (S : AngularSection m N) : S.embed '' CubeBd m = CubeBd N ∩ S.mask := by
  rw [← S.range_eq]
  ext y
  exact ⟨fun ⟨x,hx,e⟩ => e ▸ ⟨(S.rim x).2 hx,⟨x,rfl⟩⟩,fun ⟨hy,x,e⟩ => ⟨x,(S.rim x).1 (e.symm ▸ hy),e⟩⟩

abbrev side (S : AngularSection (m+1) N) (t : ℝ) (s : Bool) := cutSide S.mask S.last t s

theorem side_poly (S : AngularSection (m+1) N) (t : ℝ) (s : Bool) : IsConvexPolyhedron (S.side t s) := by
  let L := S.last.toContinuousAffineMap
  let v := ContinuousAffineMap.const ℝ (V N) t
  cases s
  · have eq : S.side t false = S.mask ∩ {x | (v-L) x ≤ 0} := by ext; exact and_congr_right (fun _ => sub_nonpos.symm)
    exact eq ▸ S.mask_poly.inter (isConvexPolyhedron_setOf_le _)
  · have eq : S.side t true = S.mask ∩ {x | (L-v) x ≤ 0} := by ext; exact and_congr_right (fun _ => sub_nonpos.symm)
    exact eq ▸ S.mask_poly.inter (isConvexPolyhedron_setOf_le _)

theorem wall_poly (S : AngularSection (m+1) N) (t : ℝ) : IsConvexPolyhedron (cutLevel S.mask S.last t) := by
  have eq : cutLevel S.mask S.last t = S.side t false ∩ S.side t true := by
    ext x
    exact ⟨fun h => ⟨⟨h.1,h.2.ge⟩,h.1,h.2.le⟩,fun h => ⟨h.1.1,le_antisymm h.2.2 h.1.2⟩⟩
  exact eq ▸ (S.side_poly t false).inter (S.side_poly t true)

/-- Affine insertion of a fixed last angular coordinate. -/
def insertAt (m : ℕ) (t : ℝ) : V m →ᴬ[ℝ] V (m+1) :=
  (snocL m).comp ((ContinuousAffineMap.id ℝ _).prod (ContinuousAffineMap.const ℝ _ t))

/-- Fix the next coordinate at the chosen regular value. The preceding cuts
are retained as equalities in the original coordinates. -/
def atLevel (S : AngularSection (m+1) N) {t : ℝ} (ht : t ∈ Ioo (-1) 1) : AngularSection m N where
  embed := S.embed.comp (insertAt m t)
  project := ContinuousLinearMap.pi fun j => (ContinuousLinearMap.proj j.castSucc).comp S.project
  left_inv := fun x => by
    change Fin.init (S.project (S.embed (Fin.snoc x t))) = x
    rw [S.left_inv, Fin.init_snoc]
  mask := cutLevel S.mask S.last t
  mask_poly := S.wall_poly t
  range_eq := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      refine ⟨S.range_eq.le ⟨_,rfl⟩,(S.last_embed _).trans ?_⟩
      change (Fin.snoc x t : V (m+1)) (Fin.last m) = t
      simp
    · rintro ⟨hy,he⟩
      obtain ⟨x,rfl⟩ := S.range_eq.ge hy
      rw [S.last_embed] at he
      exact ⟨Fin.init x,congrArg S.embed (he ▸ Fin.snoc_init_self x)⟩
  cube := fun x => by
    change S.embed (Fin.snoc x t) ∈ Cube N ↔ x ∈ Cube m
    rw [S.cube,snoc_mem_cube]
    exact and_iff_left ⟨ht.1.le,ht.2.le⟩
  rim := fun x => by
    change S.embed (Fin.snoc x t) ∈ CubeBd N ↔ x ∈ CubeBd m
    rw [S.rim,snoc_angular_rim ht]

theorem atLevel_embed (S : AngularSection (m+1) N) {t : ℝ} (ht : t ∈ Ioo (-1) 1) (x : V m) :
    (S.atLevel ht).embed x = S.embed (Fin.snoc x t) := rfl

theorem mask_nonempty (S : AngularSection m N) : (Cube N ∩ S.mask).Nonempty :=
  ⟨S.embed 0,(S.cube _).2 (mem_closedBall_self zero_le_one),S.range_eq.le ⟨_,rfl⟩⟩

theorem side_nonempty (S : AngularSection (m+1) N) {t : ℝ} (ht : t ∈ Ioo (-1) 1) (s : Bool) :
    (Cube N ∩ S.side t s).Nonempty := by
  obtain ⟨x,hm,hx⟩ := (S.atLevel ht).mask_nonempty
  refine ⟨x, hm, hx.1, ?_⟩
  cases s
  · exact hx.2.ge
  · exact hx.2.le

/-- Reinsert all previously fixed coordinates without changing the transverse parameter. -/
def liftRibbon (S : AngularSection m N) (z : V m × V q) : V N × V q := (S.embed z.1,z.2)

theorem liftRibbon_atLevel (S : AngularSection ((m+1)+1) N) {t : ℝ} (ht : t ∈ Ioo (-1) 1) (z : V (m+1) × V q) :
    (S.atLevel ht).liftRibbon z = S.liftRibbon (equatorialParameter m q t z) := rfl

theorem image_liftRibbon (S : AngularSection m N) (r : ℝ) :
    S.liftRibbon '' (CubeBd m ×ˢ closedBall (0 : V q) r) = (CubeBd N ∩ S.mask) ×ˢ closedBall (0 : V q) r := by
  rw [← S.image_rim]
  ext y
  exact ⟨fun ⟨z,hz,e⟩ => e ▸ ⟨⟨z.1,hz.1,rfl⟩,hz.2⟩,
    fun ⟨⟨x,hx,e⟩,hy⟩ => ⟨(x,y.2),⟨hx,hy⟩,Prod.ext e rfl⟩⟩

end AngularSection

namespace FixedHandleDisk

variable {d ni nr k : ℕ} {D : SurgeryData d ni nr k} {A : V (k+1) × ℝ → V nr}
  {P : FixedHandleDisk D} {T : ExtendedTube D A}

/-- The clipped spanning cap has the original disk chart on every point and the
original prescribed boundary parametrization on its residual cube sphere. -/
theorem exists_residualCapChart {m : ℕ} (P : FixedHandleDisk D) (S : AngularSection m (k+1)) :
    ∃ e : PLEquiv (Cube m) (P.cap S.mask),
      (∀ x, (e.toHomeomorph x : V nr) = P.chart.toHomeomorph ⟨S.embed x,(S.cube _).2 x.2⟩) ∧
      ∀ x (hx : x ∈ CubeBd m),
        (e.toHomeomorph ⟨x,sphere_subset_closedBall hx⟩ : V nr) = D.u (S.embed x) := by
  let K := Cube (k+1) ∩ S.mask
  let v : PLEquiv (Cube m) K := PLEquiv.ofInjOn' (isCell_cube m).isCompactPolyhedron
    (isPLOn_continuousAffineMap S.embed _) (fun _ _ _ _ h => by simpa only [S.left_inv] using congrArg S.project h)
    S.image_cube
  have vv (x : Cube m) : (v.toHomeomorph x : V (k+1)) = S.embed x := PLEquiv.ofInjOn'_apply _ _ _ _ x
  have sub : P.cap S.mask ⊆ P.disk := fun _ ⟨x,_,e⟩ => e ▸ (P.chart.toHomeomorph x).2
  have maps : P.chart.MapsPair K (P.cap S.mask) := by
    intro x
    constructor
    · rintro ⟨y,hy,e⟩
      have eq := P.chart.toHomeomorph.injective (Subtype.ext e)
      exact eq.symm ▸ hy
    · exact fun h => ⟨x,h,rfl⟩
  let u := P.chart.restrictPair inter_subset_left sub maps
  let e := v.trans u
  have val (x : Cube m) : (e.toHomeomorph x : V nr) = P.chart.toHomeomorph ⟨S.embed x,(S.cube _).2 x.2⟩ := by
    change (u.toHomeomorph (v.toHomeomorph x) : V nr) = _
    rw [PLEquiv.restrictPair_apply]
    exact congrArg (fun z => (P.chart.toHomeomorph z : V nr)) (Subtype.ext (vv x))
  exact ⟨e,val,fun x hx => (val _).trans (P.boundary ⟨_,(S.rim x).2 hx⟩)⟩

/-- Every transverse fiber of the residual ribbon is the full original fiber. -/
theorem residualRibbon_image {m : ℕ} (T : ExtendedTube D A) (S : AngularSection m (k+1)) :
    (T.tube ∘ S.liftRibbon) '' (CubeBd m ×ˢ closedBall (0 : V D.q') 2) = ribbonPart T S.mask := by
  rw [image_comp,S.image_liftRibbon]

/-- The residual cap and ribbon meet exactly at the original zero section over
the lower sphere, in its inherited parametrization. -/
theorem residualCap_inter_ribbon {m : ℕ} (S : AngularSection m (k+1))
    (hend : ∀ x ∈ CubeBd (k+1), A (x,1) = D.u x) :
    P.cap S.mask ∩ ribbonPart T S.mask = (D.u ∘ S.embed) '' CubeBd m := by
  rw [P.cap_inter_ribbon (T := T) hend, image_comp,S.image_rim]

/-- Cutting a residual spine amounts to intersecting the original angular mask;
the cap and all transverse fibers keep their original parametrizations. -/
theorem piece_inter_preimage (K : Set (V (k+1))) {f : V nr → ℝ} {u : V (k+1) → ℝ}
    (hc : ∀ x : Cube (k+1), x.val ∈ K → f (P.chart.toHomeomorph x) = u x)
    (ht : ∀ z ∈ ribbonDomain k D.q' 3, z.1 ∈ K → f (T.tube z) = u z.1) (W : Set ℝ) :
    P.piece T (K ∩ u ⁻¹' W) = P.piece T K ∩ f ⁻¹' W := by
  ext y
  have ev (x : V (k+1)) (v : V D.q') (hx : x ∈ CubeBd (k+1)) (hv : v ∈ closedBall 0 2) (hk : x ∈ K) :
      f (T.tube (x,v)) = u x := ht _ ⟨hx,closedBall_subset_closedBall (by norm_num : (2:ℝ) ≤ 3) hv⟩ hk
  constructor
  · rintro (⟨⟨x,v⟩,⟨⟨hx,hk,hw⟩,hv⟩,rfl⟩ | ⟨x,⟨_,hk,hw⟩,rfl⟩)
    · refine ⟨Or.inl ⟨(x,v),⟨⟨hx,hk⟩,hv⟩,rfl⟩,?_⟩
      change f (T.tube (x,v)) ∈ W
      rwa [ev x v hx hv hk]
    · refine ⟨Or.inr ⟨x,⟨x.2,hk⟩,rfl⟩,?_⟩
      change f (P.chart.toHomeomorph x) ∈ W
      rwa [hc x hk]
  · rintro ⟨(⟨⟨x,v⟩,⟨⟨hx,hk⟩,hv⟩,rfl⟩ | ⟨x,⟨_,hk⟩,rfl⟩),hw⟩
    · change f (T.tube (x,v)) ∈ W at hw
      rw [ev x v hx hv hk] at hw
      exact Or.inl ⟨(x,v),⟨⟨hx,hk,hw⟩,hv⟩,rfl⟩
    · change f (P.chart.toHomeomorph x) ∈ W at hw
      rw [hc x hk] at hw
      exact Or.inr ⟨x,⟨x.2,hk,hw⟩,rfl⟩

/-- On an arbitrary residual angular wall, both half-spines and the next face
collapse to points. The height only needs to match on the present wall. -/
theorem collapses_residualCuts {m : ℕ} (S : AngularSection (m+1) (k+1))
    (hend : ∀ x ∈ CubeBd (k+1), A (x,1) = D.u x) {f : V nr → ℝ} {t : ℝ} (ht : t ∈ Ioo (-1) 1)
    (capHeight : ∀ x : Cube (k+1), x.val ∈ S.mask → f (P.chart.toHomeomorph x) = S.last x)
    (tubeHeight : ∀ z ∈ ribbonDomain k D.q' 3, z.1 ∈ S.mask → f (T.tube z) = S.last z.1) :
    (∀ s, ∃ p ∈ cutSide (P.piece T S.mask) f t s, Collapses (cutSide (P.piece T S.mask) f t s) {p}) ∧
    P.piece T (S.atLevel ht).mask = cutLevel (P.piece T S.mask) f t ∧
    ∃ p ∈ cutLevel (P.piece T S.mask) f t, Collapses (cutLevel (P.piece T S.mask) f t) {p} := by
  have eq (s : Bool) : P.piece T (S.side t s) = cutSide (P.piece T S.mask) f t s := by
    cases s
    · exact P.piece_inter_preimage S.mask capHeight tubeHeight (Ici t)
    · exact P.piece_inter_preimage S.mask capHeight tubeHeight (Iic t)
  have face : P.piece T (S.atLevel ht).mask = cutLevel (P.piece T S.mask) f t :=
    P.piece_inter_preimage S.mask capHeight tubeHeight {t}
  refine ⟨fun s => ?_,face,?_⟩
  · rw [← eq s]
    obtain ⟨p,hp,h⟩ := (P.collapses_piece (T:=T) hend (S.side_poly t s) (S.side_nonempty ht s)).2
    exact ⟨p,Or.inr hp,h⟩
  · rw [← face]
    obtain ⟨p,hp,h⟩ := (P.collapses_piece (T:=T) hend (S.atLevel ht).mask_poly (S.atLevel ht).mask_nonempty).2
    exact ⟨p,Or.inr hp,h⟩

end FixedHandleDisk
end TopComb.MW.LinearFrame.LML
