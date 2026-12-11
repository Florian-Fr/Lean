module

public import TopComb.MW.Main.LMLTubePatch
public import TopComb.MW.Main.LMLRibbonCap

@[expose] public section

/-!
# Extending prescribed pair germs across a complementary spherical cap

A full-dimensional ball cuts a central sphere in a proper disk. In the
ambient complementary ball the rest of the central sphere is another
proper disk. Relative disk unknotting extends a prescribed map of the
first ball while fixing the entire central sphere pointwise.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric Topology Filter TauCeti UKCollar

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {n m : ℕ} {S Z N N' B : Set E}

omit [FiniteDimensional ℝ E] in
private theorem sphere_cover (hs : IsPLSphere n S) (sub : N ⊆ S) : N ∪ closure (S \ N) = S := by
  refine Subset.antisymm (union_subset sub (closure_minimal sdiff_subset hs.isCompact.isClosed)) fun x hx => ?_
  by_cases h : x ∈ N
  · exact Or.inl h
  · exact Or.inr (subset_closure ⟨hx,h⟩)

private theorem complementary_disk (hs : IsPLSphere n S) (hz : IsPLSphere m Z) (zS : Z ⊆ S)
    (hN : IsProperBallPair n m N B) (nS : N ⊆ S) (hB : N ∩ Z = B) :
    IsProperBallPair n m (closure (S \ N)) (closure (Z \ B)) := by
  have bZ : B ⊆ Z := hB.ge.trans inter_subset_right
  obtain ⟨o,ob,_⟩ := ballComplementStmt n E S N hs hN.1.1 nS
  obtain ⟨c,cb,meet⟩ := ballComplementStmt m E Z B hz hN.1.2.1 bZ
  have cZ : closure (Z \ B) ⊆ Z := closure_minimal sdiff_subset hz.isCompact.isClosed
  refine ⟨⟨o,c,closure_mono fun x hx => ⟨zS hx.1,fun h => hx.2 (hB.le ⟨h,hx.1⟩)⟩⟩,?_⟩
  rw [ob,cb]
  exact Subset.antisymm (fun _ h => hN.2.le ⟨hB.le ⟨plBoundary_subset _ _ h.2,cZ h.1⟩,h.2⟩)
    (fun _ h => ⟨(meet.ge h).1,(hN.2.ge h).2⟩)

/-- Any map of the prescribed full-dimensional ball that fixes its exact
central disk extends over the ambient sphere while fixing every central
sphere point. -/
theorem exists_sphere_extension_of_traced_ball (hm : 0 < m) (hd : m+3 ≤ n)
    (hs : IsPLSphere n S) (hz : IsPLSphere m Z) (zS : Z ⊆ S)
    (hN : IsProperBallPair n m N B) (nS : N ⊆ S) (hB : N ∩ Z = B)
    (f : PLEquiv N N') (nS' : N' ⊆ S) (hB' : N' ∩ Z = B)
    (fix : ∀ x : N, x.val ∈ B → (f.toHomeomorph x : E) = x) :
    ∃ F : PLEquiv S S,
      (∀ x : N, (F.toHomeomorph ⟨x.val,nS x.2⟩ : E) = f.toHomeomorph x) ∧
      ∀ x : Z, (F.toHomeomorph ⟨x.val,zS x.2⟩ : E) = x := by
  have pair : f.MapsPair B B := by
    intro x
    constructor
    · intro h
      let y := f.toHomeomorph x
      have he : (f.toHomeomorph ⟨y.val,hN.1.2.2 h⟩ : E) = y := fix _ h
      have e := congrArg Subtype.val (f.toHomeomorph.injective (Subtype.ext he))
      exact e ▸ h
    · intro h
      exact (fix _ h) ▸ h
  have hN' := hN.of_pairPLHomeomorphic (hB'.ge.trans inter_subset_left) ⟨f,pair⟩
  let C := closure (Z \ B)
  let O := closure (S \ N)
  let O' := closure (S \ N')
  have left := complementary_disk hs hz zS hN nS hB
  have right := complementary_disk hs hz zS hN' nS' hB'
  obtain ⟨o,ob,meet⟩ := ballComplementStmt n E S N hs hN.1.1 nS
  obtain ⟨o',ob',meet'⟩ := ballComplementStmt n E S N' hs hN'.1.1 nS'
  have dim : n = (n-1)+1 := by omega
  let fb := f.restrictPair (plBoundary_subset _ _) (plBoundary_subset _ _) (f.image_plBoundary hN.1.1)
  let b := fb.cast ((congrArg (fun i => plBoundary i O) dim).symm ▸ ob.symm)
    ((congrArg (fun i => plBoundary i O') dim).symm ▸ ob'.symm)
  have bv (y : E) (hy : y ∈ plBoundary ((n-1)+1) O) :
      (b.toHomeomorph ⟨y,hy⟩ : E) = f.toHomeomorph ⟨y,plBoundary_subset _ _ (ob.le (dim ▸ hy))⟩ :=
    (PLEquiv.cast_apply _ _ _ _).trans (PLEquiv.restrictPair_apply _ _ _ _ _)
  have std := unknotBallStmt_all' m n hd E O C left
  have std' := unknotBallStmt_all' m n hd E O' C right
  obtain ⟨g,gb,gc⟩ := TopComb.MW.LML.extendBoundaryAndBall hm (by omega) (dim ▸ std) (dim ▸ std') b (PLEquiv.refl C) (by
    intro y hy hbd
    rw [bv y hbd]
    have yz : y ∈ Z := (closure_minimal sdiff_subset hz.isCompact.isClosed) hy
    have hyN : y ∈ N := plBoundary_subset _ _ (ob.le ((congrArg (fun i => plBoundary i O) dim).ge hbd))
    exact (fix ⟨y,hyN⟩ (hB.le ⟨hyN,yz⟩)).symm)
  have agree (x : E) (h : x ∈ N) (h' : x ∈ O) : (f.toHomeomorph ⟨x,h⟩ : E) = g.toHomeomorph ⟨x,h'⟩ := by
    have hb : x ∈ plBoundary ((n-1)+1) O := dim ▸ ob.ge (meet.le ⟨h',h⟩)
    exact ((gb x hb).trans (bv x hb)).symm
  obtain ⟨w,wf,wg⟩ := PLEquiv.exists_union hN.1.1.isCompactPolyhedron' o.isCompactPolyhedron' f g agree (by
    rintro y ⟨hy,hyo⟩
    let x := f.toHomeomorph.symm ⟨y,hy⟩
    have e : (f.toHomeomorph x : E) = y := congrArg Subtype.val (f.toHomeomorph.apply_symm_apply _)
    have bd := (f.image_plBoundary hN.1.1 x).1 (e.symm ▸ meet'.le ⟨hyo,hy⟩)
    exact ⟨x,x.2,(meet.ge bd).1,e.symm⟩)
  let F := w.cast (sphere_cover hs nS) (sphere_cover hs nS')
  have ev (x : N) : (F.toHomeomorph ⟨x.val,nS x.2⟩ : E) = f.toHomeomorph x :=
    (PLEquiv.cast_apply _ _ _ _).trans (wf _ x.2)
  refine ⟨F,ev,fun x => ?_⟩
  by_cases hx : x.val ∈ B
  · exact (ev ⟨x.val,hN.1.2.2 hx⟩).trans (fix _ hx)
  · have xc : x.val ∈ C := subset_closure ⟨x.2,hx⟩
    exact (PLEquiv.cast_apply _ _ _ _).trans ((wg _ (left.1.2.2 xc)).trans (gc _ xc))

private theorem sphere_interior (hn : 0 < n) (hS : IsPLSphere n S) {x : E} (hx : x ∈ S) :
    IsPLInteriorPoint n S x := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨N,e,ns,e0,_⟩ := exists_hemisphere_chart hS hx
  have hb := (isPLBall_crossBall (j+1)).of_plEquiv e
  have nb : x ∉ plBoundary (j+1) N := by
    rw [← e0,e.image_plBoundary (isPLBall_crossBall (j+1)),plBoundary_crossBall]
    simp [crossSphere]
  exact ⟨N,ns,hb,mem_nhdsWithin_of_not_mem_plBoundary hS.isPLManifold hb ns (e0 ▸ (e.toHomeomorph _).2) nb,nb⟩

/-- A PL pair germ on a neighborhood of a collapsible footprint of a central
sphere globalizes while preserving its entire central sphere pointwise. The
global map agrees with the germ on a neighborhood of the whole footprint. -/
theorem exists_sphereGermExtension {s k p : ℕ} {S Z X U W : Set (Fin s → ℝ)}
    (hp : 3 ≤ p) (hs : IsPLSphere (k+1+p) S) (hz : IsPLSphere (k+1) Z) (zS : Z ⊆ S)
    (col : ∃ x ∈ X, Collapses X {x}) (xz : X ⊆ Z)
    (e : PLEquiv U W) (ws : W ⊆ S) (hu : ∀ x ∈ X, U ∈ 𝓝[S] x)
    (pair : e.MapsPair Z Z) (fix : ∀ x : U, x.val ∈ Z → (e.toHomeomorph x).val = x.val) :
    ∃ F : PLEquiv S S, (∀ x : Z, (F.toHomeomorph ⟨x.val,zS x.2⟩).val = x.val) ∧
      ∃ N ⊆ U, ∃ sub : N ⊆ S, (∀ x ∈ X, N ∈ 𝓝[S] x) ∧
        ∀ x : N, ∀ hx : x.val ∈ U, (F.toHomeomorph ⟨x.val,sub x.2⟩).val = (e.toHomeomorph ⟨x.val,hx⟩).val := by
  let O := interior (Sᶜ ∪ U)
  have xo : X ⊆ O := by
    intro x hx
    obtain ⟨v,hv,hv'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hu x hx)
    apply mem_interior_iff_mem_nhds.2 (mem_of_superset hv fun y hy => ?_)
    by_cases h : y ∈ S
    · exact Or.inr (hv' ⟨hy,h⟩)
    · exact Or.inl h
  obtain ⟨P⟩ := exists_normalBallPatch hp hs.isPLManifold hz.isPLManifold zS col xz
    (fun _ hx => sphere_interior (by omega) hs (zS (xz hx))) (fun _ hx => sphere_interior (by omega) hz (xz hx))
    isOpen_interior xo
  have ns : P.ambient ⊆ S := P.ambient_sub.trans inter_subset_left
  have nu : P.ambient ⊆ U := fun _ h => (interior_subset (P.ambient_sub h).2).resolve_left (not_not_intro (ns h))
  let A := {y | ∃ x : U, x.val ∈ P.ambient ∧ y = (e.toHomeomorph x).val}
  let f := e.restrictPair nu (e.image_subset P.ambient) (e.mapsPair_image P.ambient)
  have bound : A ∩ Z = P.base := by
    refine Subset.antisymm ?_ (fun y hy => ?_)
    · rintro _ ⟨⟨x,hx,rfl⟩,hz'⟩
      have hz' := (pair x).1 hz'
      exact (fix x hz') ▸ P.base_eq.le ⟨hx,hz'⟩
    · obtain ⟨hn,hz'⟩ := P.base_eq.ge hy
      exact ⟨⟨⟨y,nu hn⟩,hn,(fix ⟨y,nu hn⟩ hz').symm⟩,hz'⟩
  have ff (x : P.ambient) : (f.toHomeomorph x).val = (e.toHomeomorph ⟨x.val,nu x.2⟩).val :=
    e.restrictPair_apply _ _ _ x
  obtain ⟨F,hF,hFz⟩ := exists_sphere_extension_of_traced_ball (by omega) (by omega) hs hz zS P.proper ns P.base_eq
    f ((e.image_subset _).trans ws) bound (fun x hx => (ff x).trans (fix _ (P.base_eq.ge hx).2))
  refine ⟨F,hFz,P.ambient,nu,ns,fun x hx => ?_,fun x _ => (hF x).trans (ff x)⟩
  have hO : O ∈ 𝓝[S] x := mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds (xo hx))
  exact (nhdsWithin_inter_of_mem' hO) ▸ (P.around x hx).1

/-- Transporting a set by a continuous linear change of coordinates preserves
its complete PL structure, including for noncompact sets. -/
def linearImageEquiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E ≃L[ℝ] F) (A : Set E) :
    PLEquiv A (L '' A) := PLEquiv.ofInverse L L.symm
  (isPLOn_continuousAffineMap L.toContinuousLinearMap.toContinuousAffineMap _)
  (isPLOn_continuousAffineMap L.symm.toContinuousLinearMap.toContinuousAffineMap _)
  (mapsTo_image _ _) (by rintro _ ⟨z,hz,rfl⟩; simpa using hz)
  (fun _ _ => L.symm_apply_apply _) (fun _ _ => L.apply_symm_apply _)

/-- Coordinate-independent version for the disk footprint used in an angular
hemisphere. The resulting coordinate germ fixes the whole central sphere. -/
theorem exists_globalize_disk_germ {k p b : ℕ} {S Z X U W : Set E} (hp : 3 ≤ p)
    (hs : IsPLSphere (k+1+p) S) (hz : IsPLSphere (k+1) Z) (zS : Z ⊆ S) (hX : IsPLBallE b X) (xz : X ⊆ Z)
    (e : PLEquiv U W) (us : U ⊆ S) (ws : W ⊆ S) (hu : ∀ x ∈ X, U ∈ 𝓝[S] x)
    (pair : e.MapsPair Z Z) (fix : ∀ x : U, x.val ∈ Z → (e.toHomeomorph x).val = x.val) :
    ∃ F : PLEquiv S S, (∀ x : Z, (F.toHomeomorph ⟨x.val,zS x.2⟩).val = x.val) ∧
      ∃ K ⊆ U, (∀ x ∈ X, K ∈ 𝓝[S] x) ∧
        ∀ x : U, x.val ∈ K → (F.toHomeomorph ⟨x.val,us x.2⟩).val = (e.toHomeomorph x).val := by
  let L : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let i := linearImageEquiv L
  let g := (i U).symm.trans (e.trans (i W))
  have gval (u : L '' U) : (g.toHomeomorph u).val = L (e.toHomeomorph ((i U).toHomeomorph.symm u)).val := rfl
  have invval {A : Set E} (u : L '' A) : ((i A).toHomeomorph.symm u).val = L.symm u := rfl
  have p (x : L '' U) : (g.toHomeomorph x).val ∈ L '' Z ↔ x.val ∈ L '' Z := by
    rw [gval,L.injective.mem_set_image]
    rw [pair,invval]
    refine ⟨fun h => ⟨L.symm x,h,L.apply_symm_apply _⟩,?_⟩
    rintro ⟨y,hy,eq⟩
    rw [← eq,L.symm_apply_apply]
    exact hy
  have fx (x : L '' U) (h : x.val ∈ L '' Z) : (g.toHomeomorph x).val = x.val := by
    rw [gval,fix _ ((pair _).1 (L.injective.mem_set_image.1 (gval x ▸ (p x).2 h))),invval,L.apply_symm_apply]
  obtain ⟨F,hF,K,ku,ks,hn,agree⟩ := exists_sphereGermExtension hp (hs.of_plEquiv (i S)) (hz.of_plEquiv (i Z))
    (image_mono zS) (PairCollar.exists_collapses_of_isPLBall (hX.of_plEquiv (i X))) (image_mono xz) g (image_mono ws)
    (fun _ ⟨x,hx,e'⟩ => e' ▸ (i S).image_mem_nhdsWithin (f:=L) (fun _ => rfl) us (zS (xz hx)) (hu x hx)) p fx
  let G := (i S).trans (F.trans (i S).symm)
  have Gval (x : S) : (G.toHomeomorph x).val = L.symm (F.toHomeomorph ((i S).toHomeomorph x)).val := rfl
  refine ⟨G,fun x => ?_,L ⁻¹' K,fun x hx => L.injective.mem_set_image.1 (ku hx),fun x hx => ?_,fun x hx => ?_⟩
  · exact (Gval _).trans ((congrArg L.symm (hF ⟨L x,mem_image_of_mem L x.2⟩)).trans (L.symm_apply_apply _))
  · have t : Tendsto L (𝓝[S] x) (𝓝[L '' S] (L x)) := tendsto_nhdsWithin_iff.2
      ⟨L.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        mem_of_superset self_mem_nhdsWithin (fun _ h => mem_image_of_mem L h)⟩
    exact t (hn (L x) (mem_image_of_mem L hx))
  · have z := agree ⟨L x,hx⟩ (mem_image_of_mem L x.2)
    have eq : (F.toHomeomorph ((i S).toHomeomorph ⟨x.val,us x.2⟩)).val = L (e.toHomeomorph x).val := by
      exact z.trans ((gval ⟨L x,mem_image_of_mem L x.2⟩).trans
        (congrArg (fun u : U => L (e.toHomeomorph u).val) (Subtype.ext (L.symm_apply_apply _))))
    rw [Gval,eq,L.symm_apply_apply]

end TopComb.MW.LinearFrame.LML
