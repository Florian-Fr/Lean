module

public import TopComb.MW.Main.LMLAngularCut
public import TopComb.MW.LML.FixedAngularWall

@[expose] public section

/-!
# An angular cut of a parametrized proper ribbon

Cutting at the last angular coordinate gives a lower-dimensional proper ribbon
on the wall, with its original disk parameter. Each half ribbon carries a
product chart whose two boundary factors are the wall and the old outer boundary.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti TopComb.MW.LML

local notation "V" => fun n : ℕ => Fin n → ℝ

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {a k q : ℕ} {r t : ℝ} {B : Set E} {ψ : E → ℝ}
  {f : V ((k+1)+1) × V q → E}

private theorem exists_radiusEquiv (q : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ e : PLEquiv (Cube q) (closedBall (0 : V q) r), ∀ z, (e.toHomeomorph z : V q) = r • z.val := by
  let l := r • ContinuousLinearMap.id ℝ (V q)
  have im : l '' Cube q = closedBall 0 r := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      change r • x ∈ closedBall (0 : V q) r
      rw [mem_closedBall_zero_iff,norm_smul, Real.norm_eq_abs,abs_of_pos hr]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hx) hr.le
    · intro hz
      refine ⟨r⁻¹ • z, mem_closedBall_zero_iff.2 ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, inv_mul_le_iff₀ hr, mul_one]
        exact mem_closedBall_zero_iff.1 hz
      · change r • r⁻¹ • z = z
        rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  let e := PLEquiv.ofInjOn' (isCell_cube q).isCompactPolyhedron (isPLOn_continuousAffineMap l.toContinuousAffineMap _)
    (show InjOn l (Cube q) from (smul_right_injective (V q) hr.ne').injOn) im
  exact ⟨e, fun z => PLEquiv.ofInjOn'_apply _ _ _ _ z⟩

/-- A half ribbon is a product of two disks. Its first sphere is the wall and its
second sphere is the original ambient boundary; both equivalences are pointwise. -/
theorem IsProperRibbon.angularHalf (hf : IsProperRibbon (k+1) q (a+2) r B f)
    (hr : 0 < r) (ht : t ∈ Ioo (-1) 1) (s : Bool)
    (height : ∀ z ∈ ribbonDomain (k+1) q r, ψ (f z) = angularHeight (k+1) z.1) :
    ∃ e : PLEquiv (Cube (k+1) ×ˢ Cube q) ((f '' ribbonDomain (k+1) q r) ∩ cutSide B ψ t s),
      (∀ z, ψ (e.toHomeomorph z) = t ↔ z.val.1 ∈ CubeBd (k+1)) ∧
      ∀ z, (e.toHomeomorph z : E) ∈ plBoundary (a+2) B ↔ z.val.2 ∈ CubeBd q := by
  obtain ⟨b, -, bh⟩ := exists_angularDisk (k+1) s ht
  obtain ⟨c, ch⟩ := exists_radiusEquiv q hr
  obtain ⟨u, uh⟩ := exists_cartesianEquiv b c
  let S := angularSide (k+1) t s ×ˢ closedBall (0 : V q) r
  have sub : S ⊆ ribbonDomain (k+1) q r := fun _ hz => ⟨hz.1.1,hz.2⟩
  have im : f '' S = (f '' ribbonDomain (k+1) q r) ∩ cutSide B ψ t s := by
    ext w
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨mem_image_of_mem _ (sub hz),hf.mapsTo (sub hz),?_⟩
      rw [height _ (sub hz)]
      exact hz.1.2
    · rintro ⟨⟨z,hz,rfl⟩,_,hc⟩
      rw [height _ hz] at hc
      exact ⟨z,⟨⟨hz.1,hc⟩,hz.2⟩,rfl⟩
  have cp : IsCompactPolyhedron S := UKCollar.isCompactPolyhedron_prod
    ((isPLBall_closedBall _).of_plEquiv b).isCompactPolyhedron' (isCell_closedBall_zero r).isCompactPolyhedron
  let v := PLEquiv.ofInjOn' cp (hf.pl.isPLOn.mono sub) (hf.inj.mono sub) im
  let e := u.trans v
  have val (z) : (e.toHomeomorph z : E) = f (u.toHomeomorph z) := PLEquiv.ofInjOn'_apply _ _ _ _ _
  refine ⟨e, fun z => ?_,fun z => ?_⟩
  · rw [val, height _ (sub (u.toHomeomorph z).2), uh]
    exact bh _
  · rw [val, hf.boundary _ (sub (u.toHomeomorph z).2), uh, ch]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, CubeBd, mem_sphere_zero_iff_norm]
    constructor <;> intro h <;> nlinarith

/-- Construct both marked ball pairs and recognize their complementary boundary
products from the angular height. The only geometric input is the ambient cut. -/
theorem IsProperRibbon.angularCut (hf : IsProperRibbon (k+1) q (a+2) r B f)
    (hr : 0 < r) (ht : t ∈ Ioo (-1) 1) (hB : IsPLBallE (a+2) B) (G : LevelCutGeometry (a+1) B ψ t)
    (height : ∀ z ∈ ribbonDomain (k+1) q r, ψ (f z) = angularHeight (k+1) z.1) :
    ∃ C : BallPairCut a (k+1+q) B (f '' ribbonDomain (k+1) q r),
      (∀ s, (C.half s).ambient = cutSide B ψ t s) ∧ C.seam = cutLevel B ψ t ∧
      ∀ s, ∃ i : PLEquiv (complementaryProduct k q) ((C.half s).sheet ∩ (C.half s).outside),
        ∀ z, (i.toHomeomorph z : E) ∈ plBoundary (a+1) (C.half s).outside ↔ z.val.1 ∈ CubeBd (k+1) := by
  let X := f '' ribbonDomain (k+1) q r
  choose e face outer using (fun s => hf.angularHalf hr ht s height)
  have rect := diskProduct_geometry (k+1) (isPLBall_closedBall q)
  have pairs (s) : IsProperBallPair (a+2) (k+1+q) (cutSide B ψ t s) (X ∩ cutSide B ψ t s) := by
    refine ⟨⟨G.side_ball s,rect.1.of_plEquiv (e s),inter_subset_right⟩,?_⟩
    ext x
    by_cases hx : x ∈ X ∩ cutSide B ψ t s
    · obtain ⟨z,he⟩ := (e s).toHomeomorph.surjective ⟨x,hx⟩
      have ez : ((e s).toHomeomorph z : E) = x := congrArg Subtype.val he
      rw [Set.mem_inter_iff,and_iff_right hx,G.boundary s x hx.2,← ez,(e s).image_plBoundary rect.1,
        rect.2 _ z.2,plBoundary_closedBall,outer,face,or_comm]
    · exact iff_of_false (fun h => hx h.1) (fun h => hx (plBoundary_subset _ _ h))
  obtain ⟨C, sides, seam⟩ := G.exists_ballPairCut hB pairs
  refine ⟨C,sides,seam,fun s => ?_⟩
  have hs : (C.half s).sheet = X ∩ cutSide B ψ t s := (C.piece s).trans (congrArg (X ∩ ·) (sides s))
  let u := (e s).cast rfl hs.symm
  have ue (z) : (u.toHomeomorph z : E) = (e s).toHomeomorph z := PLEquiv.cast_apply _ _ _ _
  obtain ⟨i,-,hp⟩ := (C.half s).complementaryChart u (fun z => by
    rw [(C.cut s).trans seam, ue, Set.mem_ofPred_eq, and_iff_right ((e s).toHomeomorph z).2.2.1]
    exact face s z) (fun z => by
    rw [C.outside,sides,ue,Set.mem_inter_iff,and_iff_right ((e s).toHomeomorph z).2.2]
    exact outer s z)
  exact ⟨i,hp⟩

/-- Extend the lower-rank ribbon correspondence from one dividing wall. Every
point of the resulting ambient map is prescribed on the whole ribbon and on
the whole wall. The two balls may be in different Euclidean spaces. -/
theorem exists_extend_angularRibbons {B' : Set F} {φ : F → ℝ} {g : V ((k+1)+1) × V q → F}
    (hf : IsProperRibbon (k+1) q (a+2) r B f) (hg : IsProperRibbon (k+1) q (a+2) r B' g)
    (hr : 0 < r) (ht : t ∈ Ioo (-1) 1) (hq : 2 ≤ q) (hc : k+1+q+k+3 ≤ a+2)
    (hB : IsPLBallE (a+2) B) (hB' : IsPLBallE (a+2) B')
    (G : LevelCutGeometry (a+1) B ψ t) (G' : LevelCutGeometry (a+1) B' φ t)
    (hψ : ∀ z ∈ ribbonDomain (k+1) q r, ψ (f z) = angularHeight (k+1) z.1)
    (hφ : ∀ z ∈ ribbonDomain (k+1) q r, φ (g z) = angularHeight (k+1) z.1)
    (w : PLEquiv (cutLevel B ψ t) (cutLevel B' φ t))
    (hw : ∀ z (hz : z ∈ ribbonDomain k q r),
      (w.toHomeomorph ⟨f (equatorialParameter k q t z),(hf.on_angularWall ht G hψ).mapsTo hz⟩ : F) =
        g (equatorialParameter k q t z)) :
    ∃ H : PLEquiv B B', (∀ x (hx : x ∈ cutLevel B ψ t),
      (H.toHomeomorph ⟨x,hx.1⟩ : F) = w.toHomeomorph ⟨x,hx⟩) ∧
      ∀ z (hz : z ∈ ribbonDomain (k+1) q r), (H.toHomeomorph ⟨f z,hf.mapsTo hz⟩ : F) = g z := by
  let S := ribbonDomain (k+1) q r
  let X := f '' S
  let Y := g '' S
  obtain ⟨C,cs,ct,co⟩ := hf.angularCut hr ht hB G hψ
  obtain ⟨C',ds,dt,-⟩ := hg.angularCut hr ht hB' G' hφ
  have cp : IsCompactPolyhedron S := UKCollar.isCompactPolyhedron_prod (isPLSphere_sphere (k+1)).isPLManifold.1
    (isCell_closedBall_zero r).isCompactPolyhedron
  let i : PLEquiv S X := PLEquiv.ofInjOn' cp hf.pl.isPLOn hf.inj rfl
  let j : PLEquiv S Y := PLEquiv.ofInjOn' cp hg.pl.isPLOn hg.inj rfl
  let m := i.symm.trans j
  have iv (z : S) : (i.toHomeomorph z : E) = f z := PLEquiv.ofInjOn'_apply _ _ _ _ z
  have ms (z) (hz : z ∈ S) : (m.toHomeomorph ⟨f z,mem_image_of_mem f hz⟩ : F) = g z := by
    have eq : (⟨f z,mem_image_of_mem f hz⟩ : X) = i.toHomeomorph ⟨z,hz⟩ :=
      Subtype.ext (iv ⟨z,hz⟩).symm
    change (j.toHomeomorph (i.toHomeomorph.symm _) : F) = g z
    rw [eq, Homeomorph.symm_apply_apply]
    exact PLEquiv.ofInjOn'_apply _ _ _ _ _
  have pieces (s) : m.MapsPair (C.half s).ambient (C'.half s).ambient := by
    rintro ⟨_,⟨z,hz,rfl⟩⟩
    rw [cs,ds,ms z hz]
    apply and_congr (iff_of_true (hg.mapsTo hz) (hf.mapsTo hz))
    rw [hφ _ hz,hψ _ hz]
  let wall := w.cast ct.symm dt.symm
  have wv (y : C.seam) : (wall.toHomeomorph y : F) = w.toHomeomorph ⟨y,ct.le y.2⟩ :=
    PLEquiv.cast_apply _ _ _ _
  have compatible (x) (htx : x ∈ C.seam) (hx : x ∈ X) :
      (wall.toHomeomorph ⟨x,htx⟩ : F) = m.toHomeomorph ⟨x,hx⟩ := by
    obtain ⟨z,hz,rfl⟩ := hx
    have lev := (ct.le htx).2
    rw [hψ _ hz] at lev
    have hsn : Fin.snoc (Fin.init z.1) t = z.1 := by
      rw [← lev]
      exact Fin.snoc_init_self _
    let y := (Fin.init z.1,z.2)
    have eq : equatorialParameter k q t y = z := Prod.ext hsn rfl
    have hy : y ∈ ribbonDomain k q r := ⟨(snoc_angular_rim ht).1 (hsn.symm ▸ hz.1),hz.2⟩
    have h := hw y hy
    rw [wv,ms z hz]
    simpa only [eq] using h
  choose p hp using co
  obtain ⟨H,-,-,whole,marks⟩ := C.extend_angular C' hq hc (image_subset_iff.2 hf.mapsTo) m pieces wall compatible p hp
  exact ⟨H,fun x hx => (whole x (ct.ge hx)).trans (wv _),
    fun z hz => (marks (f z) (mem_image_of_mem _ hz)).trans (ms z hz)⟩

end TopComb.MW.LinearFrame.LML
