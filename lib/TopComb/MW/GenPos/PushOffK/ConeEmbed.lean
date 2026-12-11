module

public import TopComb.MW.GenPos.PushOffK.Coord
public import TopComb.Unknot.BallComplement
public import TopComb.PLMfd.ConeGauge
public import TopComb.PLMfd.BallLink

@[expose] public section

/-!
# Embedded cones in PL spheres: the constructive fibre connectivity

The general push-off (`TopComb.MW.GenPos.PushOffAll`) needs the fibres `S^n − B` to be
highly connected. We need a constructive, embedded form of this. Let `S` be a PL sphere, and let
`β : Z → S` be a PL embedding of a compact polyhedron `Z`, given with a cone-injective apex `b`.
Then `β` extends to a PL embedding of the cone `b * Z` into `S`. Off `Z`, the extension misses a
prescribed set `Y` of low dimension (`TopComb.MW.PushOffK.exists_cone_embedding`).

## Proof

* `S` minus a small cone neighbourhood of a point `p ∉ β(Z)` is a PL ball `D`
  (`TopComb.UKCollar.starComplement_of_mem`, via `BallComplementStmt`). It carries a chart
  `g : D → [0,1]^n` with inverse `f`.
* In the cube, cone from an apex `ĉ` in the open cube off the lines joining `g β(Z)` to itself
  and to `g Y` (`TopComb.MW.PushOffK.dimLE_lineSet`): `Ψ (t y + (1 - t) b) = f (t g β y + (1 - t) ĉ)`.
* Injectivity and the avoidance of `Y` are the choice of `ĉ`
  (`TopComb.MW.PushOffK.mem_lineSet_of_cone`). PL-ness is TauCeti's `IsPLOn.coneMap` together with the
  cone gauge (`TopComb.isPiecewiseAffineOn_coneGauge`), as in
  `TopComb.PLEquiv.exists_coneExtension_of_isCompactPolyhedron`.

The dimension hypotheses are `dim Z + dim Y + 2 ≤ n` and `2 dim Z + 2 ≤ n`.
-/

noncomputable section

open Set Module TopComb TauCeti Topology Geometry

namespace TopComb.MW.PushOffK

variable {E : Type*} {F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
/-- **Conical extension of a PL map** over a compact polyhedral base, from a cone-injective apex:
`t • y + (1 - t) • a ↦ t • f y + (1 - t) • a'`. -/
theorem exists_coneExt {S : Set E} (hS : IsCompactPolyhedron S) {f : E → F} (hf : TauCeti.IsPLOn f S)
    {a : E} (haS : a ∉ S) (ha : IsConeInjective a S) (a' : F) :
    ∃ Φ : E → F, TauCeti.IsPLOn Φ (coneSet a S) ∧
      ∀ y ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, Φ (t • y + (1 - t) • a) = t • f y + (1 - t) • a' := by
  set base := (fun y => y - a) '' S
  have hbase : IsCompact base := hS.isCompact.image (continuous_id.sub continuous_const)
  let f' : E → F := fun w => f (w + a)
  have hf' : TauCeti.IsPLOn f' base := by
    let T : E →ᴬ[ℝ] E :=
      (ContinuousLinearMap.id ℝ _).toContinuousAffineMap + ContinuousAffineMap.const ℝ _ a
    refine (hf.comp (isPLOn_continuousAffineMap T base) ?_).congr fun w _ => rfl
    rintro _ ⟨y, hy, rfl⟩
    simpa [T] using hy
  let ψ : E → E × ℝ := fun z => (z - a, coneGauge a S z)
  let Φ : E → F := fun z => coneToJoin a' (coneMap ℝ f' (ψ z))
  have hΦ : ∀ y ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, Φ (t • y + (1 - t) • a) = t • f y + (1 - t) • a' := by
    intro y hy t ht
    have h1 : ψ (t • y + (1 - t) • a) = (t • (y - a), t) :=
      Prod.ext (by simp only [ψ]; module) (coneGauge_eq ha hy ht)
    simp only [Φ, h1, coneMap_smul, coneToJoin_apply, f', sub_add_cancel]
    rw [sub_smul, one_smul]
    abel
  have hψ : TauCeti.IsPLOn ψ (coneSet a S) := by
    let T : E →ᴬ[ℝ] E :=
      (ContinuousLinearMap.id ℝ E).toContinuousAffineMap - ContinuousAffineMap.const ℝ _ a
    have h1 : TauCeti.IsPLOn (fun z => z - a) (coneSet a S) :=
      (isPLOn_continuousAffineMap T _).congr fun z _ => by simp [T]
    exact h1.prodMk (isPiecewiseAffineOn_coneGauge hS haS ha).isPLOn
  have hmaps : MapsTo ψ (coneSet a S) (base.cone ℝ) := by
    rintro _ ⟨y, hy, t, ht, rfl⟩
    have h1 : ψ (t • y + (1 - t) • a) = (t • (y - a), t) :=
      Prod.ext (by simp only [ψ]; module) (coneGauge_eq ha hy ht)
    rw [h1]
    rcases ht.1.eq_or_lt with rfl | ht0
    · rw [zero_smul]
      exact Set.zero_mem_cone (𝕜 := ℝ) base
    · exact (Set.smul_mem_cone_iff (s := base) (y - a) ht0).2 (Set.mem_image_of_mem _ hy)
  have h2 : TauCeti.IsPLOn (coneMap ℝ f' ∘ ψ) (coneSet a S) :=
    (hf'.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional hbase).coneMap.isPLOn.comp hψ
      hmaps
  exact ⟨Φ, (isPLOn_continuousAffineMap (coneToJoin a') univ).comp h2 (mapsTo_univ _ _), hΦ⟩

omit [FiniteDimensional ℝ F] in
/-- A PL sphere is nonempty. -/
theorem sphere_nonempty {n : ℕ} {S : Set F} (hS : IsPLSphere n S) : S.Nonempty := by
  obtain ⟨e⟩ := hS
  have h0 : (0 : Fin (n + 1) → ℝ) ∈ frontier (unitCube (n + 1)) := by
    rw [frontier_unitCube]
    exact ⟨⟨fun _ => le_rfl, fun _ => zero_le_one⟩, 0, .inl rfl⟩
  exact ⟨_, (e.toHomeomorph ⟨0, h0⟩).2⟩

/-- **A PL ball is not thin**: a PL `m`-ball is not covered by finitely many affine subspaces of
dimension `< m` (`TopComb.MW.GenPosFam.not_dimLE_of_mem_nhdsWithin`, for any finite-dimensional
space). -/
theorem not_dimLE_of_isPLBall {m : ℕ} {B : Set F} (hB : IsPLBallE m B) {y : F} (hy : y ∈ B) :
    ¬ DimLE B ((m : ℤ) - 1) := by
  intro hdim
  obtain ⟨e⟩ := hB
  obtain ⟨f, g, hf, hg, hfe, hge⟩ := e.exists_maps
  have hx₀ : g y ∈ unitCube m := by rw [hge ⟨y, hy⟩]; exact (e.toHomeomorph.symm ⟨y, hy⟩).2
  have hgf : ∀ x ∈ unitCube m, g (f x) = x := fun x hx => by
    rw [hfe ⟨x, hx⟩, hge ⟨_, (e.toHomeomorph ⟨x, hx⟩).2⟩]
    simp
  have hfB : MapsTo f (unitCube m) B := fun x hx => by
    rw [hfe ⟨x, hx⟩]; exact (e.toHomeomorph ⟨x, hx⟩).2
  have hBc : IsCompact B := by
    have : f '' unitCube m = B := by
      refine Subset.antisymm (image_subset_iff.2 hfB) fun z hz => ⟨g z, ?_, ?_⟩
      · rw [hge ⟨z, hz⟩]; exact (e.toHomeomorph.symm ⟨z, hz⟩).2
      · rw [hge ⟨z, hz⟩, hfe ⟨_, (e.toHomeomorph.symm ⟨z, hz⟩).2⟩]; simp
    exact this ▸ (isCompact_unitCube m).image_of_continuousOn hf.continuousOn
  have hgpa : IsPiecewiseAffineOn g B :=
    hg.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional hBc
  refine GenPosFam.not_dimLE_of_mem_nhdsWithin_unitCube hx₀ (S := unitCube m)
    self_mem_nhdsWithin ?_
  refine (GenPosFam.dimLE_image_of_isPiecewiseAffineOn hgpa subset_rfl hdim).mono
    (fun x hx => ⟨f x, hfB hx, hgf x hx⟩) le_rfl

/-- **A PL `(n+1)`-sphere is not thin**: it is not covered by finitely many affine subspaces of
dimension `≤ n`. -/
theorem sphere_exists_notMem {n : ℕ} {S : Set F} (hS : IsPLSphere (n + 1) S) {Y : Set F}
    (hY : DimLE Y n) : ∃ p ∈ S, p ∉ Y := by
  by_contra hcon
  push Not at hcon
  obtain ⟨y, hy⟩ := sphere_nonempty hS
  obtain ⟨B, hBS, hB, hBy⟩ := hS.isPLManifold.2 y hy
  have hyB : y ∈ B := mem_of_mem_nhdsWithin hy hBy
  refine not_dimLE_of_isPLBall hB hyB ?_
  exact hY.mono (fun x hx => hcon x (hBS hx)) (by push_cast; omega)

/-- In a PL `(q+1)`-sphere, a point off a compact set `C` has a cone neighbourhood missing `C`,
and the closed complement of the cone is a PL ball. -/
theorem sphere_exists_ballChart {q : ℕ} {S : Set F} (hS : IsPLSphere (q + 1) S) {C : Set F}
    (hC : IsClosed C) {p : F} (hpS : p ∈ S) (hpC : p ∉ C) :
    ∃ D ⊆ S, C ∩ S ⊆ D ∧ IsPLBallE (q + 1) D := by
  classical
  have hSM : IsPLManifold (q + 1) S := hS.isPLManifold
  have hppoly : IsCompactPolyhedron ({p} : Set F) := by
    simpa using isCompactPolyhedron_convexHull_finset ({p} : Finset F)
  obtain ⟨K, hK, hJ⟩ := UKCollar.exists_triangulation_full_family hSM.1
    (D := fun _ : Unit => {p}) (fun _ => hppoly) (fun _ => singleton_subset_iff.2 hpS)
  obtain ⟨JX, hJX, hfX⟩ := hJ ()
  have hpK : p ∈ K.vertices := by
    have hpJX : p ∈ JX.space := hJX.2 ▸ mem_singleton p
    obtain ⟨σ, hσ, -⟩ := SimplicialComplex.mem_space_iff.1 hpJX
    have hσp : σ = {p} := by
      have hsub : (σ : Set F) ⊆ {p} := fun v hv =>
        hJX.2 ▸ JX.convexHull_subset_space hσ (subset_convexHull ℝ _ hv)
      obtain ⟨v, hv⟩ := JX.nonempty_of_mem_faces hσ
      have hvp : v = p := hsub hv
      exact Finset.eq_singleton_iff_unique_mem.2 ⟨hvp ▸ hv, fun w hw => hsub hw⟩
    exact SimplicialComplex.mem_vertices.2 (hfX.1 (hσp ▸ hσ))
  have hN : IsConeNbhd S p (faceLink K {p}).space := hSM.isConeNbhd_vertexLink hK hpK
  obtain ⟨lam, hl0, hl1, hsub⟩ :=
    TopComb.IsConeNbhd.exists_shrink_subset hN (hC.isOpen_compl.mem_nhds hpC)
  have hN' := TopComb.IsConeNbhd.shrink hN hl0 (hl1.trans (by norm_num))
  obtain ⟨hball, -, -⟩ := UKCollar.starComplement_of_mem hS hpS hN'
  refine ⟨_, ?_, fun x hx => subset_closure
    (show x ∈ S \ coneSet p _ from ⟨hx.2, fun hx' => hsub hx' hx.1⟩), hball⟩
  exact closure_minimal sdiff_subset hS.isPLManifold.1.isCompact.isClosed

/-- **Embedded cones in PL spheres.** Let `S` be a PL `(q+1)`-sphere, `Z` a nonempty compact
polyhedron of dimension `≤ j` seen injectively from `b ∉ Z`, and `β` PL and injective on `Z` with
values in `S`. If `Y` has dimension `≤ d`, with `j + d + 2 ≤ q + 1` and `2 j + 2 ≤ q + 1`, then
`β` extends to a PL map on the cone `b * Z`, injective, with values in `S`, sending the cone minus
its base off `Y`. -/
theorem exists_cone_embedding {q : ℕ} {S : Set F} (hS : IsPLSphere (q + 1) S) {Z : Set E}
    (hZ : IsCompactPolyhedron Z) {b : E} (hbZ : b ∉ Z) (hb : IsConeInjective b Z)
    {β : E → F} (hβ : TauCeti.IsPLOn β Z) (hβi : InjOn β Z) (hβS : MapsTo β Z S) {j d : ℤ}
    (hZd : DimLE Z j) {Y : Set F} (hY : DimLE Y d) (h1 : j + d + 2 ≤ q + 1)
    (h2 : 2 * j + 2 ≤ q + 1) :
    ∃ Ψ : E → F, TauCeti.IsPLOn Ψ (coneSet b Z) ∧ InjOn Ψ (coneSet b Z) ∧ EqOn Ψ β Z ∧
      MapsTo Ψ (coneSet b Z) S ∧ ∀ x ∈ coneSet b Z, x ∉ Z → Ψ x ∉ Y := by
  classical
  have hβpa : IsPiecewiseAffineOn β Z :=
    hβ.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional hZ.isCompact
  have hβZd : DimLE (β '' Z) j := GenPosFam.dimLE_image_of_isPiecewiseAffineOn hβpa subset_rfl hZd
  have hβZc : IsCompact (β '' Z) := hZ.isCompact.image_of_continuousOn hβ.continuousOn
  -- a point of `S` off `β Z`, and a ball chart containing `β Z`
  obtain ⟨p, hpS, hpZ⟩ := sphere_exists_notMem hS (hβZd.mono subset_rfl (by omega))
  obtain ⟨D, hDS, hZD, hD⟩ := sphere_exists_ballChart hS hβZc.isClosed hpS hpZ
  have hβD : MapsTo β Z D := fun y hy => hZD ⟨⟨y, hy, rfl⟩, hβS hy⟩
  obtain ⟨e⟩ := hD
  obtain ⟨f, g, hf, hg, hfe, hge⟩ := e.exists_maps
  have hfI : MapsTo f (unitCube (q + 1)) D := fun x hx => by
    rw [hfe ⟨x, hx⟩]; exact (e.toHomeomorph ⟨x, hx⟩).2
  have hgD : MapsTo g D (unitCube (q + 1)) := fun y hy => by
    rw [hge ⟨y, hy⟩]; exact (e.toHomeomorph.symm ⟨y, hy⟩).2
  have hfg : ∀ y ∈ D, f (g y) = y := fun y hy => by
    rw [hge ⟨y, hy⟩, hfe ⟨_, (e.toHomeomorph.symm ⟨y, hy⟩).2⟩]; simp
  have hgf : ∀ x ∈ unitCube (q + 1), g (f x) = x := fun x hx => by
    rw [hfe ⟨x, hx⟩, hge ⟨_, (e.toHomeomorph ⟨x, hx⟩).2⟩]; simp
  have hDc : IsCompact D := by
    have : f '' unitCube (q + 1) = D :=
      Subset.antisymm (image_subset_iff.2 hfI) fun y hy => ⟨g y, hgD hy, hfg y hy⟩
    exact this ▸ (isCompact_unitCube _).image_of_continuousOn hf.continuousOn
  have hgpa : IsPiecewiseAffineOn g D := hg.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional hDc
  -- the model sets
  set Zh := g '' (β '' Z)
  set Yh := g '' (Y ∩ D)
  have hZh : DimLE Zh j := GenPosFam.dimLE_image_of_isPiecewiseAffineOn hgpa (image_subset_iff.2 hβD) hβZd
  have hYh : DimLE Yh d := GenPosFam.dimLE_image_of_isPiecewiseAffineOn hgpa inter_subset_right (hY.mono inter_subset_left le_rfl)
  have hbad : DimLE (lineSet Zh Yh ∪ lineSet Zh Zh) ((q + 1 : ℕ) - 1) :=
    ((dimLE_lineSet hZh hYh).mono subset_rfl (by push_cast; omega)).union
      ((dimLE_lineSet hZh hZh).mono subset_rfl (by push_cast; omega))
  -- a generic apex in the open cube
  have hball : Metric.ball (cubeCentre (q + 1)) (1 / 2) ⊆ unitCube (q + 1) := fun x hx =>
    mem_unitCube_of_norm_sub_cubeCentre_le (by rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hx).le)
  obtain ⟨ch, hchI, hch⟩ : ∃ ch ∈ unitCube (q + 1), ch ∉ lineSet Zh Yh ∪ lineSet Zh Zh := by
    by_contra hcon
    push Not at hcon
    exact GenPosFam.not_dimLE_of_ball_subset (S := Metric.ball (cubeCentre (q + 1)) (1 / 2))
      (by norm_num) subset_rfl (hbad.mono (fun x hx => hcon x (hball hx)) le_rfl)
  -- the cone in the chart
  obtain ⟨Φ, hΦ, hΦeq⟩ := exists_coneExt hZ (hg.comp hβ hβD) hbZ hb ch
  have hΦI : MapsTo Φ (coneSet b Z) (unitCube (q + 1)) := by
    rintro _ ⟨y, hy, t, ht, rfl⟩
    rw [hΦeq y hy t ht]
    rw [show t • (g ∘ β) y + (1 - t) • ch = ch + t • ((g ∘ β) y - ch) by module]
    exact (convex_unitCube (q + 1)).add_smul_sub_mem hchI (hgD (hβD hy)) ht
  refine ⟨f ∘ Φ, hf.comp hΦ hΦI, ?_, fun y hy => ?_, fun x hx => hDS (hfI (hΦI hx)), ?_⟩
  · -- injectivity
    rintro _ ⟨y, hy, t, ht, rfl⟩ _ ⟨y', hy', t', ht', rfl⟩ hxx
    have h := congrArg g hxx
    simp only [Function.comp_apply] at h
    rw [hgf _ (hΦI ⟨y, hy, t, ht, rfl⟩), hgf _ (hΦI ⟨y', hy', t', ht', rfl⟩), hΦeq y hy t ht,
      hΦeq y' hy' t' ht'] at h
    by_cases htt : t = t'
    · subst htt
      by_cases ht0 : t = 0
      · subst ht0; simp
      · have h' : g (β y) = g (β y') := by
          have := congrArg (fun x => t⁻¹ • (x - (1 - t) • ch)) h
          simpa [smul_smul, inv_mul_cancel₀ ht0] using this
        have hgi : InjOn g D := fun u hu u' hu' huu => by rw [← hfg u hu, ← hfg u' hu', huu]
        rw [hβi hy hy' (hgi (hβD hy) (hβD hy') h')]
    · exfalso
      apply hch
      refine .inr ?_
      have hne : t - t' ≠ 0 := sub_ne_zero.2 htt
      have hc : ch = (1 - t / (t - t')) • g (β y') + (t / (t - t')) • g (β y) := by
        have : (t - t') • ch = t • g (β y) - t' • g (β y') := by
          simp only [Function.comp_apply] at h
          linear_combination (norm := module) -h
        have key : (t - t') • ch =
            (t - t') • ((1 - t / (t - t')) • g (β y') + (t / (t - t')) • g (β y)) := by
          rw [smul_add, smul_smul, smul_smul,
            show (t - t') * (1 - t / (t - t')) = -t' by field_simp; ring,
            show (t - t') * (t / (t - t')) = t by field_simp, this]
          module
        exact smul_right_injective (Fin (q + 1) → ℝ) hne key
      rw [hc]
      exact mem_lineSet (A := Zh) (B := Zh) ⟨β y', ⟨y', hy', rfl⟩, rfl⟩ ⟨β y, ⟨y, hy, rfl⟩, rfl⟩ _
  · -- extension of `β`
    have hx : y = (1 : ℝ) • y + (1 - 1 : ℝ) • b := by simp
    show f (Φ y) = β y
    rw [hx, hΦeq y hy 1 ⟨zero_le_one, le_rfl⟩]
    simp only [one_smul, sub_self, zero_smul, add_zero, Function.comp_apply]
    exact hfg _ (hβD hy)
  · -- the open cone misses `Y`
    rintro _ ⟨y, hy, t, ht, rfl⟩ hxZ hY'
    have ht1 : t < 1 := by
      refine lt_of_le_of_ne ht.2 fun h => hxZ ?_
      rw [h]; simpa using hy
    have hmem : g (f (Φ (t • y + (1 - t) • b))) ∈ Yh :=
      ⟨_, ⟨hY', hfI (hΦI ⟨y, hy, t, ht, rfl⟩)⟩, rfl⟩
    rw [hgf _ (hΦI ⟨y, hy, t, ht, rfl⟩), hΦeq y hy t ht] at hmem
    exact hch (.inl (mem_lineSet_of_cone (B := Zh) ⟨β y, ⟨y, hy, rfl⟩, rfl⟩ hmem ht1 rfl))

end TopComb.MW.PushOffK
