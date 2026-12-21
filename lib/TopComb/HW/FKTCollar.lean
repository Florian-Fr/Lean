module

public import TopComb.HW.FKTW12
public import TopComb.PLTop.ProjCollar
public import TopComb.PLTop.PLKit.Polygon
public import TopComb.PLTop.PolyBasic
public import TopComb.MW.LinearFrame.Approx
public import TopComb.MW.GenPos.PushOneSetup
public import TopComb.RegNbhd.Wedge

@[expose] public section

/-!
# Step B of Weber's theorem: the collar of `∂N` in which the faces are products (W4, step 1)

Weber's Lemma 5 ([We67, §6]) builds a ball `J`
outside Weber's neighbourhood `N` of the common face that meets `∂N` in a ball. The relative
sublevel balls of `PLTop/RelRegNbhd.lean` need a two-sided product collar of `∂N` in which the
images of the faces are products. Here `N = {Φ.gauge λ δ ≤ 1}` is the explicit neighbourhood of
`HW/FKTW12.lean`, and the collar is the projective one of `PLTop/ProjCollar.lean`.

* `IsGaugeAt.hom`, `IsGaugeAt.exists_pos_le`, `IsGaugeAt.isCompactPolyhedron_Icc`: a gauge is
  homogeneous, bounded below by a multiple of the distance to its centre, and its shells
  `{a ≤ G ≤ b}` (in particular `∂N = {G = 1}`) are compact polyhedra when `G` is PL.
* `TubeFrame.isPiecewiseAffineOn_gauge`, `TubeFrame.gauge_div`: Weber's gauge is PL, and
  rescaling it is rescaling `λ` and `δ`.
* `isCompactPolyhedron_image_of_isSubOf`: the image of a union of closed simplices of a finite
  complex under a map affine on the simplices is a compact polyhedron.
* `eventually_radial_shell` (the radial pieces): for small `δ`, the part of `f(X)` in the shell
  `{(1+θ)⁻¹ ≤ G ≤ (1-θ)⁻¹}` is the projective image of `(f(X) ∩ ∂N) × [-1,1]`.
* `eventually_weberCollar`: for small `δ`, `∂N` has a two-sided product collar in any compact
  polyhedron containing the shell, with outer side `{G ≥ 1}`, in which the images `f(Xᵢ)` of
  finitely many unions of simplices are products.
-/

noncomputable section

open Set Finset Metric Filter Topology Geometry

namespace TopComb.HW

variable {d : ℕ}

/-! ### Gauges -/

namespace IsGaugeAt

variable {c : Fin d → ℝ} {G : (Fin d → ℝ) → ℝ}

theorem lineMap_eq (p q : Fin d → ℝ) (r : ℝ) : AffineMap.lineMap p q r = p + r • (q - p) := by
  rw [AffineMap.lineMap_apply_module', add_comm]

/-- A gauge is homogeneous along the rays from its centre. -/
theorem hom (hG : IsGaugeAt c G) (y : Fin d → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    G (c + t • (y - c)) = t * G y := by
  rw [← lineMap_eq]; exact hG.lineMap y t ht

theorem apply_centre (hG : IsGaugeAt c G) : G c = 0 := by
  simpa using hG.hom c 0 le_rfl

theorem pos_of_ne (hG : IsGaugeAt c G) {y : Fin d → ℝ} (hy : y ≠ c) : 0 < G y :=
  lt_of_le_of_ne (hG.nonneg y) fun h => hy (hG.eq_of_eq_zero y h.symm)

/-- A gauge is bounded below by a positive multiple of the distance to its centre. -/
theorem exists_pos_le (hG : IsGaugeAt c G) : ∃ k > 0, ∀ y, k * ‖y - c‖ ≤ G y := by
  have hsph : ∀ y, y ≠ c → c + ‖y - c‖⁻¹ • (y - c) ∈ sphere c 1 ∧
      y = c + ‖y - c‖ • ((c + ‖y - c‖⁻¹ • (y - c)) - c) := by
    intro y hy
    have hpos : 0 < ‖y - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
    refine ⟨?_, ?_⟩
    · rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hpos.ne']
    · rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul,
        add_sub_cancel]
  rcases (sphere c 1).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun y => ?_⟩
    rcases eq_or_ne y c with rfl | hy
    · simpa using hG.nonneg y
    · have := (hsph y hy).1
      rw [he] at this
      exact this.elim
  · obtain ⟨u, hu, hmin⟩ := (isCompact_sphere c 1).exists_isMinOn hne hG.continuous.continuousOn
    have hu0 : 0 < G u := hG.pos_of_ne fun h => by
      rw [h, mem_sphere_iff_norm, sub_self, norm_zero] at hu
      exact zero_ne_one hu
    refine ⟨G u, hu0, fun y => ?_⟩
    rcases eq_or_ne y c with rfl | hy
    · simpa using hG.nonneg y
    · have hpos : 0 < ‖y - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
      obtain ⟨hw, hyw⟩ := hsph y hy
      have h1 : G u ≤ G (c + ‖y - c‖⁻¹ • (y - c)) := hmin hw
      have h3 := hG.hom (c + ‖y - c‖⁻¹ • (y - c)) ‖y - c‖ hpos.le
      rw [← hyw] at h3
      rw [h3, mul_comm]
      exact mul_le_mul_of_nonneg_left h1 hpos.le

/-- The shells `{a ≤ G ≤ b}` of a PL gauge are compact polyhedra. -/
theorem isCompactPolyhedron_Icc (hG : IsGaugeAt c G)
    (hpl : TauCeti.IsPiecewiseAffineOn G univ) (a b : ℝ) :
    IsCompactPolyhedron {y | a ≤ G y ∧ G y ≤ b} := by
  obtain ⟨k, hk, hle⟩ := hG.exists_pos_le
  set R := ‖c‖ + |b| / k
  have hQ : IsCompactPolyhedron (closedBall (0 : Fin d → ℝ) R) :=
    MW.PushOne.isCompactPolyhedron_closedBall (by positivity)
  have heq : {y | a ≤ G y ∧ G y ≤ b} = closedBall (0 : Fin d → ℝ) R ∩ G ⁻¹' Icc a b := by
    ext y
    refine ⟨fun hy => ⟨?_, hy⟩, fun hy => hy.2⟩
    rw [mem_closedBall_zero_iff]
    have h1 : ‖y - c‖ ≤ |b| / k := by
      rw [le_div_iff₀ hk, mul_comm]
      exact (hle y).trans (hy.2.trans (le_abs_self b))
    calc ‖y‖ = ‖c + (y - c)‖ := by rw [add_sub_cancel]
      _ ≤ ‖c‖ + ‖y - c‖ := norm_add_le _ _
      _ ≤ R := by simp only [R]; linarith
  rw [heq]
  exact hQ.inter_preimage (hpl.mono (subset_univ _)).isPLOn (UKCollar.isCompactPolyhedron_Icc a b)

/-- The level sets of a PL gauge are compact polyhedra. -/
theorem isCompactPolyhedron_level (hG : IsGaugeAt c G)
    (hpl : TauCeti.IsPiecewiseAffineOn G univ) (t : ℝ) : IsCompactPolyhedron {y | G y = t} := by
  have := hG.isCompactPolyhedron_Icc hpl t t
  convert this using 1
  ext y
  exact ⟨fun h => ⟨h.ge, h.le⟩, fun h => le_antisymm h.2 h.1⟩

end IsGaugeAt

/-! ### Weber's gauge -/

namespace TubeFrame

variable {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → Fin d → ℝ} {m : ℕ} (Φ : TubeFrame a m)

theorem isPiecewiseAffineOn_gaugeP (lam : ℝ) (S : Set (Fin d → ℝ)) :
    TauCeti.IsPiecewiseAffineOn (Φ.gaugeP lam) S := by
  have hterm : ∀ i ∈ (Finset.univ : Finset ι), TauCeti.IsPiecewiseAffineOn
      (fun y => 1 - (Fintype.card ι : ℝ) * Φ.μ i y) S := fun i _ =>
    (isPiecewiseAffineOn_affineMap
      (AffineMap.const ℝ (Fin d → ℝ) (1 : ℝ) - (Fintype.card ι : ℝ) • Φ.μ i) S).congr
      fun y _ => by simp
  exact RegNbhd.isPiecewiseAffineOn_div_const
    (MW.LinearFrame.isPiecewiseAffineOn_finset_sup' _ Finset.univ_nonempty _ hterm) lam

/-- **Weber's gauge is PL.** -/
theorem isPiecewiseAffineOn_gauge (lam δ : ℝ) (S : Set (Fin d → ℝ)) :
    TauCeti.IsPiecewiseAffineOn (Φ.gauge lam δ) S := by
  have hn : TauCeti.IsPiecewiseAffineOn (fun y => ‖Φ.ω y‖) S :=
    (isPL_norm m).comp (isPiecewiseAffineOn_affineMap Φ.ω S) (mapsTo_univ _ _)
  exact (Φ.isPiecewiseAffineOn_gaugeP lam S).vadd (RegNbhd.isPiecewiseAffineOn_div_const hn δ)

/-- Rescaling Weber's gauge is rescaling `λ` and `δ`. -/
theorem gauge_div (lam δ b : ℝ) (y : Fin d → ℝ) :
    Φ.gauge lam δ y / b = Φ.gauge (lam * b) (δ * b) y := by
  simp only [gauge, gaugeP]
  rw [add_div, div_div, div_div]

end TubeFrame

/-! ### Images of unions of simplices -/

section Image

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The image of a union of closed simplices of a finite complex under a map affine on its
simplices is a compact polyhedron. -/
theorem isCompactPolyhedron_image_of_isSubOf {L : SimplicialComplex ℝ E} (hL : L.faces.Finite)
    {f : E → Fin d → ℝ} (hf : AffOn L f) {X : Set E} (hX : PLGen.IsSubOf L X)
    (hXL : X ⊆ L.space) : IsCompactPolyhedron (f '' X) := by
  classical
  set S := {s | s ∈ L.faces ∧ convexHull ℝ (s : Set E) ⊆ X}
  have heq : f '' X = ⋃ s ∈ S, f '' convexHull ℝ (s : Set E) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨s, ⟨hs, hxs⟩, -⟩ := SimplicialComplex.existsUnique_mem_intrinsicInterior (hXL hx)
      exact mem_iUnion₂.2 ⟨s, ⟨hs, hX s hs ⟨x, hxs, hx⟩⟩, x, intrinsicInterior_subset hxs, rfl⟩
    · intro hz
      obtain ⟨s, hs, x, hx, rfl⟩ := mem_iUnion₂.1 hz
      exact ⟨x, hs.2 hx, rfl⟩
  have hfin : S.Finite := hL.subset fun s hs => hs.1
  have := hfin.to_subtype
  rw [heq, biUnion_eq_iUnion]
  refine IsCompactPolyhedron.iUnion fun s => ?_
  obtain ⟨A, hA⟩ := hf s.1 s.2.1
  rw [hA.image_eq, AffineMap.image_convexHull, ← Finset.coe_image]
  exact isCompactPolyhedron_convexHull_finset _

end Image

/-! ### The radial pieces and the collar -/

section Collar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {L : SimplicialComplex ℝ E} {f : E → Fin d → ℝ} {γ : Finset E} {m : ℕ}

/-- **The radial pieces.** In the situation of `exists_tube_nbhd`, let `0 < θ`, `0 < λ` and
`λ < 1 - θ`. For all small `δ`, with `G = Φ.gauge λ δ` and `c = f b` (`b` the barycentre of `γ`),
the part of `f(X)` in the shell `{(1+θ)⁻¹ ≤ G ≤ (1-θ)⁻¹}` is the image of
`(f(X) ∩ {G = 1}) × [-1,1]` under the projective map `(y, t) ↦ c + (1 - θ t)⁻¹ (y - c)`. -/
theorem eventually_radial_shell [FiniteDimensional ℝ E] (hL : L.faces.Finite) (hf : AffOn L f)
    {X : Set E} (hX : PLGen.IsSubOf L X) (hXL : X ⊆ L.space) (hXc : IsClosed X)
    (hγ : γ ∈ L.faces) (Φ : TubeFrame (fun e : γ => f e.1) m) [Nonempty γ]
    (hinj : ∀ x ∈ X, ∀ y ∈ convexHull ℝ (γ : Set E), f x = f y → x = y) {lam θ : ℝ}
    (hlam0 : 0 < lam) (hθ0 : 0 < θ) (hlamθ : lam < 1 - θ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      f '' X ∩ {z | (1 + θ)⁻¹ ≤ Φ.gauge lam δ z ∧ Φ.gauge lam δ z ≤ (1 - θ)⁻¹} =
        ProjCollar.projR (f (bary γ)) θ ''
          ((f '' X ∩ {z | Φ.gauge lam δ z = 1}) ×ˢ Icc (-1 : ℝ) 1) := by
  set b := (1 - θ)⁻¹ with hb_def
  have h1θ : 0 < 1 - θ := by linarith
  have hb : 0 < b := inv_pos.2 h1θ
  have hlamb : lam * b < 1 := by
    rw [hb_def, ← div_eq_mul_inv, div_lt_one h1θ]; exact hlamθ
  obtain ⟨δ₀, hδ₀, H⟩ := exists_tube_nbhd hL hf hX hXL hXc hγ Φ hinj (mul_pos hlam0 hb) hlamb
  filter_upwards [Ioc_mem_nhdsGT (div_pos hδ₀ hb)] with δ ⟨hδ, hδle⟩
  have hδb : δ * b ≤ δ₀ := (le_div_iff₀ hb).1 hδle
  obtain ⟨-, Hc⟩ := H (δ * b) (mul_pos hδ hb) hδb
  set G := Φ.gauge lam δ with hG_def
  set c := f (bary γ) with hc_def
  have hGG : ∀ z, Φ.gauge (lam * b) (δ * b) z = G z / b := fun z => (Φ.gauge_div _ _ _ z).symm
  have hGat : IsGaugeAt c G := by rw [hc_def, f_bary hf hγ]; exact Φ.isGaugeAt hlam0 hδ
  have hbne := (bary_mem (L.nonempty_of_mem_faces hγ))
  -- every point of `X` with `G ∘ f ≤ b`, other than the barycentre, lies on a radial segment
  -- from the barycentre to a point mapped to `{G = b}`
  have hray : ∀ x ∈ X, G (f x) ≤ b → x ≠ bary γ → ∃ y ∈ X, G (f y) = b ∧
      (∃ t ∈ Ioc (0 : ℝ) 1, x = AffineMap.lineMap (bary γ) y t) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, AffineMap.lineMap (bary γ) y u ∈ X ∧
        f (AffineMap.lineMap (bary γ) y u) = c + u • (f y - c) := by
    intro x hx hxG hxb
    obtain ⟨s, hs, hγs, -, hsX, -, hbd⟩ := Hc x hx (by rw [hGG, div_le_one hb]; exact hxG)
    obtain ⟨y, hys, hyG, t, ht, hxt⟩ := hbd hxb
    have hyG' : G (f y) = b := by
      rw [hGG, div_eq_one_iff_eq hb.ne'] at hyG; exact hyG
    obtain ⟨-, -, -, -, -, hrad, -⟩ := Hc y (hsX hys) (by rw [hyG])
    have hbs : bary γ ∈ convexHull ℝ (s : Set E) :=
      convexHull_mono (Finset.coe_subset.2 hγs) hbne
    refine ⟨y, hsX hys, hyG', ⟨t, ht, hxt⟩, fun u hu => ⟨hsX ((convex_convexHull ℝ _).lineMap_mem
      hbs hys hu), ?_⟩⟩
    rw [hrad u hu, IsGaugeAt.lineMap_eq]
  have hc0 : G c = 0 := hGat.apply_centre
  ext z
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hz1, hz2⟩
    have hpos : 0 < G (f x) := lt_of_lt_of_le (inv_pos.2 (by linarith)) hz1
    have hxb : x ≠ bary γ := by rintro rfl; rw [← hc_def, hc0] at hpos; exact lt_irrefl _ hpos
    obtain ⟨y, hyX, hyG, ⟨t, ht, rfl⟩, hseg⟩ := hray x hx hz2 hxb
    obtain ⟨-, hfx⟩ := hseg t ⟨ht.1.le, ht.2⟩
    have hGx : G (f (AffineMap.lineMap (bary γ) y t)) = t * b := by
      rw [hfx, hGat.hom _ _ ht.1.le, hyG]
    obtain ⟨hx'X, hfx'⟩ := hseg b⁻¹ ⟨(inv_pos.2 hb).le, inv_le_one_of_one_le₀ (by
      rw [hb_def]; exact one_le_inv₀ h1θ |>.2 (by linarith))⟩
    rw [hGx] at hz1 hz2
    have htb : 0 < t * b := mul_pos ht.1 hb
    set s := (1 - (t * b)⁻¹) / θ with hs_def
    have hden : 1 - θ * s = (t * b)⁻¹ := by
      rw [hs_def, mul_div_cancel₀ _ hθ0.ne']; ring
    refine ⟨(f (AffineMap.lineMap (bary γ) y b⁻¹), s), ⟨⟨⟨_, hx'X, rfl⟩, ?_⟩, ?_, ?_⟩, ?_⟩
    · change G _ = 1
      rw [hfx', hGat.hom _ _ (inv_pos.2 hb).le, hyG, inv_mul_cancel₀ hb.ne']
    · rw [hs_def, le_div_iff₀ hθ0]
      have : (t * b)⁻¹ ≤ 1 + θ := by
        rw [inv_le_comm₀ htb (by linarith)]; exact hz1
      linarith
    · rw [hs_def, div_le_iff₀ hθ0]
      have : 1 - θ ≤ (t * b)⁻¹ := by
        rw [le_inv_comm₀ h1θ htb]; exact hz2
      linarith
    · rw [ProjCollar.projR_eq_smul, hden, inv_inv, hfx', hfx, add_sub_cancel_left, smul_smul,
        mul_assoc, mul_inv_cancel₀ hb.ne', mul_one]
  · rintro ⟨⟨v, s⟩, ⟨⟨⟨x', hx', rfl⟩, hG1⟩, hs⟩, rfl⟩
    change G _ = 1 at hG1
    have hx'b : x' ≠ bary γ := by
      rintro rfl; rw [← hc_def, hc0] at hG1; exact zero_ne_one hG1
    have hb1 : 1 ≤ b := by rw [hb_def]; exact one_le_inv₀ h1θ |>.2 (by linarith)
    obtain ⟨y, hyX, hyG, ⟨t, ht, rfl⟩, hseg⟩ := hray x' hx' (by rw [hG1]; exact hb1) hx'b
    obtain ⟨-, hfx'⟩ := hseg t ⟨ht.1.le, ht.2⟩
    have htb : t * b = 1 := by rw [← hG1, hfx', hGat.hom _ _ ht.1.le, hyG]
    have hT : 0 < 1 - θ * s := by nlinarith [hs.1, hs.2]
    set T := (1 - θ * s)⁻¹ with hT_def
    have hTpos : 0 < T := inv_pos.2 hT
    have hTb : T ≤ b := by
      rw [hT_def, hb_def]; exact inv_anti₀ h1θ (by nlinarith [hs.1, hs.2])
    have hGz : G (ProjCollar.projR c θ (f (AffineMap.lineMap (bary γ) y t), s)) = T :=
      ProjCollar.gauge_projR (fun y t ht => hGat.hom y t ht) hG1 hT
    have hu : T * t ∈ Icc (0 : ℝ) 1 := by
      refine ⟨(mul_pos hTpos ht.1).le, ?_⟩
      calc T * t ≤ b * t := mul_le_mul_of_nonneg_right hTb ht.1.le
        _ = 1 := by rw [mul_comm]; exact htb
    obtain ⟨hwX, hfw⟩ := hseg (T * t) hu
    refine ⟨⟨_, hwX, ?_⟩, ?_, ?_⟩
    · rw [hfw, ProjCollar.projR_eq_smul, hfx', add_sub_cancel_left, smul_smul]
    · rw [hGz, hT_def]
      exact inv_anti₀ hT (by nlinarith [hs.1, hs.2])
    · rw [hGz]; exact hTb

/-- **The collar of `∂N` in which the faces are products.** In the situation of
`exists_tube_nbhd`, for finitely many closed unions `Xᵢ` of simplices, `0 < θ < 1` and
`λ < 1 - θ`: for all small `δ`, with `G = Φ.gauge λ δ` and any compact polyhedron `Q` containing
the shell `{(1+θ)⁻¹ ≤ G ≤ (1-θ)⁻¹}`, the sphere `∂N = {G = 1}` has a two-sided product collar
`(κ, ρ, g)` in `Q` with outer side `{g ≥ 0} = {G ≥ 1}` and top `{g = 1} = {G = (1-θ)⁻¹}`, in
which each `f(Xᵢ)` is a product: `κ ((f(Xᵢ) ∩ ∂N) × [-1,1]) = f(Xᵢ) ∩ shell`, and which agrees
as a map of sets with the projective collar on `Zⱼ × [-1,1]` for given compact polyhedra
`Zⱼ ⊆ ∂N`. -/
theorem eventually_weberCollar [FiniteDimensional ℝ E] (hL : L.faces.Finite) (hf : AffOn L f)
    {ι : Type*} [Finite ι] {X : ι → Set E} (hX : ∀ i, PLGen.IsSubOf L (X i))
    (hXL : ∀ i, X i ⊆ L.space) (hXc : ∀ i, IsClosed (X i)) (hγ : γ ∈ L.faces)
    (Φ : TubeFrame (fun e : γ => f e.1) m) [Nonempty γ]
    (hinj : ∀ i, ∀ x ∈ X i, ∀ y ∈ convexHull ℝ (γ : Set E), f x = f y → x = y) {lam θ : ℝ}
    (hlam0 : 0 < lam) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hlamθ : lam < 1 - θ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ Q : Set (Fin d → ℝ), IsCompactPolyhedron Q →
      {z | (1 + θ)⁻¹ ≤ Φ.gauge lam δ z ∧ Φ.gauge lam δ z ≤ (1 - θ)⁻¹} ⊆ Q →
      ∀ {κ' : Type} [Finite κ'] (Z : κ' → Set (Fin d → ℝ)), (∀ j, IsCompactPolyhedron (Z j)) →
      (∀ j, Z j ⊆ {z | Φ.gauge lam δ z = 1}) →
      ∃ (κ : (Fin d → ℝ) × ℝ → Fin d → ℝ) (ρ : (Fin d → ℝ) → (Fin d → ℝ) × ℝ)
        (g : (Fin d → ℝ) → ℝ),
        RelRegNbhd.IsTwoSidedCollar Q {z | Φ.gauge lam δ z = 1} κ ρ g ∧
        (∀ i, κ '' ((f '' X i ∩ {z | Φ.gauge lam δ z = 1}) ×ˢ Icc (-1 : ℝ) 1) =
          f '' X i ∩ {z | (1 + θ)⁻¹ ≤ Φ.gauge lam δ z ∧ Φ.gauge lam δ z ≤ (1 - θ)⁻¹}) ∧
        (∀ j, κ '' (Z j ×ˢ Icc (-1 : ℝ) 1) =
          ProjCollar.projR (f (bary γ)) θ '' (Z j ×ˢ Icc (-1 : ℝ) 1)) ∧
        (∀ x ∈ Q, (0 ≤ g x ↔ 1 ≤ Φ.gauge lam δ x)) ∧
        ∀ x ∈ Q, (1 ≤ g x ↔ (1 - θ)⁻¹ ≤ Φ.gauge lam δ x) ∧
          (g x ≤ 1 ↔ Φ.gauge lam δ x ≤ (1 - θ)⁻¹) := by
  have hrad := eventually_all.2 fun i => eventually_radial_shell hL hf (hX i) (hXL i) (hXc i) hγ
    Φ (hinj i) hlam0 hθ0 hlamθ
  filter_upwards [hrad, self_mem_nhdsWithin] with δ hδ hδ0 Q hQ hshell κ' _ Z hZ hZS
  have hGat : IsGaugeAt (f (bary γ)) (Φ.gauge lam δ) := by
    rw [f_bary hf hγ]; exact Φ.isGaugeAt hlam0 hδ0
  have hpl := Φ.isPiecewiseAffineOn_gauge lam δ univ
  have hS : IsCompactPolyhedron {z | Φ.gauge lam δ z = 1} := hGat.isCompactPolyhedron_level hpl 1
  obtain ⟨κ, ρ, g, hc, hκ, hg, hg1⟩ := ProjCollar.exists_gaugeCollar (c := f (bary γ)) hQ
    (hpl.mono (subset_univ Q)) (fun y t ht => hGat.hom y t ht) hS hθ0 hθ1 hshell
    (Y := Sum.elim (fun i => (f '' X i ∩ {z | Φ.gauge lam δ z = 1}) ×ˢ Icc (-1 : ℝ) 1)
      fun j => Z j ×ˢ Icc (-1 : ℝ) 1)
    (fun i => match i with
      | .inl i => UKCollar.isCompactPolyhedron_prod
          ((isCompactPolyhedron_image_of_isSubOf hL hf (hX i) (hXL i)).inter hS)
          (UKCollar.isCompactPolyhedron_Icc _ _)
      | .inr j => UKCollar.isCompactPolyhedron_prod (hZ j) (UKCollar.isCompactPolyhedron_Icc _ _))
    (fun i => match i with
      | .inl _ => fun p hp => ⟨hp.1.2, hp.2⟩
      | .inr j => fun p hp => ⟨hZS j hp.1, hp.2⟩)
  exact ⟨κ, ρ, g, hc, fun i => (hκ (.inl i)).trans (hδ i).symm, fun j => hκ (.inr j),
    hg, hg1⟩

end Collar

end TopComb.HW
