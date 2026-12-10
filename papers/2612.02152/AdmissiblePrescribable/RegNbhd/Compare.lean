module

public import AdmissiblePrescribable.RegNbhd.Sublevel
public import AdmissiblePrescribable.RegNbhd.Triangulate
public import AdmissiblePrescribable.PLTop.PLVocab

@[expose] public section

/-!
# Comparing small sublevel sets (C3(b))

Let `P` be a compact convex polyhedron and `ψ₁, ψ₂ ≥ 0` PL on `P` with the same zero set. For all
small `ε > 0` there is a PL self-bijection of `P`, with PL inverse, carrying `{ψ₁ ≤ ε}` onto
`{ψ₂ ≤ ε}` and `{ψ₁ < ε}` onto `{ψ₂ < ε}` (`eventually_exists_sublevel_equiv`): triangulate `P` so
that both are affine on simplices, and take the derived map between their level points.

Consequently, if the small sublevel sets of `ψ₂` are PL balls in the interior of `P` (with interior
`{ψ₂ < ε}`), so are those of `ψ₁` (`SublevelBalls.of_zero_iff`).
-/

noncomputable section

open Set Finset Geometry Filter Topology

namespace AdmissiblePrescribable.RegNbhd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Eventually in `ε → 0⁺`, `ε` lies below the finitely many positive values `ψ i v`. -/
theorem eventually_lt_of_finite {ι : Type*} [Finite ι] (T : Finset E) (ψ : ι → E → ℝ)
    (hψ : ∀ i, ∀ v ∈ T, 0 ≤ ψ i v) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, ∀ v ∈ T, ψ i v ≠ 0 → ε < ψ i v := by
  refine eventually_all.2 fun i => (Finset.eventually_all T).2 fun v hv => ?_
  by_cases h : ψ i v = 0
  · exact Eventually.of_forall fun _ h' => absurd h h'
  · exact ((eventually_lt_nhds ((hψ i v hv).lt_of_ne' h)).filter_mono nhdsWithin_le_nhds).mono
      fun _ hε _ => hε

/-- **Comparison of small sublevel sets.** -/
theorem eventually_exists_sublevel_equiv [DecidableEq E] {P : Set E} (hPc : IsCompact P)
    (hP : TauCeti.IsConvexPolyhedron P) {ψ₁ ψ₂ : E → ℝ}
    (h₁ : TauCeti.IsPiecewiseAffineOn ψ₁ P) (h₂ : TauCeti.IsPiecewiseAffineOn ψ₂ P)
    (hn₁ : ∀ x ∈ P, 0 ≤ ψ₁ x) (hn₂ : ∀ x ∈ P, 0 ≤ ψ₂ x) (hZ : ∀ x ∈ P, ψ₁ x = 0 ↔ ψ₂ x = 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ Φ Ψ : E → E, TauCeti.IsPiecewiseAffineOn Φ P ∧
      TauCeti.IsPiecewiseAffineOn Ψ P ∧ MapsTo Φ P P ∧ MapsTo Ψ P P ∧ LeftInvOn Ψ Φ P ∧
      LeftInvOn Φ Ψ P ∧ ∀ x ∈ P, (ψ₁ x ≤ ε ↔ ψ₂ (Φ x) ≤ ε) ∧ (ψ₁ x < ε ↔ ψ₂ (Φ x) < ε) := by
  set ψ : Bool → E → ℝ := fun i => if i then ψ₁ else ψ₂
  obtain ⟨K, hKf, hKP, hKA⟩ := exists_triangulation hPc hP ψ fun i => by
    cases i
    exacts [h₂, h₁]
  set Fs := hKf.toFinset
  have hFs : ∀ s ∈ Fs, s ∈ K.faces := fun s hs => hKf.mem_toFinset.1 hs
  have hFs' : ∀ s ∈ K.faces, s ∈ Fs := fun s hs => hKf.mem_toFinset.2 hs
  have hvP : ∀ s ∈ K.faces, ∀ v ∈ s, v ∈ P := fun s hs v hv =>
    hKP ▸ K.convexHull_subset_space hs (subset_convexHull ℝ _ hv)
  set T : Finset E := Fs.biUnion id
  have hT : ∀ s ∈ K.faces, ∀ v ∈ s, v ∈ T := fun s hs v hv =>
    Finset.mem_biUnion.2 ⟨s, hFs' s hs, hv⟩
  have hTP : ∀ v ∈ T, v ∈ P := fun v hv => by
    obtain ⟨s, hs, hvs⟩ := Finset.mem_biUnion.1 hv
    exact hvP s (hFs s hs) v hvs
  filter_upwards [self_mem_nhdsWithin, eventually_lt_of_finite T ψ fun i v hv => by
    cases i
    exacts [hn₂ v (hTP v hv), hn₁ v (hTP v hv)]] with ε (hε : 0 < ε) hthr
  have hA₁ : ∀ s ∈ K.faces, ∃ A : E →ᴬ[ℝ] ℝ, EqOn ψ₁ A (convexHull ℝ (s : Set E)) :=
    fun s hs => hKA s hs true
  have hA₂ : ∀ s ∈ K.faces, ∃ A : E →ᴬ[ℝ] ℝ, EqOn ψ₂ A (convexHull ℝ (s : Set E)) :=
    fun s hs => hKA s hs false
  have ht₁ : ∀ s ∈ K.faces, ∀ v ∈ s, ψ₁ v ≠ 0 → ε < ψ₁ v := fun s hs v hv =>
    hthr true v (hT s hs v hv)
  have ht₂ : ∀ s ∈ K.faces, ∀ v ∈ s, ψ₂ v ≠ 0 → ε < ψ₂ v := fun s hs v hv =>
    hthr false v (hT s hs v hv)
  have hb₁ := levelPt_mem_intrinsicInterior hA₁ hε ht₁
  have hb₂ := levelPt_mem_intrinsicInterior hA₂ hε ht₂
  refine ⟨derivedMap Fs (levelPt ψ₁ ε) (levelPt ψ₂ ε),
    derivedMap Fs (levelPt ψ₂ ε) (levelPt ψ₁ ε), hKP ▸ isPiecewiseAffineOn_derivedMap hFs hFs' hb₁,
    hKP ▸ isPiecewiseAffineOn_derivedMap hFs hFs' hb₂,
    fun x hx => hKP ▸ derivedMap_mem_space hFs hFs' hb₁ hb₂ (hKP ▸ hx),
    fun x hx => hKP ▸ derivedMap_mem_space hFs hFs' hb₂ hb₁ (hKP ▸ hx),
    fun x hx => derivedMap_derivedMap hFs hFs' hb₁ hb₂ (hKP ▸ hx),
    fun x hx => derivedMap_derivedMap hFs hFs' hb₂ hb₁ (hKP ▸ hx), fun x hx => ?_⟩
  have hx' : x ∈ K.space := hKP ▸ hx
  have hr₁ := isRep_repOf hFs' hb₁ hx'
  have hr₂ := isRep_derivedMap (b' := levelPt ψ₂ ε) hFs' hb₁ hx'
  -- the combinatorial conditions agree, since `ψ₁`, `ψ₂` vanish at the same vertices
  have hsame : ∀ t, repOf Fs (levelPt ψ₁ ε) x t ≠ 0 → ∀ v ∈ t, (ψ₁ v = 0 ↔ ψ₂ v = 0) :=
    fun t ht v hv => hZ v (hvP t (hFs t (hr₁.supp t ht)) v hv)
  rw [le_iff_of_isRep hFs hA₁ hε ht₁ hr₁, le_iff_of_isRep hFs hA₂ hε ht₂ hr₂,
    lt_iff_of_isRep hFs hA₁ hε ht₁ hr₁, lt_iff_of_isRep hFs hA₂ hε ht₂ hr₂]
  constructor
  · constructor
    · intro h t ht
      obtain ⟨v, hv, hv0⟩ := h t ht
      exact ⟨v, hv, (hsame t ht v hv).1 hv0⟩
    · intro h t ht
      obtain ⟨v, hv, hv0⟩ := h t ht
      exact ⟨v, hv, (hsame t ht v hv).2 hv0⟩
  · constructor
    · rintro ⟨h, t, ht, hz⟩
      exact ⟨fun t' ht' => by
        obtain ⟨v, hv, hv0⟩ := h t' ht'
        exact ⟨v, hv, (hsame t' ht' v hv).1 hv0⟩, t, ht, fun v hv => (hsame t ht v hv).1 (hz v hv)⟩
    · rintro ⟨h, t, ht, hz⟩
      exact ⟨fun t' ht' => by
        obtain ⟨v, hv, hv0⟩ := h t' ht'
        exact ⟨v, hv, (hsame t' ht' v hv).2 hv0⟩, t, ht, fun v hv => (hsame t ht v hv).2 (hz v hv)⟩

/-- Eventually, points on the level `ψ = ε` are limits of points with `ψ > ε`. -/
theorem eventually_mem_closure_gt {P : Set E} (hPc : IsCompact P)
    (hP : TauCeti.IsConvexPolyhedron P) {ψ : E → ℝ} (hψ : TauCeti.IsPiecewiseAffineOn ψ P)
    (hn : ∀ x ∈ P, 0 ≤ ψ x) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ P, ψ x = ε → x ∈ closure {y | y ∈ P ∧ ε < ψ y} := by
  classical
  obtain ⟨K, hKf, hKP, hKA⟩ := exists_triangulation hPc hP (fun _ : Unit => ψ) fun _ => hψ
  set T : Finset E := hKf.toFinset.biUnion id
  have hvP : ∀ s ∈ K.faces, ∀ v ∈ s, v ∈ P := fun s hs v hv =>
    hKP ▸ K.convexHull_subset_space hs (subset_convexHull ℝ _ hv)
  have hT : ∀ s ∈ K.faces, ∀ v ∈ s, v ∈ T := fun s hs v hv =>
    Finset.mem_biUnion.2 ⟨s, hKf.mem_toFinset.2 hs, hv⟩
  have hTP : ∀ v ∈ T, v ∈ P := fun v hv => by
    obtain ⟨s, hs, hvs⟩ := Finset.mem_biUnion.1 hv
    exact hvP s (hKf.mem_toFinset.1 hs) v hvs
  filter_upwards [self_mem_nhdsWithin, eventually_lt_of_finite T (fun _ : Unit => ψ)
    fun _ v hv => hn v (hTP v hv)] with ε (hε : 0 < ε) hthr x hx hxε
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 (hKP ▸ hx : x ∈ K.space)
  obtain ⟨A, hA⟩ := hKA s hs ()
  -- some vertex of the carrier has value `> ε`
  obtain ⟨v, hv, hvε⟩ : ∃ v ∈ s, ε < ψ v := by
    by_contra hno
    push Not at hno
    have hconv : Convex ℝ {y | A y < ε} := (convex_Iio ε).affine_preimage A.toAffineMap
    have hsub : (s : Set E) ⊆ {y | A y < ε} := fun v hv => by
      simp only [mem_ofPred_eq]
      rw [← hA (subset_convexHull ℝ _ hv)]
      have h1 := hno v hv
      rcases h1.lt_or_eq with h1 | h1
      · exact h1
      · have := hthr () v (hT s hs v hv) (by rw [h1]; exact hε.ne')
        linarith
    have := convexHull_min hsub hconv hxs
    simp only [mem_ofPred_eq] at this
    rw [← hA hxs, hxε] at this
    exact lt_irrefl _ this
  have hvs : v ∈ convexHull ℝ (s : Set E) := subset_convexHull ℝ _ hv
  have hseg : ∀ t ∈ Ioc (0 : ℝ) 1, AffineMap.lineMap x v t ∈ {y | y ∈ P ∧ ε < ψ y} := by
    intro t ht
    have hmem := (convex_convexHull ℝ (s : Set E)).lineMap_mem hxs hvs ⟨ht.1.le, ht.2⟩
    refine ⟨hKP ▸ K.convexHull_subset_space hs hmem, ?_⟩
    rw [hA hmem, ContinuousAffineMap.apply_lineMap, ← hA hxs, ← hA hvs, hxε,
      AffineMap.lineMap_apply_ring']
    nlinarith [ht.1]
  have hlim : Tendsto (fun t : ℝ => AffineMap.lineMap x v t) (𝓝[>] 0) (𝓝 x) := by
    have := ((AffineMap.lineMap_continuous (p := x) (q := v) (R := ℝ)).tendsto 0)
    simpa using this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with t ht
  exact hseg t ⟨ht.1, ht.2.le⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Eventually the sublevel set `{ψ ≤ ε}` lies in the interior of `P`, if the zero set does. -/
theorem eventually_sublevel_subset_interior {P : Set E} (hPc : IsCompact P) {ψ : E → ℝ}
    (hψ : ContinuousOn ψ P) (hZ : ∀ x ∈ P, ψ x ≤ 0 → x ∈ interior P) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), {x | x ∈ P ∧ ψ x ≤ ε} ⊆ interior P := by
  set B := P \ interior P
  rcases B.eq_empty_or_nonempty with hB | hB
  · exact Eventually.of_forall fun ε x hx => by
      by_contra h
      have : x ∈ B := ⟨hx.1, h⟩
      rw [hB] at this
      exact this
  obtain ⟨x0, hx0, hmin⟩ := (hPc.diff isOpen_interior).exists_isMinOn hB (hψ.mono sdiff_subset)
  have hpos : 0 < ψ x0 := by
    by_contra h
    exact hx0.2 (hZ x0 hx0.1 (not_lt.1 h))
  filter_upwards [(eventually_lt_nhds hpos).filter_mono nhdsWithin_le_nhds] with ε hε x hx
  by_contra h
  have := hmin ⟨hx.1, h⟩
  simp only [mem_ofPred_eq] at this
  linarith [hx.2]

/-- Eventually the interior of `{ψ ≤ ε}` is `{ψ < ε}`, inside the interior of `P`. -/
theorem eventually_interior_sublevel {P : Set E} (hPc : IsCompact P)
    (hP : TauCeti.IsConvexPolyhedron P) {ψ : E → ℝ} (hψ : TauCeti.IsPiecewiseAffineOn ψ P)
    (hn : ∀ x ∈ P, 0 ≤ ψ x) (hZ : ∀ x ∈ P, ψ x = 0 → x ∈ interior P) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), {x | x ∈ P ∧ ψ x ≤ ε} ⊆ interior P ∧
      interior {x | x ∈ P ∧ ψ x ≤ ε} = {x | x ∈ P ∧ ψ x < ε} := by
  have hc := hψ.continuousOn
  filter_upwards [eventually_sublevel_subset_interior hPc hc fun x hx h =>
    hZ x hx (le_antisymm h (hn x hx)), eventually_mem_closure_gt hPc hP hψ hn] with ε hsub hcl
  refine ⟨hsub, Subset.antisymm (fun x hx => ?_) fun x hx => ?_⟩
  · have hxN := interior_subset hx
    refine ⟨hxN.1, (hxN.2).lt_of_ne fun heq => ?_⟩
    obtain ⟨y, hyU, hy⟩ := mem_closure_iff.1 (hcl x hxN.1 heq) _ isOpen_interior hx
    exact absurd (interior_subset hyU).2 (not_le.2 hy.2)
  · have hxI : x ∈ interior P := hsub ⟨hx.1, hx.2.le⟩
    have hopen : IsOpen (interior P ∩ ψ ⁻¹' Iio ε) :=
      (hc.mono interior_subset).isOpen_inter_preimage isOpen_interior isOpen_Iio
    have hsubN : interior P ∩ ψ ⁻¹' Iio ε ⊆ {x | x ∈ P ∧ ψ x ≤ ε} := fun y hy =>
      ⟨interior_subset hy.1, (mem_Iio.1 hy.2).le⟩
    refine interior_maximal hsubN hopen
      ⟨hxI, hx.2⟩

/-- The small sublevel sets `{x ∈ P | ψ x ≤ ε}` are PL balls in the interior of `P`, with interior
`{x ∈ P | ψ x < ε}`. -/
def SublevelBalls {m : ℕ} (P : Set (Fin m → ℝ)) (ψ : (Fin m → ℝ) → ℝ) : Prop :=
  ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsPLBall m {x | x ∈ P ∧ ψ x ≤ ε} ∧
    {x | x ∈ P ∧ ψ x ≤ ε} ⊆ interior P ∧
    interior {x | x ∈ P ∧ ψ x ≤ ε} = {x | x ∈ P ∧ ψ x < ε}

/-- **Transfer of sublevel balls** between two functions with the same zero set. -/
theorem SublevelBalls.of_zero_iff {m : ℕ} {P : Set (Fin m → ℝ)} (hPc : IsCompact P)
    (hP : TauCeti.IsConvexPolyhedron P) {ψ₁ ψ₂ : (Fin m → ℝ) → ℝ}
    (h₁ : TauCeti.IsPiecewiseAffineOn ψ₁ P) (h₂ : TauCeti.IsPiecewiseAffineOn ψ₂ P)
    (hn₁ : ∀ x ∈ P, 0 ≤ ψ₁ x) (hn₂ : ∀ x ∈ P, 0 ≤ ψ₂ x) (hZ : ∀ x ∈ P, ψ₁ x = 0 ↔ ψ₂ x = 0)
    (hZi : ∀ x ∈ P, ψ₁ x = 0 → x ∈ interior P) (hB : SublevelBalls P ψ₂) :
    SublevelBalls P ψ₁ := by
  classical
  filter_upwards [hB, eventually_exists_sublevel_equiv hPc hP h₁ h₂ hn₁ hn₂ hZ,
    eventually_interior_sublevel hPc hP h₁ hn₁ hZi] with ε hB₂ hequiv hI₁
  obtain ⟨hball, -, hint₂⟩ := hB₂
  obtain ⟨Φ, Ψ, hΦ, hΨ, hΦP, hΨP, hΨΦ, hΦΨ, hiff⟩ := hequiv
  obtain ⟨hsub₁, hint₁⟩ := hI₁
  refine ⟨?_, hsub₁, hint₁⟩
  -- `Ψ` carries the sublevel sets of `ψ₂` onto those of `ψ₁`
  have himg : ∀ {p : ℝ → Prop}, (∀ x ∈ P, (p (ψ₁ x) ↔ p (ψ₂ (Φ x)))) →
      Ψ '' {y | y ∈ P ∧ p (ψ₂ y)} = {x | x ∈ P ∧ p (ψ₁ x)} := by
    intro p hp
    ext x
    constructor
    · rintro ⟨y, ⟨hyP, hy⟩, rfl⟩
      refine ⟨hΨP hyP, (hp _ (hΨP hyP)).2 ?_⟩
      rwa [hΦΨ hyP]
    · rintro ⟨hxP, hx⟩
      exact ⟨Φ x, ⟨hΦP hxP, (hp x hxP).1 hx⟩, hΨΦ hxP⟩
  have hle := himg (p := (· ≤ ε)) fun x hx => (hiff x hx).1
  have hlt := himg (p := (· < ε)) fun x hx => (hiff x hx).2
  obtain ⟨φ, hφ, hφinj, hφim, hφint⟩ := hball
  have hφP : MapsTo φ (unitCube m) P := fun u hu => (hφim ▸ mem_image_of_mem φ hu).1
  refine ⟨Ψ ∘ φ, hΨ.comp hφ hφP, (hΦΨ.injOn).comp hφinj hφP, ?_, ?_⟩
  · rw [image_comp, hφim]
    exact hle
  · rw [image_comp, hφint, hint₂, hint₁]
    exact hlt

end AdmissiblePrescribable.RegNbhd
