module

public import TopComb.PLMfd.PLEquiv
public import TopComb.RegNbhd.Compare
public import TopComb.RegNbhd.DerivedMap
public import TauCeti.Analysis.Convex.SimplicialComplex.Carrier

@[expose] public section

/-!
# Comparing sublevel neighbourhoods, preserving subpolyhedra

This file generalizes `TopComb.RegNbhd.eventually_exists_sublevel_equiv` from convex polytopes to
arbitrary compact polyhedra. It also adds the property the unknotting induction needs: **the
comparison map preserves any given finite family of subpolyhedra setwise.**

## Main results

* `TopComb.derivedMap_mem_convexHull`: a derived map (`RegNbhd.derivedMap`) carries every closed
  simplex of the complex into itself.
* `TopComb.eventually_exists_sublevel_equiv_rel`: let `P` be a compact polyhedron, `ψ₁, ψ₂ ≥ 0` PL
  on `P` with the same zero set, and `V i ⊆ P` finitely many compact polyhedra. For all small
  `ε > 0` there is a PL self-bijection `Φ` of `P`, with PL inverse, such that
  * `{ψ₁ ≤ ε}` goes onto `{ψ₂ ≤ ε}` and `{ψ₁ < ε}` onto `{ψ₂ < ε}`;
  * each `V i` goes onto itself.
* `TopComb.eventually_exists_sublevel_equiv_fix_agree`: moreover `Φ` is the identity on a given
  compact polyhedron `Q ⊆ P` on which `ψ₁ = ψ₂` (the level points agree on the faces of `Q`,
  `levelPt_congr`, and the derived map fixes them, `derivedMap_eq_self`);
  `eventually_exists_sublevel_equiv_rel` is its case `Q = ∅`.
* `TopComb.eventually_exists_sublevel_plEquiv_rel`: the same, packaged as a `PLEquiv` of
  sublevel sets that preserves each `V i`.

## Route

Triangulate `P` (`IsCompactPolyhedron.exists_triangulation`) so that `ψ₁`, `ψ₂` are affine on
simplices and each `V i` is the space of a subcomplex. The comparison map is the derived map
between the level points of `ψ₁` and `ψ₂`, as in `RegNbhd/Compare`. A derived map keeps each
point in its carrier simplex, so it maps every closed simplex into itself
(`derivedMap_mem_convexHull`), hence every subcomplex into itself.
-/

noncomputable section

open Set Geometry Filter Topology TauCeti TopComb.RegNbhd

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

section DerivedMap

variable {K : SimplicialComplex ℝ E} {Fs : Finset (Finset E)} {b b' : Finset E → E}
  (hFs : ∀ s ∈ Fs, s ∈ K.faces) (hFs' : ∀ s ∈ K.faces, s ∈ Fs)
  (hb : ∀ s ∈ K.faces, b s ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
  (hb' : ∀ s ∈ K.faces, b' s ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))

include hFs hFs' hb hb' in
/-- **A derived map preserves every closed simplex.** -/
theorem derivedMap_mem_convexHull {s : Finset E} (hs : s ∈ K.faces) {x : E}
    (hx : x ∈ convexHull ℝ (s : Set E)) : derivedMap Fs b b' x ∈ convexHull ℝ (s : Set E) := by
  have hxK : x ∈ K.space := K.convexHull_subset_space hs hx
  have hr := isRep_repOf hFs' hb hxK
  obtain ⟨t, ht0, htop⟩ := hr.exists_top
  have htK : t ∈ K.faces := hFs t (hr.supp t ht0)
  have hxt := hr.mem_intrinsicInterior hFs hb ht0 htop
  obtain ⟨ρ, hρ, hρs, hxρ⟩ := SimplicialComplex.exists_mem_faces_subset_mem_intrinsicInterior hs hx
  have hts : t ⊆ s := SimplicialComplex.eq_of_mem_intrinsicInterior htK hρ hxt hxρ ▸ hρs
  have hr' := isRep_derivedMap (b' := b') hFs' hb hxK
  exact convexHull_mono (by exact_mod_cast hts)
    (hr'.mem_convexHull hFs hb' fun u hu => htop u hu)

end DerivedMap

omit [DecidableEq E] in
/-- The level point of a face depends only on the values at its vertices. -/
theorem levelPt_congr {ψ₁ ψ₂ : E → ℝ} (ε : ℝ) {s : Finset E} (h : ∀ v ∈ s, ψ₁ v = ψ₂ v) :
    levelPt ψ₁ ε s = levelPt ψ₂ ε s := by
  have h' : ∀ u : s, ψ₁ u = ψ₂ u := fun u => h u u.2
  have hM : IsMixed ψ₁ s ↔ IsMixed ψ₂ s := by
    simp only [IsMixed]
    constructor
    · rintro ⟨⟨v, hv, h0⟩, w, hw, h1⟩
      exact ⟨⟨v, hv, h v hv ▸ h0⟩, w, hw, h w hw ▸ h1⟩
    · rintro ⟨⟨v, hv, h0⟩, w, hw, h1⟩
      exact ⟨⟨v, hv, (h v hv).symm ▸ h0⟩, w, hw, (h w hw).symm ▸ h1⟩
  have hp : posSum ψ₁ s = posSum ψ₂ s := by simp only [posSum, h']
  simp only [levelPt, levelWeights, hp, h']
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hM.1 h1) h2
  · exact absurd (hM.2 h2) h1
  · rfl

section DerivedMap

variable {K : SimplicialComplex ℝ E} {Fs : Finset (Finset E)} {b b' : Finset E → E}
  (hFs : ∀ s ∈ Fs, s ∈ K.faces) (hFs' : ∀ s ∈ K.faces, s ∈ Fs)
  (hb : ∀ s ∈ K.faces, b s ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))

include hFs hFs' hb in
/-- **A derived map fixes a simplex on whose faces the two families of points agree.** -/
theorem derivedMap_eq_self {s : Finset E} (hs : s ∈ K.faces)
    (hbb : ∀ t ∈ K.faces, t ⊆ s → b t = b' t) {x : E} (hx : x ∈ convexHull ℝ (s : Set E)) :
    derivedMap Fs b b' x = x := by
  have hxK : x ∈ K.space := K.convexHull_subset_space hs hx
  have hr := isRep_repOf hFs' hb hxK
  obtain ⟨t, ht0, htop⟩ := hr.exists_top
  have htK : t ∈ K.faces := hFs t (hr.supp t ht0)
  have hxt := hr.mem_intrinsicInterior hFs hb ht0 htop
  obtain ⟨ρ, hρ, hρs, hxρ⟩ := SimplicialComplex.exists_mem_faces_subset_mem_intrinsicInterior hs hx
  have hts : t ⊆ s := SimplicialComplex.eq_of_mem_intrinsicInterior htK hρ hxt hxρ ▸ hρs
  conv_rhs => rw [← hr.sum_eq]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : repOf Fs b x u = 0
  · rw [hu, zero_smul, zero_smul]
  · rw [hbb u (hFs u (hr.supp u hu)) ((htop u hu).trans hts)]

end DerivedMap

variable [FiniteDimensional ℝ E]

/-- **Comparison of small sublevel sets, preserving subpolyhedra and fixing the agreement
set**. -/
theorem eventually_exists_sublevel_equiv_fix_agree {P : Set E} (hP : IsCompactPolyhedron P)
    {ψ₁ ψ₂ : E → ℝ} (h₁ : TauCeti.IsPLOn ψ₁ P) (h₂ : TauCeti.IsPLOn ψ₂ P) (hn₁ : ∀ x ∈ P, 0 ≤ ψ₁ x)
    (hn₂ : ∀ x ∈ P, 0 ≤ ψ₂ x) (hZ : ∀ x ∈ P, ψ₁ x = 0 ↔ ψ₂ x = 0) {ι : Type*} [Finite ι]
    {V : ι → Set E} (hV : ∀ i, IsCompactPolyhedron (V i)) (hVP : ∀ i, V i ⊆ P)
    {Q : Set E} (hQ : IsCompactPolyhedron Q) (hQP : Q ⊆ P) (hQψ : ∀ x ∈ Q, ψ₁ x = ψ₂ x) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ Φ Ψ : E → E, TauCeti.IsPLOn Φ P ∧ TauCeti.IsPLOn Ψ P ∧ MapsTo Φ P P ∧
      MapsTo Ψ P P ∧ LeftInvOn Ψ Φ P ∧ LeftInvOn Φ Ψ P ∧
      (∀ x ∈ P, (ψ₁ x ≤ ε ↔ ψ₂ (Φ x) ≤ ε) ∧ (ψ₁ x < ε ↔ ψ₂ (Φ x) < ε)) ∧
      (∀ i, ∀ x ∈ P, Φ x ∈ V i ↔ x ∈ V i) ∧ ∀ x ∈ Q, Φ x = x ∧ Ψ x = x := by
  set ψ : Bool → E → ℝ := fun i => if i then ψ₁ else ψ₂
  set V' : Option ι → Set E := fun o => o.elim Q V
  have hV' : ∀ o, IsCompactPolyhedron (V' o) := fun o => by
    cases o with
    | none => exact hQ
    | some i => exact hV i
  have hV'P : ∀ o, V' o ⊆ P := fun o => by
    cases o with
    | none => exact hQP
    | some i => exact hVP i
  obtain ⟨K, ⟨hKf, hKP⟩, hKV, hKA⟩ := hP.exists_triangulation hV' hV'P (f := ψ) fun i => by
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
  set Φ := derivedMap Fs (levelPt ψ₁ ε) (levelPt ψ₂ ε)
  set Ψ := derivedMap Fs (levelPt ψ₂ ε) (levelPt ψ₁ ε)
  have hΦP : MapsTo Φ P P := fun x hx => hKP ▸ derivedMap_mem_space hFs hFs' hb₁ hb₂ (hKP ▸ hx)
  have hΨP : MapsTo Ψ P P := fun x hx => hKP ▸ derivedMap_mem_space hFs hFs' hb₂ hb₁ (hKP ▸ hx)
  have hΨΦ : LeftInvOn Ψ Φ P := fun x hx => derivedMap_derivedMap hFs hFs' hb₁ hb₂ (hKP ▸ hx)
  have hΦΨ : LeftInvOn Φ Ψ P := fun x hx => derivedMap_derivedMap hFs hFs' hb₂ hb₁ (hKP ▸ hx)
  have hpres : ∀ (c c' : Finset E → E),
      (∀ s ∈ K.faces, c s ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E))) →
      (∀ s ∈ K.faces, c' s ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E))) →
      ∀ o, ∀ x ∈ V' o, derivedMap Fs c c' x ∈ V' o := by
    intro c c' hc hc' o x hx
    rw [← (hKV o).2] at hx
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    obtain ⟨hsK, hsV⟩ := mem_subcomplexIn_faces.1 hs
    exact hsV (derivedMap_mem_convexHull hFs hFs' hc hc' hsK hxs)
  -- the fixed set
  have hfix : ∀ x ∈ Q, Φ x = x ∧ Ψ x = x := by
    intro x hx
    have hx' : x ∈ (subcomplexIn K (V' none)).space := by rw [(hKV none).2]; exact hx
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx'
    obtain ⟨hsK, hsV⟩ := mem_subcomplexIn_faces.1 hs
    have hagree : ∀ t ∈ K.faces, t ⊆ s → levelPt ψ₁ ε t = levelPt ψ₂ ε t := fun t _ hts =>
      levelPt_congr ε fun v hv => hQψ v (hsV (convexHull_mono (by exact_mod_cast hts)
        (subset_convexHull ℝ _ hv)))
    exact ⟨derivedMap_eq_self hFs hFs' hb₁ hsK hagree hxs,
      derivedMap_eq_self hFs hFs' hb₂ hsK (fun t ht hts => (hagree t ht hts).symm) hxs⟩
  refine ⟨Φ, Ψ, (hKP ▸ isPiecewiseAffineOn_derivedMap hFs hFs' hb₁).isPLOn,
    (hKP ▸ isPiecewiseAffineOn_derivedMap hFs hFs' hb₂).isPLOn, hΦP, hΨP, hΨΦ, hΦΨ,
    fun x hx => ?_, fun i x hx => ⟨fun h => ?_, hpres _ _ hb₁ hb₂ (some i) x⟩, hfix⟩
  · have hx' : x ∈ K.space := hKP ▸ hx
    have hr₁ := isRep_repOf hFs' hb₁ hx'
    have hr₂ := isRep_derivedMap (b' := levelPt ψ₂ ε) hFs' hb₁ hx'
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
          exact ⟨v, hv, (hsame t' ht' v hv).1 hv0⟩, t, ht,
            fun v hv => (hsame t ht v hv).1 (hz v hv)⟩
      · rintro ⟨h, t, ht, hz⟩
        exact ⟨fun t' ht' => by
          obtain ⟨v, hv, hv0⟩ := h t' ht'
          exact ⟨v, hv, (hsame t' ht' v hv).2 hv0⟩, t, ht,
            fun v hv => (hsame t ht v hv).2 (hz v hv)⟩
  · rw [← hΨΦ hx]
    exact hpres _ _ hb₂ hb₁ (some i) _ h

/-- **Comparison of small sublevel sets, preserving subpolyhedra.** -/
theorem eventually_exists_sublevel_equiv_rel {P : Set E} (hP : IsCompactPolyhedron P)
    {ψ₁ ψ₂ : E → ℝ} (h₁ : TauCeti.IsPLOn ψ₁ P) (h₂ : TauCeti.IsPLOn ψ₂ P) (hn₁ : ∀ x ∈ P, 0 ≤ ψ₁ x)
    (hn₂ : ∀ x ∈ P, 0 ≤ ψ₂ x) (hZ : ∀ x ∈ P, ψ₁ x = 0 ↔ ψ₂ x = 0) {ι : Type*} [Finite ι]
    {V : ι → Set E} (hV : ∀ i, IsCompactPolyhedron (V i)) (hVP : ∀ i, V i ⊆ P) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ Φ Ψ : E → E, TauCeti.IsPLOn Φ P ∧ TauCeti.IsPLOn Ψ P ∧ MapsTo Φ P P ∧
      MapsTo Ψ P P ∧ LeftInvOn Ψ Φ P ∧ LeftInvOn Φ Ψ P ∧
      (∀ x ∈ P, (ψ₁ x ≤ ε ↔ ψ₂ (Φ x) ≤ ε) ∧ (ψ₁ x < ε ↔ ψ₂ (Φ x) < ε)) ∧
      ∀ i, ∀ x ∈ P, Φ x ∈ V i ↔ x ∈ V i :=
  (eventually_exists_sublevel_equiv_fix_agree hP h₁ h₂ hn₁ hn₂ hZ hV hVP isCompactPolyhedron_empty
    (empty_subset P) fun _ hx => hx.elim).mono
    fun _ ⟨Φ, Ψ, h1, h2, h3, h4, h5, h6, h7, h8, _⟩ => ⟨Φ, Ψ, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- **Small sublevel neighbourhoods with the same zero set are PL homeomorphic, preserving given
subpolyhedra**, as a `PLEquiv` of the sublevel sets. -/
theorem eventually_exists_sublevel_plEquiv_rel {P : Set E} (hP : IsCompactPolyhedron P)
    {ψ₁ ψ₂ : E → ℝ} (h₁ : TauCeti.IsPLOn ψ₁ P) (h₂ : TauCeti.IsPLOn ψ₂ P) (hn₁ : ∀ x ∈ P, 0 ≤ ψ₁ x)
    (hn₂ : ∀ x ∈ P, 0 ≤ ψ₂ x) (hZ : ∀ x ∈ P, ψ₁ x = 0 ↔ ψ₂ x = 0) {ι : Type*} [Finite ι]
    {V : ι → Set E} (hV : ∀ i, IsCompactPolyhedron (V i)) (hVP : ∀ i, V i ⊆ P) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ Φ : PLEquiv {x ∈ P | ψ₁ x ≤ ε} {x ∈ P | ψ₂ x ≤ ε},
      ∀ i, ∀ x : {x ∈ P | ψ₁ x ≤ ε}, (Φ.toHomeomorph x : E) ∈ V i ↔ (x : E) ∈ V i := by
  filter_upwards [eventually_exists_sublevel_equiv_rel hP h₁ h₂ hn₁ hn₂ hZ hV hVP] with ε
    ⟨Φ, Ψ, hΦ, hΨ, hΦP, hΨP, hΨΦ, hΦΨ, hlev, hVΦ⟩
  have hsub₁ : {x ∈ P | ψ₁ x ≤ ε} ⊆ P := fun x hx => hx.1
  have hsub₂ : {x ∈ P | ψ₂ x ≤ ε} ⊆ P := fun x hx => hx.1
  refine ⟨PLEquiv.ofInverse Φ Ψ (hΦ.mono hsub₁) (hΨ.mono hsub₂)
    (fun x hx => ⟨hΦP hx.1, ((hlev x hx.1).1).1 hx.2⟩)
    (fun y hy => ⟨hΨP hy.1, ((hlev _ (hΨP hy.1)).1).2 (by rw [hΦΨ hy.1]; exact hy.2)⟩)
    (fun x hx => hΨΦ hx.1) (fun y hy => hΦΨ hy.1), fun i x => ?_⟩
  exact hVΦ i x x.2.1

end TopComb
