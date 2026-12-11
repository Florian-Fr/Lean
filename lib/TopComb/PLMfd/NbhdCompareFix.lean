module

public import TopComb.PLMfd.NbhdCompare

@[expose] public section

/-!
# Comparing sublevel neighbourhoods, fixing the agreement set

`TopComb.eventually_exists_sublevel_equiv_rel` compares the small sublevel sets of two PL
functions `ψ₁, ψ₂ ≥ 0` with the same zero set by the derived map between their level points. This
file adds one clause: **the comparison map is the identity on any compact polyhedron `Q` on which
`ψ₁ = ψ₂`** (`eventually_exists_sublevel_equiv_fix_agree`). It generalizes B4's
`eventually_exists_sublevel_equiv_fix` (faces `{ℓ = 0}` of a convex `P`) to arbitrary `Q` in an
arbitrary compact polyhedron `P`.

Route: triangulate `P` with `Q` a subcomplex. The level point of a face depends only on the
values at its vertices (`levelPt_congr`), so the two level points agree on every face of `Q`. A
point of a simplex of `Q` has its derived representation on faces of that simplex
(`IsRep.exists_top`, carriers), so the derived map fixes it (`derivedMap_eq_self`).

`eventually_exists_sublevel_plEquiv_fix`: the same as a `PLEquiv` of the sublevel sets that
preserves given subpolyhedra, matches the open sublevel sets, and fixes `Q`.
-/

noncomputable section

open Set Geometry Filter Topology TauCeti TopComb.RegNbhd

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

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

/-- **As a `PLEquiv`**: small sublevel sets of `ψ₁`, `ψ₂` (same zero set) are PL homeomorphic
by a map that preserves the given subpolyhedra, matches the open sublevel sets, and is the
identity on a compact polyhedron `Q` on which `ψ₁ = ψ₂`. -/
theorem eventually_exists_sublevel_plEquiv_fix {P : Set E} (hP : IsCompactPolyhedron P)
    {ψ₁ ψ₂ : E → ℝ} (h₁ : TauCeti.IsPLOn ψ₁ P) (h₂ : TauCeti.IsPLOn ψ₂ P) (hn₁ : ∀ x ∈ P, 0 ≤ ψ₁ x)
    (hn₂ : ∀ x ∈ P, 0 ≤ ψ₂ x) (hZ : ∀ x ∈ P, ψ₁ x = 0 ↔ ψ₂ x = 0) {ι : Type*} [Finite ι]
    {V : ι → Set E} (hV : ∀ i, IsCompactPolyhedron (V i)) (hVP : ∀ i, V i ⊆ P)
    {Q : Set E} (hQ : IsCompactPolyhedron Q) (hQP : Q ⊆ P) (hQψ : ∀ x ∈ Q, ψ₁ x = ψ₂ x) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ Φ : PLEquiv {x ∈ P | ψ₁ x ≤ ε} {x ∈ P | ψ₂ x ≤ ε},
      (∀ i, ∀ x : {x ∈ P | ψ₁ x ≤ ε}, (Φ.toHomeomorph x : E) ∈ V i ↔ (x : E) ∈ V i) ∧
      (∀ x : {x ∈ P | ψ₁ x ≤ ε}, ψ₁ x < ε ↔ ψ₂ (Φ.toHomeomorph x : E) < ε) ∧
      ∀ x : {x ∈ P | ψ₁ x ≤ ε}, (x : E) ∈ Q → (Φ.toHomeomorph x : E) = x := by
  filter_upwards [eventually_exists_sublevel_equiv_fix_agree hP h₁ h₂ hn₁ hn₂ hZ hV hVP hQ hQP
    hQψ] with ε ⟨Φ, Ψ, hΦ, hΨ, hΦP, hΨP, hΨΦ, hΦΨ, hlev, hVΦ, hfix⟩
  have hsub₁ : {x ∈ P | ψ₁ x ≤ ε} ⊆ P := fun x hx => hx.1
  have hsub₂ : {x ∈ P | ψ₂ x ≤ ε} ⊆ P := fun x hx => hx.1
  refine ⟨PLEquiv.ofInverse Φ Ψ (hΦ.mono hsub₁) (hΨ.mono hsub₂)
    (fun x hx => ⟨hΦP hx.1, ((hlev x hx.1).1).1 hx.2⟩)
    (fun y hy => ⟨hΨP hy.1, ((hlev _ (hΨP hy.1)).1).2 (by rw [hΦΨ hy.1]; exact hy.2)⟩)
    (fun x hx => hΨΦ hx.1) (fun y hy => hΦΨ hy.1), fun i x => hVΦ i x x.2.1,
    fun x => (hlev x x.2.1).2, fun x hx => (hfix x hx).1⟩

end TopComb
