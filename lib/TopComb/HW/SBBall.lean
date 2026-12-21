module

public import TopComb.HW.SBBallCone
public import TopComb.HW.FKTLemma5Sub

@[expose] public section

/-!
# Step B by the single ball: Lemma 3, one ball

Lemma 3 of the single-ball proof of Step B (one ball). In the situation
`Prop7Sit` of one step, with `P = f(σ)`, `Q = f(τ)`, `R = f(σ ∩ τ)`, `Z = (P ∩ Q) \ R` and the
protected set `X` (`protSet`), there are a collapsible compact polyhedron `A ⊆ R` (Lemma 2) and a
PL `d`-ball `D` with `Z ⊆ int D`, `D ∩ R = A`, `D ∩ X ⊆ A`, proper ball sections `D ∩ P`,
`D ∩ Q`, and `∂(D ∩ P) ∩ ∂(D ∩ Q) = A` (`exists_oneBall`).

In the proof, Lemma 2 (`collapsibleContact`) is carried to `R` along `f`
(`exists_contact_image`). With the base `B = Σ ∪ A` (`exists_doubleSet`), the cones `C_P`, `C_Q`
in the two sheets (`exists_sheetCone`, the second one off `f(τ̊) ∩ X`, by estimate (2)) and the
ambient cone `C` on `C_P ∪ C_Q` (`exists_ambientCone`) satisfy `C ∩ P = C_P`, `C ∩ Q = C_Q` and
`C ∩ X ⊆ A`. In a large cube `M` triangulated with `C`, `A` full and `P`, `Q`, `R`, `X`, the
sheet boundaries and `∂M` subcomplexes, the signed function `h` of `(C, A)` cuts out
`D = {h ≥ 0}` (Lemma 1, ball case, in `M`), and its restrictions cut out `D ∩ P` and `D ∩ Q`
(Lemma 1 in the sheets, `properBall_section`).

Two statements proved elsewhere enter as hypotheses: Lemma 1 (`SignedCutBallStmt`) and the
simultaneous full triangulation of a finite family of subpolyhedra (`TriangFullFamilyStmt`).
-/

noncomputable section

open Set Finset Metric Module Geometry

namespace TopComb.HW

/-- **Full triangulations of a finite family**: for a compact
polyhedron `M`, a finite family `𝒳` of compact polyhedra in `M` and a subfamily `ℐ`, there is a
triangulation of `M` in which every member of `𝒳` is (triangulated by) a subcomplex and every
member of `ℐ` is a full subcomplex. -/
def TriangFullFamilyStmt : Prop :=
  ∀ (s : ℕ) (M : Set (Fin s → ℝ)) (𝒳 ℐ : Set (Set (Fin s → ℝ))), 𝒳.Finite → ℐ ⊆ 𝒳 →
    IsCompactPolyhedron M → (∀ X ∈ 𝒳, IsCompactPolyhedron X ∧ X ⊆ M) →
    ∃ T : SimplicialComplex ℝ (Fin s → ℝ), Triangulates T M ∧
      (∀ X ∈ 𝒳, ∃ J ≤ T, Triangulates J X) ∧ ∀ X ∈ ℐ, IsFullSub X T

/-! ### The section of a signed ball by a sheet -/

section Section

variable {s m : ℕ} {M C Cs B A P : Set (Fin s → ℝ)} {T : SimplicialComplex ℝ (Fin s → ℝ)}
  {h : (Fin s → ℝ) → ℝ}

/-- **The section by a sheet**. Let `h` be the signed function
of `(C, A)` on a triangulation `T` of `M`, with `D = {h ≥ 0}` a PL `s`-ball with boundary
`{h = 0}`. Let `P ⊆ M` be a PL `m`-ball, with `P` and its boundary subcomplexes of `T`, such that
`C ∩ P = Cs` is an embedded cone with base `B ⊇ A`, of dimension `< m`, with `A ⊆ P` and
`Cs ∩ ∂P ⊆ A`. Then `D ∩ P` is a proper `m`-ball in `D`, with boundary `D ∩ P ∩ {h = 0}`
(Lemma 1 for `P`, with the restriction of `h`). -/
theorem properBall_section (hL1 : SignedCutBallStmt) (hTM : Triangulates T M)
    (hh : IsSignedFn T C A h) (hC : IsFullSub C T) (hA : IsFullSub A T)
    (hD : IsPLBallE s {x ∈ M | -h x ≤ 0})
    (hDbd : ∀ x ∈ {x ∈ M | -h x ≤ 0}, x ∈ plBoundary s {x ∈ M | -h x ≤ 0} ↔ -h x = 0)
    (hP : IsPLBallE m P) (hPM : P ⊆ M) (hPT : ∃ J ≤ T, Triangulates J P)
    (hbdT : ∃ J ≤ T, Triangulates J (plBoundary m P)) (hCs : C ∩ P = Cs)
    (hcone : IsPLCone Cs B) (hCsk : DimLE Cs ((m : ℤ) - 1)) (hAB : A ⊆ B) (hAP : A ⊆ P)
    (hCsbd : Cs ∩ plBoundary m P ⊆ A) :
    IsProperBallPair s m {x ∈ M | -h x ≤ 0} ({x ∈ M | -h x ≤ 0} ∩ P) ∧
      plBoundary m ({x ∈ M | -h x ≤ 0} ∩ P) = {x ∈ M | -h x ≤ 0} ∩ P ∩ {x | h x = 0} := by
  have hTPP : Triangulates (subcomplexIn T P) P := triangulates_subcomplexIn hTM.1 hPT
  have hbdTP : ∃ J ≤ subcomplexIn T P, Triangulates J (plBoundary m P) :=
    ⟨_, subcomplexIn_mono T (plBoundary_subset m P), triangulates_subcomplexIn hTM.1 hbdT⟩
  obtain ⟨hhP, hCf, hAf⟩ := hh.restrict (subcomplexIn_le T P) hTPP hAP
  rw [hCs] at hhP hCf
  obtain ⟨hsl, -, -⟩ := hL1 m s P Cs B A _ h hP hTPP hbdTP hcone (hCs ▸ inter_subset_right)
    hCsk hAB (hCf hC) (hAf hA) hCsbd hhP
  obtain ⟨hDPb, hDPbd⟩ := isPLBallE_of_isSublevelBall hsl
  have hDP : {x ∈ M | -h x ≤ 0} ∩ P = {x ∈ P | -h x ≤ 0} := by
    ext x
    exact ⟨fun hx => ⟨hx.2, hx.1.2⟩, fun hx => ⟨⟨hPM hx.1, hx.2⟩, hx.1⟩⟩
  have hbdeq : plBoundary m ({x ∈ M | -h x ≤ 0} ∩ P) =
      {x ∈ M | -h x ≤ 0} ∩ P ∩ {x | h x = 0} := by
    rw [hDP]
    ext x
    constructor
    · intro hx
      have hx' := plBoundary_subset _ _ hx
      exact ⟨hx', neg_eq_zero.1 ((hDPbd x hx').1 hx)⟩
    · rintro ⟨hx, hx0⟩
      exact (hDPbd x hx).2 (by rw [show h x = 0 from hx0, neg_zero])
  refine ⟨⟨⟨hD, hDP ▸ hDPb, inter_subset_left⟩, ?_⟩, hbdeq⟩
  rw [hbdeq]
  ext x
  constructor
  · rintro ⟨hxDP, hxbd⟩
    exact ⟨hxDP, neg_eq_zero.1 ((hDbd x hxDP.1).1 hxbd)⟩
  · rintro ⟨hxDP, hx0⟩
    exact ⟨hxDP, (hDbd x hxDP.1).2 (by rw [show h x = 0 from hx0, neg_zero])⟩

end Section

/-! ### Lemma 2 on the common face -/

variable {N d : ℕ}

/-- **Lemma 2 carried to `R = f(ρ)`**: for `f` PL and injective on `face ρ`, a compact polyhedron
`L₀ ⊆ f(ρ)` of dimension `≤ k - 1` lies in a collapsible compact polyhedron `A ⊆ f(ρ)` of
dimension `≤ k` (`collapsibleContact` in the source, transported by
`Collapses.image_of_isPLOn`). -/
theorem exists_contact_image {ρ : Finset (Fin (N + 1))} (hρ : ρ.Nonempty)
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hpa : TauCeti.IsPiecewiseAffineOn f (face ρ))
    (hinj : InjOn f (face ρ)) {L₀ : Set (Fin d → ℝ)} (hL₀p : IsCompactPolyhedron L₀)
    (hL₀R : L₀ ⊆ f '' face ρ) {k : ℤ} (hk : 0 ≤ k) (hL₀k : DimLE L₀ (k - 1)) :
    ∃ A : Set (Fin d → ℝ), IsCompactPolyhedron A ∧ L₀ ⊆ A ∧ A ⊆ f '' face ρ ∧ DimLE A k ∧
      ∃ a ∈ A, Collapses A {a} := by
  have hρp := isCompactPolyhedron_face' ρ
  have hpl := hpa.isPLOn
  obtain ⟨A', hA'p, hLA', hA'ρ, hA'k, a, haA', hcol⟩ := collapsibleContact N ρ
    (face ρ ∩ f ⁻¹' L₀) k hρ hk (hρp.inter_preimage hpl hL₀p) inter_subset_left
    (dimLE_inter_preimage hρp hpl hinj hL₀k)
  refine ⟨f '' A', hA'p.image (hpl.mono hA'ρ), ?_, image_mono hA'ρ,
    DimLE.image_of_isPiecewiseAffineOn hpa hA'k hA'ρ, f a, mem_image_of_mem f haA', ?_⟩
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := hL₀R hz
    exact ⟨x, hLA' ⟨hx, hz⟩, rfl⟩
  · have := hcol.image_of_isPLOn isCompact_singleton (hpl.mono hA'ρ) (hinj.mono hA'ρ)
    rwa [image_singleton] at this

/-! ### Lemma 3 -/

variable {n : ℕ} {K : Cx N} {S : Set (Finset (Fin (N + 1)))} {σ τ : Finset (Fin (N + 1))}
  {rank : Finset (Fin (N + 1)) → ℕ} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}

/-- **Lemma 3 of the single-ball proof (one ball)**. In the situation of one step,
with `P = f(σ)`, `Q = f(τ)`, `R = f(σ ∩ τ)` and the protected set `X`: there are a nonempty
collapsible compact polyhedron `A ⊆ R` and a PL `d`-ball `D` with `D ∩ R = A`, `D ∩ X ⊆ A`,
`(P ∩ Q) \ R ⊆ int D`, such that `D ∩ P` and `D ∩ Q` are proper balls in `D` of dimensions
`dim σ`, `dim τ` whose boundaries meet exactly in `A`. Lemma 1 (`SignedCutBallStmt`) and the
full triangulations of finite families (`TriangFullFamilyStmt`) are hypotheses. -/
theorem exists_oneBall (hL1 : SignedCutBallStmt) (hM3 : TriangFullFamilyStmt)
    (h : Prop7Sit n d K S σ τ rank f) :
    ∃ A D : Set (Fin d → ℝ),
      IsCompactPolyhedron A ∧ A.Nonempty ∧ (∃ a ∈ A, Collapses A {a}) ∧
      A ⊆ f '' face (σ ∩ τ) ∧ IsPLBallE d D ∧
      D ∩ f '' face (σ ∩ τ) = A ∧ D ∩ protSet K S σ τ rank f ⊆ A ∧
      (f '' face σ ∩ f '' face τ) \ f '' face (σ ∩ τ) ⊆ D \ plBoundary d D ∧
      IsProperBallPair d (#σ - 1) D (D ∩ f '' face σ) ∧
      IsProperBallPair d (#τ - 1) D (D ∩ f '' face τ) ∧
      plBoundary (#σ - 1) (D ∩ f '' face σ) ∩ plBoundary (#τ - 1) (D ∩ f '' face τ) = A := by
  classical
  obtain ⟨Sg, L₀, hSgp, hL₀p, hSgPQ, hcov, hSgL, hSgo, hSgk, hL₀k, hk0, hρne, hστ, hτσ, -⟩ :=
    exists_doubleSet h
  have hσK := h.memσ
  have hτK := h.memτK
  have hρK : σ ∩ τ ∈ K.faces := K.down_closed σ hσK _ Finset.inter_subset_left hρne
  obtain ⟨hn3, hnd⟩ := h.range
  have hcσ := h.card_le σ hσK
  have hcτ := h.card_le τ hτK
  have hpa : ∀ η ∈ K.faces, TauCeti.IsPiecewiseAffineOn f (face η) := fun η hη =>
    h.inv.1.isPiecewiseAffineOn.mono (face_subset_space hη)
  have hpoly : ∀ η ∈ K.faces, IsCompactPolyhedron (f '' face η) := fun η hη =>
    (isCompactPolyhedron_face' η).image (hpa η hη).isPLOn
  have hinjσ := h.inv.2.1 σ hσK
  have hinjτ := h.inv.2.1 τ hτK
  have hinjρ := h.inv.2.1 _ hρK
  set P := f '' face σ with hPdef
  set Q := f '' face τ with hQdef
  set R := f '' face (σ ∩ τ) with hRdef
  set X := protSet K S σ τ rank f with hXdef
  set k : ℤ := (#σ : ℤ) + #τ - 2 - d with hkdef
  have hRP : R ⊆ P := image_mono (face_subset_face_of_subset Finset.inter_subset_left)
  have hRQ : R ⊆ Q := image_mono (face_subset_face_of_subset Finset.inter_subset_right)
  /- the sheet boundaries -/
  set bP := ⋃ i ∈ σ, f '' face (σ.erase i) with hbPdef
  set bQ := ⋃ i ∈ τ, f '' face (τ.erase i) with hbQdef
  have hRbP : R ⊆ bP := by
    obtain ⟨i, hiσ, hiτ⟩ := Finset.not_subset.1 hστ
    refine (image_mono (face_subset_face_of_subset fun j hj => Finset.mem_erase.2
      ⟨by rintro rfl; exact hiτ (Finset.mem_inter.1 hj).2, (Finset.mem_inter.1 hj).1⟩)).trans ?_
    exact subset_iUnion₂ (s := fun i (_ : i ∈ σ) => f '' face (σ.erase i)) i hiσ
  have hRbQ : R ⊆ bQ := by
    obtain ⟨i, hiτ, hiσ⟩ := Finset.not_subset.1 hτσ
    refine (image_mono (face_subset_face_of_subset fun j hj => Finset.mem_erase.2
      ⟨by rintro rfl; exact hiσ (Finset.mem_inter.1 hj).1, (Finset.mem_inter.1 hj).2⟩)).trans ?_
    exact subset_iUnion₂ (s := fun i (_ : i ∈ τ) => f '' face (τ.erase i)) i hiτ
  have hbPpoly : IsCompactPolyhedron bP ∧ bP ⊆ P := by
    refine ⟨?_, iUnion₂_subset fun i _ => image_mono (face_subset_face_of_subset
      (Finset.erase_subset i σ))⟩
    have := IsCompactPolyhedron.iUnion (ι := σ) fun i => (isCompactPolyhedron_face' _).image
      ((hpa σ hσK).mono (face_subset_face_of_subset
        (Finset.erase_subset (i : Fin (N + 1)) σ))).isPLOn
    rwa [Set.iUnion_subtype] at this
  have hbQpoly : IsCompactPolyhedron bQ ∧ bQ ⊆ Q := by
    refine ⟨?_, iUnion₂_subset fun i _ => image_mono (face_subset_face_of_subset
      (Finset.erase_subset i τ))⟩
    have := IsCompactPolyhedron.iUnion (ι := τ) fun i => (isCompactPolyhedron_face' _).image
      ((hpa τ hτK).mono (face_subset_face_of_subset
        (Finset.erase_subset (i : Fin (N + 1)) τ))).isPLOn
    rwa [Set.iUnion_subtype] at this
  /- Lemma 2: the contact set `A ⊆ R` -/
  obtain ⟨A, hAp, hL₀A, hAR, hAk, a₀, ha₀, hAcol⟩ := exists_contact_image hρne (hpa _ hρK)
    hinjρ hL₀p (hSgL ▸ inter_subset_right) hk0 (hL₀k.mono subset_rfl (by omega))
  have hAP : A ⊆ P := hAR.trans hRP
  have hAQ : A ⊆ Q := hAR.trans hRQ
  /- the base `B = Σ ∪ A` -/
  set B := Sg ∪ A with hBdef
  have hBp : IsCompactPolyhedron B := hSgp.union hAp
  have hBne : B.Nonempty := ⟨a₀, Or.inr ha₀⟩
  have hBk : DimLE B k := TopComb.DimLE.union hSgk hAk
  have hBP : B ⊆ P := union_subset (fun z hz => (hSgPQ hz).1) hAP
  have hBQ : B ⊆ Q := union_subset (fun z hz => (hSgPQ hz).2) hAQ
  have hSgA : ∀ z ∈ Sg, z ∉ A → z ∈ f '' openFace σ ∩ f '' openFace τ := fun z hz hzA =>
    hSgo ⟨hz, fun hzL => hzA (hL₀A hzL)⟩
  have hoσX := disjoint_protSet_openFace h
  have hoσb : Disjoint (f '' openFace σ) bP := disjoint_image_openFace_facets hinjσ
  have hoτb : Disjoint (f '' openFace τ) bQ := disjoint_image_openFace_facets hinjτ
  have hoσR : Disjoint (f '' openFace σ) R := disjoint_image_openFace_image
    Finset.inter_subset_left (fun h' => hστ (h'.trans Finset.inter_subset_right)) hinjσ
  have hoτR : Disjoint (f '' openFace τ) R := disjoint_image_openFace_image
    Finset.inter_subset_right (fun h' => hτσ (h'.trans Finset.inter_subset_left)) hinjτ
  have hBX : B ∩ X ⊆ A := by
    rintro z ⟨hzS | hzA, hzX⟩
    · by_contra hzA
      exact Set.disjoint_left.1 hoσX hzX (hSgA z hzS hzA).1
    · exact hzA
  have hBbP : B ∩ bP ⊆ A := by
    rintro z ⟨hzS | hzA, hzb⟩
    · by_contra hzA
      exact Set.disjoint_left.1 hoσb (hSgA z hzS hzA).1 hzb
    · exact hzA
  have hBbQ : B ∩ bQ ⊆ A := by
    rintro z ⟨hzS | hzA, hzb⟩
    · by_contra hzA
      exact Set.disjoint_left.1 hoτb (hSgA z hzS hzA).2 hzb
    · exact hzA
  /- the cones `C_P`, `C_Q` in the sheets -/
  obtain ⟨CP, hCPc, hCPp, hCPk, hCPP, hCPo, -⟩ := exists_sheetCone (hpa σ hσK) hinjσ hBp hBne
    hBP hBk (by omega) (dimLE_empty (-1) : DimLE (∅ : Set (Fin d → ℝ)) (-1)) (by omega)
  obtain ⟨CQ, hCQc, hCQp, hCQk, hCQQ, hCQo, hCQY⟩ := exists_sheetCone (hpa τ hτK) hinjτ hBp
    hBne hBQ hBk (by omega) (dimLE_openFace_inter_protSet h) (by omega)
  have hBCP : B ⊆ CP := hCPc.subset
  have hBCQ : B ⊆ CQ := hCQc.subset
  have hCPQ : CP ∩ Q ⊆ B := by
    rintro z ⟨hzC, hzQ⟩
    by_contra hzB
    rcases hcov ⟨hCPP hzC, hzQ⟩ with hzS | hzR
    · exact hzB (Or.inl hzS)
    · exact Set.disjoint_left.1 hoσR (hCPo ⟨hzC, hzB⟩) hzR
  have hCQP : CQ ∩ P ⊆ B := by
    rintro z ⟨hzC, hzP⟩
    by_contra hzB
    rcases hcov ⟨hzP, hCQQ hzC⟩ with hzS | hzR
    · exact hzB (Or.inl hzS)
    · exact Set.disjoint_left.1 hoτR (hCQo ⟨hzC, hzB⟩) hzR
  have hCPX : CP ∩ X ⊆ A := by
    rintro z ⟨hzC, hzX⟩
    by_cases hzB : z ∈ B
    · exact hBX ⟨hzB, hzX⟩
    · exact absurd (hCPo ⟨hzC, hzB⟩) (Set.disjoint_left.1 hoσX hzX)
  have hCQX : CQ ∩ X ⊆ A := by
    rintro z ⟨hzC, hzX⟩
    by_cases hzB : z ∈ B
    · exact hBX ⟨hzB, hzX⟩
    · exact absurd (hCQY ⟨hzC, hCQo ⟨hzC, hzB⟩, hzX⟩) hzB
  have hCPb : CP ∩ bP ⊆ A := by
    rintro z ⟨hzC, hzb⟩
    by_cases hzB : z ∈ B
    · exact hBbP ⟨hzB, hzb⟩
    · exact absurd hzb (Set.disjoint_left.1 hoσb (hCPo ⟨hzC, hzB⟩))
  have hCQb : CQ ∩ bQ ⊆ A := by
    rintro z ⟨hzC, hzb⟩
    by_cases hzB : z ∈ B
    · exact hBbQ ⟨hzB, hzb⟩
    · exact absurd hzb (Set.disjoint_left.1 hoτb (hCQo ⟨hzC, hzB⟩))
  /- the ambient cone `C` -/
  have hdimP : DimLE P n := (DimLE.image_of_isPiecewiseAffineOn (hpa σ hσK)
    (dimLE_closedFace σ) subset_rfl).mono subset_rfl (by omega)
  have hdimQ : DimLE Q n := (DimLE.image_of_isPiecewiseAffineOn (hpa τ hτK)
    (dimLE_closedFace τ) subset_rfl).mono subset_rfl (by omega)
  have hdimX : DimLE X n := by
    rw [hXdef, protSet]
    exact DimLE.biUnion (Set.toFinite _) fun η hη => (DimLE.image_of_isPiecewiseAffineOn
      (hpa η hη.1) (dimLE_closedFace η) subset_rfl).mono subset_rfl
      (by have := h.card_le η hη.1; omega)
  have hXp : IsCompactPolyhedron X := isCompactPolyhedron_protSet h.inv.1
  obtain ⟨C, hCc, hCp, hCk, hCY⟩ := exists_ambientCone (hCPp.union hCQp)
    ⟨a₀, Or.inl (hBCP (Or.inr ha₀))⟩ (TopComb.DimLE.union hCPk hCQk) (by omega)
    (fun _ : Fin 1 => P ∪ Q ∪ X) (fun _ => (n : ℤ))
    (fun _ => TopComb.DimLE.union (TopComb.DimLE.union hdimP hdimQ) hdimX) (fun _ => by omega)
  have hCPQC : CP ∪ CQ ⊆ C := hCc.subset
  have hCPQX : C ∩ (P ∪ Q ∪ X) ⊆ CP ∪ CQ := hCY 0
  have hCP : C ∩ P = CP := by
    refine Subset.antisymm ?_ fun z hz => ⟨hCPQC (Or.inl hz), hCPP hz⟩
    rintro z ⟨hzC, hzP⟩
    rcases hCPQX ⟨hzC, Or.inl (Or.inl hzP)⟩ with hz | hz
    · exact hz
    · exact hBCP (hCQP ⟨hz, hzP⟩)
  have hCQ : C ∩ Q = CQ := by
    refine Subset.antisymm ?_ fun z hz => ⟨hCPQC (Or.inr hz), hCQQ hz⟩
    rintro z ⟨hzC, hzQ⟩
    rcases hCPQX ⟨hzC, Or.inl (Or.inr hzQ)⟩ with hz | hz
    · exact hBCQ (hCPQ ⟨hz, hzQ⟩)
    · exact hz
  have hCX : C ∩ X ⊆ A := by
    rintro z ⟨hzC, hzX⟩
    rcases hCPQX ⟨hzC, Or.inr hzX⟩ with hz | hz
    · exact hCPX ⟨hz, hzX⟩
    · exact hCQX ⟨hz, hzX⟩
  have hBC : B ⊆ C := fun z hz => hCPQC (Or.inl (hBCP hz))
  have hAC : A ⊆ C := fun z hz => hBC (Or.inr hz)
  have hRC : R ∩ C ⊆ A := by
    rintro z ⟨hzR, hzC⟩
    exact hCPb ⟨hCP ▸ ⟨hzC, hRP hzR⟩, hRbP hzR⟩
  /- the cube `M` -/
  have hUc : IsCompact (C ∪ P ∪ Q ∪ X) :=
    ((hCp.isCompact.union (hpoly σ hσK).isCompact).union (hpoly τ hτK).isCompact).union
      hXp.isCompact
  obtain ⟨r₀, hr₀⟩ := hUc.isBounded.subset_ball (0 : Fin d → ℝ)
  have hr : (0 : ℝ) < max r₀ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hU : C ∪ P ∪ Q ∪ X ⊆ ball 0 (max r₀ 1) := hr₀.trans (ball_subset_ball (le_max_left _ _))
  set M := closedBall (0 : Fin d → ℝ) (max r₀ 1) with hMdef
  have hMb : IsPLBallE d M := isPLBallE_closedBall_of_pos hr
  have hMbd : plBoundary d M = sphere 0 (max r₀ 1) := plBoundary_closedBall_of_pos hr
  have hsubM : C ∪ P ∪ Q ∪ X ⊆ M := hU.trans ball_subset_closedBall
  have hCM : C ⊆ M := fun z hz => hsubM (Or.inl (Or.inl (Or.inl hz)))
  have hPM : P ⊆ M := fun z hz => hsubM (Or.inl (Or.inl (Or.inr hz)))
  have hQM : Q ⊆ M := fun z hz => hsubM (Or.inl (Or.inr hz))
  have hXM : X ⊆ M := fun z hz => hsubM (Or.inr hz)
  /- one triangulation -/
  obtain ⟨T, hTM, hTsub, hTfull⟩ := hM3 d M {C, A, P, Q, R, X, bP, bQ, sphere 0 (max r₀ 1)}
    {C, A} (Set.toFinite _)
    (by
      rintro Z (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl))
    (isCompactPolyhedron_closedBall_of_pos hr)
    (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
      exact ⟨⟨hCp, hCM⟩, ⟨hAp, hAC.trans hCM⟩, ⟨hpoly σ hσK, hPM⟩, ⟨hpoly τ hτK, hQM⟩,
        ⟨hpoly _ hρK, hRP.trans hPM⟩, ⟨hXp, hXM⟩, ⟨hbPpoly.1, hbPpoly.2.trans hPM⟩,
        ⟨hbQpoly.1, hbQpoly.2.trans hQM⟩,
        ⟨isCompactPolyhedron_sphere_of_pos hr, sphere_subset_closedBall⟩⟩)
  /- Lemma 1 in the cube: the ball `D` -/
  obtain ⟨hg, hh⟩ := exists_isSignedFn hTM.1 C A
  have hCf := hTfull C (by simp)
  have hAf := hTfull A (by simp)
  obtain ⟨hDsl, hpos, -⟩ := hL1 d d M C (CP ∪ CQ) A T hg hMb hTM
    (by rw [hMbd]; exact hTsub _ (by simp)) hCc hCM (hCk.mono subset_rfl (by omega))
    (fun z hz => Or.inl (hBCP (Or.inr hz))) hCf hAf (by
      rintro z ⟨hzC, hzbd⟩
      rw [hMbd, mem_sphere_zero_iff_norm] at hzbd
      have := mem_ball_zero_iff.1 (hU (Or.inl (Or.inl (Or.inl hzC))))
      linarith) hh
  obtain ⟨hDb, hDbd⟩ := isPLBallE_of_isSublevelBall hDsl
  set D := {x ∈ M | -hg x ≤ 0} with hDdef
  have hDY : ∀ Y : Set (Fin d → ℝ), (∃ J ≤ T, Triangulates J Y) → Y ∩ C ⊆ A →
      D ∩ Y = Y ∩ C := by
    intro Y hY hYC
    rw [← hh.inter_nonneg hCf hAf hAC hY hYC, hTM.2]
    ext x
    simp [hDdef]
  have hDR : D ∩ R = A := by
    rw [hDY R (hTsub R (by simp)) hRC]
    exact Subset.antisymm hRC fun z hz => ⟨hAR hz, hAC hz⟩
  have hDX : D ∩ X ⊆ A := by
    rw [hDY X (hTsub X (by simp)) fun z hz => hCX ⟨hz.2, hz.1⟩]
    exact fun z hz => hCX ⟨hz.2, hz.1⟩
  /- Lemma 1 in the sheets: the sections -/
  obtain ⟨mσ, hmσ⟩ : ∃ m, #σ = m + 2 := ⟨#σ - 2, by omega⟩
  obtain ⟨mτ, hmτ⟩ : ∃ m, #τ = m + 2 := ⟨#τ - 2, by omega⟩
  have hbPeq : plBoundary (mσ + 1) P = bP := plBoundary_image_face hmσ (hpa σ hσK) hinjσ
  have hbQeq : plBoundary (mτ + 1) Q = bQ := plBoundary_image_face hmτ (hpa τ hτK) hinjτ
  obtain ⟨hpairP, hbdDP⟩ := properBall_section hL1 hTM hh hCf hAf hDb hDbd
    (image_face_facts hmσ (hpa σ hσK) hinjσ).1 hPM (hTsub P (by simp))
    (by rw [hbPeq]; exact hTsub bP (by simp)) hCP hCPc
    (hCPk.mono subset_rfl (by push_cast; omega)) subset_union_right hAP (by rw [hbPeq]; exact hCPb)
  obtain ⟨hpairQ, hbdDQ⟩ := properBall_section hL1 hTM hh hCf hAf hDb hDbd
    (image_face_facts hmτ (hpa τ hτK) hinjτ).1 hQM (hTsub Q (by simp))
    (by rw [hbQeq]; exact hTsub bQ (by simp)) hCQ hCQc
    (hCQk.mono subset_rfl (by push_cast; omega)) subset_union_right hAQ (by rw [hbQeq]; exact hCQb)
  have hs1 : #σ - 1 = mσ + 1 := by omega
  have ht1 : #τ - 1 = mτ + 1 := by omega
  refine ⟨A, D, hAp, ⟨a₀, ha₀⟩, ⟨a₀, ha₀, hAcol⟩, hAR, hDb, hDR, hDX, ?_, hs1 ▸ hpairP,
    ht1 ▸ hpairQ, ?_⟩
  · rintro z ⟨⟨hzP, hzQ⟩, hzR⟩
    have hzS : z ∈ Sg := (hcov ⟨hzP, hzQ⟩).resolve_right hzR
    have hzC : z ∈ C := hBC (Or.inl hzS)
    have hz0 : 0 < hg z := hpos ⟨hzC, fun hzA => hzR (hAR hzA)⟩
    have hzD : z ∈ D := ⟨hCM hzC, by linarith⟩
    refine ⟨hzD, fun hzb => ?_⟩
    have := (hDbd z hzD).1 hzb
    linarith
  · rw [hs1, ht1, hbdDP, hbdDQ]
    ext z
    constructor
    · rintro ⟨⟨⟨hzD, hzP⟩, hz0⟩, ⟨-, hzQ⟩, -⟩
      rcases hcov ⟨hzP, hzQ⟩ with hzS | hzR
      · by_contra hzA
        have : 0 < hg z := hpos ⟨hBC (Or.inl hzS), hzA⟩
        rw [show hg z = 0 from hz0] at this
        exact lt_irrefl _ this
      · exact hDR.subset ⟨hzD, hzR⟩
    · intro hz
      have hz0 : hg z = 0 := hh.eq_zero_of_mem hAf hz
      have hzD : z ∈ D := ⟨hCM (hAC hz), by rw [hz0, neg_zero]⟩
      exact ⟨⟨⟨hzD, hAP hz⟩, hz0⟩, ⟨hzD, hAQ hz⟩, hz0⟩

end TopComb.HW
