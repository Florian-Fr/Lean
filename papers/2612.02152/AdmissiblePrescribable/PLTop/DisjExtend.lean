module

public import AdmissiblePrescribable.PLTop.DisjSurgery

@[expose] public section

/-!
# The extension of a middle step (Thm 6.1)

After the surgery `M : Surg S ρ₁`, let `φ = max (h ∘ g) cut` and `P = |K| ∩ {φ ≤ 0}` (inside
`upCone σ_{i+1}`, with `P ∩ σ_{i+1} = Tp(b_F)`), `A = (P ∩ {φ = 0}) ∪ Tp(b_F)`. Put
`h_ext = F' ∘ Tp⁻¹` on `Tp(b_F)` and `g` elsewhere. C4′ (`GPExtendInput`), on the faces of `K`,
extends `h_ext|_A` over `P` into `U`, taking `P \ A` into `int U`, in general position: the fixed
part is in general position by `gpOn_union_of_gpRel` (`Surg.F'_rel`: clause 3♭ of C1♭
(`SurgeryCone`), completed by C5, on the fixed part `{φ ≥ 0}`) and `h_ext` is non-degenerate on
`A` (`IsStrongGP.isPieceInjOn`, `GPRel.isPieceInjOn`, `IsPieceInjOn.comp`, `.union`).

`Ext S M gn` records the properties of the new map `gn` used afterwards.
-/

noncomputable section

open Set Filter Topology Module Finset

namespace AdmissiblePrescribable

/-- `GPOn` only depends on the values of the map on the cells. -/
private theorem gpOn_congr {m e : ℕ} {κ : Type*} {C : κ → Set (Fin m → ℝ)} {n : κ → ℕ}
    {f f' : (Fin m → ℝ) → Fin e → ℝ} {W : Set (Fin m → ℝ)} (h : GPOn C n f W)
    (hff' : ∀ k, EqOn f f' (C k)) : GPOn C n f' W := fun l k hl =>
  (h l k hl).mono (fun z hz => ⟨hz.1, hz.2.1, fun j j' => by
    rw [hff' (k j) (hz.1 j).1, hff' (k j') (hz.1 j').1]
    exact hz.2.2 j j'⟩) le_rfl

/-- `|K|` is the union of the closed faces of `K`, indexed by the faces. -/
private theorem iUnion_face_eq {N : ℕ} (K : Cx N) :
    ⋃ ρ : K.faces, face (ρ : Finset (Fin (N + 1))) = K.space := by
  rw [Cx.space_eq_biUnion_face, Set.biUnion_eq_iUnion]

namespace DisjData

namespace StepPre

variable {r d : ℕ} {D : DisjData r d} {i : ℕ} {hi : i + 1 < r}
  {g : (Fin (D.N + 1) → ℝ) → Fin d → ℝ} {δ : (Fin (D.qq i) → ℝ) → Fin d → ℝ}
  {wX wY : Fin (D.qq i) → ℝ} {AX AY : (Fin (D.qq i) → ℝ) →ᵃ[ℝ] Fin d → ℝ}
  {S : D.StepPre i hi g δ wX wY AX AY} {ρ₁ : ℝ}

/-- The properties of the new map `gn` of a middle step. -/
structure Ext (M : S.Surg ρ₁) (gn : (Fin (D.N + 1) → ℝ) → Fin d → ℝ) : Prop where
  pl : IsPLOn D.K gn
  cont : ContinuousOn gn D.K.space
  sgp : IsStrongGP D.K gn
  /-- `gn = g` off `P = |K| ∩ {max (h ∘ g) cut ≤ 0}`. -/
  eq_off : ∀ p ∈ D.K.space, 0 < max (M.h (g p)) (S.cut p) → gn p = g p
  /-- `gn = g` where `g` maps outside `int U`. -/
  agree : ∀ p ∈ D.K.space, 0 ≤ M.h (g p) → gn p = g p
  /-- `gn` and `g` map the same points into `int U`. -/
  pre : ∀ p ∈ D.K.space, M.h (gn p) < 0 ↔ M.h (g p) < 0
  /-- `gn = F' ∘ Tp⁻¹` on `Tp(b_F)`. -/
  tube : ∀ u ∈ unitCube _, M.h (S.F u) ≤ 0 → gn (S.Tp u) = M.F' u
  /-- `gn` maps `P` into `U`. -/
  maps : ∀ p ∈ D.K.space, max (M.h (g p)) (S.cut p) ≤ 0 → M.h (gn p) ≤ 0

/-- **The extension of a middle step** (C4′). -/
theorem exists_ext (hC4 : GPExtendInput d) (hg : D.StepInv i g) (M : S.Surg ρ₁) :
    ∃ gn, Ext M gn := by
  classical
  have hσK : D.σ ⟨i + 1, hi⟩ ∈ D.K.faces := D.exact.1 _
  have hCK := iUnion_face_eq D.K
  have hKpoly := isPolyhedron_space D.K
  have hgpl : TauCeti.IsPiecewiseAffineOn g D.K.space := hg.gp.1.isPiecewiseAffineOn
  have hTpinj : Function.Injective S.Tp := Function.LeftInverse.injective S.Tpinv_Tp
  have hTp_face : ∀ u ∈ unitCube _, S.Tp u ∈ face (D.σ ⟨i + 1, hi⟩) := fun u hu =>
    openFace_subset_face _ (S.Tp_sub ⟨u, hu, rfl⟩)
  have hTp_K : ∀ u ∈ unitCube _, S.Tp u ∈ D.K.space := fun u hu =>
    face_subset_space hσK (hTp_face u hu)
  have hhc : Continuous M.h := continuousOn_univ.1 M.h_pl.continuousOn
  have hFc : ContinuousOn S.F (unitCube _) :=
    hgpl.continuousOn.comp (S.Tp_pl.continuousOn.mono (subset_univ _)) hTp_K
  -- the function `φ = max (h ∘ g) cut`
  set φ : (Fin (D.N + 1) → ℝ) → ℝ := fun p => max (M.h (g p)) (S.cut p)
  have hφpl : TauCeti.IsPiecewiseAffineOn φ D.K.space :=
    (M.h_pl.comp hgpl (mapsTo_univ _ _)).max (S.cut_pl.mono (subset_univ _))
  -- the sub-ball `b_F` and its image `Tp(b_F) = σ' ∩ {φ ≤ 0}`
  set bF : Set (Fin (#(D.σ ⟨i + 1, hi⟩) - 1) → ℝ) :=
    {u | u ∈ unitCube _ ∧ M.h (S.F u) ≤ 0}
  have hcut_lt : ∀ u ∈ bF, S.cut (S.Tp u) < 0 := fun u hu =>
    (S.cut_face_lt _ (hTp_face u hu.1)).2 ⟨u, M.bF.2.1 hu, rfl⟩
  have hφT : ∀ u ∈ bF, φ (S.Tp u) ≤ 0 := fun u hu => max_le hu.2 (hcut_lt u hu).le
  have hTeq : S.Tp '' bF = face (D.σ ⟨i + 1, hi⟩) ∩ {p | φ p ≤ 0} := by
    ext p
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨hTp_face u hu.1, hφT u hu⟩
    · rintro ⟨hp, hφp⟩
      have hφp' : max (M.h (g p)) (S.cut p) ≤ 0 := hφp
      obtain ⟨u, hu, rfl⟩ := (S.cut_face_le p hp).1 (le_of_max_le_right hφp')
      exact ⟨u, ⟨hu, le_of_max_le_left hφp'⟩, rfl⟩
  -- on `Tp(b_F) ∩ {φ ≥ 0}`, `F' = F`
  have hF'eq : ∀ u ∈ bF, 0 ≤ φ (S.Tp u) → M.F' u = g (S.Tp u) := by
    intro u hu h0
    have h1 : 0 ≤ M.h (S.F u) := (le_max_iff.1 h0).resolve_right (not_le.2 (hcut_lt u hu))
    exact M.F'_frontier u hu.1 (le_antisymm hu.2 h1)
  -- `F'` and `F` map the same points into `int U`
  have hF'lt : ∀ u ∈ bF, M.h (M.F' u) < 0 ↔ M.h (S.F u) < 0 := by
    intro u hu
    have h1 := M.F'_proper.2 u hu
    rw [frontier_sublevel hhc M.U_int, M.bF.frontier_eq hhc hFc] at h1
    have h2 : M.h (M.F' u) ≤ 0 := M.F'_proper.1 hu
    exact ⟨fun h => lt_of_le_of_ne hu.2 fun he => h.ne (h1.2 ⟨hu.1, he⟩),
      fun h => lt_of_le_of_ne h2 fun he => h.ne (h1.1 he).2⟩
  -- the polyhedra
  set P := D.K.space ∩ {p | φ p ≤ 0}
  have hPpoly : IsPolyhedron P := hKpoly.inter_sublevel hφpl 0
  have hP0poly : IsPolyhedron (P ∩ {p | 0 ≤ φ p}) :=
    hPpoly.inter_superlevel (hφpl.mono inter_subset_left) 0
  have hTpoly : IsPolyhedron (S.Tp '' bF) := by
    rw [hTeq]
    exact (isPolyhedron_of_isConvexPolyhedron (isConvexPolyhedron_face _)).inter_sublevel
      (hφpl.mono (face_subset_space hσK)) 0
  have hTP : S.Tp '' bF ⊆ P := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨hTp_K u hu.1, hφT u hu⟩
  set A := P ∩ {p | 0 ≤ φ p} ∪ S.Tp '' bF
  have hAP : A ⊆ P := union_subset inter_subset_left hTP
  -- the map `h_ext`: `F' ∘ Tp⁻¹` on `Tp(b_F)`, `g` elsewhere
  set hext : (Fin (D.N + 1) → ℝ) → Fin d → ℝ :=
    (S.Tp '' bF).piecewise (fun p => M.F' (S.Tpinv p)) g with hhext
  have hext_T : ∀ u ∈ bF, hext (S.Tp u) = M.F' u := fun u hu => by
    rw [hhext, Set.piecewise_eq_of_mem _ _ _ (mem_image_of_mem _ hu), S.Tpinv_Tp]
  have hext_g : ∀ p, p ∉ S.Tp '' bF → hext p = g p := fun p hp => by
    rw [hhext, Set.piecewise_eq_of_notMem _ _ _ hp]
  have hext_eq0 : ∀ p, 0 ≤ φ p → hext p = g p := by
    intro p h0
    by_cases hp : p ∈ S.Tp '' bF
    · obtain ⟨u, hu, rfl⟩ := hp
      rw [hext_T u hu]
      exact hF'eq u hu h0
    · exact hext_g p hp
  -- the fixed part `|K| \ (P \ A) = (|K| ∩ {φ ≥ 0}) ∪ Tp(b_F)`
  have hfixed : ∀ p ∈ D.K.space, (0 ≤ φ p ∨ p ∈ S.Tp '' bF) →
      p ∈ (⋃ ρ : D.K.faces, face (ρ : Finset (Fin (D.N + 1)))) \ (P \ A) := by
    intro p hp h
    refine ⟨hCK.symm ▸ hp, fun hpPA => hpPA.2 ?_⟩
    rcases h with h | h
    · exact Or.inl ⟨hpPA.1, h⟩
    · exact Or.inr h
  have hfixed' : (⋃ ρ : D.K.faces, face (ρ : Finset (Fin (D.N + 1)))) \ (P \ A) ⊆
      S.Tp '' bF ∪ D.K.space ∩ {p | 0 ≤ φ p} := by
    rintro p ⟨hpC, hpPA⟩
    rw [hCK] at hpC
    by_cases h0 : 0 ≤ φ p
    · exact Or.inr ⟨hpC, h0⟩
    · have hpA : p ∈ A := by
        by_contra h
        exact hpPA ⟨⟨hpC, (not_le.1 h0).le⟩, h⟩
      rcases hpA with ⟨-, h0'⟩ | hT
      · exact absurd h0' h0
      · exact Or.inl hT
  -- `h_ext` is PL on the fixed part
  have hextpl : TauCeti.IsPiecewiseAffineOn hext
      ((⋃ ρ : D.K.faces, face (ρ : Finset (Fin (D.N + 1)))) \ (P \ A)) := by
    have hF'T : TauCeti.IsPiecewiseAffineOn (fun p => M.F' (S.Tpinv p)) (S.Tp '' bF) :=
      M.F'_pl.comp (S.Tpinv_pl.mono (subset_univ _)) (by
        rintro _ ⟨u, hu, rfl⟩
        rw [S.Tpinv_Tp]
        exact hu)
    refine (TauCeti.IsPiecewiseAffineOn.piecewise hTpoly (hKpoly.inter_superlevel hφpl 0) hF'T
      (hgpl.mono inter_subset_left) ?_).mono hfixed'
    rintro _ ⟨⟨u, hu, rfl⟩, -, h0⟩
    simp only [S.Tpinv_Tp]
    exact hF'eq u hu h0
  -- `h_ext` maps `A` into `U`
  have hextA : MapsTo hext A {z | M.h z ≤ 0} := by
    rintro p (⟨⟨-, hφp⟩, h0⟩ | ⟨u, hu, rfl⟩)
    · rw [mem_ofPred_eq, hext_eq0 p h0]
      exact (le_max_left _ _).trans hφp
    · rw [mem_ofPred_eq, hext_T u hu]
      exact M.F'_proper.1 hu
  -- general position of the fixed part (`Surg.F'_rel`: C1♭ clause 3♭ and C5)
  have hgpext : GPOn (fun ρ : D.K.faces => face (ρ : Finset (Fin (D.N + 1))))
      (fun ρ => #(ρ : Finset (Fin (D.N + 1))) - 1) hext
      ((⋃ ρ : D.K.faces, face (ρ : Finset (Fin (D.N + 1)))) \ (P \ A)) := by
    have hn : ∀ ρ : D.K.faces, ∀ u ∈ bF, S.Tp u ∈ face (ρ : Finset (Fin (D.N + 1))) →
        #(D.σ ⟨i + 1, hi⟩) - 1 ≤ #(ρ : Finset (Fin (D.N + 1))) - 1 := by
      intro ρ u hu hρ
      have h1 := hρ.2
      rw [(S.Tp_sub ⟨u, hu.1, rfl⟩).2] at h1
      exact Nat.sub_le_sub_right (Finset.card_le_card h1) 1
    refine (gpOn_union_of_gpRel S.Tp_pl hTpinj
      (fun p (hp : p ∈ (D.K.space \ S.Tp '' bF) ∩ {p | 0 ≤ φ p}) => hext_g p hp.1.2) hext_T hn
      (((isStrongGP_iff_gpOn D.K g).1 hg.sgp).mono (subset_univ _)) M.F'_rel).mono ?_
    intro p hp
    rcases hfixed' hp with hT | ⟨hpK, h0⟩
    · exact Or.inr hT
    · by_cases hT : p ∈ S.Tp '' bF
      · exact Or.inr hT
      · exact Or.inl ⟨⟨hpK, hT⟩, h0⟩
  -- non-degeneracy on `A`
  have hinjA : IsPieceInjOn hext A := by
    refine IsPieceInjOn.union ?_ ?_ hP0poly hTpoly
    · refine ((hg.sgp.isPieceInjOn hg.gp.1 fun ρ hρ => ?_).mono
        fun p (hp : p ∈ P ∩ {p | 0 ≤ φ p}) => hp.1.1).congr fun p hp => (hext_eq0 p hp.2).symm
      have := D.card_faces ρ hρ
      omega
    · refine ((M.F'_rel.isPieceInjOn M.bF.1 M.F'_pl ?_).comp
        (S.Tpinv_pl.mono (subset_univ _)) ?_ ?_).congr ?_
      · have := D.card_faces _ hσK
        omega
      · rintro _ ⟨u, -, rfl⟩ _ ⟨v, -, rfl⟩ huv
        simp only [S.Tpinv_Tp] at huv
        rw [huv]
      · rintro _ ⟨u, hu, rfl⟩
        rw [S.Tpinv_Tp]
        exact hu
      · rintro _ ⟨u, hu, rfl⟩
        rw [hext_T u hu, Function.comp_apply, S.Tpinv_Tp]
  -- C4′
  obtain ⟨gnew, hgnpl, hgneq, hgnP, hgnint, hgngp⟩ := hC4 (D.N + 1) D.K.faces
    (fun ρ => face (ρ : Finset (Fin (D.N + 1)))) (fun ρ => #(ρ : Finset (Fin (D.N + 1))) - 1)
    (fun ρ => isPolytopeLE_face (D.K.nonempty_of_mem _ ρ.2)) P A hPpoly (hP0poly.union hTpoly)
    hAP (hCK.symm ▸ inter_subset_left) hext hextpl {z | M.h z ≤ 0} M.U_ball hextA
  have hgn_fix : ∀ p ∈ D.K.space, (0 ≤ φ p ∨ p ∈ S.Tp '' bF) → gnew p = hext p :=
    fun p hp h => hgneq (hfixed p hp h)
  have hgn_eq0 : ∀ p ∈ D.K.space, 0 ≤ φ p → gnew p = g p := fun p hp h0 =>
    (hgn_fix p hp (Or.inl h0)).trans (hext_eq0 p h0)
  -- the new map
  refine ⟨fun p => if φ p ≤ 0 then gnew p else g p, ?_⟩
  have hK : ∀ p ∈ D.K.space, (if φ p ≤ 0 then gnew p else g p) = gnew p := by
    intro p hp
    by_cases h : φ p ≤ 0
    · exact ite_eq_left h
    · rw [ite_eq_right h, hgn_eq0 p hp (not_le.1 h).le]
  have hpl : TauCeti.IsPiecewiseAffineOn (fun p => if φ p ≤ 0 then gnew p else g p)
      D.K.space :=
    TauCeti.IsPiecewiseAffineOn.glue_le hKpoly hφpl hgnpl (hgpl.mono inter_subset_left)
      fun p hp h0 => hgn_eq0 p hp h0.ge
  refine ⟨isPLOn_of_isPiecewiseAffineOn hpl, hpl.continuousOn, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `sgp`
    refine (isStrongGP_iff_gpOn D.K _).2 (gpOn_congr (hgngp hgpext hinjA) fun ρ p hp => ?_)
    exact (hK p (face_subset_space ρ.2 hp)).symm
  · -- `eq_off`
    intro p _ hp
    exact ite_eq_right (not_le.2 hp)
  · -- `agree`
    intro p hp h0
    by_cases hφp : φ p ≤ 0
    · rw [ite_eq_left hφp]
      exact hgn_eq0 p hp (h0.trans (le_max_left _ _))
    · exact ite_eq_right hφp
  · -- `pre`
    intro p hp
    by_cases hφp : φ p ≤ 0
    · simp only [ite_eq_left hφp]
      by_cases hpA : p ∈ A
      · rcases hpA with ⟨-, h0⟩ | ⟨u, hu, rfl⟩
        · rw [hgn_eq0 p hp h0]
        · rw [hgn_fix _ hp (Or.inr ⟨u, hu, rfl⟩), hext_T u hu]
          exact hF'lt u hu
      · have h1 := hgnint ⟨⟨hp, hφp⟩, hpA⟩
        rw [M.U_int] at h1
        have h2 : φ p < 0 := lt_of_not_ge fun h => hpA (Or.inl ⟨⟨hp, hφp⟩, h⟩)
        exact iff_of_true h1 ((le_max_left _ _).trans_lt h2)
    · simp only [ite_eq_right hφp]
  · -- `tube`
    intro u hu hhu
    have hub : u ∈ bF := ⟨hu, hhu⟩
    simp only [ite_eq_left (hφT u hub)]
    rw [hgn_fix _ (hTp_K u hu) (Or.inr ⟨u, hub, rfl⟩), hext_T u hub]
  · -- `maps`
    intro p hp (hφp : φ p ≤ 0)
    simp only [ite_eq_left hφp]
    exact hgnP ⟨hp, hφp⟩

end StepPre

end DisjData

end AdmissiblePrescribable
