module

public import TopComb.PLGen.C4Aux
public import TopComb.PLGen.C5

@[expose] public section

/-!
# C4′ (`GPExtendStatement`): extension into a ball, in general position

`exists_pl_extension_into_ball d : GPExtendStatement d`. Given cells `C i`, polyhedra
`A ⊆ P ⊆ ⋃ C i`, a PL map `h` on `F = ⋃ C i \ (P \ A)` and a PL ball `U = φ(cube)` with `h(A) ⊆ U`:

1. triangulate `⋃ C i` with the cells, the convex pieces of `P` and `A`, the pieces of `h`, the
   pieces of `ψ ∘ h` (`ψ` the chart inverse, `exists_chart_pieces`) and the injectivity pieces of
   `h` on `A` as subcomplexes, and take two centroid subdivisions `L`;
2. in cube coordinates, interpolate on `L` the vertex values `ψ(h v)` (`v ∈ A`) and generic
   values in the open cube (other vertices) to `ℓ`; put `g = φ ∘ ℓ` on `P \ A` and `g = h` on `F`.

Then `g = φ ∘ ℓ` on `P` (on `A`, `ℓ = ψ ∘ h`), so `g` is PL on `P`, maps `P` into `U` and
`P \ A` into the interior. General position: a multiple point of `g` either lies in `F` (general
position of `h`) or has a point in `P \ A`; then all its values lie in `U` and, after `ψ`, its
points carry the affine maps `ℓ` (free carriers, in `P \ A`) or `ψ ∘ h` (fixed carriers, in `F`).
The relative Core Lemma at a minimal point (`relCore_at_gen`, minimality transferred from the
deduplicated family by `IsMinPt.of_pairs`) bounds the small and fixed carriers; (GP-fix) comes from
the general position of `h` on `F` (`fixed_block_bound_fintype`), (Disj) from the injectivity of
`ψ ∘ h` on shared heads (`shared_tail`).
-/

noncomputable section

open Set Finset Module Geometry

namespace TopComb.PLGen

open PLApprox (liftw)

/-- **C4′ is a theorem.** -/
theorem exists_pl_extension_into_ball (d : ℕ) : GPExtendStatement d := by
  intro M ι _ C n hC P A hP hA hAP hPC h hh U hU hhA
  classical
  set F : Set (Fin M → ℝ) := (⋃ i, C i) \ (P \ A) with hF
  have hAF : A ⊆ F := fun x hx => ⟨hPC (hAP hx), fun h' => h'.2 hx⟩
  obtain ⟨φ, hφ, hφinj, hφU, hφint⟩ := hU
  obtain ⟨ψ, hψU, hφψ, hψφ, κq, _, Qp, Bq, hQp, hQU, hQcov, hψQ⟩ :=
    exists_chart_pieces hφ hφinj hφU
  have hψinj : InjOn ψ U := fun y hy y' hy' hyy => by
    rw [← hφψ y hy, ← hφψ y' hy', hyy]
  obtain ⟨nh, Ph, Ah, hPh, hcovh, heqh⟩ := TauCeti.isPiecewiseAffineOn_iff.1 hh
  obtain ⟨np, Pp, hPp, hPeq⟩ := hP
  obtain ⟨na, Pa, hPa, hAeq⟩ := hA
  obtain ⟨nq, Pq, hPq, hqprop⟩ : ∃ (nq : ℕ) (Pq : Fin nq → Set (Fin M → ℝ)),
      (∀ r, TauCeti.IsConvexPolyhedron (Pq r)) ∧
      (IsPieceInjOn h A → A ⊆ ⋃ r, Pq r ∧ ∀ r, InjOn h (A ∩ Pq r)) := by
    by_cases hI : IsPieceInjOn h A
    · obtain ⟨nq, Pq, hPq, hAq, hinjq⟩ := hI
      exact ⟨nq, Pq, hPq, fun _ => ⟨hAq, hinjq⟩⟩
    · exact ⟨0, Fin.elim0, fun r => r.elim0, fun h' => absurd h' hI⟩
  -- the pieces of `ψ ∘ h`
  let Phq : Fin nh × κq → Set (Fin M → ℝ) := fun kr => Ph kr.1 ∩ (Ah kr.1) ⁻¹' (Qp kr.2)
  have hPhq : ∀ kr, TauCeti.IsConvexPolyhedron (Phq kr) := fun kr =>
    (hPh kr.1).inter ((hQp kr.2).preimage (Ah kr.1))
  let D : (((Fin np ⊕ Fin na) ⊕ Fin nh) ⊕ Fin nq) ⊕ (Fin nh × κq) → Set (Fin M → ℝ) :=
    Sum.elim (Sum.elim (Sum.elim (Sum.elim Pp Pa) Ph) Pq) Phq
  have hD : ∀ k, TauCeti.IsConvexPolyhedron (D k) := by
    rintro ((((k | k) | k) | k) | k)
    exacts [hPp k, hPa k, hPh k, hPq k, hPhq k]
  obtain ⟨K, hKf, hKsp, hKC, hKD⟩ := exists_triangulation_cells C (fun i => (hC i).2.1)
    (fun i => (hC i).1) D hD
  have hsubU : ∀ {k : ℕ} (Q : Fin k → Set (Fin M → ℝ)), (∀ l, IsSubOf K (Q l)) →
      IsSubOf K (⋃ l, Q l) := by
    intro k Q hQ s hs ⟨x, hxs, hx⟩
    obtain ⟨l, hl⟩ := mem_iUnion.1 hx
    exact (hQ l s hs ⟨x, hxs, hl⟩).trans (subset_iUnion Q l)
  have hKP : IsSubOf K P := by
    rw [hPeq]; exact hsubU Pp fun l => hKD (.inl (.inl (.inl (.inl l))))
  have hKA : IsSubOf K A := by
    rw [hAeq]; exact hsubU Pa fun l => hKD (.inl (.inl (.inl (.inr l))))
  -- two centroid subdivisions
  obtain ⟨L₁, hL₁f, hL₁sp, h₁⟩ := exists_centroidSub K hKf
  obtain ⟨L, hLf, hLsp, h₂⟩ := exists_centroidSub L₁ hL₁f
  have hLspace : L.space = ⋃ i, C i := hLsp.trans (hL₁sp.trans hKsp)
  have hLP : IsSubOf L P := h₂.isSubOf (h₁.isSubOf hKP)
  have hLA : IsSubOf L A := h₂.isSubOf (h₁.isSubOf hKA)
  have hLD : ∀ k, IsSubOf L (D k) := fun k => h₂.isSubOf (h₁.isSubOf (hKD k))
  have hLsub : ∀ t ∈ L.faces, convexHull ℝ (t : Set (Fin M → ℝ)) ⊆ ⋃ i, C i := fun t ht =>
    hLspace ▸ L.convexHull_subset_space ht
  have hAfull : ∀ t ∈ L.faces,
      convexHull ℝ ((t.filter (· ∈ A) : Finset (Fin M → ℝ)) : Set (Fin M → ℝ)) ⊆ A :=
    fun t ht => (h₂.full (h₁.isSubOf hKA) ht).2
  have hcarrier : ∀ x ∈ ⋃ i, C i, ∃ t ∈ L.faces, x ∈ openS t := fun x hx =>
    (SimplicialComplex.existsUnique_mem_intrinsicInterior (hLspace ▸ hx)).exists
  -- free simplices: open simplices in `P \ A`
  let freeT : Finset (Fin M → ℝ) → Prop := fun t =>
    convexHull ℝ (t : Set (Fin M → ℝ)) ⊆ P ∧ ¬ convexHull ℝ (t : Set (Fin M → ℝ)) ⊆ A
  have hfreeT : ∀ t ∈ L.faces, ∀ x ∈ openS t, (x ∈ P \ A ↔ freeT t) := by
    intro t ht x hx
    constructor
    · rintro ⟨hxP, hxA⟩
      exact ⟨hLP t ht ⟨x, hx, hxP⟩, fun hsub => hxA (hsub (intrinsicInterior_subset hx))⟩
    · rintro ⟨hP', hA'⟩
      exact ⟨hP' (intrinsicInterior_subset hx), fun hxA => hA' (hLA t ht ⟨x, hx, hxA⟩)⟩
  have hfixF : ∀ t ∈ L.faces, ¬ freeT t → openS t ⊆ F := fun t ht hnf x hx =>
    ⟨hLsub t ht (intrinsicInterior_subset hx), fun hx' => hnf ((hfreeT t ht x hx).1 hx')⟩
  -- vertices, heads, tails
  set Fs := hLf.toFinset with hFs
  set V : Finset (Fin M → ℝ) := Fs.biUnion id with hV
  have hVsub : ∀ t ∈ L.faces, t ⊆ V := fun t ht v hv =>
    mem_biUnion.2 ⟨t, hLf.mem_toFinset.2 ht, hv⟩
  have hnotfree : ∀ t ∈ L.faces, ∀ v ∈ t, ¬ FreeP A V v → v ∈ A := fun t ht v hv hnf => by
    by_contra hvA; exact hnf ⟨hVsub t ht hv, hvA⟩
  have hfreevert : ∀ t ∈ L.faces, freeT t → ∃ u ∈ t, FreeP A V u := by
    intro t ht hft
    by_contra hall
    push Not at hall
    apply hft.2
    have heq : t.filter (· ∈ A) = t := Finset.filter_true_of_mem fun v hv =>
      hnotfree t ht v hv (hall v hv)
    have := hAfull t ht
    rwa [heq] at this
  let σ := Subtype (FreeP A V)
  let yA : (Fin M → ℝ) → Fin (d + 1) → ℝ := fun v => liftw (ψ (h v)) 1
  let Hd : Finset (Fin M → ℝ) → Finset (Fin M → ℝ) := fun t => t.filter (· ∈ A)
  let Gd : Finset (Fin M → ℝ) → Finset σ := fun t => t.subtype (FreeP A V)
  have hHG : ∀ t ∈ L.faces, #(Hd t) + #(Gd t) = #t := fun t ht => card_head_tail A V (hVsub t ht)
  -- the chosen blocks of large free simplices
  have hsel : ∀ t ∈ L.faces, ∃ T ⊆ Gd t, #T = min #t (d + 1) - #(Hd t) := by
    intro t ht
    have h1 := hHG t ht
    exact exists_subset_card_eq (s := Gd t) (n := min #t (d + 1) - #(Hd t)) (by omega)
  choose! Tsel hTsub hTcard using hsel
  -- genericity 1: the chosen blocks are independent
  have hblk : ∀ t : Finset (Fin M → ℝ), ∃ O : Set (σ → Fin d → ℝ), IsOpen O ∧ Dense O ∧
      (t ∈ L.faces → ∀ p ∈ O,
        finrank ℝ ↥(Submodule.span ℝ (yA '' (Hd t : Set (Fin M → ℝ))) ⊔
          Submodule.span ℝ (RelCore.liftP p '' (Tsel t : Set σ))) =
          finrank ℝ ↥(Submodule.span ℝ (yA '' (Hd t : Set (Fin M → ℝ)))) + #(Tsel t)) := by
    intro t
    by_cases ht : t ∈ L.faces
    · have hdim : ∀ _ : Unit,
          finrank ℝ ↥(Submodule.span ℝ (yA '' (Hd t : Set (Fin M → ℝ)))) + #(Tsel t) ≤ d + 1 :=
        fun _ => by
          have h1 := RelCore.finrank_span_image_le (K := ℝ) yA (Hd t)
          have h2 := hTcard t ht
          have h3 := Submodule.finrank_le (Submodule.span ℝ (yA '' (Hd t : Set (Fin M → ℝ))))
          rw [Module.finrank_fin_fun] at h3
          omega
      obtain ⟨𝓑, _, _, _, O, hO, hOd, hgood⟩ := RelCore.relBound (κ := Unit)
        (fun _ => Submodule.span ℝ (yA '' (Hd t : Set (Fin M → ℝ)))) (fun _ => Tsel t) hdim
      exact ⟨O, hO, hOd, fun _ p hp => (hgood p hp).1 ()⟩
    · exact ⟨univ, isOpen_univ, dense_univ, fun h => absurd h ht⟩
  choose Oblk hOblk hOblkd hblkp using hblk
  -- carrier data of fixed simplices: `ψ ∘ h` is affine on them
  let hasData : Finset (Fin M → ℝ) → Prop := fun t =>
    ∃ kr, convexHull ℝ (t : Set (Fin M → ℝ)) ⊆ Phq kr
  let Gt : Finset (Fin M → ℝ) → (Fin M → ℝ) →ᵃ[ℝ] (Fin d → ℝ) := fun t =>
    if hx : hasData t then (Bq hx.choose.2).toAffineMap.comp (Ah hx.choose.1).toAffineMap
    else AffineMap.const ℝ _ 0
  have hGt : ∀ t, hasData t → ∀ z ∈ convexHull ℝ (t : Set (Fin M → ℝ)), z ∈ F →
      h z ∈ U ∧ ψ (h z) = Gt t z := by
    intro t hx z hz hzF
    have hc := hx.choose_spec hz
    have e1 : h z = Ah hx.choose.1 z := heqh _ ⟨hzF, hc.1⟩
    have hQ : h z ∈ Qp hx.choose.2 := by rw [e1]; exact hc.2
    refine ⟨hQU _ hQ, ?_⟩
    simp only [Gt, hx, ↓reduceDIte]
    rw [hψQ _ hQ, e1]
    rfl
  have hData : ∀ t ∈ L.faces, ∀ z ∈ openS t, z ∈ F → h z ∈ U → hasData t := by
    intro t ht z hz hzF hzU
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hcovh hzF)
    have e1 : h z = Ah k z := heqh k ⟨hzF, hk⟩
    obtain ⟨r, hr⟩ := mem_iUnion.1 (hQcov hzU)
    refine ⟨(k, r), hLD (.inr (k, r)) t ht ⟨z, hz, hk, ?_⟩⟩
    show Ah k z ∈ Qp r
    rw [← e1]; exact hr
  have hDataA : ∀ t ∈ L.faces, convexHull ℝ (t : Set (Fin M → ℝ)) ⊆ A → hasData t := by
    intro t ht htA
    obtain ⟨y, hy⟩ := openS_nonempty (L.nonempty_of_mem_faces ht)
    have hyA := htA (intrinsicInterior_subset hy)
    exact hData t ht y hy (hAF hyA) (hhA hyA)
  -- genericity 2: minimal points of all deduplicated carrier families
  let pairFree : Finset (Fin M → ℝ) → Submodule ℝ (Fin (d + 1) → ℝ) × Finset σ := fun t =>
    (Submodule.span ℝ (yA '' (Hd t : Set (Fin M → ℝ))), Gd t)
  let pairFix : Finset (Fin M → ℝ) → Submodule ℝ (Fin (d + 1) → ℝ) × Finset σ := fun t =>
    (Submodule.span ℝ ((fun v => liftw (Gt t v) 1) '' (t : Set (Fin M → ℝ))), ∅)
  set Pairs := ((Fs.image pairFree) ∪ (Fs.image pairFix)).filter
    fun pr => finrank ℝ pr.1 + #pr.2 ≤ d + 1 with hPairs
  have hmin : ∀ Sg : Finset (Submodule ℝ (Fin (d + 1) → ℝ) × Finset σ),
      ∃ O : Set (σ → Fin d → ℝ), IsOpen O ∧ Dense O ∧
        (Sg ⊆ Pairs → Sg.Nonempty → ∀ p ∈ O,
          RelCore.IsMinPt (fun pr : ↥Sg => pr.1.1) (fun pr : ↥Sg => pr.1.2) p) := by
    intro Sg
    by_cases hSg : Sg ⊆ Pairs ∧ Sg.Nonempty
    · have : Nonempty ↥Sg := hSg.2.coe_sort
      obtain ⟨O, hO, hOd, hgood⟩ := RelCore.exists_open_dense_isMinPt
        (fun pr : ↥Sg => pr.1.1) (fun pr : ↥Sg => pr.1.2)
        fun pr => (mem_filter.1 (hSg.1 pr.2)).2
      exact ⟨O, hO, hOd, fun _ _ => hgood⟩
    · exact ⟨univ, isOpen_univ, dense_univ, fun h1 h2 => absurd ⟨h1, h2⟩ hSg⟩
  choose Omin hOmin hOmind hOminp using hmin
  -- a generic choice in the open cube
  let Ocube : Set (σ → Fin d → ℝ) := {p | ∀ u, p u ∈ interior (unitCube d)}
  have hOcube : IsOpen Ocube := by
    have : Ocube = ⋂ u, (fun p : σ → Fin d → ℝ => p u) ⁻¹' interior (unitCube d) := by
      ext; simp [Ocube]
    rw [this]
    exact isOpen_iInter_of_finite fun u => isOpen_interior.preimage (continuous_apply u)
  have hOcne : Ocube.Nonempty := ⟨fun _ _ => 1 / 2, fun u => by
    rw [interior_unitCube]
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Ioo, true_implies]
    intro; norm_num⟩
  set O := (⋂ t ∈ Fs, Oblk t) ∩ ⋂ Sg ∈ Pairs.powerset, Omin Sg
  have hOd : Dense O := Dense.inter_of_isOpen_left
    (PLApprox.dense_biInter_finset Fs (fun t _ => hOblk t) fun t _ => hOblkd t)
    (PLApprox.dense_biInter_finset _ (fun Sg _ => hOmin Sg) fun Sg _ => hOmind Sg)
    (isOpen_biInter_finset fun t _ => hOblk t)
  obtain ⟨p, hpc, hpO⟩ := hOd.inter_open_nonempty Ocube hOcube hOcne
  -- interpolation in cube coordinates
  let val : (Fin M → ℝ) → Fin d → ℝ := fun v => if hv : FreeP A V v then p ⟨v, hv⟩ else ψ (h v)
  have : Finite L.faces := hLf.to_subtype
  obtain ⟨ℓ, -, -, hℓA⟩ := SimplicialComplex.exists_continuousOn_simplexwise_affine L
    (locallyFinite_of_finite _) val
  choose Bl hBlv hBl using hℓA
  have hℓv : ∀ t (ht : t ∈ L.faces), ∀ v ∈ t, ℓ v = val v := fun t ht v hv => by
    rw [hBl t ht (subset_convexHull ℝ _ hv), hBlv t ht hv]
  have hvalA : ∀ t ∈ L.faces, ∀ v ∈ t, v ∈ A → val v = ψ (h v) := fun t ht v hv hvA => by
    simp only [val, FreeP, hvA, not_true_eq_false, and_false, ↓reduceDIte]
  -- on `A`, `ℓ = ψ ∘ h`
  have hℓA' : ∀ t (ht : t ∈ L.faces), convexHull ℝ (t : Set (Fin M → ℝ)) ⊆ A →
      ∀ z ∈ convexHull ℝ (t : Set (Fin M → ℝ)), ℓ z = ψ (h z) := by
    intro t ht htA z hz
    have hdat := hDataA t ht htA
    have hag : EqOn (Bl t ht).toAffineMap (Gt t) (t : Set (Fin M → ℝ)) := fun v hv => by
      have hvc := subset_convexHull ℝ _ hv
      show Bl t ht v = Gt t v
      rw [hBlv t ht hv, hvalA t ht v hv (htA hvc), (hGt t hdat v hvc (hAF (htA hvc))).2]
    rw [hBl t ht hz, (hGt t hdat z hz (hAF (htA hz))).2]
    exact eqOn_convexHull_of_eqOn hag hz
  -- `ℓ` maps `P` into the cube and `P \ A` into its interior
  have hvalcube : ∀ t ∈ L.faces, convexHull ℝ (t : Set (Fin M → ℝ)) ⊆ P → ∀ v ∈ t,
      val v ∈ unitCube d := fun t ht htP v hv => by
    by_cases hfv : FreeP A V v
    · simp only [val, hfv, ↓reduceDIte]
      exact interior_subset (hpc ⟨v, hfv⟩)
    · have hvA := hnotfree t ht v hv hfv
      rw [hvalA t ht v hv hvA]
      exact hψU (hhA hvA)
  have hℓbary : ∀ t (ht : t ∈ L.faces), ∀ x ∈ openS t, ∃ w : (Fin M → ℝ) → ℝ,
      (∀ v ∈ t, 0 < w v) ∧ ∑ v ∈ t, w v = 1 ∧ ℓ x = ∑ v ∈ t, w v • val v := by
    intro t ht x hx
    obtain ⟨w, hw0, hw1, hwx⟩ := (mem_openS_iff (L.indep ht)).1 hx
    refine ⟨w, hw0, hw1, ?_⟩
    rw [hBl t ht (intrinsicInterior_subset hx), ← hwx]
    rw [show ⇑(Bl t ht) = ⇑(Bl t ht).toAffineMap from rfl, affine_sum _ t w _ hw1]
    exact Finset.sum_congr rfl fun v hv => by rw [← hBlv t ht hv]; rfl
  have hcubeconv : Convex ℝ (unitCube d) := convex_Icc 0 1
  have hℓcube : ∀ x ∈ P, ℓ x ∈ unitCube d := by
    intro x hx
    obtain ⟨t, ht, hxt⟩ := hcarrier x (hPC hx)
    obtain ⟨w, hw0, hw1, hℓx⟩ := hℓbary t ht x hxt
    rw [hℓx]
    exact hcubeconv.sum_mem (fun v hv => (hw0 v hv).le) hw1
      (hvalcube t ht (hLP t ht ⟨x, hxt, hx⟩))
  have hℓint : ∀ x ∈ P \ A, ℓ x ∈ interior (unitCube d) := by
    intro x hx
    obtain ⟨t, ht, hxt⟩ := hcarrier x (hPC hx.1)
    have hft := (hfreeT t ht x hxt).1 hx
    obtain ⟨u, hu, hfu⟩ := hfreevert t ht hft
    obtain ⟨w, hw0, hw1, hℓx⟩ := hℓbary t ht x hxt
    rw [hℓx]
    refine sum_mem_interior_of_pos hcubeconv (fun v hv => (hw0 v hv).le) hw1
      (hvalcube t ht hft.1) hu (hw0 u hu) ?_
    simp only [val, hfu, ↓reduceDIte]
    exact hpc ⟨u, hfu⟩
  have hℓψ : ∀ x ∈ A, ℓ x = ψ (h x) := fun x hx => by
    obtain ⟨t, ht, hxt⟩ := hcarrier x (hPC (hAP hx))
    exact hℓA' t ht (hLA t ht ⟨x, hxt, hx⟩) x (intrinsicInterior_subset hxt)
  -- the new map
  set g : (Fin M → ℝ) → Fin d → ℝ := fun x => if x ∈ P \ A then φ (ℓ x) else h x with hg
  have hgP : EqOn g (φ ∘ ℓ) P := fun x hx => by
    by_cases hxA : x ∈ A
    · have : x ∉ P \ A := fun h' => h'.2 hxA
      simp only [hg, this, ↓reduceIte, Function.comp_apply]
      rw [hℓψ x hxA, hφψ _ (hhA hxA)]
    · have : x ∈ P \ A := ⟨hx, hxA⟩
      simp only [hg, this, ↓reduceIte, Function.comp_apply]
  have hgF : EqOn g h F := fun x hx => by
    simp only [hg, hx.2, ↓reduceIte]
  have hgU : MapsTo g P U := fun x hx => by
    rw [hgP hx, Function.comp_apply, ← hφU]
    exact ⟨_, hℓcube x hx, rfl⟩
  have hgint : MapsTo g (P \ A) (interior U) := fun x hx => by
    simp only [hg, hx, ↓reduceIte]
    rw [← hφint]
    exact ⟨_, hℓint x hx, rfl⟩
  refine ⟨g, ?_, hgF, hgU, hgint, fun hgpF hinjA => ?_⟩
  · -- piecewise affine on `P`
    have hℓPL : TauCeti.IsPiecewiseAffineOn ℓ P := by
      refine TauCeti.isPiecewiseAffineOn_of_finite (ι := L.faces)
        (C := fun t => convexHull ℝ ((t : Finset (Fin M → ℝ)) : Set (Fin M → ℝ)))
        (A := fun t => Bl t.1 t.2) (fun t => (L.indep t.2).isConvexPolyhedron_convexHull)
        (fun x hx => ?_) fun t x hx => hBl t.1 t.2 hx.2
      obtain ⟨t, ht, hxt⟩ := hcarrier x (hPC hx)
      exact mem_iUnion.2 ⟨⟨t, ht⟩, intrinsicInterior_subset hxt⟩
    exact (hφ.comp hℓPL hℓcube).congr hgP
  /- general position -/
  obtain ⟨hAq, hinjq⟩ := hqprop hinjA
  have hKinj : ∀ s ∈ K.faces, convexHull ℝ (s : Set (Fin M → ℝ)) ⊆ A →
      InjOn h (convexHull ℝ (s : Set (Fin M → ℝ))) := by
    intro s hs hsA
    obtain ⟨y, hy⟩ := openS_nonempty (K.nonempty_of_mem_faces hs)
    obtain ⟨r, hr⟩ := mem_iUnion.1 (hAq (hsA (intrinsicInterior_subset hy)))
    have hsr := hKD (.inl (.inr r)) s hs ⟨y, hy, hr⟩
    exact (hinjq r).mono fun x hx => (⟨hsA hx, hsr hx⟩ : x ∈ A ∩ Pq r)
  have hψhinj : ∀ S ⊆ A, InjOn h S → InjOn (fun x => ψ (h x)) S := fun S hSA hS =>
    hψinj.comp hS fun x hx => hhA (hSA hx)
  have hLinj : ∀ t ∈ L.faces, convexHull ℝ (t : Set (Fin M → ℝ)) ⊆ A →
      InjOn h (convexHull ℝ (t : Set (Fin M → ℝ))) := fun t ht htA => by
    obtain ⟨s₀, hs₀, hts, hots⟩ := h₁.hull₂ h₂ ht
    obtain ⟨y, hy⟩ := openS_nonempty (L.nonempty_of_mem_faces ht)
    have hs₀A := hKA s₀ hs₀ ⟨y, hots hy, htA (intrinsicInterior_subset hy)⟩
    exact (hKinj s₀ hs₀ hs₀A).mono hts
  have hHface : ∀ t ∈ L.faces, (Hd t).Nonempty → Hd t ∈ L.faces := fun t ht hne =>
    L.down_closed ht (filter_subset _ _) hne
  -- `ψ ∘ h` is affine on heads
  have hheadAff : ∀ t ∈ L.faces, EqOn (fun x => ψ (h x)) (Gt (Hd t))
      (convexHull ℝ (Hd t : Set (Fin M → ℝ))) := by
    intro t ht x hx
    rcases (Hd t).eq_empty_or_nonempty with he | hne
    · rw [he, coe_empty, convexHull_empty] at hx; exact hx.elim
    exact (hGt _ (hDataA _ (hHface t ht hne) (hAfull t ht)) x hx (hAF (hAfull t ht hx))).2
  -- heads are independent
  have hindH : ∀ t ∈ L.faces, LinearIndependent ℝ fun v : ↥(Hd t) => yA v := by
    intro t ht
    rcases (Hd t).eq_empty_or_nonempty with he | hne
    · have : IsEmpty ↥(Hd t) := by rw [he]; infer_instance
      exact linearIndependent_empty_type
    have hf := hHface t ht hne
    have hfA := hAfull t ht
    have hinj := hψhinj _ hfA (hLinj _ hf hfA)
    have hli := linearIndependent_lift (L.indep hf) (A := Gt (Hd t)) (by
      rw [Subtype.range_coe]
      intro x hx x' hx' hxx'
      apply hinj hx hx'
      rw [hheadAff t ht hx, hheadAff t ht hx']; exact hxx')
    have he : (fun v : ↥(Hd t) => yA v) = fun v : ↥(Hd t) => liftw (Gt (Hd t) (v : _)) 1 :=
      funext fun v => by
        exact congrArg (liftw · 1) (hheadAff t ht (subset_convexHull ℝ _ v.2))
    rw [he]; exact hli
  have hfinH : ∀ t ∈ L.faces,
      finrank ℝ ↥(Submodule.span ℝ (yA '' (Hd t : Set (Fin M → ℝ)))) = #(Hd t) := fun t ht => by
    have := finrank_span_eq_card (hindH t ht)
    rw [Fintype.card_coe] at this
    rwa [show Set.range (fun v : ↥(Hd t) => yA v) = yA '' (Hd t : Set (Fin M → ℝ)) by
      ext; simp] at this
  have hcardH : ∀ t ∈ L.faces, #(Hd t) ≤ d + 1 := fun t ht => by
    have := (hindH t ht).fintype_card_le_finrank
    simpa [Module.finrank_fin_fun] using this
  -- (Disj): shared tails
  have hdisjL : ∀ t ∈ L.faces, ∀ t' ∈ L.faces, Gd t = Gd t' → (Gd t).Nonempty →
      InjOn (fun x => ψ (h x)) (convexHull ℝ ((Hd t ∪ Hd t' : Finset (Fin M → ℝ)) :
        Set (Fin M → ℝ))) := by
    intro t ht t' ht' hG hGne
    have hG' : t.filter (· ∉ A) = t'.filter (· ∉ A) := by
      rw [filter_notMem_eq_map A V (hVsub t ht), filter_notMem_eq_map A V (hVsub t' ht')]
      exact congrArg (Finset.map _) hG
    have hGne' : (t.filter (· ∉ A)).Nonempty := by
      rw [filter_notMem_eq_map A V (hVsub t ht)]; exact hGne.map
    have key : ∀ {t t' : Finset (Fin M → ℝ)}, t ∈ L.faces → t' ∈ L.faces →
        t.filter (· ∉ A) = t'.filter (· ∉ A) → (t.filter (· ∉ A)).Nonempty →
        (t.filter (· ∈ A)).Nonempty →
        InjOn (fun x => ψ (h x)) (convexHull ℝ ((t.filter (· ∈ A) ∪ t'.filter (· ∈ A) :
          Finset (Fin M → ℝ)) : Set (Fin M → ℝ))) := by
      intro t t' ht ht' hG hGne hH
      obtain ⟨s₀, hs₀, hs₀A, hH1, hH2⟩ := shared_tail h₁ h₂ hKA ht ht' hG hGne hH
      refine (hψhinj _ hs₀A (hKinj s₀ hs₀ hs₀A)).mono
        (convexHull_min ?_ (convex_convexHull ℝ _))
      rw [coe_union]
      exact union_subset hH1 hH2
    rcases (t.filter (· ∈ A)).eq_empty_or_nonempty with hH | hH
    · rcases (t'.filter (· ∈ A)).eq_empty_or_nonempty with hH' | hH'
      · show InjOn _ (convexHull ℝ ((t.filter (· ∈ A) ∪ t'.filter (· ∈ A) :
          Finset (Fin M → ℝ)) : Set (Fin M → ℝ)))
        rw [hH, hH', Finset.union_empty, Finset.coe_empty, convexHull_empty]
        exact Set.injOn_empty _
      · show InjOn _ (convexHull ℝ ((t.filter (· ∈ A) ∪ t'.filter (· ∈ A) :
          Finset (Fin M → ℝ)) : Set (Fin M → ℝ)))
        rw [Finset.union_comm]
        exact key ht' ht hG'.symm (hG' ▸ hGne') hH'
    · exact key ht ht' hG' hGne' hH
  have hpblk : ∀ t ∈ L.faces, p ∈ Oblk t := fun t ht =>
    Set.mem_iInter₂.1 hpO.1 t (hLf.mem_toFinset.2 ht)
  have hCsub : ∀ i, IsSubOf L (C i) := fun i => h₂.isSubOf (h₁.isSubOf (hKC i))
  -- the multiple points
  intro m kk hm
  set T := Fintype.piFinset fun _ : Fin m => Fs
  let Pc : (Fin m → Finset (Fin M → ℝ)) → Set (Fin m → Fin M → ℝ) := fun τ =>
    {z | (∀ j, z j ∈ openS (τ j) ∧ z j ∈ C (kk j) ∧ g (z j) ∈ U) ∧ Function.Injective z ∧
      ∀ j l, g (z j) = g (z l)}
  have hcover : multiSet C g univ kk ⊆
      multiSet C h F kk ∪ ⋃ τ ∈ (T : Set (Fin m → Finset (Fin M → ℝ))), Pc τ := by
    intro z hz
    have hzC : ∀ j, z j ∈ ⋃ i, C i := fun j => mem_iUnion.2 ⟨kk j, (hz.1 j).1⟩
    by_cases hall : ∀ j, z j ∈ F
    · left
      exact ⟨fun j => ⟨(hz.1 j).1, hall j⟩, hz.2.1, fun j l => by
        rw [← hgF (hall j), ← hgF (hall l)]; exact hz.2.2 j l⟩
    · right
      push Not at hall
      obtain ⟨j₀, hj₀⟩ := hall
      have hj₀PA : z j₀ ∈ P \ A := by
        by_contra hne; exact hj₀ ⟨hzC j₀, hne⟩
      have hgU' : ∀ j, g (z j) ∈ U := fun j => by
        rw [hz.2.2 j j₀]; exact interior_subset (hgint hj₀PA)
      have hcar : ∀ j, ∃ t, t ∈ L.faces ∧ z j ∈ openS t := fun j => hcarrier _ (hzC j)
      choose τ hτ hzτ using hcar
      refine mem_iUnion₂.2 ⟨τ, Fintype.mem_piFinset.2 fun j => hLf.mem_toFinset.2 (hτ j), ?_⟩
      exact ⟨fun j => ⟨hzτ j, (hz.1 j).1, hgU' j⟩, hz.2.1, hz.2.2⟩
  refine ((hgpF m kk hm).union (DimLE.biUnion T.finite_toSet fun τ hτT => ?_)).mono hcover le_rfl
  have hτ : ∀ j, τ j ∈ L.faces := fun j =>
    hLf.mem_toFinset.1 (Fintype.mem_piFinset.1 (mem_coe.1 hτT) j)
  rcases (Pc τ).eq_empty_or_nonempty with hPe | ⟨z, hz⟩
  · rw [hPe]; exact dimLE_empty _
  have hτC : ∀ j, convexHull ℝ (τ j : Set (Fin M → ℝ)) ⊆ C (kk j) := fun j =>
    hCsub _ _ (hτ j) ⟨z j, (hz.1 j).1, (hz.1 j).2.1⟩
  have hcard : ∀ j, #(τ j) ≤ n (kk j) + 1 := fun j =>
    card_le_of_cell (L.indep (hτ j)) (hC (kk j)).2.2 (hτC j)
  have hzF : ∀ j, ¬ freeT (τ j) → z j ∈ F := fun j hj => hfixF _ (hτ j) hj (hz.1 j).1
  have hdat : ∀ j, ¬ freeT (τ j) → hasData (τ j) := fun j hj =>
    hData _ (hτ j) _ (hz.1 j).1 (hzF j hj) (by rw [← hgF (hzF j hj)]; exact (hz.1 j).2.2)
  -- the maps of the carriers, after `ψ`
  let g' : Fin m → (Fin M → ℝ) → Fin d → ℝ := fun j => if freeT (τ j) then ℓ else Gt (τ j)
  let AffG : Fin m → (Fin M → ℝ) →ᵃ[ℝ] (Fin d → ℝ) := fun j =>
    if freeT (τ j) then (Bl (τ j) (hτ j)).toAffineMap else Gt (τ j)
  have hAffG : ∀ j, EqOn (g' j) (AffG j) (convexHull ℝ (τ j : Set (Fin M → ℝ))) :=
    fun j x hx => by
      by_cases hj : freeT (τ j)
      · simp only [g', AffG, hj, ↓reduceIte]; exact hBl _ _ hx
      · simp only [g', AffG, hj, ↓reduceIte]
  have hψg : ∀ z' ∈ Pc τ, ∀ j, ψ (g (z' j)) = g' j (z' j) := by
    intro z' hz' j
    by_cases hj : freeT (τ j)
    · have hPA := (hfreeT _ (hτ j) _ (hz'.1 j).1).2 hj
      have e : g (z' j) = φ (ℓ (z' j)) := by simp only [hg, hPA, ↓reduceIte]
      simp only [g', hj, ↓reduceIte]
      rw [e]
      exact hψφ _ (hℓcube _ hPA.1)
    · have hF' := hfixF _ (hτ j) hj (hz'.1 j).1
      simp only [g', hj, ↓reduceIte]
      rw [hgF hF']
      exact (hGt _ (hdat j hj) _ (intrinsicInterior_subset (hz'.1 j).1) hF').2
  have hg'eq : ∀ j l, g' j (z j) = g' l (z l) := fun j l => by
    rw [← hψg z hz j, ← hψg z hz l, hz.2.2 j l]
  set X : Fin m → (Fin M → ℝ) → Fin (d + 1) → ℝ := fun j v => liftw (g' j v) 1 with hX
  have hXfree : ∀ j, freeT (τ j) → ∀ v ∈ τ j, g' j v = val v := fun j hj v hv => by
    simp only [g', hj, ↓reduceIte]; exact hℓv _ (hτ j) v hv
  have hXfix : ∀ j, ¬ freeT (τ j) → ∀ v, g' j v = Gt (τ j) v := fun j hj v => by
    simp only [g', hj, ↓reduceIte]
  have hXA : ∀ j, freeT (τ j) → ∀ v ∈ Hd (τ j), X j v = yA v := fun j hj v hv => by
    have hv' := mem_filter.1 hv
    simp only [hX, yA]
    rw [hXfree j hj v hv'.1, hvalA _ (hτ j) v hv'.1 hv'.2]
  have hXG : ∀ j, freeT (τ j) → ∀ u ∈ Gd (τ j), X j u = RelCore.liftP p u := fun j hj u hu => by
    have hu' := mem_subtype.1 hu
    simp only [hX]
    rw [hXfree j hj u hu']
    simp only [RelCore.liftP, val, u.2, ↓reduceDIte]
    rfl
  have hspanfree : ∀ j, freeT (τ j) → Submodule.span ℝ (X j '' (τ j : Set (Fin M → ℝ))) =
      Submodule.span ℝ (yA '' (Hd (τ j) : Set (Fin M → ℝ))) ⊔
        Submodule.span ℝ (RelCore.liftP p '' (Gd (τ j) : Set σ)) := fun j hj => by
    rw [image_head_tail A V (hVsub _ (hτ j)) (X j), Submodule.span_union]
    congr 2
    · exact Set.image_congr fun v hv => hXA j hj v hv
    · exact Set.image_congr fun u hu => hXG j hj u hu
  -- the independent parts of the carriers
  have hbasis : ∀ j, ∃ c ⊆ τ j, LinearIndependent ℝ (fun v : ↥c => X j v) ∧
      #c = finrank ℝ ↥(Submodule.span ℝ (X j '' (τ j : Set (Fin M → ℝ)))) := fun j =>
    exists_indep_subset (τ j) (X j)
  choose Bs hBs hBsind hBscard using hbasis
  let Cf : Finset (Fin M → ℝ) → Finset (Fin M → ℝ) := fun t =>
    Hd t ∪ (Tsel t).map (Function.Embedding.subtype (FreeP A V))
  have hCfsub : ∀ t ∈ L.faces, Cf t ⊆ t := fun t ht => by
    refine union_subset (filter_subset _ _) fun v hv => ?_
    obtain ⟨u, hu, rfl⟩ := mem_map.1 hv
    exact mem_subtype.1 (hTsub t ht hu)
  have hCfcard : ∀ t ∈ L.faces, #(Cf t) = min #t (d + 1) := fun t ht => by
    rw [card_union_of_disjoint, card_map, hTcard t ht]
    · have := hcardH t ht
      have := hHG t ht
      omega
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨u, -, rfl⟩ := mem_map.1 hv'
    exact u.2.2 (mem_filter.1 hv).2
  let Cs : Fin m → Finset (Fin M → ℝ) := fun j => if freeT (τ j) then Cf (τ j) else Bs j
  have hCs : ∀ j, Cs j ⊆ τ j := fun j => by
    by_cases hj : freeT (τ j)
    · simp only [Cs, hj, ↓reduceIte]; exact hCfsub _ (hτ j)
    · simp only [Cs, hj, ↓reduceIte]; exact hBs j
  have hliCs : ∀ j, LinearIndependent ℝ fun v : ↥(Cs j) => X j v := fun j => by
    by_cases hj : freeT (τ j)
    · rw [show Cs j = Cf (τ j) by simp only [Cs, hj, ↓reduceIte]]
      rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_coe]
      have hr : Set.range (fun v : ↥(Cf (τ j)) => X j v) =
          yA '' (Hd (τ j) : Set (Fin M → ℝ)) ∪ RelCore.liftP p '' (Tsel (τ j) : Set σ) := by
        apply Set.Subset.antisymm
        · rintro _ ⟨⟨v, hv⟩, rfl⟩
          rcases Finset.mem_union.1 hv with hv | hv
          · exact Or.inl ⟨v, hv, (hXA j hj v hv).symm⟩
          · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hv
            exact Or.inr ⟨u, hu, (hXG j hj u (hTsub _ (hτ j) hu)).symm⟩
        · rintro _ (⟨v, hv, rfl⟩ | ⟨u, hu, rfl⟩)
          · exact ⟨⟨v, Finset.mem_union_left _ hv⟩, hXA j hj v hv⟩
          · exact ⟨⟨u, Finset.mem_union_right _ (Finset.mem_map_of_mem _ hu)⟩,
              hXG j hj u (hTsub _ (hτ j) hu)⟩
      rw [hr, Submodule.span_union, hblkp _ (hτ j) p (hpblk _ (hτ j)), hfinH _ (hτ j),
        hCfcard _ (hτ j), hTcard _ (hτ j)]
      have := hcardH _ (hτ j)
      have := hHG _ (hτ j)
      omega
    · rw [show Cs j = Bs j by simp only [Cs, hj, ↓reduceIte]]; exact hBsind j
  -- positions: fixed or small carriers
  set S := univ.filter fun j : Fin m => ¬ freeT (τ j) ∨ #(τ j) ≤ d + 1 with hS
  have hSfree : ∀ j ∈ S, freeT (τ j) → #(τ j) ≤ d + 1 := fun j hj hf => by
    rcases (mem_filter.1 hj).2 with h' | h'
    · exact absurd hf h'
    · exact h'
  have hnS : ∀ j ∉ S, freeT (τ j) ∧ d + 1 < #(τ j) := fun j hj => by
    have h' : ¬(¬ freeT (τ j) ∨ #(τ j) ≤ d + 1) := fun h' =>
      hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)
    push Not at h'
    exact h'
  have hCfeq : ∀ j, freeT (τ j) → #(τ j) ≤ d + 1 → Cs j = τ j := fun j hj hsm => by
    simp only [Cs, hj, ↓reduceIte]
    exact eq_of_subset_of_card_le (hCfsub _ (hτ j)) (by rw [hCfcard _ (hτ j)]; omega)
  -- small free carriers are injective
  have hsame : ∀ j l, freeT (τ j) → #(τ j) ≤ d + 1 → τ j = τ l → j = l := by
    intro j l hj hsm hjl
    have hl : freeT (τ l) := hjl ▸ hj
    have hli : LinearIndependent ℝ fun v : ↥(τ j) => liftw (ℓ v) 1 := by
      have e : (fun v : ↥(τ j) => X j v) = fun v : ↥(τ j) => liftw (ℓ v) 1 :=
        funext fun v => by simp only [hX, g', hj, ↓reduceIte]
      rw [← e]
      have := hliCs j
      rwa [hCfeq j hj hsm] at this
    have hval : ℓ (z j) = ℓ (z l) := by
      have := hg'eq j l
      simp only [g', hj, hl, ↓reduceIte] at this
      exact this
    have hzl : z l ∈ openS (τ j) := hjl ▸ (hz.1 l).1
    exact hz.2.1 (eq_of_mem_openS_of_indep (K := L) (hτ j) (Bl (τ j) (hτ j)).toAffineMap
      (hBl _ _) hli (hz.1 j).1 hzl hval)
  -- fibres and counts
  let fibS : Fin m → ℕ := fun j => if freeT (τ j) then 0 else
    #(τ j) - finrank ℝ ↥(Submodule.span ℝ (X j '' (τ j : Set (Fin M → ℝ))))
  have hecount : ∀ j ∈ S, #(τ j \ Cs j) = fibS j := fun j hj => by
    by_cases hf : freeT (τ j)
    · rw [hCfeq j hf (hSfree j hj hf), Finset.sdiff_self, Finset.card_empty]
      simp only [fibS, hf, ↓reduceIte]
    · rw [show Cs j = Bs j by simp only [Cs, hf, ↓reduceIte], card_sdiff_of_subset (hBs j),
        hBscard j]
      simp only [fibS, hf, ↓reduceIte]
  have hecountS : ∀ j ∉ S, (#(τ j \ Cs j) : ℤ) ≤ n (kk j) - d := fun j hj => by
    obtain ⟨hf, hlg⟩ := hnS j hj
    rw [show Cs j = Cf (τ j) by simp only [Cs, hf, ↓reduceIte],
      card_sdiff_of_subset (hCfsub _ (hτ j)), hCfcard _ (hτ j), min_eq_right hlg.le]
    have := hcard j
    omega
  have hfreeG : ∀ j, freeT (τ j) → (Gd (τ j)).Nonempty := fun j hj => by
    obtain ⟨u, hu, hfu⟩ := hfreevert _ (hτ j) hj
    exact ⟨⟨u, hfu⟩, mem_subtype.2 hu⟩
  have hXGt : ∀ j, ¬ freeT (τ j) → X j = fun v => liftw (Gt (τ j) v) 1 := fun j hj =>
    funext fun v => by simp only [hX, hXfix j hj v]
  -- the bound on the small and fixed carriers (RCL)
  have hW : (finrank ℝ ↥(⨅ j ∈ S, Submodule.span ℝ (X j '' (τ j : Set (Fin M → ℝ)))) : ℤ) ≤
      ∑ j ∈ S, (n (kk j) : ℤ) + 1 + d - #S * d - ∑ j ∈ S, (fibS j : ℤ) := by
    rcases S.eq_empty_or_nonempty with hSe | hSne
    · have htop : (⨅ j ∈ S, Submodule.span ℝ (X j '' (τ j : Set (Fin M → ℝ)))) = ⊤ := by
        rw [hSe]; simp
      rw [htop, finrank_top, Module.finrank_fin_fun, hSe]
      simp
    have : Nonempty ↥S := hSne.coe_sort
    let yT : Fin m × (Fin M → ℝ) → Fin (d + 1) → ℝ := fun jv => X jv.1 jv.2
    let HdS : Fin m → Finset (Fin M → ℝ) := fun j => if freeT (τ j) then Hd (τ j) else τ j
    let Hk : ↥S → Finset (Fin m × (Fin M → ℝ)) := fun j => (HdS j).map (tag j.1)
    let Gk : ↥S → Finset σ := fun j => if freeT (τ j) then Gd (τ j) else ∅
    have hHdSfree : ∀ j, freeT (τ j) → HdS j = Hd (τ j) := fun j hj => by
      simp only [HdS, hj, ↓reduceIte]
    have hHdSfix : ∀ j, ¬ freeT (τ j) → HdS j = τ j := fun j hj => by
      simp only [HdS, hj, ↓reduceIte]
    have hHkfree : ∀ j : ↥S, freeT (τ j) → Hk j = (Hd (τ j)).map (tag j.1) := fun j hj => by
      simp only [Hk, hHdSfree j hj]
    have hHkfix : ∀ j : ↥S, ¬ freeT (τ j) → Hk j = (τ j).map (tag j.1) := fun j hj => by
      simp only [Hk, hHdSfix j hj]
    have hGkfree : ∀ j : ↥S, freeT (τ j) → Gk j = Gd (τ j) := fun j hj => by
      simp only [Gk, hj, ↓reduceIte]
    have hGkfix : ∀ j : ↥S, ¬ freeT (τ j) → Gk j = ∅ := fun j hj => by
      simp only [Gk, hj, ↓reduceIte]
    have hhead : ∀ j : ↥S, RelCore.headSp yT Hk j =
        Submodule.span ℝ (X j '' (HdS j : Set (Fin M → ℝ))) := fun j =>
      span_image_map_tag yT j.1 (HdS j)
    have hheadfree : ∀ j : ↥S, freeT (τ j) → RelCore.headSp yT Hk j =
        Submodule.span ℝ (yA '' (Hd (τ j) : Set (Fin M → ℝ))) := fun j hj => by
      rw [hhead, hHdSfree j hj]
      congr 1
      exact Set.image_congr fun v hv => hXA j hj v hv
    have hheadfix : ∀ j : ↥S, ¬ freeT (τ j) → RelCore.headSp yT Hk j =
        Submodule.span ℝ (X j '' (τ j : Set (Fin M → ℝ))) := fun j hj => by
      rw [hhead, hHdSfix j hj]
    have hfibfree : ∀ j : ↥S, freeT (τ j) → RelCore.fib yT Hk j = 0 := fun j hj => by
      show #(Hk j) - finrank ℝ ↥(RelCore.headSp yT Hk j) = 0
      rw [hheadfree j hj, hfinH _ (hτ j), hHkfree j hj, card_map, Nat.sub_self]
    have hfibfix : ∀ j : ↥S, ¬ freeT (τ j) → RelCore.fib yT Hk j =
        #(τ j) - finrank ℝ ↥(Submodule.span ℝ (X j '' (τ j : Set (Fin M → ℝ)))) := fun j hj => by
      show #(Hk j) - finrank ℝ ↥(RelCore.headSp yT Hk j) = _
      rw [hheadfix j hj, hHkfix j hj, card_map]
    have hfibS : ∀ j : ↥S, RelCore.fib yT Hk j = fibS j := fun j => by
      by_cases hj : freeT (τ j)
      · rw [hfibfree j hj]; simp only [fibS, hj, ↓reduceIte]
      · rw [hfibfix j hj]; simp only [fibS, hj, ↓reduceIte]
    -- the dimension condition
    have hdimS : ∀ j : ↥S, finrank ℝ (RelCore.headSp yT Hk j) + #(Gk j) ≤ d + 1 := fun j => by
      by_cases hj : freeT (τ j)
      · rw [hheadfree j hj, hGkfree j hj, hfinH _ (hτ j), hHG _ (hτ j)]
        exact hSfree j j.2 hj
      · rw [hGkfix j hj, Finset.card_empty, add_zero]
        have := Submodule.finrank_le (RelCore.headSp yT Hk j)
        rwa [Module.finrank_fin_fun] at this
    -- minimality, from the deduplicated family
    let pr : ↥S → Submodule ℝ (Fin (d + 1) → ℝ) × Finset σ := fun j =>
      (RelCore.headSp yT Hk j, Gk j)
    set Sg := Finset.univ.image pr with hSg
    have hpr : ∀ j : ↥S, pr j ∈ Pairs := fun j => by
      refine mem_filter.2 ⟨?_, hdimS j⟩
      have hτF : τ j ∈ Fs := hLf.mem_toFinset.2 (hτ j)
      by_cases hj : freeT (τ j)
      · refine Finset.mem_union_left _ (mem_image.2 ⟨τ j, hτF, ?_⟩)
        simp only [pairFree, pr]
        rw [hheadfree j hj, hGkfree j hj]
      · refine Finset.mem_union_right _ (mem_image.2 ⟨τ j, hτF, ?_⟩)
        simp only [pairFix, pr]
        rw [hheadfix j hj, hGkfix j hj, hXGt j hj]
    have hSgsub : Sg ⊆ Pairs := fun x hx => by
      obtain ⟨j, -, rfl⟩ := mem_image.1 hx
      exact hpr j
    have hSgne : Sg.Nonempty := Finset.univ_nonempty.image pr
    have hpmin : p ∈ Omin Sg := Set.mem_iInter₂.1 hpO.2 Sg (Finset.mem_powerset.2 hSgsub)
    have hp : RelCore.IsMinPt (RelCore.headSp yT Hk) Gk p :=
      RelCore.IsMinPt.of_pairs (V' := fun x : ↥Sg => x.1.1) (G' := fun x : ↥Sg => x.1.2)
        (fun j => ⟨⟨pr j, mem_image_of_mem pr (Finset.mem_univ j)⟩, rfl, rfl⟩)
        (fun x => by
          obtain ⟨j, -, hj⟩ := mem_image.1 x.2
          exact ⟨j, by rw [← hj], by rw [← hj]⟩)
        (hOminp Sg hSgsub hSgne p hpmin)
    -- the hypotheses of the RCL
    have hcell : ∀ j : ↥S, #(Hk j) + #(Gk j) ≤ n (kk j) + 1 := fun j => by
      by_cases hj : freeT (τ j)
      · rw [hHkfree j hj, card_map, hGkfree j hj, hHG _ (hτ j)]; exact hcard j
      · rw [hHkfix j hj, card_map, hGkfix j hj, Finset.card_empty, add_zero]; exact hcard j
    have hind : ∀ j : ↥S, (Gk j).Nonempty → LinearIndependent ℝ fun i : ↥(Hk j) => yT i := by
      intro j hne
      have hj : freeT (τ j) := by
        by_contra hj; rw [hGkfix j hj] at hne; exact Finset.not_nonempty_empty hne
      rw [hHkfree j hj]
      refine linearIndependent_map_tag yT j.1 _ ?_
      have e : (fun v : ↥(Hd (τ j)) => yT (j.1, v)) = fun v : ↥(Hd (τ j)) => yA v :=
        funext fun v => hXA j hj v v.2
      rw [e]; exact hindH _ (hτ j)
    have hinjS : ∀ j j' : ↥S, Hk j = Hk j' → Gk j = Gk j' → j = j' := by
      intro j j' hH hG
      rcases (Hk j).eq_empty_or_nonempty with he | ⟨i, hi⟩
      · have hfree : ∀ j : ↥S, Hk j = ∅ → freeT (τ j) ∧ Hd (τ j) = ∅ := fun j he => by
          by_cases hj : freeT (τ j)
          · rw [hHkfree j hj, Finset.map_eq_empty] at he; exact ⟨hj, he⟩
          · rw [hHkfix j hj, Finset.map_eq_empty] at he
            exact absurd he (L.nonempty_of_mem_faces (hτ j)).ne_empty
        obtain ⟨hj, hj0⟩ := hfree j he
        obtain ⟨hj', hj0'⟩ := hfree j' (hH ▸ he)
        rw [hGkfree j hj, hGkfree j' hj'] at hG
        have htt := eq_of_head_tail A V (hVsub _ (hτ j)) (hVsub _ (hτ j'))
          (hj0.trans hj0'.symm) hG
        exact Subtype.ext (hsame j j' hj (hSfree j j.2 hj) htt)
      · have h1 : i.1 = j.1 := fst_of_mem_map_tag (s := HdS j) hi
        have hi' : i ∈ Hk j' := hH ▸ hi
        have h2 : i.1 = j'.1 := fst_of_mem_map_tag (s := HdS j') hi'
        exact Subtype.ext (h1.symm.trans h2)
    have hdisjS : ∀ j j' : ↥S, Gk j = Gk j' → (Gk j).Nonempty → Hk j ≠ Hk j' →
        Disjoint (RelCore.openCone yT (Hk j)) (RelCore.openCone yT (Hk j')) := by
      intro j j' hG hne hH
      have hj : freeT (τ j) := by
        by_contra hj; rw [hGkfix j hj] at hne; exact Finset.not_nonempty_empty hne
      have hj' : freeT (τ j') := by
        by_contra hj'; rw [hG, hGkfix j' hj'] at hne; exact Finset.not_nonempty_empty hne
      rw [hGkfree j hj, hGkfree j' hj'] at hG
      rw [hGkfree j hj] at hne
      have htt : τ j ≠ τ j' := fun htt =>
        hH (congrArg Hk (Subtype.ext (hsame j j' hj (hSfree j j.2 hj) htt)))
      have hHne : Hd (τ j) ≠ Hd (τ j') := fun hHH =>
        htt (eq_of_head_tail A V (hVsub _ (hτ j)) (hVsub _ (hτ j')) hHH hG)
      rw [hHkfree j hj, hHkfree j' hj', openCone_map_tag, openCone_map_tag,
        openCone_congr (fun v hv => hXA j hj v hv), openCone_congr (fun v hv => hXA j' hj' v hv)]
      exact disjoint_openCone_heads (K := L) (h := fun x => ψ (h x)) (hHface _ (hτ j))
        (hHface _ (hτ j')) (Gt (Hd (τ j))) (Gt (Hd (τ j'))) (hheadAff _ (hτ j))
        (hheadAff _ (hτ j')) (hdisjL _ (hτ j) _ (hτ j') hG hne) hHne
    -- the common point
    set j₁ : Fin m := ⟨0, by omega⟩
    set vv : Fin (d + 1) → ℝ := liftw (g' j₁ (z j₁)) 1 with hvv
    have hco : ∀ j, ∃ w : (Fin M → ℝ) → ℝ, (∀ v ∈ τ j, 0 < w v) ∧ ∑ v ∈ τ j, w v = 1 ∧
        ∑ v ∈ τ j, w v • v = z j := fun j => (mem_openS_iff (L.indep (hτ j))).1 (hz.1 j).1
    choose wz hwz0 hwz1 hwzz using hco
    have hvsum : ∀ j, vv = ∑ v ∈ τ j, wz j v • X j v := fun j => by
      rw [hvv, hg'eq j₁ j]
      conv_lhs => rw [← hwzz j]
      exact liftw_eq_sum (AffG j) (hAffG j) (wz j) (fun v hv => (hwz0 j v hv).le) (hwz1 j)
    have hpos : RelCore.PosPt yT Hk Gk p vv := by
      intro j
      refine ⟨fun i => wz j.1 i.2, fun u => wz j.1 u, ?_, ?_, ?_⟩
      · intro i hi
        obtain ⟨v, hv, rfl⟩ := mem_map.1 hi
        refine hwz0 j v ?_
        by_cases hj : freeT (τ j)
        · rw [hHdSfree j hj] at hv; exact (mem_filter.1 hv).1
        · rwa [hHdSfix j hj] at hv
      · intro u hu
        by_cases hj : freeT (τ j)
        · rw [hGkfree j hj] at hu; exact hwz0 j u (mem_subtype.1 hu)
        · rw [hGkfix j hj] at hu; exact absurd hu (Finset.notMem_empty _)
      · rw [hvsum j]
        by_cases hj : freeT (τ j)
        · rw [hHkfree j hj, hGkfree j hj, sum_map, sum_head_tail A V (hVsub _ (hτ j))]
          congr 1
          exact Finset.sum_congr rfl fun u hu => by rw [hXG j hj u hu]
        · rw [hHkfix j hj, hGkfix j hj, sum_map, Finset.sum_empty, add_zero]
          rfl
    -- (GP-fix)
    have hfix : ∀ B : Finset ↥S, 2 ≤ #B → (∀ j ∈ B, Gk j = ∅) →
        (∀ j ∈ B, vv ∈ RelCore.openCone yT (Hk j)) →
        finrank ℝ ↥(RelCore.capV (RelCore.headSp yT Hk) B) + ∑ j ∈ B, RelCore.fib yT Hk j +
          #B * d ≤ ∑ j ∈ B, n (kk j) + 1 + d := by
      intro B hB2 hG0 hvB
      have hfixB : ∀ j ∈ B, ¬ freeT (τ j) := fun j hjB hj => by
        have := hG0 j hjB
        rw [hGkfree j hj] at this
        exact (hfreeG _ hj).ne_empty this
      have hGB : ∀ (b b' : ↥B) (z₁ z₂ : Fin M → ℝ), z₁ ∈ openS (τ b.1) → z₂ ∈ openS (τ b'.1) →
          Gt (τ b.1) z₁ = Gt (τ b'.1) z₂ → h z₁ = h z₂ := by
        intro b b' z₁ z₂ h1 h2 heq
        have e1 := hGt _ (hdat _ (hfixB b b.2)) z₁ (intrinsicInterior_subset h1)
          (hfixF _ (hτ _) (hfixB b b.2) h1)
        have e2 := hGt _ (hdat _ (hfixB b' b'.2)) z₂ (intrinsicInterior_subset h2)
          (hfixF _ (hτ _) (hfixB b' b'.2) h2)
        exact hψinj e1.1 e2.1 (by rw [e1.2, e2.2, heq])
      have hsepB : ∀ b b' : ↥B, b ≠ b' → τ b.1 = τ b'.1 →
          ¬ LinearIndependent ℝ fun v : ↥(τ b.1) => liftw (Gt (τ b.1) v) 1 := by
        intro b b' hbb htt hli
        have hval : Gt (τ b.1) (z b.1) = Gt (τ b.1) (z b'.1) := by
          have := hg'eq b.1 b'.1
          rw [hXfix _ (hfixB b b.2), hXfix _ (hfixB b' b'.2), ← htt] at this
          exact this
        have hzb' : z b'.1 ∈ openS (τ b.1) := htt ▸ (hz.1 b'.1).1
        have := hz.2.1 (eq_of_mem_openS_of_indep (K := L) (hτ _) (Gt (τ b.1)) (fun _ _ => rfl)
          hli (hz.1 b.1).1 hzb' hval)
        exact hbb (Subtype.ext (Subtype.ext this))
      have hwB : ∀ b : ↥B, vv ∈ RelCore.openCone (fun v => liftw (Gt (τ b.1) v) 1) (τ b.1) := by
        intro b
        have := hvB b b.2
        rw [hHkfix _ (hfixB b b.2), openCone_map_tag] at this
        rwa [openCone_congr (y' := fun v => liftw (Gt (τ b.1) v) 1)
          (fun v _ => by simp only [yT, hX, hXfix _ (hfixB b b.2) v])] at this
      have hfb := fixed_block_bound_fintype hgpF (K := L) (β := ↥B) (fun b => τ b.1)
        (fun b => hτ _) (fun b => kk b.1) (fun b => hτC _) (fun b => hfixF _ (hτ _) (hfixB b b.2))
        (fun b => Gt (τ b.1)) hGB hsepB (by rwa [Fintype.card_coe]) (w := vv) hwB
      have hcap : RelCore.capV (RelCore.headSp yT Hk) B =
          ⨅ b : ↥B, Submodule.span ℝ ((fun v => liftw (Gt (τ b.1) v) 1) ''
            (τ b.1 : Set (Fin M → ℝ))) := by
        apply le_antisymm
        · refine le_iInf fun b => (biInf_le _ b.2).trans ?_
          rw [hheadfix _ (hfixB b b.2), hXGt _ (hfixB b b.2)]
        · refine le_iInf₂ fun j hj => (iInf_le _ ⟨j, hj⟩).trans ?_
          rw [hheadfix _ (hfixB j hj), hXGt _ (hfixB j hj)]
      have hfibB : ∑ j ∈ B, RelCore.fib yT Hk j = ∑ b : ↥B, (#(τ b.1) - finrank ℝ
          ↥(Submodule.span ℝ ((fun v => liftw (Gt (τ b.1) v) 1) '' (τ b.1 : Set (Fin M → ℝ))))) := by
        rw [← Finset.sum_coe_sort B]
        exact Finset.sum_congr rfl fun b _ => by
          rw [hfibfix _ (hfixB b b.2), hXGt _ (hfixB b b.2)]
      rw [hcap, hfibB, ← Fintype.card_coe B, ← Finset.sum_coe_sort B fun j => n (kk j)]
      exact hfb
    have hR := RelCore.relCore_at_gen yT Hk Gk hdimS p hp (fun j => n (kk j)) hcell hind hinjS
      hdisjS vv hpos hfix
    -- back to the tuple
    have hblock : ∀ j : ↥S, RelCore.blockSp (RelCore.headSp yT Hk) Gk p j =
        Submodule.span ℝ (X j '' (τ j : Set (Fin M → ℝ))) := fun j => by
      show RelCore.headSp yT Hk j ⊔ Submodule.span ℝ (RelCore.liftP p '' (Gk j : Set σ)) = _
      by_cases hj : freeT (τ j)
      · rw [hheadfree j hj, hGkfree j hj, hspanfree j hj]
      · rw [hheadfix j hj, hGkfix j hj, Finset.coe_empty, Set.image_empty, Submodule.span_empty,
          sup_bot_eq]
    have hrelW : RelCore.relW (RelCore.headSp yT Hk) Gk p =
        ⨅ j ∈ S, Submodule.span ℝ (X j '' (τ j : Set (Fin M → ℝ))) := by
      show (⨅ j, RelCore.blockSp (RelCore.headSp yT Hk) Gk p j) = _
      simp only [hblock]
      apply le_antisymm
      · exact le_iInf₂ fun j hj => iInf_le_of_le ⟨j, hj⟩ le_rfl
      · exact le_iInf fun j => iInf₂_le j.1 j.2
    have hfsum : ∑ j : ↥S, RelCore.fib yT Hk j = ∑ j ∈ S, fibS j := by
      rw [← Finset.sum_coe_sort S fibS]
      exact Finset.sum_congr rfl fun j _ => hfibS j
    have hnsum : ∑ j : ↥S, n (kk j) = ∑ j ∈ S, n (kk j) := Finset.sum_coe_sort S fun j => n (kk j)
    rw [hrelW, hfsum, hnsum, Fintype.card_coe] at hR
    have : ((finrank ℝ ↥(⨅ j ∈ S, Submodule.span ℝ (X j '' (τ j : Set (Fin M → ℝ)))) +
        ∑ j ∈ S, fibS j + #S * d : ℕ) : ℤ) ≤ ((∑ j ∈ S, n (kk j) + 1 + d : ℕ) : ℤ) := by
      exact_mod_cast hR
    push_cast at this
    linarith
  have hpiece := piece_dimLE' (K := L) τ hτ ⟨0, by omega⟩ g' AffG hAffG S Cs hCs hliCs hW
  refine hpiece.mono (fun z' hz' => ⟨fun j => (hz'.1 j).1, fun j l => by
    rw [← hψg z' hz' j, ← hψg z' hz' l, hz'.2.2 j l]⟩) ?_
  -- the count
  set Sc := univ.filter fun j : Fin m => j ∉ S
  have hsplit : ∀ f : Fin m → ℤ, ∑ j, f j = ∑ j ∈ S, f j + ∑ j ∈ Sc, f j := fun f => by
    rw [← Finset.sum_filter_add_sum_filter_not univ (· ∈ S)]
    congr 2
    ext j; simp
  have hcardS : #S + #Sc = m := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) (· ∈ S)
    have e1 : (univ : Finset (Fin m)).filter (· ∈ S) = S := by ext j; simp
    rw [card_univ, Fintype.card_fin, e1] at h1
    exact h1
  have heS : ∑ j ∈ S, (#(τ j \ Cs j) : ℤ) = ∑ j ∈ S, (fibS j : ℤ) :=
    Finset.sum_congr rfl fun j hj => by rw [hecount j hj]
  have heSc : ∑ j ∈ Sc, (#(τ j \ Cs j) : ℤ) ≤ ∑ j ∈ Sc, ((n (kk j) : ℤ) - d) :=
    Finset.sum_le_sum fun j hj => hecountS j (mem_filter.1 hj).2
  have hr : ∑ j ∈ Sc, ((n (kk j) : ℤ) - d) = ∑ j ∈ Sc, (n (kk j) : ℤ) - (#Sc : ℤ) * d := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hmd := congrArg (fun x : ℕ => (x : ℤ) * d) hcardS
  simp only [Nat.cast_add, add_mul] at hmd
  rw [hsplit fun j => (#(τ j \ Cs j) : ℤ), hsplit fun j => (n (kk j) : ℤ)]
  linarith [heS, heSc, hr, hmd]

@[deprecated (since := "2026-12-13")] alias gpExtendInput := exists_pl_extension_into_ball

end TopComb.PLGen

namespace TopComb

/-- **C4′** (extension into a PL ball in general position), proved. -/
theorem exists_pl_extension_into_ball (d : ℕ) : GPExtendStatement d :=
  PLGen.exists_pl_extension_into_ball d

@[deprecated (since := "2026-12-13")] alias gpExtendInput := exists_pl_extension_into_ball

end TopComb
