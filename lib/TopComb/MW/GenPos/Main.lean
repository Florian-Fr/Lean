module

public import TopComb.MW.GenPos.Sheet
public import TopComb.MW.Global.Interfaces
public import TopComb.MW.PLB.Statements

@[expose] public section

/-!
# General position of a proper PL family of cubes, rel boundary (`GenPosFamStmt`)

**Endpoint** (`TopComb.MW.L4.genPosFamStmt : TopComb.MW.L4.GenPosFamStmt`, the statement in
`Intersect/PLB/Statements.lean`). It is the form `TopComb.MW.GenPosFam.Stmt` proved here without the
`ε`-closeness.

**Statement** (`TopComb.MW.GenPosFam.Stmt`). Let `F = (Fᵢ : [-1,1]^{nᵢ} → [-1,1]^d)` be a proper family
(`TopComb.MW.IsProperFamily`) of injective PL maps. For every `ε > 0` there is a proper family `F'` of
injective PL maps, equal to `F` on the boundary sphere of each cube and `ε`-close to `F`, whose
interior multiple-point sets have the expected dimension: for every nonempty `I`,
`dim (⋂_{i ∈ I} F'ᵢ([-1,1]^{nᵢ}) ∩ (-1,1)^d) ≤ ∑_{i ∈ I} nᵢ - (|I| - 1) d`
(`DimLE`: covered by finitely many affine subspaces of that dimension).

Equality on the sphere makes boundary properties automatic: `F'` has the same boundary
multiple points as `F` (so `r`-fold freeness on the boundary is kept), and since both families are
proper, the boundary multiple points are exactly the multiple points on the sphere of `[-1,1]^d`.

**Proof** (`TopComb.MW.GenPosFam.genPosFam`), by vertex moves, with no citation.
1. Triangulate each cube so that `Fᵢ` is affine on every simplex and the sphere is a full
   subcomplex (`TopComb.MW.GenPosFam.exists_sheetTri`).
2. Move the values at the interior vertices, sheet by sheet (`stage` below). The values of sheet
   `k` are chosen *good* (`TopComb.MW.GenPosFam.Good`, `TopComb.MW.GenPosFam.exists_good`) relative to the
   finitely many affine subspaces `⋂_{j ∈ I} aff Pⱼ(tⱼ)`, `I` a nonempty set of earlier sheets
   (`TopComb.MW.GenPosFam.lset`). The moves are smaller than `ε`, than the injectivity margin
   (`TopComb.MW.GenPosFam.exists_pairInj_near`) and than the distance of the interior values to the
   sphere.
3. Interpolate (`TopComb.MW.GenPosFam.exists_sheetMap`): PL, injective, proper, `= F` on the sphere.
4. **Dimension count**, by induction on `I` along its largest element `k`: if
   `L = ⋂_{j ∈ I∖k} aff Pⱼ(tⱼ)` and `A = aff P_k(t_k)` meet in the open cube, goodness rules out
   `L ∩ A ⊆ aff P_k(t_k ∩ sphere)`, since that affine span misses the open cube
   (`TopComb.MW.GenPosFam.not_mem_ball_of_mem_affineSpan`). So `L ⊔ A` is everything and
   `dim (L ∩ A) = dim L + dim A - d` (`TopComb.MW.GenPosFam.finrank_inf_add_of_sup_eq_top`).
   With `dim aff Pⱼ(tⱼ) ≤ nⱼ`, the image of `⋂ F'ᵢ` in the open cube is covered by the subspaces
   `⋂ aff Pᵢ(tᵢ)` that meet it.

No general position of the boundary values is needed, so the boundary can be arbitrary.
-/

noncomputable section

open Set Metric Module Geometry TopComb TopComb.PLGen

namespace TopComb.MW

namespace GenPosFam

/-- **General position of a proper PL family of cubes, rel boundary**. -/
def Stmt : Prop :=
  ∀ (r d : ℕ) (n : Fin r → ℕ) (F : CubeFamily r d n), IsProperFamily F →
    (∀ i, TauCeti.IsPiecewiseAffineOn (F i) (Cube (n i))) → (∀ i, InjOn (F i) (Cube (n i))) →
    ∀ ε > 0, ∃ F' : CubeFamily r d n, IsProperFamily F' ∧
      (∀ i, TauCeti.IsPiecewiseAffineOn (F' i) (Cube (n i))) ∧
      (∀ i, InjOn (F' i) (Cube (n i))) ∧ (∀ i, EqOn (F' i) (F i) (sphere 0 1)) ∧
      (∀ i, ∀ u ∈ Cube (n i), dist (F' i u) (F i u) < ε) ∧
      ∀ I : Finset (Fin r), I.Nonempty →
        DimLE ((⋂ i ∈ I, F' i '' Cube (n i)) ∩ ball 0 1)
          (∑ i ∈ I, (n i : ℤ) - ((I.card : ℤ) - 1) * d)

variable {r d : ℕ} {n : Fin r → ℕ}

/-- The affine subspaces that the values of sheet `k` must be generic to: the intersections
`⋂_{j ∈ I} aff Pⱼ(tⱼ)` over nonempty sets `I` of earlier sheets and simplices `tⱼ`. -/
def lset (K : ∀ i, SimplicialComplex ℝ (Fin (n i) → ℝ)) (P : ∀ i, (Fin (n i) → ℝ) → Fin d → ℝ)
    (k : Fin r) : Set (AffineSubspace ℝ (Fin d → ℝ)) :=
  {L | ∃ I : Finset (Fin r), I.Nonempty ∧ (∀ j ∈ I, j < k) ∧
    ∃ t : ∀ j, Finset (Fin (n j) → ℝ), (∀ j, t j ∈ (K j).faces) ∧
      L = ⨅ j ∈ I, affineSpan ℝ (P j '' (t j : Set (Fin (n j) → ℝ)))}

theorem lset_finite {K : ∀ i, SimplicialComplex ℝ (Fin (n i) → ℝ)} (hK : ∀ i, (K i).faces.Finite)
    (P : ∀ i, (Fin (n i) → ℝ) → Fin d → ℝ) (k : Fin r) : (lset K P k).Finite := by
  have hpi : (Set.pi univ fun j => (K j).faces).Finite := Set.Finite.pi fun j => hK j
  refine (((Set.finite_univ (α := Finset (Fin r))).prod hpi).image
    fun q => ⨅ j ∈ q.1, affineSpan ℝ (P j '' (q.2 j : Set (Fin (n j) → ℝ)))).subset ?_
  rintro L ⟨I, -, -, t, ht, rfl⟩
  exact ⟨(I, t), ⟨mem_univ _, fun j _ => ht j⟩, rfl⟩

theorem lset_congr {K : ∀ i, SimplicialComplex ℝ (Fin (n i) → ℝ)}
    {P P' : ∀ i, (Fin (n i) → ℝ) → Fin d → ℝ} {k : Fin r} (h : ∀ j < k, P' j = P j) :
    lset K P' k = lset K P k := by
  have key : ∀ (I : Finset (Fin r)), (∀ j ∈ I, j < k) → ∀ t : ∀ j, Finset (Fin (n j) → ℝ),
      ⨅ j ∈ I, affineSpan ℝ (P' j '' (t j : Set (Fin (n j) → ℝ))) =
        ⨅ j ∈ I, affineSpan ℝ (P j '' (t j : Set (Fin (n j) → ℝ))) := fun I hI t =>
    iInf_congr fun j => iInf_congr fun hj => by rw [h j (hI j hj)]
  ext L
  constructor
  · rintro ⟨I, hI, hIk, t, ht, rfl⟩
    exact ⟨I, hI, hIk, t, ht, key I hIk t⟩
  · rintro ⟨I, hI, hIk, t, ht, rfl⟩
    exact ⟨I, hI, hIk, t, ht, (key I hIk t).symm⟩

/-- The interior vertices of a triangulation of a cube. -/
def freeSet {m : ℕ} (K : SimplicialComplex ℝ (Fin m → ℝ)) : Set (Fin m → ℝ) :=
  ⋃ t ∈ K.faces, (t : Set (Fin m → ℝ)) \ sphere 0 1

theorem freeSet_finite {m : ℕ} {K : SimplicialComplex ℝ (Fin m → ℝ)} (hK : K.faces.Finite) :
    (freeSet K).Finite :=
  hK.biUnion fun t _ => t.finite_toSet.sdiff

theorem inter_sphere_union_freeSet {m : ℕ} {K : SimplicialComplex ℝ (Fin m → ℝ)}
    (hK : K.faces.Finite) {t : Finset (Fin m → ℝ)} (ht : t ∈ K.faces) :
    (t : Set (Fin m → ℝ)) ∩ (sphere 0 1 ∪ ↑(freeSet_finite hK).toFinset) = t := by
  refine inter_eq_left.2 fun v hv => ?_
  by_cases hvS : v ∈ sphere (0 : Fin m → ℝ) 1
  · exact Or.inl hvS
  · exact Or.inr ((Set.Finite.mem_toFinset _).2 (mem_iUnion₂.2 ⟨t, ht, hv, hvS⟩))

/-- The dimension of the affine span of the values on a simplex of a triangulation of the
`m`-cube is at most `m`. -/
theorem finrank_affineSpan_image_le {m : ℕ} {K : SimplicialComplex ℝ (Fin m → ℝ)}
    {t : Finset (Fin m → ℝ)} (ht : t ∈ K.faces) (P : (Fin m → ℝ) → Fin d → ℝ) :
    finrank ℝ (affineSpan ℝ (P '' (t : Set (Fin m → ℝ)))).direction ≤ m := by
  obtain ⟨c, hc⟩ : ∃ c, t.card = c + 1 :=
    Nat.exists_eq_add_one.2 (K.nonempty_of_mem_faces ht).card_pos
  have h1 := finrank_vectorSpan_image_finset_le ℝ P t hc
  rw [Finset.coe_image] at h1
  rw [direction_affineSpan]
  have h2 := (K.indep ht).card_le_finrank_succ
  rw [Fintype.card_coe] at h2
  have h3 : finrank ℝ (vectorSpan ℝ (range ((↑) : t → Fin m → ℝ))) ≤ m :=
    (Submodule.finrank_le _).trans (by rw [Module.finrank_fin_fun])
  omega

/-- **General position of a proper PL family of cubes, rel boundary.** -/
theorem genPosFam : Stmt := by
  intro r d n F hF hpl hinj ε hε
  choose K hKf hKsp hKsub hKfull hKaff using fun i => exists_sheetTri (hpl i)
  set T : ∀ i, Finset (Fin (n i) → ℝ) := fun i => (freeSet_finite (hKf i)).toFinset with hT
  have hTmem : ∀ i v, v ∈ T i → v ∈ Cube (n i) ∧ v ∉ sphere (0 : Fin (n i) → ℝ) 1 := by
    intro i v hv
    obtain ⟨t, ht, hvt, hvS⟩ := mem_iUnion₂.1 ((Set.Finite.mem_toFinset _).1 hv)
    exact ⟨hKsp i ▸ (K i).convexHull_subset_space ht (subset_convexHull ℝ _ hvt), hvS⟩
  have hfsph : ∀ i, MapsTo (F i) (sphere 0 1) (sphere 0 1) := fun i u hu =>
    ((hF i).2.2 u (sphere_subset_closedBall hu)).2 hu
  have hfin : ∀ i, ∀ v ∈ Cube (n i), v ∉ sphere (0 : Fin (n i) → ℝ) 1 →
      F i v ∈ ball (0 : Fin d → ℝ) 1 := by
    intro i v hv hvS
    have h1 : ‖F i v‖ ≤ 1 := mem_closedBall_zero_iff.1 ((hF i).2.1 hv)
    have h2 : ‖F i v‖ ≠ 1 := fun h => hvS (((hF i).2.2 v hv).1 (mem_sphere_zero_iff_norm.2 h))
    exact mem_ball_zero_iff.2 (lt_of_le_of_ne h1 h2)
  have hFinj : ∀ i, PairInj (K i) (F i) := fun i =>
    pairInj_of_injOn (hKaff i) ((hKsp i).symm ▸ hinj i)
  -- the sheets, one at a time
  have stage : ∀ k : ℕ, k ≤ r → ∃ P : ∀ i, (Fin (n i) → ℝ) → Fin d → ℝ, ∀ i,
      SheetOK (K i) (F i) (P i) ε ∧
        (i.val < k → Good (lset K P i) (K i) (sphere 0 1) (sphere 0 1 ∪ ↑(T i)) (P i)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨F, fun i => ⟨⟨fun _ _ => rfl, hfin i, fun v => by simpa using hε, hFinj i⟩,
        fun h => (Nat.not_lt_zero _ h).elim⟩⟩
    | succ k ih =>
      intro hk
      obtain ⟨P, hP⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin r, i₀.val = k := ⟨⟨k, hk⟩, rfl⟩
      obtain ⟨δ, hδ, hδP⟩ := exists_pairInj_near (hKf i₀) (hFinj i₀)
      obtain ⟨η, hη, hηball⟩ := exists_pos_forall_of_finite (Finset.finite_toSet (T i₀))
        (Q := fun v η => ∀ p : Fin d → ℝ, dist p (F i₀ v) < η → p ∈ ball (0 : Fin d → ℝ) 1)
        (fun v hv => by
          obtain ⟨hvc, hvS⟩ := hTmem i₀ v hv
          have hb := mem_ball_zero_iff.1 (hfin i₀ v hvc hvS)
          refine ⟨1 - ‖F i₀ v‖, by linarith, fun η' _ hle p hp => ?_⟩
          rw [mem_ball_zero_iff]
          have := norm_le_norm_add_norm_sub' p (F i₀ v)
          rw [← dist_eq_norm] at this
          linarith)
      set ε' := min ε (min δ η)
      have hε' : 0 < ε' := lt_min hε (lt_min hδ hη)
      obtain ⟨Pn, hPnd, hPnout, hPngood⟩ := exists_good (lset_finite hKf P i₀) (hKf i₀)
        (sphere 0 1) (F i₀) (T i₀) (fun v hv => (hTmem i₀ v hv).2) hε'
      refine ⟨Function.update P i₀ Pn, fun i => ?_⟩
      by_cases hi : i = i₀
      · subst hi
        rw [Function.update_self]
        refine ⟨⟨fun v hvS => hPnout v fun hvT => (hTmem i v hvT).2 hvS, fun v hv hvS => ?_,
          fun v => (hPnd v).trans_le (min_le_left _ _),
          hδP Pn fun v => (hPnd v).trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩,
          fun _ => ?_⟩
        · by_cases hvT : v ∈ T i
          · exact hηball v hvT η hη le_rfl _
              ((hPnd v).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
          · rw [hPnout v hvT]
            exact hfin i v hv hvS
        · rw [lset_congr fun j hj => Function.update_of_ne (ne_of_lt hj) _ _]
          exact hPngood
      · rw [Function.update_of_ne hi]
        refine ⟨(hP i).1, fun hik => ?_⟩
        have hik' : i.val < k := by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hik with h | h
          · exact h
          · exact (hi (Fin.ext (h.trans hi₀.symm))).elim
        rw [lset_congr fun j hj => Function.update_of_ne
          (fun hji => by subst hji; exact absurd (hj.trans_le le_rfl) (by
            rw [Fin.lt_def]; omega)) _ _]
        exact (hP i).2 hik'
  obtain ⟨P, hP⟩ := stage r le_rfl
  have hgood : ∀ i, Good (lset K P i) (K i) (sphere 0 1) (sphere 0 1 ∪ ↑(T i)) (P i) :=
    fun i => (hP i).2 i.2
  choose g hgc hgpl hgmaps hgprop hgf hgd hginj hgsub using fun i =>
    exists_sheetMap (hKf i) (hKsp i) (hKfull i) (hKaff i) (hfsph i) (hP i).1
  refine ⟨g, fun i => ⟨hgc i, hgmaps i, hgprop i⟩, hgpl, hginj, hgf, hgd, ?_⟩
  -- the dimension count
  have key : ∀ I : Finset (Fin r), I.Nonempty → ∀ t : ∀ j, Finset (Fin (n j) → ℝ),
      (∀ j, t j ∈ (K j).faces) →
      (((⨅ j ∈ I, affineSpan ℝ (P j '' (t j : Set (Fin (n j) → ℝ))) :
        AffineSubspace ℝ (Fin d → ℝ)) : Set (Fin d → ℝ)) ∩ ball 0 1).Nonempty →
      (finrank ℝ (⨅ j ∈ I, affineSpan ℝ (P j '' (t j : Set (Fin (n j) → ℝ)))).direction : ℤ) +
          ((I.card : ℤ) - 1) * d ≤
        ∑ j ∈ I, (finrank ℝ (affineSpan ℝ (P j '' (t j : Set (Fin (n j) → ℝ)))).direction : ℤ) := by
    intro I
    induction I using Finset.induction_on_max with
    | empty => intro h; exact (Finset.not_nonempty_empty h).elim
    | insert k I' hlt ih =>
      intro _ t ht hne
      have hkI' : k ∉ I' := fun h => lt_irrefl k (hlt k h)
      rw [Finset.iInf_insert] at hne ⊢
      rw [Finset.sum_insert hkI', Finset.card_insert_of_notMem hkI']
      set A := affineSpan ℝ (P k '' (t k : Set (Fin (n k) → ℝ)))
      rcases I'.eq_empty_or_nonempty with hI' | hI'
      · subst hI'
        simp
        exact Submodule.finrank_mono (AffineSubspace.direction_le (inf_le_left (a := A)))
      set L := ⨅ j ∈ I', affineSpan ℝ (P j '' (t j : Set (Fin (n j) → ℝ)))
      have hL : L ∈ lset K P k := ⟨I', hI', hlt, t, ht, rfl⟩
      obtain ⟨x, hxAL, hxb⟩ := hne
      obtain ⟨hxA, hxL⟩ := (AffineSubspace.mem_inf_iff x A L).1 hxAL
      have hgk := hgood k L hL (t k) (ht k)
      rw [inter_sphere_union_freeSet (hKf k) (ht k)] at hgk
      rcases hgk with hle | htop
      · -- the intersection is carried by the boundary values: impossible in the open cube
        exfalso
        have hxB := hle ((AffineSubspace.mem_inf_iff x L A).2 ⟨hxL, hxA⟩)
        have hPF : P k '' ((t k : Set (Fin (n k) → ℝ)) ∩ sphere 0 1) =
            F k '' ((t k : Set (Fin (n k) → ℝ)) ∩ sphere 0 1) :=
          image_congr fun v hv => (hP k).1.1 v hv.2
        rw [hPF] at hxB
        refine not_mem_ball_of_mem_affineSpan (((t k).finite_toSet.inter_of_left _).image _)
          ?_ hxB hxb
        obtain ⟨Af, hAf⟩ := hKaff k (t k) (ht k)
        have hX : (t k : Set (Fin (n k) → ℝ)) ∩ sphere 0 1 ⊆ convexHull ℝ (t k : Set _) :=
          inter_subset_left.trans (subset_convexHull ℝ _)
        have hcX : convexHull ℝ ((t k : Set (Fin (n k) → ℝ)) ∩ sphere 0 1) ⊆
            convexHull ℝ (t k : Set _) := convexHull_min hX (convex_convexHull ℝ _)
        rw [image_congr fun v hv => hAf (hX hv), ← Af.image_convexHull,
          ← image_congr fun v hv => hAf (hcX hv)]
        exact (image_mono (hKfull k (t k) (ht k)).2).trans (hfsph k).image_subset
      · have hdim := finrank_inf_add_of_sup_eq_top hxL hxA htop
        rw [Module.finrank_fin_fun] at hdim
        have hih : (finrank ℝ L.direction : ℤ) + ((I'.card : ℤ) - 1) * d ≤
            ∑ j ∈ I', (finrank ℝ (affineSpan ℝ (P j '' (t j : Set (Fin (n j) → ℝ)))).direction :
              ℤ) := ih hI' t ht ⟨x, hxL, hxb⟩
        have hdim' : (finrank ℝ (L ⊓ A).direction : ℤ) + d =
            finrank ℝ L.direction + finrank ℝ A.direction := by exact_mod_cast hdim
        rw [inf_comm]
        push_cast
        have hring : ((I'.card : ℤ) + 1 - 1) * d = ((I'.card : ℤ) - 1) * d + d := by ring
        rw [hring]
        linarith
  intro I hI
  set 𝓣 : Set (∀ j, Finset (Fin (n j) → ℝ)) := {t | (∀ j, t j ∈ (K j).faces) ∧
    (((⨅ j ∈ I, affineSpan ℝ (P j '' (t j : Set (Fin (n j) → ℝ))) :
      AffineSubspace ℝ (Fin d → ℝ)) : Set (Fin d → ℝ)) ∩ ball 0 1).Nonempty}
  have h𝓣 : 𝓣.Finite :=
    (Set.Finite.pi fun j => hKf j).subset fun t ht => fun j _ => ht.1 j
  refine (DimLE.biUnion h𝓣 fun t ht => dimLE_of_subset (S := ((⨅ j ∈ I, affineSpan ℝ
      (P j '' (t j : Set (Fin (n j) → ℝ))) : AffineSubspace ℝ (Fin d → ℝ)) : Set (Fin d → ℝ)))
      subset_rfl ?_).mono ?_ le_rfl
  · have h1 := key I hI t ht.1 ht.2
    have h2 : ∑ j ∈ I, (finrank ℝ (affineSpan ℝ (P j '' (t j : Set (Fin (n j) → ℝ)))).direction :
        ℤ) ≤ ∑ j ∈ I, (n j : ℤ) :=
      Finset.sum_le_sum fun j _ => by exact_mod_cast finrank_affineSpan_image_le (ht.1 j) (P j)
    linarith
  · rintro y ⟨hy, hyb⟩
    have hy' : ∀ j ∈ I, y ∈ g j '' Cube (n j) := fun j hj => mem_iInter₂.1 hy j hj
    have hex : ∀ j, ∃ s ∈ (K j).faces,
        j ∈ I → y ∈ affineSpan ℝ (P j '' (s : Set (Fin (n j) → ℝ))) := by
      intro j
      by_cases hj : j ∈ I
      · obtain ⟨x, hx, rfl⟩ := hy' j hj
        obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 ((hKsp j).symm ▸ hx)
        exact ⟨s, hs, fun _ => hgsub j s hs (mem_image_of_mem _ hxs)⟩
      · have h0 : (0 : Fin (n j) → ℝ) ∈ (K j).space := by
          rw [hKsp j]; exact mem_closedBall_self zero_le_one
        obtain ⟨s, hs, -⟩ := SimplicialComplex.mem_space_iff.1 h0
        exact ⟨s, hs, fun h => (hj h).elim⟩
    choose t ht hyt using hex
    have hyI : y ∈ (((⨅ j ∈ I, affineSpan ℝ (P j '' (t j : Set (Fin (n j) → ℝ)))) :
        AffineSubspace ℝ (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
      simp only [AffineSubspace.coe_iInf, mem_iInter]
      exact fun j hj => hyt j hj
    exact mem_iUnion₂.2 ⟨t, ⟨ht, y, hyI, hyb⟩, hyI⟩

end GenPosFam

namespace L4

/-- **`GenPosFamStmt` holds**: the statement, from `TopComb.MW.GenPosFam.genPosFam` by
forgetting the `ε`-closeness. -/
theorem genPosFamStmt : GenPosFamStmt := by
  intro r d n F hF hpl hinj
  obtain ⟨F', h1, h2, h3, h4, -, h6⟩ := GenPosFam.genPosFam r d n F hF hpl hinj 1 one_pos
  exact ⟨F', h1, h2, h3, h4, h6⟩

end L4

end TopComb.MW
