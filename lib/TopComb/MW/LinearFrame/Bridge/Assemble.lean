module

public import TopComb.MW.LinearFrame.Bridge.Transport
public import TopComb.MW.LinearFrame.SurgeryData
public import TopComb.MW.PLB.SliceManifold
public import TopComb.MW.PLB.CutDown.Bridge
public import TopComb.PLTop.Codim

@[expose] public section

/-!
# `SurgeryData` from a sliced configuration (the surgery-step bridge)

Given a `SlicedConfig` at a level `b`, a sheet `i`, an obstacle `Ξ ⊆ Mᵢ`, and a
PL `k`-sphere `u` in `Mᵢ ∩ ball 0 1` off `Ξ` and off the other slices (the pushed-off sphere,
`PushOffStmt`), `exists_surgeryData` builds the straightened `SurgeryData (s + c) nᵢ s k` through
the transport `T b` (`Transport.lean`):

* `fi = T b ∘ Fᵢ`, `M = Mᵢ`, `u = u`, `others = T b (⋃_{j ≠ i} σⱼ)`;
* `Ξ_D = (Ξ ∪ Mo) × 0`, `Mo = ⋃_{j ≠ i} Mⱼ`, `U = {t | levelUp b t ∈ ball b δ}`.

`M_mfd` is Lemma X (`TopComb.MW.L4.sliceManifoldStmt`). `others_i` uses the sheet-pair clause of
`SlicedConfig.GenPos`, inside `ball 0 1` (as `SurgeryData.others_i` asks). The numerics (`pair`,
`Ξ_dim`) follow from the level hypotheses of `SurgStepStmt`.
-/

noncomputable section

open Set Metric Module TopComb TopComb.MW.L4

namespace TopComb.MW.LinearFrame

variable {q s c w k : ℕ} {n : Fin q → ℕ}

/-- **The moving sheet is large** (from the level identity): `c + 2w + 3 ≤ nᵢ`. -/
theorem le_n_of_level (hq : 2 ≤ q) (hH : ∀ j, n j + w + 3 ≤ s + c)
    (hsum : ∑ j, n j + s = q * (s + c) + w) (i : Fin q) : c + 2 * w + 3 ≤ n i := by
  classical
  have hsplit := Finset.add_sum_erase Finset.univ n (Finset.mem_univ i)
  have hcard : (Finset.univ.erase i).card = q - 1 := by simp
  have hrest : ∑ j ∈ Finset.univ.erase i, (n j + (w + 3)) ≤ (q - 1) * (s + c) := by
    have := Finset.sum_le_card_nsmul (Finset.univ.erase i) (fun j => n j + (w + 3)) (s + c)
      (fun j _ => by have := hH j; omega)
    rwa [hcard, smul_eq_mul] at this
  rw [Finset.sum_add_distrib, Finset.sum_const, hcard, smul_eq_mul] at hrest
  obtain ⟨Q, rfl⟩ : ∃ Q, q = Q + 1 := ⟨q - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hrest
  have hQ : 1 ≤ Q := by omega
  generalize hA : ∑ j ∈ Finset.univ.erase i, n j = A at hrest hsplit
  have hY : w + 3 ≤ Q * (w + 3) := Nat.le_mul_of_pos_left _ hQ
  generalize Q * (w + 3) = Y at hrest hY
  have hX : (Q + 1) * (s + c) = Q * (s + c) + (s + c) := by ring
  rw [hX] at hsum
  generalize Q * (s + c) = X at hrest hsum
  omega

/-- The sheets are compact. -/
theorem isCompact_sheet (S : SlicedConfig q s c n) (j : Fin q) :
    IsCompact (S.F j '' Cube (n j)) :=
  (isCompact_closedBall _ _).image_of_continuousOn (S.pl j).continuousOn

/-- Sheets have dimension `≤ nⱼ`. -/
theorem dimLE_sheet (S : SlicedConfig q s c n) (j : Fin q) :
    DimLE (S.F j '' Cube (n j)) (n j) := by
  refine DimLE.image_of_pl (S.pl j) subset_rfl ⟨1, fun _ => ⊤, fun x _ => mem_iUnion.2 ⟨0, trivial⟩,
    fun _ => ?_⟩
  rw [AffineSubspace.direction_top, finrank_top, finrank_fin_fun]

theorem mem_closedBall_of_mem_sheet (S : SlicedConfig q s c n) (j : Fin q) {x : Fin s → ℝ}
    {u : Fin c → ℝ} (h : (x, u) ∈ S.F j '' Cube (n j)) : x ∈ closedBall (0 : Fin s → ℝ) 1 := by
  obtain ⟨y, hy, hyx⟩ := h
  have := (S.proper j).1 hy
  rw [hyx, mem_closedBall_zero_iff] at this
  exact mem_closedBall_zero_iff.2 ((norm_fst_le _).trans this)

/-- Verticality on the open ball around `b`, for every sheet. -/
theorem vert_ball (S : SlicedConfig q s c n) (j : Fin q) (x : Fin s → ℝ) {u : Fin c → ℝ}
    (hu : u ∈ ball S.b S.δ) : (x, u) ∈ S.F j '' Cube (n j) ↔ x ∈ S.M j := by
  constructor
  · intro h
    exact (S.vert j x (mem_closedBall_of_mem_sheet S j h) u (ball_subset_closedBall hu)).1 h
  · intro h
    exact (S.vert j x (mem_closedBall_of_mem_sheet S j h) u (ball_subset_closedBall hu)).2 h

theorem slice_isCompact (S : SlicedConfig q s c n) (j : Fin q) : IsCompact (S.M j) := by
  have hcl : IsClosed (S.M j) :=
    (isCompact_sheet S j).isClosed.preimage (continuous_id.prodMk continuous_const)
  exact (isCompact_closedBall (0 : Fin s → ℝ) 1).of_isClosed_subset hcl
    fun x hx => mem_closedBall_of_mem_sheet S j hx

/-- Slices have dimension `≤ nⱼ − c`. -/
theorem dimLE_slice_of (S : SlicedConfig q s c n) (j : Fin q) :
    DimLE (S.M j) ((n j : ℤ) - c) :=
  dimLE_slice S.δ_pos (dimLE_sheet S j) fun x hx _ hu => (vert_ball S j x hu).2 hx

/-- Membership in the transported image. -/
theorem mem_T_image_iff {b : Fin c → ℝ} (hb : ‖b‖ < 1) (hc : 0 < c)
    {A : Set ((Fin s → ℝ) × (Fin c → ℝ))} (p : (Fin s → ℝ) × (Fin (s + c - s) → ℝ)) :
    p ∈ T b '' A ↔ T' b p ∈ A := by
  constructor
  · rintro ⟨y, hy, rfl⟩; rwa [T'_T hb]
  · intro h; exact ⟨_, h, T_T' hb hc p⟩

/-- The sets of the construction. -/
def othersOf (S : SlicedConfig q s c n) (i : Fin q) : Set ((Fin s → ℝ) × (Fin c → ℝ)) :=
  ⋃ j ∈ {j | j ≠ i}, S.F j '' Cube (n j)

/-- The other slices. -/
def MoOf (S : SlicedConfig q s c n) (i : Fin q) : Set (Fin s → ℝ) := ⋃ j ∈ {j | j ≠ i}, S.M j

/-- The vertical slab directions after the transport. -/
def UOf (S : SlicedConfig q s c n) : Set (Fin (s + c - s) → ℝ) :=
  {t | levelUp S.b (vuncast t) ∈ ball S.b S.δ}

/-- **`SurgeryData` from a sliced configuration.** -/
theorem exists_surgeryData (hq : 2 ≤ q) (hH : ∀ j, n j + w + 3 ≤ s + c) (hc : w + 3 ≤ c)
    (hns : ∀ j, n j ≤ s) (hsum : ∑ j, n j + s = q * (s + c) + w) (hk : k ≤ w)
    (S : SlicedConfig q s c n) (i : Fin q) {Ξ : Set (Fin s → ℝ)} (hΞc : IsCompact Ξ)
    (hΞd : DimLE Ξ ((w : ℤ) + 1)) (hΞM : Ξ ⊆ S.M i)
    (hgen : S.GenPos w)
    {u : (Fin (k + 1) → ℝ) → Fin s → ℝ} (hu_pl : TauCeti.IsPiecewiseAffineOn u (CubeBd (k + 1)))
    (hu_inj : InjOn u (CubeBd (k + 1))) (hu_mem : MapsTo u (CubeBd (k + 1)) (S.M i ∩ ball 0 1))
    (hu_off : ∀ x ∈ CubeBd (k + 1), u x ∉ Ξ ∧ u x ∉ MoOf S i) :
    ∃ D : SurgeryData (s + c) (n i) s k, D.fi = (fun x => T S.b (S.F i x)) ∧ D.M = S.M i ∧
      D.u = u ∧ D.others = T S.b '' othersOf S i ∧ D.Ξ = (Ξ ∪ MoOf S i) ×ˢ {0} ∧
      D.U = UOf S ∧ D.Mo = MoOf S i := by
  classical
  have hb : ‖S.b‖ < 1 := mem_ball_zero_iff.1 (S.ball_sub (mem_closedBall_self S.δ_pos.le))
  have hc0 : 0 < c := by omega
  have hni := le_n_of_level hq hH hsum i
  -- `levelUp` is continuous
  have hlu : Continuous (levelUp S.b) :=
    continuousOn_univ.1 (isPiecewiseAffineOn_levelUp S.b).continuousOn
  -- the transported vertical point
  have hT'mem : ∀ (x : Fin s → ℝ) (t : Fin (s + c - s) → ℝ),
      T' S.b (x, t) = (x, levelUp S.b (vuncast t)) := fun _ _ => rfl
  -- verticality for the transported sheets
  have hvertT : ∀ j, ∀ x : Fin s → ℝ, ∀ t ∈ UOf S,
      (x, t) ∈ T S.b '' (S.F j '' Cube (n j)) ↔ x ∈ S.M j := by
    intro j x t ht
    rw [mem_T_image_iff hb hc0, hT'mem]
    exact vert_ball S j x ht
  refine ⟨{
    w := w
    fi := fun x => T S.b (S.F i x)
    others := T S.b '' othersOf S i
    Ξ := (Ξ ∪ MoOf S i) ×ˢ {0}
    U := UOf S
    M := S.M i
    u := u
    fi_pl := (isPiecewiseAffineOn_T S.b).comp (S.pl i) (mapsTo_univ _ _)
    fi_inj := (T_injective hb).comp_injOn (S.inj i)
    fi_maps := fun x hx => mem_closedBall_zero_iff.2
      (norm_T_le hb (mem_closedBall_zero_iff.1 ((S.proper i).1 hx)))
    fi_proper := fun x hx => by
      rw [mem_sphere_zero_iff_norm, norm_T_eq_one_iff hb hc0
        (mem_closedBall_zero_iff.1 ((S.proper i).1 hx)), ← mem_sphere_zero_iff_norm]
      exact (S.proper i).2 x hx
    M_sub := fun x hx => mem_closedBall_of_mem_sheet S i hx
    M_mfd := by
      have hvert : ∀ x, ∀ v ∈ ball S.b S.δ,
          ((x, v) ∈ S.F i '' Cube (n i) ↔ (x, S.b) ∈ S.F i '' Cube (n i)) := fun x v hv =>
        (vert_ball S i x hv).trans (vert_ball S i x (mem_ball_self S.δ_pos)).symm
      have h := (sliceManifoldStmt s c (n i) (S.F i '' Cube (n i)) S.b S.δ S.δ_pos
        (CutDown.sheet_isPLBall S i).isPLManifold hvert).1
      have he : n i + s - (s + c) = n i - c := by omega
      rw [he]
      exact h
    U_nhds := by
      refine (isOpen_ball.preimage (hlu.comp (vuncastL (s := s) (c := c)).continuous)).mem_nhds ?_
      show levelUp S.b (vuncastL 0) ∈ ball S.b S.δ
      rw [map_zero, levelUp_zero]
      exact mem_ball_self S.δ_pos
    vert := fun p _ t ht => by
      show (p, t) ∈ (fun x => T S.b (S.F i x)) '' Cube (n i) ↔ p ∈ S.M i
      rw [← image_image]
      exact hvertT i p t ht
    Mo := MoOf S i
    others_slab := by
      ext ⟨p, t⟩
      simp only [mem_inter_iff, mem_prod]
      constructor
      · rintro ⟨hpo, hp, ht⟩
        refine ⟨?_, ht⟩
        rw [mem_T_image_iff hb hc0, hT'mem] at hpo
        obtain ⟨j, hj, hjm⟩ := mem_iUnion₂.1 hpo
        exact mem_iUnion₂.2 ⟨j, hj, (vert_ball S j p ht).1 hjm⟩
      · rintro ⟨hpo, ht⟩
        obtain ⟨j, hj, hjm⟩ := mem_iUnion₂.1 hpo
        refine ⟨?_, mem_closedBall_of_mem_sheet S j ((vert_ball S j p
          (mem_ball_self S.δ_pos)).2 hjm), ht⟩
        rw [mem_T_image_iff hb hc0, hT'mem]
        exact mem_iUnion₂.2 ⟨j, hj, (vert_ball S j p ht).2 hjm⟩
    Mo_Ξ := fun p hp => ⟨Or.inr hp.1, hp.2⟩
    others_cpt := by
      exact ((Set.toFinite _).isCompact_biUnion fun j _ => isCompact_sheet S j).image_of_continuousOn
        ((isPiecewiseAffineOn_T S.b).continuousOn.mono (subset_univ _))
    others_dim := by
      refine DimLE.image_of_pl (isPiecewiseAffineOn_T S.b) (subset_univ _) ?_
      refine (DimLE.biUnion (Set.toFinite _) fun j _ => (dimLE_sheet S j).mono subset_rfl ?_)
      have := hH j
      push_cast
      omega
    others_i := by
      -- `SurgeryData` bounds the traces inside `ball 0 1`: the sheet-pair clause of `GenPos`
      have hsub : T S.b '' othersOf S i ∩ (fun x => T S.b (S.F i x)) '' Cube (n i) ∩ ball 0 1 ⊆
          T S.b '' (⋃ j ∈ {j | j ≠ i},
            (S.F j '' Cube (n j) ∩ S.F i '' Cube (n i) ∩ ball 0 1)) := by
        rintro _ ⟨⟨⟨y, hy, rfl⟩, ⟨x, hx, hxy⟩⟩, hball⟩
        have hyx : y = S.F i x := T_injective hb hxy.symm
        obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hy
        have hy1 : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.1 (hyx ▸ (S.proper i).1 hx)
        have hlt : ‖y‖ < 1 := by
          refine lt_of_le_of_ne hy1 fun h => ?_
          have := (norm_T_eq_one_iff hb hc0 hy1).2 h
          exact (ne_of_lt (mem_ball_zero_iff.1 hball)) this
        exact ⟨y, mem_iUnion₂.2 ⟨j, hj, ⟨hyj, hyx ▸ mem_image_of_mem _ hx⟩,
          mem_ball_zero_iff.2 hlt⟩, rfl⟩
      refine DimLE.mono ?_ hsub le_rfl
      refine DimLE.image_of_pl (isPiecewiseAffineOn_T S.b) (subset_univ _) ?_
      refine DimLE.biUnion (Set.toFinite _) fun j hj => (hgen.2.2 j i hj).mono ?_ ?_
      · rintro z ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
      · have := hH j
        omega
    Ξ_sub := by
      rintro ⟨x, t⟩ ⟨hx, ht⟩
      refine ⟨?_, ht⟩
      rcases hx with h | h
      · exact mem_closedBall_of_mem_sheet S i ((vert_ball S i x (mem_ball_self S.δ_pos)).2 (hΞM h))
      · obtain ⟨j, -, hjm⟩ := mem_iUnion₂.1 h
        exact mem_closedBall_of_mem_sheet S j ((vert_ball S j x (mem_ball_self S.δ_pos)).2 hjm)
    Ξ_cpt := (hΞc.union ((Set.toFinite _).isCompact_biUnion
      fun j _ => slice_isCompact S j)).prod isCompact_singleton
    Ξ_dim := by
      have hU : DimLE (Ξ ∪ MoOf S i) ((s : ℤ) - k - 3) := by
        refine DimLE.union (hΞd.mono subset_rfl ?_) (DimLE.biUnion (Set.toFinite _)
          fun j _ => (dimLE_slice_of S j).mono subset_rfl ?_)
        · have hs : 3 * w + 6 ≤ s := by
            have := hns i; omega
          omega
        · have := hH j; omega
      have hpr : (Ξ ∪ MoOf S i) ×ˢ ({0} : Set (Fin (s + c - s) → ℝ)) =
          (fun x => (x, (0 : Fin (s + c - s) → ℝ))) '' (Ξ ∪ MoOf S i) := by
        ext ⟨x, t⟩; simp only [mem_prod, mem_union, mem_singleton_iff, mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨hx, rfl⟩; exact ⟨x, hx, rfl, rfl⟩
        · rintro ⟨y, hy, rfl, rfl⟩; exact ⟨hy, rfl⟩
      rw [hpr]
      refine DimLE.image_of_pl (TauCeti.isPiecewiseAffineOn_continuousAffineMap
        ((ContinuousLinearMap.inl ℝ (Fin s → ℝ) (Fin (s + c - s) → ℝ)).toContinuousAffineMap)
        univ |>.congr fun _ _ => rfl) (subset_univ _) ?_
      exact hU
    u_pl := hu_pl
    u_inj := hu_inj
    u_mem := hu_mem
    u_Ξ := by
      rw [Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨h1, -⟩
      rcases h1 with h | h
      · exact (hu_off x hx).1 h
      · exact (hu_off x hx).2 h
    whitney_i := by have := hH i; omega
    whitney_r := by omega
    k_le := hk
    pair := by omega
    ni_le := hns i }, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end TopComb.MW.LinearFrame
