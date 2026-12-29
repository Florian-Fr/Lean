module

public import TopComb.TolerantTverberg.Dimension.DisjunctionStep
public import TopComb.TolerantTverberg.Dimension.DisjunctionWhitney
public import TopComb.PLTop.DisjLast

@[expose] public section

/-!
# Disjunction in a convex open set: the last step

`Region.exists_disjunction` is the global disjunction theorem inside a region. The proof of the last
step is that of `TopComb.DisjData.final`; the final approximation is taken so close that the images
stay in `W`. The private lemmas are copies of private lemmas of `TopComb.PLTop.DisjLast`.
-/

noncomputable section

open Set Filter Topology Module Finset TopComb TopComb.DisjData

namespace TopComb.TolerantTverberg.Dimension

/-- **Margin on a compact set of tuples.** If the coordinates of the tuples of a compact set `C`
have no common value under `f` (continuous along `C`), then there is `m > 0` such that, for every
tuple of `C` and every `z`, some value is at distance `≥ m` from `z`. -/
private theorem exists_margin_of_isCompact {E : Type*} [TopologicalSpace E] {r d : ℕ}
    {f : E → Fin d → ℝ} {C : Set (Fin r → E)} (hC : IsCompact C)
    (hf : ∀ k, ContinuousOn (fun x : Fin r → E => f (x k)) C)
    (hne : ∀ x ∈ C, ∃ k l, f (x k) ≠ f (x l)) :
    ∃ m > 0, ∀ x ∈ C, ∀ z : Fin d → ℝ, ∃ k, m ≤ dist z (f (x k)) := by
  rcases C.eq_empty_or_nonempty with hCe | hCne
  · exact ⟨1, one_pos, fun x hx => absurd (hCe ▸ hx) (Set.notMem_empty x)⟩
  let s : (Fin r → E) → ℝ := fun x => ∑ k, ∑ l, ‖f (x k) - f (x l)‖
  have hs : ContinuousOn s C := continuousOn_finsetSum _ fun k _ =>
    continuousOn_finsetSum _ fun l _ => ((hf k).sub (hf l)).norm
  obtain ⟨x₀, hx₀, hmin⟩ := hC.exists_isMinOn hCne hs
  obtain ⟨k₀, l₀, hkl⟩ := hne x₀ hx₀
  have h1 : ‖f (x₀ k₀) - f (x₀ l₀)‖ ≤ ∑ l, ‖f (x₀ k₀) - f (x₀ l)‖ :=
    Finset.single_le_sum (f := fun l => ‖f (x₀ k₀) - f (x₀ l)‖) (fun l _ => norm_nonneg _)
      (Finset.mem_univ l₀)
  have h2 : ∑ l, ‖f (x₀ k₀) - f (x₀ l)‖ ≤ s x₀ :=
    Finset.single_le_sum (f := fun k => ∑ l, ‖f (x₀ k) - f (x₀ l)‖)
      (fun k _ => Finset.sum_nonneg fun l _ => norm_nonneg _) (Finset.mem_univ k₀)
  have hpos : 0 < s x₀ := (norm_pos_iff.2 (sub_ne_zero.2 hkl)).trans_le (h1.trans h2)
  have hr : (0 : ℝ) < r := Nat.cast_pos.2 k₀.pos
  refine ⟨s x₀ / (2 * r * r), by positivity, fun x hx z => ?_⟩
  by_contra hcon
  push Not at hcon
  have hterm : ∀ k l, ‖f (x k) - f (x l)‖ < s x₀ / (r * r) := fun k l => by
    have h1 := hcon k
    have h2 := hcon l
    rw [dist_eq_norm] at h1 h2
    calc ‖f (x k) - f (x l)‖ ≤ ‖f (x k) - z‖ + ‖z - f (x l)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖z - f (x k)‖ + ‖z - f (x l)‖ := by rw [norm_sub_rev (f (x k))]
      _ < s x₀ / (2 * r * r) + s x₀ / (2 * r * r) := add_lt_add h1 h2
      _ = s x₀ / (r * r) := by field_simp; ring
  have hc : ∑ _k : Fin r, ∑ _l : Fin r, s x₀ / (r * r) = s x₀ := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hlt : s x < s x₀ := by
    rw [← hc]
    exact Finset.sum_lt_sum_of_nonempty ⟨k₀, Finset.mem_univ _⟩ fun k _ =>
      Finset.sum_lt_sum_of_nonempty ⟨k₀, Finset.mem_univ _⟩ fun l _ => hterm k l
  exact absurd (hmin hx) (not_le.2 hlt)

/-- **Slot argument for a top cell.** If the points of a coincidence on a cell `ν` lie in the cones
over the faces `σ (s l)` of an exact cell `σ`, then `s` is a permutation and `ν = σ ∘ s`. -/
private theorem slot_eq {r N d : ℕ} {K : Cx N} {dd : Fin r → ℕ}
    {σ ν : Fin r → Finset (Fin (N + 1))} (hσ : IsExactCell K dd σ) (hν : IsPiCell K dd ν)
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} {x : Fin r → Fin (N + 1) → ℝ} (hx : x ∈ interPts f ν)
    (s : Fin r → Fin r) (hs : ∀ l, x l ∈ upCone (σ (s l))) :
    Function.Bijective s ∧ ∀ l, ν l = σ (s l) := by
  have hinj : Function.Injective s := by
    refine slot_injective hν.2.1 hx s fun l m hlm hdj => ?_
    obtain ⟨v, hv⟩ := K.nonempty_of_mem _ (hσ.1 (s l))
    have hm := (hs m).2
    rw [← hlm] at hm
    exact Finset.disjoint_left.1 hdj ((hs l).2 hv) (hm hv)
  have hbij : Function.Bijective s := Finite.injective_iff_bijective.1 hinj
  have hsub : ∀ l, σ (s l) ⊆ ν l := fun l => (hs l).2.trans (hx.1 l).2
  have hdle : ∀ l ∈ Finset.univ, dims σ (s l) ≤ dims ν l := fun l _ => by
    have := Finset.card_le_card (hsub l)
    simp only [dims]
    omega
  have hsumσ : ∑ l, dims σ (s l) = ∑ j, dd j := by
    rw [hbij.sum_comp (dims σ)]
    exact hσ.prodDim_eq
  have heq : ∀ l ∈ Finset.univ, dims σ (s l) = dims ν l :=
    (Finset.sum_eq_sum_iff_of_le hdle).1
      (le_antisymm (Finset.sum_le_sum hdle) (by rw [hsumσ]; exact hν.prodDim_le))
  refine ⟨hbij, fun l => ?_⟩
  have h1 := heq l (Finset.mem_univ _)
  have hne := (K.nonempty_of_mem _ (hσ.1 (s l))).card_pos
  simp only [dims] at h1
  exact (eq_of_subset_of_card_le (hsub l) (by omega)).symm

/-- `GPOn` on `W` only depends on the values of the map on `W`. -/
private theorem gpOn_congr_on {M d : ℕ} {ι : Type*} {C : ι → Set (Fin M → ℝ)} {n : ι → ℕ}
    {f f' : (Fin M → ℝ) → Fin d → ℝ} {W : Set (Fin M → ℝ)} (h : GPOn C n f W)
    (hff' : EqOn f f' W) : GPOn C n f' W := fun m k hm =>
  (h m k hm).mono (fun z hz => ⟨hz.1, hz.2.1, fun j j' => by
    rw [hff' (hz.1 j).2, hff' (hz.1 j').2]
    exact hz.2.2 j j'⟩) le_rfl

variable {r d : ℕ} {D : DisjData r d} {i : ℕ} {hi : i + 1 < r}
  {g : (Fin (D.N + 1) → ℝ) → Fin d → ℝ} {δ : (Fin (D.qq i) → ℝ) → Fin d → ℝ}
  {wX wY : Fin (D.qq i) → ℝ} {AX AY : (Fin (D.qq i) → ℝ) →ᵃ[ℝ] Fin d → ℝ}
  {S : D.StepPre i hi g δ wX wY AX AY}

/-- `W.gt` maps `P` into `U`. -/
private theorem gt_le_of_P (hi2 : i + 2 = r) {ρ₁ : ℝ} (W : S.Whit ρ₁)
    {p : Fin (D.N + 1) → ℝ} (hp : p ∈ D.K.space) (hP : max (W.h (g p)) (S.cut p) ≤ 0) :
    W.h (W.gt p) ≤ 0 := by
  obtain ⟨u, hu, hhu, rfl⟩ := W.mem_P hi2 hp hP
  have h : W.gt (S.Tp u) = W.F' (S.Tpinv (S.Tp u)) := ite_eq_left hP
  rw [h, S.Tpinv_Tp]
  exact W.F'_maps u hu hhu

/-- **The margin**: the coincidence tuples of `W.gt` with a point in `P` stay apart. -/
private theorem exists_margin_P (hg : D.StepInv i g) (hi2 : i + 2 = r) (L : S.Loc)
    (W : S.Whit L.ρ₁) :
    ∃ m > 0, ∀ ν, IsPiCell D.K D.dd ν → ∀ x : Fin r → Fin (D.N + 1) → ℝ,
      (∀ k, x k ∈ face (ν k)) → ∀ k₀, max (W.h (g (x k₀))) (S.cut (x k₀)) ≤ 0 →
      ∀ z, ∃ k, m ≤ dist z (W.gt (x k)) := by
  have hgtc : ContinuousOn W.gt D.K.space :=
    (W.gt_pl hg hi2).isPiecewiseAffineOn.continuousOn
  have hφc : ContinuousOn (fun p => max (W.h (g p)) (S.cut p)) D.K.space :=
    ((W.h_pl.comp hg.gp.1.isPiecewiseAffineOn (mapsTo_univ _ _)).max
      (S.cut_pl.mono (subset_univ _))).continuousOn
  have hPc : IsClosed (D.K.space ∩ (fun p => max (W.h (g p)) (S.cut p)) ⁻¹' Iic 0) :=
    hφc.preimage_isClosed_of_isClosed D.K.isCompact_space.isClosed isClosed_Iic
  obtain ⟨m, hm, hmC⟩ := exists_margin_of_isCompact (f := W.gt)
    (C := ⋃ q : {ν // IsPiCell D.K D.dd ν} × Fin r, (Set.univ.pi fun k => face (q.1.1 k)) ∩
      (fun x => x q.2) ⁻¹' (D.K.space ∩ (fun p => max (W.h (g p)) (S.cut p)) ⁻¹' Iic 0))
    (isCompact_iUnion fun q => (isCompact_univ_pi fun k => isCompact_closedFace _).inter_right
      (hPc.preimage (continuous_apply q.2)))
    (fun k => hgtc.comp (continuous_apply k).continuousOn fun x hx => by
      obtain ⟨q, hxq, -⟩ := Set.mem_iUnion.1 hx
      exact face_subset_space (q.1.2.1 k) (hxq k (Set.mem_univ k)))
    (fun x hx => by
      obtain ⟨⟨⟨ν, hν⟩, k₀⟩, hxν, hxP⟩ := Set.mem_iUnion.1 hx
      by_contra hcon
      push Not at hcon
      have h1 := W.no_coin hi2 L hν ⟨fun k => hxν k (Set.mem_univ k), hcon⟩ k₀
      have h2 := gt_le_of_P hi2 W hxP.1 hxP.2
      linarith)
  exact ⟨m, hm, fun ν hν x hx k₀ hk₀ => hmC x (Set.mem_iUnion.2
    ⟨(⟨ν, hν⟩, k₀), fun k _ => hx k, face_subset_space (hν.1 k₀) (hx k₀), hk₀⟩)⟩

/-- A top coincidence of `g` with a point mapped into `U` is a permutation of `x` or of `y`. -/
private theorem perm_of_le (hg : D.StepInv i g) {ρ₁ : ℝ} (W : S.Whit ρ₁)
    {ν : Fin r → Finset (Fin (D.N + 1))} (hν : IsCell D.K D.dd ((r - 1) * d) ν)
    {x : Fin r → Fin (D.N + 1) → ℝ} (hx : x ∈ interPts g ν) {k : Fin r}
    (hk : W.h (g (x k)) ≤ 0) :
    ∃ s : Fin r → Fin r, Function.Bijective s ∧ (∀ l, ν l = D.σ (s l)) ∧
      ((∀ l, x l = D.x (s l)) ∨ ∀ l, x l = D.y (s l)) := by
  have hxK : ∀ l, x l ∈ D.K.space := fun l => face_subset_space (hν.1.1 l) (hx.1 l)
  rcases W.thin_coin ν hν x hx k hk with h | h
  · choose s hs using fun l => hg.eq_x_of_eq_X (hxK l) (by rw [hx.2 l k, h])
    obtain ⟨hbij, hνs⟩ := slot_eq D.exact hν.1 hx s fun l => by
      rw [hs l]
      exact openFace_subset_upCone subset_rfl (D.x_mem_openFace (s l))
    exact ⟨s, hbij, hνs, Or.inl hs⟩
  · choose s hs using fun l => hg.eq_y_of_eq_Y (hxK l) (by rw [hx.2 l k, h])
    obtain ⟨hbij, hνs⟩ := slot_eq D.exact hν.1 hx s fun l => by
      rw [hs l]
      exact openFace_subset_upCone subset_rfl (D.y_mem_openFace (s l))
    exact ⟨s, hbij, hνs, Or.inr hs⟩

/-- **The last step**, after the Whitney move, inside the region: `TopComb.PLTop.DisjLast` with the
approximation so close that the images of `P` stay in `W`. -/
theorem Region.Inv.final_of_whit {R : Region D} (hR : R.Inv i g) (hi2 : i + 2 = r) (L : S.Loc)
    (W : S.Whit L.ρ₁) (hT : S.Tp '' unitCube _ ⊆ R.O ⟨i + 1, hi⟩)
    (hWR : {z | W.h z ≤ 0} ⊆ R.W) :
    ∃ f', D.Concl f' ∧ (∀ p ∈ D.K.space, (∀ j, p ∉ openFace (D.σ j) ∩ R.O j) → f' p = D.f p) ∧
      ∀ j, MapsTo f' (openFace (D.σ j) ∩ R.O j) R.W := by
  have hg := hR.inv
  have hgpl : TauCeti.IsPiecewiseAffineOn g D.K.space := hg.gp.1.isPiecewiseAffineOn
  have hφpl : TauCeti.IsPiecewiseAffineOn (fun p => max (W.h (g p)) (S.cut p)) D.K.space :=
    (W.h_pl.comp hgpl (mapsTo_univ _ _)).max (S.cut_pl.mono (subset_univ _))
  have hφc := hφpl.continuousOn
  have hCK : ⋃ ρ : D.K.faces, face (ρ : Finset (Fin (D.N + 1))) = D.K.space := by
    rw [Cx.space_eq_biUnion_face, Set.biUnion_eq_iUnion]
  -- C5, fixed on `A = |K| ∩ {φ ≥ 0}`, within the margin
  have hgtA : EqOn g W.gt (D.K.space ∩ {p | 0 ≤ max (W.h (g p)) (S.cut p)}) :=
    fun p hp => (W.gt_eq hi2 hp.1 hp.2).symm
  obtain ⟨m₁, hm₁, hmP₁⟩ := exists_margin_P hg hi2 L W
  obtain ⟨m₂, hm₂, hmW⟩ := W.U_ball.isCompact.exists_thickening_subset_open R.isOpen_W hWR
  obtain ⟨m, hm, hle₁, hle₂⟩ : ∃ m > 0, m ≤ m₁ ∧ m ≤ m₂ :=
    ⟨min m₁ m₂, lt_min hm₁ hm₂, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨f', hf'pl, hf'A, hf'd, hf'gp⟩ := PLGen.exists_gpOn_approx_rel d (D.N + 1) D.K.faces
    (fun ρ => face (ρ : Finset (Fin (D.N + 1)))) (fun ρ => #(ρ : Finset (Fin (D.N + 1))) - 1)
    (fun ρ => isPolytopeLE_face (D.K.nonempty_of_mem _ ρ.2)) W.gt
    (by rw [hCK]; exact (W.gt_pl hg hi2).isPiecewiseAffineOn)
    (D.K.space ∩ {p | 0 ≤ max (W.h (g p)) (S.cut p)})
    ((isPolyhedron_space D.K).inter_superlevel hφpl 0)
    (gpOn_congr_on (((isStrongGP_iff_gpOn D.K g).1 hg.sgp).mono (subset_univ _)) hgtA)
    (((hg.sgp.isPieceInjOn hg.gp.1 fun ρ hρ => by
      have := D.card_faces ρ hρ
      omega).mono inter_subset_left).congr hgtA) m hm
  rw [hCK] at hf'pl hf'd
  have hf'c : ContinuousOn f' D.K.space := hf'pl.continuousOn
  -- off `P`, `f' = g`
  have hf'g : ∀ p ∈ D.K.space, 0 < max (W.h (g p)) (S.cut p) → f' p = g p := fun p hp h =>
    (hf'A ⟨hp, h.le⟩).trans (W.gt_eq hi2 hp h.le)
  -- the coincidences of `f'`: those of `g` with no point in `P`
  have hnoP : ∀ ν, IsPiCell D.K D.dd ν → ∀ x ∈ interPts f' ν, ∀ k,
      0 < max (W.h (g (x k))) (S.cut (x k)) := by
    intro ν hν x hx k
    by_contra hk
    push Not at hk
    have hxK : ∀ l, x l ∈ D.K.space := fun l => face_subset_space (hν.1 l) (hx.1 l)
    obtain ⟨l, hl⟩ := hmP₁ ν hν x hx.1 k hk (f' (x k))
    rw [hx.2 k l] at hl
    exact absurd (hf'd (x l) (hxK l)) (not_lt.2 (hle₁.trans hl))
  have hsub : ∀ ν, IsPiCell D.K D.dd ν → ∀ x ∈ interPts f' ν,
      x ∈ interPts g ν ∧ ∀ k, 0 < max (W.h (g (x k))) (S.cut (x k)) := by
    intro ν hν x hx
    have hxK : ∀ k, x k ∈ D.K.space := fun k => face_subset_space (hν.1 k) (hx.1 k)
    have hpos := hnoP ν hν x hx
    refine ⟨⟨hx.1, fun a b => ?_⟩, hpos⟩
    rw [← hf'g _ (hxK a) (hpos a), ← hf'g _ (hxK b) (hpos b)]
    exact hx.2 a b
  have hsup : ∀ ν, IsPiCell D.K D.dd ν → ∀ x ∈ interPts g ν,
      (∀ k, 0 < max (W.h (g (x k))) (S.cut (x k))) → x ∈ interPts f' ν := by
    intro ν hν x hx hpos
    have hxK : ∀ k, x k ∈ D.K.space := fun k => face_subset_space (hν.1 k) (hx.1 k)
    refine ⟨hx.1, fun a b => ?_⟩
    rw [hf'g _ (hxK a) (hpos a), hf'g _ (hxK b) (hpos b)]
    exact hx.2 a b
  -- near its coincidences, `f' = g` on the faces
  have hagr : ∀ ν, IsPiCell D.K D.dd ν → ∀ x ∈ interPts f' ν, ∀ k,
      AgreeNear g f' (ν k) (x k) := by
    intro ν hν x hx k
    have hxK := face_subset_space (hν.1 k) (hx.1 k)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1
      ((hφc (x k) hxK) (Ioi_mem_nhds ((hsub ν hν x hx).2 k)))
    refine ⟨ε, hε, fun z hz hd => ?_⟩
    have hzK := face_subset_space (hν.1 k) hz
    exact (hf'g z hzK (hball ⟨Metric.mem_ball.2 hd, hzK⟩)).symm
  have hsign : ∀ ν, IsCell D.K D.dd ((r - 1) * d) ν → ∀ x ∈ interPts f' ν,
      localSign f' ν x = localSign g ν x := fun ν hν x hx =>
    (localSign_congr (fun k => (((hg.gp.2.2.2 ν hν).2 x (hsub ν hν.1 x hx).1).1 k).1)
      (hagr ν hν.1 x hx)).symm
  -- `x_{i+1}` and `y_{i+1}` are in `P`
  have hX : W.h D.X < 0 := W.disk_sub S.X_mem
  have hY : W.h D.Y < 0 := W.disk_sub S.Y_mem
  have hxP : max (W.h (g (D.x ⟨i + 1, hi⟩))) (S.cut (D.x ⟨i + 1, hi⟩)) ≤ 0 := by
    refine max_le (by rw [hg.g_x]; exact hX.le) ?_
    rw [← S.Tp_uXp]
    exact ((S.cut_face_lt _ (openFace_subset_face _
      (S.Tp_sub ⟨_, interior_subset S.uXp_mem, rfl⟩))).2 ⟨_, S.uXp_mem, rfl⟩).le
  have hyP : max (W.h (g (D.y ⟨i + 1, hi⟩))) (S.cut (D.y ⟨i + 1, hi⟩)) ≤ 0 := by
    refine max_le (by rw [hg.g_y]; exact hY.le) ?_
    rw [← S.Tp_uYp]
    exact ((S.cut_face_lt _ (openFace_subset_face _
      (S.Tp_sub ⟨_, interior_subset S.uYp_mem, rfl⟩))).2 ⟨_, S.uYp_mem, rfl⟩).le
  refine ⟨f', ⟨⟨isPLOn_of_isPiecewiseAffineOn hf'pl, hf'c, fun ν hν hlt => ?_, fun ν hν => ?_⟩,
    (isStrongGP_iff_gpOn D.K f').2 hf'gp, fun p hp hpc => ?_, fun ν hν hπ => ?_, ?_,
    fun z hz => ?_, fun ν hν z hz k => ?_⟩, fun p hp hoff => ?_, fun j p hpj => ?_⟩
  · -- the low cells
    refine Set.eq_empty_of_subset_empty fun x hx => ?_
    rw [← hg.gp.2.2.1 ν hν hlt]
    exact (hsub ν hν x hx).1
  · -- the top cells
    obtain ⟨hfin, hall⟩ := hg.gp.2.2.2 ν hν
    refine ⟨hfin.subset fun x hx => (hsub ν hν.1 x hx).1, fun x hx => ?_⟩
    obtain ⟨hloc, hs⟩ := hall x (hsub ν hν.1 x hx).1
    refine ⟨fun k => ⟨(hloc k).1, isAffineNear_congr (hagr ν hν.1 x hx k) (hloc k).2⟩, ?_⟩
    rw [hsign ν hν x hx]
    exact hs
  · -- off the cones
    have hpos : 0 < max (W.h (g p)) (S.cut p) :=
      not_le.1 fun h => hpc _ (S.cut_upCone p hp (le_of_max_le_right h))
    rw [hf'g p hp hpos]
    exact hg.eq_off p hp fun j _ => hpc j
  · -- the top cells off the orbit of `σ`
    have hall : ∀ x ∈ interPts g ν, ∀ k, 0 < max (W.h (g (x k))) (S.cut (x k)) := by
      intro x hx k
      by_contra hk
      push Not at hk
      obtain ⟨s, hs, hνs, -⟩ := perm_of_le hg W hν hx (le_of_max_le_left hk)
      exact hπ (Equiv.ofBijective s hs).symm (funext fun l => by
        rw [tupAct_apply, Equiv.symm_symm, Equiv.ofBijective_apply, hνs])
    have heq : interPts f' ν = interPts g ν := Set.Subset.antisymm
      (fun x hx => (hsub ν hν.1 x hx).1) fun x hx => hsup ν hν.1 x hx (hall x hx)
    refine ⟨heq.trans (hg.top ν hν).1, fun z hz => ?_⟩
    rw [hsign ν hν z hz]
    exact (hg.top ν hν).2 z (hsub ν hν.1 z hz).1
  · -- the cell `σ`
    ext x
    constructor
    · intro hx
      obtain ⟨hxg, hpos⟩ := hsub D.σ D.isCell.1 x hx
      refine ⟨(hg.top D.σ D.isCell).1 ▸ hxg, ?_⟩
      rintro (rfl | rfl)
      · exact absurd (hpos ⟨i + 1, hi⟩) (not_lt.2 hxP)
      · exact absurd (hpos ⟨i + 1, hi⟩) (not_lt.2 hyP)
    · rintro ⟨hx, hxy⟩
      have hxg : x ∈ interPts g D.σ := (hg.top D.σ D.isCell).1 ▸ hx
      refine hsup D.σ D.isCell.1 x hxg fun k => ?_
      by_contra hk
      push Not at hk
      obtain ⟨s, -, hνs, hxs⟩ := perm_of_le hg W D.isCell hxg (le_of_max_le_left hk)
      have hsid : ∀ l, s l = l := fun l => by
        by_contra hne
        obtain ⟨v, hv⟩ := D.K.nonempty_of_mem _ (D.exact.1 l)
        exact Finset.disjoint_left.1 (D.exact.2.1 (s l) l hne) (by rw [← hνs l]; exact hv) hv
      rcases hxs with h | h
      · exact hxy (Or.inl (funext fun l => by rw [h, hsid]))
      · exact hxy (Or.inr (funext fun l => by rw [h, hsid]))
  · -- the signs on `σ`
    rw [hsign D.σ D.isCell z hz]
    exact (hg.top D.σ D.isCell).2 z (hsub D.σ D.isCell.1 z hz).1
  · -- the image points of the top coincidences: `f' = g` there, and `g` keeps those of `f`
    obtain ⟨hzg, hpos⟩ := hsub ν hν.1 z hz
    rw [hf'g _ (face_subset_space (hν.1.1 k) (hz.1 k)) (hpos k)]
    exact hg.top_val ν hν z hzg k
  · -- off the cells
    have hcut : 0 < S.cut p := lt_of_not_ge fun hc => hoff _ (R.mem_cell_of_cut_le hT hp hc)
    rw [hf'g p hp (lt_max_of_lt_right hcut)]
    exact hR.eq_off p hp hoff
  · -- the images of the cells
    have hp : p ∈ D.K.space := face_subset_space (D.exact.1 j) (openFace_subset_face _ hpj.1)
    by_cases hP : max (W.h (g p)) (S.cut p) ≤ 0
    · exact hmW (Metric.mem_thickening_iff.2
        ⟨W.gt p, gt_le_of_P hi2 W hp hP, (hf'd p hp).trans_le hle₂⟩)
    · rw [hf'g p hp (not_le.1 hP)]
      exact hR.maps j hpj

/-- **The global disjunction theorem inside a region.** The map `f'` satisfies the conclusion of
`TopComb.GlobalDisjunctionStmt`, differs from `f` only on the sets `relint σⱼ ∩ Oⱼ`, and maps these
sets into `W`. -/
theorem Region.exists_disjunction (R : Region D) :
    ∃ f', D.Concl f' ∧ (∀ p ∈ D.K.space, (∀ j, p ∉ openFace (D.σ j) ∩ R.O j) → f' p = D.f p) ∧
      ∀ j, MapsTo f' (openFace (D.σ j) ∩ R.O j) R.W := by
  have h2 := D.two_le
  obtain ⟨g, hg⟩ := R.exists_inv (r - 2) (by omega)
  obtain ⟨δ, wX, wY, AX, AY, hδ, hδW⟩ := hg.ball
  obtain ⟨S, hSW, hT⟩ := R.exists_stepPre (hi := by omega) hg.inv hδ (hg.maps _) hδW
  obtain ⟨L⟩ := S.exists_loc hg.inv hδ
  obtain ⟨W, hW⟩ := exists_whit_sub hg.inv hδ (by omega) L R.isOpen_W hSW
  exact hg.final_of_whit (by omega) L W hT hW

end TopComb.TolerantTverberg.Dimension
