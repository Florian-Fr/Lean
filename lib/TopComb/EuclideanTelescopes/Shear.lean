module

public import TopComb.EuclideanTelescopes.GraphTubes
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Shears on compact sets

Let `U` be an open subset of a finite-dimensional normed space `F`, and let `e` be the open
embedding `(x, y) ↦ (x + δ(x) y / √(1 + ‖y‖²), x)` of `U × F` in itself. On every compact set `e`
agrees with a homeomorphism of `U × F` (`TopComb.exists_homeomorph_eqOn_graphTube`). Consequences:

* `TopComb.nonempty_homeomorph_of_stages`: an increasing union of copies of `U × F`, each contained
  in the next one by `e`, is homeomorphic to `U × F`.
* `TopComb.nonempty_homeomorph_prod_of_contractible`: if `U` is contractible, then `U × F` is
  homeomorphic to `F × F`.
-/

@[expose] public section

noncomputable section

open Set Topology Function Metric Filter

namespace TopComb

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A small Lipschitz perturbation of the identity of a complete normed space is bijective. -/
theorem bijective_add_of_lipschitz {g : F → F} {k : ℝ} (hk0 : 0 ≤ k) (hk : k < 1)
    (hg : ∀ x y, ‖g x - g y‖ ≤ k * ‖x - y‖) : Bijective fun x => x + g x := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  constructor
  · intro x y (hxy : x + g x = y + g y)
    have h1 : x - y = g y - g x := by
      rw [sub_eq_sub_iff_add_eq_add, hxy, add_comm]
    have h2 := hg y x
    rw [← h1, norm_sub_rev y x] at h2
    have h3 : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.1 (norm_eq_zero.1 h3)
  · intro w
    have hc : ContractingWith ⟨k, hk0⟩ fun x => w - g x := by
      refine ⟨by exact_mod_cast hk, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
      rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev]
      exact hg x y
    have h := hc.fixedPoint_isFixedPt
    refine ⟨hc.fixedPoint, ?_⟩
    have h' : w - g hc.fixedPoint = hc.fixedPoint := h
    exact eq_sub_iff_add_eq.1 h'.symm

/-- A homeomorphism of a finite-dimensional normed space which agrees with
`y ↦ y / √(1 + ‖y‖²)` on a given ball. -/
theorem exists_homeomorph_eqOn_ballSquash (M : ℝ) :
    ∃ g : F ≃ₜ F, ∀ y, ‖y‖ ≤ M → g y = ballSquash y := by
  let c : ℝ → ℝ := fun t => (√(1 + (min t M) ^ 2))⁻¹
  have hs (t : ℝ) : 0 < 1 + (min t M) ^ 2 := by positivity
  have hc : Continuous c :=
    (by fun_prop : Continuous fun t : ℝ => √(1 + (min t M) ^ 2)).inv₀ fun t =>
      (Real.sqrt_pos.2 (hs t)).ne'
  have hmono : StrictMonoOn (fun t => t * c t) (Ici 0) := by
    intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
    change x * (√(1 + (min x M) ^ 2))⁻¹ < y * (√(1 + (min y M) ^ 2))⁻¹
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_lt_div_iff₀ (Real.sqrt_pos.2 (hs x))
      (Real.sqrt_pos.2 (hs y))]
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (hs _).le, Real.sq_sqrt (hs _).le]
    have hxy2 : x ^ 2 < y ^ 2 := by nlinarith
    rcases le_total x M with h | h
    · rw [min_eq_left h]
      have h1 : (min y M) ^ 2 ≤ y ^ 2 := by
        have : 0 ≤ min y M := le_min hy (hx.trans h)
        nlinarith [min_le_left y M]
      nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg x)]
    · rw [min_eq_right h, min_eq_right (h.trans hxy.le)]
      nlinarith [sq_nonneg M]
  have htop : Tendsto (fun t => t * c t) atTop atTop := by
    have h1 : Tendsto (fun t => t * (√(1 + M ^ 2))⁻¹) atTop atTop :=
      tendsto_id.atTop_mul_const (by positivity)
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop M] with t ht
    simp only [c, min_eq_right ht]
  obtain ⟨g, hg⟩ := exists_radial_homeomorph (E := F) hc
    (fun t _ => inv_pos.2 (Real.sqrt_pos.2 (hs t))) hmono htop
  refine ⟨g, fun y hy => ?_⟩
  rw [hg]
  simp only [c, min_eq_left hy, ballSquash]

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- A homeomorphism of `F × F` which preserves `U × F` restricts to `U × F`. -/
theorem exists_homeomorph_restrict {U : Set F} (Ψ : F × F ≃ₜ F × F)
    (hΨ : ∀ p, (Ψ p).1 ∈ U ↔ p.1 ∈ U) :
    ∃ Φ : U × F ≃ₜ U × F, ∀ p, Prod.map Subtype.val id (Φ p) = Ψ (Prod.map Subtype.val id p) := by
  have hΨ' (p) : (Ψ.symm p).1 ∈ U ↔ p.1 ∈ U := by
    rw [← hΨ, Ψ.apply_symm_apply]
  exact ⟨{ toFun := fun p => (⟨(Ψ (p.1, p.2)).1, (hΨ _).2 p.1.2⟩, (Ψ (p.1, p.2)).2)
           invFun := fun p =>
            (⟨(Ψ.symm (p.1, p.2)).1, (hΨ' _).2 p.1.2⟩, (Ψ.symm (p.1, p.2)).2)
           left_inv := fun p => by simp
           right_inv := fun p => by simp
           continuous_toFun := by fun_prop
           continuous_invFun := by fun_prop }, fun p => rfl⟩

/-- **Translations with compact support**: let `K` be a compact subset of the open set `U` and
`D > 0`. For all large `N` there is a homeomorphism of `U × F` which carries `(x, z)` to
`(x + z / N, z)` if `x ∈ K` and `‖z‖ ≤ D`. -/
theorem exists_homeomorph_translate {U K : Set F} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) (hne : K.Nonempty) {D : ℝ} (hD : 0 < D) :
    ∃ N : ℕ, 0 < N ∧ ∃ Φ : U × F ≃ₜ U × F, ∀ p : U × F, (p.1 : F) ∈ K → ‖p.2‖ ≤ D →
      ((Φ p).1 : F) = p.1 + (N : ℝ)⁻¹ • p.2 ∧ (Φ p).2 = p.2 := by
  have : ProperSpace F := FiniteDimensional.proper_real F
  obtain ⟨η, hη, hηU⟩ := hK.exists_thickening_subset_open hU hKU
  let l : F → ℝ := fun x => max (1 - infDist x K / η) 0
  have hl0 (x) (hx : x ∉ U) : l x = 0 := by
    refine max_eq_right (sub_nonpos.2 ((one_le_div hη).2 (not_lt.1 fun h => hx (hηU ?_))))
    exact (mem_thickening_iff_infDist_lt hne).2 h
  have hl1 (x) (hx : x ∈ K) : l x = 1 := by
    simp only [l, infDist_zero_of_mem hx, zero_div, sub_zero]
    exact max_eq_left zero_le_one
  have hlc : Continuous l := by
    have := continuous_infDist_pt K
    fun_prop
  have hlb (x) : |l x| ≤ 1 := by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ (div_nonneg infDist_nonneg hη.le)) zero_le_one
  have hlL (x y) : |l x - l y| ≤ ‖x - y‖ / η := by
    refine (abs_max_sub_max_le_abs (1 - infDist x K / η) (1 - infDist y K / η) 0).trans ?_
    rw [sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_of_pos hη, abs_sub_comm]
    gcongr
    rw [← dist_eq_norm, ← Real.dist_eq]
    exact ((lipschitz_infDist_pt K).dist_le_mul x y).trans_eq (by simp)
  let f : F → F := fun z => (D / max D ‖z‖) • z
  have hmax (z : F) : 0 < max D ‖z‖ := lt_max_of_lt_left hD
  have hfc : Continuous f :=
    (continuous_const.div (continuous_const.max continuous_norm) fun z => (hmax z).ne').smul
      continuous_id
  have hf (z) (hz : ‖z‖ ≤ D) : f z = z := by
    simp only [f, max_eq_left hz, div_self hD.ne', one_smul]
  have hfb (z) : ‖f z‖ ≤ D := by
    rw [norm_smul, Real.norm_of_nonneg (div_pos hD (hmax z)).le, div_mul_eq_mul_div,
      div_le_iff₀ (hmax z)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hD.le
  obtain ⟨N, hN⟩ := exists_nat_gt (D / η)
  have hN0 : (0 : ℝ) < N := (div_pos hD hη).trans hN
  have hNi : 0 < (N : ℝ)⁻¹ := inv_pos.2 hN0
  let P : F × F → F × F := fun p => (p.1 + (l p.1 * (N : ℝ)⁻¹) • f p.2, p.2)
  have hP : Continuous P := by fun_prop
  have hslice (z : F) : Bijective fun x => x + (l x * (N : ℝ)⁻¹) • f z := by
    refine bijective_add_of_lipschitz (k := D / η * (N : ℝ)⁻¹) (by positivity) ?_ fun x y => ?_
    · rwa [← div_eq_mul_inv, div_lt_one hN0]
    · rw [← sub_smul, ← sub_mul, norm_smul, norm_mul, Real.norm_of_nonneg hNi.le, Real.norm_eq_abs]
      calc |l x - l y| * (N : ℝ)⁻¹ * ‖f z‖ ≤ ‖x - y‖ / η * (N : ℝ)⁻¹ * D := by
            gcongr
            · exact hlL x y
            · exact hfb z
        _ = D / η * (N : ℝ)⁻¹ * ‖x - y‖ := by ring
  have hPb : Bijective P := by
    constructor
    · rintro ⟨x, z⟩ ⟨y, w⟩ h
      obtain rfl : z = w := congrArg Prod.snd h
      exact Prod.ext ((hslice z).1 (congrArg Prod.fst h)) rfl
    · rintro ⟨w, z⟩
      obtain ⟨x, hx⟩ := (hslice z).2 w
      exact ⟨(x, z), Prod.ext hx rfl⟩
  have hPt : Tendsto (fun p => ‖P p‖) (cocompact (F × F)) atTop := by
    have h1 : Tendsto (fun p : F × F => ‖p‖ - (N : ℝ)⁻¹ * D) (cocompact (F × F)) atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_norm_cocompact_atTop
    refine tendsto_atTop_mono (fun p => ?_) h1
    have h2 : p = P p - ((l p.1 * (N : ℝ)⁻¹) • f p.2, 0) :=
      Prod.ext (by simp [P]) (by simp [P])
    have h3 : ‖((l p.1 * (N : ℝ)⁻¹) • f p.2, (0 : F))‖ ≤ (N : ℝ)⁻¹ * D := by
      rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _), norm_smul, norm_mul,
        Real.norm_of_nonneg hNi.le, Real.norm_eq_abs]
      calc |l p.1| * (N : ℝ)⁻¹ * ‖f p.2‖ ≤ 1 * (N : ℝ)⁻¹ * D := by
            gcongr
            · exact hlb _
            · exact hfb _
        _ = _ := by ring
    have h4 : ‖p‖ ≤ ‖P p‖ + ‖((l p.1 * (N : ℝ)⁻¹) • f p.2, (0 : F))‖ :=
      (congrArg norm h2).trans_le (norm_sub_le _ _)
    linarith
  obtain ⟨Ψ, hΨ⟩ := exists_homeomorph_of_tendsto_norm hP hPb hPt
  have hfix (p : F × F) (hp : p.1 ∉ U) : Ψ p = p := by
    rw [hΨ]
    simp only [P, hl0 p.1 hp, zero_mul, zero_smul, add_zero]
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_restrict (U := U) Ψ fun p => by
    constructor
    · intro h
      by_contra hp
      rw [hfix p hp] at h
      exact hp h
    · intro h
      by_contra hp
      have h1 := Ψ.injective (hfix (Ψ p) hp)
      rw [h1] at hp
      exact hp h
  refine ⟨N, by exact_mod_cast hN0, Φ, fun p hp hpD => ?_⟩
  have h := hΦ p
  rw [hΨ] at h
  refine ⟨(congrArg (fun a : F × F => a.1) h).trans ?_, congrArg (fun a : F × F => a.2) h⟩
  simp only [P, Prod.map_fst, Prod.map_snd, id, hl1 _ hp, one_mul, hf _ hpD]

variable {U : Set F} {δ : U → ℝ}

/-- **Shears agree with homeomorphisms on compact sets**: on a compact subset of `U × F` the open
embedding `(x, y) ↦ (x + δ(x) y / √(1 + ‖y‖²), x)` agrees with a homeomorphism of `U × F`. -/
theorem exists_homeomorph_eqOn_graphTube (hU : IsOpen U) (hδ : ∀ w, 0 < δ w)
    (hball : ∀ w : U, ball (w : F) (δ w) ⊆ U) (hδc : Continuous δ) {C : Set (U × F)}
    (hC : IsCompact C) :
    ∃ Φ : U × F ≃ₜ U × F, EqOn Φ (graphTube hδ hball Subtype.val id) C := by
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · exact ⟨.refl _, fun _ h => h.elim⟩
  obtain ⟨M, hM⟩ : ∃ M, ∀ p ∈ C, ‖p.2‖ ≤ M := by
    obtain ⟨M, hM⟩ := (hC.image continuous_snd).isBounded.exists_norm_le
    exact ⟨M, fun p hp => hM _ (mem_image_of_mem _ hp)⟩
  obtain ⟨g, hg⟩ := exists_homeomorph_eqOn_ballSquash (F := F) M
  -- first `(x, y) ↦ (x, δ(x) g(y))`
  let P₁ : U × F ≃ₜ U × F :=
    { toFun := fun p => (p.1, δ p.1 • g p.2)
      invFun := fun p => (p.1, g.symm ((δ p.1)⁻¹ • p.2))
      left_inv := fun p => by simp [inv_smul_smul₀ (hδ p.1).ne']
      right_inv := fun p => by simp [smul_inv_smul₀ (hδ p.1).ne']
      continuous_toFun := by fun_prop
      continuous_invFun := by
        have : Continuous fun p : U × F => (δ p.1)⁻¹ :=
          (hδc.comp continuous_fst).inv₀ fun p => (hδ p.1).ne'
        fun_prop }
  -- last `(w, z) ↦ (w, w - z)`
  let P₃ : U × F ≃ₜ U × F :=
    { toFun := fun p => (p.1, (p.1 : F) - p.2)
      invFun := fun p => (p.1, (p.1 : F) - p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let q : (U × F) × ℝ → F := fun p => p.1.1 + p.2 • δ p.1.1 • ballSquash p.1.2
  have hq : Continuous q := by
    have := continuous_ballSquash (E := F)
    fun_prop
  let K : Set F := q '' (C ×ˢ Icc 0 1)
  have hK : IsCompact K := (hC.prod isCompact_Icc).image hq
  have hKU : K ⊆ U := by
    rintro _ ⟨⟨p, s⟩, ⟨-, hs⟩, rfl⟩
    refine hball p.1 ?_
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, norm_smul,
      Real.norm_of_nonneg (hδ _).le, Real.norm_of_nonneg hs.1]
    calc s * (δ p.1 * ‖ballSquash p.2‖) ≤ 1 * (δ p.1 * ‖ballSquash p.2‖) := by
          have := (hδ p.1).le
          gcongr
          exact hs.2
      _ < δ p.1 := by
          rw [one_mul]
          exact mul_lt_of_lt_one_right (hδ _) (norm_ballSquash_lt _)
  have hKne : K.Nonempty := (hCne.prod ⟨0, by simp⟩).image q
  obtain ⟨D, hD⟩ : ∃ D, ∀ p ∈ C, ‖δ p.1 • ballSquash p.2‖ ≤ D := by
    have hc : Continuous fun p : U × F => δ p.1 • ballSquash p.2 := by
      have := continuous_ballSquash (E := F)
      fun_prop
    obtain ⟨D, hD⟩ := (hC.image hc).isBounded.exists_norm_le
    exact ⟨D, fun p hp => hD _ (mem_image_of_mem _ hp)⟩
  obtain ⟨N, hN, Φ, hΦ⟩ := exists_homeomorph_translate hU hK hKU hKne (lt_max_of_lt_right one_pos :
    0 < max D 1)
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  refine ⟨(P₁.trans (Φ ^ N)).trans P₃, fun p hp => ?_⟩
  let z := δ p.1 • ballSquash p.2
  have hiter (i : ℕ) (hi : i ≤ N) : (((Φ ^ i) (p.1, z)).1 : F) = p.1 + ((i : ℝ) * (N : ℝ)⁻¹) • z ∧
      ((Φ ^ i) (p.1, z)).2 = z := by
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨h1, h2⟩ := ih (by omega)
      rw [pow_succ', show (Φ * Φ ^ i) (p.1, z) = Φ ((Φ ^ i) (p.1, z)) from rfl]
      obtain ⟨h3, h4⟩ := hΦ ((Φ ^ i) (p.1, z)) (by
        rw [h1]
        refine ⟨(p, (i : ℝ) * (N : ℝ)⁻¹), ⟨hp, by positivity, ?_⟩, rfl⟩
        rw [← div_eq_mul_inv]
        exact div_le_one_of_le₀ (by exact_mod_cast (by omega : i ≤ N)) (by positivity)) (by
        rw [h2]
        exact (hD p hp).trans (le_max_left _ _))
      refine ⟨?_, h4.trans h2⟩
      rw [h3, h1, h2, add_assoc, ← add_smul]
      push_cast
      ring_nf
  obtain ⟨h1, h2⟩ := hiter N le_rfl
  rw [mul_inv_cancel₀ hN', one_smul] at h1
  have h0 : P₁ p = (p.1, z) := Prod.ext rfl (congrArg (δ p.1 • ·) (hg _ (hM p hp)))
  change P₃ ((Φ ^ N) (P₁ p)) = _
  rw [h0]
  refine Prod.ext (Subtype.ext h1) ?_
  change (((Φ ^ N) (p.1, z)).1 : F) - ((Φ ^ N) (p.1, z)).2 = p.1
  rw [h1, h2, add_sub_cancel_right]

/-- **Increasing unions of copies of `U × F`.** Let `j₀, j₁, …` be open embeddings of `U × F` in `Y`
with `jₙ₊₁ ∘ e = jₙ` for the open embedding `e(x, y) = (x + δ(x) y / √(1 + ‖y‖²), x)`, such that
every compact set of `Y` lies in the image of some `jₙ`. Then `Y` is homeomorphic to `U × F`. -/
theorem nonempty_homeomorph_of_stages (hU : IsOpen U) (hδ : ∀ w, 0 < δ w)
    (hball : ∀ w : U, ball (w : F) (δ w) ⊆ U) (hδc : Continuous δ) {Y : Type*} [TopologicalSpace Y]
    {j : ℕ → U × F → Y} (hj : ∀ n, IsOpenEmbedding (j n))
    (hje : ∀ n p, j (n + 1) (graphTube hδ hball Subtype.val id p) = j n p)
    (hcpt : ∀ C : Set Y, IsCompact C → ∃ n, C ⊆ range (j n)) : Nonempty (U × F ≃ₜ Y) := by
  have : ProperSpace F := FiniteDimensional.proper_real F
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  have : SigmaCompactSpace Y := by
    have h : ⋃ n, range (j n) = univ := eq_univ_of_forall fun y => by
      obtain ⟨n, hn⟩ := hcpt {y} isCompact_singleton
      exact mem_iUnion.2 ⟨n, hn rfl⟩
    exact isSigmaCompact_univ_iff.1 (h ▸ isSigmaCompact_iUnion _ fun n =>
      isSigmaCompact_range (hj n).continuous)
  have hmono : Monotone fun n => range (j n) := monotone_nat_of_le_succ fun n => by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, hje n x⟩
  refine nonempty_homeomorph_of_engulfing
    (P := {f | ∃ (n : ℕ) (Ψ : U × F ≃ₜ U × F), f = j n ∘ Ψ}) ⟨_, 0, .refl _, rfl⟩ ?_ ?_
  · rintro _ ⟨n, Ψ, rfl⟩
    exact (hj n).comp Ψ.isOpenEmbedding
  · rintro _ ⟨n, Ψ, rfl⟩ K hK C hC
    obtain ⟨m, hm⟩ := hcpt C hC
    -- pass to later stages
    have key (i : ℕ) : ∃ Ψ' : U × F ≃ₜ U × F, EqOn (j (n + i) ∘ Ψ') (j n ∘ Ψ) K := by
      induction i with
      | zero => exact ⟨Ψ, fun _ _ => rfl⟩
      | succ i ih =>
        obtain ⟨Ψ', hΨ'⟩ := ih
        obtain ⟨Φ, hΦ⟩ := exists_homeomorph_eqOn_graphTube hU hδ hball hδc
          (hK.image Ψ'.continuous)
        refine ⟨Ψ'.trans Φ, fun x hx => ?_⟩
        rw [← hΨ' hx, comp_apply, comp_apply, Homeomorph.trans_apply, hΦ (mem_image_of_mem _ hx),
          ← add_assoc, hje]
    obtain ⟨Ψ', hΨ'⟩ := key m
    refine ⟨_, ⟨n + m, Ψ', rfl⟩, hΨ', ?_⟩
    rw [range_comp, Ψ'.surjective.range_eq, image_univ]
    exact hm.trans (hmono (Nat.le_add_left m n))

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- For an open subset `U` of a normed space there is a continuous function `δ : U → (0, ∞)` such
that the ball of radius `δ(w)` about `w` lies in `U`. It is invariant under all isometries which
preserve `U`. -/
theorem exists_continuous_radius (hU : IsOpen U) : ∃ δ : U → ℝ, Continuous δ ∧ (∀ w, 0 < δ w) ∧
    (∀ w : U, ball (w : F) (δ w) ⊆ U) ∧ ∀ (g : F ≃ᵢ F) (hg : ∀ x, g x ∈ U ↔ x ∈ U) (w : U),
      δ ⟨g w, (hg w).2 w.2⟩ = δ w := by
  let d : U → ENNReal := fun w => min 1 (infEDist (w : F) Uᶜ)
  have hd (w : U) : d w ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)
  have hdc : Continuous d :=
    continuous_const.min (continuous_infEDist.comp continuous_subtype_val)
  refine ⟨fun w => (d w).toReal, ?_, fun w => ?_, fun w x hx => ?_, fun g hg w => ?_⟩
  · exact continuous_iff_continuousAt.2 fun w =>
      (ENNReal.tendsto_toReal (hd w)).comp hdc.continuousAt
  · refine ENNReal.toReal_pos (lt_min one_pos ?_).ne' (hd w)
    refine pos_iff_ne_zero.2 fun h => ?_
    exact (hU.isClosed_compl.closure_eq ▸ mem_closure_iff_infEDist_zero.2 h : (w : F) ∈ Uᶜ) w.2
  · by_contra hxU
    have h1 : d w ≤ edist (w : F) x := (min_le_right _ _).trans (infEDist_le_edist_of_mem hxU)
    have h2 : (d w).toReal ≤ dist (w : F) x := by
      rw [dist_edist]
      exact ENNReal.toReal_mono (edist_ne_top _ _) h1
    rw [mem_ball, dist_comm] at hx
    exact absurd hx (not_lt.2 h2)
  · have h1 : g '' Uᶜ = Uᶜ := by
      ext x
      obtain ⟨y, rfl⟩ := g.surjective x
      rw [g.injective.mem_set_image, mem_compl_iff, mem_compl_iff, hg]
    have h2 : infEDist (g w) Uᶜ = infEDist (w : F) Uᶜ := by
      conv_lhs => rw [← h1]
      exact infEDist_image g.isometry
    simp only [d, h2]

/-- **The product of a contractible open set with euclidean space**: if the open subset `U` of the
finite-dimensional normed space `F` is contractible, then `U × F` is homeomorphic to `F × F`. -/
theorem nonempty_homeomorph_prod_of_contractible (hU : IsOpen U) [ContractibleSpace U] :
    Nonempty (F × F ≃ₜ U × F) := by
  have : ProperSpace F := FiniteDimensional.proper_real F
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  obtain ⟨δ, hδc, hδ, hball, -⟩ := exists_continuous_radius hU
  refine nonempty_homeomorph_of_forall_compact_subset_cell fun C hC => ?_
  obtain ⟨φ, hφ, hCφ⟩ := exists_cell_graphTube hU hδ hball hδc (h := .id U)
    (id_nullhomotopic U) hC
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_eqOn_graphTube hU hδ hball hδc hC
  refine ⟨Φ.symm ∘ φ, Φ.symm.isOpenEmbedding.comp hφ, fun p hp => ?_⟩
  obtain ⟨z, hz⟩ := hCφ (mem_image_of_mem _ hp)
  refine ⟨z, ?_⟩
  rw [comp_apply, hz, Homeomorph.symm_apply_eq]
  exact (hΦ hp).symm

end TopComb
