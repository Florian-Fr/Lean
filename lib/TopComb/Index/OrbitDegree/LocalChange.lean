module

public import TopComb.Index.OrbitDegree.Coefficient

/-!
# Changing a map near one orbit

Let `φ, ψ : M → S(V)` be equivariant, and let `F : M × [0, 1] → V` be an equivariant homotopy from
`φ` to `ψ` which has no zeros on a closed invariant set `N` and over the boundary of a ball in the
directions `T^K` along the fixed set of the isotropy group `K` of a point `a`. Then `ψ` can be
changed near the orbit of `a` to an equivariant map `ψ'` for which there is a homotopy from `φ`
without zeros on `N` and over the ball. The effect on the degrees of all fixed sets `M^H` is
described by one integer `c`, which does not depend on `H`:
`deg ψ^H - deg ψ'^H = c · κ(H)`, where `κ(H)` is the coefficient of the orbit of `a`. This is the
main step of the proof of Theorem 3.1 of Kushkuley and Balanov, *Geometric Methods in Degree Theory
for Equivariant Maps* (p. 48).

* `TopComb.OrbitDegree.exists_change_over_ball`: the change near one orbit.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction TauCeti.HomologicalOrientation
open scoped unitInterval

namespace TopComb.OrbitDegree

open EquivHopf

/-- A positive continuous function on a compact set is bounded below by a positive number. -/
theorem exists_pos_lt_of_isCompact {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {g : X → ℝ} (hg : Continuous g) (h : ∀ x ∈ K, 0 < g x) : ∃ ε > 0, ∀ x ∈ K, ε < g x := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  · obtain ⟨x, hx, hm⟩ := hK.exists_isMinOn hne hg.continuousOn
    exact ⟨g x / 2, half_pos (h x hx), fun y hy => (half_lt_self (h x hx)).trans_le (hm hy)⟩

section Homotopy

variable {G : Type*} [Group G] {M V : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [MulAction G M] [ContinuousConstSMul G M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {ρ : G →* (V ≃ₗᵢ[ℝ] V)}

omit [T2Space M] [CompactSpace M] [ContinuousConstSMul G M] [FiniteDimensional ℝ V] in
/-- An equivariant homotopy with values in `V` takes the `H`-fixed points to `V^H`. -/
def fixedHomotopy (H : Subgroup G) (F : C(M × I, V))
    (hF : ∀ (g : G) x s, F (g • x, s) = ρ g (F (x, s))) :
    C(fixedSubMulAction H M × I, fixedVec ρ H) where
  toFun p := ⟨F (p.1, p.2), fun h hh => by rw [← hF, p.1.2 h hh]⟩
  continuous_toFun := by fun_prop

/-- Equivariant maps which are the ends of an equivariant homotopy with values in `V` without zeros
have the same degrees on all fixed sets. -/
theorem FixedRow.deg_eq_of_ne_zero {H : Subgroup G} (r : FixedRow ρ M H)
    {φ ψ : C(M, sphere (0 : V) 1)} (hφ : IsEquiv ρ φ) (hψ : IsEquiv ρ ψ) (F : C(M × I, V))
    (hF : ∀ (g : G) x s, F (g • x, s) = ρ g (F (x, s))) (h0 : ∀ x, F (x, 0) = φ x)
    (h1 : ∀ x, F (x, 1) = ψ x) (hz : ∀ x s, F (x, s) ≠ 0) : r.deg ψ hψ = r.deg φ hφ := by
  have h := r.sign_mul_localDegree hφ hψ (fixedHomotopy H F hF) (fun x => Subtype.ext (h0 x))
    fun x => Subtype.ext (h1 x)
  rw [r.oP.localDegree_eq_zero_of_notMem_range r.oV r.finrank_prod r.fact.out, mul_zero] at h
  · omega
  · rintro ⟨x, hx⟩
    exact hz _ _ (congrArg Subtype.val hx)

end Homotopy

variable {G : Type*} [Group G] [Finite G] {M T V : Type} [TopologicalSpace M] [T2Space M]
  [CompactSpace M] [MulAction G M] [ContinuousConstSMul G M]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Subgroup G} {a : M} {ρ : G →* (V ≃ₗᵢ[ℝ] V)} {τ : LinearTube M T K a}

/-- **The change of a map near one orbit.** Let `F` be an equivariant homotopy with values in `V`
from `φ` to `ψ` without zeros on the closed invariant set `N` and over the sphere of radius `R` in
the fixed directions `T^K` of the tube at `a`. There are an equivariant map `ψ'` and an equivariant
homotopy from `φ` to `ψ'` without zeros on `N` and over the ball of radius `R` in `T^K`, and there
is an integer `c` such that `deg ψ^H - deg ψ'^H` is for all `H` the product of `c` and of the
coefficient of the orbit of `a`. -/
theorem exists_change_over_ball (hτ : τ.IsTube) (D : NormalModel τ ρ) {φ ψ : C(M, sphere (0 : V) 1)}
    (hψ : IsEquiv ρ ψ) (F : C(M × I, V))
    (hF : ∀ (g : G) x s, F (g • x, s) = ρ g (F (x, s))) (h0 : ∀ x, F (x, 0) = φ x)
    (h1 : ∀ x, F (x, 1) = ψ x) {N : Set M} (hN : IsClosed N) (hNi : ∀ g : G, ∀ x ∈ N, g • x ∈ N)
    (hFN : ∀ x ∈ N, ∀ s, F (x, s) ≠ 0) {R : ℝ} (hR : 0 < R)
    (hNR : ∀ t : T, ‖t‖ ≤ 3 * R → τ.e t ∈ N → t ∈ τ.fix)
    (hS : ∀ u : τ.fix, ‖u‖ = R → ∀ s, F (τ.e u, s) ≠ 0) :
    ∃ (ψ' : C(M, sphere (0 : V) 1)) (hψ' : IsEquiv ρ ψ') (F' : C(M × I, V)),
      (∀ (g : G) x s, F' (g • x, s) = ρ g (F' (x, s))) ∧ (∀ x, F' (x, 0) = φ x) ∧
      (∀ x, F' (x, 1) = ψ' x) ∧ (∀ x ∈ N, ∀ s, F' (x, s) ≠ 0) ∧
      (∀ u : τ.fix, ‖u‖ ≤ R → ∀ s, F' (τ.e u, s) ≠ 0) ∧
      ∃ c : ℤ, ∀ (H : Subgroup G) (r : FixedRow ρ M H),
        r.deg ψ hψ - r.deg ψ' hψ' = c * r.orbitCoeff D := by
  classical
  let W := fixedVec ρ (K)
  let f : C(τ.fix × I, W) := τ.fixMap F hF
  have hfF (u : τ.fix) (s : I) : (f (u, s) : V) = F (τ.e u, s) := rfl
  have hφ0 (x) : F (x, 0) ≠ 0 := by rw [h0]; exact ne_zero_of_mem_unit_sphere _
  have hψ0 (x) : F (x, 1) ≠ 0 := by rw [h1]; exact ne_zero_of_mem_unit_sphere _
  have hf0 (u) (s : I) (h : f (u, s) = 0) : F (τ.e u, s) = 0 := congrArg Subtype.val h
  -- the zeros over the ball
  let Y : Set (τ.fix × I) := (closedBall 0 R ×ˢ univ) ∩ f ⁻¹' {0}
  have hY : IsCompact Y := ((isCompact_closedBall _ _).prod isCompact_univ).inter_right
    (isClosed_singleton.preimage f.continuous)
  have hYm (u) (s : I) (hu : ‖u‖ ≤ R) (h : f (u, s) = 0) : (u, s) ∈ Y :=
    ⟨⟨mem_closedBall_zero_iff.mpr hu, mem_univ _⟩, h⟩
  let Z : Set τ.fix := Prod.fst '' Y
  have hZ : IsCompact Z := hY.image continuous_fst
  have hZR (u) (hu : u ∈ Z) : ‖u‖ < R ∧ τ.e u ∉ N := by
    obtain ⟨⟨u, s⟩, ⟨⟨hu, -⟩, h⟩, rfl⟩ := hu
    refine ⟨lt_of_le_of_ne (mem_closedBall_zero_iff.mp hu) fun hu' => hS u hu' s (hf0 u s h),
      fun hu' => hFN _ hu' s (hf0 u s h)⟩
  -- the zeros stay away from the ends
  obtain ⟨ε, hε, hεY⟩ := exists_pos_lt_of_isCompact hY
    (g := fun p => min (p.2 : ℝ) (1 - p.2)) (by fun_prop) (by
      rintro ⟨u, s⟩ ⟨-, h⟩
      refine lt_min (unitInterval.pos_iff_ne_zero.mpr ?_)
        (sub_pos.mpr (unitInterval.lt_one_iff_ne_one.mpr ?_))
      · rintro rfl
        exact hφ0 _ (hf0 u _ h)
      · rintro rfl
        exact hψ0 _ (hf0 u _ h))
  have hεf (u : τ.fix) (s : I) (hu : ‖u‖ ≤ R) (h : f (u, s) = 0) : ε < s ∧ (s : ℝ) < 1 - ε := by
    have := lt_min_iff.mp (hεY _ (hYm u s hu h))
    exact ⟨this.1, by linarith [this.2]⟩
  -- near the ends the map is bounded below
  let E₁ : Set (τ.fix × I) := (closedBall 0 R ×ˢ univ) ∩ {p | (p.2 : ℝ) ≤ ε ∨ 1 - ε ≤ p.2}
  have hE₁ : IsCompact E₁ := ((isCompact_closedBall _ _).prod isCompact_univ).inter_right
    ((isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const).union
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)))
  obtain ⟨η, hη, hηE⟩ := exists_pos_lt_of_isCompact hE₁ (g := fun p => ‖f p‖) (by fun_prop) (by
    rintro ⟨u, s⟩ ⟨⟨hu, -⟩, hs⟩
    refine norm_pos_iff.mpr fun h => ?_
    have := hεf u s (mem_closedBall_zero_iff.mp hu) h
    rcases hs with hs | hs
    · exact absurd this.1 (not_lt.mpr hs)
    · exact absurd this.2 (not_lt.mpr hs))
  -- a small radius in the normal directions
  let n (t : T) : ℝ := ‖t - τ.proj t‖
  have hn : Continuous n := by fun_prop
  have hn0 (t : T) : 0 ≤ n t := norm_nonneg _
  have hnu (u : τ.fix) : n u = 0 := by simp only [n, τ.proj_coe, sub_self, norm_zero]
  have hnT (t : T) : ‖t‖ ≤ ‖τ.proj t‖ + n t := by
    have := norm_add_le (τ.proj t : T) (t - τ.proj t)
    rwa [add_sub_cancel] at this
  have hnk (k : K) (t : T) : n (τ.rep k t) = n t := by
    simp only [n, τ.proj_rep]
    have h : τ.rep k (τ.proj t) = τ.proj t := (τ.proj t).2 k (Subgroup.mem_top k)
    conv_lhs => rw [← h, ← map_sub, LinearIsometryEquiv.norm_map]
  let E₂ : Set (T × I) := (closedBall 0 (2 * R) ×ˢ univ) ∩
    {p | η ≤ ‖F (τ.e p.1, p.2) - F (τ.e (τ.proj p.1), p.2)‖}
  have hE₂ : IsCompact E₂ := ((isCompact_closedBall _ _).prod isCompact_univ).inter_right
    (isClosed_le continuous_const (by fun_prop))
  obtain ⟨r₀, hr₀, hrE⟩ := exists_pos_lt_of_isCompact hE₂ (g := fun p => n p.1) (by fun_prop) (by
    rintro ⟨t, s⟩ ⟨-, ht⟩
    refine lt_of_le_of_ne (hn0 t) fun h => ?_
    have h' : t = τ.proj t := sub_eq_zero.mp (norm_eq_zero.mp h.symm)
    have ht' : η ≤ ‖F (τ.e t, s) - F (τ.e (τ.proj t), s)‖ := ht
    rw [← h', sub_self, norm_zero] at ht'
    exact absurd hη (not_lt.mpr ht'))
  let r := min r₀ (R / 2)
  have hr : 0 < r := lt_min hr₀ (half_pos hR)
  have hrR : r ≤ R / 2 := min_le_right _ _
  have hclose (t : T) (s : I) (ht : ‖τ.proj t‖ ≤ R) (hv : n t ≤ r) :
      ‖F (τ.e t, s) - F (τ.e (τ.proj t), s)‖ < η := by
    by_contra h
    have := hrE (t, s) ⟨⟨mem_closedBall_zero_iff.mpr (by linarith [hnT t]), mem_univ _⟩,
      not_lt.mp h⟩
    exact absurd (this.trans_le hv) (not_lt.mpr (min_le_left _ _))
  -- the cutoff functions
  obtain ⟨τ₁, hτZ, hτ1, hτI⟩ := exists_continuous_zero_one_of_isClosed hZ.isClosed
    ((isClosed_le continuous_const continuous_norm).union (hN.preimage (by fun_prop)) :
      IsClosed ({u : τ.fix | R ≤ ‖u‖} ∪ {u : τ.fix | τ.e u ∈ N}))
    (disjoint_left.mpr fun u hu hu' => hu'.elim (fun h => absurd (hZR u hu).1 (not_lt.mpr h))
      fun h => (hZR u hu).2 h)
  let σ₀ (t : T) : ℝ := (1 - τ₁ (τ.proj t)) * (1 - max 0 (min 1 (2 * n t / r - 1)))
  have hσc : Continuous σ₀ := by fun_prop
  have hσI (t) : σ₀ t ∈ Icc (0 : ℝ) 1 := by
    have h₁ := hτI (τ.proj t)
    have h₂ : max 0 (min 1 (2 * n t / r - 1)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have h₃ : 0 ≤ max 0 (min 1 (2 * n t / r - 1)) := le_max_left _ _
    exact ⟨mul_nonneg (by linarith [h₁.2]) (by linarith),
      by nlinarith [h₁.1, h₁.2]⟩
  have hσpos (t) (h : σ₀ t ≠ 0) : ‖τ.proj t‖ < R ∧ n t < r := by
    constructor
    · by_contra h'
      exact h (by simp only [σ₀]; rw [hτ1 (Or.inl (not_lt.mp h')), Pi.one_apply, sub_self,
        zero_mul])
    · by_contra h'
      refine h ?_
      have : 1 ≤ 2 * n t / r - 1 := by
        rw [le_sub_iff_add_le, le_div_iff₀ hr]
        linarith [not_lt.mp h']
      simp only [σ₀]
      rw [min_eq_left this, max_eq_right zero_le_one, sub_self, mul_zero]
  have hσflat (t) (h : n t ≤ r / 2) : σ₀ t = 1 - τ₁ (τ.proj t) := by
    have : 2 * n t / r - 1 ≤ 0 := by
      rw [sub_nonpos, div_le_one hr]
      linarith
    simp only [σ₀]
    rw [min_eq_right (this.trans zero_le_one), max_eq_left this, sub_zero, mul_one]
  have hσu (u : τ.fix) : σ₀ u = 1 - τ₁ u := by
    rw [hσflat _ (by rw [hnu]; positivity), τ.proj_coe]
  have hσZ (u : τ.fix) (hu : u ∈ Z) : σ₀ u = 1 := by
    rw [hσu, hτZ hu, Pi.zero_apply, sub_zero]
  let χ₁ (t : T) : ℝ := max 0 (min 1 (2 - ‖τ.proj t‖ / R)) * max 0 (min 1 (2 - n t / r))
  have hχ1 (t) (ht : ‖τ.proj t‖ ≤ R) (hv : n t ≤ r) : χ₁ t = 1 := by
    have h₁ : ‖τ.proj t‖ / R ≤ 1 := (div_le_one hR).mpr ht
    have h₂ : n t / r ≤ 1 := (div_le_one hr).mpr hv
    simp only [χ₁]
    rw [min_eq_left (by linarith), min_eq_left (by linarith), max_eq_right zero_le_one, one_mul]
  have hχ0 (t) (ht : 3 * R < ‖t‖) : χ₁ t = 0 := by
    simp only [χ₁]
    by_cases h : 2 * R ≤ ‖τ.proj t‖
    · have : 2 ≤ ‖τ.proj t‖ / R := (le_div_iff₀ hR).mpr h
      rw [max_eq_left ((min_le_right _ _).trans (by linarith)), zero_mul]
    · have : 2 ≤ n t / r := (le_div_iff₀ hr).mpr (by linarith [hnT t, not_le.mp h])
      rw [max_eq_left (a := (0 : ℝ)) (b := min 1 (2 - n t / r))
        ((min_le_right _ _).trans (by linarith)), mul_zero]
  let ω (s : I) : ℝ := max 0 (min 1 (min ((s : ℝ) / ε) ((1 - s) / ε)))
  have hωI (s) : ω s ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hω1 (s : I) (h : ε ≤ s) (h' : (s : ℝ) ≤ 1 - ε) : ω s = 1 := by
    have h₁ : 1 ≤ min ((s : ℝ) / ε) ((1 - s) / ε) :=
      le_min ((one_le_div hε).mpr h) ((one_le_div hε).mpr (by linarith))
    simp only [ω]
    rw [min_eq_left h₁, max_eq_right zero_le_one]
  have hω0 : ω 0 = 0 := by simp [ω]
  have hω0' : ω 1 = 0 := by simp [ω]
  -- the homotopy in standard form near the zeros over the ball
  let δ : C(T × I, V) := ⟨fun p => (χ₁ p.1 * ω p.2) •
    ((f (τ.proj p.1, p.2) : V) + D.c p.1 - F (τ.e p.1, p.2)), by fun_prop⟩
  obtain ⟨Δ, hΔ, hΔe, hΔ0⟩ := hτ.exists_extension (ρ := ρ) δ (fun k t s => by
      change (χ₁ (τ.rep k t) * ω s) • ((f (τ.proj (τ.rep k t), s) : V) + D.c (τ.rep k t) -
        F (τ.e (τ.rep k t), s)) = ρ k ((χ₁ t * ω s) • ((f (τ.proj t, s) : V) + D.c t -
        F (τ.e t, s)))
      have h : ρ k (f (τ.proj t, s) : V) = f (τ.proj t, s) := (f (τ.proj t, s)).2 k k.2
      simp only [χ₁, hnk, τ.proj_rep, D.c_smul, τ.apply_smul, hF, map_smul, map_sub, map_add, h])
    (isCompact_closedBall (0 : T) (3 * R)) fun t ht s => by
      change (χ₁ t * ω s) • ((f (τ.proj t, s) : V) + D.c t - F (τ.e t, s)) = 0
      rw [hχ0 t (by simpa using ht), zero_mul, zero_smul]
  have hδu (u : τ.fix) (s : I) : δ (u, s) = 0 := by
    change (χ₁ u * ω s) • ((f (τ.proj u, s) : V) + D.c u - F (τ.e u, s)) = 0
    rw [τ.proj_coe, D.c_eq_zero_iff.mpr u.2, add_zero, hfF, sub_self, smul_zero]
  have hends (x : M) (s : I) (hs : ω s = 0) : Δ (x, s) = 0 := by
    by_cases hB : ∃ g : G, ∃ t ∈ closedBall (0 : T) (3 * R), x = g • τ.e t
    · obtain ⟨g, t, ht, rfl⟩ := hB
      rw [hΔ, hΔe]
      change ρ g ((χ₁ t * ω s) • _) = 0
      rw [hs, mul_zero, zero_smul, map_zero]
    · push Not at hB
      exact hΔ0 x s hB
  let F₁ : C(M × I, V) := F + Δ
  have hF₁ (g : G) (x) (s) : F₁ (g • x, s) = ρ g (F₁ (x, s)) := by
    change F (g • x, s) + Δ (g • x, s) = ρ g (F (x, s) + Δ (x, s))
    rw [hF, hΔ, map_add]
  have hF₁0 (x) : F₁ (x, 0) = φ x := by
    change F (x, 0) + Δ (x, 0) = _
    rw [hends x 0 hω0, add_zero, h0]
  have hF₁1 (x) : F₁ (x, 1) = ψ x := by
    change F (x, 1) + Δ (x, 1) = _
    rw [hends x 1 hω0', add_zero, h1]
  have hF₁u (u : τ.fix) (s : I) : F₁ (τ.e u, s) = f (u, s) := by
    change F (τ.e u, s) + Δ (τ.e u, s) = _
    rw [hΔe, hδu, add_zero, hfF]
  have hF₁N (x) (hx : x ∈ N) (s : I) : F₁ (x, s) ≠ 0 := by
    have : Δ (x, s) = 0 := by
      by_cases hB : ∃ g : G, ∃ t ∈ closedBall (0 : T) (3 * R), x = g • τ.e t
      · obtain ⟨g, t, ht, rfl⟩ := hB
        have ht' : t ∈ τ.fix := hNR t (mem_closedBall_zero_iff.mp ht) (by
          simpa using hNi g⁻¹ _ hx)
        rw [hΔ, hΔe]
        exact (congrArg (ρ g) (hδu ⟨t, ht'⟩ s)).trans (map_zero _)
      · push Not at hB
        exact hΔ0 x s hB
    change F (x, s) + Δ (x, s) ≠ 0
    rw [this, add_zero]
    exact hFN x hx s
  have hF₁std (t : T) (s : I) (ht : ‖τ.proj t‖ ≤ R) (hv : n t ≤ r) (h : ε ≤ s)
      (h' : (s : ℝ) ≤ 1 - ε) : F₁ (τ.e t, s) = f (τ.proj t, s) + D.c t := by
    change F (τ.e t, s) + Δ (τ.e t, s) = _
    rw [hΔe]
    change F (τ.e t, s) + (χ₁ t * ω s) • ((f (τ.proj t, s) : V) + D.c t - F (τ.e t, s)) = _
    rw [hχ1 t ht hv, hω1 s h h', one_mul, one_smul, add_sub_cancel]
  have hsum (w : W) (t : T) (h : (w : V) + D.c t = 0) : w = 0 ∧ t ∈ τ.fix := by
    have h₂ : (w : V) = 0 := by
      refine Submodule.disjoint_def.mp (Submodule.orthogonal_disjoint W) _ w.2 ?_
      rw [eq_neg_of_add_eq_zero_left h]
      exact neg_mem (D.c_mem _)
    rw [h₂, zero_add] at h
    exact ⟨Subtype.ext h₂, D.mem_of_c_eq_zero t h⟩
  -- the zeros in the tube
  have hzero (t : T) (s : I) (ht : ‖τ.proj t‖ ≤ R) (hv : n t ≤ r) (h : F₁ (τ.e t, s) = 0) :
      t ∈ τ.fix ∧ f (τ.proj t, s) = 0 := by
    by_cases hs : ε ≤ s ∧ (s : ℝ) ≤ 1 - ε
    · rw [hF₁std t s ht hv hs.1 hs.2] at h
      exact (hsum _ _ h).symm
    · exfalso
      have hη' : η < ‖f (τ.proj t, s)‖ := hηE (τ.proj t, s)
        ⟨⟨mem_closedBall_zero_iff.mpr ht, mem_univ _⟩, by
          by_contra h'
          simp only [mem_ofPred_eq, not_or, not_le] at h'
          exact hs ⟨h'.1.le, h'.2.le⟩⟩
      let q : V →L[ℝ] V := W.starProjection
      have hqf : q (f (τ.proj t, s)) = f (τ.proj t, s) :=
        Submodule.starProjection_eq_self_iff.mpr (f (τ.proj t, s)).2
      have hqc : q (D.c t) = 0 := (Submodule.starProjection_apply_eq_zero_iff W).mpr (D.c_mem t)
      have h₁ : F₁ (τ.e t, s) = F (τ.e t, s) +
          ω s • ((f (τ.proj t, s) : V) + D.c t - F (τ.e t, s)) := by
        change F (τ.e t, s) + Δ (τ.e t, s) = _
        rw [hΔe]
        change F (τ.e t, s) + (χ₁ t * ω s) • _ = _
        rw [hχ1 t ht hv, one_mul]
      have h₂ : (f (τ.proj t, s) : V) =
          (1 - ω s) • q (F (τ.e (τ.proj t), s) - F (τ.e t, s)) := by
        have h₃ : q (F₁ (τ.e t, s)) = 0 := by rw [h, map_zero]
        rw [h₁, map_add, map_smul, map_sub, map_add, hqf, hqc, add_zero] at h₃
        rw [map_sub, ← hfF, hqf]
        linear_combination (norm := module) h₃
      have h₄ : ‖(f (τ.proj t, s) : V)‖ < η := by
        rw [h₂, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [(hωI s).2])]
        calc (1 - ω s) * ‖q (F (τ.e (τ.proj t), s) - F (τ.e t, s))‖
            ≤ 1 * ‖F (τ.e (τ.proj t), s) - F (τ.e t, s)‖ :=
              mul_le_mul (by linarith [(hωI s).1]) (W.norm_starProjection_apply_le _)
                (norm_nonneg _) zero_le_one
          _ < η := by rw [one_mul, norm_sub_rev]; exact hclose t s ht hv
      exact absurd hη' (not_lt.mpr h₄.le)
  -- the cutoff function on `M`
  obtain ⟨S', hS', hSe', hS0'⟩ := hτ.exists_extension (ρ := (1 : G →* (ℝ ≃ₗᵢ[ℝ] ℝ)))
    (⟨fun p => σ₀ p.1, by fun_prop⟩ : C(T × Unit, ℝ)) (fun k t _ => by
      change σ₀ (τ.rep k t) = σ₀ t
      simp only [σ₀, hnk, τ.proj_rep])
    (isCompact_closedBall (0 : T) (2 * R)) fun t ht _ => by
      by_contra h
      have := hσpos t h
      exact ht (mem_closedBall_zero_iff.mpr (by linarith [hnT t]))
  let S : C(M, ℝ) := ⟨fun x => S' (x, ()), by fun_prop⟩
  have hSg (g : G) (x) : S (g • x) = S x := hS' g x ()
  have hSe (t) : S (τ.e t) = σ₀ t := hSe' t ()
  have hS0 (x) (h : S x ≠ 0) : ∃ (g : G) (t : T), x = g • τ.e t := by
    by_contra h'
    push Not at h'
    exact h (hS0' x () fun g t _ => h' g t)
  have hSI (x) : S x ∈ Icc (0 : ℝ) 1 := by
    by_cases h : S x = 0
    · rw [h]; exact ⟨le_rfl, zero_le_one⟩
    · obtain ⟨g, t, rfl⟩ := hS0 x h
      rw [hSg, hSe]; exact hσI t
  let κ₀ : C(M × I, I) := ⟨fun p => ⟨1 - p.2 * S p.1, by
    have h₁ := hSI p.1; have h₂ := p.2.2
    constructor <;> nlinarith [h₁.1, h₁.2, h₂.1, h₂.2, mul_nonneg h₂.1 h₁.1]⟩, by fun_prop⟩
  let κ₁ : C(M × I, I) := ⟨fun p => ⟨p.2 * (1 - S p.1), by
    have h₁ := hSI p.1; have h₂ := p.2.2
    constructor <;> nlinarith [h₁.1, h₁.2, h₂.1, h₂.2, mul_nonneg h₂.1 h₁.1]⟩, by fun_prop⟩
  have hκ (x) : κ₀ (x, 1) = κ₁ (x, 1) := Subtype.ext (by simp [κ₀, κ₁])
  -- zeros of `F₁` after the change of the time
  have hz₀ (x) (s : I) (h : F₁ (x, κ₀ (x, s)) = 0) : ∃ (g : G) (u : τ.fix), x = g • τ.e u ∧
      u ∈ Z ∧ f (u, κ₀ (x, s)) = 0 ∧ σ₀ u = 1 := by
    have hSx : S x ≠ 0 := fun h' => by
      have : κ₀ (x, s) = 1 := Subtype.ext (by simp [κ₀, h'])
      rw [this, hF₁1] at h
      exact ne_zero_of_mem_unit_sphere _ h
    obtain ⟨g, t, rfl⟩ := hS0 x hSx
    rw [hSg, hSe] at hSx
    obtain ⟨h₁, h₂⟩ := hσpos t hSx
    rw [hF₁, map_eq_zero_iff _ (ρ g).injective] at h
    obtain ⟨h₃, h₄⟩ := hzero t _ h₁.le h₂.le h
    have h₅ : τ.proj t = ⟨t, h₃⟩ := τ.proj_coe ⟨t, h₃⟩
    rw [h₅] at h₄ h₁
    have h₆ : (⟨t, h₃⟩ : τ.fix) ∈ Z := ⟨_, hYm _ _ h₁.le h₄, rfl⟩
    exact ⟨g, ⟨t, h₃⟩, rfl, h₆, h₄, hσZ _ h₆⟩
  let ψ₀ : C(M, V) := ⟨fun x => F₁ (x, κ₀ (x, 1)), by fun_prop⟩
  have hψ₀ (x) : ψ₀ x ≠ 0 := by
    intro h
    obtain ⟨g, u, rfl, -, h₁, h₂⟩ := hz₀ x 1 h
    have : κ₀ (g • τ.e u, 1) = 0 := Subtype.ext (by simp [κ₀, hSg, hSe, h₂])
    rw [this] at h₁
    exact hφ0 _ (hf0 u 0 h₁)
  have hκg₀ (g : G) (x) (s) : κ₀ (g • x, s) = κ₀ (x, s) :=
    Subtype.ext (by simp only [κ₀, ContinuousMap.coe_mk, hSg])
  have hκg₁ (g : G) (x) (s) : κ₁ (g • x, s) = κ₁ (x, s) :=
    Subtype.ext (by simp only [κ₁, ContinuousMap.coe_mk, hSg])
  have hψ₀g (g : G) (x) : ψ₀ (g • x) = ρ g (ψ₀ x) := by
    change F₁ (g • x, κ₀ (g • x, 1)) = ρ g (F₁ (x, κ₀ (x, 1)))
    rw [hκg₀, hF₁]
  let l : C(M × I, ℝ) := ⟨fun p => 1 - p.2 + p.2 * ‖ψ₀ p.1‖⁻¹, by
    have : Continuous fun p : M × I => ‖ψ₀ p.1‖⁻¹ :=
      Continuous.inv₀ (by fun_prop) fun p => norm_ne_zero_iff.mpr (hψ₀ _)
    fun_prop⟩
  have hl (x) (s) : 0 < l (x, s) := by
    have h₁ : 0 < ‖ψ₀ x‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (hψ₀ x))
    change 0 < 1 - (s : ℝ) + s * ‖ψ₀ x‖⁻¹
    rcases eq_or_lt_of_le s.2.1 with h | h
    · rw [← h]; simp
    · have := mul_pos h h₁
      linarith [s.2.2]
  have hlg (g : G) (x) (s) : l (g • x, s) = l (x, s) := by
    simp only [l, ContinuousMap.coe_mk, hψ₀g, LinearIsometryEquiv.norm_map]
  have hl0 (x) : l (x, 0) = 1 := by simp [l]
  have hl1 (x) : l (x, 1) = ‖ψ₀ x‖⁻¹ := by simp [l]
  let ψ' : C(M, sphere (0 : V) 1) := ⟨fun x => ⟨l (x, 1) • ψ₀ x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, hl1, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hψ₀ x))]⟩, by fun_prop⟩
  have hψ' : IsEquiv ρ ψ' := fun g x => by
    change l (g • x, 1) • ψ₀ (g • x) = ρ g (l (x, 1) • ψ₀ x)
    rw [hlg, hψ₀g, map_smul]
  let F' : C(M × I, V) := ⟨fun p => l p • F₁ (p.1, κ₁ p), by fun_prop⟩
  refine ⟨ψ', hψ', F', fun g x s => ?_, fun x => ?_, fun x => ?_, fun x hx s => ?_,
    fun u hu s => ?_, ?_⟩
  · change l (g • x, s) • F₁ (g • x, κ₁ (g • x, s)) = ρ g (l (x, s) • F₁ (x, κ₁ (x, s)))
    rw [hlg, hκg₁, hF₁, map_smul]
  · change l (x, 0) • F₁ (x, κ₁ (x, 0)) = φ x
    rw [show κ₁ (x, 0) = 0 from Subtype.ext (by simp [κ₁]), hl0, one_smul, hF₁0]
  · change l (x, 1) • F₁ (x, κ₁ (x, 1)) = l (x, 1) • F₁ (x, κ₀ (x, 1))
    rw [hκ]
  · exact smul_ne_zero (hl x s).ne' (hF₁N x hx _)
  · refine smul_ne_zero (hl _ s).ne' fun h => ?_
    rw [hF₁u, ZeroMemClass.coe_eq_zero] at h
    have hu' : u ∈ Z := ⟨_, hYm _ _ hu h, rfl⟩
    rw [show κ₁ (τ.e u, s) = 0 from Subtype.ext (by simp [κ₁, hSe, hσZ u hu'])] at h
    exact hφ0 _ (hf0 u 0 h)
  -- the homotopy from `ψ` to `ψ'` and its standard form
  let Φ : C(M × I, V) := ⟨fun p => l p • F₁ (p.1, κ₀ p), by fun_prop⟩
  have hΦ (g : G) (x) (s) : Φ (g • x, s) = ρ g (Φ (x, s)) := by
    change l (g • x, s) • F₁ (g • x, κ₀ (g • x, s)) = ρ g (l (x, s) • F₁ (x, κ₀ (x, s)))
    rw [hlg, hκg₀, hF₁, map_smul]
  have hΦ0 (x) : Φ (x, 0) = ψ x := by
    change l (x, 0) • F₁ (x, κ₀ (x, 0)) = ψ x
    rw [show κ₀ (x, 0) = 1 from Subtype.ext (by simp [κ₀]), hl0, one_smul, hF₁1]
  have hΦz (x) (s) (h : Φ (x, s) = 0) : F₁ (x, κ₀ (x, s)) = 0 :=
    (smul_eq_zero.mp h).resolve_left (hl x s).ne'
  let p (s : ℝ) : I := ⟨ioo.param s, Ioo_subset_Icc_self (ioo.param s).2⟩
  have hpc : Continuous p := by fun_prop
  let k (t : T) (s : ℝ) : I := κ₀ (τ.e t, p s)
  have hk (t s) : (k t s : ℝ) = 1 - p s * σ₀ t := by
    change 1 - (p s : ℝ) * S (τ.e t) = _
    rw [hSe]
  let b : C(τ.fix × ℝ, τ.fix × ℝ) := ⟨fun x => D.A.symm (f (x.1, k x.1 x.2)), by fun_prop⟩
  have hbz (u : τ.fix) (s : ℝ) (h : b (u, s) = 0) :
      u ∈ Z ∧ σ₀ u = 1 ∧ f (u, k u s) = 0 ∧ ε < p s ∧ (p s : ℝ) < 1 - ε := by
    have h₁ : f (u, k u s) = 0 := (map_eq_zero_iff _ D.A.symm.injective).mp h
    have h₂ : σ₀ u ≠ 0 := fun h' => by
      have : k u s = 1 := Subtype.ext (by rw [hk, h', mul_zero, sub_zero]; rfl)
      rw [this] at h₁
      exact hψ0 _ (hf0 u 1 h₁)
    have h₃ : ‖u‖ < R := by simpa using (hσpos _ h₂).1
    have h₄ : u ∈ Z := ⟨_, hYm _ _ h₃.le h₁, rfl⟩
    have h₅ := hεf u _ h₃.le h₁
    rw [hk, hσZ u h₄, mul_one] at h₅
    exact ⟨h₄, hσZ u h₄, h₁, by linarith [h₅.2], by linarith [h₅.1]⟩
  have hbc : IsCompact (b ⁻¹' {0}) := by
    let J : Set ℝ := {s | ε ≤ p s ∧ (p s : ℝ) ≤ 1 - ε}
    have hJ : IsCompact J := by
      have h₁ : IsCompact (Icc ε (1 - ε)) := isCompact_Icc
      have h₂ : IsOpenEmbedding (Subtype.val : ioo → ℝ) := ioo.isOpen.isOpenEmbedding_subtypeVal
      refine ((h₂.comp ioo.param.isOpenEmbedding).isInducing.isCompact_preimage_iff ?_).mpr h₁
      intro x hx
      exact ⟨ioo.param.symm ⟨x, by linarith [hx.1], by linarith [hx.2]⟩, by simp⟩
    refine (hZ.prod hJ).of_isClosed_subset (isClosed_singleton.preimage b.continuous) ?_
    rintro ⟨u, s⟩ h
    obtain ⟨h₁, -, -, h₂, h₃⟩ := hbz u s h
    exact ⟨h₁, h₂.le, h₃.le⟩
  let O : Set (T × ℝ) := {x | n x.1 < r / 2 ∧ ‖τ.proj x.1‖ < R ∧ ε < k x.1 x.2 ∧
    (k x.1 x.2 : ℝ) < 1 - ε}
  have hO : IsOpen O := by
    have hkc : Continuous fun x : T × ℝ => (k x.1 x.2 : ℝ) := by fun_prop
    have hpc : Continuous fun x : T × ℝ => ‖τ.proj x.1‖ := by fun_prop
    exact (isOpen_lt (hn.comp continuous_fst) continuous_const).inter ((isOpen_lt hpc
      continuous_const).inter ((isOpen_lt continuous_const hkc).inter
        (isOpen_lt hkc continuous_const)))
  have huO (u : τ.fix) (s : ℝ) (hu : u ∈ Z) (h : f (u, k u s) = 0) : ((u : T), s) ∈ O := by
    have h₁ := hεf u _ (hZR u hu).1.le h
    exact ⟨by rw [hnu]; positivity, by rw [τ.proj_coe]; exact (hZR u hu).1, h₁.1, h₁.2⟩
  obtain ⟨o⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := τ.fix × ℝ)
    (E := τ.fix × ℝ) (d := finrank ℝ (τ.fix × ℝ)) rfl
  refine ⟨-o.localDegree o rfl b 0, fun H r => ?_⟩
  have h₁ := r.sign_mul_localDegree hψ hψ' (fixedHomotopy H Φ hΦ)
    (fun x => Subtype.ext (hΦ0 x)) fun x => rfl
  have h₂ := r.localDegree_eq_orbitCoeff_mul hτ D o rfl b hbc Φ hΦ
    (fun x => by rw [hΦ0]; exact ne_zero_of_mem_unit_sphere _)
    (fun x => ne_zero_of_mem_unit_sphere (ψ' x))
    (fun x s h => by
      obtain ⟨g, u, hx, -⟩ := hz₀ x s (hΦz x s h)
      exact ⟨g, u, hx⟩) hO
    (fun t s h => by
      obtain ⟨g, u, hu, hZu, hf', -⟩ := hz₀ _ _ (hΦz _ _ h)
      have hg := hτ g u t hu.symm
      have h₃ : t = u := by
        apply τ.isOpenEmbedding.injective
        rw [hu, ← τ.apply_smul ⟨g, hg⟩, u.2 _ (Subgroup.mem_top _)]
      subst h₃
      exact huO u s hZu hf')
    (fun u s h => huO u s (hbz u s h).1 (hbz u s h).2.2.1)
    (fun t s h => by
      obtain ⟨h₃, h₄, h₅, h₆⟩ := h
      have h₇ : k (τ.proj t) s = k t s := Subtype.ext (by rw [hk, hk, hσu, hσflat t h₃.le])
      refine ⟨l (τ.e t, p s), hl _ _, ?_⟩
      change l (τ.e t, p s) • F₁ (τ.e t, k t s) = l (τ.e t, p s) •
        ((D.A (D.A.symm (f (τ.proj t, k (τ.proj t) s))) : V) + D.c t)
      rw [ContinuousLinearEquiv.apply_symm_apply, h₇,
        hF₁std t _ h₄.le (h₃.le.trans (by linarith)) h₅.le h₆.le])
    (fixedHomotopy H Φ hΦ) fun x s => rfl
  rw [h₁] at h₂
  linear_combination -h₂

end TopComb.OrbitDegree
