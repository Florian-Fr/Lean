module

public import TopComb.EquivariantHomotopy.LocalizationFamilies.InfiniteRepresentation
public import TopComb.EquivariantHomotopy.LocalizationFamilies.SphereLimit
public import TopComb.EquivariantHomotopy.LocalizationFamilies.ConePair
public import TopComb.EquivariantHomotopy.FamilyHomology.JoinModels

/-!
# The infinite dimensional sphere as a classifying space of a family

Let `G` be a finite group, `S` a class of complex representations which is closed under direct sums,
and `V_∞ = ⋃ V_i` the union of a cofinal sequence of representations of the class `S`, with the
colimit topology. Then the unit sphere `SV_∞` is a classifying space for the family `𝔉_S` of the
isotropy groups on the unit spheres of the representations of `S`
(`TopComb.CofinalSequence.isFamilyClassifying_sphere`), and the pair `(DV_∞, SV_∞)` is a pair of
classifying spaces for the families `𝔉_∞` of all subgroups and `𝔉_S`
(`TopComb.CofinalSequence.isFamilyPair_unionPair`). See T. tom Dieck, *Transformation Groups*, de
Gruyter, 1987, III.(3.11), p. 195, and I.(6.18), Exercise 7.

## Outline of the proof

* The space `SV_∞` is `𝔉_S`-numerable by means of the projections `V_∞ → V_i`.
* There are injective `G`-linear maps `T : V_∞ → V_∞` whose image has arbitrarily many vanishing
  coordinates, such that no segment from `x ≠ 0` to `T x` contains the origin
  (`TopComb.CofinalSequence.exists_shift`). They exist because each representation of the class `S`
  is contained in `V_∞` infinitely often (`TopComb.CofinalSequence.exists_embedding`).
* If `H ∈ 𝔉_S`, then there is an `H`-fixed vector `e ≠ 0` in some `V_i`. The segments from `x` to
  `T x` and from `T x` to `e` give an `H`-contraction of `SV_∞`.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory unitInterval TauCeti

universe u v w

namespace TopComb

/-- A `G`-retract of a `K`-contractible space is `K`-contractible. -/
theorem SubgroupContractible.of_retract {G : Type v} [Group G] {K : Subgroup G} {Y : Type u}
    {Z : Type w} [TopologicalSpace Y] [MulAction G Y] [TopologicalSpace Z] [MulAction G Z]
    (h : SubgroupContractible K Y) (f : EquivariantMap G Y Z) (s : EquivariantMap G Z Y)
    (hs : ∀ z, f (s z) = z) : SubgroupContractible K Z := by
  obtain ⟨y₀, k, hk, hk0, hk1⟩ := h
  refine ⟨f y₀, ⟨fun p ↦ f (k (p.1, s p.2)), f.continuous.comp (k.continuous.comp
    (continuous_fst.prodMk (s.continuous.comp continuous_snd)))⟩, fun t a ha z ↦ ?_, fun z ↦ ?_,
    fun z ↦ congrArg f (hk1 _)⟩
  · change f (k (t, s (a • z))) = a • f (k (t, s z))
    rw [s.map_smul, hk t a ha, f.map_smul]
  · exact (congrArg f (hk0 _)).trans (hs z)

namespace CofinalSequence

variable {G : Type v} [Group G] [Finite G] {S : AddSubmonoid (ComplexRepClass G)}
  (c : CofinalSequence S)

/-! ### Embeddings of representations -/

omit [Finite G] in
/-- The sum `W_n ⊕ … ⊕ W_{j-1}` in `V_∞`. -/
theorem exists_tail (n j : ℕ) (hj : n ≤ j) : ∃ P : ComplexRep G,
    ComplexRepClass.mk P = GradedMonoidAction.step (fun i ↦ ComplexRepClass.mk (c.W i)) n j ∧
      ∃ f : P →ₗ[ℂ] c.Union, Function.Injective f ∧ (∀ (g : G) u, f (g • u) = g • f u) ∧
        (∀ u, ∀ k ≤ n, c.coord k (f u) = 0) ∧ ∀ u k, j < k → c.coord k (f u) = 0 := by
  induction j, hj using Nat.le_induction with
  | base =>
    refine ⟨.zero G, ?_, 0, fun _ _ _ ↦ Subsingleton.elim _ _, fun g _ ↦ (smul_zero g).symm,
      fun _ k _ ↦ map_zero _, fun _ k _ ↦ map_zero _⟩
    rw [GradedMonoidAction.step, Finset.Ico_self, Finset.sum_empty]
    rfl
  | succ j hj ih =>
    obtain ⟨P, hP, f, hf, hfG, hf0, hf1⟩ := ih
    let f' : P × c.block (j + 1) →ₗ[ℂ] c.Union := f.coprod (c.single (j + 1))
    have hf' : ∀ u w, f' (u, w) = f u + c.single (j + 1) w := fun u w ↦ LinearMap.coprod_apply _ _ _
    refine ⟨P.prod (c.block (j + 1)), ?_, f', ?_, fun g ⟨u, w⟩ ↦ ?_, fun ⟨u, w⟩ k hk ↦ ?_,
      fun ⟨u, w⟩ k hk ↦ ?_⟩
    · rw [GradedMonoidAction.step, Finset.sum_Ico_succ_top hj, ← GradedMonoidAction.step, ← hP]
      rfl
    · refine (injective_iff_map_eq_zero f').2 fun ⟨u, w⟩ h ↦ ?_
      rw [hf'] at h
      have h1 := congrArg (c.coord (j + 1)) h
      rw [map_add, hf1 u _ j.lt_succ_self, coord_single_self, map_zero, zero_add] at h1
      subst h1
      rw [map_zero, add_zero] at h
      exact Prod.ext ((injective_iff_map_eq_zero f).1 hf u h) rfl
    · refine (hf' (g • u) (g • w)).trans ?_
      rw [hfG, single_smul, ← smul_add, ← hf']
      rfl
    · refine (congrArg _ (hf' u w)).trans ?_
      rw [map_add, hf0 u k hk, coord_single_of_ne c (by omega), add_zero]
    · refine (congrArg _ (hf' u w)).trans ?_
      rw [map_add, hf1 u k (by omega), coord_single_of_ne c (by omega), add_zero]

/-- **Embeddings.** Each representation of the class `S` has embeddings in `V_∞` whose first
coordinates vanish. -/
theorem exists_embedding (U : ComplexRep G) (hU : ComplexRepClass.mk U ∈ S) (n : ℕ) :
    ∃ (f : U →ₗ[ℂ] c.Union) (m : ℕ), Function.Injective f ∧ (∀ (g : G) u, f (g • u) = g • f u) ∧
      (∀ u, ∀ k ≤ n, c.coord k (f u) = 0) ∧ ∀ u k, m < k → c.coord k (f u) = 0 := by
  obtain ⟨i, r, hr⟩ := c.exists_eq_add _ (S.add_mem hU (c.mem n))
  obtain ⟨P, hP, f, hf, hfG, hf0, hf1⟩ := c.exists_tail n (max i n) (le_max_right _ _)
  have h1 := GradedMonoidAction.add_step (v := fun i ↦ ComplexRepClass.mk (c.V i))
    (w := fun i ↦ ComplexRepClass.mk (c.W i)) c.mk_succ (le_max_left i n)
  have h2 := GradedMonoidAction.add_step (v := fun i ↦ ComplexRepClass.mk (c.V i))
    (w := fun i ↦ ComplexRepClass.mk (c.W i)) c.mk_succ (le_max_right i n)
  have h3 : ComplexRepClass.mk P = ComplexRepClass.mk U + (r + GradedMonoidAction.step
      (fun i ↦ ComplexRepClass.mk (c.W i)) i (max i n)) := by
    refine add_left_cancel (a := ComplexRepClass.mk (c.V n)) ?_
    rw [hP, h2, ← h1, hr]
    abel
  obtain ⟨R, hR⟩ : ∃ R : ComplexRep G, ComplexRepClass.mk R = r + GradedMonoidAction.step
      (fun i ↦ ComplexRepClass.mk (c.W i)) i (max i n) := Quotient.exists_rep _
  obtain ⟨e, he⟩ : ComplexRep.IsIsomorphic (U.prod R) P :=
    ComplexRepClass.mk_eq_mk_iff.1 (by
      rw [h3, ← hR]
      rfl)
  let k : U →ₗ[ℂ] U × R := LinearMap.inl ℂ U R
  refine ⟨f ∘ₗ e.toLinearMap ∘ₗ k, max i n, hf.comp (e.injective.comp LinearMap.inl_injective),
    fun g u ↦ ?_, fun u ↦ hf0 _, fun u ↦ hf1 _⟩
  have h4 : k (g • u) = g • k u := Prod.ext rfl (smul_zero g).symm
  change f (e (k (g • u))) = g • f (e (k u))
  rw [h4]
  exact (congrArg f (he g (k u))).trans (hfG g _)

omit [Finite G] in
/-- The summand `W_{k-1}` as a subrepresentation of `V_k`. -/
theorem exists_block_embedding (k : ℕ) : ∃ f : c.block k →ₗ[ℂ] c.V k, Function.Injective f ∧
    ∀ (g : G) w, f (g • w) = g • f w := by
  cases k with
  | zero => exact ⟨LinearMap.id, Function.injective_id, fun _ _ ↦ rfl⟩
  | succ k =>
    refine ⟨(c.blockIso k).toLinearMap ∘ₗ LinearMap.inr ℂ (c.V k) (c.block (k + 1)),
      (c.blockIso k).injective.comp LinearMap.inr_injective, fun g w ↦ ?_⟩
    change c.blockIso k (0, g • w) = g • c.blockIso k (0, w)
    rw [← blockIso_smul, smul_zero]

omit [Finite G] in
theorem eq_sum_single {x : c.Union} {n : ℕ} (h : ∀ k, n ≤ k → c.coord k x = 0) :
    x = ∑ k ∈ Finset.range n, c.single k (c.coord k x) := by
  refine ext fun l ↦ ?_
  rw [map_sum]
  by_cases hl : l < n
  · rw [Finset.sum_eq_single_of_mem l (Finset.mem_range.2 hl) fun k _ hk ↦
      c.coord_single_of_ne hk.symm _, coord_single_self]
  · rw [h l (not_lt.1 hl), Finset.sum_eq_zero fun k hk ↦
      c.coord_single_of_ne (by have := Finset.mem_range.1 hk; omega) _]

/-- **The shift maps.** For each `i` there is an injective `G`-linear map `T : V_∞ → V_∞` such that
the first `i + 1` coordinates of `T x` vanish, and such that for `x ≠ 0` some non-zero coordinate of
`x` vanishes for `T x`. -/
theorem exists_shift (i : ℕ) : ∃ T : c.Union →ₗ[ℂ] c.Union, (∀ (g : G) x, T (g • x) = g • T x) ∧
    (∀ x, ∀ k ≤ i, c.coord k (T x) = 0) ∧ (∀ x, x ≠ 0 → T x ≠ 0) ∧
      ∀ x, x ≠ 0 → ∃ k, c.coord k x ≠ 0 ∧ c.coord k (T x) = 0 := by
  have h (k n : ℕ) : ∃ (f : c.block k →ₗ[ℂ] c.Union) (m : ℕ), Function.Injective f ∧
      (∀ (g : G) u, f (g • u) = g • f u) ∧ (∀ u, ∀ l ≤ n, c.coord l (f u) = 0) ∧
        ∀ u l, m < l → c.coord l (f u) = 0 := by
    obtain ⟨f, m, h1, h2, h3, h4⟩ := c.exists_embedding (c.V k) (c.mem k) n
    obtain ⟨b, hb, hbG⟩ := c.exists_block_embedding k
    exact ⟨f ∘ₗ b, m, h1.comp hb, fun g u ↦ by
      change f (b (g • u)) = g • f (b u)
      rw [hbG, h2], fun u ↦ h3 _, fun u ↦ h4 _⟩
  choose f m hf hfG hf0 hf1 using h
  -- the summand of index `k` is mapped to the summands with indices in `(n k, n (k + 1)]`
  let n : ℕ → ℕ := fun k ↦ k.rec i fun k n ↦ max (m k n) n + 1
  have hn : ∀ k, n (k + 1) = max (m k (n k)) (n k) + 1 := fun k ↦ rfl
  have hn1 : StrictMono n := strictMono_nat_of_lt_succ fun k ↦ by
    rw [hn]
    exact Nat.lt_succ_of_le (le_max_right _ _)
  have hn2 : ∀ k u l, n (k + 1) ≤ l → c.coord l (f k (n k) u) = 0 := fun k u l hl ↦
    hf1 _ _ u l (lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_left _ _)) ((hn k).symm.trans_le hl))
  let T : c.Union →ₗ[ℂ] c.Union := DFinsupp.lsum ℕ (M := fun k ↦ c.block k) fun k ↦ f k (n k)
  have hT1 : ∀ k w, T (c.single k w) = f k (n k) w := fun k w ↦
    DFinsupp.lsum_single (M := fun k ↦ c.block k) ℕ (fun k ↦ f k (n k)) k w
  have hT : ∀ {x : c.Union} {N : ℕ}, (∀ k, N ≤ k → c.coord k x = 0) →
      T x = ∑ k ∈ Finset.range N, f k (n k) (c.coord k x) := fun {x N} hx ↦ by
    conv_lhs => rw [c.eq_sum_single hx, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ hT1 k _
  have hTc : ∀ {x : c.Union} {N : ℕ}, (∀ k, N ≤ k → c.coord k x = 0) → ∀ l, c.coord l (T x) =
      ∑ k ∈ Finset.range N, c.coord l (f k (n k) (c.coord k x)) := fun hx l ↦ by
    rw [hT hx, map_sum]
  have hmin : ∀ x : c.Union, x ≠ 0 → ∃ k, c.coord k x ≠ 0 ∧ ∀ l < k, c.coord l x = 0 := by
    classical
    intro x hx
    have h1 : ∃ k, c.coord k x ≠ 0 := by
      by_contra h1
      exact hx (ext fun k ↦ (not_not.1 (not_exists.1 h1 k)).trans (map_zero _).symm)
    exact ⟨Nat.find h1, Nat.find_spec h1, fun l hl ↦ not_not.1 (Nat.find_min h1 hl)⟩
  refine ⟨T, fun g x ↦ ?_, fun x k hk ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨N, hN⟩ := c.exists_coord_eq_zero x
    rw [hT hN, hT (x := g • x) (N := N) fun k hk ↦ by rw [coord_smul, hN k hk, smul_zero],
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [coord_smul, hfG]
  · obtain ⟨N, hN⟩ := c.exists_coord_eq_zero x
    rw [hTc hN]
    exact Finset.sum_eq_zero fun l _ ↦ hf0 _ _ _ _ (hk.trans (hn1.monotone (Nat.zero_le l)))
  · obtain ⟨N, hN⟩ := c.exists_coord_eq_zero x
    obtain ⟨k, hk, hk'⟩ := hmin x hx
    obtain ⟨l, hl⟩ : ∃ l, c.coord l (f k (n k) (c.coord k x)) ≠ 0 := by
      by_contra h1
      refine hk ((injective_iff_map_eq_zero _).1 (hf k (n k)) _ (ext fun l ↦ ?_))
      exact (not_not.1 (not_exists.1 h1 l)).trans (map_zero _).symm
    have hl2 : l < n (k + 1) := not_le.1 fun h1 ↦ hl (hn2 k _ l h1)
    refine fun h0 ↦ hl ?_
    have hkN : k ∈ Finset.range N := Finset.mem_range.2 (not_le.1 fun h1 ↦ hk (hN k h1))
    have h1 := hTc hN l
    rw [h0, map_zero, Finset.sum_eq_single_of_mem k hkN] at h1
    · exact h1.symm
    · intro k' _ hne
      rcases lt_or_gt_of_ne hne with h2 | h2
      · rw [hk' k' h2, map_zero, map_zero]
      · exact hf0 _ _ _ _ (hl2.le.trans (hn1.monotone (Nat.succ_le_of_lt h2)))
  · obtain ⟨N, hN⟩ := c.exists_coord_eq_zero x
    obtain ⟨k, hk, hk'⟩ := hmin x hx
    refine ⟨k, hk, ?_⟩
    rw [hTc hN]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases h2 : l < k
    · rw [hk' l h2, map_zero, map_zero]
    · exact hf0 _ _ _ _ ((not_lt.1 h2).trans (hn1.id_le l))

/-! ### The unit sphere -/

/-- The unit sphere `SV_∞`. -/
def sphere : SubMulAction G c.Union where
  carrier := {x | c.norm x = 1}
  smul_mem' g x hx := (c.norm_smul g x).trans hx

variable {c} in
theorem mem_sphere_iff {x : c.Union} : x ∈ c.sphere ↔ c.norm x = 1 := .rfl

variable {c} in
theorem ne_zero_of_mem_sphere {x : c.Union} (hx : x ∈ c.sphere) : x ≠ 0 := fun h ↦ by
  have h1 : c.norm x = 1 := hx
  rw [h, norm_zero] at h1
  exact zero_ne_one h1

variable {c} in
/-- The point `x / |x|` of the unit sphere. -/
def normalize (x : c.Union) (hx : x ≠ 0) : c.sphere :=
  ⟨(c.norm x)⁻¹ • x, by
    rw [mem_sphere_iff, norm_real_smul, abs_of_pos (inv_pos.2 (c.norm_pos hx)),
      inv_mul_cancel₀ (c.norm_pos hx).ne']⟩

variable {c} in
theorem normalize_congr {x y : c.Union} (h : x = y) (hx : x ≠ 0) (hy : y ≠ 0) :
    normalize x hx = normalize y hy := by
  subst h
  rfl

variable {c} in
theorem normalize_smul (g : G) {x y : c.Union} (h : y = g • x) (hy : y ≠ 0) (hx : x ≠ 0) :
    normalize y hy = g • normalize x hx := by
  subst h
  refine Subtype.ext ?_
  change (c.norm (g • x))⁻¹ • g • x = g • (c.norm x)⁻¹ • x
  rw [norm_smul]
  refine ext fun k ↦ ?_
  rw [coord_real_smul, coord_smul, coord_smul, coord_real_smul]
  exact (smul_comm g _ _).symm

variable {c} in
theorem normalize_coe (x : c.sphere) (hx : (x : c.Union) ≠ 0) : normalize (x : c.Union) hx = x := by
  refine Subtype.ext ?_
  change (c.norm x)⁻¹ • (x : c.Union) = x
  rw [mem_sphere_iff.1 x.2, inv_one, one_smul]

theorem continuous_normalize {Z : Type*} [TopologicalSpace Z] {f : Z → c.Union}
    (hf : Continuous f) (h : ∀ z, f z ≠ 0) : Continuous fun z ↦ normalize (f z) (h z) :=
  (c.continuous_real_smul.comp (((c.continuous_norm.comp hf).inv₀ fun z ↦
    (c.norm_pos (h z)).ne').prodMk hf)).subtype_mk _

/-- **The infinite dimensional sphere is `H`-contractible for each group `H` of the family `𝔉_S`.**
-/
theorem subgroupContractible_sphere {H : Subgroup G} (hH : H ∈ eulerFamily S) :
    SubgroupContractible H c.sphere := by
  obtain ⟨U, hU, v, hv, rfl⟩ := hH
  -- a fixed vector in some `V_i`
  obtain ⟨i, R, hR⟩ := c.cofinal U hU
  obtain ⟨e, he⟩ := hR.symm
  let w : U.prod R := ((v, 0) : U × R)
  have hw : ∀ a ∈ MulAction.stabilizer G v, a • w = w := fun a ha ↦ Prod.ext ha (smul_zero a)
  let y : c.Union := c.incl i (e w)
  have hy : y ≠ 0 := fun h ↦ hv <| by
    have h1 : w = 0 := e.injective ((c.incl_injective i (h.trans (map_zero _).symm)).trans
      (map_zero e).symm)
    exact congrArg Prod.fst h1
  have hyG : ∀ a ∈ MulAction.stabilizer G v, a • y = y := fun a ha ↦ by
    change a • c.incl i (e w) = _
    rw [← incl_smul, ← he, hw a ha]
  obtain ⟨T, hTG, hT0, hT1, hT2⟩ := c.exists_shift i
  -- the segments do not contain the origin
  have h1 : ∀ p : I × c.sphere, (1 - (p.1 : ℝ)) • (p.2 : c.Union) + (p.1 : ℝ) • T p.2 +
      (0 : ℝ) • (0 : c.Union) ≠ 0 := fun ⟨t, x⟩ h0 ↦ by
    change (1 - (t : ℝ)) • (x : c.Union) + (t : ℝ) • T x + (0 : ℝ) • (0 : c.Union) = 0 at h0
    have hx := ne_zero_of_mem_sphere x.2
    rw [smul_zero, add_zero] at h0
    obtain ⟨k, hk, hk'⟩ := hT2 x hx
    have h2 := congrArg (c.coord k) h0
    rw [map_add, coord_real_smul, coord_real_smul, hk', smul_zero, add_zero, map_zero] at h2
    rcases smul_eq_zero.1 h2 with h3 | h3
    · rw [h3, zero_smul, zero_add, show (t : ℝ) = 1 by linarith, one_smul] at h0
      exact hT1 x hx h0
    · exact hk h3
  have h2 : ∀ p : I × c.sphere, (1 - (p.1 : ℝ)) • T p.2 + (0 : ℝ) • (p.2 : c.Union) +
      (p.1 : ℝ) • y ≠ 0 := fun ⟨t, x⟩ h0 ↦ by
    change (1 - (t : ℝ)) • T x + (0 : ℝ) • (x : c.Union) + (t : ℝ) • y = 0 at h0
    have hx := ne_zero_of_mem_sphere x.2
    rw [zero_smul, add_zero] at h0
    obtain ⟨k, hk⟩ : ∃ k, c.coord k (T x) ≠ 0 := by
      by_contra h3
      exact hT1 x hx (ext fun k ↦ (not_not.1 (not_exists.1 h3 k)).trans (map_zero _).symm)
    have hki : i < k := not_le.1 fun h3 ↦ hk (hT0 x k h3)
    have h3 := congrArg (c.coord k) h0
    rw [map_add, coord_real_smul, coord_real_smul, c.coord_incl i hki, smul_zero, add_zero,
      map_zero] at h3
    rcases smul_eq_zero.1 h3 with h4 | h4
    · rw [h4, zero_smul, zero_add, show (t : ℝ) = 1 by linarith, one_smul] at h0
      exact hy h0
    · exact hk h4
  have hr : ∀ (a : G) (r s q : ℝ) (x x' x'' : c.Union), a • (r • x + s • x' + q • x'') =
      r • a • x + s • a • x' + q • a • x'' := fun a r s q x x' x'' ↦ by
    refine ext fun k ↦ ?_
    simp only [coord_smul, map_add, coord_real_smul, smul_add, smul_comm a]
  have hsub : Continuous fun p : I × c.sphere ↦ ((p.1, (p.2 : c.Union)) : I × c.Union) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  refine .trans (m := fun x ↦ normalize (T x) (hT1 x (ne_zero_of_mem_sphere x.2)))
    (y₀ := normalize y hy)
    ⟨fun p ↦ normalize _ (h1 p), c.continuous_normalize ((c.continuous_combination
      (continuous_const.sub continuous_subtype_val) continuous_subtype_val continuous_const .id T
        0).comp hsub) h1⟩
    ⟨fun p ↦ normalize _ (h2 p), c.continuous_normalize ((c.continuous_combination
      (continuous_const.sub continuous_subtype_val) continuous_const continuous_subtype_val T .id
        y).comp hsub) h2⟩
    (fun t a ha x ↦ ?_) (fun t a ha x ↦ ?_) (fun x ↦ ?_) (fun x ↦ ?_) (fun x ↦ ?_) fun x ↦ ?_
  · refine normalize_smul a ?_ (h1 (t, a • x)) (h1 (t, x))
    rw [hr, smul_zero a, ← hTG]
    rfl
  · refine normalize_smul a ?_ (h2 (t, a • x)) (h2 (t, x))
    rw [hr, ← hTG, hyG a ha]
    rfl
  · refine (normalize_congr ?_ (h1 (0, x)) (ne_zero_of_mem_sphere x.2)).trans (normalize_coe x _)
    change (1 - ((0 : I) : ℝ)) • (x : c.Union) + ((0 : I) : ℝ) • T x + (0 : ℝ) • (0 : c.Union) = x
    rw [Icc.coe_zero, sub_zero, one_smul, zero_smul, smul_zero, add_zero, add_zero]
  · refine normalize_congr ?_ (h1 (1, x)) (hT1 x (ne_zero_of_mem_sphere x.2))
    change (1 - ((1 : I) : ℝ)) • (x : c.Union) + ((1 : I) : ℝ) • T x + (0 : ℝ) • (0 : c.Union) = T x
    rw [Icc.coe_one, sub_self, one_smul, zero_smul, smul_zero, add_zero, zero_add]
  · refine normalize_congr ?_ (h2 (0, x)) (hT1 x (ne_zero_of_mem_sphere x.2))
    change (1 - ((0 : I) : ℝ)) • T x + (0 : ℝ) • (x : c.Union) + ((0 : I) : ℝ) • y = T x
    rw [Icc.coe_zero, sub_zero, one_smul, zero_smul, zero_smul, add_zero, add_zero]
  · refine normalize_congr ?_ (h2 (1, x)) hy
    change (1 - ((1 : I) : ℝ)) • T x + (0 : ℝ) • (x : c.Union) + ((1 : I) : ℝ) • y = y
    rw [Icc.coe_one, sub_self, one_smul, zero_smul, zero_smul, add_zero, zero_add]

/-- The infinite dimensional sphere is `𝔉_S`-numerable. -/
theorem isFamilyNumerable_sphere [TopologicalSpace G] [DiscreteTopology G] :
    IsFamilyNumerable (eulerFamily S) c.sphere := by
  have hc : ∀ i, Continuous fun x : c.sphere ↦ c.proj i x := fun i ↦
    (c.continuous_linearMap (c.proj i)).comp continuous_subtype_val
  refine isFamilyNumerable_of_countable_cover
    (fun i ↦ ⟨fun x ↦ min 1 ((c.V i).gauge (c.proj i x)),
      continuous_const.min ((c.V i).continuous_gauge.comp (hc i))⟩)
    (fun i x ↦ le_min zero_le_one ((c.V i).gauge_nonneg _)) (fun i x ↦ min_le_left _ _)
    (fun i g x ↦ ?_) (fun x ↦ ?_) fun i ↦ ?_
  · change min 1 ((c.V i).gauge (c.proj i (g • (x : c.Union)))) = _
    rw [proj_smul, ComplexRep.gauge_smul]
    rfl
  · obtain ⟨i, hi⟩ := c.exists_incl_eq x
    refine ⟨i, lt_min zero_lt_one (((c.V i).gauge_nonneg _).lt_of_ne fun h ↦ ?_)⟩
    have h1 := (c.V i).eq_zero_of_gauge h.symm
    have h2 := hi i le_rfl
    rw [h1, map_zero] at h2
    exact ne_zero_of_mem_sphere x.2 h2.symm
  · refine ((c.V i).isFamilyNumerable_nonzero (c.mem i)).comap
      ⟨⟨fun x ↦ ⟨c.proj i x.1.1, fun h ↦ ?_⟩, ((hc i).comp continuous_subtype_val).subtype_mk _⟩,
        fun g x ↦ Subtype.ext (c.proj_smul i g x.1.1)⟩
    have h1 : 0 < min 1 ((c.V i).gauge (c.proj i x.1.1)) := x.2
    rw [h, ComplexRep.gauge_zero, min_eq_right zero_le_one] at h1
    exact lt_irrefl _ h1

/-! ### The unit disk -/

/-- The unit disk `DV_∞`. -/
def disk : SubMulAction G c.Union where
  carrier := {x | c.norm x ≤ 1}
  smul_mem' g x hx := (c.norm_smul g x).trans_le hx

end CofinalSequence

section Pair

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {S : AddSubmonoid (ComplexRepClass G)} (c : CofinalSequence S)

namespace CofinalSequence

/-- **The pair `(DV_∞, SV_∞)`.** (The product with a point of the universe of `G` serves to adjust
the universe.) -/
def unionPair : GTopPair G where
  carrier := PUnit.{u + 1} × c.disk
  sub :=
    { carrier := {p | c.norm (p.2 : c.Union) = 1}
      smul_mem' := fun g p hp ↦ (c.norm_smul g (p.2 : c.Union)).trans hp }

/-- The point `x` of the pair `(DV_∞, SV_∞)`. -/
def diskPoint (x : c.Union) (hx : c.norm x ≤ 1) : c.unionPair.carrier := (PUnit.unit, ⟨x, hx⟩)

/-- The vector of a point of the pair `(DV_∞, SV_∞)`. -/
def vector (p : c.unionPair.carrier) : c.Union := (show PUnit.{u + 1} × c.disk from p).2

theorem vector_diskPoint (x : c.Union) (hx : c.norm x ≤ 1) : c.vector (c.diskPoint x hx) = x := rfl

theorem norm_vector_le (p : c.unionPair.carrier) : c.norm (c.vector p) ≤ 1 :=
  (show PUnit.{u + 1} × c.disk from p).2.2

theorem mem_unionPair_sub {p : c.unionPair.carrier} :
    p ∈ c.unionPair.sub ↔ c.norm (c.vector p) = 1 := .rfl

theorem vector_smul (g : G) (p : c.unionPair.carrier) : c.vector (g • p) = g • c.vector p := rfl

variable {c} in
theorem vector_injective {p q : c.unionPair.carrier} (h : c.vector p = c.vector q) : p = q :=
  Prod.ext rfl (Subtype.ext h)

theorem continuous_vector : Continuous c.vector := continuous_subtype_val.comp continuous_snd

theorem continuous_diskPoint {Z : Type*} [TopologicalSpace Z] {f : Z → c.Union} (hf : Continuous f)
    (h : ∀ z, c.norm (f z) ≤ 1) : Continuous fun z ↦ c.diskPoint (f z) (h z) :=
  continuous_const.prodMk (hf.subtype_mk _)

/-- The unit disk of `V_∞` is `G`-contractible. -/
theorem isFamilyClassifying_disk : IsFamilyClassifying (univ : Set (Subgroup G))
    c.unionPair.carrier := by
  have h0 : c.norm 0 ≤ 1 := c.norm_zero.trans_le zero_le_one
  have hle : ∀ p : I × c.unionPair.carrier, c.norm ((p.1 : ℝ) • c.vector p.2) ≤ 1 := fun p ↦ by
    rw [norm_real_smul, abs_of_nonneg p.1.2.1]
    exact (mul_le_of_le_one_left (c.norm_nonneg _) p.1.2.2).trans (c.norm_vector_le _)
  have hc : Continuous fun p : I × c.unionPair.carrier ↦ (p.1 : ℝ) • c.vector p.2 :=
    c.continuous_real_smul.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (c.continuous_vector.comp continuous_snd))
  refine isFamilyClassifying_of_contractible (mem_univ _) (c.diskPoint 0 h0)
    (fun g ↦ vector_injective ((c.vector_smul g _).trans (smul_zero g)))
    ⟨⟨⟨⟨fun p ↦ c.diskPoint ((p.1 : ℝ) • c.vector p.2) (hle p), c.continuous_diskPoint hc hle⟩,
      fun p ↦ vector_injective ?_, fun p ↦ vector_injective ?_⟩, fun t g p ↦ vector_injective ?_⟩⟩
  · change ((0 : I) : ℝ) • c.vector p = 0
    rw [Icc.coe_zero, zero_smul]
  · change ((1 : I) : ℝ) • c.vector p = c.vector p
    rw [Icc.coe_one, one_smul]
  · change (t : ℝ) • c.vector (g • p) = g • (t : ℝ) • c.vector p
    refine CofinalSequence.ext fun k ↦ ?_
    rw [coord_real_smul, coord_smul, coord_real_smul, vector_smul, coord_smul]
    exact (smul_comm g _ _).symm

/-- **The infinite dimensional sphere `SV_∞` is a classifying space for the family `𝔉_S`** (T. tom
Dieck, *Transformation Groups*, III.(3.11), p. 195). -/
theorem isFamilyClassifying_sphere :
    IsFamilyClassifying (eulerFamily S) c.unionPair.sub := by
  let f : EquivariantMap G c.sphere c.unionPair.sub :=
    ⟨⟨fun x ↦ ⟨c.diskPoint x x.2.le, x.2⟩, (c.continuous_diskPoint continuous_subtype_val
      fun x : c.sphere ↦ x.2.le).subtype_mk _⟩, fun _ _ ↦ rfl⟩
  let s : EquivariantMap G c.unionPair.sub c.sphere :=
    ⟨⟨fun p ↦ ⟨c.vector p, p.2⟩, (c.continuous_vector.comp continuous_subtype_val).subtype_mk _⟩,
      fun _ _ ↦ rfl⟩
  exact (isFamilyClassifying_iff_contractible (c.isFamilyNumerable_sphere.comap s)).2 fun K hK ↦
    (c.subgroupContractible_sphere hK).of_retract f s fun _ ↦ rfl

/-- The inclusion `SV_∞ ⊂ DV_∞` is a closed `G`-cofibration. -/
theorem isGCofibration_unionPair :
    IsGCofibration G (c.unionPair.sub : Set c.unionPair.carrier) := by
  -- the homotopy `x ↦ x / max(|x|, 1 / (1 + t))`
  let l : I × c.unionPair.carrier → ℝ := fun p ↦ max (c.norm (c.vector p.2)) (1 + (p.1 : ℝ))⁻¹
  have hp : ∀ t : I, 0 < 1 + (t : ℝ) := fun t ↦ by linarith [t.2.1]
  have hl0 : ∀ p, 0 < l p := fun p ↦ lt_max_of_lt_right (inv_pos.2 (hp p.1))
  have hlc : Continuous l := (c.continuous_norm.comp (c.continuous_vector.comp continuous_snd)).max
    ((continuous_const.add (continuous_subtype_val.comp continuous_fst)).inv₀ fun p ↦ (hp p.1).ne')
  have hle : ∀ p, c.norm ((l p)⁻¹ • c.vector p.2) ≤ 1 := fun p ↦ by
    rw [norm_real_smul, abs_of_pos (inv_pos.2 (hl0 p)), inv_mul_le_one₀ (hl0 p)]
    exact le_max_left _ _
  have hc : Continuous fun p ↦ (l p)⁻¹ • c.vector p.2 :=
    c.continuous_real_smul.comp ((hlc.inv₀ fun p ↦ (hl0 p).ne').prodMk
      (c.continuous_vector.comp continuous_snd))
  refine isGCofibration_of_deformation
    ⟨fun p ↦ 2 * (1 - c.norm (c.vector p)), continuous_const.mul (continuous_const.sub
      (c.continuous_norm.comp c.continuous_vector))⟩
    ⟨fun p ↦ c.diskPoint _ (hle p), c.continuous_diskPoint hc hle⟩ (fun g p ↦ ?_) (fun p ↦ ?_)
    (fun p ↦ ?_) (fun t g p ↦ vector_injective ?_) (fun p ↦ vector_injective ?_)
    (fun t p hp ↦ vector_injective ?_) fun p hp ↦ ?_
  · change 2 * (1 - c.norm (c.vector (g • p))) = _
    rw [vector_smul, norm_smul]
    rfl
  · exact mul_nonneg zero_le_two (sub_nonneg.2 (c.norm_vector_le p))
  · refine (c.mem_unionPair_sub).trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · change 2 * (1 - c.norm (c.vector p)) = 0
      rw [h, sub_self, mul_zero]
    · have h : 2 * (1 - c.norm (c.vector p)) = 0 := h
      linarith
  · change (max (c.norm (c.vector (g • p))) (1 + (t : ℝ))⁻¹)⁻¹ • c.vector (g • p) =
      g • (max (c.norm (c.vector p)) (1 + (t : ℝ))⁻¹)⁻¹ • c.vector p
    rw [vector_smul, norm_smul]
    refine CofinalSequence.ext fun k ↦ ?_
    rw [coord_real_smul, coord_smul, coord_smul, coord_real_smul]
    exact (smul_comm g _ _).symm
  · change (max (c.norm (c.vector p)) (1 + ((0 : I) : ℝ))⁻¹)⁻¹ • c.vector p = c.vector p
    rw [Icc.coe_zero, add_zero, inv_one, max_eq_right (c.norm_vector_le p), inv_one, one_smul]
  · have h1 : c.norm (c.vector p) = 1 := hp
    change (max (c.norm (c.vector p)) (1 + (t : ℝ))⁻¹)⁻¹ • c.vector p = c.vector p
    rw [h1, max_eq_left (inv_le_one_of_one_le₀ (by linarith [t.2.1])), inv_one, one_smul]
  · have h1 : 2 * (1 - c.norm (c.vector p)) < 1 := hp
    have h2 : 0 < c.norm (c.vector p) := by linarith
    change c.norm ((max (c.norm (c.vector p)) (1 + ((1 : I) : ℝ))⁻¹)⁻¹ • c.vector p) = 1
    rw [Icc.coe_one, max_eq_left (by norm_num; linarith), norm_real_smul,
      abs_of_pos (inv_pos.2 h2), inv_mul_cancel₀ h2.ne']

/-- **`(DV_∞, SV_∞)` is a pair of classifying spaces for the families `𝔉_∞` and `𝔉_S`.** -/
theorem isFamilyPair_unionPair : IsFamilyPair univ (eulerFamily S) c.unionPair :=
  .of_isGCofibration c.isFamilyClassifying_disk c.isFamilyClassifying_sphere
    c.isGCofibration_unionPair

/-! ### The inclusions `(DV_i, SV_i) → (DV_∞, SV_∞)` -/

/-- The positive number by which the vector `v` of `V_i` is divided. It is `|v|` for `‖v‖ ≥ 1`,
where `‖v‖` is the invariant norm of `V_i` and `|v|` is the norm of `V_∞`. -/
def inclScale (i : ℕ) (v : c.V i) : ℝ := max (c.norm (c.incl i v)) (1 - (c.V i).gauge v)

omit [TopologicalSpace G] [DiscreteTopology G] in
theorem inclScale_pos (i : ℕ) (v : c.V i) : 0 < c.inclScale i v := by
  by_cases h : v = 0
  · refine lt_max_of_lt_right ?_
    rw [h, ComplexRep.gauge_zero, sub_zero]
    exact zero_lt_one
  · exact lt_max_of_lt_left (c.norm_pos fun h1 ↦
      h (c.incl_injective i (h1.trans (map_zero _).symm)))

omit [TopologicalSpace G] [DiscreteTopology G] in
theorem norm_inclScale_le (i : ℕ) (v : c.V i) :
    c.norm ((c.inclScale i v)⁻¹ • c.incl i v) ≤ 1 := by
  rw [norm_real_smul, abs_of_pos (inv_pos.2 (c.inclScale_pos i v)),
    inv_mul_le_one₀ (c.inclScale_pos i v)]
  exact le_max_left _ _

omit [TopologicalSpace G] [DiscreteTopology G] in
theorem continuous_inclScale (i : ℕ) : Continuous (c.inclScale i) :=
  (c.continuous_norm.comp (c.continuous_incl i)).max
    (continuous_const.sub (c.V i).continuous_gauge)

/-- **The inclusion `(V_i, {‖v‖ ≥ 1}) → (DV_∞, SV_∞)`**: the vector `v` is mapped to a positive
multiple of `v`, which has norm `1` for `‖v‖ ≥ 1`. -/
def inclPair (i : ℕ) : diskPair (c.V i) ⟶ c.unionPair where
  toMap := ⟨⟨fun p ↦ c.diskPoint _ (c.norm_inclScale_le i (repPairEquiv (c.V i) p).2),
    (c.continuous_diskPoint (c.continuous_real_smul.comp
      (((c.continuous_inclScale i).inv₀ fun v ↦ (c.inclScale_pos i v).ne').prodMk
        (c.continuous_incl i))) (c.norm_inclScale_le i)).comp (continuous_repPair_snd (c.V i))⟩,
    fun g p ↦ vector_injective (by
      change (c.inclScale i (g • (repPairEquiv (c.V i) p).2))⁻¹ •
        c.incl i (g • (repPairEquiv (c.V i) p).2) =
          g • (c.inclScale i (repPairEquiv (c.V i) p).2)⁻¹ • c.incl i (repPairEquiv (c.V i) p).2
      rw [inclScale, incl_smul, norm_smul, ComplexRep.gauge_smul]
      refine CofinalSequence.ext fun k ↦ ?_
      rw [coord_real_smul, coord_smul, coord_smul, coord_real_smul]
      exact (smul_comm g _ _).symm)⟩
  mapsTo p hp := hp.elim (fun h ↦ h.elim) fun h ↦ by
    let v : c.V i := (repPairEquiv (c.V i) p).2
    have h : 1 ≤ (c.V i).gauge v := h
    change c.norm ((c.inclScale i v)⁻¹ • c.incl i v) = 1
    have h1 : c.inclScale i v = c.norm (c.incl i v) :=
      max_eq_left ((sub_nonpos.2 h).trans (c.norm_nonneg _))
    rw [norm_real_smul, abs_of_pos (inv_pos.2 (c.inclScale_pos i v)), h1]
    exact inv_mul_cancel₀ (h1 ▸ c.inclScale_pos i v).ne'

theorem vector_inclPair (i : ℕ) (v : c.V i) :
    c.vector ((c.inclPair i).toMap (diskPair.mk v)) = (c.inclScale i v)⁻¹ • c.incl i v := rfl

end CofinalSequence

/-! ### The localization in terms of `(DV_∞, SV_∞)` -/

namespace StableHomologyTheory

variable {C : ObjectProperty (PointedGSpace.{u} G)} {A : Type*} [AddCommGroup A] [DecidableEq A]
  {T : StableHomologyTheory.{u, u, w} C A} (hC : IsFamilyStable C) (hT : T.IsAdditive)
  (X : C.FullSubcategory) (a : A)

/-- The origin of `DV_∞` as a fixed point. -/
theorem _root_.TopComb.CofinalSequence.smul_diskPoint_zero (g : G) :
    g • c.diskPoint 0 (c.norm_zero.trans_le zero_le_one) =
      c.diskPoint 0 (c.norm_zero.trans_le zero_le_one) :=
  CofinalSequence.vector_injective ((c.vector_smul g _).trans (smul_zero g))

/-- **The passage to `V_∞`** (T. tom Dieck, *Transformation Groups*, p. 195): the direct limit of
the groups `h_a((DV_i, SV_i) × X)` and the maps induced by the inclusions `V_i ⊂ V_{i+1}` is
isomorphic to `h_a((DV_∞, SV_∞) × X)`. -/
def sphereUnionEquiv :
    AddCommGroup.DirectLimit (fun i ↦ (T.h a).obj (hC.suspension.obj (c.V i) X))
      (T.sphereTransition hC.suspension c X a) ≃+
        (T.h a).obj (hC.smashObj c.unionPair c.isGCofibration_unionPair X) :=
  sphereFamilyEquiv hC c.isGCofibration_unionPair c.isFamilyPair_unionPair hT _
    c.smul_diskPoint_zero c X a

/-- The isomorphism is induced by the inclusions `(DV_i, SV_i) ⊂ (DV_∞, SV_∞)`. -/
theorem sphereUnionEquiv_of (i : ℕ) (y : (T.h a).obj (hC.suspension.obj (c.V i) X)) :
    sphereUnionEquiv c hC hT X a (AddCommGroup.DirectLimit.of _ _ i y) =
      (T.h a).map (diskSmashHom hC c.isGCofibration_unionPair (c.inclPair i) X) y :=
  sphereFamilyEquiv_of hC _ c.isFamilyPair_unionPair hT _ _ c X a i _ y

end StableHomologyTheory

end Pair

end TopComb
