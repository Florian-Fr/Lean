module

public import TopComb.EquivariantHomotopy.LocalizationFamilies.LocalPairs
public import TopComb.EquivariantHomotopy.StableLocalization.DirectLimits
public import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.Topology.CompactOpen

/-!
# The union of a cofinal sequence of representations

Let `V_0 ⊂ V_1 ⊂ …` be a cofinal sequence of representations with `V_{i+1} = V_i ⊕ W_i`. The union
`V_∞ = ⋃ V_i` (`TopComb.CofinalSequence.Union`) is the direct sum `V_0 ⊕ W_0 ⊕ W_1 ⊕ …`, with the
colimit topology of the subspaces `V_i`; see T. tom Dieck, *Transformation Groups*, de Gruyter,
1987, p. 195.

## Main definitions and statements

* `CofinalSequence.incl i`, `CofinalSequence.proj i`: the inclusion `V_i → V_∞` and the projection
  `V_∞ → V_i`;
* `CofinalSequence.continuous_iff`, `CofinalSequence.continuous_prod_iff`: the topology of `V_∞`;
* `CofinalSequence.continuous_combination`: homotopies between linear maps;
* `CofinalSequence.norm`: an invariant norm on `V_∞`, the sum of the invariant norms of the
  summands.
-/

@[expose] public section

noncomputable section

open Set Topology TauCeti

universe v

namespace TopComb

namespace CofinalSequence

variable {G : Type v} [Group G] {S : AddSubmonoid (ComplexRepClass G)} (c : CofinalSequence S)

/-! ### The vector space -/

/-- The summands `V_0, W_0, W_1, …` of the union. -/
def block : ℕ → ComplexRep G
  | 0 => c.V 0
  | i + 1 => c.W i

/-- The isomorphism `V_i ⊕ W_i ≅ V_{i+1}`. -/
def blockIso (i : ℕ) : (c.V i × c.block (i + 1)) ≃ₗ[ℂ] c.V (i + 1) := c.iso i

theorem blockIso_smul (i : ℕ) (g : G) (v : c.V i) (w : c.block (i + 1)) :
    c.blockIso i (g • v, g • w) = g • c.blockIso i (v, w) :=
  c.iso_smul i g ((v, w) : c.V i × c.W i)

/-- **The union `V_∞ = ⋃ V_i`** of a cofinal sequence, as the direct sum `V_0 ⊕ W_0 ⊕ W_1 ⊕ …`. -/
def Union : Type := Π₀ k, c.block k

instance : AddCommGroup c.Union := inferInstanceAs (AddCommGroup (Π₀ k, c.block k))

instance : Module ℂ c.Union := inferInstanceAs (Module ℂ (Π₀ k, c.block k))

instance : DistribMulAction G c.Union := inferInstanceAs (DistribMulAction G (Π₀ k, c.block k))

/-- The coordinate `V_∞ → W_{k-1}`. -/
def coord (k : ℕ) : c.Union →ₗ[ℂ] c.block k := DFinsupp.lapply k

/-- The inclusion of a summand. -/
def single (k : ℕ) : c.block k →ₗ[ℂ] c.Union :=
  DFinsupp.lsingle (R := ℂ) (M := fun k ↦ c.block k) k

variable {c}

theorem ext {x y : c.Union} (h : ∀ k, c.coord k x = c.coord k y) : x = y := DFinsupp.ext h

variable (c)

theorem coord_smul (k : ℕ) (g : G) (x : c.Union) : c.coord k (g • x) = g • c.coord k x := rfl

theorem coord_single_self (k : ℕ) (w : c.block k) : c.coord k (c.single k w) = w :=
  DFinsupp.single_eq_same (β := fun k ↦ c.block k)

theorem coord_single_of_ne {k l : ℕ} (h : l ≠ k) (w : c.block k) : c.coord l (c.single k w) = 0 :=
  DFinsupp.single_eq_of_ne (β := fun k ↦ c.block k) h

theorem coord_real_smul (k : ℕ) (t : ℝ) (x : c.Union) : c.coord k (t • x) = t • c.coord k x :=
  (c.coord k).map_smul_of_tower t x

theorem single_smul (k : ℕ) (g : G) (w : c.block k) : c.single k (g • w) = g • c.single k w := by
  refine ext fun l ↦ ?_
  rw [coord_smul]
  by_cases h : l = k
  · subst h
    rw [coord_single_self, coord_single_self]
  · rw [coord_single_of_ne c h, coord_single_of_ne c h, smul_zero]

/-- The coordinates of an element vanish from some index on. -/
theorem exists_coord_eq_zero (x : c.Union) : ∃ n, ∀ k, n ≤ k → c.coord k x = 0 := by
  classical
  refine ⟨(DFinsupp.support x).sup id + 1, fun k hk ↦ ?_⟩
  by_contra h
  have h1 : k ∈ DFinsupp.support x := DFinsupp.mem_support_iff.2 h
  have h2 : k ≤ (DFinsupp.support x).sup id := Finset.le_sup (f := id) h1
  omega

/-- The inclusion `V_i → V_∞`. -/
def incl : ∀ i, c.V i →ₗ[ℂ] c.Union
  | 0 => c.single 0
  | i + 1 => ((incl i).coprod (c.single (i + 1))) ∘ₗ (c.blockIso i).symm.toLinearMap

/-- The projection `V_∞ → V_i`. -/
def proj : ∀ i, c.Union →ₗ[ℂ] c.V i
  | 0 => c.coord 0
  | i + 1 => (c.blockIso i).toLinearMap ∘ₗ ((proj i).prod (c.coord (i + 1)))

theorem incl_succ (i : ℕ) (v : c.V i) (w : c.block (i + 1)) :
    c.incl (i + 1) (c.blockIso i (v, w)) =
      c.incl i v + c.single (i + 1) w := by
  change (c.incl i).coprod (c.single (i + 1))
    ((c.blockIso i).symm (c.blockIso i (v, w))) = _
  rw [LinearEquiv.symm_apply_apply, LinearMap.coprod_apply]

theorem proj_succ (i : ℕ) (x : c.Union) :
    c.proj (i + 1) x = c.blockIso i (c.proj i x, c.coord (i + 1) x) := rfl

theorem incl_smul (i : ℕ) (g : G) (v : c.V i) : c.incl i (g • v) = g • c.incl i v := by
  induction i with
  | zero => exact c.single_smul 0 g v
  | succ i ih =>
    obtain ⟨⟨v, w⟩, rfl⟩ := (c.blockIso i).surjective v
    rw [← blockIso_smul, incl_succ, incl_succ, ih, single_smul, smul_add]

theorem proj_smul (i : ℕ) (g : G) (x : c.Union) : c.proj i (g • x) = g • c.proj i x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [proj_succ, proj_succ, ih, coord_smul, blockIso_smul]

theorem coord_incl (i : ℕ) {k : ℕ} (hk : i < k) (v : c.V i) : c.coord k (c.incl i v) = 0 := by
  induction i with
  | zero => exact c.coord_single_of_ne hk.ne' v
  | succ i ih =>
    obtain ⟨⟨v, w⟩, rfl⟩ := (c.blockIso i).surjective v
    rw [incl_succ, map_add, ih (by omega) v, coord_single_of_ne c hk.ne', add_zero]

/-- The composite of the projection with the inclusion is the truncation. -/
theorem coord_incl_proj (i k : ℕ) (x : c.Union) :
    c.coord k (c.incl i (c.proj i x)) = if k ≤ i then c.coord k x else 0 := by
  induction i with
  | zero =>
    change c.coord k (c.single 0 (c.coord 0 x)) = _
    split_ifs with h
    · obtain rfl : k = 0 := by omega
      exact c.coord_single_self 0 _
    · exact c.coord_single_of_ne (by omega) _
  | succ i ih =>
    rw [proj_succ, incl_succ, map_add, ih]
    by_cases h : k = i + 1
    · subst h
      rw [ite_eq_right (by omega), ite_eq_left le_rfl, zero_add]
      exact c.coord_single_self _ _
    · rw [coord_single_of_ne c h, add_zero]
      exact if_congr (by omega) rfl rfl

/-- The elements whose coordinates vanish from the index `i + 1` on are the elements of `V_i`. -/
theorem incl_proj {i : ℕ} {x : c.Union} (h : ∀ k, i < k → c.coord k x = 0) :
    c.incl i (c.proj i x) = x := by
  refine ext fun k ↦ ?_
  rw [coord_incl_proj]
  split_ifs with hk
  exacts [rfl, (h k (not_le.1 hk)).symm]

theorem proj_incl (i : ℕ) (v : c.V i) : c.proj i (c.incl i v) = v := by
  induction i with
  | zero => exact c.coord_single_self 0 v
  | succ i ih =>
    obtain ⟨⟨v, w⟩, rfl⟩ := (c.blockIso i).surjective v
    have h1 : c.proj i (c.single (i + 1) w) = 0 := by
      have h2 : c.incl i (c.proj i (c.single (i + 1) w)) = 0 := by
        refine ext fun k ↦ ?_
        rw [coord_incl_proj, map_zero]
        split_ifs with hk
        · exact c.coord_single_of_ne (by omega) _
        · rfl
      -- the inclusion of `V_i` is injective by induction
      rw [← ih (c.proj i (c.single (i + 1) w)), h2, map_zero]
    rw [incl_succ, map_add, proj_succ, proj_succ, ← map_add]
    refine congrArg _ (Prod.ext ?_ ?_)
    · change c.proj i (c.incl i v) + c.proj i (c.single (i + 1) w) = v
      rw [h1, add_zero, ih]
    · change c.coord (i + 1) (c.incl i v) + c.coord (i + 1) (c.single (i + 1) w) = w
      rw [coord_incl c i i.lt_succ_self]
      rw [zero_add, coord_single_self]

theorem incl_injective (i : ℕ) : Function.Injective (c.incl i) :=
  Function.LeftInverse.injective (c.proj_incl i)

/-- The inclusions are compatible with `V_i ⊂ V_{i+1}`. -/
theorem incl_iso (i : ℕ) (v : c.V i) :
    c.incl (i + 1) (c.iso i ((v, 0) : c.V i × c.W i)) = c.incl i v := by
  refine (c.incl_succ i v 0).trans ?_
  rw [map_zero, add_zero]

/-- `V_∞` is the union of the `V_i`. -/
theorem exists_incl_eq (x : c.Union) : ∃ i, ∀ j, i ≤ j → c.incl j (c.proj j x) = x := by
  obtain ⟨n, hn⟩ := c.exists_coord_eq_zero x
  exact ⟨n, fun j hj ↦ c.incl_proj fun k hk ↦ hn k (hj.trans hk.le)⟩

/-- A linear map from a finite dimensional space to `V_∞` has its image in some `V_i`. -/
theorem exists_incl_comp_eq {F : Type*} [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    (f : F →ₗ[ℂ] c.Union) : ∃ i, ∀ u, c.incl i (c.proj i (f u)) = f u := by
  let b := Module.finBasis ℂ F
  choose i hi using fun j ↦ c.exists_incl_eq (f (b j))
  refine ⟨Finset.univ.sup i, fun u ↦ ?_⟩
  have h : (c.incl _ ∘ₗ c.proj _) ∘ₗ f = f :=
    b.ext fun j ↦ hi j _ (Finset.le_sup (f := i) (Finset.mem_univ j))
  exact LinearMap.congr_fun h u

/-! ### The topology -/

/-- The colimit topology. -/
instance : TopologicalSpace c.Union := ⨆ i, .coinduced (c.incl i) inferInstance

theorem continuous_iff {Z : Type*} [TopologicalSpace Z] {f : c.Union → Z} :
    Continuous f ↔ ∀ i, Continuous fun v ↦ f (c.incl i v) := by
  rw [continuous_iSup_dom]
  exact forall_congr' fun i ↦ continuous_coinduced_dom

theorem continuous_incl (i : ℕ) : Continuous (c.incl i) := c.continuous_iff.1 continuous_id i

/-- The map from the topological sum of the `V_i` is a quotient map. -/
theorem isQuotientMap_incl :
    IsQuotientMap fun p : Σ i, c.V i ↦ c.incl p.1 p.2 := by
  refine ⟨isCoinducing_iff.2 fun s ↦ ?_, fun x ↦ ?_⟩
  swap
  · obtain ⟨i, hi⟩ := c.exists_incl_eq x
    exact ⟨⟨i, c.proj i x⟩, hi i le_rfl⟩
  · refine isOpen_sigma_iff.trans (Iff.trans ?_ isOpen_iSup_iff.symm)
    exact forall_congr' fun i ↦ isOpen_coinduced.symm

/-- For a locally compact space `W` the product `W × V_∞` has the colimit topology of the subspaces
`W × V_i`. -/
theorem continuous_prod_iff {W Z : Type*} [TopologicalSpace W] [LocallyCompactSpace W]
    [TopologicalSpace Z] {f : W × c.Union → Z} :
    Continuous f ↔ ∀ i, Continuous fun p : W × c.V i ↦ f (p.1, c.incl i p.2) := by
  refine ⟨fun h i ↦ h.comp (continuous_fst.prodMk ((c.continuous_incl i).comp continuous_snd)),
    fun h ↦ c.isQuotientMap_incl.continuous_lift_prod_right ?_⟩
  have h1 : Continuous fun p : (Σ i, c.V i) × W ↦ f (p.2, c.incl p.1.1 p.1.2) := by
    rw [← (Homeomorph.sigmaProdDistrib (X := fun i ↦ c.V i) (Y := W)).symm.comp_continuous_iff']
    exact continuous_sigma fun i ↦ (h i).comp continuous_swap
  exact h1.comp continuous_swap

/-- Linear maps to finite dimensional spaces are continuous. -/
theorem continuous_linearMap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : c.Union →ₗ[ℂ] F) : Continuous f :=
  c.continuous_iff.2 fun i ↦ (f ∘ₗ c.incl i).continuous_of_finiteDimensional

/-- **Homotopies between linear maps.** For linear maps `P`, `Q` of `V_∞` to itself, a vector `e`
and continuous functions `a`, `b`, `d` on a locally compact space `W`, the map `(w, x) ↦ a(w) P(x) +
b(w) Q(x) + d(w) e` is continuous. -/
theorem continuous_combination {W : Type*} [TopologicalSpace W] [LocallyCompactSpace W]
    {a b d : W → ℝ} (ha : Continuous a) (hb : Continuous b) (hd : Continuous d)
    (P Q : c.Union →ₗ[ℂ] c.Union) (e : c.Union) :
    Continuous fun p : W × c.Union ↦ a p.1 • P p.2 + b p.1 • Q p.2 + d p.1 • e := by
  refine c.continuous_prod_iff.2 fun i ↦ ?_
  obtain ⟨j, hj⟩ := c.exists_incl_comp_eq
    ((((P ∘ₗ c.incl i).coprod (Q ∘ₗ c.incl i)).coprod (LinearMap.toSpanSingleton ℂ _ e)))
  have hP : ∀ v, c.incl j (c.proj j (P (c.incl i v))) = P (c.incl i v) := fun v ↦ by
    simpa using hj ((v, 0), 0)
  have hQ : ∀ v, c.incl j (c.proj j (Q (c.incl i v))) = Q (c.incl i v) := fun v ↦ by
    simpa using hj ((0, v), 0)
  have he : c.incl j (c.proj j e) = e := by simpa using hj ((0, 0), 1)
  have h1 : Continuous fun v ↦ c.proj j (P (c.incl i v)) :=
    (c.proj j ∘ₗ P ∘ₗ c.incl i).continuous_of_finiteDimensional
  have h2 : Continuous fun v ↦ c.proj j (Q (c.incl i v)) :=
    (c.proj j ∘ₗ Q ∘ₗ c.incl i).continuous_of_finiteDimensional
  have h3 : Continuous fun p : W × c.V i ↦ a p.1 • c.proj j (P (c.incl i p.2)) +
      b p.1 • c.proj j (Q (c.incl i p.2)) + d p.1 • c.proj j e :=
    (((ha.comp continuous_fst).smul (h1.comp continuous_snd)).add
      ((hb.comp continuous_fst).smul (h2.comp continuous_snd))).add
        ((hd.comp continuous_fst).smul continuous_const)
  refine ((c.continuous_incl j).comp h3).congr fun p ↦ ?_
  change c.incl j _ = _
  rw [map_add, map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower,
    LinearMap.map_smul_of_tower, hP, hQ, he]

/-- The multiplication with real numbers is continuous. -/
theorem continuous_real_smul : Continuous fun p : ℝ × c.Union ↦ p.1 • p.2 :=
  (c.continuous_combination continuous_id continuous_const continuous_const .id 0 0
    (b := fun _ ↦ 0) (d := fun _ ↦ 0)).congr fun p ↦ by
      rw [zero_smul, zero_smul, add_zero, add_zero]
      rfl

/-- The action of `G` is continuous. -/
instance [TopologicalSpace G] [DiscreteTopology G] : ContinuousSMul G c.Union :=
  ⟨continuous_prod_of_discrete_left.2 fun g ↦ c.continuous_iff.2 fun i ↦
    ((c.continuous_incl i).comp ((c.V i).continuous_smul_const g)).congr fun v ↦ c.incl_smul i g v⟩

/-! ### The norm -/

variable [Finite G]

/-- **The invariant norm on `V_∞`**: the sum of the invariant norms of the coordinates. -/
def norm (x : c.Union) : ℝ := ∑ᶠ k, (c.block k).gauge (c.coord k x)

theorem norm_eq_sum {x : c.Union} {n : ℕ} (h : ∀ k, n ≤ k → c.coord k x = 0) :
    c.norm x = ∑ k ∈ Finset.range n, (c.block k).gauge (c.coord k x) :=
  finsum_eq_sum_of_support_subset _ fun k hk ↦ by
    by_contra h1
    refine hk ?_
    change (c.block k).gauge (c.coord k x) = 0
    rw [h k (by simpa using h1), ComplexRep.gauge_zero]

theorem norm_nonneg (x : c.Union) : 0 ≤ c.norm x := finsum_nonneg fun k ↦ (c.block k).gauge_nonneg _

theorem norm_smul (g : G) (x : c.Union) : c.norm (g • x) = c.norm x :=
  finsum_congr fun k ↦ (c.block k).gauge_smul g _

theorem norm_real_smul (t : ℝ) (x : c.Union) : c.norm (t • x) = |t| * c.norm x := by
  obtain ⟨n, hn⟩ := c.exists_coord_eq_zero x
  rw [c.norm_eq_sum hn, c.norm_eq_sum (x := t • x) fun k hk ↦ by
    rw [coord_real_smul, hn k hk, smul_zero], Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [coord_real_smul, ComplexRep.gauge_real_smul]

theorem norm_zero : c.norm 0 = 0 := by
  rw [c.norm_eq_sum (n := 0) fun k _ ↦ map_zero _, Finset.sum_range_zero]

theorem eq_zero_of_norm {x : c.Union} (h : c.norm x = 0) : x = 0 := by
  obtain ⟨n, hn⟩ := c.exists_coord_eq_zero x
  rw [c.norm_eq_sum hn, Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ (c.block k).gauge_nonneg _] at h
  refine ext fun k ↦ ?_
  rw [map_zero]
  by_cases hk : k < n
  · exact (c.block k).eq_zero_of_gauge (h k (Finset.mem_range.2 hk))
  · exact hn k (not_lt.1 hk)

theorem norm_pos {x : c.Union} (h : x ≠ 0) : 0 < c.norm x :=
  (c.norm_nonneg x).lt_of_ne fun h' ↦ h (c.eq_zero_of_norm h'.symm)

theorem continuous_norm : Continuous c.norm := by
  refine c.continuous_iff.2 fun i ↦ ?_
  have h : Continuous fun v ↦ ∑ k ∈ Finset.range (i + 1),
      (c.block k).gauge (c.coord k (c.incl i v)) :=
    continuous_finsetSum _ fun k _ ↦ (c.block k).continuous_gauge.comp
      (c.coord k ∘ₗ c.incl i).continuous_of_finiteDimensional
  exact h.congr fun v ↦ (c.norm_eq_sum fun k hk ↦ c.coord_incl i hk v).symm

end CofinalSequence

end TopComb
