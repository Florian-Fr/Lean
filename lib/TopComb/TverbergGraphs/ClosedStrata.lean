module

public import TopComb.TverbergGraphs.AffineTuples
public import TopComb.TverbergGraphs.RefinedCriterion

/-!
# Closed strata of the fixed sphere

Let `G` be a group that acts on a finite set of labels, and let `a : Δ_n → ℝ^d` be an affine map.
The stratum `N_G(U)` of a set `U` of vertices of the join consists of the fixed unit vectors `y` of
the test space with `U_{a,y} = U`. The columns of a fixed vector are constant on the orbits, and
they correspond to affine functions on `ℝ^d`. In this way a closed stratum gives a tuple of affine
functions indexed by the orbits, and the theorem on the signs of such tuples shows that `U` contains
many orbits in every column `Q_j`.

* `TopComb.TverbergGraphs.isClosed_stratum_iff`: the dual characterization of closed strata,
  **Lemma 2.4 of arXiv:2611.41670**;
* `TopComb.TverbergGraphs.affineFunctionEquiv`: vectors of `ℝ^{d+1}` as affine functions on `ℝ^d`;
* `TopComb.TverbergGraphs.card_labelOrbits_sub_le_ncard`: if the points `a(p_j)` affinely span
  `ℝ^d` and the stratum of `U` is not empty and closed, every set `U ∩ Q_j` contains at least
  `k - d` of the `k` orbits, for every group `G`;
* `TopComb.TverbergGraphs.card_sub_mul_le_ncard_of_isClosed_stratum`,
  `TopComb.TverbergGraphs.mul_sub_le_ncard_of_isClosed_stratum`: the numbers of labels, if all
  orbits have the same number of elements;
* `TopComb.TverbergGraphs.exists_card_le_forall_mem_iff_of_isClosed_stratum`: **Theorem 2.6 of
  arXiv:2611.41670**, for the action of `𝔽_p^α` on `𝔽_p^α × [k]` by translations.
-/

@[expose] public section

noncomputable section

open Finset Module TopComb.TverbergCounts

namespace TopComb.TverbergGraphs

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {n d : ℕ} {G : Type} [Group G] [MulAction G Λ]
  {a : (Fin (n + 1) → ℝ) → Fin d → ℝ} {U : Set (Vertex n Λ)}

/-! ### The dual characterization -/

omit [DecidableEq Λ] in
theorem inner_smul_testSpace (t : ℝ) (y z : TestSpace Λ d) :
    inner ℝ (t • y) z = t * inner ℝ y z := real_inner_smul_left y z t

theorem mem_stratum_iff_forall {y : TestSpace Λ d} :
    y ∈ stratum G a U ↔ ‖y‖ = 1 ∧ (∀ g : G, testRep Λ d G g y = y) ∧
      (∀ u ∈ U, inner ℝ y (testVertex a u) ≤ 0) ∧ ∀ v ∉ U, 0 < inner ℝ y (testVertex a v) := by
  refine and_congr_right fun _ => and_congr_right fun _ =>
    ⟨?_, fun h => Set.ext fun v => ⟨?_, h.1 v⟩⟩
  · rintro rfl
    exact ⟨fun _ h => h, fun _ h => not_le.1 h⟩
  · intro hv
    by_contra hvU
    exact (h.2 v hvU).not_ge hv

/-- A set `U` of vertices with a nonempty stratum is a `G`-box. -/
theorem isBox_of_stratum_nonempty (h : (stratum G a U).Nonempty) : IsBox G U := by
  obtain ⟨y, hy1, hyG, rfl⟩ := h
  have := nonempty_labels_of_unit hy1
  exact isBox_nonposVertices a hyG

/-- Let `y₀` be a point of the stratum of `U`, where `U` is not the set of all vertices, and let
`y₁` be a vector with nonpositive scalar products with the values of the test map at the vertices in
`U`. Then the segment from `y₀` to `y₁` does not contain zero. -/
theorem segment_ne_zero (hU : U ≠ Set.univ) {y₀ y₁ : TestSpace Λ d} (hy₀ : y₀ ∈ stratum G a U)
    (hy₁ : y₁ ≠ 0) (h₁ : ∀ u ∈ U, inner ℝ y₁ (testVertex a u) ≤ 0) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : (1 - t) • y₀ + t • y₁ ≠ 0 := by
  intro h0
  obtain ⟨h1, -, h2, h3⟩ := mem_stratum_iff_forall.1 hy₀
  have ht : 0 < 1 - t := by
    refine lt_of_le_of_ne (by linarith) fun h => hy₁ ?_
    have h4 : t = 1 := by linarith
    rw [h4] at h0
    simpa using h0
  obtain ⟨⟨j, c⟩, hc⟩ := (Set.ne_univ_iff_exists_notMem _).1 hU
  refine (sum_pos' (fun b _ => ?_) ⟨c, mem_univ c, h3 _ hc⟩).ne' (sum_inner_testVertex a y₀ j)
  by_cases hb : (⟨j, b⟩ : Vertex n Λ) ∈ U
  · have h4 := congrArg
      (fun z : TestSpace Λ d => inner ℝ z (testVertex a (⟨j, b⟩ : Vertex n Λ))) h0
    simp only [inner_add_left, inner_smul_testSpace, inner_zero_left] at h4
    have h5 := mul_nonpos_of_nonneg_of_nonpos ht0 (h₁ _ hb)
    by_contra! h6
    have := mul_neg_of_pos_of_neg ht h6
    linarith
  · exact (h3 _ hb).le

/-- **The dual characterization of closed strata**, Lemma 2.4 of arXiv:2611.41670, for an arbitrary
group `G` that acts on the labels. If the stratum of a set `U` of vertices is not empty and `U` is
not the set of all vertices, then the stratum is closed if and only if every nonzero fixed vector
`y` with nonpositive scalar products with the values of the test map at the vertices in `U` has
positive scalar products with the values at the vertices outside `U`. A set with a nonempty stratum
is a `G`-box (`isBox_of_stratum_nonempty`). -/
theorem isClosed_stratum_iff (hU : U ≠ Set.univ) (hne : (stratum G a U).Nonempty) :
    IsClosed (stratum G a U) ↔ ∀ y : TestSpace Λ d, (∀ g : G, testRep Λ d G g y = y) → y ≠ 0 →
      (∀ u ∈ U, inner ℝ y (testVertex a u) ≤ 0) → ∀ v ∉ U, 0 < inner ℝ y (testVertex a v) := by
  have hcont (v : Vertex n Λ) : Continuous fun y : TestSpace Λ d => inner ℝ y (testVertex a v) :=
    continuous_id.inner continuous_const
  constructor
  · intro hcl y₁ hG₁ hy₁ h₁
    obtain ⟨y₀, hy₀⟩ := hne
    obtain ⟨h01, h0G, h02, h03⟩ := mem_stratum_iff_forall.1 hy₀
    let s (t : unitInterval) : TestSpace Λ d := (1 - (t : ℝ)) • y₀ + (t : ℝ) • y₁
    have hs0 (t : unitInterval) : s t ≠ 0 := segment_ne_zero hU hy₀ hy₁ h₁ t.2.1 t.2.2
    have hs : Continuous s := by fun_prop
    have hsU (t : unitInterval) (u : Vertex n Λ) (hu : u ∈ U) :
        inner ℝ (s t) (testVertex a u) ≤ 0 := by
      rw [inner_add_left, inner_smul_testSpace, inner_smul_testSpace]
      exact add_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (by linarith [t.2.2]) (h02 u hu))
        (mul_nonpos_of_nonneg_of_nonpos t.2.1 (h₁ u hu))
    let γ (t : unitInterval) : TestSpace Λ d := ‖s t‖⁻¹ • s t
    have hγ : Continuous γ := (hs.norm.inv₀ fun t => norm_ne_zero_iff.2 (hs0 t)).smul hs
    have hγs (t : unitInterval) : γ t ∈ stratum G a U ↔
        ∀ v ∉ U, 0 < inner ℝ (s t) (testVertex a v) := by
      have hpos : 0 < ‖s t‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (hs0 t))
      rw [mem_stratum_iff_forall]
      constructor
      · rintro ⟨-, -, -, h⟩ v hv
        have := h v hv
        change 0 < inner ℝ (‖s t‖⁻¹ • s t) _ at this
        rw [inner_smul_testSpace] at this
        exact (pos_iff_pos_of_mul_pos this).1 hpos
      · intro h
        refine ⟨norm_smul_inv_norm (𝕜 := ℝ) (hs0 t), fun g => ?_, fun u hu => ?_, fun v hv => ?_⟩
        · simp only [γ, s, map_smul, map_add, h0G g, hG₁ g]
        · change inner ℝ (‖s t‖⁻¹ • s t) _ ≤ 0
          rw [inner_smul_testSpace]
          exact mul_nonpos_of_nonneg_of_nonpos hpos.le (hsU t u hu)
        · change 0 < inner ℝ (‖s t‖⁻¹ • s t) _
          rw [inner_smul_testSpace]
          exact mul_pos hpos (h v hv)
    -- the parameters with a point of the stratum form an open and closed set
    have hopen : IsOpen (γ ⁻¹' stratum G a U) := by
      have : γ ⁻¹' stratum G a U =
          ⋂ v : {v // v ∉ U}, {t | 0 < inner ℝ (s t) (testVertex a v.1)} := by
        ext t
        rw [Set.mem_preimage, hγs, Set.mem_iInter]
        exact ⟨fun h v => h v.1 v.2, fun h v hv => h ⟨v, hv⟩⟩
      rw [this]
      exact isOpen_iInter_of_finite fun v => isOpen_lt continuous_const ((hcont v.1).comp hs)
    have huniv := IsClopen.eq_univ ⟨hcl.preimage hγ, hopen⟩ ⟨0, (hγs 0).2 fun v hv => by
      have : s 0 = y₀ := by simp [s]
      rw [this]
      exact h03 v hv⟩
    have h1 : γ 1 ∈ stratum G a U := huniv.ge (Set.mem_univ 1)
    have : s 1 = y₁ := by simp [s]
    rw [hγs, this] at h1
    exact h1
  · intro h
    have : stratum G a U = {y | ‖y‖ = 1} ∩ ((⋂ g : G, {y | testRep Λ d G g y = y}) ∩
        ⋂ u : U, {y | inner ℝ y (testVertex a u.1) ≤ 0}) := by
      ext y
      rw [mem_stratum_iff_forall]
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Subtype.forall]
      refine and_congr_right fun h1 => and_congr_right fun hG =>
        ⟨fun h2 => h2.1, fun h2 => ⟨h2, h y hG ?_ h2⟩⟩
      rintro rfl
      rw [norm_zero] at h1
      exact zero_ne_one h1
    rw [this]
    exact (isClosed_eq continuous_norm continuous_const).inter
      ((isClosed_iInter fun g => isClosed_eq (testRep Λ d G g).continuous continuous_id).inter
        (isClosed_iInter fun u => isClosed_le (hcont u.1) continuous_const))

/-! ### Columns and affine functions -/

variable (d) in
/-- The linear isomorphism of `ℝ^{d+1}` with the space of the affine functions on `ℝ^d` that sends
`v` to the function `z ↦ ⟨v, (1, z)⟩`. -/
def affineFunctionEquiv :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ₗ[ℝ] ((Fin d → ℝ) →ᵃ[ℝ] ℝ) where
  toFun v := (Fintype.linearCombination ℝ fun i : Fin d => v i.succ).toAffineMap +
    AffineMap.const ℝ (Fin d → ℝ) (v 0)
  map_add' v w := AffineMap.ext fun z => by
    simp [Fintype.linearCombination_apply, mul_add, sum_add_distrib]
    ring
  map_smul' t v := AffineMap.ext fun z => by
    simp only [Fintype.linearCombination_apply, PiLp.smul_apply, smul_eq_mul, FunLike.coe_add,
      Pi.add_apply, LinearMap.coe_toAffineMap, AffineMap.const_apply, RingHom.id_apply,
      FunLike.coe_smul, Pi.smul_apply, mul_add, mul_sum]
    exact congrArg (· + _) (sum_congr rfl fun i _ => by ring)
  invFun g := WithLp.toLp 2 (Fin.cons (g 0) fun i => g.linear (Pi.single i 1))
  left_inv v := by
    ext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · simp [Fintype.linearCombination_apply, Pi.single_apply]
  right_inv g := AffineMap.ext fun z => by
    have h := congrFun g.decomp z
    have h1 (i : Fin d) : (fun j => if i = j then (1 : ℝ) else 0) = Pi.single i 1 :=
      funext fun j => by simp [Pi.single_apply, eq_comm]
    simp only [Pi.add_apply, LinearMap.pi_apply_eq_sum_univ g.linear z, h1] at h
    simp [Fintype.linearCombination_apply, h]

theorem affineFunctionEquiv_apply (v : EuclideanSpace ℝ (Fin (d + 1))) (z : Fin d → ℝ) :
    affineFunctionEquiv d v z = inner ℝ v (WithLp.toLp 2 (Fin.cons 1 z)) := by
  simp [affineFunctionEquiv, Fintype.linearCombination_apply, PiLp.inner_apply, Fin.sum_univ_succ,
    add_comm]

/-- The scalar product of `y` with the value of the test map at `⟨j, c⟩` is the value at `a(p_j)` of
the affine function given by the column `y_c`. -/
theorem inner_testVertex_eq_affineFunctionEquiv (y : TestSpace Λ d) (j : Fin (n + 1)) (c : Λ) :
    inner ℝ y (testVertex a (⟨j, c⟩ : Vertex n Λ)) =
      affineFunctionEquiv d (y.1 c) (a (Pi.single j 1)) := by
  rw [inner_testVertex, affineFunctionEquiv_apply]
  rfl

theorem sum_affineMap_apply {E κ : Type*} [AddCommGroup E] [Module ℝ E] (s : Finset κ)
    (f : κ → E →ᵃ[ℝ] ℝ) (z : E) : (∑ i ∈ s, f i) z = ∑ i ∈ s, f i z :=
  map_sum (⟨⟨fun a : E →ᵃ[ℝ] ℝ => a z, rfl⟩, fun _ _ => rfl⟩ : (E →ᵃ[ℝ] ℝ) →+ ℝ) f s

/-! ### Fixed vectors and orbits -/

/-- The set of the orbits of `G` on the labels. -/
abbrev LabelOrbits (G Λ : Type) [Group G] [MulAction G Λ] : Type :=
  MulAction.orbitRel.Quotient G Λ

variable (G) in
/-- The orbit of a label. -/
def orbitOf (c : Λ) : LabelOrbits G Λ := Quotient.mk'' c

omit [Fintype Λ] [DecidableEq Λ] in
theorem orbitOf_eq_orbitOf {c c' : Λ} : orbitOf G c = orbitOf G c' ↔ ∃ g : G, g • c' = c := by
  rw [orbitOf, orbitOf, Quotient.eq'', MulAction.orbitRel_apply]
  rfl

omit [Fintype Λ] [DecidableEq Λ] in
theorem mem_orbit_iff_orbitOf {c : Λ} {ω : LabelOrbits G Λ} : c ∈ ω.orbit ↔ orbitOf G c = ω :=
  MulAction.orbitRel.Quotient.mem_orbit

omit [Fintype Λ] [DecidableEq Λ] in
theorem orbitOf_surjective : Function.Surjective (orbitOf G : Λ → LabelOrbits G Λ) :=
  Quotient.mk''_surjective

omit [DecidableEq Λ] in
/-- A vector of the test space is fixed by `G` if and only if its columns are constant on the
orbits. -/
theorem forall_testRep_eq_iff {y : TestSpace Λ d} : (∀ g : G, testRep Λ d G g y = y) ↔
    ∀ c c', orbitOf G c = orbitOf G c' → y.1 c = y.1 c' := by
  constructor
  · intro h c c' hc
    obtain ⟨g, rfl⟩ := orbitOf_eq_orbitOf.1 hc
    have := congrArg (fun z : TestSpace Λ d => z.1 (g • c')) (h g)
    simp only [testRep_apply, inv_smul_smul] at this
    exact this.symm
  · intro h g
    refine Subtype.ext (PiLp.ext fun c => ?_)
    rw [testRep_apply]
    exact h _ _ (orbitOf_eq_orbitOf.2 ⟨g⁻¹, rfl⟩)

/-- If the stratum of a set `U` of vertices, different from the set of all vertices, is not empty
and closed, the sets `T_j` of the orbits `ω` with `{j} × ω ⊆ U` satisfy the condition `IsStrict`,
and they are given by a nonzero tuple of affine functions with sum zero. -/
theorem exists_affineMap_of_isClosed_stratum [Fintype (LabelOrbits G Λ)] (hU : U ≠ Set.univ)
    (hne : (stratum G a U).Nonempty) (hcl : IsClosed (stratum G a U))
    {T : Fin (n + 1) → Finset (LabelOrbits G Λ)}
    (hI : ∀ j c, orbitOf G c ∈ T j ↔ (⟨j, c⟩ : Vertex n Λ) ∈ U) :
    IsStrict (fun j => a (Pi.single j 1)) T ∧
      ∃ f : LabelOrbits G Λ → (Fin d → ℝ) →ᵃ[ℝ] ℝ, f ≠ 0 ∧ (∀ z, ∑ ω, f ω z = 0) ∧
        ∀ j ω, ω ∈ T j ↔ f ω (a (Pi.single j 1)) ≤ 0 := by
  classical
  -- the numbers of elements of the orbits
  let N (ω : LabelOrbits G Λ) : ℕ := #{c : Λ | orbitOf G c = ω}
  have hN (ω : LabelOrbits G Λ) : (0 : ℝ) < N ω := by
    obtain ⟨c, rfl⟩ := orbitOf_surjective ω
    exact Nat.cast_pos.2 (card_pos.2 ⟨c, by simp⟩)
  have hsumN {M : Type} [AddCommGroup M] [Module ℝ M] (F : LabelOrbits G Λ → M) :
      ∑ c, F (orbitOf G c) = ∑ ω, (N ω : ℝ) • F ω := by
    rw [← sum_fiberwise univ (orbitOf G)]
    refine sum_congr rfl fun ω _ => ?_
    rw [sum_congr rfl fun c hc => congrArg F (mem_filter.1 hc).2, sum_const,
      ← Nat.cast_smul_eq_nsmul ℝ]
  have hcrit := (isClosed_stratum_iff hU hne).1 hcl
  constructor
  · intro g hg hsum hle
    let y : TestSpace Λ d := ⟨WithLp.toLp 2 fun c =>
      (N (orbitOf G c) : ℝ)⁻¹ • (affineFunctionEquiv d).symm (g (orbitOf G c)), by
        rw [mem_testSpace]
        change ∑ c, (N (orbitOf G c) : ℝ)⁻¹ • (affineFunctionEquiv d).symm (g (orbitOf G c)) = 0
        rw [hsumN fun ω => (N ω : ℝ)⁻¹ • (affineFunctionEquiv d).symm (g ω),
          sum_congr rfl fun ω _ => smul_inv_smul₀ (hN ω).ne' _, ← map_sum,
          LinearEquiv.map_eq_zero_iff]
        exact AffineMap.ext fun z => (sum_affineMap_apply _ _ z).trans (hsum z)⟩
    have hy (c : Λ) :
        y.1 c = (N (orbitOf G c) : ℝ)⁻¹ • (affineFunctionEquiv d).symm (g (orbitOf G c)) := rfl
    have hin (j : Fin (n + 1)) (c : Λ) : inner ℝ y (testVertex a (⟨j, c⟩ : Vertex n Λ)) =
        (N (orbitOf G c) : ℝ)⁻¹ * g (orbitOf G c) (a (Pi.single j 1)) := by
      rw [inner_testVertex_eq_affineFunctionEquiv, hy, map_smul, LinearEquiv.apply_symm_apply]
      rfl
    have hy0 : y ≠ 0 := by
      intro h0
      refine hg (funext fun ω => ?_)
      obtain ⟨c, rfl⟩ := orbitOf_surjective ω
      have h1 : y.1 c = 0 := by rw [h0]; rfl
      rw [hy, smul_eq_zero_iff_right (inv_ne_zero (hN _).ne'), LinearEquiv.map_eq_zero_iff] at h1
      exact h1
    have h1 := hcrit y (forall_testRep_eq_iff.2 fun c c' h => by rw [hy, hy, h]) hy0 (by
      rintro ⟨j, c⟩ hc
      rw [hin]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (hN _).le) (hle j _ ((hI j c).2 hc)))
    intro j ω hω
    obtain ⟨c, rfl⟩ := orbitOf_surjective ω
    have h2 := h1 ⟨j, c⟩ fun h => hω ((hI j c).2 h)
    rw [hin] at h2
    exact (pos_iff_pos_of_mul_pos h2).1 (inv_pos.2 (hN _))
  · obtain ⟨y, hy1, hyG, hyU⟩ := hne
    choose s hs using orbitOf_surjective (G := G) (Λ := Λ)
    have hyc (c : Λ) : y.1 c = y.1 (s (orbitOf G c)) := forall_testRep_eq_iff.1 hyG _ _ (hs _).symm
    refine ⟨fun ω => (N ω : ℝ) • affineFunctionEquiv d (y.1 (s ω)), fun h0 => ?_, fun z => ?_,
      fun j ω => ?_⟩
    · have : y = 0 := Subtype.ext (PiLp.ext fun c => by
        have h1 := congrFun h0 (orbitOf G c)
        rw [Pi.zero_apply, smul_eq_zero_iff_right (hN _).ne', LinearEquiv.map_eq_zero_iff,
          ← hyc] at h1
        exact h1)
      rw [this, norm_zero] at hy1
      exact zero_ne_one hy1
    · rw [← sum_affineMap_apply, ← hsumN fun ω => affineFunctionEquiv d (y.1 (s ω)),
        ← map_sum, ← sum_congr rfl fun c _ => hyc c, mem_testSpace.1 y.2, map_zero]
      rfl
    · obtain ⟨c, rfl⟩ := orbitOf_surjective ω
      rw [hI, ← hyU]
      change inner ℝ y (testVertex a (⟨j, c⟩ : Vertex n Λ)) ≤ 0 ↔ (N (orbitOf G c) : ℝ) *
        affineFunctionEquiv d (y.1 (s (orbitOf G c))) (a (Pi.single j 1)) ≤ 0
      rw [inner_testVertex_eq_affineFunctionEquiv, ← hyc]
      exact ⟨mul_nonpos_of_nonneg_of_nonpos (hN _).le,
        fun h => not_lt.1 fun h' => (mul_pos (hN _) h').not_ge h⟩

/-! ### The number of orbits -/

/-- If the stratum of `U` is not empty, an orbit is contained in `U ∩ Q_j` if one of its elements
is. -/
theorem forall_mem_orbit_iff (hne : (stratum G a U).Nonempty) (j : Fin (n + 1)) (c : Λ) :
    (∀ c' ∈ (orbitOf G c).orbit, (⟨j, c'⟩ : Vertex n Λ) ∈ U) ↔ (⟨j, c⟩ : Vertex n Λ) ∈ U := by
  refine ⟨fun h => h c (mem_orbit_iff_orbitOf.2 rfl), fun h c' hc' => ?_⟩
  obtain ⟨g, rfl⟩ := orbitOf_eq_orbitOf.1 (mem_orbit_iff_orbitOf.1 hc')
  exact (isBox_of_stratum_nonempty hne j).2 g c h

/-- **Closed strata have many orbits in every column**, for an arbitrary group `G` that acts on the
labels. Let `d ≥ 1` and let the points `a(p_0), …, a(p_n)` affinely span `ℝ^d`. If the stratum of
`U` is not empty and closed, every set `U ∩ Q_j` contains at least `k - d` orbits, where `k` is the
number of the orbits of `G`. -/
theorem card_labelOrbits_sub_le_ncard (hd : 1 ≤ d)
    (ha : affineSpan ℝ (Set.range fun j : Fin (n + 1) => a (Pi.single j 1)) = ⊤)
    (hne : (stratum G a U).Nonempty) (hcl : IsClosed (stratum G a U)) (j : Fin (n + 1)) :
    Nat.card (LabelOrbits G Λ) - d ≤
      {ω : LabelOrbits G Λ | ∀ c ∈ ω.orbit, (⟨j, c⟩ : Vertex n Λ) ∈ U}.ncard := by
  classical
  have : Finite (LabelOrbits G Λ) := Finite.of_surjective _ orbitOf_surjective
  have := Fintype.ofFinite (LabelOrbits G Λ)
  let T (j : Fin (n + 1)) : Finset (LabelOrbits G Λ) :=
    {ω | ∀ c ∈ ω.orbit, (⟨j, c⟩ : Vertex n Λ) ∈ U}
  have hI (j : Fin (n + 1)) (c : Λ) : orbitOf G c ∈ T j ↔ (⟨j, c⟩ : Vertex n Λ) ∈ U := by
    rw [mem_filter, and_iff_right (mem_univ _), forall_mem_orbit_iff hne]
  have hcard : {ω : LabelOrbits G Λ | ∀ c ∈ ω.orbit, (⟨j, c⟩ : Vertex n Λ) ∈ U}.ncard = #(T j) := by
    rw [← Set.ncard_coe_finset]
    exact congrArg Set.ncard (by simp [T])
  rw [hcard, Nat.card_eq_fintype_card]
  by_cases hU : U = Set.univ
  · have : T j = univ := eq_univ_iff_forall.2 fun ω => by
      obtain ⟨c, rfl⟩ := orbitOf_surjective ω
      rw [hI, hU]
      trivial
    rw [this, card_univ]
    omega
  · obtain ⟨h, f, hf, hsum, hfI⟩ := exists_affineMap_of_isClosed_stratum hU hne hcl hI
    have := h.card_sub_finrank_le_card (by rwa [finrank_fin_fun]) ha hf hsum hfI j
    rwa [finrank_fin_fun] at this

/-- **Closed strata have many labels in every column.** Let `d ≥ 1`, let the points
`a(p_0), …, a(p_n)` affinely span `ℝ^d`, and let the group `G` act on `r` labels such that all
orbits have `q` elements. If the stratum of `U` is not empty and closed, every set `U ∩ Q_j` has at
least `r - d q` elements. -/
theorem card_sub_mul_le_ncard_of_isClosed_stratum (hd : 1 ≤ d)
    (ha : affineSpan ℝ (Set.range fun j : Fin (n + 1) => a (Pi.single j 1)) = ⊤) {q : ℕ}
    (hq : ∀ c : Λ, Nat.card (MulAction.orbit G c) = q)
    (hne : (stratum G a U).Nonempty) (hcl : IsClosed (stratum G a U)) (j : Fin (n + 1)) :
    Fintype.card Λ - d * q ≤ {c : Λ | (⟨j, c⟩ : Vertex n Λ) ∈ U}.ncard := by
  classical
  have : Finite (LabelOrbits G Λ) := Finite.of_surjective _ orbitOf_surjective
  have := Fintype.ofFinite (LabelOrbits G Λ)
  have hfib (ω : LabelOrbits G Λ) : #{c : Λ | orbitOf G c = ω} = q := by
    obtain ⟨c, rfl⟩ := orbitOf_surjective ω
    rw [← hq c, Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
    congr 1
    ext c'
    rw [mem_coe, mem_filter, and_iff_right (mem_univ _), orbitOf_eq_orbitOf]
    rfl
  have hk : Fintype.card Λ = Nat.card (LabelOrbits G Λ) * q := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := orbitOf G) (t := univ)
      fun _ _ => mem_univ _, sum_congr rfl fun ω _ => hfib ω, sum_const, card_univ, smul_eq_mul,
      Nat.card_eq_fintype_card]
  have h1 := card_labelOrbits_sub_le_ncard hd ha hne hcl j
  rw [← Set.coe_toFinset {ω : LabelOrbits G Λ | _}, Set.ncard_coe_finset] at h1
  rw [hk, ← Nat.sub_mul]
  refine (Nat.mul_le_mul_right q h1).trans ?_
  rw [← smul_eq_mul, ← sum_const, ← sum_congr rfl fun ω _ => hfib ω,
    ← card_biUnion fun ω _ ω' _ h => disjoint_left.2 fun c hc hc' =>
      h ((mem_filter.1 hc).2.symm.trans (mem_filter.1 hc').2), ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun c hc => ?_) (Set.toFinite _)
  obtain ⟨ω, hω, hc⟩ := mem_biUnion.1 (mem_coe.1 hc)
  exact Set.mem_toFinset.1 hω c (mem_orbit_iff_orbitOf.2 (mem_filter.1 hc).2)

/-- Let `d ≥ 1`, let the points `a(p_0), …, a(p_n)` affinely span `ℝ^d`, and let the group `G` act
on `q k` labels such that all orbits have `q` elements. If the stratum of `U` is not empty and
closed, every set `U ∩ Q_j` has at least `q (k - d)` elements. -/
theorem mul_sub_le_ncard_of_isClosed_stratum (hd : 1 ≤ d)
    (ha : affineSpan ℝ (Set.range fun j : Fin (n + 1) => a (Pi.single j 1)) = ⊤) {q k : ℕ}
    (hq : ∀ c : Λ, Nat.card (MulAction.orbit G c) = q) (hk : Fintype.card Λ = q * k)
    (hne : (stratum G a U).Nonempty) (hcl : IsClosed (stratum G a U)) (j : Fin (n + 1)) :
    q * (k - d) ≤ {c : Λ | (⟨j, c⟩ : Vertex n Λ) ∈ U}.ncard := by
  have h := card_sub_mul_le_ncard_of_isClosed_stratum hd ha hq hne hcl j
  rwa [hk, mul_comm d, ← Nat.mul_sub] at h

/-- **Closed strata have many orbits in every column**, Theorem 2.6 of arXiv:2611.41670. Let
`d ≥ 1`, let `q = p^α` divide `r` and `k = r / q`, let `e` be a bijection of the labels with
`𝔽_p^α × [k]`, and let `G = 𝔽_p^α` act on the labels by translation of the first coordinate. The
orbits of `G` are the `k` sets `𝔽_p^α × {ι}`. Let `a : Δ_n → ℝ^d` be an affine map such that the
points `a(p_0), …, a(p_n)` affinely span `ℝ^d`. If the stratum of `U` is not empty and closed, then
every set `U ∩ Q_j` is the union of the orbits with `ι ∈ T` for a set `T` of at least `k - d`
elements. -/
theorem exists_card_le_forall_mem_iff_of_isClosed_stratum {r p α : ℕ} (hd : 1 ≤ d)
    (e : Fin r ≃ (Fin α → ZMod p) × Fin (r / p ^ α))
    [MulAction (Multiplicative (Fin α → ZMod p)) (Fin r)]
    (he : ∀ (g : Multiplicative (Fin α → ZMod p)) (c : Fin r),
      e (g • c) = (g.toAdd + (e c).1, (e c).2))
    (a : (Fin (n + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ))
    (ha : affineSpan ℝ (Set.range fun j : Fin (n + 1) => a (Pi.single j 1)) = ⊤)
    {U : Set (Vertex n (Fin r))}
    (hne : (stratum (Multiplicative (Fin α → ZMod p)) a U).Nonempty)
    (hcl : IsClosed (stratum (Multiplicative (Fin α → ZMod p)) a U)) (j : Fin (n + 1)) :
    ∃ T : Finset (Fin (r / p ^ α)), r / p ^ α - d ≤ #T ∧
      ∀ c, (⟨j, c⟩ : Vertex n (Fin r)) ∈ U ↔ (e c).2 ∈ T := by
  classical
  let G := Multiplicative (Fin α → ZMod p)
  have horb (c c' : Fin r) : orbitOf G c = orbitOf G c' ↔ (e c).2 = (e c').2 := by
    rw [orbitOf_eq_orbitOf]
    constructor
    · rintro ⟨g, rfl⟩
      rw [he]
    · intro h
      refine ⟨Multiplicative.ofAdd ((e c).1 - (e c').1), e.injective ?_⟩
      rw [he, toAdd_ofAdd, sub_add_cancel, ← h]
  let φ : LabelOrbits G (Fin r) → Fin (r / p ^ α) := fun ω =>
    (e (Function.surjInv orbitOf_surjective ω)).2
  have hφ (c : Fin r) : φ (orbitOf G c) = (e c).2 :=
    (horb _ _).1 (Function.surjInv_eq orbitOf_surjective _)
  have hbij : Function.Bijective φ := by
    constructor
    · intro ω ω' h
      obtain ⟨c, rfl⟩ := orbitOf_surjective ω
      obtain ⟨c', rfl⟩ := orbitOf_surjective ω'
      rw [hφ, hφ] at h
      exact (horb c c').2 h
    · intro ι
      exact ⟨orbitOf G (e.symm (0, ι)), by rw [hφ, Equiv.apply_symm_apply]⟩
  let W : Set (LabelOrbits G (Fin r)) := {ω | ∀ c ∈ ω.orbit, (⟨j, c⟩ : Vertex n (Fin r)) ∈ U}
  refine ⟨(φ '' W).toFinset, ?_, fun c => ?_⟩
  · have h1 := card_labelOrbits_sub_le_ncard hd ha hne hcl j
    rw [Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_fin] at h1
    rwa [← Set.ncard_eq_toFinset_card', Set.ncard_image_of_injective _ hbij.1]
  · rw [Set.mem_toFinset, ← hφ, hbij.1.mem_set_image]
    exact (forall_mem_orbit_iff hne j c).symm

end TopComb.TverbergGraphs
