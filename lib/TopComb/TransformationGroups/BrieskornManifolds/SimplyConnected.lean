module

public import TopComb.TransformationGroups.BrieskornManifolds.CoordinateInvolution
public import TopComb.TransformationGroups.KnotSpaceDisk
public import TopComb.TransformationGroups.KnotSpaceSimplyConnected

/-!
# Simply connected Brieskorn manifolds

Bredon, *Introduction to Compact Transformation Groups*, Sections V.9–V.11 (pp. 279–287). Let `W` be
the Brieskorn manifold with the exponents `(p, q, 2, …, 2)`, with `m ≥ 2` entries `2`, and let `p`
be prime to `q` and to `2`. The group `O(m)` acts on the last coordinates, and `W` is the space
`W(S)` of the family of Gram matrices `S(y) = (1 - |y₀|² - |y₁|², -(y₀^p + y₁^q))` over
`Y = {y ∈ ℂ² | |y₀^p + y₁^q| ≤ 1 - |y₀|² - |y₁|²}`. The space `Y` is contractible, and the set of
the singular matrices is connected, as the image of the Brieskorn manifold with the exponents
`(p, q, 2)`. So `W` is simply connected, by the argument of Theorem V.11.1 of Bredon.

* `TopComb.Brieskorn.reindex`: Brieskorn manifolds with permuted coordinates;
* `TopComb.Brieskorn.simplyConnectedSpace_cons`: the exponents `(p, q, 2, …, 2)`;
* `TopComb.Brieskorn.simplyConnectedSpace`: all orders of the exponents.
-/

@[expose] public section

noncomputable section

open Set Function Module Filter Topology Metric

namespace TopComb

namespace Brieskorn

/-! ### Permutation of the coordinates -/

section Reindex

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **Permutation of the coordinates** of a Brieskorn manifold. -/
def reindex (e : ι ≃ κ) (a : κ → ℕ) : Brieskorn a ≃ₜ Brieskorn (a ∘ e) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.symm).toHomeomorph.subtype fun z => by
    have h : ∀ i, LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.symm z i = z (e i) := fun i => rfl
    refine and_congr (iff_of_eq (congrArg (· = (1 : ℝ)) ?_)) (iff_of_eq (congrArg (· = (0 : ℂ)) ?_))
    · exact ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.symm).norm_map z).symm
    · exact (e.sum_comp fun k => z k ^ a k).symm

theorem reindex_apply (e : ι ≃ κ) (a : κ → ℕ) (z : Brieskorn a) (i : ι) :
    (reindex e a z).1 i = z.1 (e i) :=
  rfl

end Reindex

/-! ### The exponents `(p, q, 2, …, 2)` -/

variable {p q m : ℕ}

variable (p q m) in
/-- The exponents `(p, q, 2, …, 2)` with `m` entries `2`. -/
abbrev consTwo : Fin (m + 2) → ℕ := Fin.cons p (Fin.cons q fun _ => 2)

theorem sum_consTwo (z : EuclideanSpace ℂ (Fin (m + 2))) :
    ∑ i, z i ^ consTwo p q m i = z 0 ^ p + z 1 ^ q + ∑ j : Fin m, z j.succ.succ ^ 2 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc]
  rfl

theorem norm_sq_fin (z : EuclideanSpace ℂ (Fin (m + 2))) :
    ‖z‖ ^ 2 = ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 + ∑ j : Fin m, ‖z j.succ.succ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc]
  rfl

theorem mem_consTwo_iff {z : EuclideanSpace ℂ (Fin (m + 2))} :
    z ∈ brieskornSet (consTwo p q m) ↔
      ∑ j : Fin m, ‖z j.succ.succ‖ ^ 2 = 1 - ‖z 0‖ ^ 2 - ‖z 1‖ ^ 2 ∧
        ∑ j : Fin m, z j.succ.succ ^ 2 = -(z 0 ^ p + z 1 ^ q) := by
  change ‖z‖ = 1 ∧ ∑ i, z i ^ consTwo p q m i = 0 ↔ _
  rw [sum_consTwo, ← pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero, norm_sq_fin]
  refine and_congr ⟨fun h => by linarith, fun h => by linarith⟩
    ⟨eq_neg_of_add_eq_zero_right, fun h => by rw [h, add_neg_cancel]⟩

variable (p q) in
/-- The base `Y = {y ∈ ℂ² | |y₀^p + y₁^q| ≤ 1 - |y₀|² - |y₁|²}`. -/
def gramBase : Set (ℂ × ℂ) := {y | ‖y.1 ^ p + y.2 ^ q‖ ≤ 1 - ‖y.1‖ ^ 2 - ‖y.2‖ ^ 2}

variable (p q) in
/-- The family of Gram matrices `(1 - |y₀|² - |y₁|², -(y₀^p + y₁^q))` over `Y`. -/
def baseFamily : C(gramBase p q, gramCone) where
  toFun y := ⟨(1 - ‖y.1.1‖ ^ 2 - ‖y.1.2‖ ^ 2, -(y.1.1 ^ p + y.1.2 ^ q)), by
    change ‖-(y.1.1 ^ p + y.1.2 ^ q)‖ ≤ 1 - ‖y.1.1‖ ^ 2 - ‖y.1.2‖ ^ 2
    rw [norm_neg]
    exact y.2⟩
  continuous_toFun := by fun_prop

/-- **`Y` is contractible**, by the weighted scaling `(t^q y₀, t^p y₁)`. -/
theorem contractibleSpace_gramBase (hp : 0 < p) (hq : 0 < q) :
    ContractibleSpace (gramBase p q) := by
  have hmem : ∀ (t : unitInterval) (y : gramBase p q),
      (((t : ℝ) : ℂ) ^ q * y.1.1, ((t : ℝ) : ℂ) ^ p * y.1.2) ∈ gramBase p q := fun t y => by
    have h0 := t.2.1
    have h1 := t.2.2
    have hy : ‖y.1.1 ^ p + y.1.2 ^ q‖ ≤ 1 - ‖y.1.1‖ ^ 2 - ‖y.1.2‖ ^ 2 := y.2
    have hn : ∀ (k : ℕ) (w : ℂ), ‖((t : ℝ) : ℂ) ^ k * w‖ ≤ ‖w‖ := fun k w => by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg h0]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ h0 h1)
    have e : (((t : ℝ) : ℂ) ^ q * y.1.1) ^ p + (((t : ℝ) : ℂ) ^ p * y.1.2) ^ q =
        ((t : ℝ) : ℂ) ^ (q * p) * (y.1.1 ^ p + y.1.2 ^ q) := by ring
    change ‖(((t : ℝ) : ℂ) ^ q * y.1.1) ^ p + (((t : ℝ) : ℂ) ^ p * y.1.2) ^ q‖ ≤
      1 - ‖((t : ℝ) : ℂ) ^ q * y.1.1‖ ^ 2 - ‖((t : ℝ) : ℂ) ^ p * y.1.2‖ ^ 2
    rw [e]
    have h2 := hn (q * p) (y.1.1 ^ p + y.1.2 ^ q)
    have h3 := pow_le_pow_left₀ (norm_nonneg _) (hn q y.1.1) 2
    have h4 := pow_le_pow_left₀ (norm_nonneg _) (hn p y.1.2) 2
    linarith
  have h0 : ((0 : ℂ), (0 : ℂ)) ∈ gramBase p q := by
    change ‖(0 : ℂ) ^ p + 0 ^ q‖ ≤ 1 - ‖(0 : ℂ)‖ ^ 2 - ‖(0 : ℂ)‖ ^ 2
    simp [hp.ne', hq.ne']
  refine (contractible_iff_id_nullhomotopic _).2 ⟨⟨_, h0⟩, ?_⟩
  refine ContinuousMap.Homotopic.symm ⟨⟨⟨fun x => ⟨_, hmem x.1 x.2⟩, by fun_prop⟩, fun y => ?_,
    fun y => ?_⟩⟩
  · refine Subtype.ext (Prod.ext ?_ ?_)
    · change (((0 : unitInterval) : ℝ) : ℂ) ^ q * y.1.1 = 0
      simp [hq.ne']
    · change (((0 : unitInterval) : ℝ) : ℂ) ^ p * y.1.2 = 0
      simp [hp.ne']
  · refine Subtype.ext (Prod.ext ?_ ?_)
    · change (((1 : unitInterval) : ℝ) : ℂ) ^ q * y.1.1 = y.1.1
      simp
    · change (((1 : unitInterval) : ℝ) : ℂ) ^ p * y.1.2 = y.1.2
      simp

/-- **The singular matrices** of the family lie over the image of the Brieskorn manifold with the
exponents `(p, q, 2)`, by `(z₀, z₁, z₂) ↦ (z₀, z₁)`. -/
theorem isPreconnected_singular (hp : 0 < p) (hq : 0 < q) (hpq : p.Coprime q) (hp2 : p.Coprime 2) :
    IsPreconnected {y : gramBase p q | ‖(baseFamily p q y).1.2‖ = (baseFamily p q y).1.1} := by
  have hc : ConnectedSpace (Brieskorn (consTwo p q 1)) := by
    refine connectedSpace_of_coprime (k := 0) ?_ ?_ (by simp)
    · intro i
      refine Fin.cases hp (fun i => Fin.cases hq (fun _ => two_pos) i) i
    · intro j hj
      induction j using Fin.cases with
      | zero => exact absurd rfl hj
      | succ j => induction j using Fin.cases with
        | zero => exact hpq
        | succ j => exact hp2
  have hz : ∀ z : Brieskorn (consTwo p q 1), ‖z.1 0 ^ p + z.1 1 ^ q‖ =
      1 - ‖z.1 0‖ ^ 2 - ‖z.1 1‖ ^ 2 := fun z => by
    obtain ⟨h1, h2⟩ := mem_consTwo_iff.1 z.2
    rw [Fin.sum_univ_one] at h1 h2
    rw [← h1, ← norm_neg, ← h2, norm_pow]
  let f : Brieskorn (consTwo p q 1) → gramBase p q := fun z => ⟨(z.1 0, z.1 1), (hz z).le⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  convert isPreconnected_range hf using 1
  ext y
  constructor
  · intro hy
    have hy' : ‖y.1.1 ^ p + y.1.2 ^ q‖ = 1 - ‖y.1.1‖ ^ 2 - ‖y.1.2‖ ^ 2 :=
      (norm_neg _).symm.trans hy
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (-(y.1.1 ^ p + y.1.2 ^ q)) two_pos
    refine ⟨⟨WithLp.toLp 2 (Fin.cons y.1.1 (Fin.cons y.1.2 fun _ => w)), ?_⟩, rfl⟩
    refine mem_consTwo_iff.2 ⟨?_, ?_⟩
    · rw [Fin.sum_univ_one]
      change ‖w‖ ^ 2 = 1 - ‖y.1.1‖ ^ 2 - ‖y.1.2‖ ^ 2
      rw [← hy', ← norm_pow, hw, norm_neg]
    · rw [Fin.sum_univ_one]
      exact hw
  · rintro ⟨z, rfl⟩
    exact (norm_neg _).trans (hz z)

/-- The last coordinates of a point of `ℂ^{m+2}`. -/
def lastCoords (z : EuclideanSpace ℂ (Fin (m + 2))) : EuclideanSpace ℂ (Fin m) :=
  WithLp.toLp 2 fun j => z j.succ.succ

theorem pairGram_lastCoords (z : Brieskorn (consTwo p q m)) :
    pairGram (reImPair (lastCoords z.1)) =
      (1 - ‖z.1 0‖ ^ 2 - ‖z.1 1‖ ^ 2, -(z.1 0 ^ p + z.1 1 ^ q)) := by
  obtain ⟨h1, h2⟩ := mem_consTwo_iff.1 z.2
  rw [pairGram_reImPair, ← h1, ← h2]
  rfl

/-- **The Brieskorn manifold with the exponents `(p, q, 2, …, 2)` as a space of Gram matrices.** -/
def gramHomeomorphCons (hm : 2 ≤ m) :
    Brieskorn (consTwo p q m) ≃ₜ GramSpace hm (baseFamily p q) := by
  have hb : ∀ z : Brieskorn (consTwo p q m), (z.1 0, z.1 1) ∈ gramBase p q := fun z => by
    have h := pairGram_mem (reImPair (lastCoords z.1))
    rw [pairGram_lastCoords] at h
    have h' : ‖-(z.1 0 ^ p + z.1 1 ^ q)‖ ≤ 1 - ‖z.1 0‖ ^ 2 - ‖z.1 1‖ ^ 2 := h
    rwa [norm_neg] at h'
  let f : Brieskorn (consTwo p q m) → GramSpace hm (baseFamily p q) := fun z =>
    GramSpace.mk ⟨_, hb z⟩ (reImPair (lastCoords z.1)) (pairGram_lastCoords z)
  have hl : Continuous (lastCoords (m := m)) := by
    unfold lastCoords
    fun_prop
  have hf : Continuous f := by
    refine GramSpace.continuous_mk (Continuous.subtype_mk (by fun_prop) _)
      ((continuous_reVec.prodMk continuous_imVec).comp (hl.comp continuous_subtype_val)) _
  have hbij : Bijective f := by
    refine ⟨fun z z' h => ?_, fun P => ?_⟩
    · have h1 : (z.1 0, z.1 1) = (z'.1 0, z'.1 1) :=
        congrArg (fun P => (Pullback.fst _ P).1) h
      have h2 : reImPair (lastCoords z.1) = reImPair (lastCoords z'.1) :=
        congrArg (Pullback.snd _) h
      ext i
      induction i using Fin.cases with
      | zero => exact congrArg Prod.fst h1
      | succ i => induction i using Fin.cases with
        | zero => exact congrArg Prod.snd h1
        | succ j =>
          refine Complex.ext ?_ ?_
          · exact congrArg (fun M : FramePair m => M.1 j) h2
          · exact congrArg (fun M : FramePair m => M.2 j) h2
    · let y := Pullback.fst _ P
      let M : FramePair m := Pullback.snd _ P
      let w : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 fun j => ⟨M.1 j, M.2 j⟩
      have hw : reImPair w = M := rfl
      have hM : pairGram (reImPair w) = (baseFamily p q y).1 := GramSpace.pairGram_snd P
      rw [pairGram_reImPair] at hM
      let z : EuclideanSpace ℂ (Fin (m + 2)) :=
        WithLp.toLp 2 (Fin.cons y.1.1 (Fin.cons y.1.2 fun j => w j))
      exact ⟨⟨z, mem_consTwo_iff.2 ⟨congrArg Prod.fst hM, congrArg Prod.snd hM⟩⟩,
        Pullback.ext rfl hw⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij) hf

/-- **The Brieskorn manifold with the exponents `(p, q, 2, …, 2)` is simply connected**, for at
least two exponents `2` and `p` prime to `q` and to `2`. -/
theorem simplyConnectedSpace_cons (hm : 2 ≤ m) (hp : 0 < p) (hq : 0 < q) (hpq : p.Coprime q)
    (hp2 : p.Coprime 2) : SimplyConnectedSpace (Brieskorn (consTwo p q m)) := by
  have ha : ∀ i, 0 < consTwo p q m i := fun i =>
    Fin.cases hp (fun i => Fin.cases hq (fun _ => two_pos) i) i
  have : ∀ i, NeZero (consTwo p q m i) := fun i => ⟨(ha i).ne'⟩
  have : Fact (2 * Fintype.card (Fin (m + 2)) = (2 * m + 1) + 3) := ⟨by
    rw [Fintype.card_fin]
    ring⟩
  have := contractibleSpace_gramBase hp hq
  let e : Brieskorn (consTwo p q m) ≃ₜ GramSpace hm (baseFamily p q) := gramHomeomorphCons hm
  -- A point of the torus knot `y₀^p + y₁^q = 0`, `|y| = 1`.
  obtain ⟨y, hy⟩ : ∃ y : gramBase p q, (baseFamily p q y).1.1 = 0 := by
    have hc : ConnectedSpace (Brieskorn (consTwo p q 0)) := by
      refine connectedSpace_of_coprime (k := 0) ?_ ?_ (by simp)
      · exact fun i => Fin.cases hp (fun i => Fin.cases hq (fun _ => two_pos) i) i
      · intro j hj
        induction j using Fin.cases with
        | zero => exact absurd rfl hj
        | succ j => induction j using Fin.cases with
          | zero => exact hpq
          | succ j => exact hp2
    obtain ⟨z⟩ := hc.toNonempty
    obtain ⟨h1, h2⟩ := mem_consTwo_iff.1 z.2
    rw [Fin.sum_univ_zero] at h1 h2
    refine ⟨⟨(z.1 0, z.1 1), ?_⟩, h1.symm⟩
    change ‖z.1 0 ^ p + z.1 1 ^ q‖ ≤ 1 - ‖z.1 0‖ ^ 2 - ‖z.1 1‖ ^ 2
    rw [← h1, ← norm_neg, ← h2, norm_zero]
  have hN : ∀ P : GramSpace hm (baseFamily p q), ∃ l, IsLocallyEuclideanAt P l := fun P => by
    have h := isLocallyEuclideanAt_of_chartedSpace (E := Euc (2 * m + 1)) (e.symm P)
    have h' := h.map e.isOpenEmbedding
    rw [e.apply_symm_apply] at h'
    exact ⟨_, h'⟩
  have := GramSpace.simplyConnectedSpace hm (baseFamily p q) hy
    (isPreconnected_singular hp hq hpq hp2) hN
  exact e.toHomotopyEquiv.simplyConnectedSpace

/-- **Simply connected Brieskorn manifolds**: let `W_a` have at least four coordinates, let
`a_j = 2` for `j ≠ u, v`, and let `a_u` be prime to all other exponents. Then `W_a` is simply
connected. -/
theorem simplyConnectedSpace {ι : Type} [Fintype ι] [DecidableEq ι] {a : ι → ℕ} {u v : ι}
    (huv : u ≠ v) (ha : ∀ i, 0 < a i) (h2 : ∀ j, j ≠ u → j ≠ v → a j = 2)
    (hu : ∀ j, j ≠ u → (a u).Coprime (a j)) (hι : 4 ≤ Fintype.card ι) :
    SimplyConnectedSpace (Brieskorn a) := by
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι = m + 2 := ⟨Fintype.card ι - 2, by omega⟩
  let e₀ : ι ≃ Fin (m + 2) := Fintype.equivFinOfCardEq hm
  let e₁ : ι ≃ Fin (m + 2) := e₀.trans (Equiv.swap (e₀ u) 0)
  have h₁ : e₁ u = 0 := Equiv.swap_apply_left _ _
  let e : ι ≃ Fin (m + 2) := e₁.trans (Equiv.swap (e₁ v) 1)
  have hv0 : e₁ v ≠ 0 := fun h => huv (e₁.injective (h₁.trans h.symm))
  have hu' : e.symm 0 = u := by
    rw [Equiv.symm_apply_eq]
    change 0 = Equiv.swap (e₁ v) 1 (e₁ u)
    rw [h₁, Equiv.swap_apply_of_ne_of_ne hv0.symm (by simp)]
  have hv' : e.symm 1 = v := by
    rw [Equiv.symm_apply_eq]
    exact (Equiv.swap_apply_left _ _).symm
  have hae : a ∘ e.symm = consTwo (a u) (a v) m := by
    funext i
    induction i using Fin.cases with
    | zero => exact congrArg a hu'
    | succ i => induction i using Fin.cases with
      | zero => exact congrArg a hv'
      | succ j =>
        refine h2 _ (fun h => ?_) fun h => ?_
        · rw [← hu', e.symm.injective.eq_iff] at h
          exact absurd h (Fin.succ_ne_zero _)
        · rw [← hv', e.symm.injective.eq_iff] at h
          exact absurd h (fun h => Fin.succ_ne_zero _ (Fin.succ_injective _ h))
  have h4 : ∃ j, j ≠ u ∧ j ≠ v := by
    by_contra! h
    have : (Finset.univ : Finset ι) ⊆ {u, v} := fun j _ => by
      by_cases hj : j = u
      · simp [hj]
      · simp [h j hj]
    have := (Finset.card_le_card this).trans Finset.card_le_two
    rw [Finset.card_univ] at this
    omega
  obtain ⟨j, hju, hjv⟩ := h4
  have := simplyConnectedSpace_cons (m := m) (by omega) (ha u) (ha v) (hu v huv.symm)
    (h2 j hju hjv ▸ hu j hju)
  rw [← hae] at this
  exact (reindex e.symm a).toHomotopyEquiv.simplyConnectedSpace

end Brieskorn

end TopComb
