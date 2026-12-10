module

public import AdmissiblePrescribable.Statement
public import AdmissiblePrescribable.Basic.Action
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Order.Lattice

@[expose] public section

/-!
# Lemma 3.1 of [AKS]: extension over free complexes

Let a group `G` act on a finite set `U`, and let `K` be a `G`-invariant abstract simplicial complex
on `U` on whose faces `G` acts freely. Let `X` be a compact metric `G`-space with an equivariant
self-map `g` that is (non-equivariantly) null-homotopic. Then there is an equivariant map
`Realization K → X`.

The map is built on the skeleta `K_{≤n} = {c ∈ K | #c ≤ n}` by induction on `n`. Given `f` on
`|K_{≤n}|`, the new map is `g ∘ f` on `|K_{≤n}|`, and on a face `c` with `#c = n + 1` it is
`σ_c • H(1 - t, σ_c⁻¹ • f(q))`, where `H` is the null-homotopy of `g`, `σ_c` moves a fixed
representative of the orbit of `c` to `c`, and `(t, q)` are cone coordinates on `c`:
`p = (1 - t) b_c + t q` with `b_c` the barycenter and `q` on the boundary of `c`.

* `exists_equivariant_of_nullhomotopic`: the lemma.
-/

noncomputable section

open Finset Metric Set Topology Filter

namespace AdmissiblePrescribable.AKS

variable {G : Type*} [Group G] {U : Type*} [MulAction G U]

/-- The action on `ℝ^U`: `(π • p) u = p (π⁻¹ • u)`. -/
def pAct (π : G) (p : U → ℝ) : U → ℝ := fun u => p (π⁻¹ • u)

/-- The action on faces. -/
def fAct (π : G) (c : Finset U) : Finset U := c.map ⟨(π • ·), MulAction.injective π⟩

theorem mem_fAct {π : G} {c : Finset U} {u : U} : u ∈ fAct π c ↔ π⁻¹ • u ∈ c := by
  simp only [fAct, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨v, hv, rfl⟩; simpa using hv
  · intro h; exact ⟨π⁻¹ • u, h, by simp⟩

@[simp] theorem card_fAct (π : G) (c : Finset U) : (fAct π c).card = c.card := card_map _

theorem fAct_mul (π τ : G) (c : Finset U) : fAct (π * τ) c = fAct π (fAct τ c) := by
  ext u; simp [mem_fAct, mul_inv_rev, mul_smul]

@[simp] theorem fAct_one (c : Finset U) : fAct (1 : G) c = c := by
  ext u; simp [mem_fAct]

theorem fAct_inv_fAct (π : G) (c : Finset U) : fAct π⁻¹ (fAct π c) = c := by
  rw [← fAct_mul, inv_mul_cancel, fAct_one]

theorem supp_pAct [Fintype U] (π : G) (p : U → ℝ) : supp (pAct π p) = fAct π (supp p) := by
  ext u; simp [mem_supp, mem_fAct, pAct]

theorem pAct_mul (π τ : G) (p : U → ℝ) : pAct (π * τ) p = pAct π (pAct τ p) := by
  funext u; simp [pAct, mul_inv_rev, mul_smul]

theorem pAct_one (p : U → ℝ) : pAct (1 : G) p = p := by funext u; simp [pAct]

theorem sum_pAct [Fintype U] (π : G) (p : U → ℝ) : ∑ u, pAct π p u = ∑ u, p u :=
  Fintype.sum_equiv (MulAction.toPerm π⁻¹) _ _ fun _ => rfl

/-- The hypotheses of `AKSInput` on `K`. -/
structure FreeCx (G : Type*) [Group G] {U : Type*} [MulAction G U]
    (K : Set (Finset U)) : Prop where
  nonempty : ∀ c ∈ K, c.Nonempty
  down : ∀ c ∈ K, ∀ c' : Finset U, c' ⊆ c → c'.Nonempty → c' ∈ K
  inv : ∀ (π : G), ∀ c ∈ K, fAct π c ∈ K
  free : ∀ (π : G), ∀ c ∈ K, fAct π c = c → π = 1

/-! ## Closed faces -/

/-- The closed face `|c|`. -/
def face [Fintype U] (c : Finset U) : Set (U → ℝ) :=
  {p | (∀ u, 0 ≤ p u) ∧ ∑ u, p u = 1 ∧ ∀ u, u ∉ c → p u = 0}

theorem isClosed_face [Fintype U] (c : Finset U) : IsClosed (face c) := by
  have h1 : IsClosed {p : U → ℝ | ∀ u, 0 ≤ p u} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun u => isClosed_le continuous_const (continuous_apply u)
  have h2 : IsClosed {p : U → ℝ | ∑ u, p u = 1} :=
    isClosed_eq (continuous_finsetSum _ fun u _ => continuous_apply u) continuous_const
  have h3 : IsClosed {p : U → ℝ | ∀ u, u ∉ c → p u = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun u => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply u) continuous_const
  exact h1.inter (h2.inter h3)

theorem supp_subset_of_mem_face [Fintype U] {c : Finset U} {p : U → ℝ} (hp : p ∈ face c) : supp p ⊆ c := by
  intro u hu
  by_contra h
  exact (mem_supp.1 hu) (hp.2.2 u h)

theorem supp_nonempty_of_sum [Fintype U] {p : U → ℝ} (hp : ∑ u, p u = 1) : (supp p).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have : ∀ u, p u = 0 := fun u => by
    by_contra hu; exact (Finset.notMem_empty u) (h ▸ mem_supp.2 hu)
  simp [this] at hp

theorem mem_face_supp [Fintype U] {p : U → ℝ} (h0 : ∀ u, 0 ≤ p u) (h1 : ∑ u, p u = 1) : p ∈ face (supp p) :=
  ⟨h0, h1, fun u hu => by by_contra h; exact hu (mem_supp.2 h)⟩

/-- Faces of `K` of cardinality at most `n`. -/
def skel (K : Set (Finset U)) (n : ℕ) : Set (Finset U) := {c | c ∈ K ∧ c.card ≤ n}

variable [Fintype U] {K : Set (Finset U)}

theorem mem_realization_skel_iff (hK : FreeCx G K) (n : ℕ) (p : U → ℝ) :
    p ∈ Realization (skel K n) ↔ ∃ c ∈ K, c.card ≤ n ∧ p ∈ face c := by
  constructor
  · rintro ⟨h0, h1, hK', hn⟩
    exact ⟨supp p, hK', hn, mem_face_supp h0 h1⟩
  · rintro ⟨c, hc, hn, hp⟩
    have hs := supp_subset_of_mem_face hp
    exact ⟨hp.1, hp.2.1, hK.down c hc _ hs (supp_nonempty_of_sum hp.2.1),
      (Finset.card_le_card hs).trans hn⟩

theorem realization_skel_eq (hK : FreeCx G K) (n : ℕ) :
    Realization (skel K n) = ⋃ c ∈ {c | c ∈ K ∧ c.card ≤ n}, face c := by
  ext p
  rw [mem_realization_skel_iff hK]
  simp only [mem_iUnion, Set.mem_ofPred_eq, exists_prop, and_assoc]

theorem isClosed_realization_skel (hK : FreeCx G K) (n : ℕ) :
    IsClosed (Realization (skel K n)) := by
  rw [realization_skel_eq hK]
  have hfin : {c : Finset U | c ∈ K ∧ c.card ≤ n}.Finite := Set.toFinite _
  exact hfin.isClosed_biUnion fun c _ => isClosed_face c

theorem realization_skel_card :
    Realization (skel K (Fintype.card U)) = Realization K := by
  ext p
  constructor
  · rintro ⟨h0, h1, hK', -⟩; exact ⟨h0, h1, hK'⟩
  · rintro ⟨h0, h1, hK'⟩; exact ⟨h0, h1, hK', card_le_univ _⟩

theorem realization_skel_zero (hK : FreeCx G K) : Realization (skel K 0) = ∅ := by
  ext p
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨-, -, hK', hn⟩
  have := hK.nonempty _ hK'
  rw [Nat.le_zero, card_eq_zero] at hn
  rw [hn] at this
  exact Finset.not_nonempty_empty this

theorem pAct_mem_realization_skel (hK : FreeCx G K) (π : G) {n : ℕ} {p : U → ℝ}
    (hp : p ∈ Realization (skel K n)) : pAct π p ∈ Realization (skel K n) := by
  obtain ⟨h0, h1, hK', hn⟩ := hp
  refine ⟨fun u => h0 _, by rw [sum_pAct]; exact h1, ?_, ?_⟩
  · rw [supp_pAct]; exact hK.inv π _ hK'
  · rw [supp_pAct, card_fAct]; exact hn


/-! ## Cone coordinates on a face -/

open Classical in
/-- The barycenter of `c`. -/
def bary (c : Finset U) : U → ℝ := fun u => if u ∈ c then ((c.card : ℝ))⁻¹ else 0

/-- `min_{u ∈ c} p u` (`0` for empty `c`). -/
def mn (c : Finset U) (p : U → ℝ) : ℝ := if h : c.Nonempty then c.inf' h p else 0

/-- `t = 1 - #c · min_c p`. -/
def tc (c : Finset U) (p : U → ℝ) : ℝ := 1 - c.card * mn c p

/-- `q = (p - (1 - t) b_c) / t`. -/
def qc (c : Finset U) (p : U → ℝ) : U → ℝ := (tc c p)⁻¹ • (p - (1 - tc c p) • bary c)

omit [Fintype U] in
theorem continuous_mn (c : Finset U) : Continuous (mn c) := by
  unfold mn
  split_ifs with h
  · exact Continuous.finset_inf'_apply h fun u _ => continuous_apply u
  · exact continuous_const

omit [Fintype U] in
theorem continuous_tc (c : Finset U) : Continuous (tc c) :=
  continuous_const.sub (continuous_const.mul (continuous_mn c))

omit [Fintype U] in
theorem mn_le {c : Finset U} {p : U → ℝ} {u : U} (hu : u ∈ c) : mn c p ≤ p u := by
  unfold mn
  split_ifs with h
  · exact Finset.inf'_le _ hu
  · exact absurd ⟨u, hu⟩ h

omit [Fintype U] in
theorem exists_mn_eq {c : Finset U} (hc : c.Nonempty) (p : U → ℝ) : ∃ u ∈ c, p u = mn c p := by
  unfold mn
  rw [dite_eq_left hc]
  obtain ⟨u, hu, h⟩ := Finset.exists_mem_eq_inf' hc p
  exact ⟨u, hu, h.symm⟩

theorem sum_face {c : Finset U} {p : U → ℝ} (hp : p ∈ face c) : ∑ u ∈ c, p u = 1 := by
  rw [← hp.2.1]
  exact Finset.sum_subset (Finset.subset_univ _) fun u _ hu => hp.2.2 u hu

theorem mn_nonneg {c : Finset U} {p : U → ℝ} (hp : p ∈ face c) : 0 ≤ mn c p := by
  by_cases hc : c.Nonempty
  · obtain ⟨u, hu, h⟩ := exists_mn_eq hc p
    rw [← h]; exact hp.1 u
  · simp [mn, hc]

theorem card_mul_mn_le {c : Finset U} {p : U → ℝ} (hp : p ∈ face c) : (c.card : ℝ) * mn c p ≤ 1 := by
  rw [← sum_face hp, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun u hu => mn_le hu

theorem tc_nonneg {c : Finset U} {p : U → ℝ} (hp : p ∈ face c) : 0 ≤ tc c p := by
  have := card_mul_mn_le hp; unfold tc; linarith

theorem tc_le_one {c : Finset U} {p : U → ℝ} (hp : p ∈ face c) : tc c p ≤ 1 := by
  have := mn_nonneg hp
  unfold tc
  nlinarith [(Nat.cast_nonneg c.card : (0 : ℝ) ≤ c.card)]

/-- On the boundary of `c`, `t = 1` and `q = p`. -/
theorem tc_eq_one_of_ne {c : Finset U} {p : U → ℝ} (hp : p ∈ face c) (hs : supp p ≠ c) :
    tc c p = 1 := by
  have hsub := supp_subset_of_mem_face hp
  obtain ⟨u, hu, hu'⟩ : ∃ u ∈ c, u ∉ supp p := by
    by_contra h
    push Not at h
    exact hs (Finset.Subset.antisymm hsub h)
  have hpu : p u = 0 := by
    by_contra h; exact hu' (mem_supp.2 h)
  have h0 : mn c p = 0 := le_antisymm (hpu ▸ mn_le hu) (mn_nonneg hp)
  simp [tc, h0]

omit [Fintype U] in
theorem qc_of_tc_eq_one {c : Finset U} {p : U → ℝ} (h : tc c p = 1) : qc c p = p := by
  simp [qc, h]

/-- For `t > 0`, `q` lies in `|c|` and vanishes somewhere on `c`. -/
theorem qc_mem_face {c : Finset U} {p : U → ℝ} (hp : p ∈ face c) (ht : 0 < tc c p) :
    qc c p ∈ face c := by
  have hcn : (c.card : ℝ) ≠ 0 := by
    have hc : c.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have := sum_face hp
      simp [h] at this
    exact_mod_cast hc.card_pos.ne'
  have h1t : 1 - tc c p = c.card * mn c p := by unfold tc; ring
  refine ⟨fun u => ?_, ?_, fun u hu => ?_⟩
  · simp only [qc, bary, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    refine mul_nonneg (inv_nonneg.2 ht.le) ?_
    split_ifs with hu
    · rw [h1t, show (c.card : ℝ) * mn c p * (c.card : ℝ)⁻¹ = mn c p by field_simp]
      linarith [mn_le (p := p) hu]
    · simp [hp.1 u]
  · simp only [qc, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← Finset.mul_sum,
      Finset.sum_sub_distrib]
    have hb : ∑ u, bary c u = 1 := by
      simp only [bary, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      exact mul_inv_cancel₀ hcn
    rw [hb, hp.2.1]
    have : 1 - 1 * (1 - tc c p) = tc c p := by ring
    rw [mul_one, show (1 : ℝ) - (1 - tc c p) = tc c p by ring, inv_mul_cancel₀ ht.ne']
  · simp [qc, bary, hu, hp.2.2 u hu]

theorem exists_qc_eq_zero {c : Finset U} {p : U → ℝ} (hp : p ∈ face c) :
    ∃ u ∈ c, qc c p u = 0 := by
  have hc : c.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sum_face hp
    simp [h] at this
  have hcn : (c.card : ℝ) ≠ 0 := by exact_mod_cast hc.card_pos.ne'
  obtain ⟨u, hu, h⟩ := exists_mn_eq hc p
  refine ⟨u, hu, ?_⟩
  have h1t : 1 - tc c p = c.card * mn c p := by unfold tc; ring
  simp only [qc, bary, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hu, ite_true]
  rw [h1t, show (c.card : ℝ) * mn c p * (c.card : ℝ)⁻¹ = mn c p by field_simp, h, sub_self,
    mul_zero]

/-! ## Equivariance of the cone coordinates -/

omit [Fintype U] in
theorem bary_fAct (π : G) (c : Finset U) : bary (fAct π c) = pAct π (bary c) := by
  funext u
  simp only [bary, pAct, card_fAct]
  by_cases h : π⁻¹ • u ∈ c
  · rw [ite_eq_left (mem_fAct.2 h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (mem_fAct.1 h')), ite_eq_right h]

omit [Fintype U] in
theorem mn_fAct (π : G) (c : Finset U) (p : U → ℝ) : mn (fAct π c) (pAct π p) = mn c p := by
  by_cases hc : c.Nonempty
  · have hc' : (fAct π c).Nonempty := by
      obtain ⟨u, hu⟩ := hc; exact ⟨π • u, mem_fAct.2 (by simpa using hu)⟩
    refine le_antisymm ?_ ?_
    · obtain ⟨u, hu, h⟩ := exists_mn_eq hc p
      rw [← h]
      have := mn_le (p := pAct π p) (mem_fAct.2 (by simpa using hu) : π • u ∈ fAct π c)
      simpa [pAct] using this
    · obtain ⟨u, hu, h⟩ := exists_mn_eq hc' (pAct π p)
      rw [← h]
      exact mn_le (mem_fAct.1 hu)
  · have hc' : ¬ (fAct π c).Nonempty := by
      rintro ⟨u, hu⟩; exact hc ⟨_, mem_fAct.1 hu⟩
    simp [mn, hc, hc']

omit [Fintype U] in
theorem tc_fAct (π : G) (c : Finset U) (p : U → ℝ) : tc (fAct π c) (pAct π p) = tc c p := by
  simp [tc, mn_fAct]

omit [Fintype U] in
theorem qc_fAct (π : G) (c : Finset U) (p : U → ℝ) :
    qc (fAct π c) (pAct π p) = pAct π (qc c p) := by
  funext u
  simp [qc, tc_fAct, bary_fAct, pAct]

/-! ## Orbit representatives -/

/-- The orbit relation on faces. -/
def orbSetoid (G : Type*) [Group G] (U : Type*) [MulAction G U] : Setoid (Finset U) where
  r c d := ∃ π : G, fAct π c = d
  iseqv := ⟨fun c => ⟨1, fAct_one c⟩, fun ⟨π, h⟩ => ⟨π⁻¹, by rw [← h, fAct_inv_fAct]⟩,
    fun ⟨π, h⟩ ⟨τ, h'⟩ => ⟨τ * π, by rw [fAct_mul, h, h']⟩⟩

/-- A fixed representative of the orbit of `c`. -/
def rep (G : Type*) [Group G] [MulAction G U] (c : Finset U) : Finset U :=
  (Quotient.mk (orbSetoid G U) c).out

omit [Fintype U] in
theorem exists_fAct_rep (c : Finset U) : ∃ π : G, fAct π (rep G c) = c :=
  Quotient.mk_out (s := orbSetoid G U) c

/-- `σ_c`: an element moving `rep c` to `c`. -/
def sig (G : Type*) [Group G] [MulAction G U] (c : Finset U) : G :=
  Classical.choose (exists_fAct_rep (G := G) c)

omit [Fintype U] in
theorem fAct_sig_rep (c : Finset U) : fAct (sig G c) (rep G c) = c :=
  Classical.choose_spec (exists_fAct_rep (G := G) c)

omit [Fintype U] in
theorem rep_fAct (π : G) (c : Finset U) : rep G (fAct π c) = rep G c := by
  unfold rep
  congr 1
  exact Quotient.sound ⟨π⁻¹, fAct_inv_fAct π c⟩

omit [Fintype U] in
theorem sig_fAct {K : Set (Finset U)} (hK : FreeCx G K) (π : G) {c : Finset U} (hc : c ∈ K) :
    sig G (fAct π c) = π * sig G c := by
  have hr : rep G c ∈ K := by
    have e := congrArg (fAct (sig G c)⁻¹) (fAct_sig_rep (G := G) c)
    rw [fAct_inv_fAct] at e
    rw [e]; exact hK.inv _ c hc
  have h1 := fAct_sig_rep (G := G) (fAct π c)
  rw [rep_fAct] at h1
  have h2 : fAct (π * sig G c) (rep G c) = fAct π c := by rw [fAct_mul, fAct_sig_rep]
  have h3 : fAct ((π * sig G c)⁻¹ * sig G (fAct π c)) (rep G c) = rep G c := by
    rw [fAct_mul, h1, ← h2, fAct_inv_fAct]
  have := hK.free _ _ hr h3
  rw [inv_mul_eq_one] at this
  exact this.symm


/-! ## The extension step -/

section Step

variable {X : Type*} [MetricSpace X] [MulAction G X]

/-- As `s → 1`, `H(s, y) → x₀` uniformly in `y`. -/
theorem tendsto_homotopy_one [CompactSpace X] {g : C(X, X)} {x₀ : X} (H : g.Homotopy (ContinuousMap.const X x₀))
    {α : Type*} {l : Filter α} {s : α → unitInterval} {y : α → X} (hs : Tendsto s l (𝓝 1)) :
    Tendsto (fun a => H (s a, y a)) l (𝓝 x₀) := by
  have hc : Tendsto (fun a => H.curry (s a)) l (𝓝 (H.curry 1)) :=
    (H.curry.continuous.tendsto 1).comp hs
  rw [Metric.tendsto_nhds] at hc ⊢
  intro ε hε
  filter_upwards [hc ε hε] with a ha
  have h1 : H.curry 1 (y a) = x₀ := by rw [ContinuousMap.Homotopy.curry_apply, H.apply_one]; rfl
  calc dist (H (s a, y a)) x₀ = dist (H.curry (s a) (y a)) (H.curry 1 (y a)) := by
        rw [h1, ContinuousMap.Homotopy.curry_apply]
    _ ≤ dist (H.curry (s a)) (H.curry 1) := ContinuousMap.dist_apply_le_dist _
    _ < ε := ha

variable {K : Set (Finset U)}

/-- The new map on a face `c`: `σ_c • H(1 - t, σ_c⁻¹ • f(q))`. -/
def coneMap {g : C(X, X)} {x₀ : X} (H : g.Homotopy (ContinuousMap.const X x₀))
    (f : (U → ℝ) → X) (c : Finset U) (p : U → ℝ) : X :=
  sig G c • H (projIcc 0 1 zero_le_one (1 - tc c p), (sig G c)⁻¹ • f (qc c p))

/-- The new map: `g ∘ f` on `|K_{≤n}|`, the cone map on the new faces. -/
def stepMap {g : C(X, X)} {x₀ : X} (H : g.Homotopy (ContinuousMap.const X x₀))
    (f : (U → ℝ) → X) (n : ℕ) (p : U → ℝ) : X :=
  if (supp p).card ≤ n then g (f p) else coneMap (G := G) H f (supp p) p

theorem qc_mem_skel (hK : FreeCx G K) {n : ℕ} {c : Finset U} (hc : c ∈ K) (hcard : c.card = n + 1)
    {p : U → ℝ} (hp : p ∈ face c) (ht : 0 < tc c p) : qc c p ∈ Realization (skel K n) := by
  rw [mem_realization_skel_iff hK]
  have hq := qc_mem_face hp ht
  obtain ⟨u, hu, hu0⟩ := exists_qc_eq_zero hp
  have hs : supp (qc c p) ⊆ c := supp_subset_of_mem_face hq
  have hss : supp (qc c p) ⊂ c := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨hs, fun he => ?_⟩
    rw [← he, mem_supp] at hu
    exact hu hu0
  refine ⟨supp (qc c p), hK.down c hc _ hs (supp_nonempty_of_sum hq.2.1), ?_,
    mem_face_supp hq.1 hq.2.1⟩
  have := Finset.card_lt_card hss
  omega

/-- On the boundary of a new face the cone map is `g ∘ f`. -/
theorem coneMap_of_ne {g : C(X, X)} (hg : ∀ (π : G) x, g (π • x) = π • g x) {x₀ : X}
    (H : g.Homotopy (ContinuousMap.const X x₀)) (f : (U → ℝ) → X) {c : Finset U} {p : U → ℝ}
    (hp : p ∈ face c) (hs : supp p ≠ c) : coneMap (G := G) H f c p = g (f p) := by
  have ht := tc_eq_one_of_ne hp hs
  unfold coneMap
  rw [ht, qc_of_tc_eq_one ht, sub_self, projIcc_left]
  change sig G c • H (0, _) = _
  rw [H.apply_zero, hg, smul_inv_smul]

theorem continuousOn_coneMap [CompactSpace X] [ContinuousConstSMul G X] (hK : FreeCx G K) {g : C(X, X)} {x₀ : X}
    (H : g.Homotopy (ContinuousMap.const X x₀)) {f : (U → ℝ) → X} {n : ℕ}
    (hf : ContinuousOn f (Realization (skel K n))) {c : Finset U} (hc : c ∈ K)
    (hcard : c.card = n + 1) : ContinuousOn (coneMap (G := G) H f c) (face c) := by
  intro p hp
  rcases eq_or_lt_of_le (tc_nonneg hp) with h0 | hpos
  · -- at the barycenter: the value is `σ • x₀`, and nearby values converge to it
    have hval : coneMap (G := G) H f c p = sig G c • x₀ := by
      unfold coneMap
      rw [← h0, sub_zero, projIcc_right]
      change sig G c • H (1, _) = _
      rw [H.apply_one]; rfl
    rw [ContinuousWithinAt, hval]
    refine ((continuous_const_smul (sig G c)).tendsto x₀).comp ?_
    refine tendsto_homotopy_one H ?_
    have : Tendsto (fun q => 1 - tc c q) (𝓝[face c] p) (𝓝 1) := by
      have hc1 : Continuous fun q : U → ℝ => 1 - tc c q := continuous_const.sub (continuous_tc c)
      have := (hc1.tendsto p).mono_left (nhdsWithin_le_nhds (s := face c))
      rwa [← h0, sub_zero] at this
    have hproj := ((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).tendsto 1).comp
      this
    rw [projIcc_right] at hproj
    exact hproj
  · -- where `t > 0`: a composition of continuous maps
    have hopen : {q : U → ℝ | 0 < tc c q} ∈ 𝓝 p :=
      (isOpen_lt continuous_const (continuous_tc c)).mem_nhds hpos
    rw [← continuousWithinAt_inter hopen]
    have hq : ContinuousOn (qc c) (face c ∩ {q | 0 < tc c q}) := by
      have h1 : ContinuousOn (fun q : U → ℝ => (tc c q)⁻¹) (face c ∩ {q | 0 < tc c q}) :=
        ((continuous_tc c).continuousOn).inv₀ fun q hq => hq.2.ne'
      have h2 : ContinuousOn (fun q : U → ℝ => q - (1 - tc c q) • bary c)
          (face c ∩ {q | 0 < tc c q}) :=
        (continuous_id.sub ((continuous_const.sub (continuous_tc c)).smul
          continuous_const)).continuousOn
      exact h1.smul h2
    have hfq : ContinuousOn (fun q => f (qc c q)) (face c ∩ {q | 0 < tc c q}) :=
      hf.comp hq fun q hq => qc_mem_skel hK hc hcard hq.1 hq.2
    have hs : ContinuousOn (fun q => projIcc 0 1 zero_le_one (1 - tc c q))
        (face c ∩ {q | 0 < tc c q}) :=
      (continuous_projIcc.comp (continuous_const.sub (continuous_tc c))).continuousOn
    have hH : ContinuousOn (fun q => H (projIcc 0 1 zero_le_one (1 - tc c q),
        (sig G c)⁻¹ • f (qc c q))) (face c ∩ {q | 0 < tc c q}) :=
      H.continuous.comp_continuousOn (hs.prodMk ((continuous_const_smul _).comp_continuousOn hfq))
    exact ((continuous_const_smul (sig G c)).comp_continuousOn hH) p ⟨hp, hpos⟩

theorem mem_realization_succ_iff (hK : FreeCx G K) (n : ℕ) (p : U → ℝ) :
    p ∈ Realization (skel K (n + 1)) ↔
      p ∈ Realization (skel K n) ∨ ∃ c ∈ K, c.card = n + 1 ∧ p ∈ face c := by
  constructor
  · intro hp
    obtain ⟨h0, h1, hK', hn⟩ := hp
    rcases Nat.lt_or_eq_of_le hn with hlt | heq
    · exact Or.inl ⟨h0, h1, hK', Nat.lt_succ_iff.1 hlt⟩
    · exact Or.inr ⟨supp p, hK', heq, mem_face_supp h0 h1⟩
  · rintro (hp | ⟨c, hc, hcard, hp⟩)
    · obtain ⟨h0, h1, hK', hn⟩ := hp
      exact ⟨h0, h1, hK', hn.trans (Nat.le_succ n)⟩
    · exact (mem_realization_skel_iff hK _ _).2 ⟨c, hc, hcard.le, hp⟩

theorem mem_realization_skel_of_card {n : ℕ} {p : U → ℝ}
    (hp : p ∈ Realization (skel K (n + 1))) (hn : (supp p).card ≤ n) :
    p ∈ Realization (skel K n) :=
  ⟨hp.1, hp.2.1, hp.2.2.1, hn⟩

/-- **The extension step.** -/
theorem extension_step [CompactSpace X] [ContinuousConstSMul G X] (hK : FreeCx G K)
    {g : C(X, X)} (hg : ∀ (π : G) x, g (π • x) = π • g x) {x₀ : X}
    (H : g.Homotopy (ContinuousMap.const X x₀)) (n : ℕ) {f : (U → ℝ) → X}
    (hf : ContinuousOn f (Realization (skel K n)))
    (hfe : ∀ (π : G), ∀ p ∈ Realization (skel K n), f (pAct π p) = π • f p) :
    ContinuousOn (stepMap (G := G) H f n) (Realization (skel K (n + 1))) ∧
      ∀ (π : G), ∀ p ∈ Realization (skel K (n + 1)),
        stepMap (G := G) H f n (pAct π p) = π • stepMap (G := G) H f n p := by
  classical
  constructor
  · -- continuity: a finite union of closed pieces
    let ι := Option {c : Finset U // c ∈ K ∧ c.card = n + 1}
    let A : ι → Set (U → ℝ) := fun i => match i with
      | none => Realization (skel K n)
      | some c => face c.1
    have hU : Realization (skel K (n + 1)) = ⋃ i, A i := by
      ext p
      rw [mem_realization_succ_iff hK, mem_iUnion]
      constructor
      · rintro (hp | ⟨c, hc, hcard, hp⟩)
        · exact ⟨none, hp⟩
        · exact ⟨some ⟨c, hc, hcard⟩, hp⟩
      · rintro ⟨none | ⟨c, hc, hcard⟩, hp⟩
        · exact Or.inl hp
        · exact Or.inr ⟨c, hc, hcard, hp⟩
    rw [hU]
    refine (locallyFinite_of_finite A).continuousOn_iUnion (fun i => ?_) (fun i => ?_)
    · rcases i with _ | c
      · exact isClosed_realization_skel hK n
      · exact isClosed_face _
    · rcases i with _ | ⟨c, hc, hcard⟩
      · refine (g.continuous.comp_continuousOn hf).congr fun p hp => ?_
        simp only [stepMap, ite_eq_left hp.2.2.2]
        rfl
      · refine (continuousOn_coneMap hK H hf hc hcard).congr fun p hp => ?_
        unfold stepMap
        by_cases hs : supp p = c
        · rw [ite_eq_right (by rw [hs, hcard]; omega), hs]
        · have hlt : (supp p).card ≤ n := by
            have := Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.2 ⟨supp_subset_of_mem_face hp, hs⟩)
            omega
          rw [ite_eq_left hlt, coneMap_of_ne hg H f hp hs]
  · -- equivariance
    intro π p hp
    have hsupp := supp_pAct π p
    unfold stepMap
    rw [hsupp, card_fAct]
    by_cases hn : (supp p).card ≤ n
    · rw [ite_eq_left hn, ite_eq_left hn, hfe π p (mem_realization_skel_of_card hp hn), hg]
    · rw [ite_eq_right hn, ite_eq_right hn]
      have hc : supp p ∈ K := hp.2.2.1
      have hcard : (supp p).card = n + 1 := by have := hp.2.2.2; omega
      have hpf : p ∈ face (supp p) := mem_face_supp hp.1 hp.2.1
      unfold coneMap
      rw [sig_fAct hK π hc, tc_fAct, qc_fAct, mul_smul]
      congr 1
      rcases eq_or_lt_of_le (tc_nonneg hpf) with h0 | hpos
      · rw [← h0, sub_zero, projIcc_right]
        change _ • H (1, _) = _ • H (1, _)
        rw [H.apply_one, H.apply_one]; rfl
      · rw [hfe π _ (qc_mem_skel hK hc hcard hpf hpos), mul_inv_rev, mul_smul, inv_smul_smul]

end Step

/-- **Lemma 3.1 of [AKS].** If the compact metric `G`-space `X` has a null-homotopic equivariant
self-map, then every free complex `K` has an equivariant map `Realization K → X`. -/
theorem exists_equivariant_of_nullhomotopic {X : Type*} [MetricSpace X] [CompactSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (hK : FreeCx G K)
    (g : C(X, X)) (hg : ∀ (π : G) x, g (π • x) = π • g x) (hnull : g.Nullhomotopic) :
    ∃ f : (U → ℝ) → X, ContinuousOn f (Realization K) ∧
      ∀ (π : G), ∀ p ∈ Realization K, f (pAct π p) = π • f p := by
  obtain ⟨x₀, ⟨H⟩⟩ := hnull
  have key : ∀ n, ∃ f : (U → ℝ) → X, ContinuousOn f (Realization (skel K n)) ∧
      ∀ (π : G), ∀ p ∈ Realization (skel K n), f (pAct π p) = π • f p := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun _ => x₀, ?_, ?_⟩ <;> rw [realization_skel_zero hK]
      · exact continuousOn_empty _
      · intro π p hp; exact absurd hp (Set.notMem_empty p)
    | succ n ih =>
      obtain ⟨f, hf, hfe⟩ := ih
      exact ⟨_, extension_step hK hg H n hf hfe⟩
  obtain ⟨f, hf, hfe⟩ := key (Fintype.card U)
  rw [realization_skel_card] at hf hfe
  exact ⟨f, hf, hfe⟩

end AdmissiblePrescribable.AKS
