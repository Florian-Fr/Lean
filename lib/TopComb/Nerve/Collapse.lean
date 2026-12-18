module

public import TopComb.Nerve.ComplementDual

@[expose] public section

/-!
# Equivariant collapses of top faces

Let a finite group `G` act on a finite vertex type `U` and on a set `K` of faces (finsets of `U`,
closed under nonempty subsets), with faces of at most `n + 1` vertices. An *elementary collapse*
removes a top face `τ = σ ∪ {a}` together with a free facet `σ` (a facet contained in no other
face); on realizations it is the map `p ↦ p − m(p)·1_σ + |σ| m(p) e_a`, `m(p) = max(0, min_σ p)`,
which is continuous on all of `ℝ^U` because `m(p) = 0` off the open star of `σ`. Collapsing a
whole orbit at once (`Collapse.opush`) keeps the map equivariant when `G` acts freely on top
faces.

* `Collapse.exists_retraction`: if every top face has a free facet, or shares a facet lying in no
  third top face (`Collapse.IsThin`) with a top face of smaller measure `h`, then `K` collapses
  equivariantly onto a `G`-invariant subcomplex `X` with faces of at most `n` vertices: there is a
  continuous `G`-map `r : ℝ^U → ℝ^U` sending `|K|` into `|X|` and fixing `|X|`. The orbits of top
  faces are collapsed one at a time, each time through a top face of least measure among those
  left (it has a free facet in what is left).
* `Collapse.exists_retraction_flags`: the same for the order complex `Δ(S)` of a set `S` of faces
  on a vertex type `V` (`ComplementDual.chainCx`), with the measure on *full flags*: injective
  sequences `e : Fin (n + 1) → V` whose prefixes lie in `S` (`Collapse.IsFull`), whose top faces of
  `Δ(S)` are the prefix chains `Collapse.flag e`. A flag may be replaced by the flag with two
  consecutive entries exchanged or with the last entry changed (if at most two last entries are
  possible); its first prefix `{e 0}` is a free facet if `{e 1} ∉ S`.

Used for a codimension-one equivariant spine of `Z_{d,k}` (arXiv:1502.02975, Section 6).
-/

noncomputable section

open Finset TopComb.AKS Classical Pointwise

namespace TopComb.Collapse

variable {U : Type*}

/-! ## The elementary collapse -/

/-- The least value of `p` on `σ`, clipped at `0` (`0` for `σ = ∅`). -/
def low (σ : Finset U) (p : U → ℝ) : ℝ :=
  if h : σ.Nonempty then max (σ.inf' h p) 0 else 0

theorem low_nonneg (σ : Finset U) (p : U → ℝ) : 0 ≤ low σ p := by
  unfold low
  split_ifs
  · exact le_max_right _ _
  · exact le_rfl

theorem continuous_low (σ : Finset U) : Continuous (low σ) := by
  unfold low
  split_ifs with h
  · exact (Continuous.finset_inf'_apply h fun v _ => continuous_apply v).max continuous_const
  · exact continuous_const

theorem low_le {σ : Finset U} {p : U → ℝ} (h0 : ∀ u, 0 ≤ p u) {u : U} (hu : u ∈ σ) :
    low σ p ≤ p u := by
  unfold low
  simp only [show σ.Nonempty from ⟨u, hu⟩, ↓reduceDIte]
  exact max_le (inf'_le p hu) (h0 u)

theorem low_pos_iff [Fintype U] {σ : Finset U} (hσ : σ.Nonempty) {p : U → ℝ} (h0 : ∀ u, 0 ≤ p u) :
    0 < low σ p ↔ σ ⊆ supp p := by
  unfold low
  simp only [hσ, ↓reduceDIte]
  constructor
  · intro h u hu
    rw [mem_supp]
    intro hpu
    have h1 := inf'_le p hu
    rw [hpu] at h1
    rw [max_eq_right h1] at h
    exact lt_irrefl _ h
  · intro h
    obtain ⟨v, hv, hvm⟩ := exists_mem_eq_inf' hσ p
    rw [hvm]
    exact lt_max_of_lt_left (lt_of_le_of_ne (h0 v) (Ne.symm (mem_supp.1 (h hv))))

theorem low_eq_zero [Fintype U] {σ : Finset U} {p : U → ℝ} (h0 : ∀ u, 0 ≤ p u) (h : ¬ σ ⊆ supp p) :
    low σ p = 0 := by
  by_cases hσ : σ.Nonempty
  · exact le_antisymm (not_lt.1 fun h' => h ((low_pos_iff hσ h0).1 h')) (low_nonneg _ _)
  · unfold low
    simp only [hσ, ↓reduceDIte]

theorem exists_eq_low {σ : Finset U} (hσ : σ.Nonempty) {p : U → ℝ} (h0 : ∀ u, 0 ≤ p u) :
    ∃ u ∈ σ, p u = low σ p := by
  obtain ⟨v, hv, hvm⟩ := exists_mem_eq_inf' hσ p
  refine ⟨v, hv, ?_⟩
  unfold low
  simp only [hσ, ↓reduceDIte]
  rw [hvm, max_eq_left (h0 v)]

variable {G : Type*} [Group G] [MulAction G U]

theorem low_smul [DecidableEq U] (g : G) (σ : Finset U) (p : U → ℝ) :
    low (g • σ) p = low σ (fun u => p (g • u)) := by
  unfold low
  by_cases h : σ.Nonempty
  · have h' : (σ.image (g • ·)).Nonempty := h.image _
    simp only [smul_finset_def, h, h', ↓reduceDIte, inf'_image, Function.comp_def]
  · have h' : ¬ (g • σ).Nonempty := fun h' => h (smul_finset_nonempty.1 h')
    simp only [h, h', ↓reduceDIte]

variable [Fintype U] [DecidableEq U] (G) [Fintype G]

/-- **The collapse of the orbit of `(σ, a)`**: from every face `g • σ` the mass `m` of its least
coordinate is moved to the apex `g • a`. -/
def opush (σ : Finset U) (a : U) (p : U → ℝ) : U → ℝ :=
  fun u => p u + ∑ g : G, ((if u = g • a then (σ.card : ℝ) * low (g • σ) p else 0) -
    if u ∈ g • σ then low (g • σ) p else 0)

variable {G}

omit [Fintype U] in
theorem continuous_opush (σ : Finset U) (a : U) : Continuous (opush G σ a) := by
  refine continuous_pi fun u => (continuous_apply u).add
    (continuous_finsetSum _ fun g _ => Continuous.sub ?_ ?_)
  · split_ifs
    · exact continuous_const.mul (continuous_low _)
    · exact continuous_const
  · split_ifs
    · exact continuous_low _
    · exact continuous_const

omit [Fintype U] in
theorem opush_pAct (σ : Finset U) (a : U) (h : G) (p : U → ℝ) :
    opush G σ a (pAct h p) = pAct h (opush G σ a p) := by
  funext u
  simp only [opush, pAct]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun g => ?_
  have hlow : low (g • σ) (pAct h p) = low ((h⁻¹ * g) • σ) p := by
    rw [low_smul, low_smul]
    simp only [pAct, mul_smul]
  have hu1 : (u = g • a) ↔ (h⁻¹ • u = (h⁻¹ * g) • a) := by
    rw [mul_smul, smul_left_cancel_iff]
  have hu2 : (u ∈ g • σ) ↔ (h⁻¹ • u ∈ (h⁻¹ * g) • σ) := by
    rw [mul_smul, smul_mem_smul_finset_iff]
  simp only [Equiv.coe_mulLeft, hlow, ← hu1, ← hu2]

/-- The faces left after the collapse of the orbit: those containing no `g • σ`. -/
def rest (G : Type*) [Group G] [MulAction G U] (K : Set (Finset U)) (σ : Finset U) :
    Set (Finset U) :=
  {ρ | ρ ∈ K ∧ ∀ g : G, ¬ g • σ ⊆ ρ}

theorem opush_eq_self {σ : Finset U} {a : U} {p : U → ℝ} (h0 : ∀ u, 0 ≤ p u) (h : ∀ g : G, ¬ g • σ ⊆ supp p) :
    opush G σ a p = p := by
  funext u
  have : ∀ g : G, low (g • σ) p = 0 := fun g => low_eq_zero h0 (h g)
  simp [opush, this]

section Step

variable {K : Set (Finset U)} {σ : Finset U} {a : U}
  (hdown : ∀ τ ∈ K, ∀ ρ : Finset U, ρ.Nonempty → ρ ⊆ τ → ρ ∈ K)
  (hinv : ∀ (g : G), ∀ τ ∈ K, g • τ ∈ K)
  (ha : a ∉ σ) (hσ : σ.Nonempty) (hτ : insert a σ ∈ K)
  (hfr : ∀ g : G, g • insert a σ = insert a σ → g = 1)
  (hcof : ∀ ρ ∈ K, σ ⊆ ρ → ρ = σ ∨ ρ = insert a σ)
include hinv hcof

omit [Fintype U] [Fintype G] in
theorem cof_smul (g : G) {ρ : Finset U} (hρ : ρ ∈ K) (h : g • σ ⊆ ρ) :
    ρ = g • σ ∨ ρ = g • insert a σ := by
  have h' : σ ⊆ g⁻¹ • ρ := by
    intro u hu
    rw [mem_smul_finset]
    exact ⟨g • u, h (smul_mem_smul_finset hu), inv_smul_smul g u⟩
  rcases hcof _ (hinv g⁻¹ ρ hρ) h' with h1 | h1
  · left; rw [← h1, smul_inv_smul]
  · right; rw [← h1, smul_inv_smul]

include ha hτ hfr in
omit [Fintype U] [Fintype G] in
theorem eq_of_smul_subset {g g' : G} {ρ : Finset U} (hρ : ρ ∈ K) (h : g • σ ⊆ ρ)
    (h' : g' • σ ⊆ ρ) : g = g' := by
  have hsub : ρ ⊆ g • insert a σ := by
    rcases cof_smul hinv hcof g hρ h with h1 | h1
    · rw [h1]; exact smul_finset_subset_smul_finset (subset_insert a σ)
    · rw [h1]
  rcases cof_smul hinv hcof g' (hinv g _ hτ) (h'.trans hsub) with h1 | h1
  · have := congrArg Finset.card h1
    rw [card_smul_finset, card_smul_finset, card_insert_of_notMem ha] at this
    omega
  · have h2 : (g'⁻¹ * g) • insert a σ = insert a σ := by
      rw [mul_smul, h1, inv_smul_smul]
    have := hfr _ h2
    rw [inv_mul_eq_one] at this
    exact this.symm

include ha hτ hfr in
theorem opush_eq_of_subset {p : U → ℝ} (h0 : ∀ u, 0 ≤ p u) (hp : supp p ∈ K) {g : G}
    (hg : g • σ ⊆ supp p) : opush G σ a p = fun u => p u +
      ((if u = g • a then (σ.card : ℝ) * low (g • σ) p else 0) -
        if u ∈ g • σ then low (g • σ) p else 0) := by
  funext u
  simp only [opush]
  congr 1
  refine Fintype.sum_eq_single g fun g' hg' => ?_
  have : low (g' • σ) p = 0 :=
    low_eq_zero h0 fun h' => hg' (eq_of_smul_subset hinv ha hτ hfr hcof hp h' hg)
  simp [this]

include hdown hσ ha hτ hfr in
/-- **The collapse of an orbit** maps `|K|` into the realization of the faces left. -/
theorem opush_mem {p : U → ℝ} (hp : p ∈ Realization K) :
    opush G σ a p ∈ Realization (rest G K σ) := by
  obtain ⟨h0, h1, hK⟩ := hp
  by_cases hex : ∃ g : G, g • σ ⊆ supp p
  swap
  · push Not at hex
    rw [opush_eq_self h0 hex]
    exact ⟨h0, h1, hK, hex⟩
  obtain ⟨g, hg⟩ := hex
  rw [opush_eq_of_subset hinv ha hτ hfr hcof h0 hK hg]
  set m := low (g • σ) p with hm
  have hgσ : (g • σ).Nonempty := hσ.smul_finset
  have hmpos : 0 < m := (low_pos_iff hgσ h0).2 hg
  have hga : g • a ∉ g • σ := fun h => ha ((smul_mem_smul_finset_iff g).1 h)
  set q : U → ℝ := fun u => p u + ((if u = g • a then (σ.card : ℝ) * m else 0) -
    if u ∈ g • σ then m else 0) with hq
  have hq0 : ∀ u, 0 ≤ q u := by
    intro u
    simp only [hq]
    by_cases hu : u ∈ g • σ
    · have : u ≠ g • a := fun h => hga (h ▸ hu)
      simp only [this, hu, ↓reduceIte]
      linarith [low_le h0 hu]
    · simp only [hu, ↓reduceIte, sub_zero]
      split_ifs
      · exact add_nonneg (h0 u) (mul_nonneg (Nat.cast_nonneg _) hmpos.le)
      · linarith [h0 u]
  have hq1 : ∑ u, q u = 1 := by
    simp only [hq, sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ, ↓reduceIte,
      sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, card_smul_finset, h1]
    ring
  have hsupp : supp q ⊆ g • insert a σ := by
    intro u hu
    rw [mem_supp] at hu
    by_contra hu'
    have h1' : u ≠ g • a := fun h => hu' (h ▸ smul_mem_smul_finset (mem_insert_self a σ))
    have h2' : u ∉ g • σ := fun h =>
      hu' (smul_finset_subset_smul_finset (subset_insert a σ) h)
    have h3' : p u = 0 := by
      by_contra h
      have hpK := cof_smul hinv hcof g hK hg
      have hu3 : u ∈ supp p := mem_supp.2 h
      rcases hpK with h4 | h4
      · exact h2' (h4 ▸ hu3)
      · exact hu' (h4 ▸ hu3)
    apply hu
    simp only [hq, h1', h2', ↓reduceIte, h3', sub_zero, add_zero]
  have hqK : supp q ∈ K :=
    hdown _ (hinv g _ hτ) _ (supp_nonempty_of_sum hq1) hsupp
  refine ⟨hq0, hq1, hqK, fun g' hg' => ?_⟩
  have hgg : g' = g :=
    eq_of_smul_subset hinv ha hτ hfr hcof (hinv g _ hτ) (hg'.trans hsupp)
      (smul_finset_subset_smul_finset (subset_insert a σ))
  subst hgg
  obtain ⟨u, hu, hpu⟩ := exists_eq_low hgσ h0
  have : q u = 0 := by
    have : u ≠ g' • a := fun h => hga (h ▸ hu)
    simp only [hq, this, hu, ↓reduceIte, hpu, ← hm]
    ring
  exact (mem_supp.1 (hg' hu)) this

end Step

omit [Fintype U] [Fintype G] in
theorem rest_down {K : Set (Finset U)} {σ : Finset U}
    (hdown : ∀ τ ∈ K, ∀ ρ : Finset U, ρ.Nonempty → ρ ⊆ τ → ρ ∈ K) :
    ∀ τ ∈ rest G K σ, ∀ ρ : Finset U, ρ.Nonempty → ρ ⊆ τ → ρ ∈ rest G K σ :=
  fun _ hτ ρ hρ hsub => ⟨hdown _ hτ.1 ρ hρ hsub, fun g h => hτ.2 g (h.trans hsub)⟩

omit [Fintype U] [Fintype G] in
theorem rest_inv {K : Set (Finset U)} {σ : Finset U} (hinv : ∀ (g : G), ∀ τ ∈ K, g • τ ∈ K) :
    ∀ (g : G), ∀ τ ∈ rest G K σ, g • τ ∈ rest G K σ := by
  intro g τ hτ
  refine ⟨hinv g _ hτ.1, fun g' h => hτ.2 (g⁻¹ * g') ?_⟩
  intro u hu
  rw [mul_smul, mem_smul_finset] at hu
  obtain ⟨v, hv, rfl⟩ := hu
  have := h hv
  rw [mem_smul_finset] at this
  obtain ⟨w, hw, hwv⟩ := this
  rw [← hwv, inv_smul_smul]
  exact hw

/-! ## Collapsing all top faces -/

/-- `ρ` is a free facet of the top face `τ`: no other top face contains it. -/
def IsFreeFacet (K : Set (Finset U)) (n : ℕ) (τ ρ : Finset U) : Prop :=
  ρ ⊆ τ ∧ ρ.card = n ∧ ∀ τ' ∈ K, τ'.card = n + 1 → ρ ⊆ τ' → τ' = τ

/-- The top faces `τ` and `τ'` share a facet lying in no third top face. -/
def IsThin (K : Set (Finset U)) (n : ℕ) (τ τ' : Finset U) : Prop :=
  ∃ ρ : Finset U, ρ ⊆ τ ∧ ρ ⊆ τ' ∧ ρ.card = n ∧
    ∀ τ'' ∈ K, τ''.card = n + 1 → ρ ⊆ τ'' → τ'' = τ ∨ τ'' = τ'

/-- The number of faces with `n + 1` vertices. -/
def ntop (K : Set (Finset U)) (n : ℕ) : ℕ :=
  (univ.filter fun τ : Finset U => τ ∈ K ∧ τ.card = n + 1).card

/-- The conclusion of the collapse theorems: `K` retracts equivariantly onto an invariant
subcomplex `X` with faces of at most `n` vertices. -/
def Retracts (G : Type*) [Group G] [MulAction G U] (K : Set (Finset U)) (n : ℕ) : Prop :=
  ∃ X : Set (Finset U), X ⊆ K ∧ (∀ τ ∈ X, ∀ ρ : Finset U, ρ.Nonempty → ρ ⊆ τ → ρ ∈ X) ∧
    (∀ (g : G), ∀ τ ∈ X, g • τ ∈ X) ∧ (∀ τ ∈ X, τ.card ≤ n) ∧
    ∃ r : (U → ℝ) → (U → ℝ), Continuous r ∧ Set.MapsTo r (Realization K) (Realization X) ∧
      (∀ p ∈ Realization X, r p = p) ∧ ∀ (g : G) (p : U → ℝ), r (pAct g p) = pAct g (r p)

section Main

variable {K : Set (Finset U)} {n : ℕ} (hn : 1 ≤ n)
  (hdim : ∀ τ ∈ K, τ.card ≤ n + 1)
  (hfree : ∀ (g : G), ∀ τ ∈ K, τ.card = n + 1 → g • τ = τ → g = 1)
  (h : Finset U → ℕ)
  (hstep : ∀ τ ∈ K, τ.card = n + 1 → (∃ ρ, IsFreeFacet K n τ ρ) ∨
    ∃ τ' ∈ K, τ'.card = n + 1 ∧ IsThin K n τ τ' ∧ h τ' < h τ)
include hn hdim hfree hstep

theorem retracts_of_subset : ∀ (m : ℕ) (K' : Set (Finset U)), ntop K' n = m → K' ⊆ K →
    (∀ τ ∈ K', ∀ ρ : Finset U, ρ.Nonempty → ρ ⊆ τ → ρ ∈ K') →
    (∀ (g : G), ∀ τ ∈ K', g • τ ∈ K') → Retracts G K' n := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro K' hm hK' hdown hinv
  by_cases hex : ∃ τ ∈ K', τ.card = n + 1
  swap
  · push Not at hex
    refine ⟨K', le_rfl, hdown, hinv, fun τ hτ => ?_, id, continuous_id, fun p hp => hp,
      fun _ _ => rfl, fun _ _ => rfl⟩
    have := hdim τ (hK' hτ)
    have := hex τ hτ
    omega
  -- a top face of least measure
  obtain ⟨τ0, hτ0, hτ0c⟩ := hex
  obtain ⟨τ, hτmem, hτmin⟩ := exists_min_image
    (univ.filter fun τ : Finset U => τ ∈ K' ∧ τ.card = n + 1) h
    ⟨τ0, mem_filter.2 ⟨mem_univ _, hτ0, hτ0c⟩⟩
  obtain ⟨hτ, hτc⟩ := (mem_filter.1 hτmem).2
  -- it has a free facet in `K'`
  obtain ⟨ρ, hρτ, hρc, hρfree⟩ : ∃ ρ, IsFreeFacet K' n τ ρ := by
    rcases hstep τ (hK' hτ) hτc with ⟨ρ, h1, h2, h3⟩ | ⟨τ', hτ', hτ'c, ⟨ρ, h1, h2, h3, h4⟩, hlt⟩
    · exact ⟨ρ, h1, h2, fun τ'' h' h'' h''' => h3 τ'' (hK' h') h'' h'''⟩
    · have hτ'K : τ' ∉ K' := fun h' =>
        absurd (hτmin τ' (mem_filter.2 ⟨mem_univ _, h', hτ'c⟩)) (not_le.2 hlt)
      refine ⟨ρ, h1, h3, fun τ'' h' h'' h''' => ?_⟩
      rcases h4 τ'' (hK' h') h'' h''' with h5 | h5
      · exact h5
      · exact absurd (h5 ▸ h') hτ'K
  -- the apex
  have hcd : (τ \ ρ).card = 1 := by
    rw [card_sdiff_of_subset hρτ, hτc, hρc]; omega
  obtain ⟨a, ha⟩ := card_eq_one.1 hcd
  have haρ : a ∉ ρ := by
    have : a ∈ τ \ ρ := ha ▸ mem_singleton_self a
    exact (mem_sdiff.1 this).2
  have hτeq : τ = insert a ρ := by
    ext u
    by_cases hu : u ∈ ρ
    · simp [hu, hρτ hu]
    · have : u ∈ τ ↔ u ∈ τ \ ρ := by simp [hu]
      rw [this, ha]
      simp [hu]
  have hρne : ρ.Nonempty := by
    rw [← card_pos, hρc]; omega
  have hcof : ∀ ρ' ∈ K', ρ ⊆ ρ' → ρ' = ρ ∨ ρ' = insert a ρ := by
    intro ρ' hρ' hsub
    have h1 := hdim ρ' (hK' hρ')
    have h2 := card_le_card hsub
    rcases Nat.lt_or_ge ρ'.card (n + 1) with h3 | h3
    · left
      exact (eq_of_subset_of_card_le hsub (by omega)).symm
    · right
      rw [← hτeq]
      exact hρfree ρ' hρ' (by omega) hsub
  have hfr : ∀ g : G, g • insert a ρ = insert a ρ → g = 1 :=
    fun g hg => hfree g _ (hK' hτ) hτc (hτeq ▸ hg)
  have hτ' : insert a ρ ∈ K' := hτeq ▸ hτ
  -- the collapse of the orbit, then induction
  have hlt : ntop (rest G K' ρ) n < m := by
    rw [← hm]
    refine card_lt_card ((ssubset_iff_of_subset fun τ'' h' => ?_).2 ⟨τ, hτmem, fun h' => ?_⟩)
    · obtain ⟨-, h1, h2⟩ := mem_filter.1 h'
      exact mem_filter.2 ⟨mem_univ _, h1.1, h2⟩
    · exact (mem_filter.1 h').2.1.2 1 (by rw [one_smul]; exact hρτ)
  obtain ⟨X, hXK, hXd, hXi, hXc, r, hrc, hrm, hrid, hre⟩ :=
    ih _ hlt (rest G K' ρ) rfl (fun τ'' h' => hK' h'.1) (rest_down hdown)
      (rest_inv hinv)
  refine ⟨X, hXK.trans fun τ'' h' => h'.1, hXd, hXi, hXc, r ∘ opush G ρ a,
    hrc.comp (continuous_opush ρ a), fun p hp => hrm (opush_mem hdown hinv haρ hρne hτ' hfr hcof hp),
    fun p hp => ?_, fun g p => ?_⟩
  · have hp' : p ∈ Realization (rest G K' ρ) := ⟨hp.1, hp.2.1, hXK hp.2.2⟩
    simp only [Function.comp_apply]
    rw [opush_eq_self hp.1 hp'.2.2.2, hrid p hp]
  · simp only [Function.comp_apply]
    rw [opush_pAct, hre]

/-- **Equivariant collapse onto a codimension-one subcomplex.** Let `G` act on `K` (faces closed
under nonempty subsets, at most `n + 1` vertices, `n ≥ 1`), freely on the top faces. If every top
face has a free facet or a thin common facet with a top face of smaller measure `h`, then `K`
retracts equivariantly onto an invariant subcomplex with faces of at most `n` vertices. -/
theorem exists_retraction (hdown : ∀ τ ∈ K, ∀ ρ : Finset U, ρ.Nonempty → ρ ⊆ τ → ρ ∈ K)
    (hinv : ∀ (g : G), ∀ τ ∈ K, g • τ ∈ K) : Retracts G K n :=
  retracts_of_subset hn hdim hfree h hstep _ K rfl le_rfl hdown hinv

end Main

/-! ## Full flags in the order complex of a set of faces -/

section Flags

open ComplementDual

variable {V : Type*} [DecidableEq V] {n : ℕ}

/-- The prefix `{e 0, …, e i}` of a sequence. -/
def pre (e : Fin (n + 1) → V) (i : Fin (n + 1)) : Finset V := (Iic i).image e

/-- The chain of prefixes of a sequence. -/
def flag (e : Fin (n + 1) → V) : Finset (Finset V) := univ.image (pre e)

/-- A full flag of `S`: an injective sequence all of whose prefixes lie in `S`. -/
def IsFull (S : Set (Finset V)) (e : Fin (n + 1) → V) : Prop :=
  Function.Injective e ∧ ∀ i, pre e i ∈ S

theorem mem_pre {e : Fin (n + 1) → V} {i : Fin (n + 1)} {x : V} :
    x ∈ pre e i ↔ ∃ j ≤ i, e j = x := by
  simp [pre]

theorem card_pre {e : Fin (n + 1) → V} (he : Function.Injective e) (i : Fin (n + 1)) :
    (pre e i).card = i + 1 := by
  rw [pre, card_image_of_injective _ he, Fin.card_Iic]

theorem pre_mono (e : Fin (n + 1) → V) {i j : Fin (n + 1)} (h : i ≤ j) : pre e i ⊆ pre e j :=
  image_subset_image (Iic_subset_Iic.2 h)

theorem pre_injective {e : Fin (n + 1) → V} (he : Function.Injective e) :
    Function.Injective (pre e) := fun i j h => by
  have := congrArg Finset.card h
  rw [card_pre he, card_pre he] at this
  exact Fin.ext (by omega)

theorem mem_flag {e : Fin (n + 1) → V} {σ : Finset V} : σ ∈ flag e ↔ ∃ i, pre e i = σ := by
  simp [flag]

theorem card_flag {e : Fin (n + 1) → V} (he : Function.Injective e) : (flag e).card = n + 1 := by
  rw [flag, card_image_of_injective _ (pre_injective he), card_univ, Fintype.card_fin]

/-- `pre e i = {e i} ∪ {e j | j < i}`. -/
theorem pre_eq_insert (e : Fin (n + 1) → V) (i : Fin (n + 1)) :
    pre e i = insert (e i) ((Iio i).image e) := by
  rw [pre, ← insert_Iio, image_insert]

theorem flag_mem {S : Set (Finset V)} {e : Fin (n + 1) → V} (he : IsFull S e) :
    flag e ∈ chainCx S := by
  refine ⟨⟨⟨pre e 0, mem_flag.2 ⟨0, rfl⟩⟩, ?_⟩, fun σ hσ => ?_⟩
  · intro σ hσ τ hτ _
    obtain ⟨i, rfl⟩ := mem_flag.1 hσ
    obtain ⟨j, rfl⟩ := mem_flag.1 hτ
    rcases le_total i j with h | h
    · exact Or.inl (pre_mono e h)
    · exact Or.inr (pre_mono e h)
  · obtain ⟨i, rfl⟩ := mem_flag.1 hσ
    exact he.2 i

variable {S : Set (Finset V)} (hS : ∀ σ ∈ S, σ.Nonempty ∧ σ.card ≤ n + 1)

theorem eq_of_card_eq_of_mem {C : Finset (Finset V)} (hC : C ∈ chainCx S) {σ τ : Finset V}
    (hσ : σ ∈ C) (hτ : τ ∈ C) (h : σ.card = τ.card) : σ = τ := by
  by_contra hne
  rcases hC.1.2 hσ hτ hne with h' | h'
  · exact hne (eq_of_subset_of_card_le h' h.ge)
  · exact hne (eq_of_subset_of_card_le h' h.le).symm

include hS in
theorem card_le_of_mem_chainCx {C : Finset (Finset V)} (hC : C ∈ chainCx S) :
    C.card ≤ n + 1 := by
  have hinj : Set.InjOn Finset.card (C : Set (Finset V)) :=
    fun σ hσ τ hτ h => eq_of_card_eq_of_mem hC hσ hτ h
  rw [← card_image_of_injOn hinj]
  calc (C.image Finset.card).card ≤ (Icc 1 (n + 1)).card := by
        refine card_le_card fun m hm => ?_
        obtain ⟨σ, hσ, rfl⟩ := mem_image.1 hm
        have := hS σ (hC.2 σ hσ)
        exact mem_Icc.2 ⟨card_pos.2 this.1, this.2⟩
    _ = n + 1 := by simp

include hS in
/-- A chain of `n + 1` faces has one face of each size `1, …, n + 1`. -/
theorem exists_mem_card_eq {C : Finset (Finset V)} (hC : C ∈ chainCx S) (hCc : C.card = n + 1)
    {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ n + 1) : ∃ σ ∈ C, σ.card = m := by
  have hinj : Set.InjOn Finset.card (C : Set (Finset V)) :=
    fun σ hσ τ hτ h => eq_of_card_eq_of_mem hC hσ hτ h
  have hsub : C.image Finset.card ⊆ Icc 1 (n + 1) := fun m hm => by
    obtain ⟨σ, hσ, rfl⟩ := mem_image.1 hm
    have := hS σ (hC.2 σ hσ)
    exact mem_Icc.2 ⟨card_pos.2 this.1, this.2⟩
  have heq : C.image Finset.card = Icc 1 (n + 1) :=
    eq_of_subset_of_card_le hsub (by rw [card_image_of_injOn hinj, hCc]; simp)
  have : m ∈ C.image Finset.card := heq ▸ mem_Icc.2 ⟨hm1, hm2⟩
  simpa using this

include hS in
/-- **Every top face of `Δ(S)` is the flag of a full flag.** -/
theorem exists_full {C : Finset (Finset V)} (hC : C ∈ chainCx S) (hCc : C.card = n + 1) :
    ∃ e : Fin (n + 1) → V, IsFull S e ∧ flag e = C := by
  have hM : ∀ i : Fin (n + 1), ∃ σ ∈ C, σ.card = i + 1 :=
    fun i => exists_mem_card_eq hS hC hCc (by omega) (by omega)
  choose M hMC hMc using hM
  have hmono : ∀ {i j : Fin (n + 1)}, i ≤ j → M i ⊆ M j := by
    intro i j hij
    by_cases heq : M i = M j
    · rw [heq]
    rcases hC.1.2 (hMC i) (hMC j) heq with h | h
    · exact h
    · have := card_le_card h
      rw [hMc, hMc] at this
      have : i = j := Fin.ext (by have := Fin.le_iff_val_le_val.1 hij; omega)
      subst this
      exact absurd rfl heq
  have hnew : ∀ i : Fin (n + 1), ∃ x ∈ M i, ∀ j < i, x ∉ M j := by
    intro i
    by_cases hi : (i : ℕ) = 0
    · obtain ⟨x, hx⟩ := card_pos.1 (by rw [hMc]; omega : 0 < (M i).card)
      exact ⟨x, hx, fun j hj => absurd (Fin.lt_def.1 hj) (by omega)⟩
    · let j0 : Fin (n + 1) := ⟨i - 1, by omega⟩
      have hss : M j0 ⊂ M i := by
        refine ssubset_of_subset_of_ne (hmono (Fin.le_iff_val_le_val.2 (by simp [j0]))) ?_
        intro h
        have := congrArg Finset.card h
        rw [hMc, hMc] at this
        simp [j0] at this
        omega
      obtain ⟨x, hx, hx'⟩ := exists_of_ssubset hss
      refine ⟨x, hx, fun j hj hxj => hx' (hmono ?_ hxj)⟩
      exact Fin.le_iff_val_le_val.2 (by have := Fin.lt_def.1 hj; simp [j0]; omega)
  choose e he he' using hnew
  have hinj : Function.Injective e := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact he' j i h (hij ▸ he i)
    · exact he' i j h (hij.symm ▸ he j)
  have hpre : ∀ i, pre e i = M i := by
    intro i
    refine eq_of_subset_of_card_le (fun x hx => ?_) (by rw [card_pre hinj, hMc])
    obtain ⟨j, hj, rfl⟩ := mem_pre.1 hx
    exact hmono hj (he j)
  refine ⟨e, ⟨hinj, fun i => hpre i ▸ hC.2 _ (hMC i)⟩, ?_⟩
  ext σ
  rw [mem_flag]
  constructor
  · rintro ⟨i, rfl⟩
    rw [hpre]
    exact hMC i
  · intro hσ
    have h1 := hS σ (hC.2 σ hσ)
    have hc := card_pos.2 h1.1
    refine ⟨⟨σ.card - 1, by omega⟩, ?_⟩
    rw [hpre]
    exact eq_of_card_eq_of_mem hC (hMC _) hσ (by rw [hMc]; simp; omega)

include hS in
/-- **Thin common facets of two flags** that differ only at the level `i`. -/
theorem isThin_of {e e' : Fin (n + 1) → V} (he : IsFull S e)
    (i : Fin (n + 1)) (hagree : ∀ j, j ≠ i → pre e' j = pre e j)
    (hcand : ∀ μ ∈ S, μ.card = i + 1 → (∀ j, j ≠ i → pre e j ⊆ μ ∨ μ ⊆ pre e j) →
      μ = pre e i ∨ μ = pre e' i) :
    IsThin (chainCx S) n (flag e) (flag e') := by
  have hmemρ : ∀ σ, σ ∈ (flag e).erase (pre e i) ↔ ∃ j, j ≠ i ∧ pre e j = σ := by
    intro σ
    rw [mem_erase, mem_flag]
    constructor
    · rintro ⟨hne, j, rfl⟩
      exact ⟨j, fun h => hne (h ▸ rfl), rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨fun h => hj (pre_injective he.1 h), j, rfl⟩
  have hflag' : flag e' = insert (pre e' i) ((flag e).erase (pre e i)) := by
    ext σ
    rw [mem_insert, hmemρ, mem_flag]
    constructor
    · rintro ⟨j, rfl⟩
      by_cases hj : j = i
      · exact Or.inl (hj ▸ rfl)
      · exact Or.inr ⟨j, hj, (hagree j hj).symm⟩
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨i, rfl⟩
      · exact ⟨j, hagree j hj⟩
  refine ⟨(flag e).erase (pre e i), erase_subset _ _, ?_, ?_, ?_⟩
  · rw [hflag']
    exact subset_insert _ _
  · rw [card_erase_of_mem (mem_flag.2 ⟨i, rfl⟩), card_flag he.1]
    rfl
  intro τ hτ hτc hsub
  obtain ⟨μ, hμ, hμc⟩ := exists_mem_card_eq hS hτ hτc (m := i + 1) (by omega) (by omega)
  have hμρ : μ ∉ (flag e).erase (pre e i) := by
    intro h
    obtain ⟨j, hj, rfl⟩ := (hmemρ μ).1 h
    rw [card_pre he.1] at hμc
    exact hj (Fin.ext (by omega))
  have hτeq : τ = insert μ ((flag e).erase (pre e i)) := by
    refine (eq_of_subset_of_card_le (insert_subset hμ hsub) ?_).symm
    rw [card_insert_of_notMem hμρ, card_erase_of_mem (mem_flag.2 ⟨i, rfl⟩), card_flag he.1,
      hτc]
    omega
  have hcomp : ∀ j, j ≠ i → pre e j ⊆ μ ∨ μ ⊆ pre e j := by
    intro j hj
    have hj' : pre e j ∈ τ := hsub ((hmemρ _).2 ⟨j, hj, rfl⟩)
    have hne : pre e j ≠ μ := fun h => hμρ (h ▸ (hmemρ _).2 ⟨j, hj, rfl⟩)
    exact hτ.1.2 hj' hμ hne
  rcases hcand μ (hτ.2 μ hμ) hμc hcomp with h | h
  · left
    rw [hτeq, h, insert_erase (mem_flag.2 ⟨i, rfl⟩)]
  · right
    rw [hτeq, h, hflag']

/-- The faces below level `i` lie in a face `μ` of size `i + 1` comparable with them. -/
theorem image_Iio_subset {e : Fin (n + 1) → V} (he : Function.Injective e) {i : Fin (n + 1)}
    {μ : Finset V} (hμc : μ.card = i + 1) (hcomp : ∀ j, j ≠ i → pre e j ⊆ μ ∨ μ ⊆ pre e j) :
    (Iio i).image e ⊆ μ := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
  have hj' := mem_Iio.1 hj
  rcases hcomp j hj'.ne with h | h
  · exact h (mem_pre.2 ⟨j, le_rfl, rfl⟩)
  · have := card_le_card h
    rw [hμc, card_pre he] at this
    exact absurd (Fin.lt_def.1 hj') (by omega)

/-- A face of size `card B + 1` containing `B` is `B` plus one element. -/
theorem exists_eq_insert {B μ : Finset V} (hB : B ⊆ μ) (hc : μ.card = B.card + 1) :
    ∃ x ∉ B, μ = insert x B := by
  have : (μ \ B).card = 1 := by rw [card_sdiff_of_subset hB]; omega
  obtain ⟨x, hx⟩ := card_eq_one.1 this
  have hxm : x ∈ μ \ B := hx ▸ mem_singleton_self x
  refine ⟨x, (mem_sdiff.1 hxm).2, ?_⟩
  ext y
  by_cases hy : y ∈ B
  · simp [hy, hB hy]
  · have : y ∈ μ ↔ y ∈ μ \ B := by simp [hy]
    rw [this, hx]
    simp [hy]

/-- The successor of a level below the top. -/
def nxt (i : Fin (n + 1)) (hi : (i : ℕ) < n) : Fin (n + 1) := ⟨i + 1, by omega⟩

theorem pre_swap_of_ne {e : Fin (n + 1) → V} {i : Fin (n + 1)} (hi : (i : ℕ) < n)
    {j : Fin (n + 1)} (hj : j ≠ i) : pre (e ∘ Equiv.swap i (nxt i hi)) j = pre e j := by
  have hj' : (j : ℕ) ≠ i := fun h => hj (Fin.ext h)
  ext x
  simp only [mem_pre, Function.comp_apply]
  rcases Nat.lt_or_ge (j : ℕ) i with h | h
  · -- below `i` the swap does nothing
    have hfix : ∀ k : Fin (n + 1), k ≤ j → Equiv.swap i (nxt i hi) k = k := by
      intro k hk
      have hk' := Fin.le_iff_val_le_val.1 hk
      refine Equiv.swap_apply_of_ne_of_ne (fun h' => ?_) (fun h' => ?_)
      · rw [h'] at hk'; omega
      · rw [h'] at hk'; simp [nxt] at hk'; omega
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k, hk, by rw [hfix k hk]⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k, hk, by rw [hfix k hk]⟩
  · -- above `i + 1` the swap permutes the prefix
    have hj2 : (i : ℕ) + 1 ≤ j := by omega
    have hmem : ∀ k : Fin (n + 1), k ≤ j ↔ Equiv.swap i (nxt i hi) k ≤ j := by
      intro k
      rcases eq_or_ne k i with rfl | h1
      · rw [Equiv.swap_apply_left]
        simp only [Fin.le_iff_val_le_val, nxt]
        omega
      rcases eq_or_ne k (nxt i hi) with rfl | h2
      · rw [Equiv.swap_apply_right]
        simp only [Fin.le_iff_val_le_val, nxt]
        omega
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨_, (hmem k).1 hk, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      refine ⟨Equiv.swap i (nxt i hi) k, ?_, by rw [Equiv.swap_apply_self]⟩
      rw [hmem, Equiv.swap_apply_self]
      exact hk

/-- The two candidates at a level below the top: `e i` or `e (i + 1)` added to the lower
prefix. -/
theorem cand_swap {e : Fin (n + 1) → V} (he : Function.Injective e) {i : Fin (n + 1)}
    (hi : (i : ℕ) < n) {μ : Finset V} (hμc : μ.card = i + 1)
    (hcomp : ∀ j, j ≠ i → pre e j ⊆ μ ∨ μ ⊆ pre e j) :
    μ = pre e i ∨ μ = pre (e ∘ Equiv.swap i (nxt i hi)) i := by
  have hB := image_Iio_subset he hμc hcomp
  have hBc : ((Iio i).image e).card = i := by
    rw [card_image_of_injective _ he, Fin.card_Iio]
  obtain ⟨x, hxB, rfl⟩ := exists_eq_insert hB (by rw [hμc, hBc])
  have hi' : nxt i hi ≠ i := fun h => by
    have := congrArg Fin.val h
    simp [nxt] at this
  have hup : insert x ((Iio i).image e) ⊆ pre e (nxt i hi) := by
    rcases hcomp (nxt i hi) hi' with h | h
    · have := card_le_card h
      rw [card_pre he, card_insert_of_notMem hxB, hBc] at this
      simp [nxt] at this
    · exact h
  have hx : x ∈ pre e (nxt i hi) := hup (mem_insert_self _ _)
  obtain ⟨k, hk, rfl⟩ := mem_pre.1 hx
  have hk' : k = i ∨ k = nxt i hi := by
    by_contra hne
    push Not at hne
    have hki : (k : ℕ) < i := by
      have := Fin.le_iff_val_le_val.1 hk
      have h1 : (k : ℕ) ≠ i := fun h => hne.1 (Fin.ext h)
      have h2 : (k : ℕ) ≠ i + 1 := fun h => hne.2 (Fin.ext (by simp [nxt, h]))
      simp [nxt] at this
      omega
    exact hxB (mem_image.2 ⟨k, mem_Iio.2 (Fin.lt_def.2 hki), rfl⟩)
  have hB' : (Iio i).image (e ∘ Equiv.swap i (nxt i hi)) = (Iio i).image e := by
    refine image_congr fun k hk => ?_
    have hk2 := Fin.lt_def.1 (mem_Iio.1 hk)
    simp only [Function.comp_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (fun h => by rw [h] at hk2; omega)
      (fun h => by rw [h] at hk2; simp [nxt] at hk2)]
  rcases hk' with rfl | rfl
  · left
    rw [pre_eq_insert]
  · right
    rw [pre_eq_insert, hB']
    simp

theorem pre_update_of_ne {e : Fin (n + 1) → V} {x : V} {j : Fin (n + 1)} (hj : j ≠ Fin.last n) :
    pre (Function.update e (Fin.last n) x) j = pre e j := by
  refine image_congr fun k hk => ?_
  have hk' : k ≠ Fin.last n := fun h => by
    rw [h, mem_coe, mem_Iic] at hk
    exact hj (le_antisymm (Fin.le_last j) hk)
  exact Function.update_of_ne hk' _ _

/-- The candidates at the top level are the full flags with the last entry changed. -/
theorem cand_last {e : Fin (n + 1) → V} (he : IsFull S e) {μ : Finset V} (hμS : μ ∈ S)
    (hμc : μ.card = n + 1) (hcomp : ∀ j, j ≠ Fin.last n → pre e j ⊆ μ ∨ μ ⊆ pre e j) :
    ∃ y, IsFull S (Function.update e (Fin.last n) y) ∧
      μ = pre (Function.update e (Fin.last n) y) (Fin.last n) := by
  have hB := image_Iio_subset he.1 (i := Fin.last n) (by simpa using hμc) hcomp
  have hBc : ((Iio (Fin.last n)).image e).card = n := by
    rw [card_image_of_injective _ he.1, Fin.card_Iio]
    simp
  obtain ⟨y, hyB, rfl⟩ := exists_eq_insert hB (by rw [hμc, hBc])
  have hB' : (Iio (Fin.last n)).image (Function.update e (Fin.last n) y) =
      (Iio (Fin.last n)).image e := by
    refine image_congr fun k hk => ?_
    exact Function.update_of_ne (mem_Iio.1 hk).ne _ _
  have hpl : pre (Function.update e (Fin.last n) y) (Fin.last n) =
      insert y ((Iio (Fin.last n)).image e) := by
    rw [pre_eq_insert, hB', Function.update_self]
  refine ⟨y, ⟨fun a b hab => ?_, fun j => ?_⟩, hpl.symm⟩
  · by_cases ha : a = Fin.last n <;> by_cases hb : b = Fin.last n
    · rw [ha, hb]
    · subst ha
      rw [Function.update_self, Function.update_of_ne hb] at hab
      exact absurd (mem_image.2 ⟨b, mem_Iio.2 (lt_of_le_of_ne (Fin.le_last b) hb), hab.symm⟩)
        hyB
    · subst hb
      rw [Function.update_self, Function.update_of_ne ha] at hab
      exact absurd (mem_image.2 ⟨a, mem_Iio.2 (lt_of_le_of_ne (Fin.le_last a) ha), hab⟩) hyB
    · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
      exact he.1 hab
  · by_cases hj : j = Fin.last n
    · subst hj
      rw [hpl]
      exact hμS
    · rw [pre_update_of_ne hj]
      exact he.2 j

variable [Fintype V] {G : Type*} [Group G] [Fintype G] [MulAction G V]

include hS in
/-- **Equivariant collapse of `Δ(S)` along full flags.** Let `G` act on `S` (faces of at most
`n + 1` vertices, `n ≥ 1`), freely. Suppose every full flag `e` has `{e 1} ∉ S`, or can be
replaced by a full flag of smaller measure `hs`, either `e` with two consecutive entries
exchanged or `e` with the last entry changed to `x` where `e (last)` and `x` are the only
possible last entries. Then `Δ(S)` retracts equivariantly onto an invariant subcomplex with faces
of at most `n` vertices. -/
theorem exists_retraction_flags (hn : 1 ≤ n)
    (hinv : ∀ (g : G), ∀ σ ∈ S, g • σ ∈ S)
    (hfree : ∀ (g : G), ∀ σ ∈ S, g • σ = σ → g = 1)
    (hs : (Fin (n + 1) → V) → ℕ)
    (hstep : ∀ e, IsFull S e → {e ⟨1, Nat.succ_lt_succ hn⟩} ∉ S ∨
      (∃ i : Fin (n + 1), ∃ hi : (i : ℕ) < n, IsFull S (e ∘ Equiv.swap i (nxt i hi)) ∧
        hs (e ∘ Equiv.swap i (nxt i hi)) < hs e) ∨
      (∃ x, IsFull S (Function.update e (Fin.last n) x) ∧
        (∀ y, IsFull S (Function.update e (Fin.last n) y) → y = e (Fin.last n) ∨ y = x) ∧
        hs (Function.update e (Fin.last n) x) < hs e)) :
    Retracts G (chainCx S) n := by
  classical
  let h : Finset (Finset V) → ℕ := fun C => sInf (hs '' {e | IsFull S e ∧ flag e = C})
  refine exists_retraction hn (fun C hC => card_le_of_mem_chainCx hS hC) ?_ h ?_ ?_ ?_
  · -- freeness on top faces
    intro g C hC hCc hg
    obtain ⟨σ, hσ⟩ := hC.1.1
    have hgσ : g • σ ∈ C := hg ▸ smul_mem_smul_finset hσ
    exact hfree g σ (hC.2 σ hσ)
      (eq_of_card_eq_of_mem hC hgσ hσ (card_smul_finset g σ))
  · -- the measure decreases
    intro C hC hCc
    obtain ⟨e₀, he₀⟩ := exists_full hS hC hCc
    have hne : (hs '' {e | IsFull S e ∧ flag e = C}).Nonempty := ⟨_, e₀, he₀, rfl⟩
    obtain ⟨e, ⟨he, rfl⟩, hem⟩ := Nat.sInf_mem hne
    have hle : ∀ e', IsFull S e' → h (flag e') ≤ hs e' :=
      fun e' he' => Nat.sInf_le ⟨e', ⟨he', rfl⟩, rfl⟩
    have hhe : h (flag e) = hs e := hem.symm
    rcases hstep e he with h1 | ⟨i, hi, he', hlt⟩ | ⟨x, he', hx, hlt⟩
    · left
      have hi : ((⟨0, by omega⟩ : Fin (n + 1)) : ℕ) < n := by simp; omega
      obtain ⟨ρ, h2, h3, h4, h5⟩ := isThin_of (e' := e) hS he (⟨0, by omega⟩ : Fin (n + 1))
        (fun _ _ => rfl) (fun μ hμ hμc hcomp => by
          rcases cand_swap he.1 hi hμc hcomp with h6 | h6
          · exact Or.inl h6
          · exfalso
            apply h1
            rw [h6] at hμ
            convert hμ using 1
            ext y
            simp only [mem_singleton, mem_pre, Function.comp_apply]
            constructor
            · rintro rfl
              refine ⟨⟨0, by omega⟩, le_rfl, ?_⟩
              rw [Equiv.swap_apply_left]
              rfl
            · rintro ⟨k, hk, rfl⟩
              have : k = ⟨0, by omega⟩ := Fin.ext (Nat.le_zero.1 (Fin.le_def.1 hk))
              rw [this, Equiv.swap_apply_left]
              rfl)
      exact ⟨ρ, h2, h4, fun τ hτ hτc hsub => (h5 τ hτ hτc hsub).elim id id⟩
    · right
      refine ⟨_, flag_mem he', card_flag he'.1, isThin_of hS he i
        (fun j hj => pre_swap_of_ne hi hj) (fun μ _ hμc hcomp => cand_swap he.1 hi hμc hcomp),
        lt_of_le_of_lt (hle _ he') (hhe ▸ hlt)⟩
    · right
      refine ⟨_, flag_mem he', card_flag he'.1, isThin_of hS he (Fin.last n)
        (fun j hj => pre_update_of_ne hj) (fun μ hμ hμc hcomp => ?_),
        lt_of_le_of_lt (hle _ he') (hhe ▸ hlt)⟩
      obtain ⟨y, hy, rfl⟩ := cand_last he hμ (by simpa using hμc) hcomp
      rcases hx y hy with rfl | rfl
      · left
        rw [Function.update_eq_self]
      · right
        rfl
  · -- `Δ(S)` is closed under nonempty subsets
    intro C hC D hD hDC
    refine ⟨⟨hD, fun σ hσ τ hτ hne => hC.1.2 (hDC hσ) (hDC hτ) hne⟩, fun σ hσ => hC.2 σ (hDC hσ)⟩
  · -- and invariant
    intro g C hC
    refine ⟨⟨hC.1.1.smul_finset, ?_⟩, fun σ hσ => ?_⟩
    · intro σ hσ τ hτ hne
      obtain ⟨σ', hσ', rfl⟩ := mem_smul_finset.1 hσ
      obtain ⟨τ', hτ', rfl⟩ := mem_smul_finset.1 hτ
      have hne' : σ' ≠ τ' := fun h => hne (h ▸ rfl)
      rcases hC.1.2 hσ' hτ' hne' with h1 | h1
      · exact Or.inl (smul_finset_subset_smul_finset h1)
      · exact Or.inr (smul_finset_subset_smul_finset h1)
    · obtain ⟨σ', hσ', rfl⟩ := mem_smul_finset.1 hσ
      exact hinv g σ' (hC.2 σ' hσ')

end Flags

end TopComb.Collapse
