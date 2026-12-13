module

public import GeodesicComplexity.Defs
public import GeodesicComplexity.Pruning
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.MetricSpace.Sequences

@[expose] public section

/-!
# Theorem 2.1: a lower bound for geodesic complexity from embedded simplices

`theorem_2_1_card`: if families `𝓕_i` (`k₀ ≤ i ≤ k`) of embedded `i`-simplices in `X × X` satisfy
hypotheses (a), (b) and (c)(i)–(iii) of the paper, then every partition of `X × X` into sets with
geodesic motion planning rules has at least `k - k₀ + 1` parts. `theorem_2_1` is the printed form
`GC(X) ≥ k - k₀`.

The proof follows the paper's induction. The paper's nested sequences `(p_s, q_s)` are replaced
by sets `S_a` (`a = i - k₀`) in which every point of `S_a` lies in the closure of `S_{a+1}`, and
its passage to subsequences by `exists_subchain_closure`.
-/

open Set Filter Topology

namespace GeodesicComplexity

section GMPRLemmas

variable {X : Type*} [MetricSpace X] {E : Set (X × X)}

/-- The geodesic of a GMPR at `π G` is `G` whenever `G` is in the closure of the range. -/
lemma GMPR.eq_of_mem_closure (Γ : GMPR X E) {G : GX X} (hG : G ∈ closure (range Γ))
    (hE : π G ∈ E) : Γ ⟨π G, hE⟩ = G := by
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hG
  choose e he using hu
  have hπ : Tendsto (fun n => (e n : X × X)) atTop (𝓝 (π G)) := by
    have := (continuous_π.tendsto G).comp hlim
    refine this.congr fun n => ?_
    simp only [Function.comp_apply, ← he n, GMPR.π_apply]
  have he' : Tendsto e atTop (𝓝 ⟨π G, hE⟩) := tendsto_subtype_rng.mpr hπ
  have h1 : Tendsto (fun n => Γ (e n)) atTop (𝓝 (Γ ⟨π G, hE⟩)) :=
    (Γ.continuous.tendsto _).comp he'
  have h2 : Tendsto (fun n => Γ (e n)) atTop (𝓝 G) := by simpa only [he] using hlim
  exact tendsto_nhds_unique h1 h2

/-- If `y ∈ E` is in the closure of `A ⊆ E`, then `Γ y` is a limit of geodesics with endpoints
in `A`. -/
lemma GMPR.mem_closure_preimage (Γ : GMPR X E) {A : Set (X × X)} (hA : A ⊆ E) {y : X × X}
    (hy : y ∈ E) (hyA : y ∈ closure A) : Γ ⟨y, hy⟩ ∈ closure (π ⁻¹' A) := by
  have hmem : (⟨y, hy⟩ : E) ∈ closure {z : E | (z : X × X) ∈ A} := by
    rw [closure_subtype]
    refine closure_mono ?_ hyA
    intro z hz
    exact ⟨⟨z, hA hz⟩, hz, rfl⟩
  refine map_mem_closure Γ.continuous hmem fun z hz => ?_
  simpa [mem_preimage] using hz

lemma GMPR.apply_eq_of_extends {Γ : GMPR X E} {G : GX X} (h : Γ.Extends {G}) {x : X × X}
    (hx : x ∈ E) (hxG : π G = x) : Γ ⟨x, hx⟩ = G := by
  subst hxG
  obtain ⟨_, h'⟩ := h G rfl
  exact h'

end GMPRLemmas

namespace Theorem21

/-! The induction of the proof of Theorem 2.1. -/

variable {X : Type*} [MetricSpace X] {m : ℕ} {E : Fin m → Set (X × X)}

/-- The state of the induction in the proof of Theorem 2.1 after `n + 1` steps (levels
`a = 0, …, n`, of dimensions `k₀ + a`). Level `a` has the image `R a` of the chosen simplex, its
relative interior `I a`, the image `Gm a` of the chosen GMPR on `R a`, the part `E (ℓ a)` of the
partition, and the approximating points `S a`. -/
structure Stage (σ : ∀ j, GMPR X (E j)) (𝓕 : ∀ i, Set (EmbSimplex X i)) (k₀ n : ℕ) where
  R : ℕ → Set (X × X)
  I : ℕ → Set (X × X)
  Gm : ℕ → Set (GX X)
  ℓ : ℕ → Fin m
  S : ℕ → Set (X × X)
  F : EmbSimplex X (k₀ + n)
  hF : F ∈ 𝓕 (k₀ + n)
  Γ : GMPR X (range F)
  hR : R n = range F
  hI : I n = relint F
  hGm : Gm n = range Γ
  hSI : ∀ a ≤ n, S a ⊆ I a
  hSE : ∀ a ≤ n, S a ⊆ E (ℓ a)
  hσ : ∀ a ≤ n, ∀ x (hx : x ∈ E (ℓ a)), x ∈ S a → σ (ℓ a) ⟨x, hx⟩ ∈ Gm a
  hπ : ∀ a ≤ n, ∀ G ∈ Gm a, π G ∈ R a
  hIR : ∀ a ≤ n, I a ⊆ R a
  hRmono : ∀ a b, a ≤ b → b ≤ n → R a ⊆ R b
  hRcl : ∀ a < n, R a ⊆ closure (I (a + 1))
  hS0 : (S 0).Nonempty
  hSch : ∀ a < n, S a ⊆ closure (S (a + 1))
  hdisj : ∀ a b, a < b → b ≤ n → Disjoint (Gm a) (closure (π ⁻¹' I b))
  hℓ : ∀ a b, a < b → b ≤ n → ℓ a ≠ ℓ b

variable (σ : ∀ j, GMPR X (E j)) (𝓕 : ∀ i, Set (EmbSimplex X i))

omit [MetricSpace X] in
lemma exists_part (hE : IsPartition E) (x : X × X) : ∃ j, x ∈ E j := by
  have : x ∈ ⋃ j, E j := hE.2 ▸ mem_univ x
  exact mem_iUnion.mp this

/-- The base case of the induction. -/
lemma stage_zero {k₀ : ℕ} (hE : IsPartition E) (ha : (𝓕 k₀).Nonempty)
    (hb : ∀ F ∈ 𝓕 k₀, ∀ γ : GX X, π γ ∈ relint F → ∃ Γ : GMPR X (range F), Γ.Extends {γ}) :
    Nonempty (Stage σ 𝓕 k₀ 0) := by
  obtain ⟨F, hF⟩ := ha
  obtain ⟨x, hx⟩ := relint_nonempty F
  obtain ⟨ℓ₀, hℓ₀⟩ := exists_part hE x
  set G := σ ℓ₀ ⟨x, hℓ₀⟩
  have hπG : π G = x := (σ ℓ₀).π_apply _
  obtain ⟨Γ, hΓ⟩ := hb F hF G (hπG ▸ hx)
  have hΓx : Γ ⟨x, relint_subset_range F hx⟩ = G := GMPR.apply_eq_of_extends hΓ _ hπG
  refine ⟨{
      R := fun _ => range F, I := fun _ => relint F, Gm := fun _ => range Γ,
      ℓ := fun _ => ℓ₀, S := fun _ => {x}, F := F, hF := hF, Γ := Γ, hR := rfl, hI := rfl,
      hGm := rfl, hSI := ?_, hSE := ?_, hσ := ?_, hπ := ?_, hIR := ?_, hRmono := ?_,
      hRcl := ?_, hS0 := ?_, hSch := ?_, hdisj := ?_, hℓ := ?_ }⟩
  · intro a _ y hy
    rw [mem_singleton_iff.mp hy]
    exact hx
  · intro a _ y hy
    rw [mem_singleton_iff.mp hy]
    exact hℓ₀
  · rintro a _ y hy rfl
    exact ⟨_, hΓx⟩
  · rintro a _ _ ⟨e, rfl⟩
    rw [GMPR.π_apply]
    exact e.2
  · exact fun a _ => relint_subset_range F
  · exact fun _ _ _ _ => subset_rfl
  · exact fun a ha => absurd ha (Nat.not_lt_zero a)
  · exact singleton_nonempty x
  · exact fun a ha => absurd ha (Nat.not_lt_zero a)
  · exact fun a b hab hb => absurd (hab.trans_le hb) (Nat.not_lt_zero a)
  · exact fun a b hab hb => absurd (hab.trans_le hb) (Nat.not_lt_zero a)

omit [MetricSpace X] in
lemma update_succ_of_le {β : Type*} {n : ℕ} (f : ℕ → β) (v : β) (a : ℕ) (ha : a ≤ n) :
    Function.update f (n + 1) v a = f a :=
  Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ_of_le ha)) _ _

/-- The induction step. -/
lemma stage_succ {k₀ n : ℕ} (hE : IsPartition E) (st : Stage σ 𝓕 k₀ n)
    (hb : ∀ F ∈ 𝓕 (k₀ + n + 1), ∀ γ : GX X, π γ ∈ relint F →
      ∃ Γ : GMPR X (range F), Γ.Extends {γ})
    (hc : ∃ F' ∈ 𝓕 (k₀ + n + 1), IsFace st.F F' ∧
      Disjoint (range st.Γ) (closure (π ⁻¹' relint F')) ∧ Finite (GMPR X (range F'))) :
    Nonempty (Stage σ 𝓕 k₀ (n + 1)) := by
  obtain ⟨F', hF', hface, hsep, hfin⟩ := hc
  -- Every geodesic over `relint F'` lies in the range of one of finitely many GMPRs.
  have hcover : π ⁻¹' relint F' ⊆ ⋃ Γ' : GMPR X (range F'), range Γ' := by
    intro G hG
    obtain ⟨Γ', hΓ'⟩ := hb F' hF' G hG
    obtain ⟨h, h'⟩ := hΓ' G rfl
    exact mem_iUnion.mpr ⟨Γ', _, h'⟩
  have hRn : st.R n ⊆ range F' := st.hR ▸ hface.range_subset
  -- `(2)_emb` for the new level.
  have hdisj_new : ∀ a ≤ n, Disjoint (st.Gm a) (closure (π ⁻¹' relint F')) := by
    intro a ha
    rcases ha.lt_or_eq with ha | rfl
    · rw [Set.disjoint_left]
      intro G hGa hGcl
      have hcl := closure_mono hcover hGcl
      rw [closure_iUnion_of_finite] at hcl
      obtain ⟨Γ', hΓ'⟩ := mem_iUnion.mp hcl
      have hya : π G ∈ st.R a := st.hπ a ha.le G hGa
      have hyF' : π G ∈ range F' := hRn (st.hRmono a n ha.le le_rfl hya)
      have hΓG := Γ'.eq_of_mem_closure hΓ' hyF'
      have hIa : st.I (a + 1) ⊆ range F' := fun z hz =>
        hRn (st.hRmono (a + 1) n ha le_rfl (st.hIR (a + 1) ha hz))
      have := Γ'.mem_closure_preimage hIa hyF' (st.hRcl a ha hya)
      rw [hΓG] at this
      exact Set.disjoint_left.mp (st.hdisj a (a + 1) (Nat.lt_succ_self a) ha) hGa this
    · rw [st.hGm]
      exact hsep
  -- Color the points of `relint F'` by a part of the partition and a GMPR on `range F'`.
  set P : X × X → Fin m × GMPR X (range F') → Prop := fun x c =>
    ∃ hx : x ∈ E c.1, ∃ hr : x ∈ range F', c.2 ⟨x, hr⟩ = σ c.1 ⟨x, hx⟩
  set T : ℕ → Set (X × X) := Function.update st.S (n + 1) (relint F')
  have hT : ∀ a ≤ n, T a = st.S a := fun a ha =>
    Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ_of_le ha)) _ _
  have hTn : T (n + 1) = relint F' := Function.update_self _ _ _
  have hT0 : (T 0).Nonempty := by rw [hT 0 (Nat.zero_le n)]; exact st.hS0
  have hTch : ∀ a < n + 1, T a ⊆ closure (T (a + 1)) := by
    intro a ha
    rcases (Nat.lt_succ_iff.mp ha).lt_or_eq with ha | rfl
    · rw [hT a ha.le, hT (a + 1) ha]
      exact st.hSch a ha
    · rw [hT a le_rfl, hTn]
      refine (st.hSI a le_rfl).trans ((st.hIR a le_rfl).trans ?_)
      rw [st.hR]
      exact hface.range_subset_closure_relint
  have hTP : ∀ x ∈ T (n + 1), ∃ c, P x c := by
    intro x hx
    rw [hTn] at hx
    obtain ⟨j, hj⟩ := exists_part hE x
    have hπG : π (σ j ⟨x, hj⟩) = x := (σ j).π_apply _
    obtain ⟨Γ', hΓ'⟩ := hb F' hF' _ (hπG ▸ hx)
    exact ⟨(j, Γ'), hj, relint_subset_range F' hx,
      GMPR.apply_eq_of_extends hΓ' _ hπG⟩
  obtain ⟨⟨ℓn, Γn⟩, S', hS'T, hS'0, hS'ch, hS'top⟩ :=
    exists_subchain_closure T (n + 1) hT0 hTch P hTP
  have hS'S : ∀ a ≤ n, S' a ⊆ st.S a := fun a ha => hT a ha ▸ hS'T a
  have hS'n : S' (n + 1) ⊆ relint F' := hTn ▸ hS'T (n + 1)
  -- The new part differs from the old ones.
  have hℓ_new : ∀ a ≤ n, st.ℓ a ≠ ℓn := by
    intro a ha hEq
    obtain ⟨r, hr⟩ := chain_nonempty S' hS'0 hS'ch (Nat.le_succ_of_le ha)
    have hrE : r ∈ E (st.ℓ a) := st.hSE a ha (hS'S a ha hr)
    have hrcl : r ∈ closure (S' (n + 1)) :=
      chain_subset_closure S' hS'ch (Nat.le_succ_of_le ha) le_rfl hr
    have hsub : S' (n + 1) ⊆ E (st.ℓ a) := fun z hz => hEq ▸ (hS'top z hz).1
    have h1 := (σ (st.ℓ a)).mem_closure_preimage hsub hrE hrcl
    have h2 := st.hσ a ha r hrE (hS'S a ha hr)
    exact Set.disjoint_left.mp (hdisj_new a ha) h2
      (closure_mono (preimage_mono hS'n) h1)
  refine ⟨{
      R := Function.update st.R (n + 1) (range F'),
      I := Function.update st.I (n + 1) (relint F'),
      Gm := Function.update st.Gm (n + 1) (range Γn),
      ℓ := Function.update st.ℓ (n + 1) ℓn, S := S', F := F', hF := hF', Γ := Γn,
      hR := Function.update_self _ _ _, hI := Function.update_self _ _ _,
      hGm := Function.update_self _ _ _, hS0 := hS'0, hSch := hS'ch, hSI := ?_, hSE := ?_,
      hσ := ?_, hπ := ?_, hIR := ?_, hRmono := ?_, hRcl := ?_, hdisj := ?_, hℓ := ?_ }⟩
  · intro a ha
    rcases (Nat.le_succ_iff.mp ha) with ha | rfl
    · rw [update_succ_of_le _ _ _ ha]
      exact (hS'S a ha).trans (st.hSI a ha)
    · rw [Function.update_self]
      exact hS'n
  · intro a ha
    rcases (Nat.le_succ_iff.mp ha) with ha | rfl
    · rw [update_succ_of_le _ _ _ ha]
      exact (hS'S a ha).trans (st.hSE a ha)
    · rw [Function.update_self]
      exact fun z hz => (hS'top z hz).1
  · intro a ha
    rcases (Nat.le_succ_iff.mp ha) with ha | rfl
    · rw [update_succ_of_le st.ℓ ℓn a ha, update_succ_of_le st.Gm _ a ha]
      intro x hx hxS
      exact st.hσ a ha x hx (hS'S a ha hxS)
    · rw [Function.update_self, Function.update_self]
      intro x hx hxS
      obtain ⟨_, hr, hΓ⟩ := hS'top x hxS
      exact ⟨_, hΓ⟩
  · intro a ha G hG
    rcases (Nat.le_succ_iff.mp ha) with ha | rfl
    · rw [update_succ_of_le _ _ _ ha] at hG ⊢
      exact st.hπ a ha G hG
    · rw [Function.update_self] at hG ⊢
      obtain ⟨e, rfl⟩ := hG
      rw [GMPR.π_apply]
      exact e.2
  · intro a ha
    rcases (Nat.le_succ_iff.mp ha) with ha | rfl
    · rw [update_succ_of_le _ _ _ ha, update_succ_of_le _ _ _ ha]
      exact st.hIR a ha
    · rw [Function.update_self, Function.update_self]
      exact relint_subset_range F'
  · intro a b hab hb
    rcases (Nat.le_succ_iff.mp hb) with hb | rfl
    · rw [update_succ_of_le _ _ _ hb, update_succ_of_le _ _ _ (hab.trans hb)]
      exact st.hRmono a b hab hb
    · rw [Function.update_self]
      rcases (Nat.le_succ_iff.mp hab) with hab | rfl
      · rw [update_succ_of_le _ _ _ hab]
        exact (st.hRmono a n hab le_rfl).trans hRn
      · rw [Function.update_self]
  · intro a ha
    rcases (Nat.lt_succ_iff.mp ha).lt_or_eq with ha | rfl
    · rw [update_succ_of_le _ _ _ ha.le, update_succ_of_le _ _ _ ha]
      exact st.hRcl a ha
    · rw [update_succ_of_le _ _ _ le_rfl, Function.update_self, st.hR]
      exact hface.range_subset_closure_relint
  · intro a b hab hb
    rcases (Nat.le_succ_iff.mp hb) with hb | rfl
    · rw [update_succ_of_le _ _ _ hb, update_succ_of_le _ _ _ (hab.le.trans hb)]
      exact st.hdisj a b hab hb
    · rw [Function.update_self, update_succ_of_le _ _ _ (Nat.lt_succ_iff.mp hab)]
      exact hdisj_new a (Nat.lt_succ_iff.mp hab)
  · intro a b hab hb
    rcases (Nat.le_succ_iff.mp hb) with hb | rfl
    · rw [update_succ_of_le _ _ _ hb, update_succ_of_le _ _ _ (hab.le.trans hb)]
      exact st.hℓ a b hab hb
    · rw [Function.update_self, update_succ_of_le _ _ _ (Nat.lt_succ_iff.mp hab)]
      exact hℓ_new a (Nat.lt_succ_iff.mp hab)

end Theorem21

open Theorem21

/-- **Theorem 2.1**, planner form. Let `k₀ < k` and, for `k₀ ≤ i ≤ k`, let `𝓕 i` be a nonempty
family of embeddings `Δ_i ↪ X × X` (hypothesis (a)) such that
(b) for `F ∈ 𝓕 i`, every geodesic with endpoints in `relint F` extends to a GMPR on `F(Δ_i)`;
(c) for `k₀ ≤ i < k`, `F ∈ 𝓕 i` and every GMPR `Γ` on `F(Δ_i)`, there is `F' ∈ 𝓕 (i + 1)` with
(i) `F` a face of `F'`, (ii) `Γ(F(Δ_i))` disjoint from the closure of `π⁻¹(relint F')` in `GX`,
and (iii) only finitely many GMPRs on `F'(Δ_{i+1})`.
Then every partition of `X × X` into sets with GMPRs has at least `k - k₀ + 1` parts. -/
theorem theorem_2_1_card {X : Type*} [MetricSpace X] {k₀ k : ℕ} (hk : k₀ < k)
    (𝓕 : ∀ i, Set (EmbSimplex X i)) (ha : ∀ i ∈ Icc k₀ k, (𝓕 i).Nonempty)
    (hb : ∀ i ∈ Icc k₀ k, ∀ F ∈ 𝓕 i, ∀ γ : GX X, π γ ∈ relint F →
      ∃ Γ : GMPR X (range F), Γ.Extends {γ})
    (hc : ∀ i, k₀ ≤ i → i < k → ∀ F ∈ 𝓕 i, ∀ Γ : GMPR X (range F), ∃ F' ∈ 𝓕 (i + 1),
      IsFace F F' ∧ Disjoint (range Γ) (closure (π ⁻¹' relint F')) ∧
        Finite (GMPR X (range F')))
    {m : ℕ} (E : Fin m → Set (X × X)) (hE : IsPartition E) (σ : ∀ j, GMPR X (E j)) :
    k - k₀ + 1 ≤ m := by
  have hstage : ∀ n, k₀ + n ≤ k → Nonempty (Stage σ 𝓕 k₀ n) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact stage_zero σ 𝓕 hE (ha k₀ ⟨le_rfl, hk.le⟩) (hb k₀ ⟨le_rfl, hk.le⟩)
    | succ n ih =>
      intro hn
      obtain ⟨st⟩ := ih (by omega)
      exact stage_succ σ 𝓕 hE st (hb (k₀ + n + 1) ⟨by omega, by omega⟩)
        (hc (k₀ + n) (by omega) (by omega) st.F st.hF st.Γ)
  obtain ⟨st⟩ := hstage (k - k₀) (by omega)
  have hinj : Function.Injective fun a : Fin (k - k₀ + 1) => st.ℓ a := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact st.hℓ a b h (Nat.lt_succ_iff.mp b.2) hab
    · exact st.hℓ b a h (Nat.lt_succ_iff.mp a.2) hab.symm
  simpa using Fintype.card_le_of_injective _ hinj

/-- **Theorem 2.1** as printed: under hypotheses (a)–(c), `GC(X) ≥ k - k₀`. -/
theorem theorem_2_1 {X : Type*} [MetricSpace X] {k₀ k : ℕ} (hk : k₀ < k)
    (𝓕 : ∀ i, Set (EmbSimplex X i)) (ha : ∀ i ∈ Icc k₀ k, (𝓕 i).Nonempty)
    (hb : ∀ i ∈ Icc k₀ k, ∀ F ∈ 𝓕 i, ∀ γ : GX X, π γ ∈ relint F →
      ∃ Γ : GMPR X (range F), Γ.Extends {γ})
    (hc : ∀ i, k₀ ≤ i → i < k → ∀ F ∈ 𝓕 i, ∀ Γ : GMPR X (range F), ∃ F' ∈ 𝓕 (i + 1),
      IsFace F F' ∧ Disjoint (range Γ) (closure (π ⁻¹' relint F')) ∧
        Finite (GMPR X (range F'))) :
    ((k - k₀ : ℕ) : ℕ∞) ≤ GC X := by
  refine le_iInf₂ fun n ⟨E, hE, _, hσ⟩ => ?_
  have := theorem_2_1_card hk 𝓕 ha hb hc E hE fun j => (hσ j).some
  exact_mod_cast Nat.le_of_succ_le_succ this

end GeodesicComplexity
