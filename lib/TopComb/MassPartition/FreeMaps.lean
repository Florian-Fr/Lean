module

public import TopComb.MassPartition.Spine
public import TopComb.TopObstruction.Cohomological
public import TopComb.Smith.EdgeCondition
public import TopComb.Smith.CupProduct

@[expose] public section

/-!
# `W_k`-maps `Z_{d,k} → S(U_k^{⊕j})` for `dk ≤ (2^k − 1) j`

The codimension-one spine `X` of `N = Δ(T ∖ L)` (`MassPartition/Spine.lean`) has faces of at most
`dk` vertices, so for `dk ≤ (2^k − 1) j = dim U_k^{⊕j}` the cohomology `H^{dim U}(X/W_k; ℤ)`
vanishes for dimension reasons and every face has at most `dim U` vertices; the primary
obstruction theory of `TopObstruction/Cohomological.lean` gives a `W_k`-map `|X| → U ∖ 0`, and
`Z_{d,k} → |N| → |X|` (`freeMap`, the spine retraction) completes it.

* `Collapse.toCx`: a set of faces closed under nonempty subsets as a simplicial complex on its
  vertices, with `Collapse.res_mem` for realizations;
* `exists_wkMap_of_le`: for `d ≥ 1`, `k ≥ 2`, `j ≥ 1` and `dk ≤ (2^k − 1) j` there is a
  continuous `W_k`-map `Z_{d,k} → S(U_k^{⊕j})`.

The action of `W_k` on the spine is regular by the edge condition: an element moving a face of
`T` inside a chain of faces fixes it, as `W_k` acts on `Cell d k` by order automorphisms of finite
order. This is the case `dk ≤ (2^k − 1) j` of Theorem 6.1 of arXiv:1502.02975 (Section 6).
-/

noncomputable section

open Finset TopComb.AKS TopComb.ComplementDual TopComb.Collapse TopComb.SphereDegree Classical
  Pointwise

namespace TopComb.Collapse

variable {U : Type*}

/-- The vertices of a set of faces. -/
abbrev Vert (X : Set (Finset U)) := {u : U // {u} ∈ X}

variable {X : Set (Finset U)} (hX : ∀ τ ∈ X, ∀ ρ : Finset U, ρ.Nonempty → ρ ⊆ τ → ρ ∈ X)

/-- A set of faces closed under nonempty subsets as a simplicial complex on its vertices. -/
def toCx : AbstractSimplicialComplex (Vert X) where
  faces := {s | s.Nonempty ∧ s.map (Function.Embedding.subtype _) ∈ X}
  isRelLowerSet_faces := fun {_} hs =>
    ⟨hs.1, fun {_} hts ht => ⟨ht, hX _ hs.2 _ (ht.map) (map_subset_map.2 hts)⟩⟩
  singleton_mem v := ⟨singleton_nonempty _, by simpa using v.2⟩

/-- Restriction of a vector to the vertices. -/
def res (X : Set (Finset U)) (p : U → ℝ) : Vert X → ℝ := fun v => p v.1

theorem continuous_res : Continuous (res X) := continuous_pi fun v => continuous_apply v.1

include hX in
theorem res_mem [Fintype U] {p : U → ℝ} (hp : p ∈ Realization X) :
    res X p ∈ Realization (TopObstruction.faceSet (toCx hX)) := by
  obtain ⟨h0, h1, hs⟩ := hp
  have hv : ∀ u ∈ supp p, {u} ∈ X := fun u hu =>
    hX _ hs _ (singleton_nonempty u) (singleton_subset_iff.2 hu)
  have hmap : (supp (res X p)).map (Function.Embedding.subtype _) = supp p := by
    ext u
    simp only [mem_map, Function.Embedding.coe_subtype, mem_supp, res]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hv
    · intro hu
      exact ⟨⟨u, hv u (mem_supp.2 hu)⟩, hu, rfl⟩
  have hsum : ∑ v, res X p v = 1 := by
    rw [← h1, ← sum_filter_of_ne (p := fun u => {u} ∈ X) (s := univ) (f := p)
      fun u _ hu => hv u (mem_supp.2 hu)]
    exact (sum_subtype _ (by simp) p).symm
  refine ⟨fun v => h0 v.1, hsum, supp_nonempty_of_sum hsum, ?_⟩
  rw [hmap]
  exact hs

variable [DecidableEq U] {G : Type*} [Group G] [MulAction G U]
  (hXi : ∀ (g : G), ∀ τ ∈ X, g • τ ∈ X)

/-- The action on the vertices of an invariant set of faces. -/
@[instance_reducible]
def vertAction : MulAction G (Vert X) where
  smul g v := ⟨g • v.1, by
    have := hXi g _ v.2
    rwa [smul_finset_singleton] at this⟩
  one_smul v := Subtype.ext (one_smul G v.1)
  mul_smul g h v := Subtype.ext (mul_smul g h v.1)

theorem res_pAct (g : G) (p : U → ℝ) :
    letI := vertAction hXi
    res X (pAct g p) = pAct g (res X p) := rfl

theorem isSimplicialAction_toCx :
    letI := vertAction hXi
    (toCx hX).IsSimplicialAction G := by
  let _ := vertAction hXi
  refine ⟨fun g s hs => ⟨hs.1.map, ?_⟩⟩
  have : (s.map ⟨(g • ·), MulAction.injective g⟩).map (Function.Embedding.subtype _) =
      g • s.map (Function.Embedding.subtype _) := by
    ext u
    simp only [mem_map, Function.Embedding.coe_subtype, Function.Embedding.coeFn_mk,
      mem_smul_finset]
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨v.1, ⟨v, hv, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨g • v, ⟨v, hv, rfl⟩, rfl⟩
  rw [this]
  exact hXi g _ hs.2

end TopComb.Collapse

namespace TopComb.MassPartition

open Spine

variable {d k : ℕ}

/-- An element comparable with its translate is fixed. -/
theorem smul_eq_of_le {g : Wk k} {c : Cell d k} (h : c ≤ g • c) : g • c = c := by
  have hmono : ∀ n : ℕ, g ^ n • c ≤ g ^ (n + 1) • c := by
    intro n
    induction n with
    | zero => simpa using h
    | succ n ih =>
      have := smul_le_smul g ih
      rwa [← mul_smul, ← mul_smul, ← pow_succ', ← pow_succ'] at this
  have hle : ∀ n : ℕ, g • c ≤ g ^ (n + 1) • c := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => exact ih.trans (hmono (n + 1))
  have := hle (Fintype.card (Wk k) - 1)
  rw [Nat.sub_add_cancel Fintype.card_pos, pow_card_eq_one, one_smul] at this
  exact le_antisymm this h

/-- An element moving a vertex of a chain of `T` inside the chain fixes it. -/
theorem smul_eq_of_mem {σ : Finset (Cell d k)} (hσ : σ ∈ tri d k) {g : Wk k} {c : Cell d k}
    (hc : c ∈ σ) (hgc : g • c ∈ σ) : g • c = c := by
  by_cases heq : c = g • c
  · exact heq.symm
  rcases hσ.1.2 hc hgc heq with h | h
  · exact smul_eq_of_le h
  · have h' : c ≤ g⁻¹ • c := by simpa using smul_le_smul g⁻¹ h
    have := smul_eq_of_le h'
    rw [inv_smul_eq_iff] at this
    exact this.symm

theorem smul_finset_eq {g : Wk k} {σ : Finset (Cell d k)} (h : ∀ c ∈ σ, g • c = c) :
    g • σ = σ := by
  ext c
  rw [mem_smul_finset]
  constructor
  · rintro ⟨c', hc', rfl⟩
    rw [h c' hc']
    exact hc'
  · intro hc
    exact ⟨c, hc, h c hc⟩

/-- **The edge condition** for invariant subcomplexes of `Δ(T ∖ L)`. -/
theorem edgeCondition_toCx {X : Set (Finset (Finset (Cell d k)))}
    (hXK : X ⊆ chainCx (freeS d k))
    (hXd : ∀ τ ∈ X, ∀ ρ, ρ.Nonempty → ρ ⊆ τ → ρ ∈ X)
    (hXi : ∀ (g : Wk k), ∀ τ ∈ X, g • τ ∈ X) :
    letI := vertAction hXi
    letI := isSimplicialAction_toCx hXd hXi
    Smith.EdgeCondition (toCx hXd) (Wk k) := by
  let _ := vertAction hXi
  -- two vertices of a face are comparable faces of `T`
  have hcomp : ∀ s ∈ toCx hXd, ∀ u ∈ s, ∀ v ∈ s, u.1 ⊆ v.1 ∨ v.1 ⊆ u.1 := by
    intro s hs u hu v hv
    by_cases huv : u.1 = v.1
    · exact Or.inl huv.le
    exact (hXK hs.2).1.2 (mem_map_of_mem _ hu) (mem_map_of_mem _ hv) huv
  have htri : ∀ v : Vert X, v.1 ∈ tri d k := fun v => ((hXK v.2).2 v.1 (mem_singleton_self _)).1
  intro g u v ⟨s, hs, hus, hvs⟩ ⟨t, ht, hut, hvt⟩
  have hgu : (g • u).1 = g • u.1 := rfl
  have hcard : (g • u.1).card = u.1.card := card_smul_finset g u.1
  rcases le_or_gt u.1.card v.1.card with hle | hlt
  · -- `u` and `g u` lie in `v`
    have h1 : u.1 ⊆ v.1 := by
      rcases hcomp s hs u hus v hvs with h | h
      · exact h
      · exact (eq_of_subset_of_card_le h hle).symm.le
    have h2 : g • u.1 ⊆ v.1 := by
      rcases hcomp t ht _ hut v hvt with h | h
      · rwa [hgu] at h
      · rw [hgu] at h
        exact (eq_of_subset_of_card_le h (by rw [hcard]; exact hle)).symm.le
    left
    apply Subtype.ext
    rw [hgu]
    exact smul_finset_eq fun c hc =>
      smul_eq_of_mem (htri v) (h1 hc) (h2 (smul_mem_smul_finset hc))
  · -- `v` lies in `u` and in `g u`
    have h1 : v.1 ⊆ u.1 := by
      rcases hcomp s hs u hus v hvs with h | h
      · exact absurd (card_le_card h) (not_le.2 hlt)
      · exact h
    have h2 : v.1 ⊆ g • u.1 := by
      rcases hcomp t ht _ hut v hvt with h | h
      · rw [hgu] at h
        exact absurd (card_le_card h) (not_le.2 (by rw [hcard]; exact hlt))
      · rwa [hgu] at h
    right
    apply Subtype.ext
    change g • v.1 = v.1
    refine smul_finset_eq fun c hc => ?_
    have hc' : g⁻¹ • c ∈ u.1 := by
      have := h2 hc
      rw [mem_smul_finset] at this
      obtain ⟨c', hc', rfl⟩ := this
      rwa [inv_smul_smul]
    have := smul_eq_of_mem (htri u) (h1 hc) (by simpa using hc')
    rw [inv_smul_eq_iff] at this
    exact this.symm

theorem norm_wkTest {j : ℕ} (g : Wk k) (v : testSpace j k) : ‖wkTest j k g v‖ = ‖v‖ := by
  rw [← Submodule.norm_coe, ← Submodule.norm_coe, coe_wkTest_apply, norm_tgtLin]

/-- **`W_k`-maps `Z_{d,k} → S(U_k^{⊕j})` for `dk ≤ (2^k − 1) j`**: for `d ≥ 1`, `k ≥ 2` and
`j ≥ 1` with `dk ≤ (2^k − 1) j`, there is a continuous `W_k`-equivariant map from the free
configuration space `Z_{d,k}` to the unit sphere of `U_k^{⊕j}`. -/
theorem exists_wkMap_of_le (hd : 1 ≤ d) (hk : 2 ≤ k) {j : ℕ} (hj : 1 ≤ j)
    (hw : d * k ≤ (2 ^ k - 1) * j) :
    ∃ f : (Fin k → Examples.Sphere d) → testSpace j k, ContinuousOn f (freeConfig d k) ∧
      Set.MapsTo f (freeConfig d k) (Metric.sphere 0 1) ∧
      ∀ (g : Wk k), ∀ x ∈ freeConfig d k, f (wkAct g x) = wkTest j k g (f x) := by
  have : NeZero k := ⟨by omega⟩
  have : NeZero j := ⟨by omega⟩
  obtain ⟨X, hXK, hXd, hXi, hXc, r, hrc, hrm, -, hre⟩ := exists_spine hd hk
  let _ := vertAction hXi
  have := isSimplicialAction_toCx hXd hXi
  have : Smith.IsRegularAction (toCx hXd) (Wk k) :=
    Smith.isRegularAction_of_edgeCondition (edgeCondition_toCx hXK hXd hXi)
  let _ := Smith.orbitQuotientLinearOrder (Wk k) (Vert X)
  have h3 : 3 ≤ 2 ^ k - 1 := by
    have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  have hw1 : 3 ≤ (2 ^ k - 1) * j := le_trans (by omega) (Nat.mul_le_mul h3 hj)
  have hfin : Module.finrank ℝ (testSpace j k) = (2 ^ k - 1) * j := by
    rw [(fact_finrank_testSpace j k).out]
    omega
  have hfree : ∀ (g : Wk k) (v : Vert X), g • v = v → g = 1 := fun g v h =>
    eq_one_of_smul_eq ((hXK v.2).2 v.1 (mem_singleton_self _)) (congrArg Subtype.val h)
  have hcard : ∀ s ∈ toCx hXd, s.card ≤ d * k := fun s hs => by
    have := hXc _ hs.2
    rwa [card_map] at this
  have hdk : 1 ≤ d * k := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hq : ∀ s ∈ (toCx hXd).quotient (Wk k), s.card ≤ d * k - 1 + 1 := fun s hs =>
    (Smith.card_le_of_mem_quotient (G := Wk k) hcard s hs).trans (by omega)
  obtain ⟨F, hFc, hF0, hFe⟩ := TopObstruction.exists_equivariant_ne_zero_of_subsingleton
    (toCx hXd) hfree (V := testSpace j k) (by omega) (wkTest j k)
    (fun s hs => (hcard s hs).trans (by omega))
    (fun ⟨s, hs, hsc⟩ => absurd (hcard s hs) (by omega))
    ⟨fun a b => (Smith.relCohomology_eq_zero_of_dimLE hq (by omega) a).trans
      (Smith.relCohomology_eq_zero_of_dimLE hq (by omega) b).symm⟩
  let Φ : (Fin k → Examples.Sphere d) → testSpace j k := fun x => F (res X (r (freeMap d k x)))
  have hmem : ∀ x ∈ freeConfig d k,
      res X (r (freeMap d k x)) ∈ Realization (TopObstruction.faceSet (toCx hXd)) :=
    fun x hx => res_mem hXd (hrm (freeMap_mem hx))
  have hΦc : ContinuousOn Φ (freeConfig d k) :=
    hFc.comp ((continuous_res.comp hrc).comp_continuousOn continuousOn_freeMap) hmem
  have hΦ0 : ∀ x ∈ freeConfig d k, ‖Φ x‖ ≠ 0 := fun x hx => norm_ne_zero_iff.2 (hF0 _ (hmem x hx))
  have hΦe : ∀ (g : Wk k), ∀ x ∈ freeConfig d k, Φ (wkAct g x) = wkTest j k g (Φ x) := by
    intro g x hx
    simp only [Φ]
    rw [freeMap_wkAct, hre, res_pAct hXi]
    exact hFe g _ (hmem x hx)
  refine ⟨fun x => ‖Φ x‖⁻¹ • Φ x, (hΦc.norm.inv₀ hΦ0).smul hΦc, fun x hx => ?_,
    fun g x hx => ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hΦ0 x hx)]
  · change ‖Φ (wkAct g x)‖⁻¹ • Φ (wkAct g x) = wkTest j k g (‖Φ x‖⁻¹ • Φ x)
    rw [hΦe g x hx, norm_wkTest, map_smul]

end TopComb.MassPartition
