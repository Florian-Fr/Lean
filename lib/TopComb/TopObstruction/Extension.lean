module

public import TopComb.TopObstruction.Chart
public import TopComb.TopObstruction.Hopf

@[expose] public section

/-!
# Equivariant extension over the top faces

Let a group `G` act on the vertex set `U` of a free complex `K` with faces of at most `m + 2`
vertices, and linearly on a real vector space `V` of dimension `m + 1 ≥ 2` through
`ρ : G →* (V ≃L[ℝ] V)`. An equivariant map `Φ : |K| → V` without zeros on the faces with at most
`m + 1` vertices whose obstruction cochain vanishes on every ordered top face is changed on the
interiors of the top faces into an equivariant map `|K| → V ∖ 0`
(`exists_equivariant_extension`). This is step 2 of the proof of Özaydin's theorem in
arXiv:1605.05141, §3.2.

On a representative `r` of each orbit of top faces the map is extended through the chart
(`exists_extension_of_brouwerDegree_eq_zero`) and transported to the other faces of the orbit by
the unique group element that moves `r` there (`AKS.sig`), as in `AKS.extension_step`.

* `unchart b x p`: the inverse of the chart `chart b x` on the face `x`;
* `chart_unchart`, `unchart_mem_closure`, `unchart_mem_frontier`: the inverse chart identifies the
  closed face with the closed standard simplex, and its proper faces with the frontier.
-/

noncomputable section

open Finset Metric Set TauCeti

namespace TopComb.TopObstruction

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ}
  (b : Module.Basis (Fin (m + 1)) ℝ V)
variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The inverse chart: the point of `V` with barycentric coordinates `p ∘ x`. -/
def unchart (x : Fin (m + 2) → U) (p : U → ℝ) : V :=
  baryInv b fun i => p (x i)

omit [Fintype U] [DecidableEq U] in
theorem continuous_unchart (x : Fin (m + 2) → U) : Continuous (unchart b x) :=
  (continuous_baryInv b).comp (continuous_pi fun i => continuous_apply (x i))

omit [Fintype U] in
theorem continuous_chart [FiniteDimensional ℝ V] (x : Fin (m + 2) → U) :
    Continuous (chart b x) := by
  refine continuous_pi fun u => continuous_finsetSum _ fun i _ => ?_
  by_cases h : x i = u
  · simp only [h, ↓reduceIte]
    exact continuous_bary b i
  · simp only [h, ↓reduceIte]
    exact continuous_const

omit [Fintype U] in
theorem chart_apply_of_injective {x : Fin (m + 2) → U} (hx : Function.Injective x) (z : V)
    (i : Fin (m + 2)) : chart b x z (x i) = bary b z i := by
  simp only [chart]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    exact ite_eq_right fun h => hji (hx h)
  · simp

omit [Fintype U] in
theorem chart_apply_of_forall_ne {x : Fin (m + 2) → U} {u : U} (hu : ∀ i, x i ≠ u) (z : V) :
    chart b x z u = 0 := by
  simp [chart, hu]

theorem sum_chart (x : Fin (m + 2) → U) (z : V) : ∑ u, chart b x z u = 1 := by
  simp only [chart]
  rw [Finset.sum_comm]
  simp [sum_bary]

theorem sum_comp_of_injective {x : Fin (m + 2) → U} (hx : Function.Injective x) {q : U → ℝ}
    (hq : ∀ u, (∀ i, x i ≠ u) → q u = 0) : ∑ i, q (x i) = ∑ u, q u := by
  rw [← Finset.sum_image (s := univ) (g := x) (fun i _ j _ h => hx h)]
  refine Finset.sum_subset (subset_univ _) fun u _ hu => hq u fun i hi => hu ?_
  exact mem_image.2 ⟨i, mem_univ _, hi⟩

/-- The inverse chart is a right inverse of the chart on the face. -/
theorem chart_unchart {x : Fin (m + 2) → U} (hx : Function.Injective x) {q : U → ℝ}
    (hq : ∀ u, (∀ i, x i ≠ u) → q u = 0) (hq1 : ∑ u, q u = 1) :
    chart b x (unchart b x q) = q := by
  funext u
  by_cases hu : ∃ i, x i = u
  · obtain ⟨i, rfl⟩ := hu
    rw [chart_apply_of_injective b hx, unchart,
      bary_baryInv b (by rw [sum_comp_of_injective hx hq]; exact hq1)]
  · push Not at hu
    rw [chart_apply_of_forall_ne b hu, hq u hu]

theorem bary_unchart {x : Fin (m + 2) → U} (hx : Function.Injective x) {q : U → ℝ}
    (hq : ∀ u, (∀ i, x i ≠ u) → q u = 0) (hq1 : ∑ u, q u = 1) :
    bary b (unchart b x q) = fun i => q (x i) :=
  bary_baryInv b (by rw [sum_comp_of_injective hx hq]; exact hq1)

theorem unchart_mem_closure [FiniteDimensional ℝ V] {x : Fin (m + 2) → U}
    (hx : Function.Injective x) {q : U → ℝ} (hq : ∀ u, (∀ i, x i ≠ u) → q u = 0)
    (hq1 : ∑ u, q u = 1) (hq0 : ∀ u, 0 ≤ q u) : unchart b x q ∈ closure (simplexInt b) := by
  refine subset_closure_simplexInt b fun i => ?_
  rw [bary_unchart b hx hq hq1]
  exact hq0 _

theorem unchart_mem_frontier [FiniteDimensional ℝ V] {x : Fin (m + 2) → U}
    (hx : Function.Injective x) {q : U → ℝ} (hq : ∀ u, (∀ i, x i ≠ u) → q u = 0)
    (hq1 : ∑ u, q u = 1) (hq0 : ∀ u, 0 ≤ q u) {i : Fin (m + 2)} (hi : q (x i) = 0) :
    unchart b x q ∈ frontier (simplexInt b) := by
  rw [(isOpen_simplexInt b).frontier_eq]
  refine ⟨unchart_mem_closure b hx hq hq1 hq0, fun h => ?_⟩
  have h' : 0 < q (x i) := by simpa [bary_unchart b hx hq hq1] using h i
  rw [hi] at h'
  exact lt_irrefl _ h'

omit [DecidableEq U] in
theorem pAct_mem_face {G : Type*} [Group G] [MulAction G U] (g : G) {c : Finset U}
    {p : U → ℝ} (hp : p ∈ AKS.face c) : AKS.pAct g p ∈ AKS.face (AKS.fAct g c) := by
  refine ⟨fun u => hp.1 _, by rw [AKS.sum_pAct]; exact hp.2.1, fun u hu => ?_⟩
  rw [AKS.mem_fAct] at hu
  exact hp.2.2 _ hu

omit [Fintype U] [DecidableEq U] in
theorem fAct_sig_inv_eq_rep {G : Type*} [Group G] [MulAction G U] (c : Finset U) :
    AKS.fAct (AKS.sig G c)⁻¹ c = AKS.rep G c := by
  have h := AKS.fAct_inv_fAct (AKS.sig G c) (AKS.rep G c)
  rwa [AKS.fAct_sig_rep] at h

/-! ## The extension -/

variable {G : Type*} [Group G] [MulAction G U] {V' : Type} [NormedAddCommGroup V']
  [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] (b' : Module.Basis (Fin (m + 1)) ℝ V')

/-- **Equivariant extension over the top faces** when the obstruction cochain vanishes. -/
theorem exists_equivariant_extension (hm : 1 ≤ m) {K : Set (Finset U)} (hK : AKS.FreeCx G K)
    (hdim : ∀ c ∈ K, c.card ≤ m + 2) (ρ : G →* (V' ≃L[ℝ] V')) {Φ : (U → ℝ) → V'}
    (hΦc : ContinuousOn Φ (Realization K))
    (hΦ0 : ∀ p ∈ Realization K, (supp p).card ≤ m + 1 → Φ p ≠ 0)
    (hΦe : ∀ (g : G), ∀ p ∈ Realization K, Φ (AKS.pAct g p) = ρ g (Φ p))
    (hobs : ∀ c ∈ K, ∀ x : Fin (m + 2) → U, Function.Injective x →
      (∀ u, u ∈ c ↔ ∃ i, x i = u) → obs b' Φ x = 0) :
    ∃ Ψ : (U → ℝ) → V', ContinuousOn Ψ (Realization K) ∧ (∀ p ∈ Realization K, Ψ p ≠ 0) ∧
      ∀ (g : G), ∀ p ∈ Realization K, Ψ (AKS.pAct g p) = ρ g (Ψ p) := by
  classical
  rcases isEmpty_or_nonempty U with hU | hU
  · have hempty : Realization K = ∅ := by
      ext p
      simp [Realization]
    refine ⟨fun _ => 0, by rw [hempty]; exact continuousOn_empty _, by simp [hempty],
      by simp [hempty]⟩
  have hfin : Module.finrank ℝ V' = m + 1 := by
    rw [Module.finrank_eq_card_basis b', Fintype.card_fin]
  have hρmul : ∀ (g h : G) (v : V'), ρ g (ρ h v) = ρ (g * h) v := by
    intro g h v
    rw [map_mul]
    rfl
  have hρone : ∀ v : V', ρ 1 v = v := by
    intro v
    rw [map_one]
    rfl
  -- enumerations of the faces with `m + 2` vertices
  have henum_ex : ∀ c : Finset U, c.card = m + 2 → ∃ x : Fin (m + 2) → U,
      Function.Injective x ∧ ∀ u, u ∈ c ↔ ∃ i, x i = u := by
    intro c hc
    refine ⟨fun i => (c.equivFin.symm (Fin.cast hc.symm i) : U), ?_, ?_⟩
    · intro i j h
      have h' := Subtype.ext h
      simpa using h'
    · intro u
      constructor
      · intro hu
        exact ⟨Fin.cast hc (c.equivFin ⟨u, hu⟩), by simp⟩
      · rintro ⟨i, rfl⟩
        exact (c.equivFin.symm _).2
  choose! enum henum_inj henum_mem using henum_ex
  -- the chart of a face of `K` lands in the realization; its frontier in the skeleton
  have hreal : ∀ r ∈ K, ∀ (hr : r.card = m + 2), ∀ z ∈ closure (simplexInt b'),
      chart b' (enum r) z ∈ Realization K := by
    intro r hr hcard z hz
    have hb := closure_simplexInt_subset b' hz
    have hsub : supp (chart b' (enum r) z) ⊆ r := by
      intro u hu
      rw [mem_supp] at hu
      by_contra hur
      exact hu (chart_apply_of_forall_ne b' (fun i hi => hur ((henum_mem r hcard u).2 ⟨i, hi⟩)) z)
    refine ⟨fun u => Finset.sum_nonneg fun i _ => ?_, sum_chart b' _ z,
      hK.down r hr _ hsub (AKS.supp_nonempty_of_sum (sum_chart b' _ z))⟩
    split_ifs
    · exact hb i
    · exact le_rfl
  have hskel : ∀ r : Finset U, ∀ (hr : r.card = m + 2), ∀ z ∈ frontier (simplexInt b'),
      (supp (chart b' (enum r) z)).card ≤ m + 1 := by
    intro r hcard z hz
    obtain ⟨-, i, hi⟩ := frontier_simplexInt_subset b' hz
    have hsub : supp (chart b' (enum r) z) ⊆ r.erase (enum r i) := by
      intro u hu
      rw [mem_supp] at hu
      have hur : u ∈ r := by
        by_contra hur
        exact hu (chart_apply_of_forall_ne b'
          (fun j hj => hur ((henum_mem r hcard u).2 ⟨j, hj⟩)) z)
      refine mem_erase.2 ⟨fun h => hu ?_, hur⟩
      rw [h, chart_apply_of_injective b' (henum_inj r hcard), hi]
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem ((henum_mem r hcard _).2 ⟨i, rfl⟩), hcard] at this
    omega
  -- the extension on a top face
  have hext : ∀ r ∈ K, r.card = m + 2 → ∃ e : V' → V', ContinuousOn e (closure (simplexInt b')) ∧
      (∀ z ∈ closure (simplexInt b'), e z ≠ 0) ∧
      ∀ z ∈ frontier (simplexInt b'), e z = Φ (chart b' (enum r) z) := by
    intro r hr hcard
    exact exists_extension_of_brouwerDegree_eq_zero (by omega) (isOpen_simplexInt b')
      (convex_simplexInt b') ⟨0, zero_mem_simplexInt b'⟩ (isBounded_simplexInt b')
      (hΦc.comp (continuous_chart b' _).continuousOn (hreal r hr hcard))
      (fun z hz => hΦ0 _ (hreal r hr hcard z (frontier_subset_closure hz)) (hskel r hcard z hz))
      (hobs r hr _ (henum_inj r hcard) (henum_mem r hcard))
  choose! ext hext_c hext_0 hext_F using hext
  -- representatives
  have hrep : ∀ c ∈ K, AKS.rep G c ∈ K ∧ (AKS.rep G c).card = c.card := by
    intro c hc
    have h1 : AKS.fAct (AKS.sig G c)⁻¹ c = AKS.rep G c := fAct_sig_inv_eq_rep c
    rw [← h1, AKS.card_fAct]
    exact ⟨hK.inv _ c hc, rfl⟩
  -- the face map on a top face `c`
  let Ψc : Finset U → (U → ℝ) → V' := fun c p =>
    ρ (AKS.sig G c) (ext (AKS.rep G c)
      (unchart b' (enum (AKS.rep G c)) (AKS.pAct (AKS.sig G c)⁻¹ p)))
  let Ψ : (U → ℝ) → V' := fun p => if (supp p).card ≤ m + 1 then Φ p else Ψc (supp p) p
  -- facts on a top face
  have hface : ∀ c ∈ K, c.card = m + 2 → ∀ p ∈ AKS.face c,
      let q := AKS.pAct (AKS.sig G c)⁻¹ p
      q ∈ AKS.face (AKS.rep G c) ∧
        (∀ u, (∀ i, enum (AKS.rep G c) i ≠ u) → q u = 0) ∧ ∑ u, q u = 1 ∧ ∀ u, 0 ≤ q u := by
    intro c hc hcard p hp
    have hq := pAct_mem_face (AKS.sig G c)⁻¹ hp
    rw [fAct_sig_inv_eq_rep] at hq
    have hrc : (AKS.rep G c).card = m + 2 := by rw [(hrep c hc).2, hcard]
    refine ⟨hq, fun u hu => hq.2.2 u fun hur => ?_, hq.2.1, hq.1⟩
    obtain ⟨i, hi⟩ := (henum_mem _ hrc u).1 hur
    exact hu i hi
  have hcont_face : ∀ c ∈ K, c.card = m + 2 → ContinuousOn (Ψc c) (AKS.face c) := by
    intro c hc hcard
    have hrc : (AKS.rep G c).card = m + 2 := by rw [(hrep c hc).2, hcard]
    have hpc : Continuous (AKS.pAct (U := U) (AKS.sig G c)⁻¹) :=
      continuous_pi fun u => continuous_apply _
    refine (ρ (AKS.sig G c)).continuous.comp_continuousOn
      ((hext_c _ (hrep c hc).1 hrc).comp ((continuous_unchart b' _).comp hpc).continuousOn
        fun p hp => ?_)
    obtain ⟨_, hq0, hq1, hqn⟩ := hface c hc hcard p hp
    exact unchart_mem_closure b' (henum_inj _ hrc) hq0 hq1 hqn
  -- on the boundary of a top face the face map is `Φ`
  have hagree : ∀ c ∈ K, c.card = m + 2 → ∀ p ∈ AKS.face c, supp p ≠ c → Ψc c p = Φ p := by
    intro c hc hcard p hp hne
    have hrc : (AKS.rep G c).card = m + 2 := by rw [(hrep c hc).2, hcard]
    obtain ⟨hqf, hq0, hq1, hqn⟩ := hface c hc hcard p hp
    set q := AKS.pAct (AKS.sig G c)⁻¹ p with hqdef
    have hpK : p ∈ Realization K :=
      ⟨hp.1, hp.2.1, hK.down c hc _ (AKS.supp_subset_of_mem_face hp)
        (AKS.supp_nonempty_of_sum hp.2.1)⟩
    -- a vertex of the representative where `q` vanishes
    obtain ⟨u, huc, hpu⟩ : ∃ u ∈ c, p u = 0 := by
      by_contra hcon
      push Not at hcon
      exact hne (Finset.Subset.antisymm (AKS.supp_subset_of_mem_face hp)
        fun u hu => mem_supp.2 (hcon u hu))
    obtain ⟨i, hi⟩ := (henum_mem _ hrc ((AKS.sig G c)⁻¹ • u)).1 (by
      rw [← fAct_sig_inv_eq_rep, AKS.mem_fAct, inv_inv, smul_inv_smul]
      exact huc)
    have hqi : q (enum (AKS.rep G c) i) = 0 := by
      rw [hi, hqdef, AKS.pAct, inv_inv, smul_inv_smul]
      exact hpu
    have hfr := unchart_mem_frontier b' (henum_inj _ hrc) hq0 hq1 hqn hqi
    simp only [Ψc]
    rw [hext_F _ (hrep c hc).1 hrc _ hfr, chart_unchart b' (henum_inj _ hrc) hq0 hq1, hqdef,
      hΦe _ p hpK, hρmul, mul_inv_cancel, hρone]
  refine ⟨Ψ, ?_, ?_, ?_⟩
  · -- continuity: the skeleton and the top faces are finitely many closed pieces
    let ι := Option {c : Finset U // c ∈ K ∧ c.card = m + 2}
    let A : ι → Set (U → ℝ) := fun i => match i with
      | none => Realization (AKS.skel K (m + 1))
      | some c => AKS.face c.1
    have hRK : Realization K = Realization (AKS.skel K (m + 2)) := by
      ext p
      exact ⟨fun hp => ⟨hp.1, hp.2.1, hp.2.2, hdim _ hp.2.2⟩,
        fun hp => ⟨hp.1, hp.2.1, hp.2.2.1⟩⟩
    have hU' : Realization K = ⋃ i, A i := by
      rw [hRK]
      ext p
      rw [AKS.mem_realization_succ_iff hK, mem_iUnion]
      constructor
      · rintro (hp | ⟨c, hc, hcard, hp⟩)
        · exact ⟨none, hp⟩
        · exact ⟨some ⟨c, hc, hcard⟩, hp⟩
      · rintro ⟨none | ⟨c, hc, hcard⟩, hp⟩
        · exact Or.inl hp
        · exact Or.inr ⟨c, hc, hcard, hp⟩
    rw [hU']
    refine (locallyFinite_of_finite A).continuousOn_iUnion (fun i => ?_) (fun i => ?_)
    · rcases i with _ | c
      · exact AKS.isClosed_realization_skel hK _
      · exact AKS.isClosed_face _
    · rcases i with _ | ⟨c, hc, hcard⟩
      · have hsub : Realization (AKS.skel K (m + 1)) ⊆ Realization K :=
          fun p (hp : p ∈ Realization (AKS.skel K (m + 1))) => ⟨hp.1, hp.2.1, hp.2.2.1⟩
        refine (hΦc.mono hsub).congr fun p (hp : p ∈ Realization (AKS.skel K (m + 1))) => ?_
        exact ite_eq_left hp.2.2.2
      · refine (hcont_face c hc hcard).congr fun p hp => ?_
        by_cases hs : supp p = c
        · have : ¬ (supp p).card ≤ m + 1 := by rw [hs, hcard]; omega
          simp only [Ψ, ite_eq_right this, hs]
        · have hlt : (supp p).card ≤ m + 1 := by
            have := Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.2 ⟨AKS.supp_subset_of_mem_face hp, hs⟩)
            omega
          simp only [Ψ, ite_eq_left hlt]
          exact (hagree c hc hcard p hp hs).symm
  · intro p hp
    by_cases hs : (supp p).card ≤ m + 1
    · simp only [Ψ, ite_eq_left hs]
      exact hΦ0 p hp hs
    · simp only [Ψ, ite_eq_right hs, Ψc]
      have hc := hp.2.2
      have hcard : (supp p).card = m + 2 := by have := hdim _ hc; omega
      have hrc : (AKS.rep G (supp p)).card = m + 2 := by rw [(hrep _ hc).2, hcard]
      obtain ⟨_, hq0, hq1, hqn⟩ := hface _ hc hcard p (AKS.mem_face_supp hp.1 hp.2.1)
      intro h0
      exact hext_0 _ (hrep _ hc).1 hrc _ (unchart_mem_closure b' (henum_inj _ hrc) hq0 hq1 hqn)
        ((ρ _).map_eq_zero_iff.1 h0)
  · intro g p hp
    have hsupp := AKS.supp_pAct g p
    by_cases hs : (supp p).card ≤ m + 1
    · have hs' : (supp (AKS.pAct g p)).card ≤ m + 1 := by rw [hsupp, AKS.card_fAct]; exact hs
      simp only [Ψ, ite_eq_left hs, ite_eq_left hs']
      exact hΦe g p hp
    · have hs' : ¬ (supp (AKS.pAct g p)).card ≤ m + 1 := by rw [hsupp, AKS.card_fAct]; exact hs
      simp only [Ψ, ite_eq_right hs, ite_eq_right hs', Ψc]
      have hc := hp.2.2
      rw [hsupp, AKS.rep_fAct, AKS.sig_fAct hK g hc, ← hρmul, ← AKS.pAct_mul, mul_inv_rev,
        mul_assoc, inv_mul_cancel, mul_one]

end TopComb.TopObstruction
