module

public import AdmissiblePrescribable.Obstruction.GenericValues

@[expose] public section

/-!
# Regular zeros of the interpolation

The carrier `carrier q t x` of a point is the set of lattice points of positive weight. It is
affinely independent (`affineIndependent_carrier`). On `Π` it has no two points of one orbit
(`orbitFree_carrier`). If the carriers of the points of a region lie in an affine slab
`E(V)` with a linear left inverse `F`, they have at most `dim V + 1` points (`card_le_of_affine`).
Then:
* `Hint_ne_zero_of_linInd`: the interpolation has no zero where the values on the carrier are
  linearly independent;
* `isRegZ_Hint`: in a slab of dimension `n` (values in `ℝⁿ`), if the values on carriers of at most
  `n` points are linearly independent and on carriers of `n + 1` points affinely independent, the
  zeros of `Hint ∘ E` are regular: near a zero the carrier is constant, the weights are the
  barycentric coordinates, and `Hint ∘ E` is an affine isomorphism.
-/

noncomputable section

open Finset Topology Filter

namespace AdmissiblePrescribable

namespace Obstruction

variable {r N q : ℕ}

/-! ### Carriers -/

/-- The lattice points of positive weight at `(t, x)`. -/
def carrier (q : ℕ) (t : ℝ) (x : Fin r → Fin (N + 1) → ℝ) : Finset (Fin (r * N + 1) → ℤ) :=
  (PLat r N q).filter fun c => 0 < Ψ q c t x

theorem mem_carrier {t : ℝ} {x : Fin r → Fin (N + 1) → ℝ} {c : Fin (r * N + 1) → ℤ} :
    c ∈ carrier q t x ↔ c ∈ PLat r N q ∧ 0 < Ψ q c t x := mem_filter

theorem Hint_eq_sum_carrier {M : Type*} [AddCommGroup M] [Module ℝ M] (q : ℕ)
    (Y : (Fin (r * N + 1) → ℤ) → M) (t : ℝ) (x : Fin r → Fin (N + 1) → ℝ) :
    Hint q Y t x = ∑ c ∈ carrier q t x, Ψ q c t x • Y c := by
  rw [Hint, carrier, sum_filter_of_ne]
  intro c _ hc
  exact lt_of_le_of_ne (Ψ_nonneg q c t x) fun h => hc (by rw [← h, zero_smul])

theorem sum_carrier_Ψ {t : ℝ} {x : Fin r → Fin (N + 1) → ℝ} (hd : InDom t x) :
    ∑ c ∈ carrier q t x, Ψ q c t x = 1 := by
  rw [carrier, sum_filter_of_ne fun c _ hc => lt_of_le_of_ne (Ψ_nonneg q c t x) (Ne.symm hc),
    sum_Ψ hd]

theorem sum_carrier_Ψ_smul_lpt (hq : 0 < q) {t : ℝ} {x : Fin r → Fin (N + 1) → ℝ}
    (hd : InDom t x) : ∑ c ∈ carrier q t x, Ψ q c t x • lpt q c = (t, x) := by
  rw [carrier, sum_filter_of_ne fun c _ hc => lt_of_le_of_ne (Ψ_nonneg q c t x)
    fun h => hc (by rw [← h, zero_smul]), sum_Ψ_smul_lpt hq hd]

/-- **The carrier is affinely independent.** -/
theorem affineIndependent_carrier (hq : 0 < q) (t : ℝ) (x : Fin r → Fin (N + 1) → ℝ) :
    AffineIndependent ℝ fun c : carrier q t x => lpt q (c : Fin (r * N + 1) → ℤ) := by
  have hj : ∀ c : carrier q t x, ∃ j : Fin (r * N + 1 + 1),
      (c : Fin (r * N + 1) → ℤ) = Kuhn.vtx (pco q t x) j := by
    intro c
    obtain ⟨j, hj, hc, -⟩ := exists_vtx_of_Ψ_pos (mem_carrier.1 c.2).2
    exact ⟨⟨j, by omega⟩, hc⟩
  choose f hf using hj
  have hinj : Function.Injective f := fun c c' h => Subtype.ext (by rw [hf c, hf c', h])
  have := (affineIndependent_lpt_vtx hq t x).comp_embedding ⟨f, hinj⟩
  convert this using 1
  funext c
  simp [hf c]

theorem carrier_face (hq : 0 < q) {t : ℝ} {x : Fin r → Fin (N + 1) → ℝ} (hd : InDom t x)
    {c : Fin (r * N + 1) → ℤ} (hc : c ∈ carrier q t x) (k : Fin r) :
    (lpt q c).2 k ∈ face (supp (x k)) :=
  pt_blk_mem_face hq hd (mem_carrier.1 hc).2 k

theorem ltime_carrier_zero {x : Fin r → Fin (N + 1) → ℝ} {c : Fin (r * N + 1) → ℤ}
    (hc : c ∈ carrier q 0 x) : ltime q c = 0 := by
  simp [ltime, time_eq_zero (mem_carrier.1 hc).2]

theorem ltime_carrier_one (hq : 0 < q) {x : Fin r → Fin (N + 1) → ℝ}
    {c : Fin (r * N + 1) → ℤ} (hc : c ∈ carrier q 1 x) : ltime q c = 1 := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  simp [ltime, time_eq_m (mem_carrier.1 hc).2, hq']

theorem ltime_mem_Icc (hq : 0 < q) {c : Fin (r * N + 1) → ℤ} (hc : c ∈ PLat r N q) :
    0 ≤ ltime q c ∧ ltime q c ≤ 1 := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨⟨h0, h1⟩, -⟩ := mem_PLat.1 hc
  refine ⟨div_nonneg (by exact_mod_cast h0) hq'.le, (div_le_one hq').2 (by exact_mod_cast h1)⟩

/-- **On `Π`, the carrier has no two points of one orbit.** -/
theorem orbitFree_carrier {m : ℕ} (hq : 0 < q) {K : Cx N} {dd : Fin (m + 1) → ℕ} {t : ℝ}
    {x : Fin (m + 1) → Fin (N + 1) → ℝ} (hx : x ∈ PiK K dd) (ht : 0 ≤ t ∧ t ≤ 1) :
    OrbitFree (carrier q t x) := by
  intro c hc c' hc' π h
  by_contra hπ
  obtain ⟨k, hk⟩ : ∃ k, π.symm k ≠ k := by
    by_contra hall
    push Not at hall
    exact hπ (Equiv.ext fun k => by
      have := hall (π k)
      rw [Equiv.symm_apply_apply] at this
      exact this.symm)
  have hd : InDom t x := ⟨ht, fun i => hx.1.1 i⟩
  have h1 := carrier_face hq hd hc' k
  have h2 := carrier_face hq hd hc (π.symm k)
  have heq : (lpt q c').2 k = (lpt q c).2 (π.symm k) := by
    rw [← h, lpt_lact]
    rfl
  rw [heq] at h1
  obtain ⟨v, hv⟩ := supp_nonempty_of_mem_Simplex h1.1
  exact disjoint_left.1 (hx.1.2.1 (π.symm k) k hk) (h2.2 hv) (h1.2 hv)

/-! ### The number of points of a carrier -/

/-- **A carrier in an affine slab `E(V)` has at most `dim V + 1` points.** -/
theorem card_le_of_affine {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (hq : 0 < q) {t : ℝ} {x : Fin r → Fin (N + 1) → ℝ}
    (E : V →ᵃ[ℝ] ℝ × (Fin r → Fin (N + 1) → ℝ)) (F : ℝ × (Fin r → Fin (N + 1) → ℝ) →ₗ[ℝ] V)
    (hEF : ∀ c ∈ carrier q t x, E (F (lpt q c)) = lpt q c) :
    #(carrier q t x) ≤ Module.finrank ℝ V + 1 := by
  have hai : AffineIndependent ℝ fun c : carrier q t x => F (lpt q c) := by
    refine AffineIndependent.of_comp E ?_
    convert affineIndependent_carrier hq t x using 1
    funext c
    exact hEF c c.2
  have h1 := hai.card_le_finrank_succ
  rw [Fintype.card_coe] at h1
  have h2 := Submodule.finrank_le
    (vectorSpan ℝ (Set.range fun c : carrier q t x => F (lpt q c)))
  omega

/-! ### No zeros on carriers with independent values -/

theorem Hint_ne_zero_of_linInd {M : Type*} [AddCommGroup M] [Module ℝ M]
    {Y : (Fin (r * N + 1) → ℤ) → M} {t : ℝ} {x : Fin r → Fin (N + 1) → ℝ} (hd : InDom t x)
    (hli : LinearIndependent ℝ fun c : carrier q t x => Y c) : Hint q Y t x ≠ 0 := by
  intro h0
  have h0' : ∑ c : carrier q t x, Ψ q c t x • Y c = 0 := by
    rw [Finset.sum_coe_sort (carrier q t x) (fun c => Ψ q c t x • Y c), ← Hint_eq_sum_carrier]
    exact h0
  have hz := Fintype.linearIndependent_iff.1 hli _ h0'
  have h1 : ∑ c : carrier q t x, Ψ q c t x = 1 := by
    rw [Finset.sum_coe_sort (carrier q t x) (fun c => Ψ q c t x)]
    exact sum_carrier_Ψ hd
  simp [hz] at h1

/-! ### Regular zeros -/

/-- **Regular zeros.** In a slab `E(ℝⁿ)` with linear left inverse `F`, with independent values on
the carriers, the zeros of `Hint ∘ E` in an open set `Ω` are regular. -/
theorem isRegZ_Hint {n : ℕ} (hq : 0 < q) {Y : (Fin (r * N + 1) → ℤ) → Fin n → ℝ}
    (E : (Fin n → ℝ) →ᵃ[ℝ] ℝ × (Fin r → Fin (N + 1) → ℝ))
    (F : ℝ × (Fin r → Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (hFE : ∀ s, F (E s) = s)
    {Ω : Set (Fin n → ℝ)} (hΩ : IsOpen Ω) (hdom : ∀ s ∈ Ω, InDom (E s).1 (E s).2)
    (hEF : ∀ s ∈ Ω, ∀ c ∈ carrier q (E s).1 (E s).2, E (F (lpt q c)) = lpt q c)
    (hli : ∀ s ∈ Ω, #(carrier q (E s).1 (E s).2) ≤ n →
      LinearIndependent ℝ fun c : carrier q (E s).1 (E s).2 => Y c)
    (hai : ∀ s ∈ Ω, #(carrier q (E s).1 (E s).2) = n + 1 →
      AffineIndependent ℝ fun c : carrier q (E s).1 (E s).2 => Y c) :
    IsRegZ (fun s => Hint q Y (E s).1 (E s).2) Ω := by
  intro s hs h0
  set S := carrier q (E s).1 (E s).2 with hSdef
  have hcardle : ∀ s' ∈ Ω, #(carrier q (E s').1 (E s').2) ≤ n + 1 := fun s' hs' => by
    have := card_le_of_affine hq E F (hEF s' hs')
    rwa [Module.finrank_fin_fun] at this
  have hcard : #S = n + 1 := by
    by_contra hne
    have hle := hcardle s hs
    rw [← hSdef] at hle
    exact Hint_ne_zero_of_linInd (hdom s hs) (hli s hs (by rw [← hSdef]; omega)) h0
  have hEc : Continuous E := E.continuous_of_finiteDimensional
  have hpos : ∀ᶠ s' in 𝓝 s, s' ∈ Ω ∧ ∀ c ∈ S, 0 < Ψ q c (E s').1 (E s').2 := by
    refine (hΩ.eventually_mem hs).and ?_
    rw [Filter.eventually_all_finset]
    intro c hc
    exact (((continuous_Ψ q c).comp hEc).tendsto s).eventually_const_lt (mem_carrier.1 hc).2
  have hcar : ∀ᶠ s' in 𝓝 s, carrier q (E s').1 (E s').2 = S := by
    filter_upwards [hpos] with s' ⟨hs', hp⟩
    have hsub : S ⊆ carrier q (E s').1 (E s').2 :=
      fun c hc => mem_carrier.2 ⟨(mem_carrier.1 hc).1, hp c hc⟩
    exact (eq_of_subset_of_card_le hsub (by rw [hcard]; exact hcardle s' hs')).symm
  -- the barycentric coordinates of the carrier
  set u : S → Fin n → ℝ := fun c => F (lpt q c) with hu
  have hui : AffineIndependent ℝ u := by
    refine AffineIndependent.of_comp E ?_
    convert affineIndependent_carrier hq (E s).1 (E s).2 using 1
    funext c
    exact hEF s hs c c.2
  have hspan : affineSpan ℝ (Set.range u) = ⊤ :=
    hui.affineSpan_eq_top_iff_card_eq_finrank_add_one.2
      (by rw [Fintype.card_coe, hcard, Module.finrank_fin_fun])
  set b : AffineBasis S ℝ (Fin n → ℝ) := ⟨u, hui, hspan⟩ with hb
  have hbu : ∀ c, b c = u c := fun c => rfl
  have hw : ∀ᶠ s' in 𝓝 s, ∀ c : S, Ψ q c (E s').1 (E s').2 = b.coord c s' := by
    filter_upwards [hcar, hpos] with s' hc' hp'
    have hs' := hp'.1
    intro c
    have h1 : ∑ c' : S, Ψ q c' (E s').1 (E s').2 = 1 := by
      rw [Finset.sum_coe_sort S fun c' => Ψ q c' (E s').1 (E s').2, ← hc',
        sum_carrier_Ψ (hdom s' hs')]
    have h2 : ∑ c' : S, Ψ q c' (E s').1 (E s').2 • b c' = s' := by
      have := congrArg F (sum_carrier_Ψ_smul_lpt hq (hdom s' hs'))
      rw [map_sum, hc', hFE, ← Finset.sum_coe_sort S] at this
      simpa only [map_smul, hbu, hu] using this
    have := b.coord_apply_combination_of_mem (Finset.mem_univ c) h1
    rw [Finset.affineCombination_eq_linear_combination _ _ _ h1, h2] at this
    exact this.symm
  -- the interpolation is affine near `s`
  set L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := ∑ c : S, (b.coord c).linear.smulRight (Y c)
    with hL
  have hLapp : ∀ v, L v = ∑ c : S, (b.coord c).linear v • Y c := by
    intro v
    rw [hL, LinearMap.sum_apply]
    rfl
  have hG : (fun s' => Hint q Y (E s').1 (E s').2) =ᶠ[𝓝 s]
      fun s' => L s' + (∑ c : S, b.coord c s • Y c - L s) := by
    filter_upwards [hw, hcar] with s' hws hc'
    rw [Hint_eq_sum_carrier, hc', ← Finset.sum_coe_sort]
    simp only [hws]
    have hdiff : L s' - L s = ∑ c : S, (b.coord c s' - b.coord c s) • Y c := by
      rw [← map_sub, hLapp]
      refine sum_congr rfl fun c _ => ?_
      rw [← vsub_eq_sub s' s, AffineMap.linear_apply_vsub, vsub_eq_sub]
    have : ∑ c : S, b.coord c s' • Y c =
        ∑ c : S, (b.coord c s' - b.coord c s) • Y c + ∑ c : S, b.coord c s • Y c := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun c _ => by rw [sub_smul, sub_add_cancel]
    rw [this, ← hdiff]
    abel
  have hderiv : HasFDerivAt (fun s' => Hint q Y (E s').1 (E s').2)
      (LinearMap.toContinuousLinearMap L) s :=
    ((LinearMap.toContinuousLinearMap L).hasFDerivAt.add_const _).congr_of_eventuallyEq hG
  refine ⟨hderiv.differentiableAt, ?_⟩
  rw [hderiv.fderiv, LinearMap.det_toContinuousLinearMap]
  -- `L` is onto: it maps the edges of the carrier to the differences of the values
  have hY := hai s hs hcard
  have hYspan : affineSpan ℝ (Set.range fun c : S => Y c) = ⊤ :=
    hY.affineSpan_eq_top_iff_card_eq_finrank_add_one.2
      (by rw [Fintype.card_coe, hcard, Module.finrank_fin_fun])
  have hLu : ∀ c c' : S, L (u c - u c') = Y c - Y c' := by
    intro c c'
    classical
    rw [hLapp]
    have hco : ∀ x : S, (b.coord x).linear (u c - u c') =
        (if x = c then 1 else 0) - (if x = c' then 1 else 0) := by
      intro x
      rw [← hbu, ← hbu, ← vsub_eq_sub, AffineMap.linear_apply_vsub, vsub_eq_sub,
        AffineBasis.coord_apply, AffineBasis.coord_apply]
    simp only [hco, sub_smul, sum_sub_distrib, ite_smul, one_smul, zero_smul, sum_ite_eq',
      mem_univ, ite_true]
  have hsurj : Function.Surjective L := by
    rw [← LinearMap.range_eq_top]
    have hdir := congrArg AffineSubspace.direction hYspan
    rw [direction_affineSpan, AffineSubspace.direction_top] at hdir
    rw [eq_top_iff, ← hdir, vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_, ⟨c, rfl⟩, _, ⟨c', rfl⟩, rfl⟩
    exact ⟨u c - u c', hLu c c'⟩
  have hinj := LinearMap.injective_iff_surjective.2 hsurj
  exact (LinearMap.isUnit_det L ((Module.End.isUnit_iff L).2 ⟨hinj, hsurj⟩)).ne_zero

/-! ### Applications: the charts of the cells -/

section App

variable {m d : ℕ}

/-- The chart as an affine map. -/
def chartA (σ : Fin (m + 1) → Finset (Fin (N + 1))) {k : ℕ} (hE : #(edgeSet σ) = k) :
    (Fin k → ℝ) →ᵃ[ℝ] (Fin (m + 1) → Fin (N + 1) → ℝ) where
  toFun := chart σ hE
  linear := LinearMap.pi fun i => dispL σ hE i
  map_vadd' p v := by
    funext i
    simp only [vadd_eq_add, Pi.add_apply, LinearMap.pi_apply, dispL_apply]
    rw [add_comm v p, chart_add]
    exact add_comm _ _

theorem chartA_apply (σ : Fin (m + 1) → Finset (Fin (N + 1))) {k : ℕ} (hE : #(edgeSet σ) = k)
    (s : Fin k → ℝ) : chartA σ hE s = chart σ hE s := rfl

/-- `(t, u) ↦ tmk t u` as a linear map. -/
def tmkL {n k : ℕ} (hk : k + 1 = n) : ℝ × (Fin k → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun p := tmk hk p.1 p.2
  map_add' p p' := by
    funext i
    simp only [tmk, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    induction Fin.cast hk.symm i using Fin.cases with
    | zero => simp
    | succ q => simp
  map_smul' c p := by
    funext i
    simp only [tmk, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply]
    induction Fin.cast hk.symm i using Fin.cases with
    | zero => simp
    | succ q => simp

theorem face_supp_of_mem_openFace {σ : Finset (Fin (N + 1))} {y : Fin (N + 1) → ℝ}
    (hy : y ∈ openFace σ) : face σ = face (supp y) := by
  rw [hy.2]

/-- The carrier at a point of an open cell lies in the closed cell. -/
theorem carrier_face_cell (hq : 0 < q) {t : ℝ} {x : Fin (m + 1) → Fin (N + 1) → ℝ}
    {σ : Fin (m + 1) → Finset (Fin (N + 1))} (ht : 0 ≤ t ∧ t ≤ 1)
    (hx : ∀ i, x i ∈ openFace (σ i)) {c : Fin ((m + 1) * N + 1) → ℤ}
    (hc : c ∈ carrier q t x) (i : Fin (m + 1)) : (lpt q c).2 i ∈ face (σ i) := by
  rw [face_supp_of_mem_openFace (hx i)]
  exact carrier_face hq ⟨ht, fun k => (hx k).1⟩ hc i

variable {K : Cx N} {dd : Fin (m + 1) → ℕ} {Y : (Fin ((m + 1) * N + 1) → ℤ) → Fin (m * d) → ℝ}

/-- **No zeros over low-dimensional cells.** -/
theorem Hint_ne_zero_low (hq : 0 < q)
    (hgen : ∀ S ⊆ PLat (m + 1) N q, OrbitFree S → GenOK Y S) {t : ℝ} (ht : 0 ≤ t ∧ t ≤ 1)
    {y : Fin (m + 1) → Fin (N + 1) → ℝ} (hy : y ∈ PiK K dd)
    (hdim : prodDim (fun i => supp (y i)) + 2 ≤ m * d) : Hint q Y t y ≠ 0 := by
  set ν : Fin (m + 1) → Finset (Fin (N + 1)) := fun i => supp (y i) with hν
  have hmin : ∀ i, minV (ν i) ∈ ν i :=
    fun i => minV_mem_of_nonempty (supp_nonempty_of_mem_Simplex (hy.1.1 i))
  have hyo : ∀ i, y i ∈ openFace (ν i) := fun i => ⟨hy.1.1 i, rfl⟩
  have hd : InDom t y := ⟨ht, fun i => hy.1.1 i⟩
  set E : ℝ × (Fin #(edgeSet ν) → ℝ) →ᵃ[ℝ] ℝ × (Fin (m + 1) → Fin (N + 1) → ℝ) :=
    (LinearMap.fst ℝ ℝ (Fin #(edgeSet ν) → ℝ)).toAffineMap.prod
      ((chartA ν rfl).comp (LinearMap.snd ℝ ℝ (Fin #(edgeSet ν) → ℝ)).toAffineMap) with hEdef
  set F : ℝ × (Fin (m + 1) → Fin (N + 1) → ℝ) →ₗ[ℝ] ℝ × (Fin #(edgeSet ν) → ℝ) :=
    (LinearMap.fst ℝ ℝ _).prod ((unchartL ν rfl).comp (LinearMap.snd ℝ ℝ _)) with hFdef
  have hEF : ∀ c ∈ carrier q t y, E (F (lpt q c)) = lpt q c := by
    intro c hc
    refine Prod.ext rfl ?_
    exact chart_unchart ν rfl hmin (carrier_face_cell hq ht hyo hc)
  have hcard := card_le_of_affine hq E F hEF
  rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun, card_edgeSet] at hcard
  exact Hint_ne_zero_of_linInd hd ((hgen (carrier q t y) (filter_subset _ _)
    (orbitFree_carrier hq hy ht)).1 (by omega))

/-- **The zeros of `G0` are regular.** -/
theorem isRegZ_G0 (hq : 0 < q) (hgen : ∀ S ⊆ PLat (m + 1) N q, OrbitFree S → GenOK Y S)
    {μ : Fin (m + 1) → Finset (Fin (N + 1))} (hμ : IsCell K dd (m * d) μ)
    (hE : #(edgeSet μ) = m * d) :
    IsRegZ (G0 (fun t y => Hint q Y t y) μ hE) (cellDom μ hE) := by
  have hmin : ∀ i, minV (μ i) ∈ μ i := fun i => minV_mem_of_nonempty (hμ.1.nonempty i)
  set E : (Fin (m * d) → ℝ) →ᵃ[ℝ] ℝ × (Fin (m + 1) → Fin (N + 1) → ℝ) :=
    (AffineMap.const ℝ (Fin (m * d) → ℝ) (0 : ℝ)).prod (chartA μ hE) with hEdef
  set F : ℝ × (Fin (m + 1) → Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin (m * d) → ℝ) :=
    (unchartL μ hE).comp (LinearMap.snd ℝ ℝ _) with hFdef
  have hEs : ∀ s, E s = (0, chart μ hE s) := fun s => rfl
  have hdom : ∀ s ∈ cellDom μ hE, InDom (E s).1 (E s).2 :=
    fun s hs => ⟨⟨le_rfl, zero_le_one⟩, fun i => (hs i).1⟩
  have hPi : ∀ s ∈ cellDom μ hE, (E s).2 ∈ PiK K dd :=
    fun s hs => mem_PiK_of_face hμ.1 fun i => ⟨(hs i).1, (hs i).2.le⟩
  have hgen' : ∀ s ∈ cellDom μ hE, GenOK Y (carrier q (E s).1 (E s).2) := fun s hs =>
    hgen (carrier q (E s).1 (E s).2) (filter_subset _ _) (orbitFree_carrier hq (hPi s hs) ⟨le_rfl, zero_le_one⟩)
  exact isRegZ_Hint hq E F (fun s => unchart_chart μ hE s) (isOpen_cellDom μ hE hmin) hdom
    (fun s hs c hc => by
      refine Prod.ext ?_ (chart_unchart μ hE hmin
        (carrier_face_cell hq ⟨le_rfl, zero_le_one⟩ (fun i => hs i) hc))
      exact (ltime_carrier_zero hc).symm)
    (fun s hs => (hgen' s hs).1) (fun s hs => (hgen' s hs).2)

/-- **The zeros at time `1` on a top cell are regular.** -/
theorem isRegZ_G1 (hq : 0 < q) (hgen : ∀ S ⊆ PLat (m + 1) N q, OrbitFree S → GenOK Y S)
    {μ : Fin (m + 1) → Finset (Fin (N + 1))} (hμ : IsCell K dd (m * d) μ)
    (hE : #(edgeSet μ) = m * d) :
    IsRegZ (fun z => Hint q Y 1 (chart μ hE z)) (cellDom μ hE) := by
  have hmin : ∀ i, minV (μ i) ∈ μ i := fun i => minV_mem_of_nonempty (hμ.1.nonempty i)
  set E : (Fin (m * d) → ℝ) →ᵃ[ℝ] ℝ × (Fin (m + 1) → Fin (N + 1) → ℝ) :=
    (AffineMap.const ℝ (Fin (m * d) → ℝ) (1 : ℝ)).prod (chartA μ hE) with hEdef
  set F : ℝ × (Fin (m + 1) → Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin (m * d) → ℝ) :=
    (unchartL μ hE).comp (LinearMap.snd ℝ ℝ _) with hFdef
  have hdom : ∀ s ∈ cellDom μ hE, InDom (E s).1 (E s).2 :=
    fun s hs => ⟨⟨zero_le_one, le_rfl⟩, fun i => (hs i).1⟩
  have hPi : ∀ s ∈ cellDom μ hE, (E s).2 ∈ PiK K dd :=
    fun s hs => mem_PiK_of_face hμ.1 fun i => ⟨(hs i).1, (hs i).2.le⟩
  have hgen' : ∀ s ∈ cellDom μ hE, GenOK Y (carrier q (E s).1 (E s).2) := fun s hs =>
    hgen (carrier q (E s).1 (E s).2) (filter_subset _ _)
      (orbitFree_carrier hq (hPi s hs) ⟨zero_le_one, le_rfl⟩)
  exact isRegZ_Hint hq E F (fun s => unchart_chart μ hE s) (isOpen_cellDom μ hE hmin) hdom
    (fun s hs c hc => by
      refine Prod.ext ?_ (chart_unchart μ hE hmin
        (carrier_face_cell hq ⟨zero_le_one, le_rfl⟩ (fun i => hs i) hc))
      exact (ltime_carrier_one hq hc).symm)
    (fun s hs => (hgen' s hs).1) (fun s hs => (hgen' s hs).2)

/-- **The zeros of `Gt` are regular.** -/
theorem isRegZ_Gt (hq : 0 < q) (hgen : ∀ S ⊆ PLat (m + 1) N q, OrbitFree S → GenOK Y S)
    {τ : Fin (m + 1) → Finset (Fin (N + 1))} (hτ : IsCell K dd (m * d - 1) τ)
    (hk : #(edgeSet τ) + 1 = m * d) :
    IsRegZ (Gt (fun t y => Hint q Y t y) τ hk) (tDom τ hk) := by
  have hmin : ∀ i, minV (τ i) ∈ τ i := fun i => minV_mem_of_nonempty (hτ.1.nonempty i)
  set E : (Fin (m * d) → ℝ) →ᵃ[ℝ] ℝ × (Fin (m + 1) → Fin (N + 1) → ℝ) :=
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (m * d) => ℝ) (tz hk)).toAffineMap.prod
      ((chartA τ rfl).comp (ecoordL hk).toAffineMap) with hEdef
  set F : ℝ × (Fin (m + 1) → Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin (m * d) → ℝ) :=
    (tmkL hk).comp ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap (unchartL τ rfl)) with hFdef
  have hEs : ∀ s, E s = (s (tz hk), tchart τ hk s) := fun s => rfl
  have hFE : ∀ s, F (E s) = s := fun s => by
    change tmk hk (s (tz hk)) (unchart τ rfl (chart τ rfl (ecoord hk s))) = s
    rw [unchart_chart, tmk_eta]
  have ht : ∀ s ∈ tDom τ hk, 0 ≤ (E s).1 ∧ (E s).1 ≤ 1 := fun s hs => ⟨hs.1.le, hs.2.1.le⟩
  have hdom : ∀ s ∈ tDom τ hk, InDom (E s).1 (E s).2 :=
    fun s hs => ⟨ht s hs, fun i => (hs.2.2 i).1⟩
  have hPi : ∀ s ∈ tDom τ hk, (E s).2 ∈ PiK K dd :=
    fun s hs => mem_PiK_of_face hτ.1 fun i => ⟨(hs.2.2 i).1, (hs.2.2 i).2.le⟩
  have hgen' : ∀ s ∈ tDom τ hk, GenOK Y (carrier q (E s).1 (E s).2) := fun s hs =>
    hgen (carrier q (E s).1 (E s).2) (filter_subset _ _) (orbitFree_carrier hq (hPi s hs) (ht s hs))
  exact isRegZ_Hint hq E F hFE (isOpen_tDom τ hk hmin) hdom
    (fun s hs c hc => by
      change (tmk hk (lpt q c).1 (unchart τ rfl (lpt q c).2) (tz hk),
        chart τ rfl (ecoord hk (tmk hk (lpt q c).1 (unchart τ rfl (lpt q c).2)))) = lpt q c
      rw [tmk_tz, ecoord_tmk, chart_unchart τ rfl hmin
        (carrier_face_cell hq (ht s hs) (fun i => hs.2.2 i) hc)])
    (fun s hs => (hgen' s hs).1) (fun s hs => (hgen' s hs).2)

end App

end Obstruction

end AdmissiblePrescribable

end
