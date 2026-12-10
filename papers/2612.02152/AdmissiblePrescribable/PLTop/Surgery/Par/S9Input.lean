module

public import AdmissiblePrescribable.PLTop.Surgery.Par.Clause3Setup

@[expose] public section

/-!
# Clause 3♭: the fields `S9Fields` from `Setup` and a small input (C1♭)

The base space of the genericity argument is `E' = ℝ^q × ℝ`: the `G`-domain base together with
the collar coordinate `z₀ / εc`. On the saturated region the sheet is the graph of
`(t, m) ↦ (W, z₀ / εc)`, of dimension `k + 1` and codimension `q - k = d - p` in `E'`. The shift
`v' ∈ E'` moves both: `(W + push • v, z₀ / εc) = W₀' (t, m) + β (t, m) • v'`.

* `S9Cells`: the fixed data (before the shift): `W₀'` and `β` affine on finitely many convex
  cells of `(t, m)`, `W₀'` injective on each cell.
* `S9Input S c Ξ v' ρ'`: what a `Setup` at the shift `v'` must satisfy.
* `gpRel_P_of_input`: for a residual set of `v'`, every such `Setup` is in general position on
  `P`.
-/

noncomputable section

open Set Filter Module

namespace AdmissiblePrescribable

namespace Clause3

/-! ### Generic lemmas on pieces -/

/-- Composition of maps that are affine and injective on convex pieces. -/
theorem PieceInjOn.comp {U X Y : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup X]
    [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] {f : U → X} {g : X → Y} {S : Set U}
    (hf : PieceInjOn f S) (hg : PieceInjOn g (f '' S)) : PieceInjOn (g ∘ f) S := by
  obtain ⟨m, B, a, hB, ha, hSB, hfa⟩ := hf
  obtain ⟨m', B', b, hB', hb, hSB', hgb⟩ := hg
  refine ⟨m * m', fun ij => B (finProdFinEquiv.symm ij).1 ∩
      a (finProdFinEquiv.symm ij).1 ⁻¹' B' (finProdFinEquiv.symm ij).2,
    fun ij => (b (finProdFinEquiv.symm ij).2).comp (a (finProdFinEquiv.symm ij).1),
    fun ij => (hB _).inter ((hB' _).affine_preimage _), fun ij x hx y hy hxy => ?_, ?_, ?_⟩
  · exact ha _ hx.1 hy.1 (hb _ hx.2 hy.2 hxy)
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hSB hx)
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hSB' (mem_image_of_mem f hx))
    refine mem_iUnion.2 ⟨finProdFinEquiv (i, j), ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact ⟨hi, by rw [mem_preimage, ← hfa i ⟨hx, hi⟩]; exact hj⟩
  · intro ij x hx
    obtain ⟨hxS, hxi, hxj⟩ := hx
    have h1 := hfa _ ⟨hxS, hxi⟩
    have h2 := hgb _ ⟨mem_image_of_mem f hxS, show f x ∈ B' _ by rw [h1]; exact hxj⟩
    simp only [Function.comp_apply, AffineMap.coe_comp]
    rw [h2, h1]

/-- A map injective on a convex set `K` and PL on it is affine and injective on convex pieces. -/
theorem pieceInjOn_of_isPL {U X : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {f : U → X} {K S : Set U} (hK : Convex ℝ K)
    (hf : TauCeti.IsPiecewiseAffineOn f K) (hinj : InjOn f K) (hSK : S ⊆ K) :
    PieceInjOn f S := by
  obtain ⟨m, C, A, hC, hcov, heq⟩ := TauCeti.isPiecewiseAffineOn_iff.1 hf
  refine ⟨m, fun i => K ∩ C i, fun i => (A i).toAffineMap, fun i => hK.inter (hC i).convex,
    fun i x hx y hy hxy => ?_, fun x hx => ?_, fun i x hx => heq i ⟨hSK hx.1, hx.2.2⟩⟩
  · refine hinj hx.1 hy.1 ?_
    rw [heq i ⟨hx.1, hx.2⟩, heq i ⟨hy.1, hy.2⟩]
    exact hxy
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov (hSK hx))
    exact mem_iUnion.2 ⟨i, hSK hx, hi⟩

/-- An affine map `ℝ`-valued times a fixed vector. -/
def smulVec {P E : Type*} [AddCommGroup P] [Module ℝ P] [AddCommGroup E] [Module ℝ E]
    (T : P →ᵃ[ℝ] ℝ) (w : E) : P →ᵃ[ℝ] E where
  toFun x := T x • w
  linear := T.linear.smulRight w
  map_vadd' x v := by
    simp only [vadd_eq_add, LinearMap.smulRight_apply]
    rw [show T (v + x) = T.linear v + T x by
      rw [← vadd_eq_add, T.map_vadd, vadd_eq_add], add_smul]

/-- **Per-cell injectivity is generic.** If `A` is injective on a convex `σ` of dimension
`< dim E`, then for generic `v` the map `A + ℓ • v` is injective on `σ`: a failure puts `v` in
`A.linear (vectorSpan σ)`. -/
theorem eventually_injOn_add_smulVec {P E : Type*} [AddCommGroup P] [Module ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {σ : Set P} (A : P →ᵃ[ℝ] E) (ℓ : P →ᵃ[ℝ] ℝ) (hA : InjOn A σ)
    (hdim : finrank ℝ P < finrank ℝ E) :
    ∀ᶠ v in genericFilter E, InjOn (fun x => A x + ℓ x • v) σ := by
  set W := (vectorSpan ℝ σ).map A.linear
  have hW : (AffineSubspace.mk' (0 : E) W).direction ≠ ⊤ := by
    rw [AffineSubspace.direction_mk']
    intro htop
    have h1 : finrank ℝ W ≤ finrank ℝ P :=
      (Submodule.finrank_map_le _ _).trans (Submodule.finrank_le _)
    rw [htop, finrank_top] at h1
    omega
  filter_upwards [eventually_genericFilter_not_mem _ hW] with v hv x hx y hy hxy
  have hlin : A.linear (x - y) = (ℓ y - ℓ x) • v := by
    rw [← vsub_eq_sub, A.linear_apply_vsub, vsub_eq_sub, sub_smul, sub_eq_sub_iff_add_eq_add]
    exact hxy.trans (add_comm _ _)
  have hxyV : x - y ∈ vectorSpan ℝ σ := by
    simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hx hy
  by_cases hℓ : ℓ y - ℓ x = 0
  · rw [hℓ, zero_smul] at hlin
    refine hA hx hy ?_
    rw [← sub_eq_zero, ← vsub_eq_sub, ← A.linear_apply_vsub, vsub_eq_sub, hlin]
  · exfalso
    apply hv
    rw [AffineSubspace.mem_mk', vsub_eq_sub, sub_zero]
    have : v = A.linear ((ℓ y - ℓ x)⁻¹ • (x - y)) := by
      rw [map_smul, hlin, smul_smul, inv_mul_cancel₀ hℓ, one_smul]
    rw [this]
    exact Submodule.mem_map_of_mem (Submodule.smul_mem _ _ hxyV)

end Clause3

namespace SBox

variable {k nN q d p : ℕ}

local notation "X3" => ℝ × (Fin k → ℝ) × (Fin nN → ℝ)

/-- **The fixed data of the genericity argument** (chosen before the shift): the extended base
`W₀' = (W, z₀ / εc)` at zero shift and the taper `β` (the push for `‖z‖ ≤ ρ₁`), affine on finitely
many convex cells of `(t, m)`, with `W₀'` injective on each cell. -/
structure S9Cells (k q : ℕ) where
  Dom : Set (ℝ × (Fin k → ℝ))
  W₀ : ℝ × (Fin k → ℝ) → (Fin q → ℝ) × ℝ
  β : ℝ × (Fin k → ℝ) → ℝ
  nc : ℕ
  σ : Fin nc → Set (ℝ × (Fin k → ℝ))
  A : Fin nc → (ℝ × (Fin k → ℝ)) →ᵃ[ℝ] (Fin q → ℝ) × ℝ
  ℓ : Fin nc → (ℝ × (Fin k → ℝ)) →ᵃ[ℝ] ℝ
  convex : ∀ l, Convex ℝ (σ l)
  cover : Dom ⊆ ⋃ l, σ l
  eqW : ∀ l, EqOn W₀ (A l) (Dom ∩ σ l)
  eqβ : ∀ l, EqOn β (ℓ l) (Dom ∩ σ l)
  injA : ∀ l, InjOn (A l) (σ l)

/-- The shifted extended base at the parameters `y = (t, m)`. -/
def S9Cells.base (c : S9Cells k q) (v' : (Fin q → ℝ) × ℝ) (y : ℝ × (Fin k → ℝ)) :
    (Fin q → ℝ) × ℝ :=
  c.W₀ y + c.β y • v'

/-- **What a `Setup` at the shift `v'` must satisfy** (`x` ranges over the box, `y = (t, m)`):
* `hbase`: for `‖z‖ ≤ ρ'`, the shifted extended base is the chart base and the collar coordinate:
  `c.base v' y = (W t m + ((z₀ + dep) / λ) • v, z₀ / εc)`;
* `hpush0`: for `‖z‖ ≤ ρ'`, `β y = 0` forces `z₀ = -dep` (no push);
* `hsat`: on `satM ρ'`, `β ≠ 0` and `D m = 1`;
* `hz0`: `|z₀| ≤ εc` for `‖z‖ ≤ ρ'`;
* `hinj`: the shifted extended base is injective on `[tlo, thi] × {‖m‖ ≤ 1}`;
* `hΞ`: the chart `Ξ` at `(c.base v' y, w)` is `GWs + dispS (cons (z₀ / εc) w)`;
* `hbd`: `Q = F ∘ Ψ` on the clamped complement of the open box (the faces and outside). -/
structure S9Input (S : Setup k nN q d p) (c : S9Cells k q)
    (Ξ : Clause3.Chart ((Fin q → ℝ) × ℝ) (Fin nN → ℝ) d) (v' : (Fin q → ℝ) × ℝ) (ρ' : ℝ) :
    Prop where
  hρ' : ρ' ≤ 1 / 4
  hε₁ : 0 < S.D.ε₁
  hdom : ∀ x ∈ Data.box (k := k) (nN := nN) S.tlo S.thi, (x.1, x.2.1) ∈ c.Dom
  hbase : ∀ x ∈ Data.box (k := k) (nN := nN) S.tlo S.thi, ‖x.2.2‖ ≤ ρ' →
    (c.base v' (x.1, x.2.1)).1 =
        S.W x.1 x.2.1 + ((S.D.z0 x.1 x.2.1 ‖x.2.2‖ + S.D.dep x.1) / S.D.lam) • S.v ∧
      (c.base v' (x.1, x.2.1)).2 = S.D.z0 x.1 x.2.1 ‖x.2.2‖ / S.D.εc
  hpush0 : ∀ x ∈ Data.box (k := k) (nN := nN) S.tlo S.thi, ‖x.2.2‖ ≤ ρ' →
    c.β (x.1, x.2.1) = 0 → S.D.z0 x.1 x.2.1 ‖x.2.2‖ = -S.D.dep x.1
  hsat : ∀ x ∈ S.satM ρ', c.β (x.1, x.2.1) ≠ 0 ∧ S.D.D x.2.1 = 1
  hz0 : ∀ x ∈ Data.box (k := k) (nN := nN) S.tlo S.thi, ‖x.2.2‖ ≤ ρ' →
    |S.D.z0 x.1 x.2.1 ‖x.2.2‖| ≤ S.D.εc
  hinj : InjOn (c.base v') {y | y.1 ∈ Icc S.tlo S.thi ∧ ‖y.2‖ ≤ 1}
  hΞ : ∀ x ∈ Data.box (k := k) (nN := nN) S.tlo S.thi, ‖x.2.2‖ ≤ ρ' →
    ∀ w : Fin nN → ℝ, ‖w‖ ≤ 1 → (c.base v' (x.1, x.2.1), w) ∈ Ξ.dom ∧
      Ξ.Ξ (c.base v' (x.1, x.2.1), w) = S.D.GWs x.1 x.2.1 ‖x.2.2‖ +
        S.D.dispS x.1 x.2.1 ‖x.2.2‖ (Fin.cons (c.base v' (x.1, x.2.1)).2 w)
  hbd : ∀ x, x ∉ S.boxO →
    S.D.Q (clX S.tlo S.thi x).1 (clX S.tlo S.thi x).2.1 (clX S.tlo S.thi x).2.2 =
      S.F (S.Ψ (clX S.tlo S.thi x))

namespace Setup

variable (S : Setup k nN q d p)

/-- The region where the sheet is pushed: the saturated middle and the pushed legs near the
core. -/
def sreg (c : S9Cells k q) (ρ' : ℝ) : Set (Fin p → ℝ) :=
  S.Ψ '' {x | x ∈ S.satM ρ' ∪ S.legsP ρ' ∧ ‖x.2.2‖ ≤ ρ' ∧ c.β (x.1, x.2.1) ≠ 0}

/-- The chart coordinates of a point of the sheet. -/
def theta (c : S9Cells k q) (v' : (Fin q → ℝ) × ℝ) (u : Fin p → ℝ) :
    ((Fin q → ℝ) × ℝ) × (Fin nN → ℝ) :=
  (c.base v' ((S.Ψinv u).1, (S.Ψinv u).2.1), (S.D.ε₁ / S.D.εc) • (S.Ψinv u).2.2)

theorem F'_Ψ {x : X3} (hx : x ∈ Data.box S.tlo S.thi) :
    S.F' (S.Ψ x) = S.D.Q x.1 x.2.1 x.2.2 := by
  have h := glue_of_mem (F := S.F) (Q := fun x : X3 => S.D.Q x.1 x.2.1 x.2.2)
    (B := Data.box S.tlo S.thi) S.hΨΨinv (fun y hy => clX_of_mem hy)
    (show S.Ψinv (S.Ψ x) ∈ Data.box S.tlo S.thi by rw [S.hΨinvΨ]; exact hx)
  rw [F', h, S.hΨinvΨ]

theorem satM_sub (ρ' : ℝ) : S.satM ρ' ⊆ Data.box S.tlo S.thi := fun _ hx => hx.1

theorem legsP_sub (ρ' : ℝ) : S.legsP ρ' ⊆ Data.box S.tlo S.thi := fun _ hx => hx.1

/-- On the pushed region, `Q` is of chart form at the shifted base. -/
theorem Q_chart {c : S9Cells k q} {Ξ} {v' : (Fin q → ℝ) × ℝ} {ρ' : ℝ}
    (hI : S9Input S c Ξ v' ρ') {x : X3} (hx : x ∈ S.satM ρ' ∪ S.legsP ρ')
    (hz : ‖x.2.2‖ ≤ ρ') :
    S.D.Q x.1 x.2.1 x.2.2 = S.D.GWs x.1 x.2.1 ‖x.2.2‖ + S.D.dispS x.1 x.2.1 ‖x.2.2‖
      (Fin.cons (S.D.z0 x.1 x.2.1 ‖x.2.2‖ / S.D.εc) ((S.D.ε₁ / S.D.εc) • x.2.2)) := by
  rcases hx with hs | hl
  · exact Data.Q_sat S.hD hs.2.1 (hI.hsat x hs).2 (hz.trans hI.hρ')
  · obtain ⟨⟨htI, hm, hz1⟩, ht, -⟩ := hl
    exact Data.Q_of_out S.hD htI ht hm hz1

variable {S} {c : S9Cells k q} {Ξ : Clause3.Chart ((Fin q → ℝ) × ℝ) (Fin nN → ℝ) d}
  {v' : (Fin q → ℝ) × ℝ} {ρ' : ℝ}

theorem mem_box_of {x : X3} (hx : x ∈ S.satM ρ' ∪ S.legsP ρ') :
    x ∈ Data.box S.tlo S.thi := by
  rcases hx with h | h
  exacts [h.1, h.1]

theorem scale_nonneg : 0 ≤ S.D.ε₁ / S.D.εc := div_nonneg S.hD.hε₁ S.hD.hεc.le

theorem scale_le_one : S.D.ε₁ / S.D.εc ≤ 1 := (div_le_one S.hD.hεc).2 S.hD.hε₁c

theorem norm_scale_le {w : Fin nN → ℝ} (hw : ‖w‖ ≤ 1) : ‖(S.D.ε₁ / S.D.εc) • w‖ ≤ 1 := by
  rw [norm_smul, Real.norm_of_nonneg S.scale_nonneg]
  nlinarith [norm_nonneg w, S.scale_nonneg, S.scale_le_one]

/-- The fibre vector of the chart has entries in `[-1, 1]`. -/
theorem abs_cons_le (hI : S9Input S c Ξ v' ρ') {x : X3} (hxb : x ∈ Data.box S.tlo S.thi)
    (hz : ‖x.2.2‖ ≤ ρ') (i : Fin (nN + 1)) :
    |(Fin.cons (S.D.z0 x.1 x.2.1 ‖x.2.2‖ / S.D.εc) ((S.D.ε₁ / S.D.εc) • x.2.2) :
      Fin (nN + 1) → ℝ) i| ≤ 1 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]
    rw [abs_div, abs_of_pos S.hD.hεc, div_le_one S.hD.hεc]
    exact hI.hz0 x hxb hz
  · simp only [Fin.cons_succ]
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ j).trans (S.norm_scale_le hxb.2.2)

/-- **`off`**: off the pushed region, `F' = F` on `P`. -/
theorem off_of_input (hI : S9Input S c Ξ v' ρ') :
    ∀ u ∈ S.Pset ρ', u ∉ S.sreg c ρ' → S.F' u = S.F u := by
  intro u hu hns
  have hbd' : ∀ x, x ∉ Data.box (k := k) (nN := nN) S.tlo S.thi →
      S.D.Q (clX S.tlo S.thi x).1 (clX S.tlo S.thi x).2.1 (clX S.tlo S.thi x).2.2 =
        S.F (S.Ψ (clX S.tlo S.thi x)) := fun x hx =>
    hI.hbd x fun h => hx ⟨Ioo_subset_Icc_self h.1, h.2.1.le, h.2.2.le⟩
  by_cases hb : S.Ψinv u ∈ Data.box (k := k) (nN := nN) S.tlo S.thi
  · rcases hu.2 with hu2 | hu2
    · obtain ⟨x, hx, rfl⟩ := hu2
      have hxb := mem_box_of hx
      have hl : x ∈ S.legsP ρ' := by
        rcases hx with hs | hl
        · exact absurd ⟨x, ⟨Or.inl hs, hs.2.2.1, (hI.hsat x hs).1⟩, rfl⟩ hns
        · exact hl
      have hz0 : S.D.z0 x.1 x.2.1 ‖x.2.2‖ = -S.D.dep x.1 := by
        rcases hl.2.2 with hz | hz
        · by_cases hβ : c.β (x.1, x.2.1) = 0
          · exact hI.hpush0 x hxb hz hβ
          · exact absurd ⟨x, ⟨Or.inr hl, hz, hβ⟩, rfl⟩ hns
        · exact hz
      obtain ⟨⟨htI, hm, hz1⟩, ht, -⟩ := hl
      obtain ⟨hG, hsW⟩ := S.hD.hshift0 _ _ _ hz0
      have hdisp : ∀ w, S.D.dispS x.1 x.2.1 ‖x.2.2‖ w = S.D.disp x.1 x.2.1 w := fun w => by
        simp only [Data.dispS, Data.disp, hsW]
      rw [S.F'_Ψ hxb, Data.Q_of_out S.hD htI ht hm hz1, hz0, hG, hdisp,
        ← Data.disp_cons_add (D := S.D) x.1 x.2.1 (-S.D.dep x.1 / S.D.εc) ((S.D.ε₁ / S.D.εc) • x.2.2),
        ← add_assoc,
        show S.D.GW x.1 x.2.1 + S.D.disp x.1 x.2.1 (Fin.cons (-S.D.dep x.1 / S.D.εc) 0) =
          S.D.βh x.1 x.2.1 from rfl,
        ← S.hD.hαβ _ htI ht _ hm, ← S.hD.hFψlin _ htI ht _ hm _ hz1, S.hFψ]
    · -- a face of the box: `Q = F ∘ Ψ` there
      have hxO : S.Ψinv u ∉ S.boxO := fun h => hu2 ⟨_, h, S.hΨΨinv u⟩
      have h := hI.hbd _ hxO
      rw [clX_of_mem hb, S.hΨΨinv] at h
      rw [F', glue_of_mem (B := Data.box S.tlo S.thi) S.hΨΨinv (fun y hy => clX_of_mem hy) hb, h]
  · rw [F', glue_of_not_mem (B := Data.box S.tlo S.thi) hbd' hb]

/-- **`inj`**: `F'` is injective on the pushed part of `P`. -/
theorem inj_of_input (hI : S9Input S c Ξ v' ρ') : InjOn S.F' (S.Pset ρ' ∩ S.sreg c ρ') := by
  rintro _ ⟨-, x, ⟨hx, hz, -⟩, rfl⟩ _ ⟨-, x', ⟨hx', hz', -⟩, rfl⟩ heq
  have hxb := mem_box_of hx
  have hxb' := mem_box_of hx'
  rw [S.F'_Ψ hxb, S.F'_Ψ hxb', S.Q_chart hI hx hz, S.Q_chart hI hx' hz'] at heq
  obtain ⟨hW, hcons⟩ := S.hchart_inj _ _ _ _ _ _ _ _ hxb.1 hxb'.1 hxb.2.1 hxb'.2.1
    (norm_nonneg _) (norm_nonneg _) (S.abs_cons_le hI hxb hz) (S.abs_cons_le hI hxb' hz') heq
  have hzz : x.2.2 = x'.2.2 := by
    have h := congrArg Fin.tail hcons
    simp only [Fin.tail_cons] at h
    exact smul_right_injective _ (div_pos hI.hε₁ S.hD.hεc).ne' h
  have hhead : S.D.z0 x.1 x.2.1 ‖x.2.2‖ / S.D.εc = S.D.z0 x'.1 x'.2.1 ‖x'.2.2‖ / S.D.εc := by
    have h := congrFun hcons 0
    simpa only [Fin.cons_zero] using h
  have hy : ((x.1, x.2.1) : ℝ × (Fin k → ℝ)) = (x'.1, x'.2.1) :=
    hI.hinj ⟨hxb.1, hxb.2.1⟩ ⟨hxb'.1, hxb'.2.1⟩ (Prod.ext
      (by rw [(hI.hbase x hxb hz).1, (hI.hbase x' hxb' hz').1]; exact hW)
      (by rw [(hI.hbase x hxb hz).2, (hI.hbase x' hxb' hz').2]; exact hhead))
  obtain ⟨h1, h2⟩ := Prod.mk.inj hy
  have : x = x' := Prod.ext h1 (Prod.ext h2 hzz)
  rw [this]

/-- **`chart`**: on the pushed part of `P`, `F' = Ξ ∘ Θ` over the shifted U-turn. -/
theorem chart_of_input (hI : S9Input S c Ξ v' ρ') {K : ℤ}
    {Γ : Clause3.UTurn ((Fin q → ℝ) × ℝ) K}
    (hΓ : ∀ y ∈ c.Dom, c.β y ≠ 0 → Γ.Over v' (c.base v' y)) :
    ∀ u ∈ S.Pset ρ' ∩ S.sreg c ρ', S.theta c v' u ∈ Ξ.dom ∧ S.F' u = Ξ.Ξ (S.theta c v' u) ∧
      Γ.Over v' (S.theta c v' u).1 := by
  rintro _ ⟨-, x, ⟨hx, hz, hβ⟩, rfl⟩
  have hxb := mem_box_of hx
  have hθ : S.theta c v' (S.Ψ x) = (c.base v' (x.1, x.2.1), (S.D.ε₁ / S.D.εc) • x.2.2) := by
    simp only [theta, S.hΨinvΨ]
  rw [hθ]
  obtain ⟨hdom, hΞeq⟩ := hI.hΞ x hxb hz _ (S.norm_scale_le hxb.2.2)
  refine ⟨hdom, ?_, hΓ _ (hI.hdom x hxb) hβ⟩
  rw [hΞeq, S.F'_Ψ hxb, S.Q_chart hI hx hz, (hI.hbase x hxb hz).2]

/-- **`piece`**: `Θ = (shifted base, scaled fibre) ∘ Ψinv` is affine and injective on convex
pieces, given that the shifted base is injective on each cell. -/
theorem piece_of_input (hI : S9Input S c Ξ v' ρ')
    (hcell : ∀ l, InjOn (fun y => c.A l y + c.ℓ l y • v') (c.σ l)) :
    Clause3.PieceInjOn (S.theta c v') (S.Pset ρ' ∩ S.sreg c ρ') := by
  have h1 : Clause3.PieceInjOn S.Ψinv (S.Pset ρ' ∩ S.sreg c ρ') :=
    Clause3.pieceInjOn_of_isPL (convex_unitCube p) S.hΨinvpl
      (fun a _ b _ h => by rw [← S.hΨΨinv a, h, S.hΨΨinv]) (fun u hu => hu.1.1.1)
  set s := S.D.ε₁ / S.D.εc with hs
  let P1 : X3 →ₗ[ℝ] ℝ × (Fin k → ℝ) :=
    (LinearMap.fst ℝ ℝ _).prod ((LinearMap.fst ℝ _ _).comp (LinearMap.snd ℝ ℝ _))
  let g2 : X3 →ₗ[ℝ] (Fin nN → ℝ) := s • ((LinearMap.snd ℝ _ _).comp (LinearMap.snd ℝ ℝ _))
  have h2 : Clause3.PieceInjOn (fun x : X3 => (c.base v' (x.1, x.2.1), s • x.2.2))
      (S.Ψinv '' (S.Pset ρ' ∩ S.sreg c ρ')) := by
    refine ⟨c.nc, fun l => P1 ⁻¹' c.σ l, fun l => ((c.A l).comp P1.toAffineMap +
      Clause3.smulVec ((c.ℓ l).comp P1.toAffineMap) v').prod g2.toAffineMap,
      fun l => (c.convex l).linear_preimage P1, ?_, ?_, ?_⟩
    · intro l x hx x' hx' h
      have h1 : c.A l (P1 x) + c.ℓ l (P1 x) • v' = c.A l (P1 x') + c.ℓ l (P1 x') • v' :=
        congrArg Prod.fst h
      have h2 : s • x.2.2 = s • x'.2.2 := congrArg Prod.snd h
      have hP : P1 x = P1 x' := hcell l hx hx' h1
      have hzz : x.2.2 = x'.2.2 :=
        smul_right_injective _ (div_pos hI.hε₁ S.hD.hεc).ne' h2
      obtain ⟨h1, h2⟩ := Prod.mk.inj hP
      exact Prod.ext h1 (Prod.ext h2 hzz)
    · rintro _ ⟨u, ⟨-, x, ⟨hx, -, -⟩, rfl⟩, rfl⟩
      rw [S.hΨinvΨ]
      obtain ⟨l, hl⟩ := mem_iUnion.1 (c.cover (hI.hdom x (mem_box_of hx)))
      exact mem_iUnion.2 ⟨l, hl⟩
    · rintro l _ ⟨⟨u, ⟨-, x, ⟨hx, -, -⟩, rfl⟩, rfl⟩, hl⟩
      rw [S.hΨinvΨ] at hl ⊢
      have hd := hI.hdom x (mem_box_of hx)
      change (c.W₀ (x.1, x.2.1) + c.β (x.1, x.2.1) • v', s • x.2.2) =
        (c.A l (x.1, x.2.1) + c.ℓ l (x.1, x.2.1) • v', s • x.2.2)
      rw [c.eqW l ⟨hd, hl⟩, c.eqβ l ⟨hd, hl⟩]
  exact h1.comp h2

/-- **The fields `S9Fields` from the input.** -/
def s9fields (hI : S9Input S c Ξ v' ρ') {K : ℤ} (Γ : Clause3.UTurn ((Fin q → ℝ) × ℝ) K)
    (hΓ : ∀ y ∈ c.Dom, c.β y ≠ 0 → Γ.Over v' (c.base v' y))
    (hcell : ∀ l, InjOn (fun y => c.A l y + c.ℓ l y • v') (c.σ l)) : S9Fields S Ξ Γ v' ρ' where
  Sreg := S.sreg c ρ'
  Θ := S.theta c v'
  off := S.off_of_input hI
  inj := S.inj_of_input hI
  piece := S.piece_of_input hI hcell
  chart := S.chart_of_input hI hΓ

end Setup

/-- **Clause 3♭ on `P` (`gpRel_P`) from the input.** Fix the cells `c` (the extended base
`(W, z₀ / εc)` and the taper before the shift), the chart `Ξ` on `(ℝ^q × ℝ) × ℝ^{nN}`, `h`, `F` and
the background, with `k < q` and `d - p = q - k`. For a residual set of shifts `v' ∈ ℝ^q × ℝ`, every
`Setup` with this `h` and `F` that satisfies `S9Input` at `v'` is in general position relative to
the background on `P`. -/
theorem gpRel_P_of_input (c : S9Cells k q)
    (Ξ : Clause3.Chart ((Fin q → ℝ) × ℝ) (Fin nN → ℝ) d) (hkq : k < q)
    (hdp : (d : ℤ) - p = q - k) (h₀ : (Fin d → ℝ) → ℝ)
    (F₀ : (Fin p → ℝ) → Fin d → ℝ) (hF₀ : TauCeti.IsPiecewiseAffineOn F₀ (unitCube p))
    {M : ℕ} {ι : Type} [Finite ι] (C : ι → Set (Fin M → ℝ)) (n : ι → ℕ)
    (Z : (Fin M → ℝ) → Fin d → ℝ) (Wb : Set (Fin M → ℝ)) (hC : ∀ i, IsPolytopeLE (C i) (n i))
    (hZ : ∀ i, TauCeti.IsPiecewiseAffineOn Z (C i)) (hGP : GPOn C n Z Wb)
    (hrel : GPRel {u | u ∈ unitCube p ∧ h₀ (F₀ u) ≤ 0} F₀ C n Z Wb) :
    ∀ᶠ v' in residual ((Fin q → ℝ) × ℝ), ∀ (S : Setup k nN q d p) (ρ' : ℝ), S.h = h₀ →
      S.F = F₀ → S9Input S c Ξ v' ρ' → GPRel (S.Pset ρ') S.F' C n Z Wb := by
  have hP : finrank ℝ (ℝ × (Fin k → ℝ)) = k + 1 := by
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]
    ring
  have hE : finrank ℝ ((Fin q → ℝ) × ℝ) = q + 1 := by
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]
  obtain ⟨Γ, hΓ⟩ := Clause3.UTurn.exists_of_taper (E := (Fin q → ℝ) × ℝ) c.W₀ c.β c.σ c.A c.ℓ
    c.cover c.eqW c.eqβ (K := (k : ℤ) + 1) (by rw [hP]; push_cast; rfl) (by omega)
  have hK : (finrank ℝ ((Fin q → ℝ) × ℝ) : ℤ) - ((k : ℤ) + 1) = d - p := by
    rw [hE, hdp]
    push_cast
    ring
  have hcells : ∀ᶠ v' in residual ((Fin q → ℝ) × ℝ),
      ∀ l, InjOn (fun y => c.A l y + c.ℓ l y • v') (c.σ l) :=
    Clause3.residual_le_genericFilter (eventually_all.2 fun l =>
      Clause3.eventually_injOn_add_smulVec (c.A l) (c.ℓ l) (c.injA l) (by rw [hP, hE]; omega))
  filter_upwards [gpRel_P_generic Ξ Γ hK h₀ F₀ hF₀ C n Z Wb hC hZ hGP hrel, hcells]
    with v' hv hcell S ρ' hh hF hI
  exact hv S ρ' hh hF (Setup.s9fields hI Γ (fun y hy hβ => hΓ v' y hy hβ) hcell)

end SBox

end AdmissiblePrescribable
