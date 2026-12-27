module

public import TopComb.TverbergNumbers.DegreeVanishing
public import TopComb.Tverberg.ManyPartitions
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Tverberg labelings and the cup power of the carry cocycle

Let `p` be an odd prime, `n = (d + 1) (p - 1)`, and let `f` be a continuous map from the simplex
with the vertices `0, …, n` to `ℝ^d`. A labeling `s` of the vertices by the residues modulo `p` is a
Tverberg labeling (`ManyTverberg.IsGood`) if the images of the faces `s⁻¹(i)` have a common point.

* `exists_labelCover`: the union of the facets of labelings that are not Tverberg labelings has an
  equivariant map to a join of `n` copies of `ZMod p`;
* `exists_isGood_weights`: there is a function `h` of the labels `c : Fin n → ZMod p` that is zero
  outside the Tverberg labelings and has the same pairing with all label cycles as a nonzero
  multiple of `carryProduct`. The labels may be shifted by a fixed vector `γ`.

This is the property of the degrees of the test map used in Section 3 of A. Lopez, P. Soberón,
*Asymptotically sharp bounds for the number of Tverberg partitions*, arXiv:2612.22686. In place of
degrees and of the Euler class the proof uses linear algebra: a function `h` with this property
exists if and only if `carryProduct` pairs to zero with all label cycles that are supported outside
the Tverberg labelings. The latter follows from the equivariant map, for the map `f` itself, without
an approximation of `f`.
-/

@[expose] public section

noncomputable section

namespace TopComb.TverbergNumbers

open Finset AbstractSimplicialComplex ManyTverberg

variable {n d p : ℕ} [Fact p.Prime]

instance (N : Set (Fin (n + 1) → ZMod p)) [h : Fact (∀ ν ∈ N, ∀ g, (fun i => ν i + g) ∈ N)] :
    MulAction (Cp p) (labelComplex N) where
  smul k x := ⟨labelShift k.toAdd x, labelShift_mem_labelComplex h.out x.2 _⟩
  one_smul _ := Subtype.ext (labelShift_zero _)
  mul_smul _ _ _ := Subtype.ext (labelShift_add _ _ _)

section Action

variable {N : Set (Fin (n + 1) → ZMod p)} [Fact (∀ ν ∈ N, ∀ g, (fun i => ν i + g) ∈ N)]

theorem coe_smul_labelComplex (k : Cp p) (x : labelComplex N) :
    ((k • x : labelComplex N) : Fin (n + 1) → ZMod p → ℝ) = labelShift k.toAdd x := rfl

instance : ContinuousConstSMul (Cp p) (labelComplex N) where
  continuous_const_smul k :=
    ((continuous_labelShift k.toAdd).comp continuous_subtype_val).subtype_mk _

/-- An equivariant map to a join with at most `2 M` factors gives a cover as in `LabelCover`. -/
theorem exists_labelCover_of_map {M m : ℕ} (hm : m + 1 ≤ 2 * M)
    (Φ : EquivariantMap (Cp p) (labelComplex N) (GIndex.EG (Cp p) m)) :
    ∃ (φ : ℕ → ZMod p → (Fin (n + 1) → ZMod p → ℝ) → ℝ) (t : ℝ),
      LabelCover (labelComplex N) (fun g => labelShift g) M t φ ∧
        ∀ i g, ContinuousOn (φ i g) (labelComplex N) := by
  classical
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  let φ : ℕ → ZMod p → (Fin (n + 1) → ZMod p → ℝ) → ℝ := fun i g x =>
    if h : x ∈ labelComplex N ∧ i < m + 1 then
      (Φ.toContinuousMap ⟨x, h.1⟩).1 ⟨⟨i, h.2⟩, Multiplicative.ofAdd g⟩ else 0
  have hφ {i : ℕ} (hi : i < m + 1) (g : ZMod p) (x : labelComplex N) :
      φ i g x = (Φ.toContinuousMap x).1 ⟨⟨i, hi⟩, Multiplicative.ofAdd g⟩ := by
    simp only [φ, x.2, hi, and_self, dite_true]
  have hφ0 {i : ℕ} (hi : ¬ i < m + 1) (g : ZMod p) (x : Fin (n + 1) → ZMod p → ℝ) :
      φ i g x = 0 := dite_eq_right fun h => hi h.2
  refine ⟨φ, 1 / (2 * ((m + 1) * p)), ⟨by positivity, ?_, ?_, ?_⟩, fun i g => ?_⟩
  · intro x hx i g h hg hh
    by_cases hi : i < m + 1
    · rw [hφ hi g ⟨x, hx⟩] at hg
      rw [hφ hi h ⟨x, hx⟩] at hh
      have := TauCeti.eq_of_mem_indexedJoin
        ((GIndex.E (Cp p) m).support_mem (Φ.toContinuousMap ⟨x, hx⟩))
        (Finsupp.mem_support_iff.mpr hg) (Finsupp.mem_support_iff.mpr hh) rfl
      exact Multiplicative.ofAdd.injective (eq_of_heq (Sigma.mk.inj_iff.mp this).2)
    · exact (hg (hφ0 hi _ _)).elim
  · intro x hx i g h
    by_cases hi : i < m + 1
    · have h1 := Φ.map_smul' (Multiplicative.ofAdd h) ⟨x, hx⟩
      have h2 : φ i (g + h) (labelShift h x) = φ i (g + h)
          (Multiplicative.ofAdd h • (⟨x, hx⟩ : labelComplex N) : labelComplex N) := rfl
      rw [h2, hφ hi, hφ hi g ⟨x, hx⟩, h1]
      refine (SimplicialJoin.realization_smul_apply (GIndex.E (Cp p) m) _ _ _).trans ?_
      congr 1
      rw [Sigma.smul_mk]
      congr 1
      change Multiplicative.ofAdd (-h + (g + h)) = _
      congr 1
      ring
    · rw [hφ0 hi, hφ0 hi]
  · intro x hx
    have hsum := SimplicialJoin.sum_coords (GIndex.E (Cp p) m) (Φ.toContinuousMap ⟨x, hx⟩)
    by_contra hcon
    push Not at hcon
    have hlt : ∀ q : Σ _ : Fin (m + 1), Cp p,
        (Φ.toContinuousMap ⟨x, hx⟩).1 q < 1 / ((m + 1) * p) := fun q => by
      have := hcon q.1 (by omega) q.2.toAdd
      rw [hφ q.1.2 _ ⟨x, hx⟩] at this
      refine this.trans_eq ?_
      field_simp
    have := sum_lt_sum_of_nonempty (s := univ) ⟨⟨0, 1⟩, mem_univ _⟩ fun q _ => hlt q
    rw [hsum, sum_const, card_univ, Fintype.card_sigma, sum_const, card_univ, Fintype.card_fin,
      Fintype.card_multiplicative, ZMod.card, nsmul_eq_mul, smul_eq_mul] at this
    push_cast at this
    rw [mul_one_div_cancel (by positivity)] at this
    exact lt_irrefl _ this
  · by_cases hi : i < m + 1
    · rw [continuousOn_iff_continuous_domRestrict]
      have : (labelComplex N).domRestrict (φ i g) = fun x =>
          (Φ.toContinuousMap x).1 ⟨⟨i, hi⟩, Multiplicative.ofAdd g⟩ := funext fun x => hφ hi g x
      rw [this]
      exact (continuous_apply _).comp
        ((continuous_realization_coe _).comp Φ.toContinuousMap.continuous)
    · have : φ i g = fun _ => 0 := funext fun x => hφ0 hi g x
      rw [this]
      exact continuousOn_const

end Action

/-! ### The test map -/

/-- The labelings `ν` for which `ν + σ` is not a Tverberg labeling of `f`. -/
def nonTverbergLabelings (f : (Fin (n + 1) → ℝ) → Fin d → ℝ) (σ : Fin (n + 1) → ZMod p) :
    Set (Fin (n + 1) → ZMod p) :=
  {ν | ¬ IsGood f fun v => Multiplicative.ofAdd (ν v + σ v)}

theorem nonTverbergLabelings_add (f : (Fin (n + 1) → ℝ) → Fin d → ℝ)
    (σ : Fin (n + 1) → ZMod p) :
    ∀ ν ∈ nonTverbergLabelings f σ, ∀ g, (fun i => ν i + g) ∈ nonTverbergLabelings f σ := by
  intro ν hν g h
  refine hν ?_
  convert h.mul (Multiplicative.ofAdd (-g)) using 2 with v
  rw [← ofAdd_add]
  congr 1
  ring

/-- The union of the facets of the labelings that are not Tverberg labelings has an equivariant map
to a join of `(d + 1) (p - 1)` copies of `ZMod p`. -/
theorem exists_labelCover {M : ℕ} (hM : (d + 1) * (p - 1) = 2 * M) (hM0 : 0 < M)
    {f : (Fin (n + 1) → ℝ) → Fin d → ℝ} (hf : ContinuousOn f (Simplex n))
    (σ : Fin (n + 1) → ZMod p) (hne : (nonTverbergLabelings f σ).Nonempty) :
    ∃ (φ : ℕ → ZMod p → (Fin (n + 1) → ZMod p → ℝ) → ℝ) (t : ℝ),
      LabelCover (labelComplex (nonTverbergLabelings f σ)) (fun g => labelShift g) M t φ ∧
        ∀ i g, ContinuousOn (φ i g) (labelComplex (nonTverbergLabelings f σ)) := by
  classical
  set N := nonTverbergLabelings f σ
  have : Fact (∀ ν ∈ N, ∀ g, (fun i => ν i + g) ∈ N) := ⟨nonTverbergLabelings_add f σ⟩
  have : Nonempty (labelComplex N) := by
    obtain ⟨ν, hν⟩ := hne
    exact ⟨⟨_, labelSimplex_subset hν (labelVertex_mem 0)⟩⟩
  have hidx : ¬ (((d + 1) * (p - 1) : ℕ) : WithBot ℕ∞) ≤
      GIndex.gIndex (Cp p) (labelComplex N) := by
    intro hle
    let z : labelComplex N → Cp p → Fin (n + 1) → ℝ := fun x i v => x.1 v (i.toAdd - σ v)
    have hnn : ∀ x i v, 0 ≤ z x i v := fun x i v => by
      obtain ⟨ν, -, hx⟩ := Set.mem_iUnion₂.mp x.2
      exact hx.1 _ _
    obtain ⟨x, hx⟩ := PFoldPoints.exists_testCoord_eq hle z
      (fun i => continuous_pi fun v => (continuous_apply _).comp
        ((continuous_apply v).comp continuous_subtype_val)) hnn
      (fun x => by
        obtain ⟨ν, -, hx⟩ := Set.mem_iUnion₂.mp x.2
        simp only [PFoldPoints.wt, z]
        rw [sum_comm, ← hx.2.2]
        exact sum_congr rfl fun v _ => Fintype.sum_equiv
          (Multiplicative.toAdd.trans (Equiv.subRight (σ v))) _ _ fun i => rfl)
      (fun k x i => funext fun v => by
        change x.1 v (i.toAdd - σ v - k.toAdd) = x.1 v (-k.toAdd + i.toAdd - σ v)
        have h : i.toAdd - σ v - k.toAdd = -k.toAdd + i.toAdd - σ v := by ring
        rw [h])
      (isCompact_Simplex n)
      (fun x i hi => ⟨fun v => mul_nonneg (inv_nonneg.mpr hi.le) (hnn x i v), by
        simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
        exact inv_mul_cancel₀ hi.ne'⟩) hf
    obtain ⟨ν, hν, hxν⟩ := Set.mem_iUnion₂.mp x.2
    refine hν ⟨f ((PFoldPoints.wt (z x 1))⁻¹ • z x 1), Set.mem_iInter.mpr fun i =>
      ⟨(PFoldPoints.wt (z x i))⁻¹ • z x i, ⟨⟨fun v => mul_nonneg (inv_nonneg.mpr (hx i).1.le)
        (hnn x i v), by
          simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
          exact inv_mul_cancel₀ (hx i).1.ne'⟩, fun v hv => ?_⟩, (hx i).2⟩⟩
    have hz : x.1 v (i.toAdd - σ v) ≠ 0 := fun h0 => (mem_supp.mp hv) (by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_eq_zero_of_right _ h0)
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    exact congrArg Multiplicative.ofAdd (sub_eq_iff_eq_add.mp (hxν.2.1 _ _ hz)).symm
  obtain ⟨k, hk⟩ : ∃ k, 2 * M = k + 1 := ⟨2 * M - 1, by omega⟩
  have hle : GIndex.gIndex (Cp p) (labelComplex N) ≤ (k : ℕ) := by
    rw [hM, hk] at hidx
    have hlt := not_le.mp hidx
    revert hlt
    generalize GIndex.gIndex (Cp p) (labelComplex N) = a
    intro hlt
    induction a using WithBot.recBotCoe with
    | bot => exact bot_le
    | coe b =>
      have h' : b < ((k + 1 : ℕ) : ℕ∞) := by exact_mod_cast hlt
      push_cast at h'
      exact_mod_cast Order.lt_add_one_iff_of_not_isMax (by simp) |>.mp h'
  obtain ⟨m, hmk, ⟨Φ⟩⟩ := GIndex.exists_map_of_gIndex_le hle
  exact exists_labelCover_of_map (by omega) Φ

/-- A linear functional on the label cycles that is zero on the cycles supported outside of a set
`T` is given by a function supported on `T`. -/
theorem exists_weights {T : Set (Fin n → ZMod p)} {b : (Fin n → ZMod p) → ZMod p}
    (h : ∀ z, IsLabelCycle z → (∀ c, z c ≠ 0 → c ∉ T) → ∑ c, b c * z c = 0) :
    ∃ w : (Fin n → ZMod p) → ZMod p, (∀ c, w c ≠ 0 → c ∈ T) ∧
      ∀ z, IsLabelCycle z → ∑ c, w c * z c = ∑ c, b c * z c := by
  classical
  let Z : Submodule (ZMod p) ((Fin n → ZMod p) → ZMod p) :=
    { carrier := {z | IsLabelCycle z}
      zero_mem' := ⟨fun _ _ => by simp, fun _ => by simp⟩
      add_mem' := fun {y z} hy hz => ⟨fun c i => by
          simp only [Pi.add_apply, sum_add_distrib, hy.sum_update, hz.sum_update, add_zero],
        fun c => by
          simp only [Pi.add_apply, sum_add_distrib, hy.sum_translate, hz.sum_translate, add_zero]⟩
      smul_mem' := fun a z hz => ⟨fun c i => by
          simp only [Pi.smul_apply, ← smul_sum, hz.sum_update, smul_zero],
        fun c => by simp only [Pi.smul_apply, ← smul_sum, hz.sum_translate, smul_zero]⟩ }
  let r : Z →ₗ[ZMod p] ((Fin n → ZMod p) → ZMod p) :=
    { toFun := fun z c => if c ∈ T then z.1 c else 0
      map_add' := fun y z => funext fun c => by
        by_cases hc : c ∈ T <;> simp [hc]
      map_smul' := fun a z => funext fun c => by
        by_cases hc : c ∈ T <;> simp [hc] }
  let B : Module.Dual (ZMod p) Z :=
    { toFun := fun z => ∑ c, b c * z.1 c
      map_add' := fun y z => by
        simp only [Submodule.coe_add, Pi.add_apply, mul_add, sum_add_distrib]
      map_smul' := fun a z => by
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_sum, RingHom.id_apply]
        exact sum_congr rfl fun c _ => by ring }
  have hB : B ∈ LinearMap.range r.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro z hz
    refine h z.1 z.2 fun c hc hcT => hc ?_
    have := congrFun (LinearMap.mem_ker.mp hz) c
    simpa [r, hcT] using this
  obtain ⟨w, hw⟩ := hB
  refine ⟨fun c => if c ∈ T then w (Pi.single c 1) else 0, fun c hc => ?_, fun z hz => ?_⟩
  · by_contra hcT
    exact hc (by simp [hcT])
  · have h1 : w (r ⟨z, hz⟩) = ∑ c, b c * z c := LinearMap.congr_fun hw ⟨z, hz⟩
    rw [← h1, LinearMap.pi_apply_eq_sum_univ w]
    refine sum_congr rfl fun c _ => ?_
    have h2 : (fun j => if c = j then (1 : ZMod p) else 0) = Pi.single c 1 := by
      funext j
      rw [Pi.single_apply]
      exact ite_congr (propext eq_comm) (fun _ => rfl) fun _ => rfl
    rw [h2]
    by_cases hc : c ∈ T <;> simp [r, hc, mul_comm]

theorem rootedLabel_add (c γ : Fin n → ZMod p) (i : ℕ) :
    rootedLabel (c + γ) i = rootedLabel c i + rootedLabel γ i := by
  cases i with
  | zero => simp [rootedLabel]
  | succ i =>
    by_cases h : i < n <;> simp [rootedLabel, h]

/-- **Weights of Tverberg labelings.** Let `p` be an odd prime, `n = (d + 1) (p - 1)`, and let `f`
be a continuous map from the simplex with the vertices `0, …, n` to `ℝ^d`. For every `γ` there are a
function `h` of the labels `c` of the vertices `1, …, n` and `η ≠ 0` such that `h c ≠ 0` only if the
labels `0, c 0 + γ 0, …, c (n - 1) + γ (n - 1)` give a Tverberg partition of `f`, and such that `h`
and `η` times the cup power of the carry cocycle have the same pairing with every label cycle. This
is the property of the winding coefficients that is used in Section 3 of arXiv:2612.22686. -/
theorem exists_isGood_weights (hp : p ≠ 2) (hn : n = (d + 1) * (p - 1))
    {f : (Fin (n + 1) → ℝ) → Fin d → ℝ} (hf : ContinuousOn f (Simplex n))
    (γ : Fin n → ZMod p) :
    ∃ (h : (Fin n → ZMod p) → ZMod p) (η : ZMod p), η ≠ 0 ∧
      (∀ c, h c ≠ 0 →
        IsGood f fun v : Fin (n + 1) => Multiplicative.ofAdd (rootedLabel (c + γ) v)) ∧
      ∀ z, IsLabelCycle z → ∑ c, h c * z c = η * ∑ c, carryProduct c * z c := by
  have hprime : p.Prime := Fact.out
  obtain ⟨M, rfl⟩ : ∃ M, n = 2 * (M + 1) := by
    obtain ⟨k, hk⟩ := hprime.odd_of_ne_two hp
    have hk0 : 0 < k := Nat.pos_of_ne_zero fun h => hprime.one_lt.ne' (by omega)
    refine ⟨(d + 1) * k - 1, ?_⟩
    have : 0 < (d + 1) * k := by positivity
    rw [hn, Nat.sub_add_cancel this, show p - 1 = 2 * k by omega]
    ring
  obtain ⟨h, hsupp, hsum⟩ := exists_weights
    (T := {c | IsGood f fun v : Fin (2 * (M + 1) + 1) =>
      Multiplicative.ofAdd (rootedLabel (c + γ) v)}) (b := carryProduct) fun z hz hzT => by
    by_cases hne : (nonTverbergLabelings f fun v => rootedLabel γ v).Nonempty
    · obtain ⟨φ, t, hφ, hcont⟩ := exists_labelCover hn.symm (Nat.succ_pos M) hf _ hne
      refine sum_carryProduct_mul_eq_zero (nonTverbergLabelings_add f _) hφ
        (fun i _ g => hcont i g) hz fun c hc h => hzT c hc ?_
      simpa only [Set.mem_ofPred_eq, rootedLabel_add, rootedLabeling] using h
    · refine sum_eq_zero fun c _ => mul_eq_zero_of_right _ (by_contra fun hc => hne
        ⟨rootedLabeling c, fun h => hzT c hc ?_⟩)
      simpa only [Set.mem_ofPred_eq, rootedLabel_add, rootedLabeling] using h
  exact ⟨h, 1, one_ne_zero, hsupp, fun z hz => by rw [hsum z hz, one_mul]⟩

end TopComb.TverbergNumbers
