module

public import TopComb.BrieskornFibres.DifferenceClass
public import TopComb.FramedManifolds.SphereLoops

@[expose] public section

/-!
# A generating class of the cohomology of a Brieskorn fibre

Let `V` be the compact fibre of `f = x_u³ + x_v^q + ∑ zⱼ²` in `m + 2` variables, let `s` and `t` be
the operators on `H = H^{m+1}(V; ℝ)` of the rotations of `x_u` by `2π/3` and of `x_v` by `2π/q`, and
let `e = Q_π^* τ`, where `τ` is a nonzero class of `ℝ^{m+2} - 0` of degree `m + 1`.

* `TopComb.BrieskornFibres.linearIndependent_rootRep`: the classes `s^α t^β e`, `0 ≤ α < 2`,
  `0 ≤ β < q - 1`, are linearly independent.
* `TopComb.BrieskornFibres.span_rootRep_eq_top`: the classes `s^α t^β e` generate `H`.
* `TopComb.BrieskornFibres.rootRep_turnRoot`: the map `x ↦ (e^{2πi/aᵢ} xᵢ)` acts on `H` as
  `(-1)^m s t`.
* `TopComb.BrieskornFibres.bijective_rootRep_turnRoot_sub_one`: if `m` and `q` are odd, then the
  difference of this operator and the identity is bijective.
-/

noncomputable section

open Set Function Topology ContinuousMap TopComb.FramedManifolds Module

open scoped Real

namespace TopComb.BrieskornFibres

/-! ### A nonzero class of the punctured space -/

/-- **The cohomology of `ℝ^ι - 0`** in degree `|ι| - 1 > 0` is not zero. -/
theorem nontrivial_absH_punct {ι : Type} [Fintype ι] {N : ℕ} (hN : 0 < N)
    (hι : Fintype.card ι = N + 1) : Nontrivial (AbsH ℝ (Punct ι) N) := by
  let L : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (N + 1)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFinOfCardEq hι)
  have h₀ (z : Sph N) : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.1 z.2
  let i : C(Sph N, Punct ι) := ⟨fun z => ⟨L.symm z.1, fun h => by
      have h₁ := h₀ z
      rw [← L.symm.norm_map, h, norm_zero] at h₁
      exact zero_ne_one h₁⟩, (L.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hpos (y : Punct ι) : ‖y.1‖ ≠ 0 := norm_ne_zero_iff.2 y.2
  have hc : Continuous fun y : Punct ι => y.1 := continuous_subtype_val
  have hmem (y : Punct ι) : ‖y.1‖⁻¹ • L y.1 ∈ Metric.sphere 0 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, L.norm_map,
      inv_mul_cancel₀ (hpos y)]
  have hr : Continuous fun y : Punct ι => ‖y.1‖⁻¹ • L y.1 :=
    (hc.norm.inv₀ hpos).smul (L.continuous.comp hc)
  let r : C(Punct ι, Sph N) := ⟨fun y => ⟨‖y.1‖⁻¹ • L y.1, hmem y⟩, hr.subtype_mk _⟩
  have h : r.comp i = ContinuousMap.id _ := ContinuousMap.ext fun z => Subtype.ext (by
    change ‖L.symm z.1‖⁻¹ • L (L.symm z.1) = z.1
    rw [L.symm.norm_map, h₀, inv_one, one_smul, L.apply_symm_apply])
  have h₁ : Nontrivial (AbsH ℝ (Sph N) N) :=
    Module.nontrivial_of_finrank_pos (R := ℝ)
      (one_pos.trans_eq (hasSphereCohomology_sph (k := ℝ) N hN).finrank_eq.symm)
  refine Function.Injective.nontrivial (f := absPull (k := ℝ) r N)
    (LeftInverse.injective (g := absPull (k := ℝ) i N) fun x => ?_)
  rw [absPull_absPull, h, absPull_id]

/-! ### Operators of roots of unity -/

variable {ι : Type} [Fintype ι] [DecidableEq ι] {a : ι → ℕ} [hz : ∀ i, NeZero (a i)] {u v : ι}

section Vanishing

variable {p q : ℕ} [NeZero p] [NeZero q] {huv : u ≠ v} {hu : a u = p} {hv : a v = q}

/-- **The class** `J^* (g · Q_π^* τ)` is `0` unless `g = (α, β)` with `α, β ∈ {0, 1}`. -/
theorem absPull_sphereMap_eq_zero (ha : ∀ i, 2 ≤ a i) (hp : 3 ≤ p) (hq : 3 ≤ q)
    (g : ZMod p × ZMod q) (hg : ¬((g.1 = 0 ∨ g.1 = 1) ∧ (g.2 = 0 ∨ g.2 = 1))) {N : ℕ} (hN : 0 < N)
    (τ : AbsH ℝ (Punct ι) N) : absPull (sphereMap ha) N
      (rootRep a N (pairRoot a huv hu hv g) (absPull (baseMap ha) N τ)) = 0 := by
  have h : absPull (sphereMap ha) N
      (rootRep a N (pairRoot a huv hu hv g) (absPull (baseMap ha) N τ)) =
      absPull ((baseMap ha).comp ((rootMap (pairRoot a huv hu hv g)).comp (sphereMap ha))) N τ := by
    change absPull _ N (absPull _ N (absPull _ N τ)) = _
    rw [absPull_absPull, absPull_absPull]
  rw [h]
  exact absPull_eq_zero_of_not_bothPos (u := u) (v := v)
    (fun y hy => hg (baseMap_sphereMap_not_pos ha hp hq g y hy)) hN τ

omit [DecidableEq ι] in
/-- **The class** `J^* Q_π^* τ` is `τ`. -/
theorem absPull_sphereMap_baseMap (ha : ∀ i, 2 ≤ a i) (N : ℕ) (τ : AbsH ℝ (Punct ι) N) :
    absPull (sphereMap ha) N (absPull (baseMap ha) N τ) = τ := by
  rw [absPull_absPull, absPull_eq_of_homotopy (homotopic_baseMap_sphereMap ha).some, absPull_id]

omit [Fintype ι] hz in
theorem natCast_sub_eq {q b b' : ℕ} (h : b ≤ b') (hb : b' + 1 < q)
    (h' : (b : ZMod q) - b' = 0 ∨ (b : ZMod q) - b' = 1) : b = b' := by
  rcases h' with h' | h'
  · have := (ZMod.natCast_eq_natCast_iff _ _ _).1 (sub_eq_zero.1 h')
    exact Nat.ModEq.eq_of_lt_of_lt this (by omega) (by omega)
  · have h₁ : ((b : ℕ) : ZMod q) = ((1 + b' : ℕ) : ZMod q) := by
      push_cast
      linear_combination h'
    have := Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff _ _ _).1 h₁)
      (by omega) (by omega)
    omega

/-- **Linear independence** of the classes `s^α t^β e`, `0 ≤ α < p - 1`, `0 ≤ β < q - 1`. -/
theorem linearIndependent_rootRep (huv : u ≠ v) (hu : a u = p) (hv : a v = q) (ha : ∀ i, 2 ≤ a i)
    (hp : 3 ≤ p) (hq : 3 ≤ q) {N : ℕ} (hN : 0 < N) {τ : AbsH ℝ (Punct ι) N} (hτ : τ ≠ 0) :
    LinearIndependent ℝ fun g : Fin (p - 1) × Fin (q - 1) =>
      rootRep a N (pairRoot a huv hu hv ((g.1 : ℕ), (g.2 : ℕ))) (absPull (baseMap ha) N τ) := by
  set e := absPull (baseMap ha) N τ with he
  rw [Fintype.linearIndependent_iff]
  intro w hw
  by_contra! hne
  obtain ⟨g₁, hg₁⟩ := hne
  -- the last index with a nonzero coefficient
  let S : Finset (Fin (p - 1) × Fin (q - 1)) := Finset.univ.filter fun g => w g ≠ 0
  have hS : S.Nonempty := ⟨g₁, by simpa [S] using hg₁⟩
  obtain ⟨g₀, hg₀, hmax⟩ := S.exists_max_image (fun g => p * (g.2 : ℕ) + g.1) hS
  have hw₀ : w g₀ ≠ 0 := by simpa [S] using hg₀
  let l : AbsH ℝ (Fibre a) N →ₗ[ℝ] AbsH ℝ (Punct ι) N := absPull (sphereMap ha) N ∘ₗ
    rootRep a N (pairRoot a huv hu hv (-((g₀.1 : ℕ) : ZMod p), -((g₀.2 : ℕ) : ZMod q)))
  have hl (g : Fin (p - 1) × Fin (q - 1)) :
      l (rootRep a N (pairRoot a huv hu hv ((g.1 : ℕ), (g.2 : ℕ))) e) =
        absPull (sphereMap ha) N (rootRep a N (pairRoot a huv hu hv
          (((g.1 : ℕ) : ZMod p) - (g₀.1 : ℕ), ((g.2 : ℕ) : ZMod q) - (g₀.2 : ℕ))) e) := by
    change absPull _ N ((rootRep a N _ * rootRep a N _) e) = _
    rw [← map_mul, ← pairRoot_add]
    congr 5
    exact Prod.ext (by rw [Prod.fst_add, neg_add_eq_sub]) (by rw [Prod.snd_add, neg_add_eq_sub])
  have h₁ : ∀ g, g ≠ g₀ →
      w g • l (rootRep a N (pairRoot a huv hu hv ((g.1 : ℕ), (g.2 : ℕ))) e) = 0 := by
    intro g hg
    by_cases hwg : w g = 0
    · rw [hwg, zero_smul]
    have hle : p * (g.2 : ℕ) + g.1 ≤ p * (g₀.2 : ℕ) + g₀.1 := hmax g (by simpa [S] using hwg)
    rw [hl g, he, absPull_sphereMap_eq_zero ha hp hq _ (fun h => hg ?_) hN, smul_zero]
    have k₁ := g.1.2
    have k₂ := g₀.1.2
    have k₃ := g.2.2
    have k₄ := g₀.2.2
    have h₂ : (g.2 : ℕ) ≤ g₀.2 := by
      by_contra! h₂
      have : p * ((g₀.2 : ℕ) + 1) ≤ p * g.2 := Nat.mul_le_mul_left _ h₂
      rw [mul_add] at this
      omega
    have h₃ : (g.2 : ℕ) = g₀.2 := natCast_sub_eq h₂ (by omega) h.2
    rw [h₃] at hle
    have h₄ : (g.1 : ℕ) = g₀.1 := natCast_sub_eq (by omega) (by omega) h.1
    exact Prod.ext (Fin.ext h₄) (Fin.ext h₃)
  have h₂ := congrArg l hw
  rw [map_sum, map_zero, Finset.sum_eq_single g₀ (fun g _ hg => by rw [map_smul, h₁ g hg])
    (fun h => absurd (Finset.mem_univ _) h), map_smul, hl, sub_self, sub_self] at h₂
  change w g₀ • absPull _ N (rootRep a N (pairRoot a huv hu hv 0) e) = 0 at h₂
  rw [pairRoot_zero, map_one, one_apply_eq_self, he, absPull_sphereMap_baseMap] at h₂
  exact (smul_ne_zero hw₀ hτ) h₂

end Vanishing

/-- **An operator `T` of odd order** on a real vector space: `T + 1` is bijective. -/
theorem bijective_add_one_of_pow_eq_one {V : Type*} [AddCommGroup V] [Module ℝ V] (T : End ℝ V)
    {k : ℕ} (hk : Odd k) (hT : T ^ k = 1) : Bijective ⇑(T + 1) := by
  have h₁ : (T + 1) * ∑ i ∈ Finset.range k, (-T) ^ i = 1 + 1 := by
    have h := mul_neg_geom_sum (-T) k
    rwa [hk.neg_pow, hT, sub_neg_eq_add, sub_neg_eq_add, add_comm 1 T] at h
  have h₃ : (∑ i ∈ Finset.range k, (-T) ^ i) * (T + 1) = 1 + 1 := by
    have h := geom_sum_mul_neg (-T) k
    rwa [hk.neg_pow, hT, sub_neg_eq_add, sub_neg_eq_add, add_comm 1 T] at h
  have h₄ (x : V) : (1 + 1 : End ℝ V) x = (2 : ℝ) • x := by
    rw [LinearMap.add_apply, one_apply_eq_self, two_smul]
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    have h := h₄ x
    rw [← h₃, mul_apply_eq_comp, hx, map_zero] at h
    exact (smul_eq_zero.1 h.symm).resolve_left two_ne_zero
  · intro y
    refine ⟨(2 : ℝ)⁻¹ • (∑ i ∈ Finset.range k, (-T) ^ i) y, ?_⟩
    rw [map_smul, ← mul_apply_eq_comp, h₁, h₄, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

section Generation

variable {n m q : ℕ} [NeZero q] [hn : Fact (2 * Fintype.card ι = n + 3)] [Nonempty (Brieskorn a)]

include hn

/-- **The classes `s^α t^β e` generate** the cohomology in degree `m + 1`. -/
theorem span_rootRep_eq_top (hm : Fintype.card ι = m + 2) (huv : u ≠ v) (hu : a u = 3)
    (hv : a v = q) (h₂ : ∀ j, j ≠ u → j ≠ v → a j = 2) (ha : ∀ i, 2 ≤ a i) (hq : 3 ≤ q)
    {τ : AbsH ℝ (Punct ι) (m + 1)} (hτ : τ ≠ 0) :
    Submodule.span ℝ (range fun g : ZMod 3 × ZMod q =>
      rootRep a (m + 1) (pairRoot a huv hu hv g) (absPull (baseMap ha) (m + 1) τ)) = ⊤ := by
  obtain ⟨hf, hd⟩ := finrank_absH_fibre (n := n) hm huv hu h₂ m
  rw [ite_eq_left rfl, hv] at hd
  have h := linearIndependent_rootRep huv hu hv ha le_rfl hq m.succ_pos hτ
  have h₁ := h.span_eq_top_of_card_eq_finrank' (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hd])
  rw [eq_top_iff, ← h₁]
  refine Submodule.span_mono ?_
  rintro _ ⟨g, rfl⟩
  exact ⟨_, rfl⟩

/-- The operator of the sign change of one coordinate with exponent `2` is `-1`. -/
theorem rootRep_coordRoot_neg_one {i : ι} (hi : a i = 2) (h : (-1 : ℂ) ^ a i = 1) (j : ℕ) :
    rootRep a (j + 1) (coordRoot a i h) = -1 := by
  have h₁ : IsPrimitiveRoot (-1 : ℂ) (a i) := hi ▸ IsPrimitiveRoot.neg_one 0 (by norm_num)
  have h₂ : ∑ k ∈ Finset.range (a i), rootRep a (j + 1) (coordRoot a i h) ^ k = 0 :=
    sum_rootRep_pow_eq_zero (n := n) i h₁ j
  rw [show Finset.range (a i) = Finset.range 2 from congrArg _ hi,
    Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one] at h₂
  exact eq_neg_of_add_eq_zero_right h₂

omit [Fintype ι] hz hn [Nonempty (Brieskorn a)] in
theorem sign_mem_rootFamily (S : Finset ι) (hS : ∀ i ∈ S, a i = 2) :
    (fun i => if i ∈ S then (-1 : ℂ) else 1) ∈ rootFamily a := fun i => by
  by_cases hi : i ∈ S
  · simp [hi, hS i hi]
  · simp [hi]

/-- **The sign changes** of the coordinates of a set `S` with exponents `2` act as `(-1)^{|S|}`. -/
theorem rootRep_sign (S : Finset ι) (hS : ∀ i ∈ S, a i = 2) (j : ℕ) :
    rootRep a (j + 1) ⟨_, sign_mem_rootFamily S hS⟩ = (-1) ^ S.card := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty, pow_zero, ← map_one (rootRep a (j + 1))]
    exact congrArg _ (Subtype.ext (funext fun i => by simp))
  | insert i S hi ih =>
    have hi₂ := hS i (Finset.mem_insert_self i S)
    have h : (-1 : ℂ) ^ a i = 1 := by rw [hi₂]; norm_num
    have h₁ : (⟨_, sign_mem_rootFamily (insert i S) hS⟩ : rootFamily a) = coordRoot a i h *
        ⟨_, sign_mem_rootFamily S fun k hk => hS k (Finset.mem_insert_of_mem hk)⟩ := by
      refine Subtype.ext (funext fun k => ?_)
      change (if k ∈ insert i S then (-1 : ℂ) else 1) =
        WeightedCone.single i (-1) k * if k ∈ S then (-1 : ℂ) else 1
      by_cases hk : k = i
      · subst hk
        simp [hi, WeightedCone.single]
      · simp [hk, WeightedCone.single]
    rw [h₁, map_mul, ih fun k hk => hS k (Finset.mem_insert_of_mem hk),
      rootRep_coordRoot_neg_one (n := n) hi₂, Finset.card_insert_of_notMem hi, pow_succ']

omit [Fintype ι] [DecidableEq ι] hn [Nonempty (Brieskorn a)] in
variable (a) in
/-- **The family** `(e^{2πi/aᵢ})ᵢ`. -/
def turnRoot : rootFamily a :=
  ⟨fun i => Complex.exp ((2 * π / a i : ℝ) * Complex.I), fun i => by
    have hi : (a i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hz i).ne
    rw [← Complex.exp_nat_mul, show (a i : ℂ) * (((2 * π / a i : ℝ) : ℂ) * Complex.I) =
      2 * π * Complex.I by push_cast; field_simp, Complex.exp_two_pi_mul_I]⟩

/-- **The operator of `x ↦ (e^{2πi/aᵢ} xᵢ)`** is `(-1)^m s t`. -/
theorem rootRep_turnRoot {p : ℕ} [NeZero p] (hm : Fintype.card ι = m + 2) (huv : u ≠ v)
    (hu : a u = p) (hv : a v = q) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (h₂ : ∀ j, j ≠ u → j ≠ v → a j = 2) (j : ℕ) :
    rootRep a (j + 1) (turnRoot a) =
      (-1) ^ m * rootRep a (j + 1) (pairRoot a huv hu hv (1, 1)) := by
  let S : Finset ι := (Finset.univ.erase u).erase v
  have hS (i : ι) : i ∈ S ↔ i ≠ v ∧ i ≠ u := by simp [S]
  have hc : S.card = m := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨huv.symm, Finset.mem_univ v⟩),
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hm]
    rfl
  have hS₂ : ∀ i ∈ S, a i = 2 := fun i hi => h₂ i ((hS i).1 hi).2 ((hS i).1 hi).1
  have hexp {r : ℕ} [NeZero r] (hr : 2 ≤ r) : ((ZMod.toCircle (1 : ZMod r) : Circle) : ℂ) =
      Complex.exp ((2 * π / r : ℝ) * Complex.I) := by
    have : Fact (1 < r) := ⟨hr⟩
    rw [toCircle_eq_exp, ZMod.val_one, Nat.cast_one, mul_one]
  have h : turnRoot a = ⟨_, sign_mem_rootFamily S hS₂⟩ * pairRoot a huv hu hv (1, 1) := by
    refine Subtype.ext (funext fun i => ?_)
    change Complex.exp ((2 * π / a i : ℝ) * Complex.I) = (if i ∈ S then (-1 : ℂ) else 1) *
      (pairRoot a huv hu hv (1, 1)).1 i
    by_cases h₁ : i = u
    · subst h₁
      rw [ite_eq_right fun h => ((hS _).1 h).2 rfl, one_mul, pairRoot_left, hu, hexp hp]
    · by_cases h₃ : i = v
      · subst h₃
        rw [ite_eq_right fun h => ((hS _).1 h).1 rfl, one_mul, pairRoot_right, hv, hexp hq]
      · have h₄ : (pairRoot a huv hu hv (1, 1)).1 i = 1 :=
          (ite_eq_right h₁).trans (ite_eq_right h₃)
        rw [ite_eq_left ((hS i).2 ⟨h₃, h₁⟩), h₄, h₂ i h₁ h₃, mul_one,
          show (((2 * π / (2 : ℕ) : ℝ) : ℂ)) * Complex.I = π * Complex.I by push_cast; ring,
          Complex.exp_pi_mul_I]
  rw [h, map_mul, rootRep_sign (n := n) S hS₂ j, hc]

omit hn [Nonempty (Brieskorn a)] in
theorem rootRep_pairRoot_pow {p : ℕ} [NeZero p] (huv : u ≠ v) (hu : a u = p) (hv : a v = q)
    (j : ℕ) : rootRep a j (pairRoot a huv hu hv (1, 1)) ^ (p * q) = 1 := by
  rw [← map_pow, ← map_one (rootRep a j)]
  congr 1
  refine Subtype.ext (funext fun i => ?_)
  change (ite _ _ _ : ℂ) ^ (p * q) = 1
  split_ifs
  · rw [pow_mul, toCircle_pow, one_pow]
  · rw [mul_comm, pow_mul, toCircle_pow, one_pow]
  · exact one_pow _

/-- **The operator of `x ↦ (e^{2πi/aᵢ} xᵢ)` minus the identity** is bijective, for `m` odd and odd
exponents `p`, `q`. -/
theorem bijective_rootRep_turnRoot_sub_one {p : ℕ} [NeZero p] (hm : Fintype.card ι = m + 2)
    (hmo : Odd m) (huv : u ≠ v) (hu : a u = p) (hv : a v = q) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hpo : Odd (p * q)) (h₂ : ∀ j, j ≠ u → j ≠ v → a j = 2) (j : ℕ) :
    Bijective ⇑(rootRep a (j + 1) (turnRoot a) - 1) := by
  have hr := rootRep_turnRoot (n := n) hm huv hu hv hp hq h₂ j
  rw [hmo.neg_one_pow, neg_one_mul] at hr
  set T := rootRep a (j + 1) (pairRoot a huv hu hv (1, 1))
  have hT : T ^ (p * q) = 1 := rootRep_pairRoot_pow huv hu hv (j + 1)
  have h₅ : Bijective ⇑(T + 1) := bijective_add_one_of_pow_eq_one T hpo hT
  have h₆ : rootRep a (j + 1) (turnRoot a) - 1 = -(T + 1) := by
    rw [hr, neg_add, sub_eq_add_neg]
  rw [h₆]
  exact (LinearEquiv.neg ℝ).bijective.comp h₅

end Generation

end TopComb.BrieskornFibres
