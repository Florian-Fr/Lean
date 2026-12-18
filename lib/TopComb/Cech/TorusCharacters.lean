module

public import TopComb.Cech.CircleIsotropy
public import TopComb.TransformationGroups.ToralSubgroups
public import TauCeti.Analysis.Fourier.AddCircle

/-!
# Circle subgroups and characters of tori

Bredon, *Introduction to Compact Transformation Groups*, Theorem III.10.12 (p. 164) and the first
step of its proof (p. 165): "since the circle subgroups are dense in `Tᵏ`, there is one, say `S`,
with no stationary points". Here `Tᵏ = Fin k → Circle`.

* `TopComb.Cech.torusCircle c`: the homomorphism `Circle → Tᵏ`, `w ↦ (w^{c_j})_j`, for
  `c : Fin k → ℤ`; its image is a circle subgroup of `Tᵏ` (for `c ≠ 0`).
* `TopComb.Cech.torusChar a`: the character `Tᵏ → Circle`, `t ↦ ∏_j t_j^{a_j}`. Every continuous
  homomorphism `Tᵏ → Circle` is one of these (`TopComb.Cech.exists_eq_torusChar`, from the
  classification of the continuous endomorphisms of the circle in TauCeti), and `a` is
  determined by the character (`TopComb.Cech.torusChar_injective`).
* `TopComb.Cech.codimOneSubtori k`: the subtori of `Tᵏ` of dimension `k − 1`, encoded as the
  kernels of the characters `torusChar a` with `a` primitive (the greatest common divisor of the
  `a_j` is `1`).
* `TopComb.Cech.exists_torusCircle_fixedPoints_eq_empty`: if `Tᵏ` acts continuously on a `T₁`
  space with finitely many isotropy groups and without stationary points, some circle subgroup
  `torusCircle c` has no fixed points. An element `g` of `2`-power order lying in no proper
  isotropy group exists by density (Lemma III.10.1), and `g` lies on the circle subgroup
  `torusCircle c` through `exp (2π / N)`.
-/

@[expose] public section

noncomputable section

open Set MulAction

namespace TopComb.Cech

variable {k : ℕ}

section Characters

/-- **The circle subgroup with weights `c`**: the homomorphism `Circle → Tᵏ`,
`w ↦ (w^{c_j})_j`. -/
def torusCircle (c : Fin k → ℤ) : Circle →* (Fin k → Circle) :=
  MonoidHom.pi fun j => zpowGroupHom (c j)

/-- `φ_c(w)_j = w^{c_j}`. -/
theorem torusCircle_apply (c : Fin k → ℤ) (w : Circle) (j : Fin k) :
    torusCircle c w j = w ^ c j :=
  rfl

/-- **The circle subgroup map is continuous.** -/
theorem continuous_torusCircle (c : Fin k → ℤ) : Continuous (torusCircle c) :=
  continuous_pi fun j => continuous_id.zpow (c j)

/-- **The character with weights `a`**: `Tᵏ → Circle`, `t ↦ ∏_j t_j^{a_j}`. -/
def torusChar (a : Fin k → ℤ) : (Fin k → Circle) →* Circle where
  toFun t := ∏ j, t j ^ a j
  map_one' := by simp
  map_mul' s t := by simp only [Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]

/-- `χ_a(t) = ∏_j t_j^{a_j}`. -/
theorem torusChar_apply (a : Fin k → ℤ) (t : Fin k → Circle) :
    torusChar a t = ∏ j, t j ^ a j :=
  rfl

/-- **The characters `χ_a` are continuous.** -/
theorem continuous_torusChar (a : Fin k → ℤ) : Continuous (torusChar a) :=
  show Continuous fun t : Fin k → Circle => ∏ j, t j ^ a j from
    continuous_finsetProd _ fun j _ => (continuous_apply j).zpow (a j)

/-- **`χ_a` on the `j`-th coordinate circle** is `w ↦ w^{a_j}`. -/
theorem torusChar_mulSingle (a : Fin k → ℤ) (j : Fin k) (w : Circle) :
    torusChar a (Pi.mulSingle j w) = w ^ a j := by
  simp [torusChar_apply, Pi.mulSingle_apply]

/-- `χ_a ∘ φ_c` is `w ↦ w^{⟨a, c⟩}`. -/
theorem torusChar_torusCircle (a c : Fin k → ℤ) (w : Circle) :
    torusChar a (torusCircle c w) = w ^ ∑ j, c j * a j := by
  have h (s : Finset (Fin k)) : w ^ (∑ j ∈ s, c j * a j) = ∏ j ∈ s, w ^ (c j * a j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add, ih]
  rw [torusChar_apply, h]
  exact Finset.prod_congr rfl fun j _ => by rw [torusCircle_apply, zpow_mul]

/-- `χ_{d a} = χ_a^d`. -/
theorem torusChar_smul (d : ℤ) (a : Fin k → ℤ) (t : Fin k → Circle) :
    torusChar (d • a) t = torusChar a t ^ d := by
  rw [torusChar_apply, torusChar_apply, ← Finset.prod_zpow]
  exact Finset.prod_congr rfl fun j _ => by
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, zpow_mul]

/-- `χ_{-a} = χ_a⁻¹`. -/
theorem torusChar_neg (a : Fin k → ℤ) (t : Fin k → Circle) :
    torusChar (-a) t = (torusChar a t)⁻¹ := by
  rw [← neg_one_smul ℤ a, torusChar_smul, zpow_neg_one]

/-- **The integer powers of the circle are determined by the exponent.** -/
theorem eq_of_forall_zpow_eq_circle {m n : ℤ} (h : ∀ w : Circle, w ^ m = w ^ n) : m = n := by
  obtain ⟨_, -, huniq⟩ := (⟨zpowGroupHom m, continuous_zpow m⟩ :
    Circle →ₜ* Circle).existsUnique_circle_eq_zpow
  exact (huniq m fun _ => rfl).trans (huniq n h).symm

/-- **A character determines its weights.** -/
theorem torusChar_injective {a b : Fin k → ℤ} (h : ∀ t, torusChar a t = torusChar b t) :
    a = b :=
  funext fun j => eq_of_forall_zpow_eq_circle fun w => by
    rw [← torusChar_mulSingle, ← torusChar_mulSingle, h]

/-- **Every continuous character of `Tᵏ` is a `torusChar`** (Pontryagin duality for tori): its
restrictions to the coordinate circles are powers (TauCeti's
`ContinuousMonoidHom.existsUnique_circle_eq_zpow`). -/
theorem exists_eq_torusChar (ψ : (Fin k → Circle) →* Circle) (hψ : Continuous ψ) :
    ∃ b : Fin k → ℤ, ∀ t, ψ t = torusChar b t := by
  have h (j : Fin k) : ∃ n : ℤ, ∀ w : Circle, ψ (Pi.mulSingle j w) = w ^ n :=
    (⟨ψ.comp (MonoidHom.mulSingle (fun _ : Fin k => Circle) j),
      hψ.comp (continuous_mulSingle (A := fun _ : Fin k => Circle) j)⟩ :
        Circle →ₜ* Circle).existsUnique_circle_eq_zpow.exists
  choose b hb using h
  refine ⟨b, fun t => ?_⟩
  calc ψ t = ψ (∏ j, Pi.mulSingle j (t j)) := congrArg ψ (Finset.univ_prod_mulSingle t).symm
    _ = ∏ j, ψ (Pi.mulSingle j (t j)) := map_prod ψ _ _
    _ = torusChar b t := by simp only [hb, torusChar_apply]

/-- **Nonzero powers of the circle are surjective.** -/
theorem zpow_surjective_circle {n : ℤ} (hn : n ≠ 0) :
    Function.Surjective fun w : Circle => w ^ n := by
  intro z
  obtain ⟨w, hw⟩ := TopComb.exists_pow_eq_circle (Int.natAbs_pos.2 hn) z
  rcases Int.natAbs_eq n with h | h
  · exact ⟨w, show w ^ n = z by rw [h, zpow_natCast, hw]⟩
  · exact ⟨w⁻¹, show w⁻¹ ^ n = z by rw [h, inv_zpow', neg_neg, zpow_natCast, hw]⟩

/-- **A character with nonzero weights is surjective.** -/
theorem torusChar_surjective {a : Fin k → ℤ} (ha : a ≠ 0) : Function.Surjective (torusChar a) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 ha
  intro z
  obtain ⟨w, hw⟩ := zpow_surjective_circle hj z
  exact ⟨Pi.mulSingle j w, (torusChar_mulSingle a j w).trans hw⟩

/-- **The subtori of `Tᵏ` of dimension `k − 1`**, as the kernels of the characters `torusChar a`
with primitive weights `a` (the greatest common divisor of the `a_j` is `1`). -/
def codimOneSubtori (k : ℕ) : Set (Subgroup (Fin k → Circle)) :=
  {H | ∃ a : Fin k → ℤ, Finset.univ.gcd a = 1 ∧ H = (torusChar a).ker}

/-- **Primitive part of a weight**: `b = d a` with `a` primitive and `d ≠ 0`, for `b ≠ 0`. -/
theorem exists_primitive_smul {b : Fin k → ℤ} (hb : b ≠ 0) :
    ∃ (d : ℤ) (a : Fin k → ℤ), d ≠ 0 ∧ Finset.univ.gcd a = 1 ∧ b = d • a := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hb
  obtain ⟨a, ha, hg⟩ := Finset.extract_gcd b ⟨j, Finset.mem_univ j⟩
  refine ⟨Finset.univ.gcd b, a, fun h0 => hj ?_, hg, funext fun i => ha i (Finset.mem_univ i)⟩
  exact Finset.gcd_eq_zero_iff.1 h0 j (Finset.mem_univ j)

/-- **Primitive weights are nonzero.** -/
theorem ne_zero_of_gcd_eq_one {a : Fin k → ℤ} (ha : Finset.univ.gcd a = 1) : a ≠ 0 := by
  rintro rfl
  have : Finset.univ.gcd (0 : Fin k → ℤ) = 0 := Finset.gcd_eq_zero_iff.2 fun _ _ => rfl
  rw [this] at ha
  exact zero_ne_one ha

/-- **Proportional primitive weights agree up to sign**: if `d a = d' a'` with `a`, `a'`
primitive and `d ≠ 0`, then `a' = a` or `a' = −a`. -/
theorem eq_or_eq_neg_of_smul_eq {a a' : Fin k → ℤ} {d d' : ℤ} (hd : d ≠ 0)
    (ha : Finset.univ.gcd a = 1) (ha' : Finset.univ.gcd a' = 1) (h : d • a = d' • a') :
    a' = a ∨ a' = -a := by
  have hg : normalize d = normalize d' := by
    have e1 : (Finset.univ.gcd fun j => d * a j) = normalize d * Finset.univ.gcd a :=
      Finset.gcd_mul_left
    have e2 : (Finset.univ.gcd fun j => d' * a' j) = normalize d' * Finset.univ.gcd a' :=
      Finset.gcd_mul_left
    rw [ha, mul_one] at e1
    rw [ha', mul_one] at e2
    rw [← e1, ← e2]
    exact congrArg (Finset.univ.gcd) (funext fun j => congrFun h j)
  rcases Int.associated_iff.1 (normalize_eq_normalize_iff_associated.1 hg).symm with hdd | hdd
  · left
    funext j
    have := congrFun h j
    simp only [Pi.smul_apply, smul_eq_mul, hdd] at this
    exact (mul_left_cancel₀ hd this).symm
  · right
    funext j
    have := congrFun h j
    simp only [Pi.smul_apply, smul_eq_mul, hdd, neg_mul] at this
    have h2 : d * a j = d * (-a' j) := by rw [this, mul_neg]
    rw [Pi.neg_apply, mul_left_cancel₀ hd h2, neg_neg]

/-- **Characters with proportional weights have the same kernel up to sign**: the kernels of
`torusChar a` and `torusChar (−a)` agree. -/
theorem ker_torusChar_neg (a : Fin k → ℤ) : (torusChar (-a)).ker = (torusChar a).ker := by
  ext t
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, torusChar_neg, inv_eq_one]

end Characters

section Density

/-- **Points of finite order lie on circle subgroups**: if `gᴺ = 1` with `N > 0`, then
`g = torusCircle c (exp (2π / N))` for some `c`. -/
theorem exists_eq_torusCircle_of_pow_eq_one {g : Fin k → Circle} {N : ℕ} (hN : 0 < N)
    (hg : g ^ N = 1) :
    ∃ c : Fin k → ℤ, g = torusCircle c (Circle.exp (2 * Real.pi / N)) := by
  have h (j : Fin k) : ∃ n : ℤ, g j = Circle.exp (2 * Real.pi / N) ^ n := by
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective (g j)
    have h1 : Circle.exp ((N : ℤ) • θ) = 1 := by
      rw [Circle.exp_zsmul, hθ, zpow_natCast, ← Pi.pow_apply, hg, Pi.one_apply]
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h1
    refine ⟨n, ?_⟩
    rw [← hθ, ← Circle.exp_zsmul]
    congr 1
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [zsmul_eq_mul, Int.cast_natCast] at hn
    rw [zsmul_eq_mul]
    field_simp
    linarith
  choose c hc using h
  exact ⟨c, funext fun j => (hc j).trans (torusCircle_apply c _ j).symm⟩

variable {Z : Type*} [TopologicalSpace Z] [T1Space Z] [MulAction (Fin k → Circle) Z]
  [ContinuousSMul (Fin k → Circle) Z]

/-- **A circle subgroup without fixed points** (Bredon, *Introduction to Compact Transformation
Groups*, proof of Theorem III.10.12, p. 165: "since the circle subgroups are dense in `Tᵏ`, there is
one, say `S`, with no stationary points"): if `Tᵏ` acts continuously on a `T₁` space with finitely
many isotropy groups and without stationary points, then some circle subgroup `torusCircle c`
has no fixed points. -/
theorem exists_torusCircle_fixedPoints_eq_empty
    (hfin : (range fun z : Z => stabilizer (Fin k → Circle) z).Finite)
    (hfix : fixedPoints (Fin k → Circle) Z = ∅) :
    ∃ c : Fin k → ℤ, fixedPoints (torusCircle c).range Z = ∅ := by
  obtain ⟨g, ⟨m, hm⟩, hg⟩ :=
    exists_fixedPoints_eq_zpowers hfin (dense_torus_orderOf_eq_prime_pow k Nat.prime_two)
  have hpow : g ^ (2 ^ m) = 1 := by rw [← hm]; exact pow_orderOf_eq_one g
  obtain ⟨c, hc⟩ := exists_eq_torusCircle_of_pow_eq_one (pow_pos two_pos m) hpow
  refine ⟨c, eq_empty_of_forall_notMem fun z hz => ?_⟩
  have hzg : z ∈ fixedPoints (Subgroup.zpowers g) Z := by
    rw [mem_fixedPoints_zpowers_iff]
    exact hz ⟨g, hc ▸ MonoidHom.mem_range.2 ⟨_, rfl⟩⟩
  rw [← hg, hfix] at hzg
  exact hzg

end Density

end TopComb.Cech
