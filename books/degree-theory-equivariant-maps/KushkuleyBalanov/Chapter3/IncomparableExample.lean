module

public import KushkuleyBalanov.Chapter3.ChainExample
public import TopComb.EquivariantHopf.ManifoldClassification.Realization

/-!
# Chapter 3, an example for the degrees of a chain of orbit types

A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*, p. 53. In
Corollary 3.10 the orbit types in `O_*(M, S)` form a chain `H 0 > H 1 > … > H n`, and the degrees of
two equivariant maps `Φ` and `Ψ` from `M` to `S` satisfy

`deg(Φ | M^{H i}) - deg(Ψ | M^{H i}) = ∑_{j ≤ i} a j ⋯ a (i - 1) b j |A / H j|`

with integers `a l` which depend only on the actions. The statement `corollary_3_10` assumes that
the isotropy groups in `H 0` are comparable with the groups of the chain, see `ComparableIsotropy`.
This example shows the role of this condition for the isotropy groups `J` with `dim M^J < dim S^J`,
which do not belong to `O_*(M, S)`.

The group `G = ℤ/2 × ℤ/4` acts on `ℂ⁴` by the characters `1, ζ₁, ζ₂, ζ₁`, where `ζ₁(s, t) = iᵗ` and
`ζ₂(s, t) = (-1)ˢ iᵗ`, and on `V = ℂ⁴` by the characters `1, ζ₁², ζ₁ ζ₂, ζ₁²`. Let `M` and `S` be
the unit spheres. The isotropy groups of `M` are `G`, `K = ker ζ₁`, `J = ker ζ₂` and `e`. The fixed
sets of `G`, `K` and `e` in `M` and `S` are spheres of the same dimensions `1`, `5` and `7`, and
`dim M^J = 3 < 5 = dim S^J`. So `O_*(M, S)` consists of the types of the chain `G > K > e`.

The equivariant map `(x₀, x₁, x₂, x₃) ↦ (x₀, x₁² + x₂², 2 x₁ x₂, x₃²)`, up to a normalization, has
the degrees `1`, `4` and `8` on the fixed sets of `G`, `K` and `e`. For every equivariant map `Φ` it
follows that the degrees `d₀`, `d₁`, `d₂` on these sets satisfy

`4 ∣ d₁` and `d₂ ≡ d₁ + 4 d₀ (mod 8)`.

There is an equivariant map with `d₀ = ± 1` and `d₁ = 0`. The formula of the corollary for this map
and a constant map gives `d₁ = b₀ a₀ + 4 b₁ = 0` and `d₂ = (b₀ a₀ + 4 b₁) a₁ + 8 b₂ ≡ 0 (mod 8)` for
all integers `a₀` and `a₁`, and this is not possible.

* `IncomparableExample.degree_modEq`: the congruence for the degrees;
* `IncomparableExample.exists_map`: the map with `d₀ = ± 1` and `d₁ = 0`;
* `IncomparableExample.example_3_10`: the summary, with all other assumptions of `corollary_3_10`.
-/

@[expose] public section

noncomputable section

open Set Topology Module Metric MulAction TopComb TopComb.OrbitDegree TopComb.HomotopyRep

namespace KushkuleyBalanov.IncomparableExample

open ChainExample (Grp weight₁ weight₂ K mem_K mem_J index_K card_K eq_one_or_eq eq_of_mk_eq
  weight_vanishes_iff)

/-! ### The representations -/

/-- The space `ℂ⁴`. -/
abbrev Space : Type := EuclideanSpace ℂ (Fin 4)

/-- The characters `1, ζ₁, ζ₂, ζ₁`. -/
def sourceCharacters : Fin 4 → Grp →* Circle :=
  ![1, weightCharacter weight₁, weightCharacter weight₂, weightCharacter weight₁]

/-- The characters `1, ζ₁², ζ₁ ζ₂, ζ₁²`. -/
def targetCharacters : Fin 4 → Grp →* Circle :=
  ![1, weightCharacter (weight₁ + weight₁), weightCharacter (weight₁ + weight₂),
    weightCharacter (weight₁ + weight₁)]

/-- The representation of `G` whose unit sphere is `M`. -/
def source : Grp →* (Space ≃ₗᵢ[ℝ] Space) := diagonalRep sourceCharacters

/-- The representation `V` of `G`. -/
def target : Grp →* (Space ≃ₗᵢ[ℝ] Space) := diagonalRep targetCharacters

/-- The unit sphere `M`. -/
abbrev Source : Type := RepSphere source

instance : MulAction Grp (sphere (0 : Space) 1) := sphereAction target

theorem coe_smul_target (g : Grp) (x : sphere (0 : Space) 1) :
    ((g • x : sphere (0 : Space) 1) : Space) = target g x := rfl

/-! ### The isotropy groups and the dimensions -/

theorem stabilizer_cases (x : Source) : stabilizer Grp x = ⊤ ∨ stabilizer Grp x = K ∨
    stabilizer Grp x = ChainExample.J ∨ stabilizer Grp x = ⊥ := by
  have h (g : Grp) : g ∈ stabilizer Grp x ↔ (x.1 1 ≠ 0 ∨ x.1 3 ≠ 0 → weight₁ g.toAdd = 0) ∧
      (x.1 2 ≠ 0 → weight₂ g.toAdd = 0) := by
    refine mem_stabilizer_repSphere.trans ⟨fun h => ⟨fun h₁ => ?_, fun h₁ => ?_⟩, fun h i hi => ?_⟩
    · exact h₁.elim (fun h₁ => (weightCharacter_eq_one_iff _ _).mp (h 1 h₁))
        fun h₁ => (weightCharacter_eq_one_iff _ _).mp (h 3 h₁)
    · exact (weightCharacter_eq_one_iff _ _).mp (h 2 h₁)
    · fin_cases i
      · rfl
      · exact (weightCharacter_eq_one_iff _ _).mpr (h.1 (Or.inl hi))
      · exact (weightCharacter_eq_one_iff _ _).mpr (h.2 hi)
      · exact (weightCharacter_eq_one_iff _ _).mpr (h.1 (Or.inr hi))
  by_cases h₁ : x.1 1 ≠ 0 ∨ x.1 3 ≠ 0 <;> by_cases h₂ : x.1 2 = 0
  · refine Or.inr (Or.inl (Subgroup.ext fun g => (h g).trans ?_))
    exact ⟨fun h => h.1 h₁, fun h => ⟨fun _ => h, fun h' => (h' h₂).elim⟩⟩
  · refine Or.inr (Or.inr (Or.inr ((Subgroup.eq_bot_iff_forall _).mpr fun g hg => ?_)))
    have h₃ := (h g).mp hg
    exact (by decide : ∀ a : ZMod 2 × ZMod 4, weight₁ a = 0 → weight₂ a = 0 → a = 0) g.toAdd
      (h₃.1 h₁) (h₃.2 h₂)
  · exact Or.inl ((Subgroup.eq_top_iff' _).mpr fun g =>
      (h g).mpr ⟨fun h => (h₁ h).elim, fun h => (h h₂).elim⟩)
  · refine Or.inr (Or.inr (Or.inl (Subgroup.ext fun g => (h g).trans ?_)))
    exact ⟨fun h => h.2 h₂, fun h => ⟨fun h' => (h₁ h').elim, fun _ => h⟩⟩

theorem fixed_top_iff (i : Fin 4) :
    (i = 0 ↔ ∀ g ∈ (⊤ : Subgroup Grp), sourceCharacters i g = 1) ∧
      (i = 0 ↔ ∀ g ∈ (⊤ : Subgroup Grp), targetCharacters i g = 1) := by
  have h {w : ZMod 2 × ZMod 4 →+ ZMod 4} (hw : ∃ a, w a ≠ 0) :
      ¬ ∀ g ∈ (⊤ : Subgroup Grp), weightCharacter w g = 1 := fun h => by
    obtain ⟨a, ha⟩ := hw
    exact ha ((weightCharacter_eq_one_iff _ _).mp (h (Multiplicative.ofAdd a) trivial))
  fin_cases i
  · exact ⟨⟨fun _ _ _ => rfl, fun _ => rfl⟩, ⟨fun _ _ _ => rfl, fun _ => rfl⟩⟩
  all_goals
    exact ⟨⟨fun h => absurd h (by decide), fun h' => (h (by decide) h').elim⟩,
      ⟨fun h => absurd h (by decide), fun h' => (h (by decide) h').elim⟩⟩

theorem fixed_K_iff (i : Fin 4) : (i ≠ 2 ↔ ∀ g ∈ K, sourceCharacters i g = 1) ∧
    (i ≠ 2 ↔ ∀ g ∈ K, targetCharacters i g = 1) := by
  fin_cases i
  · exact ⟨⟨fun _ _ _ => rfl, fun _ => by decide⟩, ⟨fun _ _ _ => rfl, fun _ => by decide⟩⟩
  all_goals
    exact ⟨Iff.trans (by decide) (weight_vanishes_iff fun _ => mem_K).symm,
      Iff.trans (by decide) (weight_vanishes_iff fun _ => mem_K).symm⟩

theorem fixed_J_iff (i : Fin 4) :
    ((i = 0 ∨ i = 2) ↔ ∀ g ∈ ChainExample.J, sourceCharacters i g = 1) ∧
    (i ≠ 2 ↔ ∀ g ∈ ChainExample.J, targetCharacters i g = 1) := by
  fin_cases i
  · exact ⟨⟨fun _ _ _ => rfl, fun _ => by decide⟩, ⟨fun _ _ _ => rfl, fun _ => by decide⟩⟩
  all_goals
    exact ⟨Iff.trans (by decide) (weight_vanishes_iff fun _ => mem_J).symm,
      Iff.trans (by decide) (weight_vanishes_iff fun _ => mem_J).symm⟩

theorem finrank_bot (χ : Fin 4 → Grp →* Circle) :
    finrank ℝ (fixedVec (diagonalRep χ) ⊥) = 6 + 1 + 1 := by
  refine (finrank_fixedVec_diagonalRep (fun _ => True) fun i => ?_).trans (by simp)
  simp

/-- `dim M^G = dim S^G = 1`. -/
theorem finrank_top : finrank ℝ (fixedVec source ⊤) = 0 + 1 + 1 ∧
    finrank ℝ (fixedVec target ⊤) = 0 + 1 + 1 :=
  ⟨finrank_fixedVec_diagonalRep _ fun i => (fixed_top_iff i).1,
    finrank_fixedVec_diagonalRep _ fun i => (fixed_top_iff i).2⟩

/-- `dim M^K = dim S^K = 5`. -/
theorem finrank_K : finrank ℝ (fixedVec source K) = 4 + 1 + 1 ∧
    finrank ℝ (fixedVec target K) = 4 + 1 + 1 :=
  ⟨finrank_fixedVec_diagonalRep _ fun i => (fixed_K_iff i).1,
    finrank_fixedVec_diagonalRep _ fun i => (fixed_K_iff i).2⟩

/-- `dim M^J = 3` and `dim S^J = 5`. -/
theorem finrank_J : finrank ℝ (fixedVec source ChainExample.J) = 2 + 1 + 1 ∧
    finrank ℝ (fixedVec target ChainExample.J) = 4 + 1 + 1 :=
  ⟨finrank_fixedVec_diagonalRep _ fun i => (fixed_J_iff i).1,
    finrank_fixedVec_diagonalRep _ fun i => (fixed_J_iff i).2⟩

theorem dim_eq {P : Subgroup Grp} {m : ℕ} (h : finrank ℝ (fixedVec source P) = m + 1 ∧
    finrank ℝ (fixedVec target P) = m + 1) : coveringDim (fixedSubMulAction P Source) =
      coveringDim (fixedSubMulAction P (sphere (0 : Space) 1)) := by
  rw [coveringDim_fixed_repSphere _ _ h.1, coveringDim_fixedSphere coe_smul_target h.2]

/-- `dim M^J < dim S^J`. -/
theorem dim_J_lt : coveringDim (fixedSubMulAction ChainExample.J Source) <
    coveringDim (fixedSubMulAction ChainExample.J (sphere (0 : Space) 1)) := by
  rw [coveringDim_fixed_repSphere _ _ finrank_J.1, coveringDim_fixedSphere coe_smul_target
    finrank_J.2]
  exact_mod_cast (by norm_num : (3 : ℕ) < 5)

/-- `dim M^P ≤ dim S^P` for the isotropy groups `P` of `M`. -/
theorem dim_le (x : Source) : coveringDim (fixedSubMulAction (stabilizer Grp x) Source) ≤
    coveringDim (fixedSubMulAction (stabilizer Grp x) (sphere (0 : Space) 1)) := by
  rcases stabilizer_cases x with h | h | h | h <;> rw [h]
  · exact (dim_eq finrank_top).le
  · exact (dim_eq finrank_K).le
  · exact dim_J_lt.le
  · exact (dim_eq ⟨finrank_bot _, finrank_bot _⟩).le

/-- The fixed sets of the isotropy groups are connected. -/
theorem isPreconnected (x : Source) :
    IsPreconnected (fixedSubMulAction (stabilizer Grp x) Source : Set Source) := by
  rcases stabilizer_cases x with h | h | h | h <;> rw [h]
  · exact isPreconnected_fixed_repSphere _ _ finrank_top.1
  · exact isPreconnected_fixed_repSphere _ _ finrank_K.1
  · exact isPreconnected_fixed_repSphere _ _ finrank_J.1
  · exact isPreconnected_fixed_repSphere _ _ (finrank_bot _)

/-! ### The chain -/

/-- The chain `G > K > e`. -/
def chain : Fin 3 → Subgroup Grp := ![⊤, K, ⊥]

theorem index_bot : (⊥ : Subgroup Grp).index = 8 := by
  rw [Subgroup.index_bot, Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod,
    Nat.card_zmod]

theorem K_lt_top : K < ⊤ := lt_top_iff_ne_top.mpr fun h => by
  have := index_K
  rw [h, Subgroup.index_top] at this
  omega

theorem bot_lt_K : ⊥ < K := bot_lt_iff_ne_bot.mpr fun h => by
  have := card_K
  rw [h, Subgroup.card_bot] at this
  omega

theorem strictAnti_chain : StrictAnti chain := by
  refine Fin.strictAnti_iff_succ_lt.mpr fun i => ?_
  fin_cases i
  · exact K_lt_top
  · exact bot_lt_K

theorem isLocallyLinear : IsLocallyLinear Grp Source := isLocallyLinear_repSphere _

/-- The groups of the chain are isotropy groups. -/
theorem exists_stabilizer (j : Fin 3) : ∃ x : Source, stabilizer Grp x = chain j := by
  have h (P : Subgroup Grp) (v : Space) (hv : v ≠ 0)
      (hP : ∀ g, (∀ i, v i ≠ 0 → sourceCharacters i g = 1) ↔ g ∈ P) :
      ∃ x : Source, stabilizer Grp x = P := by
    refine ⟨⟨(‖v‖⁻¹ : ℝ) • v, mem_sphere_zero_iff_norm.mpr ?_⟩, Subgroup.ext fun g =>
      mem_stabilizer_repSphere.trans (Iff.trans (forall_congr' fun i => ?_) (hP g))⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    · have : ((‖v‖⁻¹ : ℝ) • v) i ≠ 0 ↔ v i ≠ 0 := by
        rw [PiLp.smul_apply, smul_ne_zero_iff_right (inv_ne_zero (norm_ne_zero_iff.mpr hv))]
      exact imp_congr_left this
  have hv (i : Fin 4) {v : Space} (h : v i ≠ 0) : v ≠ 0 := fun h' => h (by rw [h']; rfl)
  fin_cases j
  · refine h ⊤ (WithLp.toLp 2 ![1, 0, 0, 0]) (hv 0 one_ne_zero) fun g =>
      ⟨fun _ => trivial, fun _ i hi => ?_⟩
    fin_cases i
    · rfl
    all_goals exact (hi rfl).elim
  · refine h K (WithLp.toLp 2 ![0, 1, 0, 0]) (hv 1 one_ne_zero) fun g =>
      ⟨fun h => (weightCharacter_eq_one_iff weight₁ g).mp (h 1 one_ne_zero), fun h i hi => ?_⟩
    fin_cases i
    · rfl
    · exact (weightCharacter_eq_one_iff weight₁ g).mpr h
    all_goals exact (hi rfl).elim
  · refine h ⊥ (WithLp.toLp 2 ![0, 1, 1, 0]) (hv 1 one_ne_zero) fun g => ⟨fun h => ?_, fun h => ?_⟩
    · exact (by decide : ∀ a : ZMod 2 × ZMod 4, weight₁ a = 0 → weight₂ a = 0 → a = 0) g.toAdd
        ((weightCharacter_eq_one_iff weight₁ g).mp (h 1 one_ne_zero))
        ((weightCharacter_eq_one_iff weight₂ g).mp (h 2 one_ne_zero))
    · rw [Subgroup.mem_bot.mp h]
      exact fun i _ => map_one _

theorem dim_chain (j : Fin 3) : coveringDim (fixedSubMulAction (chain j) Source) =
    coveringDim (fixedSubMulAction (chain j) (sphere (0 : Space) 1)) := by
  fin_cases j
  · exact dim_eq finrank_top
  · exact dim_eq finrank_K
  · exact dim_eq ⟨finrank_bot _, finrank_bot _⟩

/-- An isotropy group with equal dimensions belongs to the chain. -/
theorem exists_chain_eq (x : Source)
    (h : coveringDim (fixedSubMulAction (stabilizer Grp x) Source) =
      coveringDim (fixedSubMulAction (stabilizer Grp x) (sphere (0 : Space) 1))) :
    ∃ j, stabilizer Grp x = chain j := by
  rcases stabilizer_cases x with h₁ | h₁ | h₁ | h₁
  · exact ⟨0, h₁⟩
  · exact ⟨1, h₁⟩
  · rw [h₁] at h
    exact (dim_J_lt.ne h).elim
  · exact ⟨2, h₁⟩

/-- **The orbit types in `O_*(M, S)`** are those of the chain `G > K > e`. -/
theorem equalDimensionTypes_eq : equalDimensionTypes Source (sphere (0 : Space) 1)
    (⊥ : Subgroup Grp) = range fun j => OrbitType.mk (chain j) := by
  have := continuousConstSMul_unitSphere coe_smul_target
  ext L
  constructor
  · intro hL
    rw [← OrbitType.mk_out L] at hL ⊢
    obtain ⟨-, ⟨x, hx⟩, hd⟩ := (mem_equalDimensionTypes_iff _ _).mp hL
    rw [← hx] at hd ⊢
    obtain ⟨j, hj⟩ := exists_chain_eq x hd
    exact ⟨j, congrArg OrbitType.mk hj.symm⟩
  · rintro ⟨j, rfl⟩
    exact (mem_equalDimensionTypes_iff _ _).mpr
      ⟨orbitType_mk_mono bot_le, exists_stabilizer j, dim_chain j⟩

/-! ### An equivariant map -/

/-- The first three coordinates. -/
def head (x : Space) : ChainExample.Space := WithLp.toLp 2 ![x 0, x 1, x 2]

/-- The coordinates `x₀, (x₁ + x₂)/√2, (x₁ - x₂)/√2, x₃`. -/
def turn : Space ≃ₗᵢ[ℝ] Space where
  toFun x := WithLp.toLp 2 ![x 0, ChainExample.turn (head x) 1, ChainExample.turn (head x) 2, x 3]
  invFun x := WithLp.toLp 2 ![x 0, ChainExample.turn (head x) 1, ChainExample.turn (head x) 2, x 3]
  map_add' x y := by
    have h : head (x + y) = head x + head y := by
      ext i
      fin_cases i <;> rfl
    ext i
    fin_cases i
    · rfl
    · exact congrArg (· 1) ((congrArg ChainExample.turn h).trans (map_add _ _ _))
    · exact congrArg (· 2) ((congrArg ChainExample.turn h).trans (map_add _ _ _))
    · rfl
  map_smul' r x := by
    have h : head (r • x) = r • head x := by
      ext i
      fin_cases i <;> rfl
    ext i
    fin_cases i
    · rfl
    · exact congrArg (· 1) ((congrArg ChainExample.turn h).trans (map_smul _ _ _))
    · exact congrArg (· 2) ((congrArg ChainExample.turn h).trans (map_smul _ _ _))
    · rfl
  left_inv x := by
    ext i
    fin_cases i
    · rfl
    · exact congrArg (· 1) (ChainExample.turn_turn (head x))
    · exact congrArg (· 2) (ChainExample.turn_turn (head x))
    · rfl
  right_inv x := by
    ext i
    fin_cases i
    · rfl
    · exact congrArg (· 1) (ChainExample.turn_turn (head x))
    · exact congrArg (· 2) (ChainExample.turn_turn (head x))
    · rfl
  norm_map' x := by
    have h := ChainExample.turn.norm_map (head x)
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_three,
      Real.sqrt_inj (by positivity) (by positivity)] at h
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_four, Fin.sum_univ_four]
    exact congrArg (fun t => √(t + ‖x 3‖ ^ 2)) h

theorem turn_turn (x : Space) : turn (turn x) = x := turn.symm_apply_apply x

theorem head_turn (x : Space) : head (turn x) = ChainExample.turn (head x) := by
  ext i
  fin_cases i <;> rfl

/-- The powers `x₀, x₁², x₂², x₃²` of the coordinates, normalized such that the absolute values do
not change. -/
def powers : RadialMap Space Space := RadialMap.pows ![1, 2, 2, 2]

theorem head_powers (x : Space) : head (powers x) = ChainExample.powers (head x) := by
  ext i
  fin_cases i <;> rfl

/-- The map `(x₀, x₁, x₂, x₃) ↦ (x₀, x₁² + x₂², 2 x₁ x₂, x₃²)` in a normalized form. -/
def map : RadialMap Space Space :=
  ((RadialMap.ofIsometry turn).comp powers).comp (RadialMap.ofIsometry turn)

theorem map_apply (x : Space) : map x = turn (powers (turn x)) := rfl

theorem head_map (x : Space) : head (map x) = ChainExample.map (head x) := by
  rw [map_apply, head_turn, head_powers, head_turn, ChainExample.map_apply]

theorem map_three (x : Space) : map x 3 = RadialMap.pow 2 (x 3) := rfl

/-- The map on the vectors with `x₂ = 0`. -/
theorem map_of_two_eq_zero {x : Space} (h : x 2 = 0) :
    map x 1 = RadialMap.pow 2 (x 1) ∧ map x 2 = 0 := by
  have hc : RadialMap.pow 2 ((ChainExample.c : ℂ) * x 1) =
      ChainExample.c * RadialMap.pow 2 (x 1) := by
    have := (RadialMap.pow 2).map_smul (inv_nonneg.mpr (Real.sqrt_nonneg 2)) (x 1)
    simpa [ChainExample.c, Complex.real_smul] using this
  constructor
  · change (ChainExample.c : ℂ) * (RadialMap.pow 2 (ChainExample.c * (x 1 + x 2)) +
      RadialMap.pow 2 (ChainExample.c * (x 1 - x 2))) = _
    rw [h, add_zero, sub_zero, hc]
    linear_combination RadialMap.pow 2 (x 1) * ChainExample.two_mul_c_mul_c
  · change (ChainExample.c : ℂ) * (RadialMap.pow 2 (ChainExample.c * (x 1 + x 2)) -
      RadialMap.pow 2 (ChainExample.c * (x 1 - x 2))) = 0
    rw [h, add_zero, sub_zero, sub_self, mul_zero]

/-- The map is equivariant. -/
theorem map_source (g : Grp) (x : Space) : map (source g x) = target g (map x) := by
  have h₁ : head (source g x) = ChainExample.source g (head x) := by
    ext i
    fin_cases i <;> rfl
  have h₂ (y : Space) : head (target g y) = ChainExample.target g (head y) := by
    ext i
    fin_cases i <;> rfl
  have h : head (map (source g x)) = head (target g (map x)) := by
    rw [head_map, h₁, ChainExample.map_source, h₂, head_map]
  ext i
  fin_cases i
  · exact congrArg (· 0) h
  · exact congrArg (· 1) h
  · exact congrArg (· 2) h
  · change RadialMap.pow 2 (ZMod.toCircle g.toAdd.2 * x 3) =
      (ZMod.toCircle (g.toAdd.2 + g.toAdd.2) : ℂ) * RadialMap.pow 2 (x 3)
    rw [RadialMap.pow_mul, AddChar.map_add_eq_mul]
    norm_cast
    push_cast
    ring

/-- The map of the unit spheres. -/
def Φ : C(Source, sphere (0 : Space) 1) := map.sphereMap

theorem Φ_smul (g : Grp) (x : Source) : Φ (g • x) = g • Φ x := Subtype.ext (map_source g x.1)

/-! ### The degrees of the map -/

/-- The coordinates of the space of the vectors fixed by the trivial group. -/
def allFixed (ρ : Grp →* (Space ≃ₗᵢ[ℝ] Space)) : Space ≃ₗᵢ[ℝ] fixedVec ρ ⊥ where
  toFun x := ⟨x, fun g hg => by
    rw [Subgroup.mem_bot.mp hg, map_one]
    rfl⟩
  invFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' _ := rfl

theorem natAbs_deg_bot (r : FixedRow target Source ⊥) :
    (r.deg Φ (isEquiv_of_smul coe_smul_target Φ_smul)).natAbs = 8 := by
  rw [r.natAbs_deg_repSphere _ powers (turn.trans (allFixed _)) (turn.trans (allFixed _))
    fun x y h => ?_, powers, RadialMap.degree_pows, Fin.prod_univ_four]
  · rfl
  · change map y.1 = turn (powers x)
    rw [map_apply, h]
    exact congrArg (fun z => turn (powers z)) (turn_turn x)

theorem natAbs_deg_top (r : FixedRow target Source ⊤) :
    (r.deg Φ (isEquiv_of_smul coe_smul_target Φ_smul)).natAbs = 1 := by
  rw [r.natAbs_deg_repSphere _ (RadialMap.pows fun _ => 1)
    (diagonalFixed _ fun i => (fixed_top_iff i).1) (diagonalFixed _ fun i => (fixed_top_iff i).2)
      fun x y h => ?_, RadialMap.degree_pows, Finset.prod_const_one]
  · rfl
  · have h₀ : y.1 0 = x ⟨0, rfl⟩ := by rw [h]; rfl
    have h₁ : y.1 1 = 0 := by rw [h]; rfl
    have h₂ : y.1 2 = 0 := by rw [h]; rfl
    have h₃ : y.1 3 = 0 := by rw [h]; rfl
    have hm := map_of_two_eq_zero h₂
    ext i
    fin_cases i
    · change RadialMap.pow 1 (y.1 0) = RadialMap.pow 1 (x ⟨0, rfl⟩)
      rw [h₀]
    · change map y.1 1 = 0
      rw [hm.1, h₁, RadialMap.map_zero]
    · exact hm.2
    · change RadialMap.pow 2 (y.1 3) = 0
      rw [h₃, RadialMap.map_zero]

theorem natAbs_deg_K (r : FixedRow target Source K) :
    (r.deg Φ (isEquiv_of_smul coe_smul_target Φ_smul)).natAbs = 4 := by
  rw [r.natAbs_deg_repSphere _ (RadialMap.pows fun i => ![1, 2, 2, 2] i.1)
    (diagonalFixed _ fun i => (fixed_K_iff i).1) (diagonalFixed _ fun i => (fixed_K_iff i).2)
      fun x y h => ?_, RadialMap.degree_pows]
  · decide
  · have hy (i : {i : Fin 4 // i ≠ 2}) : y.1 i.1 = x i := by
      rw [h]
      exact dite_eq_left i.2
    have hm := map_of_two_eq_zero (x := y.1) (by rw [h]; rfl)
    ext i
    fin_cases i
    · change RadialMap.pow 1 (y.1 0) = RadialMap.pow 1 (x ⟨0, by decide⟩)
      rw [hy ⟨0, by decide⟩]
    · change map y.1 1 = RadialMap.pow 2 (x ⟨1, by decide⟩)
      rw [hm.1, hy ⟨1, by decide⟩]
    · exact hm.2
    · change RadialMap.pow 2 (y.1 3) = RadialMap.pow 2 (x ⟨3, by decide⟩)
      rw [hy ⟨3, by decide⟩]

/-! ### The degrees of all equivariant maps -/

/-- The data for the degrees on the fixed sets of the groups of the chain. -/
theorem nonempty_row (j : Fin 3) : Nonempty (FixedRow target Source (chain j)) := by
  fin_cases j
  · exact nonempty_fixedRow_repSphere _ _ _ finrank_top.1 finrank_top.2
  · exact nonempty_fixedRow_repSphere _ _ _ finrank_K.1 finrank_K.2
  · exact nonempty_fixedRow_repSphere _ _ _ (finrank_bot _) (finrank_bot _)

/-- There are normal maps for the groups of the chain. -/
theorem nonempty_normalMap (j : Fin 3) : Nonempty (NormalMap target Source (chain j)) := by
  obtain ⟨x, hx⟩ := exists_stabilizer j
  have hL : OrbitType.mk (chain j) ∈
      equalDimensionTypes Source (sphere (0 : Space) 1) (⊥ : Subgroup Grp) :=
    equalDimensionTypes_eq ▸ mem_range_self j
  have h₁ : (OrbitType.mk (chain j)).out = chain j := eq_of_mk_eq (OrbitType.mk_out _)
  have h₂ := exists_normalMap coe_smul_target isLocallyLinear dim_le hL
  rw [h₁] at h₂
  exact h₂ (hx ▸ isPreconnected x)

/-- A normal map for each group of the chain. -/
def normalMaps (j : Fin 3) : NormalMap target Source (chain j) := (nonempty_normalMap j).some

/-- The value of a constant map. -/
def base : sphere (0 : Space) 1 :=
  ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩

/-- The point is fixed by the action. -/
theorem smul_base (g : Grp) : g • base = base :=
  Subtype.ext ((diagonalRep_eq_self_iff g (EuclideanSpace.single 0 1 : Space)).mpr fun i hi => by
    obtain rfl : i = 0 := by
      by_contra h
      exact hi (by simp [h])
    rfl)

/-- The contribution of a group of the chain. -/
theorem orbitCoeff_eq {i j : Fin 3} (r : FixedRow target Source (chain i)) :
    r.orbitCoeff (normalMaps j).model =
      if j ≤ i then alpha (normalMaps j) r * (chain j).index else 0 := by
  split_ifs with hji
  · change fixedCosetSum (normalMaps j) r = _
    rw [fixedCosetSum_eq_of_range _ r r.normalizerConcordant_repSphere
      (range_normalizerCosetMap_of_normal (strictAnti_chain.antitone hji)), card_normalizerCosets,
      Subgroup.normalizer_eq_top, Subgroup.relIndex_top_right]
  · refine r.orbitCoeff_eq_zero _ fun g hg => hji (strictAnti_chain.le_iff_ge.mp fun h hh => ?_)
    simpa using hg h hh

/-- The numbers in the rows of the groups of the chain. -/
theorem sum_eq (b : Fin 3 → ℤ) (r : ∀ i, FixedRow target Source (chain i)) :
    (∑ j, b j * (r 0).orbitCoeff (normalMaps j).model = b 0 * alpha (normalMaps 0) (r 0)) ∧
    (∑ j, b j * (r 1).orbitCoeff (normalMaps j).model =
      b 0 * alpha (normalMaps 0) (r 1) + 4 * (b 1 * alpha (normalMaps 1) (r 1))) ∧
    ∑ j, b j * (r 2).orbitCoeff (normalMaps j).model = b 0 * alpha (normalMaps 0) (r 2) +
      4 * (b 1 * alpha (normalMaps 1) (r 2)) + 8 * (b 2 * alpha (normalMaps 2) (r 2)) := by
  have h₀ : (chain 0).index = 1 := Subgroup.index_top
  have h₁ : (chain 1).index = 4 := index_K
  have h₂ : (chain 2).index = 8 := index_bot
  simp only [Fin.sum_univ_three, orbitCoeff_eq, h₀, h₁, h₂]
  refine ⟨?_, ?_, ?_⟩
  · rw [ite_eq_left le_rfl, ite_eq_right (by decide), ite_eq_right (by decide)]
    push_cast
    ring
  · rw [ite_eq_left (by decide), ite_eq_left le_rfl, ite_eq_right (by decide)]
    push_cast
    ring
  · rw [ite_eq_left (by decide), ite_eq_left (by decide), ite_eq_left le_rfl]
    push_cast
    ring

/-- The degrees of an equivariant map, by Theorem 3.1. -/
theorem exists_deg_eq (F : C(Source, sphere (0 : Space) 1))
    (hF : ∀ (g : Grp) x, F (g • x) = g • F x) : ∃ b : Fin 3 → ℤ,
      ∀ (H : Subgroup Grp) (r : FixedRow target Source H),
        r.deg F (isEquiv_of_smul coe_smul_target hF) =
          ∑ j, b j * r.orbitCoeff (normalMaps j).model := by
  have := isLocallyLinear.metrizableSpace
  have := continuousConstSMul_unitSphere coe_smul_target
  have hb (g : Grp) (x : Source) : ContinuousMap.const Source base (g • x) =
      g • ContinuousMap.const Source base x := (smul_base g).symm
  obtain ⟨b, h⟩ := exists_degree_sub_eq_sum_types isLocallyLinear
    (isEquiv_of_smul coe_smul_target hb) (isEquiv_of_smul coe_smul_target hF) isClosed_empty
    (fun _ _ h => h.elim) (related_empty (isEquiv_of_smul coe_smul_target hb)
      (isEquiv_of_smul coe_smul_target hF))
    (fun x _ => dimLE_of_coveringDim_le coe_smul_target (dim_le x))
    (fun j => (normalMaps j).model) (fun j => by
      obtain ⟨x, hx⟩ := exists_stabilizer j
      exact hx ▸ isPreconnected x) fun x _ he => by
        obtain ⟨j, hj⟩ := exists_chain_eq x (coveringDim_eq_of_dimEq coe_smul_target (dim_le x) he)
        exact ⟨j, congrArg OrbitType.mk hj⟩
  refine ⟨b, fun H r => ?_⟩
  rw [← h H r, FixedRow.deg_const, sub_zero]

/-- `α(K, e)` is odd for all normal maps and all orientations. -/
theorem alpha_K_bot (Y : NormalMap target Source K) (r : FixedRow target Source ⊥) :
    alpha Y r % 2 = 1 := by
  have hg : ∀ h ∈ (⊥ : Subgroup Grp), (1 : Grp)⁻¹ * h * 1 ∈ K := fun h hh => by
    rw [Subgroup.mem_bot.mp hh, mul_one, inv_one, mul_one]
    exact K.one_mem
  have h := r.isCoprime_coeff_of_free Y.model (fun t ht k hk => ?_) (fun v hv g hg hk => ?_) hg
  · rw [← alpha_eq Y r hg, card_K] at h
    exact Int.odd_iff.mp (Int.isCoprime_two_right.mp h)
  · by_contra h₁
    refine ht fun l _ => ?_
    rcases eq_one_or_eq k.2 l.2 fun h => h₁ (Subtype.ext h) with h | h
    · rw [show l = 1 from Subtype.ext h, map_one]
      rfl
    · rw [show l = k from Subtype.ext h, hk]
  · by_contra h₁
    refine hv fun l hl => ?_
    rcases eq_one_or_eq hg hl h₁ with rfl | rfl
    · rw [map_one]
      rfl
    · exact hk

/-- **The congruences for the degrees.** Let `d₀`, `d₁`, `d₂` be the degrees of an equivariant map
from `M` to `S` on the fixed sets of `G`, `K` and `e`. Then `d₁` is divisible by `4`, and
`d₂ ≡ d₁ + 4 d₀` modulo `8`. -/
theorem degree_modEq (F : C(Source, sphere (0 : Space) 1))
    (hF : ∀ (g : Grp) x, F (g • x) = g • F x) (r : ∀ i, FixedRow target Source (chain i)) :
    4 ∣ (r 1).deg F (isEquiv_of_smul coe_smul_target hF) ∧
      (r 2).deg F (isEquiv_of_smul coe_smul_target hF) ≡
        (r 1).deg F (isEquiv_of_smul coe_smul_target hF) +
          4 * (r 0).deg F (isEquiv_of_smul coe_smul_target hF) [ZMOD 8] := by
  obtain ⟨b, hb⟩ := exists_deg_eq Φ Φ_smul
  obtain ⟨c, hc⟩ := exists_deg_eq F hF
  obtain ⟨s₀, s₁, s₂⟩ := sum_eq b r
  obtain ⟨t₀, t₁, t₂⟩ := sum_eq c r
  have e₀ := natAbs_deg_top (r 0)
  have e₁ := natAbs_deg_K (r 1)
  have e₂ := natAbs_deg_bot (r 2)
  have hodd : alpha (normalMaps 1) (r 2) % 2 = 1 := alpha_K_bot (normalMaps 1) (r 2)
  have hK : alpha (normalMaps 1) (r 1) % 2 = 1 := by
    rcases alpha_self (normalMaps 1) (r 1) with h | h <;> rw [h] <;> rfl
  have hG : alpha (normalMaps 0) (r 0) = 1 ∨ alpha (normalMaps 0) (r 0) = -1 :=
    alpha_self (normalMaps 0) (r 0)
  replace e₀ := (congrArg Int.natAbs ((hb _ (r 0)).trans s₀)).symm.trans e₀
  replace e₁ := (congrArg Int.natAbs ((hb _ (r 1)).trans s₁)).symm.trans e₁
  replace e₂ := (congrArg Int.natAbs ((hb _ (r 2)).trans s₂)).symm.trans e₂
  rw [hc, hc, hc, t₀, t₁, t₂]
  generalize alpha (normalMaps 1) (r 2) = y at *
  generalize alpha (normalMaps 1) (r 1) = z at *
  generalize alpha (normalMaps 0) (r 0) = u at *
  generalize alpha (normalMaps 0) (r 1) = v at *
  generalize alpha (normalMaps 0) (r 2) = w at *
  obtain ⟨y', rfl⟩ : ∃ y', y = 2 * y' + 1 := ⟨y / 2, by omega⟩
  obtain ⟨z', rfl⟩ : ∃ z', z = 2 * z' + 1 := ⟨z / 2, by omega⟩
  have hb₀ : b 0 = 1 ∨ b 0 = -1 := by
    rcases hG with rfl | rfl <;> omega
  -- the coefficients of the first normal map
  have hvw : ∃ v' w', v = 4 * v' ∧ w = 4 * v' + 4 + 8 * w' := by
    have h₁ : b 1 * (2 * z' + 1) = 2 * (b 1 * z') + b 1 := by ring
    have h₂ : b 1 * (2 * y' + 1) = 2 * (b 1 * y') + b 1 := by ring
    rw [h₁] at e₁
    rw [h₂] at e₂
    refine ⟨v / 4, (w - v - 4) / 8, ?_, ?_⟩ <;> rcases hb₀ with h | h <;> rw [h] at e₁ e₂ <;> omega
  obtain ⟨v', w', rfl, rfl⟩ := hvw
  refine ⟨⟨c 0 * v' + c 1 * (2 * z' + 1), by ring⟩, Int.modEq_iff_dvd.mpr ?_⟩
  rcases hG with rfl | rfl
  · exact ⟨c 1 * z' - c 0 * w' - c 1 * y' - c 2 * alpha (normalMaps 2) (r 2), by ring⟩
  · exact ⟨c 1 * z' - c 0 - c 0 * w' - c 1 * y' - c 2 * alpha (normalMaps 2) (r 2), by ring⟩

/-- **An equivariant map from `M` to `S` with the degrees `± 1` on `M^G` and `0` on `M^K`**, for
given orientations of the fixed sets. The other degree is congruent to `4` modulo `8`. -/
theorem exists_map (r : ∀ i, FixedRow target Source (chain i)) :
    ∃ (F : C(Source, sphere (0 : Space) 1)) (hF : ∀ (g : Grp) x, F (g • x) = g • F x),
      ((r 0).deg F (isEquiv_of_smul coe_smul_target hF)).natAbs = 1 ∧
      (r 1).deg F (isEquiv_of_smul coe_smul_target hF) = 0 ∧
      (r 2).deg F (isEquiv_of_smul coe_smul_target hF) % 8 = 4 := by
  obtain ⟨x, hx⟩ := exists_stabilizer 1
  have e₀ := natAbs_deg_top (r 0)
  have e₁ : ((r 1).deg Φ (isEquiv_of_smul coe_smul_target Φ_smul)).natAbs = 4 :=
    natAbs_deg_K (r 1)
  have hu := alpha_self (normalMaps 1) (r 1)
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (r 1).deg Φ (isEquiv_of_smul coe_smul_target Φ_smul) +
      4 * (b * alpha (normalMaps 1) (r 1)) = 0 := by
    rcases hu with hu | hu <;> rw [hu]
    · exact ⟨-((r 1).deg Φ (isEquiv_of_smul coe_smul_target Φ_smul) / 4), by omega⟩
    · exact ⟨(r 1).deg Φ (isEquiv_of_smul coe_smul_target Φ_smul) / 4, by omega⟩
  obtain ⟨F, hF', -, h⟩ := exists_change_sum isLocallyLinear isClosed_empty
    (fun _ _ h => h.elim) (fun _ : Fin 1 => (normalMaps 1).model)
    (fun _ => hx ▸ isPreconnected x) (fun _ => finrank_K.2.symm ▸ by norm_num)
    (fun _ => ⟨x, notMem_empty x, congrArg OrbitType.mk hx⟩)
    (isEquiv_of_smul coe_smul_target Φ_smul) fun _ => b
  have hF (g : Grp) (x : Source) : F (g • x) = g • F x := Subtype.ext (hF' g x)
  have h₀ := h _ (r 0)
  have h₁ := h _ (r 1)
  rw [Fin.sum_univ_one, orbitCoeff_eq, ite_eq_right (by decide), mul_zero] at h₀
  rw [Fin.sum_univ_one, orbitCoeff_eq, ite_eq_left le_rfl,
    show (chain 1).index = 4 from index_K] at h₁
  have h₂ : (r 0).deg F (isEquiv_of_smul coe_smul_target hF) =
      (r 0).deg Φ (isEquiv_of_smul coe_smul_target Φ_smul) := sub_eq_zero.mp h₀
  have h₃ : (r 1).deg F (isEquiv_of_smul coe_smul_target hF) = 0 := by
    push_cast at h₁
    linear_combination h₁ + hb
  have h₄ := (degree_modEq F hF r).2
  have h₅ : ((r 0).deg F (isEquiv_of_smul coe_smul_target hF)).natAbs = 1 :=
    (congrArg Int.natAbs h₂).trans e₀
  refine ⟨F, hF, h₅, h₃, ?_⟩
  rw [h₃, Int.ModEq] at h₄
  omega

/-! ### The formula of Corollary 3.10 -/

/-- The sum in the formula of Corollary 3.10 for the chain `G > K > e`. -/
theorem formula_eq (a : Fin 2 → ℤ) (b : Fin 3 → ℤ) :
    let s (i : Fin 3) := ∑ j with j ≤ i,
      (∏ l : Fin 2 with j ≤ l.castSucc ∧ l.castSucc < i, a l) * b j * ((chain j).index : ℤ)
    s 0 = b 0 ∧ s 1 = b 0 * a 0 + 4 * b 1 ∧ s 2 = (b 0 * a 0 + 4 * b 1) * a 1 + 8 * b 2 := by
  have h₀ : (chain 0).index = 1 := Subgroup.index_top
  have h₁ : (chain 1).index = 4 := index_K
  have h₂ : (chain 2).index = 8 := index_bot
  refine ⟨?_, ?_, ?_⟩
  all_goals
    simp only [Finset.sum_filter, Finset.prod_filter, Fin.sum_univ_three, Fin.prod_univ_two, h₀, h₁,
      h₂]
    simp [Fin.le_def, Fin.lt_def]
  all_goals ring

/-- **The example for Corollary 3.10** (p. 53). The abelian group `G = ℤ/2 × ℤ/4` acts orthogonally
on `M = S⁷` and on `S = S⁷`, and `S` has a fixed point. For the isotropy groups `P` of `M` the fixed
sets `M^P` are connected and `dim M^P ≤ dim S^P`. The orbit types in `O_*(M, S)` are those of the
chain `G > K > e`, and the degrees on the fixed sets of these groups are defined for some
orientations, all of which are concordant with the action of `G`. For all orientations there are
equivariant maps `F` and `Ψ` from `M` to `S`, where `Ψ` is constant, for which there are no integers
`a 0, a 1` and `b 0, b 1, b 2` as in the formula of the corollary. So the condition
`ComparableIsotropy` in `corollary_3_10` does not hold here, and it cannot be omitted. -/
theorem example_3_10 :
    IsLocallyLinear Grp Source ∧
    (∀ x : Source, IsPreconnected (fixedSubMulAction (stabilizer Grp x) Source : Set Source)) ∧
    (∀ x : Source, coveringDim (fixedSubMulAction (stabilizer Grp x) Source) ≤
      coveringDim (fixedSubMulAction (stabilizer Grp x) (sphere (0 : Space) 1))) ∧
    StrictAnti chain ∧
    equalDimensionTypes Source (sphere (0 : Space) 1) (⊥ : Subgroup Grp) =
      range (fun j => OrbitType.mk (chain j)) ∧
    (∀ i, Nonempty (FixedRow target Source (chain i))) ∧
    (∀ i (r : FixedRow target Source (chain i)), r.NormalizerConcordant) ∧
    (∀ r : ∀ i, FixedRow target Source (chain i),
      ∃ (F Ψ : C(Source, sphere (0 : Space) 1)) (hF : ∀ (g : Grp) x, F (g • x) = g • F x)
        (hΨ : ∀ (g : Grp) x, Ψ (g • x) = g • Ψ x), ∀ (a : Fin 2 → ℤ) (b : Fin 3 → ℤ),
          ¬ ∀ i, (r i).deg F (isEquiv_of_smul coe_smul_target hF) -
              (r i).deg Ψ (isEquiv_of_smul coe_smul_target hΨ) =
            ∑ j with j ≤ i, (∏ l : Fin 2 with j ≤ l.castSucc ∧ l.castSucc < i, a l) * b j *
              (chain j).index) ∧
    ¬ ∀ j, ComparableIsotropy Source (sphere (0 : Space) 1) (chain j) (chain 0) := by
  have key (r : ∀ i, FixedRow target Source (chain i)) :
      ∃ (F Ψ : C(Source, sphere (0 : Space) 1)) (hF : ∀ (g : Grp) x, F (g • x) = g • F x)
        (hΨ : ∀ (g : Grp) x, Ψ (g • x) = g • Ψ x), ∀ (a : Fin 2 → ℤ) (b : Fin 3 → ℤ),
          ¬ ∀ i, (r i).deg F (isEquiv_of_smul coe_smul_target hF) -
              (r i).deg Ψ (isEquiv_of_smul coe_smul_target hΨ) =
            ∑ j with j ≤ i, (∏ l : Fin 2 with j ≤ l.castSucc ∧ l.castSucc < i, a l) * b j *
              (chain j).index := by
    obtain ⟨F, hF, -, h₁, h₂⟩ := exists_map r
    refine ⟨F, ContinuousMap.const Source base, hF, fun g _ => (smul_base g).symm, fun a b h => ?_⟩
    obtain ⟨-, e₁, e₂⟩ := formula_eq a b
    have h₃ := (h 1).trans e₁
    have h₄ := (h 2).trans e₂
    rw [FixedRow.deg_const, sub_zero, h₁] at h₃
    rw [FixedRow.deg_const, sub_zero, ← h₃, zero_mul, zero_add] at h₄
    omega
  refine ⟨isLocallyLinear, isPreconnected, dim_le, strictAnti_chain, equalDimensionTypes_eq,
    nonempty_row, fun _ r => r.normalizerConcordant_repSphere, key, fun h => ?_⟩
  let r (i : Fin 3) := (nonempty_row i).some
  obtain ⟨F, Ψ, hF, hΨ, hn⟩ := key r
  obtain ⟨a, ha, -⟩ := corollary_3_10 coe_smul_target isLocallyLinear dim_le chain strictAnti_chain
    equalDimensionTypes_eq h r fun i => (r i).normalizerConcordant_repSphere
  obtain ⟨b, hb⟩ := ha F Ψ hF hΨ
  exact hn a b hb

end KushkuleyBalanov.IncomparableExample
