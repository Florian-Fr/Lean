module

public import KushkuleyBalanov.Chapter3.DegreeCorollaries
public import TopComb.Index.FixedSetOrientation.DiagonalSpheres
public import TopComb.Index.FixedSetOrientation.FreeCoefficient

/-!
# Chapter 3, an example for the coefficients of a chain of subgroups

A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*, p. 52. In
Corollary 3.9 the coefficients of suitable normal maps satisfy `α(L, H) = α(L, K) α(K, H)`. The
statement `corollary_3_9` assumes that the isotropy groups in `L` are comparable with `K`, see
`ComparableIsotropy`. This example shows the role of this condition.

The group `L = G = ℤ/2 × ℤ/4` acts on `ℂ³` by the characters `1, ζ₁, ζ₂` with `ζ₁(s, t) = iᵗ` and
`ζ₂(s, t) = (-1)ˢ iᵗ`, and on `V = ℂ³` by the characters `1, ζ₁² = ζ₂², ζ₁ ζ₂`. Let `M` and `S` be
the unit spheres. The isotropy groups of `M` are `G`, `K = ker ζ₁`, `J = ker ζ₂` and `e`, and
`dim M^P = dim S^P` for each of them. The groups `J` and `K` have order `2` and are not comparable.
For all normal maps and all orientations

* `α(G, e) ≡ 0 (mod 4)`, `α(G, K) ≡ 2 (mod 4)`, and `α(K, e)` is odd.

So the two sides of the formula for the chain `e < K < G` are not congruent modulo `4`. For the
proof consider the equivariant map `(x₀, x₁, x₂) ↦ (x₀, x₁² + x₂², 2 x₁ x₂)`, up to a normalization.
On the fixed sets of `G`, `K` and `e` it has the degrees `1`, `2` and `4`.

* `ChainExample.alpha_top_bot`, `ChainExample.alpha_top_K`, `ChainExample.alpha_K_bot`: the
  coefficients;
* `ChainExample.alpha_ne`: the two sides of the formula;
* `ChainExample.example_3_9`: the summary, with all other assumptions of `corollary_3_9`.
-/

@[expose] public section

noncomputable section

open Set Topology Module Metric MulAction TopComb TopComb.OrbitDegree TopComb.HomotopyRep

namespace KushkuleyBalanov

/-! ### Coefficients modulo a divisor of the sizes of the orbits -/

section Congruence

variable {G : Type} [CommGroup G] [Finite G] {M : Type} [TopologicalSpace M] [T2Space M]
  [CompactSpace M] [MulAction G M] [ContinuousConstSMul G M] {V : Type} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {ρ : G →* (V ≃ₗᵢ[ℝ] V)}
  [MulAction G (sphere (0 : V) 1)]

/-- **The coefficients `α(G, H)` modulo a common divisor `d` of the sizes of the orbits with more
than one point**, for a finite abelian group `G`. For two equivariant maps there is an integer `b`
such that `deg(Φ | M^H) - deg(Ψ | M^H) ≡ b α(G, H)` modulo `d` for all subgroups `H`. -/
theorem exists_degree_sub_modEq_mul_alpha
    (hρ : ∀ (g : G) (x : sphere (0 : V) 1), ((g • x : sphere (0 : V) 1) : V) = ρ g x)
    (hM : IsLocallyLinear G M)
    (hd : ∀ x : M, coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))
    (hc : ∀ x : M, IsPreconnected (fixedSubMulAction (stabilizer G x) M : Set M)) {d : ℕ}
    (hdvd : ∀ x : M, stabilizer G x ≠ ⊤ → d ∣ (stabilizer G x).index)
    (X : NormalMap ρ M (⊤ : Subgroup G)) (Φ Ψ : C(M, sphere (0 : V) 1))
    (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x) (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x) :
    ∃ b : ℤ, ∀ (H : Subgroup G) (r : FixedRow ρ M H), r.NormalizerConcordant →
      r.deg Φ (isEquiv_of_smul hρ hΦ) - r.deg Ψ (isEquiv_of_smul hρ hΨ) ≡
        b * alpha X r [ZMOD d] := by
  classical
  have := hM.metrizableSpace
  have := continuousConstSMul_unitSphere hρ
  let O := equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G)
  let _ : Fintype O := Fintype.ofFinite _
  have hout (L : OrbitType G) (hL : L ∈ O) : ∃ x : M, stabilizer G x = L.out :=
    ((mem_equalDimensionTypes_iff M (sphere (0 : V) 1)).mp
      (show OrbitType.mk L.out ∈ O from (OrbitType.mk_out L).symm ▸ hL)).2.1
  have hK (L : OrbitType G) (hL : L ∈ O) : IsPreconnected (fixedSubMulAction L.out M : Set M) := by
    obtain ⟨x, hx⟩ := hout L hL
    exact hx ▸ hc x
  have hX (L : O) : ∃ Y : NormalMap ρ M L.1.out, ∀ h : L.1.out = ⊤, HEq Y X := by
    by_cases h : L.1.out = ⊤
    · exact ⟨h ▸ X, fun _ => eqRec_heq _ _⟩
    · obtain ⟨Y⟩ := exists_normalMap hρ hM hd L.2 (hK L.1 L.2)
      exact ⟨Y, fun h' => (h h').elim⟩
  choose Y hY using hX
  obtain ⟨b, hb⟩ := theorem_3_1_of_normal hρ hM hd hK Y Φ Ψ hΦ hΨ
  refine ⟨∑ L : O with L.1.out = ⊤, b L, fun H r hr => ?_⟩
  rw [hb H r hr, Finset.sum_mul, Finset.sum_filter, Finset.sum_filter, Int.modEq_iff_dvd,
    ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun L _ => ?_
  have hN (K : Subgroup G) : Nat.card (normalizerCosets H K) = K.index := by
    rw [card_normalizerCosets, Subgroup.normalizer_eq_top, Subgroup.relIndex_top_right]
  rw [hN]
  by_cases h : L.1.out = ⊤
  · have h₁ : OrbitType.mk H ≤ L.1 := by
      rw [← OrbitType.mk_out L.1, h]
      exact orbitType_mk_mono le_top
    have h₂ : alpha (Y L) r = alpha X r := by
      have h₃ {K : Subgroup G} (hK : K = ⊤) (Z : NormalMap ρ M K) (hZ : HEq Z X) :
          alpha Z r = alpha X r := by
        subst hK
        rw [eq_of_heq hZ]
      exact h₃ h _ (hY L h)
    rw [ite_eq_left h, ite_eq_left h₁, h₂, h, Subgroup.index_top, Nat.cast_one, mul_one,
      mul_comm (b L), sub_self]
    exact dvd_zero _
  · obtain ⟨x, hx⟩ := hout L.1 L.2
    have h₁ : (d : ℤ) ∣ L.1.out.index := by
      rw [← hx] at h ⊢
      exact Int.natCast_dvd_natCast.mpr (hdvd x h)
    rw [ite_eq_right h, zero_sub, dvd_neg]
    split_ifs
    · exact dvd_mul_of_dvd_right h₁ _
    · exact dvd_zero _

end Congruence

/-! ### The group and the representations -/

namespace ChainExample

/-- The space `ℂ³`. -/
abbrev Space : Type := EuclideanSpace ℂ (Fin 3)

/-- The group `ℤ/2 × ℤ/4`. -/
abbrev Grp : Type := Multiplicative (ZMod 2 × ZMod 4)

/-- The homomorphism `ℤ/2 → ℤ/4`, `s ↦ 2s`. -/
def double : ZMod 2 →+ ZMod 4 where
  toFun s := 2 * (s.val : ZMod 4)
  map_zero' := by decide
  map_add' := by decide

/-- The weight `(s, t) ↦ t`. -/
def weight₁ : ZMod 2 × ZMod 4 →+ ZMod 4 := AddMonoidHom.snd _ _

/-- The weight `(s, t) ↦ 2s + t`. -/
def weight₂ : ZMod 2 × ZMod 4 →+ ZMod 4 := double.comp (AddMonoidHom.fst _ _) + weight₁

/-- The characters `1, ζ₁, ζ₂`. -/
def sourceCharacters : Fin 3 → Grp →* Circle :=
  ![1, weightCharacter weight₁, weightCharacter weight₂]

/-- The characters `1, ζ₁², ζ₁ ζ₂`. -/
def targetCharacters : Fin 3 → Grp →* Circle :=
  ![1, weightCharacter (weight₁ + weight₁), weightCharacter (weight₁ + weight₂)]

/-- The representation of `G` whose unit sphere is `M`. -/
def source : Grp →* (Space ≃ₗᵢ[ℝ] Space) := diagonalRep sourceCharacters

/-- The representation `V` of `G`. -/
def target : Grp →* (Space ≃ₗᵢ[ℝ] Space) := diagonalRep targetCharacters

/-- The unit sphere `M`. -/
abbrev Source : Type := RepSphere source

instance : MulAction Grp (sphere (0 : Space) 1) := sphereAction target

theorem coe_smul_target (g : Grp) (x : sphere (0 : Space) 1) :
    ((g • x : sphere (0 : Space) 1) : Space) = target g x := rfl

/-- The kernel `K` of `ζ₁`, the subgroup `ℤ/2 × 0`. -/
def K : Subgroup Grp := (AddMonoidHom.toMultiplicative weight₁).ker

/-- The kernel `J` of `ζ₂`. -/
def J : Subgroup Grp := (AddMonoidHom.toMultiplicative weight₂).ker

theorem mem_K {g : Grp} : g ∈ K ↔ weight₁ g.toAdd = 0 := Iff.rfl

theorem mem_J {g : Grp} : g ∈ J ↔ weight₂ g.toAdd = 0 := Iff.rfl

theorem index_K : K.index = 4 := by
  have h : Function.Surjective (AddMonoidHom.toMultiplicative weight₁) := fun t =>
    ⟨Multiplicative.ofAdd (0, t.toAdd), rfl⟩
  rw [K, Subgroup.index_ker, MonoidHom.range_eq_top.mpr h, Subgroup.card_top,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

theorem index_J : J.index = 4 := by
  have h : Function.Surjective (AddMonoidHom.toMultiplicative weight₂) := fun t =>
    ⟨Multiplicative.ofAdd (0, t.toAdd), congrArg Multiplicative.ofAdd (zero_add t.toAdd)⟩
  rw [J, Subgroup.index_ker, MonoidHom.range_eq_top.mpr h, Subgroup.card_top,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

theorem card_K : Nat.card K = 2 := by
  have h := K.card_mul_index
  rw [index_K, Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod,
    Nat.card_zmod] at h
  omega

/-- The group `K` has only one element different from `1`. -/
theorem eq_one_or_eq {g h : Grp} (hg : g ∈ K) (hh : h ∈ K) (h₁ : g ≠ 1) : h = 1 ∨ h = g :=
  (by decide : ∀ a b : ZMod 2 × ZMod 4, a.2 = 0 → b.2 = 0 → a ≠ 0 → b = 0 ∨ b = a)
    g.toAdd h.toAdd hg hh h₁

/-! ### The isotropy groups and the dimensions -/

theorem stabilizer_cases (x : Source) : stabilizer Grp x = ⊤ ∨ stabilizer Grp x = K ∨
    stabilizer Grp x = J ∨ stabilizer Grp x = ⊥ := by
  have h (g : Grp) : g ∈ stabilizer Grp x ↔ (x.1 1 ≠ 0 → weight₁ g.toAdd = 0) ∧
      (x.1 2 ≠ 0 → weight₂ g.toAdd = 0) := by
    refine mem_stabilizer_repSphere.trans ⟨fun h => ⟨fun h₁ => ?_, fun h₁ => ?_⟩, fun h i hi => ?_⟩
    · exact (weightCharacter_eq_one_iff _ _).mp (h 1 h₁)
    · exact (weightCharacter_eq_one_iff _ _).mp (h 2 h₁)
    · fin_cases i
      · rfl
      · exact (weightCharacter_eq_one_iff _ _).mpr (h.1 hi)
      · exact (weightCharacter_eq_one_iff _ _).mpr (h.2 hi)
  by_cases h₁ : x.1 1 = 0 <;> by_cases h₂ : x.1 2 = 0
  · exact Or.inl ((Subgroup.eq_top_iff' _).mpr fun g =>
      (h g).mpr ⟨fun h => (h h₁).elim, fun h => (h h₂).elim⟩)
  · refine Or.inr (Or.inr (Or.inl (Subgroup.ext fun g => (h g).trans ?_)))
    exact ⟨fun h => h.2 h₂, fun h => ⟨fun h' => (h' h₁).elim, fun _ => h⟩⟩
  · refine Or.inr (Or.inl (Subgroup.ext fun g => (h g).trans ?_))
    exact ⟨fun h => h.1 h₁, fun h => ⟨fun _ => h, fun h' => (h' h₂).elim⟩⟩
  · refine Or.inr (Or.inr (Or.inr ((Subgroup.eq_bot_iff_forall _).mpr fun g hg => ?_)))
    have h₃ := (h g).mp hg
    exact (by decide : ∀ a : ZMod 2 × ZMod 4, weight₁ a = 0 → weight₂ a = 0 → a = 0) g.toAdd
      (h₃.1 h₁) (h₃.2 h₂)

theorem four_dvd_index (x : Source) (hx : stabilizer Grp x ≠ ⊤) :
    4 ∣ (stabilizer Grp x).index := by
  rcases stabilizer_cases x with h | h | h | h
  · exact (hx h).elim
  · rw [h, index_K]
  · rw [h, index_J]
  · rw [h]
    exact (dvd_of_eq index_K.symm).trans (Subgroup.index_dvd_of_le bot_le)

theorem fixed_top_iff (i : Fin 3) :
    (i = 0 ↔ ∀ g ∈ (⊤ : Subgroup Grp), sourceCharacters i g = 1) ∧
      (i = 0 ↔ ∀ g ∈ (⊤ : Subgroup Grp), targetCharacters i g = 1) := by
  have h {w : ZMod 2 × ZMod 4 →+ ZMod 4} (hw : ∃ a, w a ≠ 0) :
      ¬ ∀ g ∈ (⊤ : Subgroup Grp), weightCharacter w g = 1 := fun h => by
    obtain ⟨a, ha⟩ := hw
    exact ha ((weightCharacter_eq_one_iff _ _).mp (h (Multiplicative.ofAdd a) trivial))
  fin_cases i
  · exact ⟨⟨fun _ _ _ => rfl, fun _ => rfl⟩, ⟨fun _ _ _ => rfl, fun _ => rfl⟩⟩
  · exact ⟨⟨fun h => absurd h (by decide), fun h' => (h (by decide) h').elim⟩,
      ⟨fun h => absurd h (by decide), fun h' => (h (by decide) h').elim⟩⟩
  · exact ⟨⟨fun h => absurd h (by decide), fun h' => (h (by decide) h').elim⟩,
      ⟨fun h => absurd h (by decide), fun h' => (h (by decide) h').elim⟩⟩

/-- The weights which vanish on a subgroup given by a weight. -/
theorem weight_vanishes_iff {w w' : ZMod 2 × ZMod 4 →+ ZMod 4} {H : Subgroup Grp}
    (hH : ∀ g, g ∈ H ↔ w g.toAdd = 0) :
    (∀ g ∈ H, weightCharacter w' g = 1) ↔ ∀ a, w a = 0 → w' a = 0 :=
  ⟨fun h a ha => (weightCharacter_eq_one_iff _ _).mp (h (Multiplicative.ofAdd a) ((hH _).mpr ha)),
    fun h g hg => (weightCharacter_eq_one_iff _ _).mpr (h _ ((hH g).mp hg))⟩

theorem fixed_K_iff (i : Fin 3) : (i ≠ 2 ↔ ∀ g ∈ K, sourceCharacters i g = 1) ∧
    (i ≠ 2 ↔ ∀ g ∈ K, targetCharacters i g = 1) := by
  fin_cases i
  · exact ⟨⟨fun _ _ _ => rfl, fun _ => by decide⟩, ⟨fun _ _ _ => rfl, fun _ => by decide⟩⟩
  · exact ⟨Iff.trans (by decide) (weight_vanishes_iff fun _ => mem_K).symm,
      Iff.trans (by decide) (weight_vanishes_iff fun _ => mem_K).symm⟩
  · exact ⟨Iff.trans (by decide) (weight_vanishes_iff fun _ => mem_K).symm,
      Iff.trans (by decide) (weight_vanishes_iff fun _ => mem_K).symm⟩

theorem fixed_J_iff (i : Fin 3) : (i ≠ 1 ↔ ∀ g ∈ J, sourceCharacters i g = 1) ∧
    (i ≠ 2 ↔ ∀ g ∈ J, targetCharacters i g = 1) := by
  fin_cases i
  · exact ⟨⟨fun _ _ _ => rfl, fun _ => by decide⟩, ⟨fun _ _ _ => rfl, fun _ => by decide⟩⟩
  · exact ⟨Iff.trans (by decide) (weight_vanishes_iff fun _ => mem_J).symm,
      Iff.trans (by decide) (weight_vanishes_iff fun _ => mem_J).symm⟩
  · exact ⟨Iff.trans (by decide) (weight_vanishes_iff fun _ => mem_J).symm,
      Iff.trans (by decide) (weight_vanishes_iff fun _ => mem_J).symm⟩

theorem finrank_bot (χ : Fin 3 → Grp →* Circle) :
    finrank ℝ (fixedVec (diagonalRep χ) ⊥) = 4 + 1 + 1 := by
  refine (finrank_fixedVec_diagonalRep (fun _ => True) fun i => ?_).trans (by simp)
  simp

/-- The dimensions of the fixed vectors of an isotropy group are equal and at least two. -/
theorem exists_finrank (x : Source) : ∃ m, finrank ℝ (fixedVec source (stabilizer Grp x)) =
    m + 1 + 1 ∧ finrank ℝ (fixedVec target (stabilizer Grp x)) = m + 1 + 1 := by
  rcases stabilizer_cases x with h | h | h | h <;> rw [h]
  · exact ⟨0, finrank_fixedVec_diagonalRep _ fun i => (fixed_top_iff i).1,
      finrank_fixedVec_diagonalRep _ fun i => (fixed_top_iff i).2⟩
  · exact ⟨2, finrank_fixedVec_diagonalRep _ fun i => (fixed_K_iff i).1,
      finrank_fixedVec_diagonalRep _ fun i => (fixed_K_iff i).2⟩
  · exact ⟨2, finrank_fixedVec_diagonalRep _ fun i => (fixed_J_iff i).1,
      finrank_fixedVec_diagonalRep _ fun i => (fixed_J_iff i).2⟩
  · exact ⟨4, finrank_bot _, finrank_bot _⟩

/-- `dim M^P = dim S^P` for the isotropy groups `P` of `M`. -/
theorem dim_eq (x : Source) : coveringDim (fixedSubMulAction (stabilizer Grp x) Source) =
    coveringDim (fixedSubMulAction (stabilizer Grp x) (sphere (0 : Space) 1)) := by
  obtain ⟨m, h₁, h₂⟩ := exists_finrank x
  rw [coveringDim_fixed_repSphere _ _ h₁, coveringDim_fixedSphere coe_smul_target h₂]

/-- The fixed sets of the isotropy groups are connected. -/
theorem isPreconnected (x : Source) :
    IsPreconnected (fixedSubMulAction (stabilizer Grp x) Source : Set Source) := by
  obtain ⟨m, h₁, -⟩ := exists_finrank x
  exact isPreconnected_fixed_repSphere _ _ h₁

/-! ### An equivariant map -/

/-- The number `1/√2`. -/
def c : ℝ := (√2)⁻¹

theorem two_mul_c_mul_c : (c : ℂ) * c + c * c = 1 := by
  have h : c * c + c * c = 1 := by
    rw [c, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  exact_mod_cast h

/-- The coordinates `x₀, (x₁ + x₂)/√2, (x₁ - x₂)/√2`. -/
def turn : Space ≃ₗᵢ[ℝ] Space where
  toFun x := WithLp.toLp 2 ![x 0, c * (x 1 + x 2), c * (x 1 - x 2)]
  invFun x := WithLp.toLp 2 ![x 0, c * (x 1 + x 2), c * (x 1 - x 2)]
  map_add' x y := by
    ext i
    fin_cases i
    · rfl
    · change (c : ℂ) * (x 1 + y 1 + (x 2 + y 2)) = c * (x 1 + x 2) + c * (y 1 + y 2)
      ring
    · change (c : ℂ) * (x 1 + y 1 - (x 2 + y 2)) = c * (x 1 - x 2) + c * (y 1 - y 2)
      ring
  map_smul' r x := by
    ext i
    fin_cases i
    · rfl
    · change (c : ℂ) * (r * x 1 + r * x 2) = r * (c * (x 1 + x 2))
      ring
    · change (c : ℂ) * (r * x 1 - r * x 2) = r * (c * (x 1 - x 2))
      ring
  left_inv x := by
    ext i
    fin_cases i
    · rfl
    · change (c : ℂ) * (c * (x 1 + x 2) + c * (x 1 - x 2)) = x 1
      linear_combination x 1 * two_mul_c_mul_c
    · change (c : ℂ) * (c * (x 1 + x 2) - c * (x 1 - x 2)) = x 2
      linear_combination x 2 * two_mul_c_mul_c
  right_inv x := by
    ext i
    fin_cases i
    · rfl
    · change (c : ℂ) * (c * (x 1 + x 2) + c * (x 1 - x 2)) = x 1
      linear_combination x 1 * two_mul_c_mul_c
    · change (c : ℂ) * (c * (x 1 + x 2) - c * (x 1 - x 2)) = x 2
      linear_combination x 2 * two_mul_c_mul_c
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    change √(‖x 0‖ ^ 2 + ‖(c : ℂ) * (x 1 + x 2)‖ ^ 2 + ‖(c : ℂ) * (x 1 - x 2)‖ ^ 2) = _
    have h₁ := parallelogram_law_with_norm ℝ (x 1) (x 2)
    have h₂ : c * c + c * c = 1 := by exact_mod_cast two_mul_c_mul_c
    rw [norm_mul, norm_mul, Complex.norm_real, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs]
    congr 1
    linear_combination c ^ 2 * h₁ + (‖x 1‖ ^ 2 + ‖x 2‖ ^ 2) * h₂

theorem turn_apply_zero (x : Space) : turn x 0 = x 0 := rfl

theorem turn_apply_one (x : Space) : turn x 1 = c * (x 1 + x 2) := rfl

theorem turn_apply_two (x : Space) : turn x 2 = c * (x 1 - x 2) := rfl

theorem turn_turn (x : Space) : turn (turn x) = x := turn.symm_apply_apply x

/-- The powers `x₀, x₁², x₂²` of the coordinates, normalized such that the absolute values do not
change. -/
def powers : RadialMap Space Space := RadialMap.pows ![1, 2, 2]

/-- The map `(x₀, x₁, x₂) ↦ (x₀, x₁² + x₂², 2 x₁ x₂)` in a normalized form. -/
def map : RadialMap Space Space :=
  ((RadialMap.ofIsometry turn).comp powers).comp (RadialMap.ofIsometry turn)

theorem map_apply (x : Space) : map x = turn (powers (turn x)) := rfl

theorem toCircle_two : (ZMod.toCircle (2 : ZMod 4) : ℂ) = -1 := by
  have h₁ : (ZMod.toCircle (2 : ZMod 4) : ℂ) * ZMod.toCircle (2 : ZMod 4) = 1 := by
    rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, show (2 : ZMod 4) + 2 = 0 by decide,
      AddChar.map_zero_eq_one, Circle.coe_one]
  refine (mul_self_eq_one_iff.mp h₁).resolve_left fun h => ?_
  rw [Circle.coe_eq_one, ← AddChar.map_zero_eq_one (ZMod.toCircle (N := 4)),
    ZMod.injective_toCircle.eq_iff] at h
  exact absurd h (by decide)

/-- The map is equivariant. -/
theorem map_source (g : Grp) (x : Space) : map (source g x) = target g (map x) := by
  let z : Circle := ZMod.toCircle g.toAdd.2
  obtain ⟨e, he, h₁⟩ : ∃ e : ℂ, (e = 1 ∨ e = -1) ∧ (sourceCharacters 2 g : ℂ) = e * z := by
    rcases (by decide : ∀ s : ZMod 2, double s = 0 ∨ double s = 2) g.toAdd.1 with h | h
    · refine ⟨1, Or.inl rfl, ?_⟩
      change (ZMod.toCircle (double g.toAdd.1 + g.toAdd.2) : ℂ) = _
      rw [h, zero_add, one_mul]
    · refine ⟨-1, Or.inr rfl, ?_⟩
      change (ZMod.toCircle (double g.toAdd.1 + g.toAdd.2) : ℂ) = _
      rw [h, AddChar.map_add_eq_mul, Circle.coe_mul, toCircle_two]
  have h₂ : (targetCharacters 1 g : ℂ) = z * z := by
    change (ZMod.toCircle (g.toAdd.2 + g.toAdd.2) : ℂ) = _
    rw [AddChar.map_add_eq_mul, Circle.coe_mul]
  have h₃ : (targetCharacters 2 g : ℂ) = z * (e * z) := by
    rw [← h₁]
    change (ZMod.toCircle (g.toAdd.2 + weight₂ g.toAdd) : ℂ) = _
    rw [AddChar.map_add_eq_mul, Circle.coe_mul]
    rfl
  have hs (i : Fin 3) : source g x i = sourceCharacters i g * x i := rfl
  have ht (i : Fin 3) (y : Space) : target g y i = targetCharacters i g * y i := rfl
  have h0 : source g x 0 = x 0 := one_mul _
  have h1 : source g x 1 = z * x 1 := rfl
  have hp (y : Space) : powers y 1 = RadialMap.pow 2 (y 1) ∧ powers y 2 = RadialMap.pow 2 (y 2) :=
    ⟨rfl, rfl⟩
  ext i
  fin_cases i
  · change RadialMap.pow 1 (source g x 0) = 1 * RadialMap.pow 1 (x 0)
    rw [h0, one_mul]
  · change turn (powers (turn (source g x))) 1 = target g (turn (powers (turn x))) 1
    rw [ht, h₂, turn_apply_one, turn_apply_one, (hp _).1, (hp _).2, (hp _).1, (hp _).2,
      turn_apply_one, turn_apply_two, turn_apply_one, turn_apply_two, h1, hs 2, h₁]
    rcases he with rfl | rfl
    · rw [show (c : ℂ) * (z * x 1 + 1 * z * x 2) = z * (c * (x 1 + x 2)) by ring,
        show (c : ℂ) * (z * x 1 - 1 * z * x 2) = z * (c * (x 1 - x 2)) by ring,
        RadialMap.pow_mul, RadialMap.pow_mul]
      norm_cast
      push_cast
      ring
    · rw [show (c : ℂ) * (z * x 1 + -1 * z * x 2) = z * (c * (x 1 - x 2)) by ring,
        show (c : ℂ) * (z * x 1 - -1 * z * x 2) = z * (c * (x 1 + x 2)) by ring,
        RadialMap.pow_mul, RadialMap.pow_mul]
      norm_cast
      push_cast
      ring
  · change turn (powers (turn (source g x))) 2 = target g (turn (powers (turn x))) 2
    rw [ht, h₃, turn_apply_two, turn_apply_two, (hp _).1, (hp _).2, (hp _).1, (hp _).2,
      turn_apply_one, turn_apply_two, turn_apply_one, turn_apply_two, h1, hs 2, h₁]
    rcases he with rfl | rfl
    · rw [show (c : ℂ) * (z * x 1 + 1 * z * x 2) = z * (c * (x 1 + x 2)) by ring,
        show (c : ℂ) * (z * x 1 - 1 * z * x 2) = z * (c * (x 1 - x 2)) by ring,
        RadialMap.pow_mul, RadialMap.pow_mul]
      norm_cast
      push_cast
      ring
    · rw [show (c : ℂ) * (z * x 1 + -1 * z * x 2) = z * (c * (x 1 - x 2)) by ring,
        show (c : ℂ) * (z * x 1 - -1 * z * x 2) = z * (c * (x 1 + x 2)) by ring,
        RadialMap.pow_mul, RadialMap.pow_mul]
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
    (r.deg Φ (isEquiv_of_smul coe_smul_target Φ_smul)).natAbs = 4 := by
  rw [r.natAbs_deg_repSphere _ powers (turn.trans (allFixed _)) (turn.trans (allFixed _))
    fun x y h => ?_, powers, RadialMap.degree_pows, Fin.prod_univ_three]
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
    ext i
    fin_cases i
    · change RadialMap.pow 1 (y.1 0) = RadialMap.pow 1 (x ⟨0, rfl⟩)
      rw [h₀]
    · change turn (powers (turn y.1)) 1 = 0
      rw [turn_apply_one]
      change (c : ℂ) * (RadialMap.pow 2 (turn y.1 1) + RadialMap.pow 2 (turn y.1 2)) = 0
      rw [turn_apply_one, turn_apply_two, h₁, h₂]
      simp
    · change turn (powers (turn y.1)) 2 = 0
      rw [turn_apply_two]
      change (c : ℂ) * (RadialMap.pow 2 (turn y.1 1) - RadialMap.pow 2 (turn y.1 2)) = 0
      rw [turn_apply_one, turn_apply_two, h₁, h₂]
      simp

theorem natAbs_deg_K (r : FixedRow target Source K) :
    (r.deg Φ (isEquiv_of_smul coe_smul_target Φ_smul)).natAbs = 2 := by
  rw [r.natAbs_deg_repSphere _ (RadialMap.pows fun i => ![1, 2, 2] i.1)
    (diagonalFixed _ fun i => (fixed_K_iff i).1) (diagonalFixed _ fun i => (fixed_K_iff i).2)
      fun x y h => ?_, RadialMap.degree_pows]
  · decide
  · have h₀ : y.1 0 = x ⟨0, by decide⟩ := by rw [h]; rfl
    have h₁ : y.1 1 = x ⟨1, by decide⟩ := by rw [h]; rfl
    have h₂ : y.1 2 = 0 := by rw [h]; rfl
    have hc : RadialMap.pow 2 ((c : ℂ) * x ⟨1, by decide⟩) =
        c * RadialMap.pow 2 (x ⟨1, by decide⟩) := by
      have := (RadialMap.pow 2).map_smul (inv_nonneg.mpr (Real.sqrt_nonneg 2)) (x ⟨1, by decide⟩)
      simpa [c, Complex.real_smul] using this
    ext i
    fin_cases i
    · change RadialMap.pow 1 (y.1 0) = RadialMap.pow 1 (x ⟨0, by decide⟩)
      rw [h₀]
    · change turn (powers (turn y.1)) 1 = RadialMap.pow 2 (x ⟨1, by decide⟩)
      rw [turn_apply_one]
      change (c : ℂ) * (RadialMap.pow 2 (turn y.1 1) + RadialMap.pow 2 (turn y.1 2)) = _
      rw [turn_apply_one, turn_apply_two, h₁, h₂, add_zero, sub_zero, hc]
      linear_combination RadialMap.pow 2 (x ⟨1, by decide⟩) * two_mul_c_mul_c
    · change turn (powers (turn y.1)) 2 = 0
      rw [turn_apply_two]
      change (c : ℂ) * (RadialMap.pow 2 (turn y.1 1) - RadialMap.pow 2 (turn y.1 2)) = 0
      rw [turn_apply_one, turn_apply_two, h₁, h₂, add_zero, sub_zero, sub_self, mul_zero]

/-! ### The coefficients -/

theorem isLocallyLinear : IsLocallyLinear Grp Source := isLocallyLinear_repSphere _

/-- The data for the degree on `M`. -/
theorem nonempty_row_bot : Nonempty (FixedRow target Source ⊥) :=
  nonempty_fixedRow_repSphere _ _ _ (finrank_bot _) (finrank_bot _)

/-- The data for the degree on `M^K`. -/
theorem nonempty_row_K : Nonempty (FixedRow target Source K) :=
  nonempty_fixedRow_repSphere (m := 2) _ _ _ (finrank_fixedVec_diagonalRep _ fun i =>
    (fixed_K_iff i).1) (finrank_fixedVec_diagonalRep _ fun i => (fixed_K_iff i).2)

/-- The data for the degree on `M^G`. -/
theorem nonempty_row_top : Nonempty (FixedRow target Source ⊤) :=
  nonempty_fixedRow_repSphere (m := 0) _ _ _ (finrank_fixedVec_diagonalRep _ fun i =>
    (fixed_top_iff i).1) (finrank_fixedVec_diagonalRep _ fun i => (fixed_top_iff i).2)

/-- The coefficients `α(G, H)` modulo `4` are given by the degrees of the map `Φ`: there is an odd
number `b` with `deg(Φ | M^H) ≡ b α(G, H)` for all subgroups `H`. -/
theorem exists_deg_modEq (X : NormalMap target Source ⊤) : ∃ b : ℤ, (b % 4 = 1 ∨ b % 4 = 3) ∧
    ∀ (H : Subgroup Grp) (r : FixedRow target Source H),
      r.deg Φ (isEquiv_of_smul coe_smul_target Φ_smul) ≡ b * alpha X r [ZMOD 4] := by
  let e : Space := EuclideanSpace.single 0 1
  let y : sphere (0 : Space) 1 := ⟨e, mem_sphere_zero_iff_norm.mpr (by simp [e])⟩
  have hy (g : Grp) : g • y = y := Subtype.ext ((diagonalRep_eq_self_iff g e).mpr fun i hi => by
    obtain rfl : i = 0 := by
      by_contra h
      exact hi (by simp [e, h])
    rfl)
  obtain ⟨b, hb⟩ := exists_degree_sub_modEq_mul_alpha coe_smul_target isLocallyLinear
    (fun x => (dim_eq x).le) isPreconnected four_dvd_index X Φ (ContinuousMap.const _ y) Φ_smul
      fun g _ => (hy g).symm
  have h (H : Subgroup Grp) (r : FixedRow target Source H) :
      r.deg Φ (isEquiv_of_smul coe_smul_target Φ_smul) ≡ b * alpha X r [ZMOD 4] := by
    have h₁ := hb H r r.normalizerConcordant_repSphere
    rwa [r.deg_const, sub_zero] at h₁
  refine ⟨b, ?_, h⟩
  obtain ⟨r⟩ := nonempty_row_top
  have h₁ := h ⊤ r
  have h₂ := natAbs_deg_top r
  unfold Int.ModEq at h₁
  rcases alpha_self X r with h₃ | h₃ <;> rw [h₃] at h₁ <;> omega

/-- `α(G, e) ≡ 0 (mod 4)` for all normal maps and all orientations. -/
theorem alpha_top_bot (X : NormalMap target Source ⊤) (r : FixedRow target Source ⊥) :
    alpha X r % 4 = 0 := by
  obtain ⟨b, hb, h⟩ := exists_deg_modEq X
  have h₁ := h ⊥ r
  have h₂ := natAbs_deg_bot r
  rw [Int.ModEq, Int.mul_emod] at h₁
  rcases hb with hb | hb <;> rw [hb] at h₁ <;> omega

/-- `α(G, K) ≡ 2 (mod 4)` for all normal maps and all orientations. -/
theorem alpha_top_K (X : NormalMap target Source ⊤) (r : FixedRow target Source K) :
    alpha X r % 4 = 2 := by
  obtain ⟨b, hb, h⟩ := exists_deg_modEq X
  have h₁ := h K r
  have h₂ := natAbs_deg_K r
  rw [Int.ModEq, Int.mul_emod] at h₁
  rcases hb with hb | hb <;> rw [hb] at h₁ <;> omega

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

/-- **The two sides of the formula** `α(G, e) = α(G, K) α(K, e)` are not congruent modulo `4`, for
all normal maps and all orientations. The factor `α(K, K) = ± 1` is that of `corollary_3_9`. -/
theorem alpha_ne (X : NormalMap target Source ⊤) (Y : NormalMap target Source K)
    (r : FixedRow target Source ⊥) (r' : FixedRow target Source K) :
    ¬ alpha X r ≡ alpha Y r' * (alpha X r' * alpha Y r) [ZMOD 4] := by
  have h₁ := alpha_top_bot X r
  have h₂ := alpha_top_K X r'
  have h₃ := alpha_K_bot Y r
  obtain ⟨m, hm⟩ : ∃ m, alpha X r' = 4 * m + 2 := ⟨alpha X r' / 4, by omega⟩
  obtain ⟨n, hn⟩ : ∃ n, alpha Y r = 2 * n + 1 := ⟨alpha Y r / 2, by omega⟩
  have h₄ : alpha X r' * alpha Y r = 4 * (2 * m * n + m + n) + 2 := by
    rw [hm, hn]
    ring
  rw [Int.ModEq, h₁, h₄]
  rcases alpha_self Y r' with h | h <;> rw [h] <;> omega

theorem mk_mem_equalDimensionTypes (x : Source) : OrbitType.mk (stabilizer Grp x) ∈
    equalDimensionTypes Source (sphere (0 : Space) 1) (⊥ : Subgroup Grp) :=
  have := continuousConstSMul_unitSphere coe_smul_target
  (mem_equalDimensionTypes_iff _ _).mpr ⟨orbitType_mk_mono bot_le, ⟨x, rfl⟩, dim_eq x⟩

/-- A point with the isotropy group `G`. -/
theorem exists_stabilizer_top : ∃ x : Source, stabilizer Grp x = ⊤ := by
  let e : Space := EuclideanSpace.single 0 1
  refine ⟨⟨e, mem_sphere_zero_iff_norm.mpr (by simp [e])⟩, (Subgroup.eq_top_iff' _).mpr fun g =>
    mem_stabilizer_repSphere.mpr fun i hi => ?_⟩
  obtain rfl : i = 0 := by
    by_contra h
    exact hi (by simp [e, h])
  rfl

/-- A point with the isotropy group `K`. -/
theorem exists_stabilizer_K : ∃ x : Source, stabilizer Grp x = K := by
  let e : Space := EuclideanSpace.single 1 1
  refine ⟨⟨e, mem_sphere_zero_iff_norm.mpr (by simp [e])⟩, Subgroup.ext fun g =>
    mem_stabilizer_repSphere.trans ⟨fun h => ?_, fun h i hi => ?_⟩⟩
  · exact (weightCharacter_eq_one_iff weight₁ g).mp (h 1 (by simp [e]))
  · obtain rfl : i = 1 := by
      by_contra h
      exact hi (by simp [e, h])
    exact (weightCharacter_eq_one_iff weight₁ g).mpr h

/-- The orbit types of an abelian group are given by the subgroups. -/
theorem eq_of_mk_eq {P Q : Subgroup Grp} (h : OrbitType.mk P = OrbitType.mk Q) : P = Q := by
  obtain ⟨g, rfl⟩ := orbitType_mk_eq_mk_iff.mp h
  ext h
  refine ⟨fun hh => ⟨h, hh, by simp⟩, ?_⟩
  rintro ⟨k, hk, rfl⟩
  simpa using hk

/-- **The example for Corollary 3.9** (p. 52). The abelian group `G = ℤ/2 × ℤ/4` acts orthogonally
on `M = S⁵` and on `S = S⁵`. The orbit types of `G` and `K` belong to `O_*(M, S)`, the fixed sets
`M^G` and `M^K` are connected, `dim M^P = dim S^P` for the isotropy groups `P`, and the degrees on
`M` and `M^K` are defined for some orientations. There are normal maps for `G` and `K`, and for all
normal maps and all orientations `α(G, e)` and `α(G, K) α(K, e)` are not congruent modulo `4`. So
the condition `ComparableIsotropy` in `corollary_3_9` does not hold here, and it cannot be
omitted. -/
theorem example_3_9 :
    OrbitType.mk K ∈ equalDimensionTypes Source (sphere (0 : Space) 1) (⊥ : Subgroup Grp) ∧
    OrbitType.mk ⊤ ∈ equalDimensionTypes Source (sphere (0 : Space) 1) (⊥ : Subgroup Grp) ∧
    IsPreconnected (fixedSubMulAction K Source : Set Source) ∧
    IsPreconnected (fixedSubMulAction (⊤ : Subgroup Grp) Source : Set Source) ∧
    (∀ x : Source, coveringDim (fixedSubMulAction (stabilizer Grp x) Source) =
      coveringDim (fixedSubMulAction (stabilizer Grp x) (sphere (0 : Space) 1))) ∧
    Nonempty (FixedRow target Source ⊥) ∧ Nonempty (FixedRow target Source K) ∧
    Nonempty (NormalMap target Source ⊤) ∧ Nonempty (NormalMap target Source K) ∧
    (∀ (X : NormalMap target Source ⊤) (Y : NormalMap target Source K)
      (r : FixedRow target Source ⊥) (r' : FixedRow target Source K),
        ¬ alpha X r ≡ alpha Y r' * (alpha X r' * alpha Y r) [ZMOD 4]) ∧
    ¬ ComparableIsotropy Source (sphere (0 : Space) 1) K ⊤ := by
  obtain ⟨x, hx⟩ := exists_stabilizer_K
  obtain ⟨x', hx'⟩ := exists_stabilizer_top
  have hK := mk_mem_equalDimensionTypes x
  have hL := mk_mem_equalDimensionTypes x'
  have hcK := isPreconnected x
  have hcL := isPreconnected x'
  rw [hx] at hK hcK
  rw [hx'] at hL hcL
  have hd (x : Source) := (dim_eq x).le
  have hn (P : Subgroup Grp) (h : OrbitType.mk P ∈ equalDimensionTypes Source
      (sphere (0 : Space) 1) (⊥ : Subgroup Grp))
      (hc : IsPreconnected (fixedSubMulAction P Source : Set Source)) :
      Nonempty (NormalMap target Source P) := by
    have h₁ : (OrbitType.mk P).out = P := eq_of_mk_eq (OrbitType.mk_out _)
    have h₂ := exists_normalMap (L := OrbitType.mk P) coe_smul_target isLocallyLinear hd h
    rw [h₁] at h₂
    exact h₂ hc
  refine ⟨hK, hL, hcK, hcL, dim_eq, nonempty_row_bot, nonempty_row_K, hn _ hL hcL, hn _ hK hcK,
    alpha_ne, fun h => ?_⟩
  obtain ⟨X, Y, h₁⟩ := corollary_3_9 coe_smul_target isLocallyLinear hd le_top inferInstance hK hL
    hcK hcL h
  obtain ⟨r⟩ := nonempty_row_bot
  obtain ⟨r'⟩ := nonempty_row_K
  exact alpha_ne X Y r r' (h₁ ⊥ bot_le r r' ▸ Int.ModEq.refl _)

end ChainExample

end KushkuleyBalanov
