module

public import TopComb.TransformationGroups.KnotSpaceFlat
public import TopComb.TransformationGroups.KnotSpaceRep

/-!
# Linear charts of `O(n)`-spaces with orbit types of pairs of vectors

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
Theorem V.10.2 (p. 285). Let `X` be a manifold with boundary `B` and `A ⊆ B` a closed submanifold
of codimension two in `B`, and let `W(S)` be the `O(n)`-space over `X` of a family `S` of Gram
matrices. A linear slice at a point over `a ∈ A` is a representation `V` of `O(n)` with an
equivariant open embedding `V → W(S)`; it gives an open map `f : V → X` whose fibres are the orbits
and an equivariant map `m : V → ℝⁿ × ℝⁿ` with the Gram matrices `S ∘ f` and with the isotropy groups
of `V` (`TopComb.GramChart`).

* `TopComb.GramChart.finrank_fixedVectors`, `TopComb.GramChart.finrank_oddVectors`: if `dim A = k`
  and `dim B = k + 2`, then `dim V^G = k` and `dim F = 2`, `F` as in `TopComb.oddVectors`. For
  `f` restricts to an open embedding `V^G → A` and to a map `V^{O(n-1)} → B` which is open and
  two to one off `V^G`.
-/

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace MulAction Matrix Module

namespace TopComb

attribute [local instance] continuousSMul_orthogonalGroup_euclideanSpace

/-! ### Pairs of vectors fixed by `O(n - 1)` -/

section Pairs

variable {n : ℕ} (hn : 2 ≤ n)

include hn in
/-- **A pair of vectors is dependent exactly when a translate is fixed by `O(n - 1)`.** -/
theorem norm_pairGram_eq_iff (M : FramePair n) : ‖(pairGram M).2‖ = (pairGram M).1 ↔
    ∃ g : orthogonalGroup (Fin n) ℝ, ∀ A ∈ orthogonalStabilizer n 1, A • g • M = g • M := by
  have hpair (x y : ℝ) : pairGram ((x • sigmaE0 hn, y • sigmaE0 hn) : FramePair n) =
      (x ^ 2 + y ^ 2, (⟨x, y⟩ : ℂ) ^ 2) := by
    have h₁ (x : ℝ) : ‖x • sigmaE0 hn‖ ^ 2 = x ^ 2 := by
      rw [norm_smul, norm_sigmaE0, mul_one, Real.norm_eq_abs, sq_abs]
    refine Prod.ext ?_ (Complex.ext ?_ ?_)
    · simp only [pairGram, h₁]
    · simp only [pairGram, h₁, pow_two, Complex.mul_re]
    · simp only [pairGram, real_inner_smul_left, real_inner_smul_right, inner_sigmaE0_self, pow_two,
        Complex.mul_im]
      ring
  constructor
  · intro h
    obtain ⟨z, hz, hw⟩ := exists_eq_norm_mul_sq (pairGram M).2
    have h0 : 0 ≤ (pairGram M).1 := h ▸ norm_nonneg _
    set r := Real.sqrt (pairGram M).1
    have hr : r ^ 2 = (pairGram M).1 := Real.sq_sqrt h0
    obtain ⟨g, hg⟩ := exists_smul_eq_of_pairGram_eq (M := M)
      (M' := ((r * z.re) • sigmaE0 hn, (r * z.im) • sigmaE0 hn)) (by
        rw [hpair]
        refine Prod.ext ?_ ?_
        · rw [← hr]
          rw [Complex.normSq_apply] at hz
          linear_combination (-(r ^ 2)) * hz
        · rw [hw, h, ← hr]
          have : (⟨r * z.re, r * z.im⟩ : ℂ) = r * z := by
            refine Complex.ext ?_ ?_ <;> simp
          rw [this]
          push_cast
          ring)
    refine ⟨g, fun A hA => ?_⟩
    have hA' := (mem_orthogonalStabilizer_one_iff hn).1 hA
    rw [hg]
    exact Prod.ext (by rw [Prod.smul_fst, smul_comm, hA']) (by rw [Prod.smul_snd, smul_comm, hA'])
  · rintro ⟨g, hg⟩
    have h₁ := eq_of_forall_orthogonalStabilizer_one hn
      (v := (g • M).1) fun A hA => congrArg Prod.fst (hg A hA)
    have h₂ := eq_of_forall_orthogonalStabilizer_one hn
      (v := (g • M).2) fun A hA => congrArg Prod.snd (hg A hA)
    rw [← pairGram_smul g M, show g • M = ((g • M).1, (g • M).2) from rfl, h₁, h₂, hpair, norm_pow,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
    ring

/-- A pair of vectors is zero exactly when it is fixed by `O(n)`. -/
theorem pairGram_fst_eq_zero_iff (M : FramePair n) : (pairGram M).1 = 0 ↔
    ∀ g : orthogonalGroup (Fin n) ℝ, g • M = M := by
  constructor
  · intro h g
    have h1 : ‖M.1‖ ^ 2 + ‖M.2‖ ^ 2 = 0 := h
    have h3 : ‖M.1‖ ^ 2 = 0 := by linarith [sq_nonneg ‖M.1‖, sq_nonneg ‖M.2‖]
    have h4 : ‖M.2‖ ^ 2 = 0 := by linarith [sq_nonneg ‖M.1‖, sq_nonneg ‖M.2‖]
    have h2 : M = 0 := Prod.ext (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h3))
      (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h4))
    rw [h2, smul_zero]
  · intro h
    obtain ⟨m, hm⟩ := exists_orthogonalGroup_smul_eq (LinearIsometryEquiv.neg ℝ
      (E := EuclideanSpace ℝ (Fin n)))
    have h₁ : M.1 = 0 := eq_zero_of_eq_neg_self
      ((congrArg Prod.fst (h m)).symm.trans (hm M.1))
    have h₂ : M.2 = 0 := eq_zero_of_eq_neg_self
      ((congrArg Prod.snd (h m)).symm.trans (hm M.2))
    simp [pairGram, h₁, h₂]

end Pairs

/-! ### Linear charts -/

section Chart

variable {n : ℕ} (hn : 2 ≤ n) {X : Type} [TopologicalSpace X] (S : C(X, gramCone))
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (ρ : orthogonalGroup (Fin n) ℝ →* (V →L[ℝ] V))

/-- **Linear charts of the `O(n)`-space of a family `S` of Gram matrices**: an open map
`f : V → X` whose fibres are the orbits of the representation `V`, and an equivariant map
`m : V → ℝⁿ × ℝⁿ` with the isotropy groups of `V` and the Gram matrices `S ∘ f`. -/
structure GramChart where
  /-- The map to the base. -/
  base : C(V, X)
  /-- The map to the pairs of vectors. -/
  pair : C(V, FramePair n)
  isOpenMap_base : IsOpenMap base
  base_eq_iff : ∀ v v', base v = base v' ↔ ∃ g, ρ g v = v'
  pair_smul : ∀ g v, pair (ρ g v) = g • pair v
  fixed_iff : ∀ g v, ρ g v = v ↔ g • pair v = pair v
  pairGram_pair : ∀ v, pairGram (pair v) = S (base v)
  continuous_rep : Continuous fun p : orthogonalGroup (Fin n) ℝ × V => ρ p.1 p.2

namespace GramChart

variable {S ρ} (κ : GramChart S ρ) {B A : Set X} (h : IsGramFamily B A S)

include κ in
theorem isPairRep : IsPairRep ρ := fun v => ⟨κ.pair v, fun g => κ.fixed_iff g v⟩

include h in
theorem base_mem_iff {v : V} : κ.base v ∈ A ↔ v ∈ fixedVectors ρ := by
  have h₁ : κ.base v ∈ A ↔ (S (κ.base v)).1.1 = 0 :=
    ⟨h.zero _, fun h₀ => by_contra fun hA => (h.pos _ hA).ne' h₀⟩
  rw [h₁, ← κ.pairGram_pair, pairGram_fst_eq_zero_iff]
  exact forall_congr' fun g => (κ.fixed_iff g v).symm

include hn h in
theorem base_mem_boundary_iff {v : V} : κ.base v ∈ B ↔
    ∃ g, ∀ A ∈ orthogonalStabilizer n 1, ρ A (ρ g v) = ρ g v := by
  have h₁ : κ.base v ∈ B ↔ ‖(S (κ.base v)).1.2‖ = (S (κ.base v)).1.1 :=
    ⟨h.boundary _, fun h₀ => by_contra fun hA => (h.interior _ hA).ne h₀⟩
  rw [h₁, ← κ.pairGram_pair, norm_pairGram_eq_iff hn]
  refine exists_congr fun g => forall₂_congr fun A _ => ?_
  rw [κ.fixed_iff, κ.pair_smul]

/-- `ρ(g⁻¹) ρ(g) = 1`. -/
theorem _root_.TopComb.rep_inv_apply (g : orthogonalGroup (Fin n) ℝ) (v : V) :
    ρ g⁻¹ (ρ g v) = v := by
  change (ρ g⁻¹ * ρ g) v = v
  rw [← map_mul, inv_mul_cancel, map_one]
  rfl

theorem _root_.TopComb.rep_mul_apply (g g' : orthogonalGroup (Fin n) ℝ) (v : V) :
    ρ (g * g') v = ρ g (ρ g' v) := by
  rw [map_mul]
  rfl

theorem base_rep (g : orthogonalGroup (Fin n) ℝ) (v : V) : κ.base (ρ g v) = κ.base v :=
  ((κ.base_eq_iff _ _).2 ⟨g, rfl⟩).symm

include κ in
/-- The saturation of a closed set is closed. -/
theorem isClosed_saturation {C : Set V} (hC : IsClosed C) : IsClosed {v | ∃ g, ρ g v ∈ C} := by
  have h₁ : IsClosed {p : orthogonalGroup (Fin n) ℝ × V | ρ p.1 p.2 ∈ C} :=
    hC.preimage κ.continuous_rep
  convert isClosedMap_snd_of_compactSpace _ h₁ using 1
  ext v
  exact ⟨fun ⟨g, hg⟩ => ⟨(g, v), hg, rfl⟩, fun ⟨p, hp, hv⟩ => ⟨p.1, hv ▸ hp⟩⟩

/-- The vectors fixed by `O(n - 1)`. -/
def _root_.TopComb.lineVectors (ρ : orthogonalGroup (Fin n) ℝ →* (V →L[ℝ] V)) :
    Submodule ℝ V where
  carrier := {v | ∀ A ∈ orthogonalStabilizer n 1, ρ A v = v}
  add_mem' hv hw g hg := by rw [map_add, hv g hg, hw g hg]
  zero_mem' g _ := map_zero _
  smul_mem' c v hv g hg := by rw [map_smul, hv g hg]

theorem _root_.TopComb.fixedVectors_le_lineVectors : fixedVectors ρ ≤ lineVectors ρ :=
  fun _ hv g _ => hv g

theorem _root_.TopComb.rep_pi_mem {v : V} (hv : v ∈ lineVectors ρ) :
    ρ (planeRotation hn Real.pi) v ∈ lineVectors ρ := by
  intro A hA
  have h₁ : (planeRotation hn Real.pi)⁻¹ * A * planeRotation hn Real.pi ∈
      orthogonalStabilizer n 1 := by
    rw [mem_orthogonalStabilizer_one_iff hn, mul_smul, mul_smul, planeRotation_pi_smul_sigmaE0,
      smul_neg, (mem_orthogonalStabilizer_one_iff hn).1 hA, inv_smul_eq_iff,
      planeRotation_pi_smul_sigmaE0]
  have h₂ := hv _ h₁
  have h₃ : A * planeRotation hn Real.pi = planeRotation hn Real.pi *
      ((planeRotation hn Real.pi)⁻¹ * A * planeRotation hn Real.pi) := by group
  rw [← rep_mul_apply, h₃, rep_mul_apply, h₂]

/-- **The fibres on the vectors fixed by `O(n - 1)`** are the pairs `v, ρ(R(π)) v`. -/
theorem eq_or_eq_of_base_eq {v v' : V} (hv : v ∈ lineVectors ρ) (hv' : v' ∈ lineVectors ρ)
    (hvv : κ.base v = κ.base v') : v' = v ∨ v' = ρ (planeRotation hn Real.pi) v := by
  obtain ⟨g, rfl⟩ := (κ.base_eq_iff _ _).1 hvv
  by_cases hfix : ∀ g, ρ g v = v
  · exact .inl (hfix g)
  have hline {v : V} (hv : v ∈ lineVectors ρ) : ∃ a b : ℝ,
      κ.pair v = (a • sigmaE0 hn, b • sigmaE0 hn) :=
    ⟨_, _, Prod.ext
      (eq_of_forall_orthogonalStabilizer_one hn fun A hA =>
        congrArg Prod.fst ((κ.fixed_iff A v).1 (hv A hA)))
      (eq_of_forall_orthogonalStabilizer_one hn fun A hA =>
        congrArg Prod.snd ((κ.fixed_iff A v).1 (hv A hA)))⟩
  obtain ⟨a, b, hab⟩ := hline hv
  obtain ⟨a', b', hab'⟩ := hline hv'
  rw [κ.pair_smul, hab] at hab'
  -- `g e₀ = ± e₀`
  have hg : ∃ c : ℝ, g • sigmaE0 hn = c • sigmaE0 hn := by
    have key {a a' : ℝ} (ha : a ≠ 0) (h : g • a • sigmaE0 hn = a' • sigmaE0 hn) :
        ∃ c : ℝ, g • sigmaE0 hn = c • sigmaE0 hn := ⟨a⁻¹ * a', by
      rw [mul_smul, ← h, smul_comm g, inv_smul_smul₀ ha]⟩
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · refine absurd (fun g => (κ.fixed_iff g v).2 ?_) hfix
        rw [hab, ha, hb, zero_smul]
        exact smul_zero g
      · exact key hb (congrArg Prod.snd hab')
    · exact key ha (congrArg Prod.fst hab')
  obtain ⟨c, hc⟩ := hg
  have hc1 : |c| = 1 := by
    have := congrArg norm hc
    rwa [norm_orthogonalGroup_smul, norm_smul, norm_sigmaE0, mul_one, Real.norm_eq_abs,
      eq_comm] at this
  rcases eq_or_eq_neg_of_abs_eq hc1 with rfl | rfl
  · exact .inl (hv _ ((mem_orthogonalStabilizer_one_iff hn).2 (by rw [hc, one_smul])))
  · refine .inr ?_
    have h₁ : (planeRotation hn Real.pi)⁻¹ * g ∈ orthogonalStabilizer n 1 := by
      rw [mem_orthogonalStabilizer_one_iff hn, mul_smul, hc, inv_smul_eq_iff,
        planeRotation_pi_smul_sigmaE0, neg_one_smul]
    have h₂ : g = planeRotation hn Real.pi * ((planeRotation hn Real.pi)⁻¹ * g) := by group
    conv_lhs => rw [h₂, rep_mul_apply, hv _ h₁]

/-! ### Dimensions -/

variable [FiniteDimensional ℝ V]

include h in
/-- **`dim V^G = dim A`.** -/
theorem finrank_fixedVectors [T2Space X] {k : ℕ} {a : X} (ha : a ∈ A)
    (hA : IsLocallyEuclideanAt (⟨a, ha⟩ : A) k) (h₀ : κ.base 0 = a) :
    finrank ℝ (fixedVectors ρ) = k := by
  let φ : fixedVectors ρ → A := fun v => ⟨κ.base v, (κ.base_mem_iff h).2 v.2⟩
  have hφ : Continuous φ := by fun_prop
  have hinj : Injective φ := fun v v' hv => by
    obtain ⟨g, hg⟩ := (κ.base_eq_iff _ _).1 (congrArg Subtype.val hv)
    exact Subtype.ext ((v.2 g).symm.trans hg)
  have hopen : IsOpenMap φ := by
    intro U hU
    obtain ⟨U', hU', rfl⟩ := isOpen_induced_iff.1 hU
    refine isOpen_induced_iff.2 ⟨κ.base '' U', κ.isOpenMap_base _ hU', ?_⟩
    ext x
    constructor
    · rintro ⟨v, hv, hvx⟩
      have h₁ : v ∈ fixedVectors ρ := (κ.base_mem_iff h).1 (hvx ▸ x.2)
      exact ⟨⟨v, h₁⟩, hv, Subtype.ext hvx⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, hv, rfl⟩
  have h₁ := (isLocallyEuclideanAt_finiteDimensional (0 : fixedVectors ρ)).map
    (IsOpenEmbedding.of_continuous_injective_isOpenMap hφ hinj hopen)
  have h₂ : φ 0 = ⟨a, ha⟩ := Subtype.ext h₀
  exact (h₂ ▸ h₁).eq hA

include hn h κ in
/-- **`dim V^{O(n-1)} = dim B`** when `A` has empty interior in `B`. -/
theorem finrank_lineVectors [T2Space X] {d : ℕ} (hB : ∀ b : B, IsLocallyEuclideanAt b d)
    (hne : ∃ v ∈ lineVectors ρ, v ∉ fixedVectors ρ) : finrank ℝ (lineVectors ρ) = d := by
  obtain ⟨v₀, hv₀, hv₀'⟩ := hne
  let σ : lineVectors ρ → lineVectors ρ := fun v =>
    ⟨ρ (planeRotation hn Real.pi) v, rep_pi_mem hn v.2⟩
  have hσ : Continuous σ := by fun_prop
  have hne : (⟨v₀, hv₀⟩ : lineVectors ρ) ≠ σ ⟨v₀, hv₀⟩ := fun h₁ => hv₀' fun g =>
    κ.isPairRep.fixed_of_rotation hn (fun A hA => hv₀ A (orthogonalStabilizer_two_le_one hn hA))
      (α := Real.pi) (by rw [Real.cos_pi]; norm_num) (congrArg Subtype.val h₁).symm g
  obtain ⟨P, Q, hP, hQ, hvP, hvQ, hPQ⟩ := t2_separation hne
  let O := P ∩ σ ⁻¹' Q
  have hO : IsOpen O := hP.inter (hQ.preimage hσ)
  have hmem (v : lineVectors ρ) : κ.base v ∈ B :=
    (κ.base_mem_boundary_iff hn h).2 ⟨1, by rw [map_one]; exact v.2⟩
  let q : lineVectors ρ → B := fun v => ⟨κ.base v, hmem v⟩
  have hq : Continuous q := by fun_prop
  have hqo : IsOpenMap q := by
    intro U hU
    let C : Set V := Subtype.val '' (U ∪ σ ⁻¹' U)ᶜ
    have hC : IsClosed C :=
      (lineVectors ρ).isClosed_of_finiteDimensional.isClosedEmbedding_subtypeVal
      |>.isClosedMap _ (hU.union (hU.preimage hσ)).isClosed_compl
    refine isOpen_induced_iff.2 ⟨κ.base '' {v | ∃ g, ρ g v ∈ C}ᶜ,
      κ.isOpenMap_base _ (κ.isClosed_saturation hC).isOpen_compl, ?_⟩
    ext x
    constructor
    · rintro ⟨v, hv, hvx⟩
      obtain ⟨g, hg⟩ := (κ.base_mem_boundary_iff hn h).1 (hvx ▸ x.2 : κ.base v ∈ B)
      let w : lineVectors ρ := ⟨ρ g v, hg⟩
      have hw : w ∈ U ∪ σ ⁻¹' U := by_contra fun hw => hv ⟨g, w, hw, rfl⟩
      have hqw : κ.base w = x := (κ.base_rep g v).trans hvx
      rcases hw with hw | hw
      · exact ⟨w, hw, Subtype.ext hqw⟩
      · exact ⟨σ w, hw, Subtype.ext ((κ.base_rep _ _).trans hqw)⟩
    · rintro ⟨v, hv, rfl⟩
      refine ⟨v, fun ⟨g, w, hw, hwg⟩ => hw ?_, rfl⟩
      have h₁ : κ.base v = κ.base w := by rw [hwg, κ.base_rep]
      rcases κ.eq_or_eq_of_base_eq hn w.2 v.2 h₁.symm with h₂ | h₂
      · exact .inl (Subtype.ext h₂ ▸ hv)
      · have h₃ : v = σ w := Subtype.ext h₂
        exact .inr (show σ w ∈ U from h₃ ▸ hv)
  have hinj : Injective fun v : O => q v := fun v v' hv => by
    have h₁ : κ.base v = κ.base v' := congrArg Subtype.val hv
    rcases κ.eq_or_eq_of_base_eq hn v.1.2 v'.1.2 h₁ with h₂ | h₂
    · exact Subtype.ext (Subtype.ext h₂.symm)
    · have h₃ : v'.1 = σ v := Subtype.ext h₂
      exact absurd (h₃ ▸ v.2.2 : v'.1 ∈ Q) (disjoint_left.1 hPQ v'.2.1)
  have hemb : IsOpenEmbedding fun v : O => q v :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap (hq.comp continuous_subtype_val) hinj
      (hqo.comp hO.isOpenMap_subtype_val)
  let v₁ : O := ⟨⟨v₀, hv₀⟩, hvP, hvQ⟩
  have h₁ : IsLocallyEuclideanAt v₁ (finrank ℝ (lineVectors ρ)) :=
    .of_map hO.isOpenEmbedding_subtypeVal
      (isLocallyEuclideanAt_finiteDimensional (v₁ : lineVectors ρ))
  exact (h₁.map hemb).eq (hB _)

include κ in
/-- `V^{O(n-1)} = V^G ⊕ F`. -/
theorem finrank_add : finrank ℝ (fixedVectors ρ) + finrank ℝ (oddVectors hn ρ) =
    finrank ℝ (lineVectors ρ) := by
  have h₁ : fixedVectors ρ ⊓ oddVectors hn ρ = ⊥ := (Submodule.eq_bot_iff _).2 fun v hv =>
    eq_zero_of_eq_neg_self ((hv.1 _).symm.trans hv.2.2)
  have h₂ : fixedVectors ρ ⊔ oddVectors hn ρ = lineVectors ρ := by
    refine le_antisymm (sup_le fixedVectors_le_lineVectors fun v hv => hv.1) fun v hv => ?_
    refine Submodule.mem_sup.2 ⟨(1 / 2 : ℝ) • (v + ρ (planeRotation hn Real.pi) v),
      Submodule.smul_mem _ _ (κ.isPairRep.add_rotation_mem hn fun A hA =>
        hv A (orthogonalStabilizer_two_le_one hn hA)), _,
      κ.isPairRep.sub_rotation_mem hn hv, by module⟩
  have h₃ := Submodule.finrank_sup_add_finrank_inf_eq (fixedVectors ρ) (oddVectors hn ρ)
  rw [h₁, h₂, finrank_bot, add_zero] at h₃
  exact h₃.symm

include h in
/-- **`dim F = 2`** for a submanifold `A` of codimension two of `B`. -/
theorem finrank_oddVectors [T2Space X] {k : ℕ} (hAB : A ⊆ B) {a : X} (ha : a ∈ A)
    (hA : IsLocallyEuclideanAt (⟨a, ha⟩ : A) k) (hB : ∀ b : B, IsLocallyEuclideanAt b (k + 2))
    (h₀ : κ.base 0 = a) : finrank ℝ (oddVectors hn ρ) = 2 := by
  have h₁ := κ.finrank_fixedVectors h ha hA h₀
  have h₂ := κ.finrank_add hn
  by_cases hne : ∃ v ∈ lineVectors ρ, v ∉ fixedVectors ρ
  · rw [κ.finrank_lineVectors hn h hB hne] at h₂
    omega
  · -- otherwise `A` is a neighborhood of `a` in `B`
    push Not at hne
    have hU : IsOpen (Subtype.val ⁻¹' range κ.base : Set B) :=
      κ.isOpenMap_base.isOpen_range.preimage continuous_subtype_val
    have hsub : ∀ x ∈ range κ.base, x ∈ B → x ∈ A := by
      rintro _ ⟨v, rfl⟩ hv
      obtain ⟨g, hg⟩ := (κ.base_mem_boundary_iff hn h).1 hv
      rw [← κ.base_rep g]
      exact (κ.base_mem_iff h).2 (hne _ hg)
    have hU' : IsOpen (Subtype.val ⁻¹' range κ.base : Set A) :=
      κ.isOpenMap_base.isOpen_range.preimage continuous_subtype_val
    let e : ↥(Subtype.val ⁻¹' range κ.base : Set A) → B := fun x => ⟨x.1, hAB x.1.2⟩
    have he : IsOpenEmbedding e := by
      refine .of_continuous_injective_isOpenMap (by fun_prop)
        (fun x y hxy => Subtype.ext (Subtype.ext (congrArg (fun b : B => (b : X)) hxy))) ?_
      intro O hO
      obtain ⟨O₁, hO₁, rfl⟩ := isOpen_induced_iff.1 hO
      obtain ⟨O₂, hO₂, rfl⟩ := isOpen_induced_iff.1 hO₁
      convert hU.inter (hO₂.preimage continuous_subtype_val) using 1
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.2, hy⟩
      · rintro ⟨hx, hx'⟩
        exact ⟨⟨⟨x, hsub _ hx x.2⟩, hx⟩, hx', rfl⟩
    have h₃ : (a : X) ∈ range κ.base := ⟨0, h₀⟩
    have h₄ : IsLocallyEuclideanAt
        (⟨⟨a, ha⟩, h₃⟩ : ↥(Subtype.val ⁻¹' range κ.base : Set A)) k :=
      .of_map hU'.isOpenEmbedding_subtypeVal hA
    have := (h₄.map he).eq (hB _)
    omega

end GramChart

end Chart

end TopComb
