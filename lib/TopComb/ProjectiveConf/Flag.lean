module

public import TopComb.Cohomology.Flags.RealCut
public import TopComb.Cohomology.DoubleCover.Characters
public import TopComb.Index.Products.HeightGE
public import TopComb.Index.Relations
public import TopComb.Combinatorics.Binary
public import Mathlib.Topology.LocalAtTarget

@[expose] public section

/-!
# Orthogonal pairs of lines and the cut lemma

For `ℝPⁿ = Examples.RP n`, the antipodal quotient of `Sⁿ`:

* `ProjectiveConf.rpClass n ∈ H¹(ℝPⁿ; 𝔽₂)`: the class of the antipodal cover, with
  `aᵐ ≠ 0` for `m ≤ n` (`ProjectiveConf.mono_rpClass_ne_zero`, from `ht Sⁿ = n`);
  `ProjectiveConf.xClass n = x₁ + x₂ ∈ H¹(ℝPⁿ × ℝPⁿ; 𝔽₂)`, the sum of its two pullbacks.
* `ProjectiveConf.cosSq n`: the continuous function `(ℓ₁, ℓ₂) ↦ ⟨u₁, u₂⟩²` for unit vectors
  `uᵢ ∈ ℓᵢ`; `ProjectiveConf.Fl n`, its zero set, the ordered pairs of orthogonal lines.
* `ProjectiveConf.homotopic_retract`: on the pairs of distinct lines (`cosSq < 1`), the inclusion
  into `ℝPⁿ × ℝPⁿ` is homotopic to a map into `Fl n`, moving the second line into the orthogonal
  complement of the first.
* `ProjectiveConf.pull_xClass_eq_zero`: `x₁ + x₂` restricts to zero on the non-orthogonal pairs
  (`cosSq ≠ 0`), where `⟨u₁, u₂⟩` is a sheet function of its cover.
* **The cut lemma** `ProjectiveConf.power_ne_zero_fl`: for `n = 2ᵏ`, `(x₁ + x₂)^{2n−2}` restricts to
  a nonzero class on `Fl n`. Otherwise it would restrict to zero on the distinct pairs, and with the
  previous point `(x₁ + x₂)^{2n−1} = 0` (`Height.cup_eq_zero_of_cover`); but
  `(x₁ + x₂)^{2n−1} = C(2n−1, n) (aⁿ × aⁿ⁻¹ + aⁿ⁻¹ × aⁿ) ≠ 0`, since `C(2n−1, n)` is odd for
  `n = 2ᵏ` (`Height.binomial_mono_ne_zero`).

Real projective spaces are metrizable (`ProjectiveConf.instMetrizableSpaceRP`).
-/

noncomputable section
open Set Topology Metric
open scoped RealInnerProductSpace

namespace TopComb.ProjectiveConf
open Examples Height Height.DoubleCover
open TopComb.Postnikov (pull)

/-- The ambient space `ℝⁿ⁺¹` of `Sⁿ`. -/
abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

/-! ### Real projective space -/

theorem isQuotientCoveringMap_projection (n : ℕ) : IsQuotientCoveringMap (projection n) ℤˣ :=
  TauCeti.RealProjectiveSpace.isQuotientCoveringMap_mk n

theorem isOpenQuotientMap_projection (n : ℕ) : IsOpenQuotientMap (projection n) :=
  TauCeti.RealProjectiveSpace.isOpenQuotientMap_mk n

theorem projection_eq_iff {n : ℕ} (u v : Sphere n) :
    projection n u = projection n v ↔ u = v ∨ u = -v :=
  TauCeti.RealProjectiveSpace.mk_eq_mk_iff n u v

@[simp] theorem projection_neg {n : ℕ} (u : Sphere n) : projection n (-u) = projection n u :=
  TauCeti.RealProjectiveSpace.mk_neg n u

instance instSecondCountableTopologyRP (n : ℕ) : SecondCountableTopology (RP n) :=
  (isOpenQuotientMap_projection n).secondCountableTopology

instance instMetrizableSpaceRP (n : ℕ) : TopologicalSpace.MetrizableSpace (RP n) :=
  TopologicalSpace.metrizableSpace_of_t3_secondCountable _

/-- The generator `a ∈ H¹(ℝPⁿ; 𝔽₂)`, the class of the antipodal cover. -/
def rpClass (n : ℕ) : H (RP n) 1 := w₁ (isQuotientCoveringMap_projection n)

/-- `aᵐ ≠ 0` for `m ≤ n`, from `ht Sⁿ = n`. -/
theorem mono_rpClass_ne_zero {n m : ℕ} (hm : m ≤ n) : mono (rpClass n) m ≠ 0 := by
  have h : Z2.HeightGE (Sphere n) n := Z2.le_ht_iff.mp (Z2.ht_sphere n).ge
  rw [Z2.heightGE_iff_of_cover (isQuotientCoveringMap_projection n)] at h
  cases m with
  | zero => exact Height.one_ne_zero
  | succ j => exact h.2 j (by omega)

/-- `x₁ + x₂ ∈ H¹(ℝPⁿ × ℝPⁿ; 𝔽₂)`. -/
def xClass (n : ℕ) : H (RP n × RP n) 1 :=
  pull (ContinuousMap.fst : C(RP n × RP n, RP n)) R 1 (rpClass n) +
    pull (ContinuousMap.snd : C(RP n × RP n, RP n)) R 1 (rpClass n)

/-- `(x₁ + x₂)^{2n−1} ≠ 0` on `ℝPⁿ × ℝPⁿ` for `n = 2ᵏ`: the binomial coefficient `C(2n−1, n)` is
odd. -/
theorem mono_xClass_ne_zero (k : ℕ) : mono (xClass (2 ^ k)) (2 * 2 ^ k - 1) ≠ 0 := by
  have hsum : 2 ^ k + (2 ^ k - 1) = 2 ^ (k + 1) - 1 := by
    rw [pow_succ]; have := Nat.one_le_two_pow (n := k); omega
  have h := binomial_mono_ne_zero (rpClass (2 ^ k)) (rpClass (2 ^ k)) (p := 2 ^ k) (q := 2 ^ k - 1)
    (mono_rpClass_ne_zero le_rfl) (mono_rpClass_ne_zero (Nat.sub_le _ _))
    (disjointBits_of_sum_two_pow_sub_one hsum).odd_choose
  have he : 2 ^ k + (2 ^ k - 1) = 2 * 2 ^ k - 1 := by have := Nat.one_le_two_pow (n := k); omega
  rw [he] at h
  exact h

/-! ### The squared cosine of two lines -/

/-- The projection `Sⁿ × Sⁿ → ℝPⁿ × ℝPⁿ`. -/
def proj₂ (n : ℕ) : C(Sphere n × Sphere n, RP n × RP n) := (projection n).prodMap (projection n)

theorem isOpenQuotientMap_proj₂ (n : ℕ) : IsOpenQuotientMap (proj₂ n) :=
  (isOpenQuotientMap_projection n).prodMap (isOpenQuotientMap_projection n)

theorem proj₂_eq_iff {n : ℕ} (a b : Sphere n × Sphere n) :
    proj₂ n a = proj₂ n b ↔ (a.1 = b.1 ∨ a.1 = -b.1) ∧ (a.2 = b.2 ∨ a.2 = -b.2) := by
  simp only [proj₂, ContinuousMap.prodMap_apply, Prod.map, Prod.mk.injEq, projection_eq_iff]

/-- `(u, v) ↦ ⟨u, v⟩²` on `Sⁿ × Sⁿ`. -/
def cosSqRep (n : ℕ) : C(Sphere n × Sphere n, ℝ) :=
  ⟨fun a => ⟪(a.1 : Vec n), (a.2 : Vec n)⟫ ^ 2, by fun_prop⟩

theorem cosSqRep_factors (n : ℕ) : Function.FactorsThrough (cosSqRep n) (proj₂ n) := by
  intro a b h
  obtain ⟨h1 | h1, h2 | h2⟩ := (proj₂_eq_iff a b).mp h <;>
    simp [cosSqRep, h1, h2, inner_neg_left, inner_neg_right]

/-- `(ℓ₁, ℓ₂) ↦ ⟨u₁, u₂⟩²` for unit vectors `uᵢ ∈ ℓᵢ`. -/
def cosSq (n : ℕ) : C(RP n × RP n, ℝ) :=
  (isOpenQuotientMap_proj₂ n).isQuotientMap.lift (cosSqRep n) (cosSqRep_factors n)

@[simp] theorem cosSq_proj₂ {n : ℕ} (a : Sphere n × Sphere n) :
    cosSq n (proj₂ n a) = ⟪(a.1 : Vec n), (a.2 : Vec n)⟫ ^ 2 :=
  DFunLike.congr_fun ((isOpenQuotientMap_proj₂ n).isQuotientMap.lift_comp (cosSqRep n)
    (cosSqRep_factors n)) a

theorem inner_self_sphere {n : ℕ} (u : Sphere n) : ⟪(u : Vec n), (u : Vec n)⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u, one_pow]

/-- The ordered pairs of orthogonal lines in `ℝⁿ⁺¹`. -/
def Fl (n : ℕ) : Set (RP n × RP n) := {z | cosSq n z = 0}

theorem isClosed_fl (n : ℕ) : IsClosed (Fl n) := isClosed_eq (cosSq n).continuous continuous_const

instance (n : ℕ) : CompactSpace (Fl n) := isCompact_iff_compactSpace.mp (isClosed_fl n).isCompact

/-- The pairs of distinct lines. -/
def Distinct (n : ℕ) : Set (RP n × RP n) := {z | cosSq n z < 1}

/-- The pairs of non-orthogonal lines. -/
def NonOrth (n : ℕ) : Set (RP n × RP n) := {z | cosSq n z ≠ 0}

theorem isOpen_distinct (n : ℕ) : IsOpen (Distinct n) :=
  isOpen_lt (cosSq n).continuous continuous_const

theorem isOpen_nonOrth (n : ℕ) : IsOpen (NonOrth n) :=
  isOpen_ne_fun (cosSq n).continuous continuous_const

theorem nonOrth_union_distinct (n : ℕ) : NonOrth n ∪ Distinct n = univ := by
  refine eq_univ_of_forall fun z => ?_
  by_cases h : cosSq n z = 0
  · right; change cosSq n z < 1; rw [h]; exact one_pos
  · left; exact h

/-! ### The line through a nonzero vector -/

/-- The line through a nonzero vector. -/
def lineOf (n : ℕ) : C({w : Vec n // w ≠ 0}, RP n) :=
  (projection n).comp ⟨fun w => ⟨‖(w : Vec n)‖⁻¹ • (w : Vec n), by
      simp [norm_smul, norm_ne_zero_iff.mpr w.2]⟩,
    ((continuous_subtype_val.norm.inv₀ fun w => norm_ne_zero_iff.mpr w.2).smul
      continuous_subtype_val).subtype_mk _⟩

theorem lineOf_apply {n : ℕ} (w : {w : Vec n // w ≠ 0}) :
    lineOf n w = projection n ⟨‖(w : Vec n)‖⁻¹ • (w : Vec n), by
      simp [norm_smul, norm_ne_zero_iff.mpr w.2]⟩ := rfl

theorem lineOf_sphere {n : ℕ} (u : Sphere n) (hu : (u : Vec n) ≠ 0) :
    lineOf n ⟨u, hu⟩ = projection n u := by
  rw [lineOf_apply]
  congr 1
  ext1
  simp [norm_eq_of_mem_sphere u]

theorem lineOf_smul {n : ℕ} (w : Vec n) (hw : w ≠ 0) {c : ℝ} (hc : c ≠ 0) :
    lineOf n ⟨c • w, smul_ne_zero hc hw⟩ = lineOf n ⟨w, hw⟩ := by
  rw [lineOf_apply, lineOf_apply, projection_eq_iff]
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  rcases lt_or_gt_of_ne hc with h | h
  · right
    ext1
    simp only [norm_smul, Real.norm_eq_abs, abs_of_neg h, smul_smul, coe_neg_sphere]
    rw [← neg_smul]
    congr 1
    field_simp
  · left
    ext1
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos h, smul_smul]
    congr 1
    field_simp

/-! ### Moving the second line into the orthogonal complement of the first -/

/-- The preimage of the distinct pairs in `Sⁿ × Sⁿ`. -/
abbrev DistinctPre (n : ℕ) := ↥(proj₂ n ⁻¹' Distinct n)

theorem sq_inner_lt_one {n : ℕ} (a : DistinctPre n) :
    ⟪(a.1.1 : Vec n), (a.1.2 : Vec n)⟫ ^ 2 < 1 := by
  have h : cosSq n (proj₂ n a.1) < 1 := a.2
  rwa [cosSq_proj₂] at h

theorem sub_ne_zero_of_distinct {n : ℕ} (a : DistinctPre n) (s : unitInterval) :
    (a.1.2 : Vec n) - (s * ⟪(a.1.1 : Vec n), (a.1.2 : Vec n)⟫) • (a.1.1 : Vec n) ≠ 0 := by
  intro h
  have hv : (a.1.2 : Vec n) = (s * ⟪(a.1.1 : Vec n), (a.1.2 : Vec n)⟫) • (a.1.1 : Vec n) :=
    sub_eq_zero.mp h
  have hn := congrArg norm hv
  rw [norm_eq_of_mem_sphere a.1.2, norm_smul, norm_eq_of_mem_sphere a.1.1, mul_one,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg s.2.1] at hn
  have h1 := sq_inner_lt_one a
  have hs : (s : ℝ) ≤ 1 := s.2.2
  have hc : |⟪(a.1.1 : Vec n), (a.1.2 : Vec n)⟫| < 1 := by
    rw [← sq_lt_one_iff_abs_lt_one]; exact h1
  nlinarith [abs_nonneg ⟪(a.1.1 : Vec n), (a.1.2 : Vec n)⟫, s.2.1]

/-- The straight-line motion of the second vector towards the orthogonal complement of the first,
on representatives. -/
def moveRep (n : ℕ) : C(unitInterval × DistinctPre n, RP n × RP n) where
  toFun p := (projection n p.2.1.1, lineOf n ⟨_, sub_ne_zero_of_distinct p.2 p.1⟩)
  continuous_toFun := by
    refine ((projection n).continuous.comp (continuous_fst.comp
      (continuous_subtype_val.comp continuous_snd))).prodMk
      ((lineOf n).continuous.comp (Continuous.subtype_mk ?_ _))
    have h1 : Continuous fun p : unitInterval × DistinctPre n => (p.2.1.1 : Vec n) :=
      continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
    have h2 : Continuous fun p : unitInterval × DistinctPre n => (p.2.1.2 : Vec n) :=
      continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
    exact h2.sub (((continuous_subtype_val.comp continuous_fst).mul (h1.inner h2)).smul h1)

/-- The quotient map `I × DistinctPre → I × Distinct`. -/
def quotDistinct (n : ℕ) : C(unitInterval × DistinctPre n, unitInterval × Distinct n) :=
  (ContinuousMap.id _).prodMap ((proj₂ n).restrictPreimage (Distinct n))

theorem isOpenQuotientMap_quotDistinct (n : ℕ) : IsOpenQuotientMap (quotDistinct n) :=
  IsOpenQuotientMap.id.prodMap ((isOpenQuotientMap_proj₂ n).restrictPreimage _)

theorem moveRep_factors (n : ℕ) : Function.FactorsThrough (moveRep n) (quotDistinct n) := by
  rintro ⟨s, a⟩ ⟨s', b⟩ h
  simp only [quotDistinct, ContinuousMap.prodMap_apply, ContinuousMap.id_apply, Prod.map,
    Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  have h' : proj₂ n a.1 = proj₂ n b.1 := congrArg Subtype.val h
  obtain ⟨h1 | h1, h2 | h2⟩ := (proj₂_eq_iff a.1 b.1).mp h'
  all_goals
    simp only [moveRep, ContinuousMap.coe_mk, Prod.mk.injEq]
    refine ⟨by simp [h1], ?_⟩
  · congr 2; rw [h1, h2]
  · have e : (a.1.2 : Vec n) - (s * ⟪(a.1.1 : Vec n), (a.1.2 : Vec n)⟫) • (a.1.1 : Vec n) =
        (-1 : ℝ) •
          ((b.1.2 : Vec n) - (s * ⟪(b.1.1 : Vec n), (b.1.2 : Vec n)⟫) • (b.1.1 : Vec n)) := by
      rw [h1, h2]; simp [inner_neg_right, smul_sub]
    simp only [e]
    exact lineOf_smul _ (sub_ne_zero_of_distinct b s) (by norm_num)
  · have e : (a.1.2 : Vec n) - (s * ⟪(a.1.1 : Vec n), (a.1.2 : Vec n)⟫) • (a.1.1 : Vec n) =
        (b.1.2 : Vec n) - (s * ⟪(b.1.1 : Vec n), (b.1.2 : Vec n)⟫) • (b.1.1 : Vec n) := by
      rw [h1, h2]; simp [inner_neg_left]
    simp only [e]
  · have e : (a.1.2 : Vec n) - (s * ⟪(a.1.1 : Vec n), (a.1.2 : Vec n)⟫) • (a.1.1 : Vec n) =
        (-1 : ℝ) •
          ((b.1.2 : Vec n) - (s * ⟪(b.1.1 : Vec n), (b.1.2 : Vec n)⟫) • (b.1.1 : Vec n)) := by
      rw [h1, h2]; simp [inner_neg_left, inner_neg_right, smul_sub]
    simp only [e]
    exact lineOf_smul _ (sub_ne_zero_of_distinct b s) (by norm_num)

/-- The motion on the pairs of distinct lines. -/
def move (n : ℕ) : C(unitInterval × Distinct n, RP n × RP n) :=
  (isOpenQuotientMap_quotDistinct n).isQuotientMap.lift (moveRep n) (moveRep_factors n)

theorem move_quot {n : ℕ} (p : unitInterval × DistinctPre n) :
    move n (quotDistinct n p) = moveRep n p :=
  DFunLike.congr_fun ((isOpenQuotientMap_quotDistinct n).isQuotientMap.lift_comp (moveRep n)
    (moveRep_factors n)) p

theorem move_mem_fl {n : ℕ} (z : Distinct n) : move n (1, z) ∈ Fl n := by
  obtain ⟨⟨s, a⟩, hp⟩ := (isOpenQuotientMap_quotDistinct n).surjective (1, z)
  simp only [quotDistinct, ContinuousMap.prodMap_apply, ContinuousMap.id_apply, Prod.map,
    Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  change move n (quotDistinct n (1, a)) ∈ Fl n
  rw [move_quot]
  change cosSq n (proj₂ n (a.1.1, _)) = 0
  rw [cosSq_proj₂]
  simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, one_mul, inner_smul_right, inner_sub_right,
    inner_self_sphere, mul_one, sub_self, mul_zero]
  norm_num

/-- The retraction of the distinct pairs onto the orthogonal pairs. -/
def retract (n : ℕ) : C(Distinct n, Fl n) :=
  ⟨fun z => ⟨move n (1, z), move_mem_fl z⟩,
    ((move n).continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩

/-- On the distinct pairs, the inclusion is homotopic to the retraction onto `Fl n`. -/
theorem homotopic_retract (n : ℕ) :
    (ContinuousMap.subtypeVal (Distinct n)).Homotopic
      ((ContinuousMap.subtypeVal (Fl n)).comp (retract n)) := by
  refine ⟨⟨move n, fun z => ?_, fun z => rfl⟩⟩
  obtain ⟨⟨s, a⟩, hp⟩ := (isOpenQuotientMap_quotDistinct n).surjective (0, z)
  simp only [quotDistinct, ContinuousMap.prodMap_apply, ContinuousMap.id_apply, Prod.map,
    Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  change move n (quotDistinct n (0, a)) = proj₂ n a.1
  rw [move_quot]
  simp only [moveRep, ContinuousMap.coe_mk, Set.Icc.coe_zero, zero_mul, zero_smul, sub_zero]
  rw [lineOf_sphere]
  rfl

/-- A class vanishing on `Fl n` vanishes on the distinct pairs. -/
theorem pull_distinct_eq_zero {n d : ℕ} (c : H (RP n × RP n) d)
    (hc : pull (ContinuousMap.subtypeVal (Fl n)) R d c = 0) :
    pull (ContinuousMap.subtypeVal (Distinct n)) R d c = 0 := by
  rw [Postnikov.pull_homotopic (homotopic_retract n), Postnikov.pull_comp, hc, map_zero]

/-! ### `x₁ + x₂` on the non-orthogonal pairs -/

/-- `x₁ + x₂` restricts to zero where the lines are not orthogonal: `⟨u₁, u₂⟩` changes sign
under each antipodal map, so its sign labels the sheets of the cover of `x₁ + x₂`. -/
theorem pull_xClass_eq_zero (n : ℕ) :
    pull (ContinuousMap.subtypeVal (NonOrth n)) R 1 (xClass n) = 0 := by
  let hp : ∀ _ : Fin 2, IsQuotientCoveringMap (projection n) ℤˣ :=
    fun _ => isQuotientCoveringMap_projection n
  let ψ : C(RP n × RP n, Fin 2 → RP n) :=
    ⟨fun z => ![z.1, z.2], continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop⟩
  have hψ : pull ψ R 1 (charClass (E := fun _ => Sphere n) (B := fun _ => RP n) hp
      Finset.univ) = xClass n := by
    rw [charClass, map_sum, Fin.sum_univ_two]
    simp only [← Postnikov.pull_comp]
    rfl
  let V : Set (Fin 2 → RP n) := {b | cosSq n (b 0, b 1) ≠ 0}
  have hV := res_charClass_eq_zero (E := fun _ => Sphere n) (B := fun _ => RP n) hp Finset.univ
    (fun x => ⟪(x 0 : Vec n), (x 1 : Vec n)⟫) (by fun_prop) (fun x i => by
      fin_cases i <;>
        simp [Function.update, TauCeti.Sphere.neg_one_smul, inner_neg_left, inner_neg_right])
    V (fun x hx h0 => by
      have : cosSq n (proj₂ n (x 0, x 1)) ≠ 0 := hx
      rw [cosSq_proj₂] at this
      exact this (by simp [h0]))
  let ψ' : C(NonOrth n, V) := ⟨fun z => ⟨ψ z.1, z.2⟩, by fun_prop⟩
  have hcomp : ψ.comp (ContinuousMap.subtypeVal (NonOrth n)) =
      (ContinuousMap.subtypeVal V).comp ψ' := rfl
  rw [← hψ, ← Postnikov.pull_comp, hcomp, Postnikov.pull_comp]
  change pull ψ' R 1 (res V _) = 0
  rw [hV, map_zero]

/-! ### The cut lemma -/

/-- `x₁ + x₂` restricted to the orthogonal pairs. -/
def flClass (n : ℕ) : H (Fl n) 1 := pull (ContinuousMap.subtypeVal (Fl n)) R 1 (xClass n)

/-- **The cut lemma.** For `n = 2ᵏ`, `(x₁ + x₂)^{2n−2}` survives on the orthogonal pairs of lines
in `ℝⁿ⁺¹`. -/
theorem power_ne_zero_fl (k : ℕ) : mono (flClass (2 ^ k)) (2 * 2 ^ k - 2) ≠ 0 := by
  intro h0
  apply mono_xClass_ne_zero k
  have hc : pull (ContinuousMap.subtypeVal (Fl (2 ^ k))) R _
      (mono (xClass (2 ^ k)) (2 * 2 ^ k - 2)) = 0 := by
    rw [pull_mono]; exact h0
  have hW := pull_distinct_eq_zero _ hc
  have he : 2 * 2 ^ k - 1 = 2 * 2 ^ k - 2 + 1 := by
    have := Nat.one_le_two_pow (n := k); omega
  rw [he, Height.mono_succ]
  exact cup_eq_zero_of_cover _ (isOpen_nonOrth _) (isOpen_distinct _) (nonOrth_union_distinct _)
    _ _ (pull_xClass_eq_zero _) hW

end TopComb.ProjectiveConf
