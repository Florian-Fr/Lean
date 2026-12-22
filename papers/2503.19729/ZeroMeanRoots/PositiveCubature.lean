module

public import ZeroMeanRoots.SignChange
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Finsupp.Multiset

/-!
# Positive cubature on compact sets

The zero-mean subspace in Proposition 2.12 of arXiv:2503.19729 has codimension one when
the constant one has positive integral. Applying Carathéodory's theorem in that subspace gives
a common positive formula with at most as many nodes as the dimension of the test space.

For polynomials of total degree at most `m` in `d` variables, the count of monomials gives
the bound `(d + m).choose m`. Restricting the test space to the compact carrier first
allows for polynomial relations on the carrier.

## References

* V. Tchakaloff, *Formules de cubatures mécaniques à coefficients non négatifs* (1957).
* C. Bayer and J. Teichmann, *The proof of Tchakaloff's theorem*, arXiv:math/0502473.
-/

@[expose] public section

noncomputable section

namespace ZeroMeanRoots

open Set MeasureTheory Module

variable {X : Type*} [TopologicalSpace X] {A : Set X}

/-- A functional positive on functions strictly positive throughout a compact set is a
positive combination of at most `dim W` evaluations there, provided `1 ∈ W`. -/
theorem positive_formula_of_strictly_positive (W : Submodule ℝ (X → ℝ))
    [FiniteDimensional ℝ W] (hcont : ∀ f ∈ W, Continuous f) (hone : (1 : X → ℝ) ∈ W)
    (I : W →ₗ[ℝ] ℝ) (hA : IsCompact A)
    (hpos : ∀ f : W, (∀ x ∈ A, 0 < f.val x) → 0 < I f) :
    ∃ (s : Finset X) (w : X → ℝ), ↑s ⊆ A ∧ s.card ≤ finrank ℝ W ∧ (∀ x ∈ s, 0 < w x) ∧
      ∀ f : W, I f = ∑ x ∈ s, w x * f.val x := by
  classical
  let u : W := ⟨1, hone⟩
  have hu : 0 < I u := hpos u fun _ _ ↦ one_pos
  have hsurj : LinearMap.range I = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro c
    exact ⟨(c / I u) • u, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hu.ne']⟩
  have hdim := LinearMap.finrank_range_add_finrank_ker I
  rw [hsurj, finrank_top, finrank_self, add_comm] at hdim
  let K := LinearMap.ker I
  have : Module.Free ℝ K := Module.Free.of_divisionRing ℝ K
  let b := Module.finBasis ℝ K
  let n := finrank ℝ K
  let bf : Fin n → X → ℝ := fun i ↦ (b i).val.val
  let γ := coordMap bf
  have hγ : Continuous γ :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ hcont _ (b i).val.property)
  have hnonpos (f : K) : ∃ x ∈ A, f.val.val x ≤ 0 := by
    by_contra! h
    exact (hpos f.val h).ne' (LinearMap.mem_ker.mp f.property)
  have hsign (a : V n) : ChangesSign (fun x ↦ inner ℝ a (γ x)) A := by
    let f : K := ∑ i, a i • b i
    have hfx (x : X) : f.val.val x = inner ℝ a (γ x) := by
      simp [f, γ, inner_coordMap, Finset.sum_apply, bf]
    obtain ⟨x, hx, hx0⟩ := hnonpos (-f)
    obtain ⟨y, hy, hy0⟩ := hnonpos f
    refine ⟨x, hx, y, hy, ?_, by simpa only [hfx] using hy0⟩
    change 0 ≤ inner ℝ a (γ x)
    rw [← hfx]
    exact neg_nonpos.mp (show -f.val.val x ≤ 0 from hx0)
  obtain ⟨s, w, hs, hsCard, hw, hw1, hwγ⟩ :=
    exists_finset_of_zero_mem_convexHull γ ((zero_mem_convexHull_iff_of_isCompact hγ hA).2 hsign)
  have hzero (f : K) : ∑ x ∈ s, w x * f.val.val x = 0 := by
    let a : V n := WithLp.toLp 2 fun i ↦ b.repr f i
    have hfx (x : X) : f.val.val x = inner ℝ a (γ x) := by
      have h := congrArg (fun g : K ↦ g.val.val x) (b.sum_repr f)
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at h
      rw [inner_coordMap]
      exact h.symm
    have h := congrArg (inner ℝ a) hwγ
    rw [inner_zero_right, inner_sum] at h
    rw [← h]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [hfx, inner_smul_right]
  refine ⟨s, fun x ↦ I u * w x, hs, hsCard.trans_eq hdim,
    fun x hx ↦ mul_pos hu (hw x hx), fun f ↦ ?_⟩
  let c := I f / I u
  have hc : c * I u = I f := div_mul_cancel₀ _ hu.ne'
  have hmem : f - c • u ∈ K := by
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, hc, sub_self]
  have h : ∑ x ∈ s, w x * (f.val x - c) = 0 := by
    simpa [u] using hzero ⟨_, hmem⟩
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul, sub_eq_zero] at h
  simp_rw [mul_assoc, ← Finset.mul_sum, h]
  exact hc.symm.trans (mul_comm _ _)

/-- Compress a nonnegative formula to a positive one supported on at most `dim W` of the
original nodes. All members of the test space use the same weights. -/
theorem compress_positive_formula (W : Submodule ℝ (X → ℝ)) [FiniteDimensional ℝ W]
    (hcont : ∀ f ∈ W, Continuous f) (hone : (1 : X → ℝ) ∈ W)
    (s : Finset X) (w : X → ℝ) (hw : ∀ x ∈ s, 0 ≤ w x) :
    ∃ (t : Finset X) (v : X → ℝ), t ⊆ s ∧ t.card ≤ finrank ℝ W ∧ (∀ x ∈ t, 0 < v x) ∧
      ∀ f ∈ W, ∑ x ∈ s, w x * f x = ∑ x ∈ t, v x * f x := by
  classical
  by_cases hex : ∃ x ∈ s, 0 < w x
  · let I : W →ₗ[ℝ] ℝ :=
      { toFun := fun f ↦ ∑ x ∈ s, w x * f.val x
        map_add' := by intros; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := by
          intro c f
          simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _ }
    have hp (f : W) (hf : ∀ x ∈ (s : Set X), 0 < f.val x) : 0 < I f := by
      obtain ⟨x, hx, hwx⟩ := hex
      apply Finset.sum_pos' (fun y hy ↦ mul_nonneg (hw y hy) (hf y hy).le)
      exact ⟨x, hx, mul_pos hwx (hf x hx)⟩
    obtain ⟨t, v, ht, hcard, hv, he⟩ :=
      positive_formula_of_strictly_positive W hcont hone I s.finite_toSet.isCompact hp
    exact ⟨t, v, ht, hcard, hv, fun f hf ↦ he ⟨f, hf⟩⟩
  · push Not at hex
    refine ⟨∅, 0, by simp, by simp, by simp, fun f _ ↦ ?_⟩
    rw [Finset.sum_empty]
    exact Finset.sum_eq_zero fun x hx ↦ by rw [(hex x hx).antisymm (hw x hx), zero_mul]

section Measure

variable [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- A finite measure carried by a compact set admits positive cubature there on any
finite-dimensional space of continuous functions containing the constants. The empty
formula represents the zero measure. -/
theorem positive_formula_on_compact (μ : Measure X) [IsFiniteMeasure μ]
    (hA : IsCompact A) (hμ : ∀ᵐ x ∂μ, x ∈ A) (W : Submodule ℝ (X → ℝ))
    [FiniteDimensional ℝ W] (hcont : ∀ f ∈ W, Continuous f) (hone : (1 : X → ℝ) ∈ W) :
    ∃ (s : Finset X) (w : X → ℝ), ↑s ⊆ A ∧ s.card ≤ finrank ℝ W ∧ (∀ x ∈ s, 0 < w x) ∧
      ∀ f ∈ W, ∫ x, f x ∂μ = ∑ x ∈ s, w x * f x := by
  by_cases hzero : μ = 0
  · exact ⟨∅, 0, by simp, by simp, by simp, by simp [hzero]⟩
  have : NeZero μ := ⟨hzero⟩
  have hint (f : W) : Integrable f.val μ := by
    have h : IntegrableOn f.val A μ :=
      ContinuousOn.integrableOn_compact hA (hcont _ f.property).continuousOn
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hμ] at h
  let I : W →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ ∫ x, f.val x ∂μ
      map_add' := fun f g ↦ integral_add (hint f) (hint g)
      map_smul' := fun c f ↦ integral_smul c f.val }
  have hp (f : W) (hf : ∀ x ∈ A, 0 < f.val x) : 0 < I f := by
    obtain ⟨a, ha, hmin⟩ := hA.exists_isMinOn hμ.exists (hcont _ f.property).continuousOn
    have hle : ∫ _ : X, f.val a ∂μ ≤ I f :=
      integral_mono_ae (integrable_const _) (hint f) (hμ.mono fun _ hx ↦ hmin hx)
    rw [integral_const, smul_eq_mul] at hle
    exact (mul_pos measureReal_univ_pos (hf a ha)).trans_le hle
  obtain ⟨s, w, hs, hcard, hw, he⟩ :=
    positive_formula_of_strictly_positive W hcont hone I hA hp
  exact ⟨s, w, hs, hcard, hw, fun f hf ↦ he ⟨f, hf⟩⟩

end Measure

section Polynomials

open MvPolynomial

/-- A spare coordinate turns monomials of total degree at most `m` into multisets of
size exactly `m` on one more variable. -/
private def slackEquiv (d m : ℕ) :
    {p : Fin d →₀ ℕ // (p.sum fun _ k ↦ k) ≤ m} ≃
      {q : Option (Fin d) →₀ ℕ // (q.sum fun _ ↦ id) = m} where
  toFun p := by
    let f : Option (Fin d) → ℕ := fun
      | none => m - ∑ i, p.val i
      | some i => p.val i
    refine ⟨Finsupp.equivFunOnFinite.symm f, ?_⟩
    have h := p.property
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h ⊢
    rw [Fintype.sum_option]
    simpa [f] using Nat.sub_add_cancel h
  invFun q := by
    refine ⟨Finsupp.equivFunOnFinite.symm (fun i ↦ q.val (some i)), ?_⟩
    have h := q.property
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h ⊢
    rw [Fintype.sum_option] at h
    simp only [id_eq] at h
    simp
    omega
  left_inv p := by ext i; simp
  right_inv q := by
    have h := q.property
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fintype.sum_option] at h
    simp only [id_eq] at h
    ext i
    cases i with
    | some j => simp
    | none => simp; omega

/-- Dimension of the space of real polynomials in `d` variables of total degree at most `m`. -/
theorem finrank_restrictTotalDegree (d m : ℕ) :
    finrank ℝ (restrictTotalDegree (Fin d) ℝ m) = (d + m).choose m := by
  rw [restrictTotalDegree, finrank_eq_nat_card_basis (basisRestrictSupport ℝ _)]
  refine (Nat.card_congr ((slackEquiv d m).trans (Sym.equivNatSum _ m).symm)).trans ?_
  rw [Nat.card_eq_fintype_card, Sym.card_sym_eq_choose, Fintype.card_option, Fintype.card_fin]
  congr 1
  omega

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Evaluation of polynomials of degree at most `m` on the carrier `A`. -/
def polynomialRestriction (A : Set E) (m : ℕ) :
    restrictTotalDegree (Fin d) ℝ m →ₗ[ℝ] (A → ℝ) :=
  LinearMap.pi fun x : A ↦
    (aeval (R := ℝ) x.val.ofLp).toLinearMap.domRestrict (restrictTotalDegree (Fin d) ℝ m)

private theorem polynomialRestriction_apply (A : Set E) (m : ℕ)
    (p : restrictTotalDegree (Fin d) ℝ m) (x : A) :
    polynomialRestriction A m p x = eval x.val.ofLp p.val := by
  change aeval x.val.ofLp p.val = _
  rw [aeval_eq_eval]

/-- **Tchakaloff's theorem for compact carriers.** A finite measure carried by `A`
has a positive cubature formula for all polynomials of degree at most `m`, with nodes
in `A`. The node count is at most the dimension of the restricted polynomial space,
and hence at most `(d + m).choose m`. The weights sum to the total mass. -/
theorem polynomial_cubature (μ : Measure E) [IsFiniteMeasure μ] {A : Set E}
    (hA : IsCompact A) (hμ : ∀ᵐ x ∂μ, x ∈ A) (m : ℕ) :
    ∃ (s : Finset E) (w : E → ℝ), ↑s ⊆ A ∧
      s.card ≤ finrank ℝ (LinearMap.range (polynomialRestriction A m)) ∧
      s.card ≤ (d + m).choose m ∧ (∀ x ∈ s, 0 < w x) ∧ (∑ x ∈ s, w x) = μ.real univ ∧
      ∀ p : MvPolynomial (Fin d) ℝ, p.totalDegree ≤ m →
        ∫ x, eval x.ofLp p ∂μ = ∑ x ∈ s, w x * eval x.ofLp p := by
  classical
  have : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let W := LinearMap.range (polynomialRestriction A m)
  have hcont : ∀ f ∈ W, Continuous f := by
    rintro _ ⟨p, rfl⟩
    simp_rw [show polynomialRestriction A m p = fun x ↦ eval x.val.ofLp p.val from
      funext (polynomialRestriction_apply _ _ _)]
    exact p.val.continuous_eval.comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
  have hone : (1 : A → ℝ) ∈ W := by
    refine ⟨⟨1, (mem_restrictTotalDegree _ _ _).mpr (by simp)⟩, ?_⟩
    ext x
    rw [polynomialRestriction_apply]
    exact map_one _
  let ν := μ.comap (Subtype.val : A → E)
  obtain ⟨t, v, -, hcard, hv, he⟩ :=
    positive_formula_on_compact ν isCompact_univ (by simp) W hcont hone
  let s := t.image (Subtype.val : A → E)
  let w := Function.extend (Subtype.val : A → E) v 0
  have hw (x : A) : w x.val = v x := Subtype.val_injective.extend_apply _ _ _
  have hs : s.card ≤ finrank ℝ W := Finset.card_image_le.trans hcard
  have hbound := (hs.trans (polynomialRestriction A m).finrank_range_le).trans_eq
    (finrank_restrictTotalDegree d m)
  have hexact (p : MvPolynomial (Fin d) ℝ) (hp : p.totalDegree ≤ m) :
      ∫ x, eval x.ofLp p ∂μ = ∑ x ∈ s, w x * eval x.ofLp p := by
    let q : restrictTotalDegree (Fin d) ℝ m := ⟨p, (mem_restrictTotalDegree _ _ _).mpr hp⟩
    have h := he (polynomialRestriction A m q) ⟨q, rfl⟩
    have ht := integral_subtype_comap (μ := μ) hA.measurableSet (fun x : E ↦ eval x.ofLp p)
    rw [Measure.restrict_eq_self_of_ae_mem hμ] at ht
    rw [← ht, Finset.sum_image Subtype.val_injective.injOn]
    simp only [polynomialRestriction_apply] at h
    simp only [hw]
    exact h
  refine ⟨s, w, ?_, hs, hbound, ?_, ?_, hexact⟩
  · intro x hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
    exact a.property
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    rw [hw]
    exact hv a ha
  · simpa [integral_const] using (hexact 1 (by simp)).symm

/-- If a nonzero polynomial of degree at most `m` vanishes on the carrier, the binomial
node bound decreases strictly. For `m ≥ 1` this applies in particular to a carrier
contained in an affine hyperplane. -/
theorem polynomial_cubature_of_relation (μ : Measure E) [IsFiniteMeasure μ] {A : Set E}
    (hA : IsCompact A) (hμ : ∀ᵐ x ∂μ, x ∈ A) (m : ℕ)
    (q : MvPolynomial (Fin d) ℝ) (hq : q ≠ 0) (hdeg : q.totalDegree ≤ m)
    (hvan : ∀ x ∈ A, eval x.ofLp q = 0) :
    ∃ (s : Finset E) (w : E → ℝ), ↑s ⊆ A ∧
      s.card < (d + m).choose m ∧ (∀ x ∈ s, 0 < w x) ∧ (∑ x ∈ s, w x) = μ.real univ ∧
      ∀ p : MvPolynomial (Fin d) ℝ, p.totalDegree ≤ m →
        ∫ x, eval x.ofLp p ∂μ = ∑ x ∈ s, w x * eval x.ofLp p := by
  let r : restrictTotalDegree (Fin d) ℝ m := ⟨q, (mem_restrictTotalDegree _ _ _).mpr hdeg⟩
  have hr : r ∈ LinearMap.ker (polynomialRestriction A m) := by
    rw [LinearMap.mem_ker]
    ext x
    rw [polynomialRestriction_apply]
    exact hvan _ x.property
  have hpos : 0 < finrank ℝ (LinearMap.ker (polynomialRestriction A m)) := by
    apply (Module.finrank_pos_iff (R := ℝ) (M := ↥(LinearMap.ker (polynomialRestriction A m)))).mpr
    refine ⟨⟨⟨r, hr⟩, 0, ?_⟩⟩
    intro h
    exact hq (congrArg (fun p ↦ p.val.val) h)
  obtain ⟨s, w, hs, hcard, -, hw, hm, he⟩ := polynomial_cubature μ hA hμ m
  refine ⟨s, w, hs, ?_, hw, hm, he⟩
  have hdim := LinearMap.finrank_range_add_finrank_ker (polynomialRestriction A m)
  rw [finrank_restrictTotalDegree] at hdim
  omega

/-- A compactly supported finite measure has positive cubature with all nodes in its support. -/
theorem polynomial_cubature_on_support (μ : Measure E) [IsFiniteMeasure μ]
    (hc : IsCompact μ.support) (m : ℕ) :
    ∃ (s : Finset E) (w : E → ℝ), ↑s ⊆ μ.support ∧
      s.card ≤ (d + m).choose m ∧ (∀ x ∈ s, 0 < w x) ∧ (∑ x ∈ s, w x) = μ.real univ ∧
      ∀ p : MvPolynomial (Fin d) ℝ, p.totalDegree ≤ m →
        ∫ x, eval x.ofLp p ∂μ = ∑ x ∈ s, w x * eval x.ofLp p := by
  obtain ⟨s, w, hs, -, hcard, hw, hm, he⟩ :=
    polynomial_cubature μ hc Measure.support_mem_ae m
  exact ⟨s, w, hs, hcard, hw, hm, he⟩

end Polynomials

end ZeroMeanRoots
