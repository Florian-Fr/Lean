module

public import TopComb.SimonProductTverberg.OddDimensions
public import TopComb.SimonProductTverberg.SmallPolytopes

@[expose] public section

/-! # Odd-prime skeleton constraints -/

noncomputable section

open Finset MvPolynomial TopComb.Volovikov TopComb.Products TopComb.Examples

namespace TopComb.SimonProductTverberg

variable {p k d : ℕ} [Fact p.Prime]

local notation "Fp" => ZMod p
local notation "Gₚ" => PrimeGroup p k
local notation "Hₚ" => PrimeGroup p 1
local notation "q" => ((p-1)/2)

private def liftRankOne (i : Fin k) (a : Fin 1 → Fp) : Fin k → Fp :=
  Pi.single i (a 0)

private theorem character_liftRankOne (i : Fin k) (a : Fin 1 → Fp) (g : Gₚ) :
    primeCharacter (liftRankOne i a) g = primeCharacter a (fun _ => g i) := by
  apply Multiplicative.toAdd.injective
  rw [primeCharacter_apply, primeCharacter_apply, Fin.sum_univ_one, sum_eq_single i]
  · simp [liftRankOne]
  · intro j _ hj; simp [liftRankOne, Pi.single_eq_of_ne hj]
  · simp

private theorem rankOne_factor (i : Fin k) :
    ∃ c : Fp, c ≠ 0 ∧
      (∏ a : OddReps p 1, ∑ j, C (liftRankOne i a.val j) * (MvPolynomial.X j : MvPolynomial (Fin k) Fp))
        = C c * MvPolynomial.X i ^ q := by
  classical
  let c : Fp := ∏ a : OddReps p 1, a.val 0
  have hc : c ≠ 0 := prod_ne_zero_iff.2 fun a _ => by
    intro ha
    exact a.property.ne_zero (funext fun j => by rw [Subsingleton.elim j 0]; exact ha)
  refine ⟨c,hc,?_⟩
  have hl (a : OddReps p 1) : (∑ j, C (liftRankOne i a.val j) * (MvPolynomial.X j : MvPolynomial (Fin k) Fp)) =
      C (a.val 0) * MvPolynomial.X i := by
    rw [sum_eq_single i]
    · simp [liftRankOne]
    · intro j _ hj; simp [liftRankOne, Pi.single_eq_of_ne hj]
    · simp
  simp_rw [hl, prod_mul_distrib, ← map_prod, prod_const, card_univ]
  congr 2
  -- Rank one has one pivot and exactly q choices for its value.
  have e : OddReps p 1 ≃ {a : OddReps p 1 // oddPivot a = (0 : Fin 1)} :=
    { toFun := fun a => ⟨a, Subsingleton.elim _ _⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => Subtype.ext rfl }
  rw [Fintype.card_congr e, ← Nat.card_eq_fintype_card, card_oddPivot_fiber]
  simp

/-- Simultaneous zeros of the global centered array and one centered cyclic array per factor. -/
theorem primeGridZeros_with_constraints (hp : p ≠ 2) {m : Fin k → ℕ}
    (hc : (oddEulerPolynomial p k ^ d).coeff (Finsupp.equivFunOnFinite.symm m) ≠ 0)
    (F : (∀ i, PrimeDomain p (m i+q)) → Fin d → Gₚ → ℝ)
    (Q : (∀ i, PrimeDomain p (m i+q)) → Fin k → Hₚ → ℝ)
    (hF : Continuous F) (hQ : Continuous Q)
    (hFsum : ∀ x l, ∑ b, F x l b = 0) (hQsum : ∀ x i, ∑ b, Q x i b = 0)
    (hFeq : ∀ g x l b, F (g • x) l b = F x l (g⁻¹*b))
    (hQeq : ∀ (g : Gₚ) x i b, Q (g • x) i b = Q x i ((fun _ => (g i)⁻¹) * b)) :
    ∃ x, F x = 0 ∧ Q x = 0 := by
  classical
  let J := (Fin d × OddReps p k) ⊕ (Fin k × OddReps p 1)
  let E := (Fintype.equivFin J).symm
  let N := Fintype.card J
  let a' (j : J) : Fin k → Fp := Sum.elim (fun t => t.2.val) (fun t => liftRankOne t.1 t.2.val) j
  let a (j : Fin N) := a' (E j)
  let φ' (j : J) (x : ∀ i, PrimeDomain p (m i+q)) : ℂ :=
    Sum.elim (fun t : Fin d × OddReps p k => primeFourier (F x t.1) (primeCharacter t.2.val))
      (fun t : Fin k × OddReps p 1 => primeFourier (Q x t.1) (primeCharacter t.2.val)) j
  let φ (j : Fin N) := φ' (E j)
  choose c hcn hcf using rankOne_factor (p := p) (k := k)
  have hP : (∏ j, ∑ i, C (a j i) * MvPolynomial.X i) =
      oddEulerPolynomial p k ^ d * (C (∏ i, c i) * ∏ i : Fin k, MvPolynomial.X i ^ q) := by
    rw [Fintype.prod_equiv E _ (fun j : J => ∑ i, C (a' j i) * MvPolynomial.X i) (fun j => rfl),
      Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type]
    simp only [a', Sum.elim_inl, Sum.elim_inr, hcf, oddEulerPolynomial, prod_const, card_univ,
      Fintype.card_fin, prod_mul_distrib, ← map_prod]
  have hh : (∏ j, ∑ i, C (a j i) * MvPolynomial.X i).IsHomogeneous N := by
    simpa using IsHomogeneous.prod (univ : Finset (Fin N))
      (fun j => ∑ i, C (a j i) * MvPolynomial.X i) (fun _ => 1)
      (fun j _ => IsHomogeneous.sum _ _ _ fun i _ =>
        by simpa using (isHomogeneous_C (Fin k) (a j i)).mul (isHomogeneous_X Fp i))
  have hcoeff : (∏ j, ∑ i, C (a j i) * MvPolynomial.X i).coeff
      (Finsupp.equivFunOnFinite.symm (fun i => m i+q)) ≠ 0 := by
    rw [hP, ← mul_assoc, mul_comm (oddEulerPolynomial p k ^ d) (C (∏ i, c i)),
      TopComb.prod_X_pow_eq_monomial, mul_assoc, coeff_C_mul,
      show Finsupp.equivFunOnFinite.symm (fun i => m i+q) =
        Finsupp.equivFunOnFinite.symm m + Finsupp.equivFunOnFinite.symm (fun _ : Fin k => q) by ext i; simp,
      coeff_mul_monomial]
    simp [prod_ne_zero_iff.2 (fun i _ => hcn i),hc]
  have hdeg := hh.degree_eq_sum_deg_support (mem_support_iff.mpr hcoeff)
  change N = (Finsupp.equivFunOnFinite.symm (fun i => m i+q)).sum (fun _ n => n) at hdeg
  rw [Finsupp.sum_fintype _ _ (by simp)] at hdeg
  have hφ (j : Fin N) : Continuous (φ j) := by
    unfold φ φ'
    rcases E j with t | t
    · unfold primeFourier
      refine continuous_finsetSum _ fun b _ => ?_
      exact (Complex.continuous_ofReal.comp ((continuous_apply b).comp
        ((continuous_apply t.1).comp hF))).mul continuous_const
    · unfold primeFourier
      refine continuous_finsetSum _ fun b _ => ?_
      exact (Complex.continuous_ofReal.comp ((continuous_apply b).comp
        ((continuous_apply t.1).comp hQ))).mul continuous_const
  have hφeq (j : Fin N) (g : Gₚ) x : φ j (g • x) =
      ζ p ^ (Multiplicative.toAdd (primeCharacter (a j) g)).val * φ j x := by
    unfold φ φ' a a'
    rcases E j with t | t
    · simp only [Sum.elim_inl]
      rw [show F (g • x) t.1 = fun b => F x t.1 (g⁻¹*b) from funext (hFeq g x t.1)]
      exact primeFourier_translate _ _ _
    · simp only [Sum.elim_inr, character_liftRankOne]
      rw [show Q (g • x) t.1 = fun b => Q x t.1 ((fun _ => g t.1)⁻¹*b) from funext (hQeq g x t.1)]
      exact primeFourier_translate _ _ _
  obtain ⟨x,hx⟩ := prime_character_zero (fun i => m i+q) hp a (by simpa using hdeg) hcoeff φ hφ hφeq
  refine ⟨x, funext fun l => eq_zero_of_primeFourier hp (hFsum x l) fun c => ?_,
    funext fun i => eq_zero_of_primeFourier hp (hQsum x i) fun c => ?_⟩
  · simpa [φ,φ'] using hx (E.symm (Sum.inl (l,c)))
  · simpa [φ,φ'] using hx (E.symm (Sum.inr (i,c)))


/-- Odd-prime Theorem 1.9 for singleton blocks, for any tuple certified by the
polynomial coefficient criterion. The enlarged factor dimensions are
2(mᵢ+(p−1)/2)+p−1, and each support has size at most floor((2mᵢ+p−1)/p)+1. -/
theorem exists_small_points_odd (hp : p ≠ 2) {m n : Fin k → ℕ}
    (hc : (oddEulerPolynomial p k ^ d).coeff (Finsupp.equivFunOnFinite.symm m) ≠ 0)
    (hn : ∀ i, n i+1 = 2*(m i+q)+p)
    (f : Ambient n → Fin d → ℝ) (hf : ContinuousOn f (simplexProduct n)) :
    HasSmallPoints (A := fun _ => PrimeCyclic p) (fun i => 2*(m i+q)/p) f := by
  classical
  let D := (∀ i : Fin k, PrimeDomain p (m i+q))
  have hn' (i : Fin k) : n i+1 = (∑ _ : Fin 1, 2*(m i+q))+p^1 := by simpa using hn i
  choose T hT using fun i => exists_prime_block_configuration (p := p)
    (fun _ : Fin 1 => m i+q) (hn' i)
  let P (x : D) (i : Fin k) (a : Hₚ) := (T i (fun _ => x i)).1 a
  have hmem (x : D) (i : Fin k) (a : Hₚ) : P x i a ∈ Simplex (n i) :=
    (T i (fun _ => x i)).2.1 _
  have hdisj (x : D) (i : Fin k) (a b : Hₚ) (hab : a ≠ b) :
      Disjoint (supp (P x i a)) (supp (P x i b)) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    exact ((T i (fun _ => x i)).2.2 a b hab v).elim (mem_supp.1 hv) (mem_supp.1 hv')
  have hcont (i : Fin k) (a : Hₚ) : Continuous fun x : D => P x i a :=
    (continuous_apply _).comp (continuous_subtype_val.comp
      ((T i).continuous.comp (continuous_pi fun _ => continuous_apply i)))
  have heq (g : Gₚ) (x : D) (i : Fin k) (a : Hₚ) :
      P (g • x) i a = P x i ((fun _ => (g i)⁻¹)*a) := by
    unfold P
    rw [show (fun _ : Fin 1 => (g • x) i) = (fun _ : Fin 1 => g i) • (fun _ : Fin 1 => x i) from rfl,
      hT i]
    rfl
  let W (x : D) (b : Gₚ) : Ambient n := fun i => P x i (fun _ => b i)
  have hW (b : Gₚ) : Continuous fun x : D => W x b := continuous_pi fun i => hcont i _
  have hWmem (x : D) (b : Gₚ) : W x b ∈ simplexProduct n := fun i => hmem x i _
  have hWeq (g : Gₚ) (x : D) (b : Gₚ) : W (g • x) b = W x (g⁻¹*b) := by
    funext i
    exact heq g x i _
  let U (x : D) (l : Fin d) (b : Gₚ) := f (W x b) l
  let V (x : D) (i : Fin k) (a : Hₚ) := skelWeight (2*(m i+q)/p) (P x i a)
  let F (x : D) (l : Fin d) (b : Gₚ) := U x l b - (p^k : ℝ)⁻¹ * ∑ c, U x l c
  let Q (x : D) (i : Fin k) (a : Hₚ) := V x i a - (p : ℝ)⁻¹ * ∑ c, V x i c
  have hU (l : Fin d) (b : Gₚ) : Continuous fun x : D => U x l b :=
    (continuous_apply l).comp (hf.comp_continuous (hW b) (fun x => hWmem x b))
  have hV (i : Fin k) (a : Hₚ) : Continuous fun x : D => V x i a :=
    (continuous_skelWeight _).comp (hcont i a)
  have hF : Continuous F := continuous_pi fun l => continuous_pi fun b =>
    (hU l b).sub (continuous_const.mul (continuous_finsetSum _ fun c _ => hU l c))
  have hQ : Continuous Q := continuous_pi fun i => continuous_pi fun a =>
    (hV i a).sub (continuous_const.mul (continuous_finsetSum _ fun c _ => hV i c))
  have hcard (r : ℕ) : (Fintype.card (PrimeGroup p r) : ℝ) = p^r := by
    simp [PrimeGroup,PrimeCyclic]
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hFsum (x : D) (l : Fin d) : ∑ b, F x l b = 0 := by
    simp only [F,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,hcard]
    field_simp
    ring
  have hQsum (x : D) (i : Fin k) : ∑ a, Q x i a = 0 := by
    simp only [Q,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,hcard,pow_one]
    field_simp
    ring
  have hFeq (g : Gₚ) (x : D) (l : Fin d) (b : Gₚ) : F (g • x) l b = F x l (g⁻¹*b) := by
    simp only [F,U,hWeq]
    congr 2
    exact Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun _ => rfl
  have hQeq (g : Gₚ) (x : D) (i : Fin k) (a : Hₚ) :
      Q (g • x) i a = Q x i ((fun _ => (g i)⁻¹)*a) := by
    simp only [Q,V,heq]
    congr 2
    exact Fintype.sum_equiv (Equiv.mulLeft (fun _ => (g i)⁻¹)) _ _ fun _ => rfl
  obtain ⟨x,hFx,hQx⟩ := primeGridZeros_with_constraints hp hc F Q hF hQ hFsum hQsum hFeq hQeq
  have hsmall (i : Fin k) : ∃ a : Hₚ, (supp (P x i a)).card ≤ 2*(m i+q)/p+1 := by
    by_contra! h
    have hs := card_le_univ (univ.biUnion fun a : Hₚ => supp (P x i a))
    rw [card_biUnion (fun a _ b _ hab => hdisj x i a b hab), Fintype.card_fin] at hs
    have hlo : ∑ _ : Hₚ, (2*(m i+q)/p+2) ≤ ∑ a : Hₚ, (supp (P x i a)).card :=
      sum_le_sum fun a _ => by have := h a; omega
    have hcard' : Fintype.card Hₚ = p := by simp [PrimeGroup,PrimeCyclic]
    rw [sum_const,card_univ,hcard',nsmul_eq_mul] at hlo
    have hs' := hs.trans_eq (hn i)
    have hdiv := Nat.mod_add_div (2*(m i+q)) p
    have hmod := Nat.mod_lt (2*(m i+q)) (Fact.out : p.Prime).pos
    nlinarith
  have hbound (i : Fin k) (a : Hₚ) : (supp (P x i a)).card ≤ 2*(m i+q)/p+1 := by
    obtain ⟨b,hb⟩ := hsmall i
    have h0 : V x i b = 0 := skelWeight_eq_zero hb
    have ha := sub_eq_zero.mp (congrFun (congrFun hQx i) a)
    have hb' := sub_eq_zero.mp (congrFun (congrFun hQx i) b)
    have hzero : V x i a = 0 := ha.trans (hb'.symm.trans h0)
    exact card_supp_le_of_skelWeight_eq_zero (hmem x i a).1 hzero
  refine ⟨fun i a => P x i (fun _ => a), fun i a => hmem x i _, fun i a => hbound i _,
    fun i a b hab => hdisj x i _ _ (fun h => hab (congrFun h 0)),
    fun l => (p^k : ℝ)⁻¹ * ∑ c, U x l c, fun b => ?_⟩
  funext l
  exact sub_eq_zero.mp (congrFun (congrFun hFx l) b)

end TopComb.SimonProductTverberg
