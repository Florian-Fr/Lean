import RandomThresholds.QuasiPolylog

/-!
# Global sharp-base hierarchy count

The local marked-surface type bound is the remaining geometric input. Given
finite local block alphabets with counts ν^q q^K (A s)^(K h), the sparse
incidence code and the arity/excess identities imply a global hierarchy count
ν^(s-1) (constant * s^(12+2K))^H. Crucially there is no independent factor C^s
which would change the sharp Bernoulli coefficient.
-/

set_option autoImplicit false
noncomputable section
open Finset Fintype
open scoped BigOperators
namespace RandomThresholds

/-- Arity count recovered from the deficit sum. -/
theorem sum_arity_of_deficit {s J : ℕ} (q : Fin J → ℕ) (hq : ∀ i, 1 ≤ q i)
    (hsum : ∑ i, (q i-1) = s-1) :
    ∑ i, q i = s-1+J := by
  have h : ∑ i, (q i-1+1) = ∑ i, q i :=
    Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hq i)
  rw [Finset.sum_add_distrib,hsum] at h
  simpa using h.symm

/-- Product of all local marked block alphabets, after bounding each arity by s
and using the exact sums of arities and surplus. -/
theorem local_block_product_count {s J H K : ℕ} {ν A : ℝ}
    (B : Fin J → Type*) [∀ i, Fintype (B i)]
    (q h : Fin J → ℕ) (hν : 0 ≤ ν) (hA : 0 ≤ A)
    (hq : ∀ i, q i ≤ s) (hqsum : ∑ i, q i = s-1+J) (hhsum : ∑ i, h i = H)
    (hB : ∀ i, (Fintype.card (B i) : ℝ) ≤
      ν^(q i)*(q i : ℝ)^K*(A*(s : ℝ))^(K*h i)) :
    (Fintype.card (∀ i, B i) : ℝ) ≤
      ν^(s-1+J)*(s : ℝ)^(K*J)*(A*(s : ℝ))^(K*H) := by
  rw [Fintype.card_pi,Nat.cast_prod]
  have hAs : 0 ≤ A*(s : ℝ) := mul_nonneg hA (Nat.cast_nonneg _)
  calc
    _ ≤ ∏ i : Fin J, ν^(q i)*(s : ℝ)^K*(A*(s : ℝ))^(K*h i) := by
      refine Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => (hB i).trans ?_)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hq i) _) (pow_nonneg hν _))
        (pow_nonneg hAs _)
    _ = (∏ i, ν^(q i))*(∏ _i : Fin J, (s : ℝ)^K)*
        (∏ i, (A*(s : ℝ))^(K*h i)) := by
      rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib]
    _ = _ := by
      rw [Finset.prod_pow_eq_pow_sum,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
        Finset.prod_pow_eq_pow_sum,← Finset.mul_sum,hqsum,hhsum,pow_mul (A*(s:ℝ)) K H,
        pow_mul (s:ℝ) K J]

/-- A dependent global code, consisting of one structural auxiliary code
and an independently chosen local type at each block. The allowed alphabets
may depend on the structural code. -/
abbrev GlobalHierarchyCode (s J H : ℕ)
    (B : HierarchyAuxCode s J H → Fin J → Type*) :=
  Σ a : HierarchyAuxCode s J H, ∀ i, B a i

/-- The exact sharp-base global count from finite local alphabet sizes.
The auxiliary code may contain arities, excess allocations, and endpoint
records. The only missing input is the geometric injection of the actual
witnesses into these local marked-type alphabets. -/
theorem global_hierarchy_code_count {s J H K : ℕ} {ν A : ℝ}
    (hs : 1 ≤ s) (hJs : J ≤ s) (hJH : J ≤ H) (hν : 1 ≤ ν) (hA : 1 ≤ A)
    (B : HierarchyAuxCode s J H → Fin J → Type*) [∀ a i, Fintype (B a i)]
    (q h : HierarchyAuxCode s J H → Fin J → ℕ)
    (hq : ∀ a i, q a i ≤ s)
    (hqsum : ∀ a, ∑ i, q a i = s-1+J) (hhsum : ∀ a, ∑ i, h a i = H)
    (hB : ∀ a i, (Fintype.card (B a i) : ℝ) ≤
      ν^(q a i)*(q a i : ℝ)^K*(A*(s : ℝ))^(K*h a i)) :
    (Fintype.card (GlobalHierarchyCode s J H B) : ℝ) ≤
      ν^(s-1)*((40000*ν*A^K)*(s : ℝ)^(12+2*K))^H := by
  classical
  let W := ν^(s-1+J)*(s : ℝ)^(K*J)*(A*(s : ℝ))^(K*H)
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hlocal (a : HierarchyAuxCode s J H) : (Fintype.card (∀ i, B a i) : ℝ) ≤ W :=
    local_block_product_count (B a) (q a) (h a) (by linarith) (by linarith)
      (hq a) (hqsum a) (hhsum a) (hB a)
  have haux : (Fintype.card (HierarchyAuxCode s J H) : ℝ) ≤
      (40000*(s : ℝ)^12)^H := by exact_mod_cast hierarchyAuxCode_card_le s J H hs hJs hJH
  have hbase : 1 ≤ ν*(s : ℝ)^K := one_le_mul_of_one_le_of_one_le hν (one_le_pow₀ hs')
  calc
    _ = ∑ a : HierarchyAuxCode s J H, (Fintype.card (∀ i, B a i) : ℝ) := by
      rw [Fintype.card_sigma,Nat.cast_sum]
    _ ≤ ∑ _a : HierarchyAuxCode s J H, W := Finset.sum_le_sum fun a _ => hlocal a
    _ = (Fintype.card (HierarchyAuxCode s J H) : ℝ)*W := by simp [nsmul_eq_mul]
    _ ≤ (40000*(s : ℝ)^12)^H*W := mul_le_mul_of_nonneg_right haux hW
    _ = ν^(s-1)*(ν*(s : ℝ)^K)^J*((40000*(s : ℝ)^12)^H*(A*(s : ℝ))^(K*H)) := by
      dsimp [W]
      rw [pow_add,pow_mul (s : ℝ) K J,mul_pow ν ((s:ℝ)^K)]
      ring
    _ ≤ ν^(s-1)*(ν*(s : ℝ)^K)^H*((40000*(s : ℝ)^12)^H*(A*(s : ℝ))^(K*H)) := by
      gcongr
    _ = _ := by
      rw [pow_mul (A*(s : ℝ)) K H,← mul_pow,
        mul_assoc (ν^(s-1)) ((ν*(s:ℝ)^K)^H), ← mul_pow]
      congr 2
      rw [mul_pow A (s:ℝ),pow_add, pow_mul (s:ℝ) 2 K]
      ring

/-- Multiplying by actual original-label choices pays only n^s, not a permutation
factor. An injective code from the witness type is an explicit premise. -/
theorem labelled_hierarchy_witness_count {s J H K n : ℕ} {ν A : ℝ}
    (hs : 1 ≤ s) (hJs : J ≤ s) (hJH : J ≤ H) (hν : 1 ≤ ν) (hA : 1 ≤ A)
    (B : HierarchyAuxCode s J H → Fin J → Type*) [∀ a i, Fintype (B a i)]
    (q h : HierarchyAuxCode s J H → Fin J → ℕ)
    (hq : ∀ a i, q a i ≤ s)
    (hqsum : ∀ a, ∑ i, q a i = s-1+J) (hhsum : ∀ a, ∑ i, h a i = H)
    (hB : ∀ a i, (Fintype.card (B a i) : ℝ) ≤
      ν^(q a i)*(q a i : ℝ)^K*(A*(s : ℝ))^(K*h a i))
    {X : Type*} [Fintype X]
    (encode : X → (Fin s → Fin n) × GlobalHierarchyCode s J H B)
    (hencode : Function.Injective encode) :
    (Fintype.card X : ℝ) ≤
      (n : ℝ)^s * ν^(s-1)*((40000*ν*A^K)*(s : ℝ)^(12+2*K))^H := by
  have hcard := Fintype.card_le_of_injective encode hencode
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at hcard
  have h' := global_hierarchy_code_count hs hJs hJH hν hA B q h hq hqsum hhsum hB
  calc
    _ ≤ (n : ℝ)^s*(Fintype.card (GlobalHierarchyCode s J H B) : ℝ) := by exact_mod_cast hcard
    _ ≤ (n : ℝ)^s*(ν^(s-1)*((40000*ν*A^K)*(s : ℝ)^(12+2*K))^H) :=
      mul_le_mul_of_nonneg_left h' (by positivity)
    _ = _ := by ring


/-! Expected actual candidate counts at a fixed size and surplus. -/

/-- Actual expected number of realized certificates (not merely their union
probability) under a finite count and number of distinct required tests. -/
theorem test_certificate_expected_count_le {ι κ : Type*} (u : Set ι) (p : unitInterval)
    (F : Finset κ) (T : κ → Finset ι) (r : ℕ)
    (hT : ∀ w ∈ F, (↑(T w) : Set ι) ⊆ u)
    (hr : ∀ w ∈ F, r ≤ (T w).card) :
    (∑ w ∈ F, (ProbabilityTheory.setBernoulli u p).real (testEvent (T w))) ≤
      (F.card : ℝ)*(p : ℝ)^r := by
  calc
    _ = ∑ w ∈ F, (p : ℝ)^(T w).card :=
      Finset.sum_congr rfl fun w hw => real_testEvent u p (T w) (hT w hw)
    _ ≤ ∑ _w ∈ F, (p : ℝ)^r := Finset.sum_le_sum fun w hw =>
      pow_le_pow_of_le_one p.2.1 p.2.2 (hr w hw)
    _ = _ := by simp

/-- For any actual strict merger family of s+1 original labels, a sharp
cardinality upper bound and ≥b positive surplus tests yield the expected count
bound. The position factor may depend on s; this is the fixed-size term of
the adaptive hierarchy estimate. -/
theorem strict_merger_expected_count {ι κ : Type*} (u : Set ι)
    {d n : ℕ} {c ν A : ℝ} (hd : 0 < d) (hn : 1 ≤ n)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hν : 0 ≤ ν) (hA : 0 ≤ A)
    (s b K : ℕ) (F : ℕ → Finset κ) (T : κ → Finset ι)
    (hT : ∀ j < K, ∀ w ∈ F j, (↑(T w) : Set ι) ⊆ u)
    (hcard : ∀ j < K, ∀ w ∈ F j, d*s+b+j ≤ (T w).card)
    (hcount : ∀ j < K, ((F j).card : ℝ) ≤ (n : ℝ)^(s+1)*ν^s*A^(b+j))
    (ht : A*(scaledParam d c n : ℝ) ≤ 1/2) :
    (∑ j ∈ range K, ∑ w ∈ F j, (ProbabilityTheory.setBernoulli u (scaledParam d c n)).real
      (testEvent (T w))) ≤
      2*(n : ℝ)*(ν*c^d)^s*(A*(scaledParam d c n : ℝ))^b := by
  let p := scaledParam d c n
  let t := A*(p:ℝ)
  have ht0 : 0 ≤ t := mul_nonneg hA p.2.1
  have hgeom := geom_tail_bound ht0 (show t<1 by dsimp [t]; linarith) K b
  have htb : t^b/(1-t) ≤ 2*t^b := by
    apply (div_le_iff₀ (by dsimp [t]; linarith : 0 < 1-t)).2
    nlinarith [mul_nonneg (pow_nonneg ht0 b) (show 0 ≤ 1-2*t by dsimp [t]; linarith)]
  calc
    _ ≤ ∑ j ∈ range K, (F j).card*(p : ℝ)^(d*s+b+j) :=
      Finset.sum_le_sum fun j hj =>
        test_certificate_expected_count_le u p (F j) T (d*s+b+j) (hT j (mem_range.mp hj))
          (hcard j (mem_range.mp hj))
    _ ≤ ∑ j ∈ range K, ((n : ℝ)^(s+1)*ν^s*A^(b+j))*(p : ℝ)^(d*s+b+j) :=
      Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
        (hcount j (mem_range.mp hj)) (pow_nonneg p.2.1 _)
    _ = (n : ℝ)*(ν*c^d)^s * ∑ j ∈ range K, t^(b+j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.add_assoc]
      calc
        _ = ((n : ℝ)^(s+1)*(p : ℝ)^(d*s+(b+j)))*(ν^s*A^(b+j)) := by ring
        _ = _ := by
          change ((n : ℝ)^(s+1)*(scaledParam d c n : ℝ)^(d*s+(b+j)))*(ν^s*A^(b+j)) = _
          rw [merger_density hd hn hc hc1,mul_pow]
          dsimp [t,p]
          rw [mul_pow]
          ring
    _ ≤ (n : ℝ)*(ν*c^d)^s*(2*t^b) := mul_le_mul_of_nonneg_left
      (hgeom.trans htb) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (mul_nonneg hν (pow_nonneg hc _)) _))
    _ = _ := by ring

/-- If at least two surplus tests are mandatory, the LM fixed-size bound
has *no factor n* after exact n p² = c² cancellation. -/
theorem lm_strict_merger_expected_count {n : ℕ} {κ : Type*} {c ν A : ℝ}
    (hn : 1 ≤ n) (hc : 0 ≤ c) (hc1 : c ≤ 1) (hν : 0 ≤ ν) (hA : 0 ≤ A)
    (s K : ℕ) (F : ℕ → Finset κ) (T : κ → Finset (Finset (Fin n)))
    (hT : ∀ j < K, ∀ w ∈ F j, ∀ t ∈ T w, t.card = 3)
    (hcard : ∀ j < K, ∀ w ∈ F j, 2*s+2+j ≤ (T w).card)
    (hcount : ∀ j < K, ((F j).card : ℝ) ≤ (n : ℝ)^(s+1)*ν^s*A^(2+j))
    (ht : A*(scaledParam 2 c n : ℝ) ≤ 1/2) :
    (∑ j ∈ range K, ∑ w ∈ F j, (lmLaw n (scaledParam 2 c n)).real (testEvent (T w))) ≤
      2*c^2*(ν*c^2)^s*A^2 := by
  refine (strict_merger_expected_count {t : Finset (Fin n) | t.card=3}
    (by norm_num : 0 < 2) hn hc hc1 hν hA s 2 K F T hT hcard hcount ht).trans_eq ?_
  rw [mul_pow A (scaledParam 2 c n : ℝ),scaledParam_pow (by norm_num) hn hc hc1]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  field_simp [hn']

end RandomThresholds
