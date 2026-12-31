import RandomThresholds.LocalGlobalFiniteAtlas

/-! Sharp finite local merger atlas entropy, with a defect-dependent
polynomial-logarithmic penalty and an arbitrarily small fixed base slack. -/
set_option autoImplicit false
namespace RandomThresholds
open Finset PlanarEnumeration Pruning
open scoped Classical
noncomputable section

def mergerRoleBudget (K q h : ℕ) : ℕ := K*(h+Nat.sqrt (h*q))

theorem mergerRoleBudget_pos {K q h : ℕ} (hK : 1≤K) (hh : 1≤h) :
    1≤mergerRoleBudget K q h := by
  unfold mergerRoleBudget
  exact Nat.mul_pos (by omega) (by omega)

theorem mergerRoleBudget_bound (K q h : ℕ) :
    q+mergerRoleBudget K q h≤(2*K+1)*(q+h+2) := by
  have hs : Nat.sqrt (h*q)≤h+q :=
    (Nat.sqrt_le_sqrt (show h*q≤(h+q)^2 by nlinarith)).trans_eq (Nat.sqrt_eq' _)
  have h1 := Nat.mul_le_mul_left K hs
  unfold mergerRoleBudget
  nlinarith

def mergerEntropyConstant (ν ε : ℝ) (K : ℕ) : ℝ :=
  let C := (36+Real.log ν)*(K:ℝ)
  (C+C^2/(4*ε))*(2*(1+Real.log (((2*K+1:ℕ):ℝ)+2))+1)^2

theorem mergerEntropyConstant_pos {ν ε : ℝ} (hν : 1≤ν) (hε : 0<ε)
    {K : ℕ} (hK : 1≤K) : 0<mergerEntropyConstant ν ε K := by
  have hlogν : 0≤Real.log ν := Real.log_nonneg hν
  have hK0 : (0:ℝ)<K := by exact_mod_cast (show 0<K by omega)
  have hlogK : 0≤Real.log (((2*K+1:ℕ):ℝ)+2) := Real.log_nonneg
    (by linarith [Nat.cast_nonneg (α:=ℝ) (2*K+1)])
  unfold mergerEntropyConstant
  positivity

theorem mergerAtlas_entropy_slack {ν ε N : ℝ} (hν : 1≤ν) (hε : 0<ε)
    (K q h : ℕ) (hK : 1≤K)
    (hN : N≤ν^q*Real.exp ((36+Real.log ν)*(mergerRoleBudget K q h:ℝ)*
      (1+Real.log (((q+mergerRoleBudget K q h:ℕ):ℝ)+2)))) :
    N≤(ν*Real.exp ε)^q*
      Real.exp (mergerEntropyConstant ν ε K*(h:ℝ)*(Real.log (((q+h:ℕ):ℝ)+2))^2) := by
  let D := mergerRoleBudget K q h
  let t := 1+Real.log (((q+D:ℕ):ℝ)+2)
  let C := (36+Real.log ν)*(K:ℝ)
  let A := 2*(1+Real.log (((2*K+1:ℕ):ℝ)+2))+1
  have hlogν : 0≤Real.log ν := Real.log_nonneg hν
  have hlog : 0≤Real.log (((q+D:ℕ):ℝ)+2) := Real.log_nonneg
    (by linarith [Nat.cast_nonneg (α:=ℝ) (q+D)])
  have ht : 1≤t := by dsimp [t]; linarith
  have hC : 0<C := by dsimp [C]; positivity
  have hD : (36+Real.log ν)*(D:ℝ)=C*((h+Nat.sqrt (h*q):ℕ):ℝ) := by
    dsimp [C,D,mergerRoleBudget]
    push_cast
    ring
  have hbound := sqrt_role_entropy_absorb_scaled q h hε ht hC
  have hQ : ((q+D:ℕ):ℝ)≤((2*K+1:ℕ):ℝ)*(((q+h:ℕ):ℝ)+2)^1 := by
    rw [pow_one]
    exact_mod_cast mergerRoleBudget_bound K q h
  have ht2 : t^2≤A^2*(Real.log (((q+h:ℕ):ℝ)+2))^2 :=
    atlas_role_log_bound (by positivity) hQ
  have hE : (36+Real.log ν)*(D:ℝ)*t ≤
      ε*q+mergerEntropyConstant ν ε K*(h:ℝ)*(Real.log (((q+h:ℕ):ℝ)+2))^2 := by
    rw [hD]
    calc
      _ ≤ ε*q+(C+C^2/(4*ε))*(h:ℝ)*t^2 := hbound
      _ ≤ _ := by
        have hmul := mul_le_mul_of_nonneg_left ht2
          (show 0≤(C+C^2/(4*ε))*(h:ℝ) by positivity)
        unfold mergerEntropyConstant
        change _≤ε*q+((C+C^2/(4*ε))*A^2)*(h:ℝ)*(Real.log (((q+h:ℕ):ℝ)+2))^2
        linarith
  calc
    _ ≤ ν^q*Real.exp ((36+Real.log ν)*(D:ℝ)*t) := hN
    _ ≤ ν^q*Real.exp (ε*q+mergerEntropyConstant ν ε K*(h:ℝ)*(Real.log (((q+h:ℕ):ℝ)+2))^2) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE) (by positivity)
    _ = _ := by rw [Real.exp_add,mul_pow,← Real.exp_nat_mul,mul_comm (q:ℝ) ε]; ring

/-- Unrestricted valid local chart family at the true test surplus h.
For h=0 the family is empty, as strict merger supports have h≥1. -/
abbrev MarkedMergerAtlas (K q W h : ℕ) :=
  {_A : BoundedMarkedAtlas q W (mergerRoleBudget K q h) // 1≤h}
abbrev OrdinaryMergerAtlas (K q W h : ℕ) :=
  {_A : BoundedOrdinaryAtlas q W (mergerRoleBudget K q h) // 1≤h}

def markedMergerTriangles {K q W h n : ℕ} (A : MarkedMergerAtlas K q W h)
    (l : Fin W→Fin n) : Finset (Finset (Fin n)) := boundedMarkedTriangles A.val l

def ordinaryMergerTriangles {K q W h n : ℕ} (A : OrdinaryMergerAtlas K q W h)
    (l : Fin W→Fin n) : Finset (Finset (Fin n)) := boundedOrdinaryTriangles A.val l

theorem markedMergerAtlas_count {t ν ε : ℝ} (ht : 0<t) (ht' : t<1/2)
    (hν : ν=(fuseZ t)⁻¹) (hν1 : 1≤ν) (hε : 0<ε)
    (K q W h : ℕ) (hK : 1≤K) :
    (Nat.card (MarkedMergerAtlas K q W h):ℝ)≤(ν*Real.exp ε)^q*
      Real.exp (mergerEntropyConstant ν ε K*(h:ℝ)*(Real.log (((q+h:ℕ):ℝ)+2))^2) := by
  by_cases hh : 1≤h
  · apply mergerAtlas_entropy_slack hν1 hε K q h hK
    have hcard : Nat.card (MarkedMergerAtlas K q W h) ≤
        Nat.card (BoundedMarkedAtlas q W (mergerRoleBudget K q h)) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    exact (by exact_mod_cast hcard : (Nat.card (MarkedMergerAtlas K q W h):ℝ)≤_).trans
      (boundedMarkedAtlas_count ht ht' hν hν1 _ _ _ (mergerRoleBudget_pos hK hh))
  · have : IsEmpty (MarkedMergerAtlas K q W h) := ⟨fun x=>hh x.property⟩
    rw [Nat.card_of_isEmpty,Nat.cast_zero]
    positivity

theorem ordinaryMergerAtlas_count {ε : ℝ} (hε : 0<ε)
    (K q W h : ℕ) (hK : 1≤K) :
    (Nat.card (OrdinaryMergerAtlas K q W h):ℝ)≤((256/27:ℝ)*Real.exp ε)^q*
      Real.exp (mergerEntropyConstant (256/27) ε K*(h:ℝ)*(Real.log (((q+h:ℕ):ℝ)+2))^2) := by
  by_cases hh : 1≤h
  · apply mergerAtlas_entropy_slack (by norm_num) hε K q h hK
    have hcard : Nat.card (OrdinaryMergerAtlas K q W h) ≤
        Nat.card (BoundedOrdinaryAtlas q W (mergerRoleBudget K q h)) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    exact (by exact_mod_cast hcard : (Nat.card (OrdinaryMergerAtlas K q W h):ℝ)≤_).trans
      (boundedOrdinaryAtlas_count _ _ _ (mergerRoleBudget_pos hK hh))
  · have : IsEmpty (OrdinaryMergerAtlas K q W h) := ⟨fun x=>hh x.property⟩
    rw [Nat.card_of_isEmpty,Nat.cast_zero]
    positivity

/-- For a given full candidate range S, only q≤S and h≤S³
are needed. The types are empty off this range, so the global
allocation count can use a single uniform A0^h bound for all indices. -/
abbrev BoundedMarkedMergerAtlas (K S q W h : ℕ) :=
  {_A : MarkedMergerAtlas K q W h // q≤S ∧ h≤S^3}
abbrev BoundedOrdinaryMergerAtlas (K S q W h : ℕ) :=
  {_A : OrdinaryMergerAtlas K q W h // q≤S ∧ h≤S^3}

def boundedMarkedMergerTriangles {K S q W h n : ℕ} (A : BoundedMarkedMergerAtlas K S q W h)
    (l : Fin W→Fin n) : Finset (Finset (Fin n)) := markedMergerTriangles A.val l

def boundedOrdinaryMergerTriangles {K S q W h n : ℕ} (A : BoundedOrdinaryMergerAtlas K S q W h)
    (l : Fin W→Fin n) : Finset (Finset (Fin n)) := ordinaryMergerTriangles A.val l

def mergerPositionalFactor (ν ε : ℝ) (K S : ℕ) : ℝ :=
  Real.exp (mergerEntropyConstant ν ε K*(Real.log (((S+S^3:ℕ):ℝ)+2))^2)

theorem mergerPositionalFactor_ge_one {ν ε : ℝ} (hν : 1≤ν) (hε : 0<ε)
    {K S : ℕ} (hK : 1≤K) : 1≤mergerPositionalFactor ν ε K S := by
  unfold mergerPositionalFactor
  exact Real.one_le_exp_iff.mpr (mul_nonneg (mergerEntropyConstant_pos hν hε hK).le (sq_nonneg _))

theorem mergerPositionalFactor_bound {ν ε : ℝ} (hν : 1≤ν) (hε : 0<ε)
    {K S q h : ℕ} (hK : 1≤K) (hq : q≤S) (hh : h≤S^3) :
    Real.exp (mergerEntropyConstant ν ε K*(h:ℝ)*(Real.log (((q+h:ℕ):ℝ)+2))^2)≤
      (mergerPositionalFactor ν ε K S)^h := by
  have hlog : Real.log (((q+h:ℕ):ℝ)+2)≤Real.log (((S+S^3:ℕ):ℝ)+2) := by
    apply Real.log_le_log (by positivity)
    exact add_le_add_left (by exact_mod_cast Nat.add_le_add hq hh) _
  have hlog0 : 0≤Real.log (((q+h:ℕ):ℝ)+2) := Real.log_nonneg
    (by linarith [Nat.cast_nonneg (α:=ℝ) (q+h)])
  unfold mergerPositionalFactor
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hs := pow_le_pow_left₀ hlog0 hlog 2
  have hm := mul_le_mul_of_nonneg_left hs
    (show 0≤mergerEntropyConstant ν ε K*(h:ℝ) from mul_nonneg (mergerEntropyConstant_pos hν hε hK).le (by positivity))
  exact hm.trans_eq (by ring)

theorem boundedMarkedMergerAtlas_count {t ν ε : ℝ} (ht : 0<t) (ht' : t<1/2)
    (hν : ν=(fuseZ t)⁻¹) (hν1 : 1≤ν) (hε : 0<ε)
    (K S q W h : ℕ) (hK : 1≤K) :
    (Nat.card (BoundedMarkedMergerAtlas K S q W h):ℝ)≤(ν*Real.exp ε)^q*
      (mergerPositionalFactor ν ε K S)^h := by
  by_cases hb : q≤S ∧ h≤S^3
  · have hc : Nat.card (BoundedMarkedMergerAtlas K S q W h)≤Nat.card (MarkedMergerAtlas K q W h) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    refine (by exact_mod_cast hc : (Nat.card (BoundedMarkedMergerAtlas K S q W h):ℝ)≤_).trans
      ((markedMergerAtlas_count ht ht' hν hν1 hε K q W h hK).trans ?_)
    exact mul_le_mul_of_nonneg_left (mergerPositionalFactor_bound hν1 hε hK hb.1 hb.2) (by positivity)
  · have : IsEmpty (BoundedMarkedMergerAtlas K S q W h) := ⟨fun x=>hb x.property⟩
    rw [Nat.card_of_isEmpty,Nat.cast_zero]
    unfold mergerPositionalFactor
    positivity

theorem boundedOrdinaryMergerAtlas_count {ε : ℝ} (hε : 0<ε)
    (K S q W h : ℕ) (hK : 1≤K) :
    (Nat.card (BoundedOrdinaryMergerAtlas K S q W h):ℝ)≤((256/27:ℝ)*Real.exp ε)^q*
      (mergerPositionalFactor (256/27) ε K S)^h := by
  by_cases hb : q≤S ∧ h≤S^3
  · have hc : Nat.card (BoundedOrdinaryMergerAtlas K S q W h)≤Nat.card (OrdinaryMergerAtlas K q W h) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    refine (by exact_mod_cast hc : (Nat.card (BoundedOrdinaryMergerAtlas K S q W h):ℝ)≤_).trans
      ((ordinaryMergerAtlas_count hε K q W h hK).trans ?_)
    exact mul_le_mul_of_nonneg_left (mergerPositionalFactor_bound (by norm_num) hε hK hb.1 hb.2) (by positivity)
  · have : IsEmpty (BoundedOrdinaryMergerAtlas K S q W h) := ⟨fun x=>hb x.property⟩
    rw [Nat.card_of_isEmpty,Nat.cast_zero]
    unfold mergerPositionalFactor
    positivity

#print axioms boundedMarkedMergerAtlas_count
#print axioms boundedOrdinaryMergerAtlas_count
#print axioms mergerAtlas_entropy_slack
#print axioms markedMergerAtlas_count
#print axioms ordinaryMergerAtlas_count
end
end RandomThresholds
