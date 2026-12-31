import RandomThresholds.LocalGlobalAtlasEventEntropy

/-! A rooted atlas carries the actual distinguished original roles,
with only polynomial multiplicity. The fixed extra defect one is
charged to log²(q+2), not to an n-dependent loss at every q. -/
set_option autoImplicit false
namespace RandomThresholds
open Finset PlanarEnumeration Pruning
open scoped Classical
noncomputable section

abbrev RootTaggedMarkedAtlas (q W D b : ℕ) := BoundedMarkedAtlas q W D × (Fin b→Fin W)
abbrev RootTaggedOrdinaryAtlas (q W D b : ℕ) := BoundedOrdinaryAtlas q W D × (Fin b→Fin W)

def rootAtlasTag {W b n : ℕ} (tag : Fin b→Fin W) (labels : Fin W→Fin n) : Finset (Fin n) :=
  univ.image (labels ∘ tag)

def rootAtlasEntropyConstant (ν ε : ℝ) (K b : ℕ) : ℝ :=
  let C := (36+(b:ℝ)+Real.log ν)*(K:ℝ)
  C+C^2/(4*ε)

theorem rootAtlasEntropyConstant_pos {ν ε : ℝ} {K b : ℕ}
    (hν : 1≤ν) (hε : 0<ε) (hK : 1≤K) : 0<rootAtlasEntropyConstant ν ε K b := by
  unfold rootAtlasEntropyConstant
  have hlog := Real.log_nonneg hν
  have hK0 : (0:ℝ)<K := by exact_mod_cast (show 0<K by omega)
  positivity

def rootAtlasTypeConstant (ν ε : ℝ) (K b : ℕ) : ℝ :=
  rootAtlasEntropyConstant ν ε K b*(2*(1+Real.log (((2*(2*K+1):ℕ):ℝ)+2))+1)^2

def rootAtlasPositionConstant (ν ε κ : ℝ) (K b k : ℕ) : ℝ :=
  2*rootAtlasEntropyConstant ν ε K b*(2*(1+Real.log (κ+2))+(k:ℝ))^2

theorem rootAtlas_role_cost {ν ε κ C0 : ℝ} {K b k q H D n : ℕ}
    (hν : 1≤ν) (hε : 0<ε) (hκ : 0<κ) (hK : 1≤K)
    (hD : D≤mergerRoleBudget K q (H+1))
    (hQ : ((q+D:ℕ):ℝ)≤κ*((crudeRoleCap C0 n:ℝ)+2)^k) :
    (36+(b:ℝ)+Real.log ν)*(D:ℝ)*(1+Real.log (((q+D:ℕ):ℝ)+2))≤
      ε*q+rootAtlasTypeConstant ν ε K b*(Real.log ((q:ℝ)+2))^2+
        rootAtlasPositionConstant ν ε κ K b k*(H:ℝ)*smallBoundaryPenalty C0 n := by
  let t := 1+Real.log (((q+D:ℕ):ℝ)+2)
  let C := (36+(b:ℝ)+Real.log ν)*(K:ℝ)
  let Z := rootAtlasEntropyConstant ν ε K b
  have hlog : 0≤Real.log (((q+D:ℕ):ℝ)+2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) (q+D)])
  have ht : 1≤t := by dsimp [t]; linarith
  have hCt : 0<C := by
    dsimp [C]
    have hlogν := Real.log_nonneg hν
    have hK0 : (0:ℝ)<K := by exact_mod_cast (show 0<K by omega)
    positivity
  have hZ := (rootAtlasEntropyConstant_pos (b:=b) hν hε hK).le
  have hmain := sqrt_role_entropy_absorb_scaled q (H+1) hε ht hCt
  have hcost : (36+(b:ℝ)+Real.log ν)*(D:ℝ)*t≤ε*q+Z*((H+1:ℕ):ℝ)*t^2 := by
    calc
      _ ≤ (36+(b:ℝ)+Real.log ν)*(mergerRoleBudget K q (H+1):ℝ)*t := by
        gcongr
        linarith [Real.log_nonneg hν]
      _ = C*((H+1+Nat.sqrt ((H+1)*q):ℕ):ℝ)*t := by dsimp [C,mergerRoleBudget]; push_cast; ring
      _ ≤ _ := hmain
  have hTC : 0≤rootAtlasTypeConstant ν ε K b := by unfold rootAtlasTypeConstant; positivity
  have hPC : 0≤rootAtlasPositionConstant ν ε κ K b k := by unfold rootAtlasPositionConstant; positivity
  by_cases hh : H=0
  · subst H
    have hQ0 : ((q+D:ℕ):ℝ)≤((2*(2*K+1):ℕ):ℝ)*((q:ℝ)+2)^1 := by
      have h := mergerRoleBudget_bound K q 1
      have h' : q+D≤(2*(2*K+1))*(q+2) := by
        have hh := Nat.add_le_add_left hD q
        simp only [zero_add] at hh
        have h2 : (2*K+1)*(q+1+2)≤(2*(2*K+1))*(q+2) := by nlinarith
        exact hh.trans (h.trans h2)
      rw [pow_one]
      exact_mod_cast h'
    have ht2 := atlas_role_log_bound (show (0:ℝ)≤((2*(2*K+1):ℕ):ℝ) by positivity) hQ0
    unfold rootAtlasTypeConstant
    have hb := mul_le_mul_of_nonneg_left ht2 hZ
    simp only [Nat.cast_zero,zero_add,Nat.cast_one,mul_one,mul_zero,zero_mul,add_zero] at hcost ⊢
    change _≤ε*q+Z*(2*(1+Real.log (((2*(2*K+1):ℕ):ℝ)+2))+1)^2*(Real.log ((q:ℝ)+2))^2
    have hb' : Z*t^2≤Z*((2*(1+Real.log (((2*(2*K+1):ℕ):ℝ)+2))+1)^2*(Real.log ((q:ℝ)+2))^2) := by
      simpa only [Nat.cast_one] using hb
    exact hcost.trans ((add_le_add_right hb' _).trans_eq (by ring))
  · have hH : (1:ℝ)≤H := by exact_mod_cast Nat.pos_of_ne_zero hh
    have ht2 := atlas_role_log_bound hκ.le hQ
    have ht2' : t^2≤(2*(1+Real.log (κ+2))+(k:ℝ))^2*smallBoundaryPenalty C0 n := by
      simpa only [t,crudeRoleCap,LocalGlobal.localChartCutoff,smallBoundaryPenalty,Nat.cast_mul] using ht2
    have hB : Z*((H+1:ℕ):ℝ)*t^2≤rootAtlasPositionConstant ν ε κ K b k*(H:ℝ)*smallBoundaryPenalty C0 n := by
      calc
        _ ≤ Z*(2*(H:ℝ))*t^2 := by push_cast; gcongr; linarith
        _ ≤ _ := by
          unfold rootAtlasPositionConstant
          have hm := mul_le_mul_of_nonneg_left ht2' (show 0≤Z*(2*(H:ℝ)) by positivity)
          change _≤2*Z*(2*(1+Real.log (κ+2))+(k:ℝ))^2*(H:ℝ)*smallBoundaryPenalty C0 n
          linarith
    linarith [mul_nonneg hTC (sq_nonneg (Real.log ((q:ℝ)+2)))]

/-- Actual tagged-root count for both marked and ordinary code families.
N is the underlying atlas cardinal before choosing the b original roles. -/
theorem rootAtlas_count_tagged {N ν ε κ C0 : ℝ} {K b k q W H D n : ℕ}
    (hν : 1≤ν) (hε : 0<ε) (hκ : 0<κ) (hK : 1≤K)
    (hD0 : 1≤D) (hW : W≤q+D) (hD : D≤mergerRoleBudget K q (H+1))
    (hQ : ((q+D:ℕ):ℝ)≤κ*((crudeRoleCap C0 n:ℝ)+2)^k)
    (hN : N≤ν^q*Real.exp ((36+Real.log ν)*(D:ℝ)*(1+Real.log (((q+D:ℕ):ℝ)+2)))) :
    N*(W:ℝ)^b≤(ν*Real.exp ε)^q*Real.exp
      (rootAtlasTypeConstant ν ε K b*(Real.log ((q:ℝ)+2))^2+
        rootAtlasPositionConstant ν ε κ K b k*(H:ℝ)*smallBoundaryPenalty C0 n) := by
  let x := ((q+D:ℕ):ℝ)+2
  have hx : 1≤x := by dsimp [x]; linarith [Nat.cast_nonneg (α:=ℝ) (q+D)]
  have hlogx := Real.log_nonneg hx
  have hν0 : 0<ν := by linarith
  have hD1 : (1:ℝ)≤D := by exact_mod_cast hD0
  have hWx : (W:ℝ)≤x := by
    have h : (W:ℝ)≤(q+D:ℕ) := by exact_mod_cast hW
    dsimp [x]; linarith
  have hPow : (W:ℝ)^b≤Real.exp ((b:ℝ)*Real.log x) := by
    calc
      _ ≤ x^b := pow_le_pow_left₀ (by positivity) hWx _
      _ = (Real.exp (Real.log x))^b := by rw [Real.exp_log (by positivity)]
      _ = _ := by rw [Real.exp_nat_mul]
  have hCost := rootAtlas_role_cost (b:=b) (k:=k) hν hε hκ hK hD hQ
  calc
    _≤ (ν^q*Real.exp ((36+Real.log ν)*(D:ℝ)*(1+Real.log x)))*Real.exp ((b:ℝ)*Real.log x) :=
      mul_le_mul hN hPow (by positivity) (by positivity)
    _=ν^q*Real.exp ((36+Real.log ν)*(D:ℝ)*(1+Real.log x)+(b:ℝ)*Real.log x) := by rw [Real.exp_add]; ring
    _≤ν^q*Real.exp ((36+(b:ℝ)+Real.log ν)*(D:ℝ)*(1+Real.log x)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left hD1
        (show 0≤(b:ℝ)*(1+Real.log x) by positivity)
      nlinarith
    _≤ν^q*Real.exp (ε*q+(rootAtlasTypeConstant ν ε K b*(Real.log ((q:ℝ)+2))^2+
        rootAtlasPositionConstant ν ε κ K b k*(H:ℝ)*smallBoundaryPenalty C0 n)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hCost.trans_eq (by ring))) (by positivity)
    _=_ := by rw [Real.exp_add,mul_pow,← Real.exp_nat_mul,mul_comm (q:ℝ) ε]; ring

theorem rootTaggedMarkedAtlas_count {t ν ε κ C0 : ℝ} {K b k q W H D n : ℕ}
    (ht : 0<t) (ht' : t<1/2) (hν : ν=(fuseZ t)⁻¹) (hν1 : 1≤ν)
    (hε : 0<ε) (hκ : 0<κ) (hK : 1≤K)
    (hD0 : 1≤D) (hW : W≤q+D) (hD : D≤mergerRoleBudget K q (H+1))
    (hQ : ((q+D:ℕ):ℝ)≤κ*((crudeRoleCap C0 n:ℝ)+2)^k) :
    (Nat.card (RootTaggedMarkedAtlas q W D b):ℝ)≤(ν*Real.exp ε)^q*Real.exp
      (rootAtlasTypeConstant ν ε K b*(Real.log ((q:ℝ)+2))^2+
        rootAtlasPositionConstant ν ε κ K b k*(H:ℝ)*smallBoundaryPenalty C0 n) := by
  rw [Nat.card_prod,Nat.cast_mul,Nat.card_eq_fintype_card (α:=Fin b→Fin W)]
  simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  exact rootAtlas_count_tagged hν1 hε hκ hK hD0 hW hD hQ
    (boundedMarkedAtlas_count ht ht' hν hν1 _ _ _ hD0)

theorem rootTaggedOrdinaryAtlas_count {ε κ C0 : ℝ} {K b k q W H D n : ℕ}
    (hε : 0<ε) (hκ : 0<κ) (hK : 1≤K)
    (hD0 : 1≤D) (hW : W≤q+D) (hD : D≤mergerRoleBudget K q (H+1))
    (hQ : ((q+D:ℕ):ℝ)≤κ*((crudeRoleCap C0 n:ℝ)+2)^k) :
    (Nat.card (RootTaggedOrdinaryAtlas q W D b):ℝ)≤((256/27:ℝ)*Real.exp ε)^q*Real.exp
      (rootAtlasTypeConstant (256/27) ε K b*(Real.log ((q:ℝ)+2))^2+
        rootAtlasPositionConstant (256/27) ε κ K b k*(H:ℝ)*smallBoundaryPenalty C0 n) := by
  rw [Nat.card_prod,Nat.cast_mul,Nat.card_eq_fintype_card (α:=Fin b→Fin W)]
  simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  exact rootAtlas_count_tagged (by norm_num) hε hκ hK hD0 hW hD hQ
    (boundedOrdinaryAtlas_count _ _ _ hD0)

#print axioms rootAtlas_role_cost
#print axioms rootTaggedMarkedAtlas_count
#print axioms rootTaggedOrdinaryAtlas_count
end
end RandomThresholds
