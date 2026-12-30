module

public import TopComb.BorelDiagonal.Periodic.Columns
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Chain homotopies and periodic cochains

For linear maps `a`, `b`, `H` of mod-two chains of finite sets, `K a b H f` and `Lop H f` are the
cochains obtained by evaluating `f` on the pairs `(H s, a t)`, `(b s, H t)` and `(H t, H s)`. If `H`
is a chain homotopy between chain maps `a` and `b`, then `K a b H` is a homotopy between the
pullbacks along `a` and `b` (`TopComb.BorelDiagonal.Gram.homotopy_K`), and `Lop H` is a second
homotopy relating `K a b H` and its symmetrization (`TopComb.BorelDiagonal.Gram.homotopy_L`).
Applied to a periodic sequence, these give primitives `homPrimitive` for the difference of the two
pullbacks (`TopComb.BorelDiagonal.Gram.homPrimitive_zero`,
`TopComb.BorelDiagonal.Gram.homPrimitive_succ`).
-/

@[expose] public section

noncomputable section
open Finset Finsupp
open scoped BigOperators Classical
namespace TopComb.BorelDiagonal.Gram
variable {V W : Type*} [DecidableEq V] [DecidableEq W]

/-- The cochain obtained by evaluating `f` on the pairs `(a s, b t)`. -/
def cross (a b : Chains V→ₗ[F] Chains W) (f : Cochain W) : Cochain V :=
 fun s t => linEval f (a (e s)) (b (e t))

/-- The homotopy between the pullbacks along `a` and `b` induced by a chain homotopy `H`. -/
def K (a b H : Chains V→ₗ[F] Chains W) (f : Cochain W) : Cochain V :=
 cross H a f + cross b H f

/-- The cochain obtained by evaluating `f` on the pairs `(H t, H s)`. -/
def Lop (H : Chains V→ₗ[F] Chains W) (f : Cochain W) : Cochain V :=
 fun s t => linEval f (H (e t)) (H (e s))

omit [DecidableEq W] in
theorem delta_cross_value (a b : Chains V→ₗ[F] Chains W) (f : Cochain W)
 (s t : Finset V) :
 delta (cross a b f) s t =
    linEval f (a (chainBd (e s))) (b (e t)) +
    linEval f (a (e s)) (b (chainBd (e t))) := by
 unfold delta cross
 rw [chainBd_e,chainBd_e,map_sum,map_sum,map_sum,map_sum,LinearMap.sum_apply]

omit [DecidableEq W] in
theorem delta_Lop_value (H : Chains V→ₗ[F] Chains W) (f : Cochain W)
 (s t : Finset V) :
 delta (Lop H f) s t =
    linEval f (H (e t)) (H (chainBd (e s))) +
    linEval f (H (chainBd (e t))) (H (e s)) := by
 unfold delta Lop
 rw [chainBd_e,chainBd_e,map_sum,map_sum,map_sum,map_sum,LinearMap.sum_apply]

theorem homotopy_K {a b H : Chains V→ₗ[F] Chains W}
 (ha : IsChainMap a) (hb : IsChainMap b)
 (hH : ∀ x, chainBd (H x)+H (chainBd x)=a x+b x) (f : Cochain W) :
 delta (K a b H f)+K a b H (delta f)=pullback a f+pullback b f := by
 funext s t
 simp only [K,delta_add,Pi.add_apply,delta_cross_value,cross,pullback,linEval_delta]
 rw [ha (e t),hb (e s)]
 calc
  _ =
   linEval f (chainBd (H (e s))+H (chainBd (e s))) (a (e t)) +
   linEval f (b (e s)) (chainBd (H (e t))+H (chainBd (e t))) +
   (linEval f (H (e s)) (a (chainBd (e t)))+linEval f (H (e s)) (a (chainBd (e t))) )+
   (linEval f (b (chainBd (e s))) (H (e t))+linEval f (b (chainBd (e s))) (H (e t))) := by
     simp only [map_add,LinearMap.add_apply]
     abel
  _ = _ := by
    rw [hH,hH,sum_self_zmod2,sum_self_zmod2,add_zero,add_zero]
    simp only [map_add,LinearMap.add_apply]
    rw [show linEval f (a (e s)) (a (e t)) + linEval f (b (e s)) (a (e t)) +
        (linEval f (b (e s)) (a (e t)) + linEval f (b (e s)) (b (e t))) =
        linEval f (a (e s)) (a (e t)) + linEval f (b (e s)) (b (e t)) +
        (linEval f (b (e s)) (a (e t))+linEval f (b (e s)) (a (e t))) by abel]
    rw [sum_self_zmod2,add_zero]

theorem homotopy_L {a b H : Chains V→ₗ[F] Chains W}
 (hH : ∀ x, chainBd (H x)+H (chainBd x)=a x+b x) (f : Cochain W) :
 delta (Lop H f)+Lop H (delta f)=norm (K a b H f)+K a b H (norm f) := by
 funext s t
 simp only [K,Pi.add_apply,delta_Lop_value,Lop,cross,norm,linEval_delta,linEval_norm]
 calc
  _ = linEval f (H (e t)) (chainBd (H (e s))+H (chainBd (e s)))+
       linEval f (chainBd (H (e t))+H (chainBd (e t))) (H (e s)) := by
    simp only [map_add,LinearMap.add_apply]
    abel
  _ = _ := by
    simp only [hH,map_add,LinearMap.add_apply]
    rw [show (linEval f (H (e s)) (a (e t)) + linEval f (b (e s)) (H (e t)) +
       (linEval f (H (e t)) (a (e s)) + linEval f (b (e t)) (H (e s)))) +
       (linEval f (H (e s)) (a (e t)) + linEval f (a (e t)) (H (e s)) +
       (linEval f (b (e s)) (H (e t)) + linEval f (H (e t)) (b (e s)))) =
       (linEval f (H (e t)) (a (e s)) + linEval f (H (e t)) (b (e s))) +
       (linEval f (a (e t)) (H (e s)) + linEval f (b (e t)) (H (e s))) +
       (linEval f (H (e s)) (a (e t))+linEval f (H (e s)) (a (e t)))+
       (linEval f (b (e s)) (H (e t))+linEval f (b (e s)) (H (e t))) by abel]
    rw [sum_self_zmod2,sum_self_zmod2,add_zero,add_zero]

omit [DecidableEq V] [DecidableEq W] in
theorem norm_Lop (H : Chains V→ₗ[F] Chains W) (f : Cochain W) :
 norm (Lop H f)=Lop H (norm f) := by
 funext s t
 simp [norm,Lop,linEval_norm]

omit [DecidableEq W] in
theorem linEval_eq_on (T : Set (Finset W)) {f g : Cochain W}
 (h : EqOnFaces T f g) (x y : Chains W)
 (hx : ∀s∈x.support,s∈T) (hy : ∀t∈y.support,t∈T) :
 linEval f x y=linEval g x y := by
 rw [linEval_expand,linEval_expand]
 apply sum_congr rfl
 intro s hs
 apply sum_congr rfl
 intro t ht
 rw [h _ (hx s hs) _ (hy t ht)]

/-- A linear map of chains sending every face of `U` to a chain supported on faces of `T`. -/
def SupportsOn (U : Set (Finset V)) (T : Set (Finset W)) (a : Chains V→ₗ[F] Chains W) : Prop :=
 ∀ s∈U, ∀ t∈(a (e s)).support,t∈T

omit [DecidableEq V] [DecidableEq W] in
theorem K_eq_on {a b H : Chains V→ₗ[F] Chains W} {U : Set (Finset V)} {T : Set (Finset W)}
 (ha : SupportsOn U T a) (hb : SupportsOn U T b) (hH : SupportsOn U T H)
 {f g : Cochain W} (h : EqOnFaces T f g) :
 EqOnFaces U (K a b H f) (K a b H g) := by
 intro s hs t ht
 simp only [K,Pi.add_apply,cross]
 rw [linEval_eq_on T h _ _ (hH s hs) (ha t ht),
     linEval_eq_on T h _ _ (hb s hs) (hH t ht)]

omit [DecidableEq V] [DecidableEq W] in
theorem Lop_eq_on {H : Chains V→ₗ[F] Chains W} {U : Set (Finset V)} {T : Set (Finset W)}
 (hH : SupportsOn U T H) {f g : Cochain W} (h : EqOnFaces T f g) :
 EqOnFaces U (Lop H f) (Lop H g) := by
 intro s hs t ht
 exact linEval_eq_on T h _ _ (hH t ht) (hH s hs)

omit [DecidableEq V] [DecidableEq W] in
theorem K_zero (a b H : Chains V→ₗ[F] Chains W) : K a b H 0=0 := by
 funext s t
 simp [K,cross,linEval_zero_of]

omit [DecidableEq V] [DecidableEq W] in
theorem Lop_zero (H : Chains V→ₗ[F] Chains W) : Lop H (0 : Cochain W)=0 := by
 funext s t
 exact linEval_zero_of _ _ _ (by simp)

/-- The primitives for the difference of the pullbacks of a periodic sequence along homotopic maps.
-/
def homPrimitive (a b H : Chains V→ₗ[F] Chains W) (u : ℕ→Cochain W) (i : ℕ) : Cochain V :=
 K a b H (u i) + if i=0 then 0 else Lop H (u (i-1))

theorem homPrimitive_zero {a b H : Chains V→ₗ[F] Chains W}
 (ha : IsChainMap a) (hb : IsChainMap b)
 (hH : ∀ x, chainBd (H x)+H (chainBd x)=a x+b x)
 {U : Set (Finset V)} {T : Set (Finset W)}
 (haS : SupportsOn U T a) (hbS : SupportsOn U T b) (hHS : SupportsOn U T H)
 (u : ℕ→Cochain W) (h0 : EqOnFaces T (delta (u 0)) 0) :
 EqOnFaces U (delta (homPrimitive a b H u 0)) (pullback a (u 0)+pullback b (u 0)) := by
 intro s hs t ht
 have h := congrFun (congrFun (homotopy_K ha hb hH (u 0)) s) t
 have hk := K_eq_on haS hbS hHS h0 s hs t ht
 rw [K_zero] at hk
 change K a b H (delta (u 0)) s t=0 at hk
 simp only [Pi.add_apply,hk,add_zero] at h
 simpa [homPrimitive] using h

theorem homPrimitive_succ {a b H : Chains V→ₗ[F] Chains W}
 (ha : IsChainMap a) (hb : IsChainMap b)
 (hH : ∀ x, chainBd (H x)+H (chainBd x)=a x+b x)
 {U : Set (Finset V)} {T : Set (Finset W)}
 (haS : SupportsOn U T a) (hbS : SupportsOn U T b) (hHS : SupportsOn U T H)
 (u : ℕ→Cochain W) (d : ℕ) (h0 : EqOnFaces T (delta (u 0)) 0)
 (hper : ∀ i<d, EqOnFaces T (delta (u (i+1))) (norm (u i)))
 (i : ℕ) (hi : i<d) :
 EqOnFaces U (delta (homPrimitive a b H u (i+1))+norm (homPrimitive a b H u i))
     (pullback a (u (i+1))+pullback b (u (i+1))) := by
 intro s hs t ht
 have hk := congrFun (congrFun (homotopy_K ha hb hH (u (i+1))) s) t
 have hkEq := K_eq_on haS hbS hHS (hper i hi) s hs t ht
 have hl := congrFun (congrFun (homotopy_L hH (u i)) s) t
 simp only [Pi.add_apply] at hk hl
 rw [hkEq] at hk
 by_cases hz : i=0
 · subst i
   have hlEq := Lop_eq_on hHS h0 s hs t ht
   rw [Lop_zero] at hlEq
   change Lop H (delta (u 0)) s t=0 at hlEq
   rw [hlEq,add_zero] at hl
   have hw0 : homPrimitive a b H u 0=K a b H (u 0) := by simp [homPrimitive]
   have hw1 : homPrimitive a b H u 1=K a b H (u 1)+Lop H (u 0) := by simp [homPrimitive]
   rw [show 0+1=1 by decide,hw0,hw1,delta_add]
   -- use hl to remove delta Lop + norm K
   change (delta (K a b H (u 1)) s t+delta (Lop H (u 0)) s t) +
      norm (K a b H (u 0)) s t = _
   rw [add_assoc,hl]
   -- hl is delta Lop = norm K + K norm; sum with norm K cancels
   have hz' : norm (K a b H (u 0)) s t + K a b H (norm (u 0)) s t +
       norm (K a b H (u 0)) s t = K a b H (norm (u 0)) s t := by
     rw [show norm (K a b H (u 0)) s t + K a b H (norm (u 0)) s t + norm (K a b H (u 0)) s t =
        K a b H (norm (u 0)) s t+(norm (K a b H (u 0)) s t+norm (K a b H (u 0)) s t) by abel,
       sum_self_zmod2,add_zero]
   rw [hz',hk]
   rfl
 · have hi' : i-1<d := by omega
   have hper' : EqOnFaces T (delta (u i)) (norm (u (i-1))) := by
     simpa only [show i-1+1=i by omega] using hper (i-1) hi'
   have hlEq := Lop_eq_on hHS hper' s hs t ht
   rw [hlEq,← norm_Lop] at hl
   have hn : norm (K a b H (u i)+Lop H (u (i-1))) s t =
       norm (K a b H (u i)) s t+norm (Lop H (u (i-1))) s t := by
     simp only [norm,Pi.add_apply]; abel
   simp only [homPrimitive,Nat.succ_ne_zero,ite_eq_right hz,Nat.add_sub_cancel,
      delta_add,Pi.add_apply,hn]
   change (delta (K a b H (u (i+1))) s t+delta (Lop H (u i)) s t)+
      (norm (K a b H (u i)) s t+norm (Lop H (u (i-1))) s t)=_
   rw [show (delta (K a b H (u (i+1))) s t+delta (Lop H (u i)) s t)+
      (norm (K a b H (u i)) s t+norm (Lop H (u (i-1))) s t)=
      delta (K a b H (u (i+1))) s t+
      ((delta (Lop H (u i)) s t+norm (Lop H (u (i-1))) s t)+
          norm (K a b H (u i)) s t) by abel,hl]
   rw [show norm (K a b H (u i)) s t+K a b H (norm (u i)) s t+norm (K a b H (u i)) s t=
      K a b H (norm (u i)) s t+(norm (K a b H (u i)) s t+norm (K a b H (u i)) s t) by abel,
     sum_self_zmod2,add_zero,hk]

end TopComb.BorelDiagonal.Gram
