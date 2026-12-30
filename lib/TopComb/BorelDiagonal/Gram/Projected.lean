module

public import TopComb.BorelDiagonal.Gram.Cone
public import TopComb.BorelDiagonal.Gram.Descent
public import TopComb.BorelDiagonal.Gram.AltGrade

/-!
# Periodic classes pulled back along a cone projection

Let `u` be a graded periodic diagonal class of length `2k` on the complete `k`-skeleton. Its
pullback `projected v k u` along the cone projection `coneProjection v k` is concentrated in three
places (`TopComb.BorelDiagonal.Gram.projected_sparse`): on pairs of top faces in degree `0`, on
pairs of a top face and a vertex in degree `k`, and on pairs of vertices in degree `2k`. In degree
`k` it is the symmetrization of an explicit cocycle `mixed v k u`
(`TopComb.BorelDiagonal.Gram.projected_mixed`), and in degree `2k` it is `1` on every pair of
vertices (`TopComb.BorelDiagonal.Gram.projected_top_period`).
-/

@[expose] public section

noncomputable section
open Finset Finsupp
open scoped BigOperators Classical
namespace TopComb.BorelDiagonal.Gram
variable {V : Type*} [LinearOrder V]

omit [LinearOrder V] in
theorem grade_eval_zero {U : Set (Finset V)} {f : Cochain V} {q n m : ℕ}
 (hf : DegreeOn U q f) {x y : Chains V}
 (hx : x∈chainGrade U n) (hy : y∈chainGrade U m) (hm : n+m≠q+2) :
 linEval f x y=0 := by
 apply linEval_zero_of
 intro s hs t ht
 have h1 := (chainGrade_iff U n x).mp hx s hs
 have h2 := (chainGrade_iff U m y).mp hy t ht
 exact hf _ h1.1 _ h2.1 (by rwa [h1.2,h2.2])

omit [LinearOrder V] in
theorem grade_eval_empty {U : Set (Finset V)} {f : Cochain V} (hf : RelativeOn U f)
 {x y : Chains V} {n : ℕ} (hx : x∈chainGrade U 0) (hy : y∈chainGrade U n) :
 linEval f x y=0 := by
 apply linEval_zero_of
 intro s hs t ht
 have h1 := (chainGrade_iff U 0 x).mp hx s hs
 have h2 := (chainGrade_iff U n y).mp hy t ht
 exact hf _ h1.1 _ h2.1 (by rw [card_eq_zero.mp h1.2]; simp)

omit [LinearOrder V] in
theorem grade_eval_empty_right {U : Set (Finset V)} {f : Cochain V} (hf : RelativeOn U f)
 {x y : Chains V} {n : ℕ} (hx : x∈chainGrade U n) (hy : y∈chainGrade U 0) :
 linEval f x y=0 := by
 apply linEval_zero_of
 intro s hs t ht
 have h1 := (chainGrade_iff U n x).mp hx s hs
 have h2 := (chainGrade_iff U 0 y).mp hy t ht
 exact hf _ h1.1 _ h2.1 (by rw [card_eq_zero.mp h2.2]; simp)

/-- The pullback of a periodic sequence along the cone projection. -/
def projected (v : V) (k : ℕ) (u : ℕ→Cochain V) (i : ℕ) : Cochain V :=
 pullback (coneProjection v k) (u i)

theorem projected_empty (v : V) (k : ℕ) {u : ℕ→Cochain V} {i : ℕ}
 (hu : RelativeOn (skeleton k) (u i)) (s t : Finset V)
 (hs : s∈skeleton k) (ht : t∈skeleton k) (he : s.card=0 ∨ t.card=0) :
 projected v k u i s t=0 := by
 unfold projected pullback
 rcases he with h|h
 · exact grade_eval_empty hu (h ▸ skeleton_projection_grade v k s hs) (skeleton_projection_grade v k
       t ht)
 · exact grade_eval_empty_right hu (skeleton_projection_grade v k s hs) (h ▸
       skeleton_projection_grade v k t ht)

theorem projected_sparse (v : V) (k : ℕ) {u : ℕ→Cochain V} (hk : 0<k)
 (hu : PartialLift (skeleton k) (2*k) (2*k) u) {i : ℕ} (hi : i≤2*k)
 (s t : Finset V) (hs : s∈skeleton k) (ht : t∈skeleton k)
 (h : ¬((i=0 ∧ s.card=k+1 ∧ t.card=k+1) ∨
        (i=k ∧ ((s.card=k+1 ∧ t.card=1) ∨ (s.card=1 ∧ t.card=k+1))) ∨
        (i=2*k ∧ s.card=1 ∧ t.card=1))) :
 projected v k u i s t=0 := by
 by_cases he : s.card=0 ∨ t.card=0
 · exact projected_empty v k (hu.1 i hi).1 s t hs ht he
 by_cases hs' : 2≤s.card ∧ s.card≤k
 · unfold projected pullback
   rw [coneProjection_lower v k s hs'.1 hs'.2,map_zero,LinearMap.zero_apply]
 by_cases ht' : 2≤t.card ∧ t.card≤k
 · unfold projected pullback
   rw [coneProjection_lower v k t ht'.1 ht'.2,map_zero]
 have hsB : s.card≤k+1 := hs
 have htB : t.card≤k+1 := ht
 have hneq : s.card+t.card≠2*k-i+2 := by omega
 exact grade_eval_zero (hu.1 i hi).2 (skeleton_projection_grade v k s hs)
    (skeleton_projection_grade v k t ht) hneq

/-- The cocycle whose symmetrization is the cone-projected cochain in degree `k`. -/
def mixed (v : V) (k : ℕ) (u : ℕ→Cochain V) : Cochain V := fun s t=>
 if s.card=k+1 ∧ t.card=1 then linEval (u k) (coneProjection v k (e s)) (e {v}) else 0

theorem mixed_empty (v : V) (k : ℕ) (u : ℕ→Cochain V) :
 EmptyZero (mixed v k u) := by
 constructor <;> intro s <;> simp [mixed]

theorem mixed_closed (v : V) (k : ℕ) (u : ℕ→Cochain V) :
 EqOnFaces (skeleton k) (delta (mixed v k u)) 0 := by
 intro s hs t ht
 have hsB : s.card≤k+1 := hs
 have h1 (x : V) (hx : x∈s) : mixed v k u (s.erase x) t=0 := by
   have hc : 0<s.card := card_pos.mpr ⟨x,hx⟩
   unfold mixed
   rw [ite_eq_right (by rw [card_erase_of_mem hx]; omega)]
 unfold delta
 rw [sum_congr rfl h1,sum_const_zero,zero_add]
 by_cases ht2 : t.card=2
 · have h2 (y : V) (hy : y∈t) :
      mixed v k u s (t.erase y)=if s.card=k+1 then linEval (u k) (coneProjection v k (e s)) (e {v})
          else 0 := by
      simp [mixed,card_erase_of_mem hy,ht2]
   rw [sum_congr rfl h2,sum_const,ht2,two_nsmul,sum_self_zmod2]
   rfl
 · have h2 (y : V) (hy : y∈t) : mixed v k u s (t.erase y)=0 := by
     unfold mixed
     have hc : 0<t.card := card_pos.mpr ⟨y,hy⟩
     rw [ite_eq_right (by rw [card_erase_of_mem hy]; omega)]
   rw [sum_congr rfl h2,sum_const_zero]
   rfl

theorem projected_mixed (v : V) (k : ℕ) (hk : 0<k) {u : ℕ→Cochain V}
 (hu : PartialLift (skeleton k) (2*k) (2*k) u) :
 EqOnFaces (skeleton k) (projected v k u k) (norm (mixed v k u)) := by
 intro s hs t ht
 by_cases hst : s.card=k+1 ∧ t.card=1
 · obtain ⟨a,rfl⟩ := card_eq_one.mp hst.2
   unfold projected pullback norm mixed
   rw [coneProjection_vertex v a k hk]
   simp [hst.1,show k≠0 by omega]
 by_cases hts : t.card=k+1 ∧ s.card=1
 · obtain ⟨a,rfl⟩ := card_eq_one.mp hts.2
   let z := coneProjection v k (e t)
   have hzc : z∈cycles (skeleton k) k := coneProjection_top_cycle v k hk t hts.1
   have hv : ({v} : Finset V)∈skeleton k := by simp [skeleton]
   have he := eval_on_eq (skeleton k) (hu.2.2 k (by omega)) z (e {v})
       (cycle_support ⟨z,hzc⟩) (fun s hs=>((chainGrade_iff _ _ _).mp (chainGrade_e _ 1 {v} hv (by
           simp)) s hs).1)
   rw [linEval_delta,linEval_norm,show chainBd z=0 from hzc.2,map_zero,LinearMap.zero_apply,
      zero_add,chainBd_e,sum_singleton,erase_singleton] at he
   have hz := grade_eval_empty_right (hu.1 (k+1) (by omega)).1 hzc.1
                  (chainGrade_e _ 0 ∅ (skeleton_empty k) (by simp))
   rw [hz] at he
   have hsym : linEval (u k) (e {v}) z=linEval (u k) z (e {v}) := by
     have h := congrArg (fun a : F=>a+linEval (u k) z (e {v})) he
     rw [zero_add,show linEval (u k) z (e {v})+linEval (u k) (e {v}) z+linEval (u k) z (e {v})=
          (linEval (u k) z (e {v})+linEval (u k) z (e {v}))+linEval (u k) (e {v}) z by
              abel,sum_self_zmod2,zero_add] at h
     exact h.symm
   unfold projected pullback norm mixed
   rw [coneProjection_vertex v a k hk]
   simp only [card_singleton,show 1≠k+1 by
       omega,false_and,ite_false,hts.1,and_self,ite_true,zero_add]
   exact hsym
 · rw [projected_sparse v k hk hu (by omega) s t hs ht (by omega)]
   simp [norm,mixed,hst,hts]

theorem projected_top_period (v : V) (k : ℕ) (hk : 0<k) {u : ℕ→Cochain V}
 (hu : PartialLift (skeleton k) (2*k) (2*k) u)
 (hdiag : DiagonalData (skeleton k) u (2*k)) :
 EqOnFaces (skeleton k) (projected v k u (2*k))
   (fun s t=>if s.card=1 ∧ t.card=1 then 1 else 0) := by
 intro s hs t ht
 by_cases hst : s.card=1 ∧ t.card=1
 · obtain ⟨a,rfl⟩ := card_eq_one.mp hst.1
   obtain ⟨b,rfl⟩ := card_eq_one.mp hst.2
   unfold projected pullback
   rw [coneProjection_vertex v a k hk,coneProjection_vertex v b k hk,linEval_e,
       hdiag.2.2.2 v (by simp [skeleton])]
   simp
 · change projected v k u (2*k) s t = (if s.card=1 ∧ t.card=1 then 1 else 0)
   rw [ite_eq_right hst]
   exact projected_sparse v k hk hu (by omega) s t hs ht (by omega)

end TopComb.BorelDiagonal.Gram
