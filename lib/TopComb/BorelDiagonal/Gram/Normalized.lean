module

public import TopComb.BorelDiagonal.Gram.Projected

/-!
# The cone-projected diagonal differs from the alternating cochain by a symmetric coboundary

The chain homotopy from the identity to the cone projection gives primitives `conePrimitive` for the
difference between a graded periodic diagonal class `u` of length `2k` on the complete `k`-skeleton
and its cone-projected pullback. Corrected by the cocycle `mixed v k u` and the alternating cochains
`altGrade`, they form a periodic coboundary sequence on the deleted pairs whose only nonzero
component is its bottom one (`TopComb.BorelDiagonal.Gram.corrected_bottom`,
`TopComb.BorelDiagonal.Gram.corrected_step`). By symmetric descent:

*  `TopComb.BorelDiagonal.Gram.projection_parity`: the degree-`0` cone-projected cochain plus the
  symmetrization of `altGrade (2k)` is the coboundary of a symmetric cochain on the deleted pairs of
  the complete `k`-skeleton.
-/

@[expose] public section

noncomputable section
open Finset Finsupp
open scoped BigOperators Classical
namespace TopComb.BorelDiagonal.Gram
variable {V : Type*} [LinearOrder V]

/-- The primitives relating a periodic sequence and its pullback along the cone projection. -/
def conePrimitive (v : V) (k : ℕ) (u : ℕ→Cochain V) (i : ℕ) : Cochain V :=
 homPrimitive LinearMap.id (coneProjection v k) (truncatedCone v k) u i

theorem conePrimitive_zero (v : V) (k : ℕ) {u : ℕ→Cochain V}
 (hu : PartialLift (skeleton k) (2*k) (2*k) u) :
 EqDeleted (skeleton k) (delta (conePrimitive v k u 0)) (projected v k u 0) := by
 have hi : IsChainMap (LinearMap.id : Chains V→ₗ[F] Chains V) := fun _=>rfl
 have his : SupportsOn (skeleton k) (skeleton k) (LinearMap.id : Chains V→ₗ[F] Chains V) := by
   intro s hs t ht
   exact ((chainGrade_iff _ _ _).mp (chainGrade_e _ s.card s hs rfl) t ht).1
 intro s hs t ht hd
 have he := homPrimitive_zero hi (coneProjection_chainMap v k) (coneProjection_homotopy v k)
    his (skeleton_supported_projection v k) (skeleton_supported_cone v k) u hu.2.1 s hs t ht
 change delta (conePrimitive v k u 0) s t = pullback LinearMap.id (u 0) s t + projected v k u 0 s t
     at he
 rw [show pullback (LinearMap.id : Chains V→ₗ[F] Chains V) (u 0) s t=u 0 s t by simp [pullback],
     (hu.1 0 (by omega)).1 s hs t ht hd,zero_add] at he
 exact he

theorem conePrimitive_step (v : V) (k : ℕ) {u : ℕ→Cochain V}
 (hu : PartialLift (skeleton k) (2*k) (2*k) u) {i : ℕ} (hi : i<2*k) :
 EqDeleted (skeleton k) (delta (conePrimitive v k u (i+1))+norm (conePrimitive v k u i))
    (projected v k u (i+1)) := by
 have hid : IsChainMap (LinearMap.id : Chains V→ₗ[F] Chains V) := fun _=>rfl
 have his : SupportsOn (skeleton k) (skeleton k) (LinearMap.id : Chains V→ₗ[F] Chains V) := by
   intro s hs t ht
   exact ((chainGrade_iff _ _ _).mp (chainGrade_e _ s.card s hs rfl) t ht).1
 intro s hs t ht hd
 have he := homPrimitive_succ hid (coneProjection_chainMap v k) (coneProjection_homotopy v k)
    his (skeleton_supported_projection v k) (skeleton_supported_cone v k) u (2*k) hu.2.1 hu.2.2 i hi
        s hs t ht
 change (delta (conePrimitive v k u (i+1))+norm (conePrimitive v k u i)) s t =
    pullback LinearMap.id (u (i+1)) s t+projected v k u (i+1) s t at he
 rw [show pullback (LinearMap.id : Chains V→ₗ[F] Chains V) (u (i+1)) s t=u (i+1) s t by
     simp [pullback],
     (hu.1 (i+1) (by omega)).1 s hs t ht hd,zero_add] at he
 exact he

theorem conePrimitive_empty (v : V) (k : ℕ) {u : ℕ→Cochain V}
 (hu : PartialLift (skeleton k) (2*k) (2*k) u) {i : ℕ} (hi : i≤2*k) (s t : Finset V)
 (hs : s∈skeleton k) (ht : t∈skeleton k) (h : s=∅ ∨ t=∅) :
 conePrimitive v k u i s t=0 := by
 have htr : truncatedCone v k (e ∅)=0 := by simp
 have hproj : coneProjection v k (e ∅)=e ∅ := coneProjection_empty v k
 have hE : e (∅ : Finset V)∈chainGrade (skeleton k) 0 :=
   chainGrade_e _ _ _ (skeleton_empty k) (by simp)
 have hf := (hu.1 i hi).1
 rcases h with rfl|rfl
 · have hK : K (LinearMap.id : Chains V→ₗ[F] Chains V) (coneProjection v k) (truncatedCone v k)
             (u i) ∅ t=0 := by
     simp only [K,Pi.add_apply,cross,LinearMap.id_apply,htr,hproj,map_zero,LinearMap.zero_apply,
       zero_add]
     exact grade_eval_empty hf hE (skeleton_grade v k t ht)
   have hL : Lop (truncatedCone v k) (u (i-1)) ∅ t=0 := by simp [Lop,htr]
   simp only [conePrimitive,homPrimitive,Pi.add_apply,hK,zero_add]
   by_cases hi' : i=0 <;> simp [hi',hL]
 · have hK : K (LinearMap.id : Chains V→ₗ[F] Chains V) (coneProjection v k) (truncatedCone v k)
             (u i) s ∅=0 := by
     simp only [K,Pi.add_apply,cross,LinearMap.id_apply,htr,map_zero,add_zero]
     exact grade_eval_empty_right hf (skeleton_grade v k s hs) hE
   have hL : Lop (truncatedCone v k) (u (i-1)) s ∅=0 := by simp [Lop,htr]
   simp only [conePrimitive,homPrimitive,Pi.add_apply,hK,zero_add]
   by_cases hi' : i=0 <;> simp [hi',hL]

theorem conePrimitive_last (v : V) (k : ℕ) (hk : 0<k) {u : ℕ→Cochain V}
 (hu : PartialLift (skeleton k) (2*k) (2*k) u) :
 EqOnFaces (skeleton k) (conePrimitive v k u (2*k)) 0 := by
 intro s hs t ht
 by_cases h : s=∅ ∨ t=∅
 · exact conePrimitive_empty v k hu (by omega) s t hs ht h
 have hs' : 0<s.card := by rw [card_pos,nonempty_iff_ne_empty]; tauto
 have ht' : 0<t.card := by rw [card_pos,nonempty_iff_ne_empty]; tauto
 have hf := (hu.1 (2*k) (by omega)).2
 have hf' := (hu.1 (2*k-1) (by omega)).2
 have hK1 := grade_eval_zero hf (skeleton_grade v k s hs) (chainGrade_e _ _ t ht rfl)
       (by omega : s.card+1+t.card≠2*k-2*k+2)
 have hK2 := grade_eval_zero hf (skeleton_projection_grade v k s hs) (skeleton_grade v k t ht)
       (by omega : s.card+(t.card+1)≠2*k-2*k+2)
 have hL := grade_eval_zero hf' (skeleton_grade v k t ht) (skeleton_grade v k s hs)
       (by omega : t.card+1+(s.card+1)≠2*k-(2*k-1)+2)
 simp only [conePrimitive,homPrimitive,K,Lop,cross,Pi.add_apply,LinearMap.id_apply,
     ite_eq_right (show 2*k≠0 by omega),hK1,hK2,hL,add_zero]
 rfl

/-- The restriction of a cochain to the pairs of faces of `U`. -/
def clip (U : Set (Finset V)) (f : Cochain V) : Cochain V := fun s t=>
 if s∈U ∧ t∈U then f s t else 0

omit [LinearOrder V] in
theorem clip_eq (U : Set (Finset V)) (f : Cochain V) :
 EqOnFaces U (clip U f) f := by intro s hs t ht; simp [clip,hs,ht]

theorem clip_empty (v : V) (k : ℕ) {u : ℕ→Cochain V}
 (hu : PartialLift (skeleton k) (2*k) (2*k) u) {i : ℕ} (hi : i≤2*k) :
 EmptyZero (clip (skeleton k) (conePrimitive v k u i)) := by
 constructor
 · intro s
   by_cases hs : s∈skeleton k
   · rw [clip_eq _ _ s hs ∅ (skeleton_empty k),conePrimitive_empty v k hu hi s ∅ hs (skeleton_empty
         k) (Or.inr rfl)]
   · simp [clip,hs]
 · intro t
   by_cases ht : t∈skeleton k
   · rw [clip_eq _ _ ∅ (skeleton_empty k) t ht,conePrimitive_empty v k hu hi ∅ t (skeleton_empty k)
         ht (Or.inl rfl)]
   · simp [clip,ht]

/-- The cone primitives corrected by the mixed cocycle and the alternating cochains. -/
def corrected (v : V) (k : ℕ) (u : ℕ→Cochain V) (i : ℕ) : Cochain V :=
 clip (skeleton k) (conePrimitive v k u i) +
 (if i+1=k then mixed v k u else 0) +
 (if i<2*k then altGrade (2*k-1-i) else 0)

theorem corrected_empty (v : V) (k : ℕ) {u : ℕ→Cochain V}
 (hu : PartialLift (skeleton k) (2*k) (2*k) u) {i : ℕ} (hi : i≤2*k) :
 EmptyZero (corrected v k u i) := by
 unfold corrected
 apply add_empty
 · apply add_empty (clip_empty v k hu hi)
   split_ifs
   · exact mixed_empty v k u
   · exact ⟨fun _=>rfl,fun _=>rfl⟩
 · split_ifs
   · exact altGrade_empty _
   · exact ⟨fun _=>rfl,fun _=>rfl⟩

theorem corrected_bottom (v : V) (k : ℕ) (hk : 0<k) {u : ℕ→Cochain V}
 (hu : PartialLift (skeleton k) (2*k) (2*k) u) :
 EqDeleted (skeleton k) (delta (corrected v k u 0))
    (projected v k u 0+norm (altGrade (2*k))) := by
 intro s hs t ht hd
 have hclip := delta_eqOnFaces (skeleton_closed k) (clip_eq _ (conePrimitive v k u 0)) s hs t ht
 have h0 := conePrimitive_zero v k hu s hs t ht hd
 have ha := altGrade_delta (skeleton k) (2*k-1) s hs t ht hd
 rw [show 2*k-1+1=2*k by omega] at ha
 have hm : delta (if 0+1=k then mixed v k u else 0) s t=0 := by
   split_ifs
   · exact mixed_closed v k u s hs t ht
   · rw [delta_zero]; rfl
 unfold corrected
 simp only [delta_add,Pi.add_apply,ite_eq_left (show 0<2*k by
     omega),Nat.sub_zero,hclip,h0,hm,add_zero,ha]

theorem corrected_step (v : V) (k : ℕ) (hk : 0<k) {u : ℕ→Cochain V}
 (hu : PartialLift (skeleton k) (2*k) (2*k) u)
 (hdiag : DiagonalData (skeleton k) u (2*k)) {i : ℕ} (hi : i<2*k) :
 EqDeleted (skeleton k) (delta (corrected v k u (i+1))+norm (corrected v k u i)) 0 := by
 intro s hs t ht hd
 have hdclip := delta_eqOnFaces (skeleton_closed k) (clip_eq _ (conePrimitive v k u (i+1))) s hs t
     ht
 have hnclip := norm_eqOnFaces (clip_eq _ (conePrimitive v k u i)) s hs t ht
 have he := conePrimitive_step v k hu hi s hs t ht hd
 have hm : delta (if i+1+1=k then mixed v k u else 0) s t=0 := by
   split_ifs
   · exact mixed_closed v k u s hs t ht
   · rw [delta_zero]; rfl
 unfold corrected
 simp only [delta_add,norm_add,Pi.add_apply,hdclip,hnclip,hm,add_zero,
    ite_eq_left hi]
 rw [show (delta (conePrimitive v k u (i+1)) s t+
     delta (if i+1<2*k then altGrade (2*k-1-(i+1)) else 0) s t)+
    (norm (conePrimitive v k u i) s t+
      norm (if i+1=k then mixed v k u else 0) s t+
      norm (altGrade (2*k-1-i)) s t)=
    (delta (conePrimitive v k u (i+1)) s t+norm (conePrimitive v k u i) s t)+
     norm (if i+1=k then mixed v k u else 0) s t+
     (delta (if i+1<2*k then altGrade (2*k-1-(i+1)) else 0) s t+
      norm (altGrade (2*k-1-i)) s t) by abel]
 change (_+_)+_=0
 have he' : delta (conePrimitive v k u (i+1)) s t+norm (conePrimitive v k u i) s t =
       projected v k u (i+1) s t := he
 rw [he']
 by_cases hlast : i+1=2*k
 · have hne : i+1≠k := by omega
   simp only [ite_eq_right hne,norm_zero,Pi.zero_apply,add_zero,
     ite_eq_right (by omega : ¬i+1<2*k),delta_zero,zero_add,show 2*k-1-i=0 by omega]
   rw [hlast,projected_top_period v k hk hu hdiag s hs t ht]
   change (if s.card=1 ∧ t.card=1 then 1 else 0)+norm (altGrade 0) s t=0
   by_cases hv : s.card=1 ∧ t.card=1
   · rw [ite_eq_left hv,altGrade_zero_norm s t hv.1 hv.2 hd,sum_self_zmod2]
   · rw [ite_eq_right hv]
     have hs0 : s.card+t.card≠2 ∨ s.card=0 ∨ t.card=0 := by omega
     rcases hs0 with hst|hst|hst
     · simp [norm,altGrade,hst,show t.card+s.card≠2 by omega]
     · rw [card_eq_zero.mp hst]
       simp [norm,(altGrade_empty (V:=V) 0).1,(altGrade_empty (V:=V) 0).2]
     · rw [card_eq_zero.mp hst]
       simp [norm,(altGrade_empty (V:=V) 0).1,(altGrade_empty (V:=V) 0).2]
 · have ha := altGrade_delta (skeleton k) (2*k-1-(i+1)) s hs t ht hd
   rw [show 2*k-1-(i+1)+1=2*k-1-i by omega] at ha
   rw [ite_eq_left (by omega : i+1<2*k),ha,sum_self_zmod2,add_zero]
   by_cases hm' : i+1=k
   · rw [ite_eq_left hm',hm',projected_mixed v k hk hu s hs t ht,sum_self_zmod2]
   · rw [ite_eq_right hm',norm_zero,show (0 : Cochain V) s t=0 by rfl,add_zero]
     exact projected_sparse v k hk hu (by omega) s t hs ht (by omega)

theorem corrected_last_zero (v : V) (k : ℕ) (hk : 0<k) {u : ℕ→Cochain V}
 (hu : PartialLift (skeleton k) (2*k) (2*k) u) :
 EqOnFaces (skeleton k) (corrected v k u (2*k)) 0 := by
 intro s hs t ht
 simp [corrected,clip_eq _ _ s hs t ht,conePrimitive_last v k hk hu s hs t ht,
     show 2*k+1≠k by omega]

/-- Abstract local parity of the top-cycle Gram form. The difference of its
projected cochain and the explicit alternating Euler cochain is an ordinary
symmetric coboundary on the actual deleted product of the complete skeleton. -/
theorem projection_parity (v : V) (k : ℕ) (hk : 0<k) {u : ℕ→Cochain V}
 (hu : PartialLift (skeleton k) (2*k) (2*k) u) (hdiag : DiagonalData (skeleton k) u (2*k)) :
 ∃ p, EmptyZero p ∧ EqDeleted (skeleton k) (norm p) 0 ∧
   EqDeleted (skeleton k) (delta p) (projected v k u 0+norm (altGrade (2*k))) := by
 apply periodic_descent (skeleton k) (skeleton_closed k) (2*k-1) (corrected v k u)
 · intro i hi; exact corrected_empty v k hu (by omega)
 · exact corrected_bottom v k hk hu
 · intro i hi; exact corrected_step v k hk hu hdiag (by omega)
 · intro s hs t ht hd
   have h := corrected_step v k hk hu hdiag (i:=2*k-1) (by omega) s hs t ht hd
   rw [show 2*k-1+1=2*k by omega] at h
   have hδ := delta_eqOnFaces (skeleton_closed k) (corrected_last_zero v k hk hu) s hs t ht
   rw [delta_zero] at hδ
   change delta (corrected v k u (2*k)) s t=0 at hδ
   simpa only [Pi.add_apply,hδ,zero_add] using h

end TopComb.BorelDiagonal.Gram
