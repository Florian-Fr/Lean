module

public import TopComb.BorelDiagonal.JoinGram.Certificate

/-!
# Odd pairing of the top cycles of a join of three-point sets

Let the join `K` of `k + 1` disjoint three-point sets carry a periodic diagonal class `u` of length
`2k`. Pulled back along the tensor projection `joinP`, the cochain `u 0` vanishes on all pairs of
faces of total size less than `2k + 2` (`TopComb.BorelDiagonal.JoinGram.join_pullback_zero_below`),
and it takes the value `1` on the top chain of every pair certificate of length `2k + 1` that starts
with the least point of the first block (`TopComb.BorelDiagonal.JoinGram.join_projected_parity`). In
particular such a certificate exists (`TopComb.BorelDiagonal.JoinGram.triple_join_parity`).
-/

@[expose] public section

noncomputable section
open Finset Finsupp
open scoped BigOperators Classical
namespace TopComb.BorelDiagonal.JoinGram
open Gram Pair
variable {V : Type*} [LinearOrder V]

omit [LinearOrder V] in
theorem pEval_add_cochain (f g : Cochain V) (z : PairChains V) :
 pEval (f+g) z=pEval f z+pEval g z := by
 induction z using Finsupp.induction_linear with
 | zero => simp
 | add x y hx hy => simp only [map_add,hx,hy]; abel
 | single p r =>
   obtain ⟨s,t⟩ := p
   rw [←smul_single_one,←pe,map_smul,map_smul,map_smul,pEval_e,pEval_e,pEval_e]
   simp [mul_add]

omit [LinearOrder V] in
theorem shift_supported {K : Set (Finset V)} {r : ℕ} {a : Chains V→ₗ[F] Chains V}
 (h : Shift K r a) : SupportsOn K K a :=
 fun s hs t ht=>((chainGrade_iff _ _ _).mp (h s hs) t ht).1

theorem join_pullback_zero_below (L : List (Finset V)) (hp : L.Pairwise Disjoint)
 (hL : ∀ A∈L,A.Nonempty) (f : Cochain V) {n : ℕ} {z : PairChains V}
 (hz : PGood (blockJoin L) n z) (hn : n<2*L.length) :
 pEval (pullback (joinP L) f) z=0 := by
 rw [←show pEval (0 : Cochain V) z=0 by rw [pEval_zero]; rfl]
 apply pEval_congr
 intro p hp'
 have hh := hz p hp'
 have hs := blockJoin_dimension L _ hh.1
 have ht := blockJoin_dimension L _ hh.2.1
 have he : p.1.card<L.length ∨ p.2.card<L.length := by omega
 unfold pullback
 rcases he with h|h
 · rw [joinP_below L hp hL _ hh.1 h,map_zero,LinearMap.zero_apply]
   rfl
 · rw [joinP_below L hp hL _ hh.2.1 h,map_zero]
   rfl

/-- A rooted deleted-join certificate gives the odd top-cycle pairing
after the explicit tensor contraction, in every rank. -/
theorem join_projected_parity (A : Finset V) (L : List (Finset V)) (k : ℕ) (hk : 0<k)
 (hlen : (A::L).length=k+1) (hp : (A::L).Pairwise Disjoint)
 (hc : ∀ B∈A::L,B.card=3)
 {u : ℕ→Cochain V} (hu : DiagonalData (blockJoin (A::L)) u (2*k))
 (X : ℕ→PairChains V) (hX : PairCertificate (blockJoin (A::L)) (2*k+1) X)
 (hX0 : ∃ hA : A.Nonempty, X 0=pe {A.min' hA} ∅) :
 pEval (pullback (joinP (A::L)) (u 0)) (X (2*k+1))=1 := by
 obtain ⟨hA,hX0⟩ := hX0
 let K := blockJoin (A::L)
 let P := joinP (A::L)
 let H := joinH (A::L)
 let w := homPrimitive (LinearMap.id : Chains V→ₗ[F] Chains V) P H u
 have hL : ∀ B∈A::L,B.Nonempty := fun B hB=>card_pos.mp (by rw [hc B hB]; omega)
 have hshift := join_shift K (blockJoin_closed (A::L)) (A::L)
   (fun B hB=>blockH_shift hp hB)
 have hP : IsChainMap P := joinP_chain _
 have hH : ∀ x, chainBd (H x)+H (chainBd x)=(LinearMap.id : Chains V→ₗ[F] Chains V) x+P x :=
     joinP_homotopy _
 have hId : IsChainMap (LinearMap.id : Chains V→ₗ[F] Chains V) := fun _=>rfl
 have hIdS := shift_supported (shift_id K)
 have hPS := shift_supported hshift.1
 have hHS := shift_supported hshift.2
 have h0 := homPrimitive_zero hId hP hH hIdS hPS hHS u hu.2.1
 have hstep : ∀ i<2*k, EqOnFaces K (delta (w (i+1))+norm (w i))
       (u (i+1)+pullback P (u (i+1))) := by
   intro i hi
   have hh := homPrimitive_succ hId hP hH hIdS hPS hHS u (2*k) hu.2.1 hu.2.2.1 i hi
   intro s hs t ht
   have he := hh s hs t ht
   simpa [w,pullback] using he
 have hstart : pEval (norm (w 0)) (X (2*k))=pEval (pullback P (u 0)) (X (2*k+1)) := by
   have hh := pEval_eqOnFaces (pdeleted_good (hX.1 (2*k+1) (by omega))) h0
   have hrel := pEval_deleted_zero (hX.1 (2*k+1) (by omega)) (hu.1 0 (by omega))
   have hid : pullback (LinearMap.id : Chains V→ₗ[F] Chains V) (u 0)=u 0 := by
     funext s t; simp [pullback]
   rw [hid,pEval_add_cochain,hrel,zero_add] at hh
   rw [←pEval_norm,←hX.2.2 (2*k) (by omega),pEval_bd]
   -- w is definitionally the primitive.
   exact hh
 have hind : ∀ i≤2*k, pEval (norm (w i)) (X (2*k-i))=
      pEval (pullback P (u 0)) (X (2*k+1)) := by
   intro i
   induction i with
   | zero =>
     intro hi
     simpa using hstart
   | succ i ih =>
     intro hi
     have hpos : i<2*k := by omega
     have hdel := hX.1 (2*k-i) (by omega)
     have hh := pEval_eqOnFaces (pdeleted_good hdel) (hstep i hpos)
     have hrel := pEval_deleted_zero hdel (hu.1 (i+1) (by omega))
     have hpb : pEval (pullback P (u (i+1))) (X (2*k-i))=0 :=
       join_pullback_zero_below (A::L) hp hL _ (pdeleted_good hdel) (by rw [hlen]; omega)
     rw [pEval_add_cochain,pEval_add_cochain,hrel,hpb,zero_add] at hh
     have he := congrArg (fun x : F=>x+pEval (norm (w i)) (X (2*k-i))) hh
     rw [add_assoc,sum_self_zmod2,add_zero,zero_add,←pEval_bd] at he
     have hrec := hX.2.2 (2*k-(i+1)) (by omega)
     rw [show 2*k-(i+1)+1=2*k-i by omega] at hrec
     rw [hrec,pEval_norm] at he
     exact he.trans (ih (by omega))
 have hfinal := hind (2*k) (by omega)
 rw [Nat.sub_self,hX0,pEval_e] at hfinal
 have hv : ({A.min' hA}:Finset V)∈K :=
   join_left (blockJoin_empty L) (discrete_vertex (min'_mem _ _))
 have hdiag := hu.2.2.2 (A.min' hA) hv
 have hnorm : norm (w (2*k)) {A.min' hA} ∅=1 := by
   simp only [norm,w,homPrimitive,Pi.add_apply,show 2*k≠0 by omega]
   change (linEval (u (2*k)) (H (e {A.min' hA})) (e ∅)+
     linEval (u (2*k)) (P (e {A.min' hA})) (H (e ∅))+
     linEval (u (2*k-1)) (H (e ∅)) (H (e {A.min' hA})))+
     (linEval (u (2*k)) (H (e ∅)) (e {A.min' hA})+
     linEval (u (2*k)) (P (e ∅)) (H (e {A.min' hA}))+
     linEval (u (2*k-1)) (H (e {A.min' hA})) (H (e ∅)))=1
   change (linEval _ (joinH (A::L) (e {A.min' hA})) _+linEval _ (joinP (A::L) (e {A.min' hA})) _+
        linEval _ _ (joinH (A::L) (e {A.min' hA})))+_ = _
   simp only [H,P,joinH_empty_root A L hA,joinH_root_zero A L hA,joinP_root_zero A L hA,
      joinP_empty_zero A L hA,map_zero,LinearMap.zero_apply,zero_add,add_zero,linEval_e,hdiag]
 rw [hnorm] at hfinal
 exact hfinal.symm

/-- For the join of k+1 disjoint triples, construct a rooted certificate
and show its actual projected top-cycle pairing is odd. -/
theorem triple_join_parity (A : Finset V) (L : List (Finset V)) (k : ℕ) (hk : 0<k)
 (hlen : (A::L).length=k+1) (hp : (A::L).Pairwise Disjoint)
 (hc : ∀ B∈A::L,B.card=3) {u : ℕ→Cochain V}
 (hu : DiagonalData (blockJoin (A::L)) u (2*k)) :
 ∃ X, PairCertificate (blockJoin (A::L)) (2*k+1) X ∧
       pEval (pullback (joinP (A::L)) (u 0)) (X (2*k+1))=1 := by
 have hA : A.Nonempty := card_pos.mp (by rw [hc A (by simp)]; omega)
 obtain ⟨X,hX,hX0⟩ := rooted_block_certificate A L hp hc (A.min' hA) (min'_mem _ _)
 rw [hlen,show 2*(k+1)-1=2*k+1 by omega] at hX
 exact ⟨X,hX,join_projected_parity A L k hk hlen hp hc hu X hX ⟨hA,hX0⟩⟩

end TopComb.BorelDiagonal.JoinGram
