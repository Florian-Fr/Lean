module

public import TopComb.BorelDiagonal.JoinGram.Parity

/-!
# Explicit certificates for joins of three-point sets

A `Triple` is a three-point set with its least point `root` and two further points. Each triple has
an explicit certificate of length `1` (`TopComb.BorelDiagonal.JoinGram.Triple.cert_valid`), and the
joins of these certificates are explicit certificates `explicitCert` for joins of disjoint triples
(`TopComb.BorelDiagonal.JoinGram.explicitCert_valid`), whose top chain `explicitHalf` is the join of
the symmetrized top chains of all triples but the last with the top chain of the last. The
pulled-back diagonal cocycle takes the value `1` on it
(`TopComb.BorelDiagonal.JoinGram.triple_explicit_parity`).
-/

@[expose] public section

noncomputable section
open Finset Finsupp
open scoped BigOperators Classical
namespace TopComb.BorelDiagonal.JoinGram
open Gram Pair
variable {V : Type*} [LinearOrder V]

/-- A three-point set given by its least point `root` and two further points. -/
structure Triple (V : Type*) [LinearOrder V] where
 /-- The least point. -/
 root : V
 /-- The second point. -/
 left : V
 /-- The third point. -/
 right : V
 /-- The second point differs from the root. -/
 left_ne : left≠root
 /-- The third point differs from the root. -/
 right_ne : right≠root
 /-- The second and third points differ. -/
 distinct : right≠left
 /-- The root is at most the second point. -/
 root_le_left : root≤left
 /-- The root is at most the third point. -/
 root_le_right : root≤right

/-- The three points of a triple. -/
def Triple.labels (A : Triple V) : Finset V := {A.root,A.left,A.right}

theorem Triple.card (A : Triple V) : A.labels.card=3 := by
 simp [Triple.labels,Ne.symm A.left_ne,Ne.symm A.right_ne,Ne.symm A.distinct]

theorem Triple.root_mem (A : Triple V) : A.root∈A.labels := by simp [Triple.labels]

theorem Triple.root_min (A : Triple V) (h : A.labels.Nonempty) :
 A.labels.min' h=A.root := by
 apply le_antisymm (min'_le _ _ A.root_mem)
 apply le_min'
 intro x hx
 simp only [Triple.labels,mem_insert,mem_singleton] at hx
 rcases hx with rfl|rfl|rfl
 · exact le_rfl
 · exact A.root_le_left
 · exact A.root_le_right

/-- The top chain of the certificate of a triple: three of the six ordered pairs of distinct points.
-/
def Triple.half (A : Triple V) : PairChains V :=
 pe {A.root} {A.left}+pe {A.right} {A.left}+pe {A.right} {A.root}

/-- The certificate of length `1` of a triple. -/
def Triple.cert (A : Triple V) (j : ℕ) : PairChains V :=
 if j=0 then pe {A.root} ∅ else A.half

theorem Triple.cert_valid (A : Triple V) : PairCertificate (DiscreteK A.labels) 1 A.cert := by
 have ha := A.root_mem
 have hb : A.left∈A.labels := by simp [Triple.labels]
 have hc : A.right∈A.labels := by simp [Triple.labels]
 refine ⟨?_,?_,?_⟩
 · intro j hj
   rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
   · simp only [Triple.cert,ite_true]
     exact psupp_e ⟨discrete_vertex ha,discrete_empty _,by simp,by simp⟩
   · simp only [Triple.cert,ite_eq_right (show (1:ℕ)≠0 by decide),Triple.half]
     exact psupp_add (psupp_add
       (psupp_e ⟨discrete_vertex ha,discrete_vertex hb,by simp,by simp [A.left_ne.symm]⟩)
       (psupp_e ⟨discrete_vertex hc,discrete_vertex hb,by simp,by simp [A.distinct]⟩))
       (psupp_e ⟨discrete_vertex hc,discrete_vertex ha,by simp,by simp [A.right_ne]⟩)
 · simp [Triple.cert,pBd_e]
 · intro j hj
   have h : j=0 := by omega
   subst j
   simp only [Triple.cert,ite_eq_right (show (0+1:ℕ)≠0 by
       decide),ite_true,Triple.half,map_add,pBd_e,
     sum_singleton,erase_singleton,pNorm_e]
   calc
      _ = (pe {A.root} ∅+pe ∅ {A.root})+
          ((pe ∅ {A.left}+pe ∅ {A.left})+(pe {A.right} ∅+pe {A.right} ∅)) := by abel
      _ = _ := by rw [pair_add_self,pair_add_self,add_zero,add_zero]

/-- The three-point sets of a list of triples. -/
def blocks (L : List (Triple V)) : List (Finset V) := L.map Triple.labels

/-- The join of the certificates of a list of triples. -/
def explicitCert : List (Triple V) → ℕ→PairChains V
 | [] => 0
 | [A] => A.cert
 | A::B::L => joinCertificate 1 A.cert (explicitCert (B::L))

/-- The top chain of the joined certificate of a list of triples. -/
def explicitHalf : List (Triple V) → PairChains V
 | [] => pe ∅ ∅
 | [A] => A.half
 | A::B::L => pJoin (pNorm A.half) (explicitHalf (B::L))

theorem blocks_length (L : List (Triple V)) : (blocks L).length=L.length := by simp [blocks]

theorem blocks_card (L : List (Triple V)) : ∀ A∈blocks L,A.card=3 := by
 intro A hA
 obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hA
 exact B.card

theorem explicitCert_valid (L : List (Triple V)) (hn : L≠[]) (hp : (blocks L).Pairwise Disjoint) :
 PairCertificate (blockJoin (blocks L)) (2*L.length-1) (explicitCert L) := by
 induction L with
 | nil => exact (hn rfl).elim
 | cons A L ih =>
   cases L with
   | nil =>
     change PairCertificate (blockJoin [A.labels]) (2*1-1) A.cert
     rw [blockJoin_one,show 2*1-1=1 by decide]
     exact A.cert_valid
   | cons B L =>
     let R := B::L
     have hR : R≠[] := by simp [R]
     have hp' : (blocks R).Pairwise Disjoint := (List.pairwise_cons.mp hp).2
     have hAB := disjoint_blockCarrier A.labels (blocks R) (List.pairwise_cons.mp hp).1
     have hh := join_certificate (discrete_carrier A.labels) (blockJoin_carrier (blocks R))
       hAB (blockJoin_empty (blocks R)) A.cert_valid (ih hR hp')
     have hlen : 0<R.length := by simp [R]
     have hi : 1+(2*R.length-1)+1=2*(A::R).length-1 := by simp only [R,List.length_cons]; omega
     change PairCertificate (blockJoin (blocks (A::R))) (1+(2*R.length-1)+1) (joinCertificate 1
         A.cert (explicitCert R)) at hh
     rw [hi] at hh
     exact hh

theorem explicitCert_root (A : Triple V) (L : List (Triple V)) :
 explicitCert (A::L) 0=pe {A.root} ∅ := by
 cases L with
 | nil => simp [explicitCert,Triple.cert]
 | cons B L => simp [explicitCert,joinCertificate,Triple.cert]

theorem explicitCert_top (L : List (Triple V)) (hn : L≠[]) :
 explicitCert L (2*L.length-1)=explicitHalf L := by
 induction L with
 | nil => exact (hn rfl).elim
 | cons A L ih =>
   cases L with
   | nil => simp [explicitCert,explicitHalf,Triple.cert]
   | cons B L =>
     let R := B::L
     have hR : R≠[] := by simp [R]
     have hlen : 0<R.length := by simp [R]
     change joinCertificate 1 A.cert (explicitCert R) (2*(A::R).length-1) =
       pJoin (pNorm A.half) (explicitHalf R)
     unfold joinCertificate
     rw [ite_eq_right (by rw [List.length_cons]; omega : ¬ 2*(A::R).length-1≤1)]
     rw [show 2*(A::R).length-1-(1+1)=2*R.length-1 by rw [List.length_cons]; omega,
       ih hR]
     simp [Triple.cert,R]

/-- Fully explicit product of half-hexagon certificates. The top paired
cycles are evaluated on this stated chain, not an unspecified witness. -/
theorem triple_explicit_parity (A : Triple V) (L : List (Triple V)) (k : ℕ) (hk : 0<k)
 (hlen : (A::L).length=k+1) (hp : (blocks (A::L)).Pairwise Disjoint)
 {u : ℕ→Cochain V} (hu : DiagonalData (blockJoin (blocks (A::L))) u (2*k)) :
 pEval (pullback (joinP (blocks (A::L))) (u 0)) (explicitHalf (A::L))=1 := by
 have hA : A.labels.Nonempty := ⟨A.root,A.root_mem⟩
 have hX := explicitCert_valid (A::L) (by simp) hp
 rw [hlen,show 2*(k+1)-1=2*k+1 by omega] at hX
 have hX0 : explicitCert (A::L) 0=pe {A.labels.min' hA} ∅ := by
   rw [explicitCert_root,A.root_min hA]
 have h := join_projected_parity A.labels (blocks L) k hk
    (by simpa [blocks] using hlen) hp (blocks_card (A::L)) hu _ hX ⟨hA,hX0⟩
 have ht := explicitCert_top (A::L) (by simp)
 rw [hlen,show 2*(k+1)-1=2*k+1 by omega] at ht
 rwa [ht] at h

end TopComb.BorelDiagonal.JoinGram
