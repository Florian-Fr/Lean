module

public import TopComb.BorelDiagonal.JoinGram.Octahedron
public import TopComb.BorelDiagonal.JoinGram.Target

/-!
# The octahedral parity equation

The standard anchored half-symmetrization of a join of `k + 1` disjoint triples is the sum of the
`2^k` pairs of complementary choices of non-root points, with a fixed orientation in the last triple
(`TopComb.BorelDiagonal.JoinGram.standardHalf_enum`). Hence:

*  `TopComb.BorelDiagonal.JoinGram.actual_octahedral_C2`: for a map as in
  `TopComb.BorelDiagonal.JoinGram.triple_join_C2`, the sum over these `2^k` pairs of the evaluation
  of `u 0` on the images of the two octahedral cycles is `1`;
*  `TopComb.BorelDiagonal.JoinGram.actual_octahedral_cycle`: the images of octahedral cycles are
  cycles of the target.
-/

@[expose] public section

noncomputable section
open Finset Finsupp
open scoped BigOperators Classical
namespace TopComb.BorelDiagonal.JoinGram
open Gram Pair
variable {V : Type*} [LinearOrder V]

/-- All choices of opposite non-root labels, with a fixed orientation in
the last factor. The order is immaterial to the pairing sum. -/
def halfPatterns : List (Triple V)→List (List Bool × List Bool)
 | [] => [([],[])]
 | [_] => [([false],[true])]
 | _::B::L => (halfPatterns (B::L)).map (fun p=>(true::p.1,false::p.2)) ++
     (halfPatterns (B::L)).map (fun p=>(false::p.1,true::p.2))

theorem halfPatterns_length (L : List (Triple V)) :
 (halfPatterns L).length=2^(L.length-1) := by
 induction L with
 | nil => simp [halfPatterns]
 | cons A L ih =>
   cases L with
   | nil => simp [halfPatterns]
   | cons B L =>
     simp only [halfPatterns,List.length_append,List.length_map,ih,List.length_cons]
     rw [show L.length+1+1-1=L.length+1 by omega,show L.length+1-1=L.length by omega,pow_succ]
     omega

theorem halfPatterns_members (L : List (Triple V)) (p : List Bool×List Bool) (hp : p∈halfPatterns L)
    :
 p.1.length=L.length ∧ p.2.length=L.length ∧ p.2=p.1.map (!·) := by
 induction L generalizing p with
 | nil =>
   have h : p=([],[]) := by simpa [halfPatterns] using hp
   subst p
   simp
 | cons A L ih =>
   cases L with
   | nil =>
     have h : p=([false],[true]) := by simpa [halfPatterns] using hp
     subst p
     simp
   | cons B L =>
     simp only [halfPatterns,List.mem_append,List.mem_map] at hp
     rcases hp with ⟨q,hq,rfl⟩|⟨q,hq,rfl⟩
     · have h := ih q hq
       simp [h.1,h.2.2]
     · have h := ih q hq
       simp [h.1,h.2.2]

theorem standardHalf_enum (L : List (Triple V)) :
 standardHalf L=((halfPatterns L).map (fun p=>pe (topFace L p.1) (topFace L p.2))).sum := by
 induction L with
 | nil => simp [standardHalf,halfPatterns,topFace]
 | cons A L ih =>
   cases L with
   | nil => simp [standardHalf,Triple.last,halfPatterns,topFace,Triple.select]
   | cons B L =>
     let R := B::L
     change pJoin A.good (standardHalf (B::L))=
        (((halfPatterns (B::L)).map (fun p=>(true::p.1,false::p.2)) ++
          (halfPatterns (B::L)).map (fun p=>(false::p.1,true::p.2))).map
            (fun p=>pe (topFace (A::B::L) p.1) (topFace (A::B::L) p.2))).sum
     rw [ih]
     simp only [Triple.good,map_add,LinearMap.add_apply,List.map_append,List.map_map,
       List.sum_append]
     congr 1
     · rw [map_list_sum]
       congr 1
       rw [List.map_map]
       apply List.map_congr_left
       intro q hq
       simp [pJoin_e,topFace,Triple.select]
     · rw [map_list_sum]
       congr 1
       rw [List.map_map]
       apply List.map_congr_left
       intro q hq
       simp [pJoin_e,topFace,Triple.select]

variable {W : Type*} [DecidableEq W]
/-- The sum over the complementary choices of non-root points of `f` evaluated on the images of the
two octahedral cycles. -/
def octahedralHalfSum (L : List (Triple V)) (a : Chains V→ₗ[F] Chains W) (f : Cochain W) : F :=
 ((halfPatterns L).map (fun p=>linEval f (a (octahedralCycle L p.1)) (a (octahedralCycle L
     p.2)))).sum

omit [DecidableEq W] in
theorem standardHalf_eval_octahedra (L : List (Triple V)) (hp : (blocks L).Pairwise Disjoint)
 (a : Chains V→ₗ[F] Chains W) (f : Cochain W) :
 pEval (joinGram L a f) (standardHalf L)=octahedralHalfSum L a f := by
 rw [standardHalf_enum,map_list_sum]
 unfold octahedralHalfSum
 congr 1
 rw [List.map_map]
 apply List.map_congr_left
 intro p h
 have hh := halfPatterns_members L p h
 change pEval (joinGram L a f) (pe (topFace L p.1) (topFace L p.2)) = _
 rw [pEval_e,joinGram,joinP_octahedral L hp _ hh.1,joinP_octahedral L hp _ hh.2.1]

/-- Exactly the 2^k-term DS parity equation of anchored octahedral sphere
cycles under actual graded support-disjoint chain maps; no assumed
intersection-form theorem. -/
theorem actual_octahedral_C2 (A : Triple V) (L : List (Triple V)) (k : ℕ) (hk : 0<k)
 (hlen : (A::L).length=k+1) (hp : (blocks (A::L)).Pairwise Disjoint)
 {T : Set (Finset W)} (a : Chains V→ₗ[F] Chains W)
 (ha : Pair.ChainMapOn a (blockJoin (blocks (A::L))))
 (hg : Gram.GradedMap (blockJoin (blocks (A::L))) T a)
 (hd : Pair.AlmostDisjointOn a (blockJoin (blocks (A::L))))
 (hv : Pair.AugmentedVerticesOn a (blockJoin (blocks (A::L))))
 {u : ℕ→Cochain W} (hu : DiagonalData T u (2*k)) :
 octahedralHalfSum (A::L) a (u 0)=1 := by
 rw [← standardHalf_eval_octahedra (A::L) hp a (u 0)]
 exact triple_join_C2 A L k hk hlen hp a ha hg hd hv hu

theorem actual_octahedral_cycle (L : List (Triple V)) (k : ℕ) (hlen : L.length=k+1)
 (hp : (blocks L).Pairwise Disjoint) {T : Set (Finset W)}
 (a : Chains V→ₗ[F] Chains W) (ha : Gram.ChainMapOn (blockJoin (blocks L)) a)
 (hg : Gram.GradedMap (blockJoin (blocks L)) T a) (bs : List Bool) (hb : bs.length=L.length) :
 a (octahedralCycle L bs)∈cycles T k := by
 rw [← joinP_octahedral L hp bs hb]
 have hh := topFace_actual L hp bs hb
 exact joinGram_actual_cycles L k hlen hp a ha hg _ hh.1 (hh.2.trans hlen)

end TopComb.BorelDiagonal.JoinGram
