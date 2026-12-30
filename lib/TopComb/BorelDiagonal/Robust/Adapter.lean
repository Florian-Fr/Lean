module

public import TopComb.BorelDiagonal.Gram.Marked
public import TopComb.BorelDiagonal.Robust.Basis
public import TopComb.BorelDiagonal.PairCertificate

/-!
# Face counts of complexes that map into a mod-two homology manifold

The cycle Gram matrix of a map of `truncated S D` into a target with a graded periodic diagonal
class satisfies the anchored partition parity on every cone over a set of `2D` vertices
(`TopComb.BorelDiagonal.RobustAdapter.actualB_C2`), so it is a cycle form in the sense of
`TopComb.ExteriorRank.CycleForm` (`TopComb.BorelDiagonal.RobustAdapter.actual_cycle_form`). With the
rank bound for robust conic face families this gives:

*  `TopComb.BorelDiagonal.RobustAdapter.finite_manifold_robust_conic_rank`,
  `TopComb.BorelDiagonal.RobustAdapter.finite_manifold_robust_face_count`: if `S` is robustly conic
  and its faces with at most `D` vertices map into a finite mod-two homology manifold `T` of
  dimension `2(D - 1)` by a chain map that preserves dimensions, sends disjoint faces to chains
  supported on disjoint faces and vertices to odd sums of vertices, then
  `A_D f_D(S) - B_D f_{D-1}(S)` is at most the dimension of the homology of `T` in degree `D - 1`,
  where `f_n(S)` is the number of faces with `n` vertices;
*  `TopComb.BorelDiagonal.RobustAdapter.finite_manifold_complete_skeleton_bound`: the same bound for
  the complete skeleton, with `f_n = binom(N, n)` for `N` vertices.
-/

@[expose] public section

noncomputable section
open Finset Finsupp Matrix
open scoped BigOperators Classical
namespace TopComb.BorelDiagonal.RobustAdapter
open Gram
open ExteriorRank ExteriorRank.Ambient
variable {V : Type} {W : Type*} [LinearOrder V] [Fintype V] [LinearOrder W] [Fintype W]

omit [LinearOrder V] [Fintype V] in
theorem map_univ_subtype (C : Finset V) :
 (univ : Finset (↥C)).map (Function.Embedding.subtype _) = C := by
 ext x
 constructor
 · intro hx
   obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
   exact y.property
 · intro hx
   exact mem_map.mpr ⟨⟨x,hx⟩,mem_univ _,rfl⟩

omit [Fintype V] in
theorem map_complement_anchor (J : Finset V) (v : V) (hv : v∉J)
 (s : Finset (↥(insert v J))) :
 (((univ : Finset (↥(insert v J))).erase ⟨v,mem_insert_self _ _⟩)\s).map (Function.Embedding.subtype
     _) =
 J\(s.map (Function.Embedding.subtype _)) := by
 rw [Finset.map_sdiff,Finset.map_erase,map_univ_subtype]
 change (insert v J).erase v \ _=_
 rw [erase_insert hv]

theorem highPart_relabel (J : Finset V) (v b : V) (hv : v∉J) (hb : b∈J)
 (D : ℕ) (hD : 0<D) (f : Cochain V) :
 (∑ s∈(fixedSize D : Finset (Finset (↥(insert v J)))).filter
      (fun s=> (⟨v,mem_insert_self _ _⟩ : ↥(insert v J))∉s ∧ ⟨b,mem_insert_of_mem hb⟩∈s),
   f (s.map (Function.Embedding.subtype _))
     ((((univ : Finset (↥(insert v J))).erase ⟨v,mem_insert_self _ _⟩)\s).map
         (Function.Embedding.subtype _)))=
 ∑ A : HighPart J (D-1) b, f A.val (J\A.val) := by
 classical
 let C := insert v J
 let v' : ↥C := ⟨v,mem_insert_self _ _⟩
 let b' : ↥C := ⟨b,mem_insert_of_mem hb⟩
 let emb : ↥C ↪ V := Function.Embedding.subtype _
 let P := (fixedSize D : Finset (Finset (↥C))).filter (fun s=>v'∉s ∧ b'∈s)
 change (∑ s∈P, f (s.map emb) (((univ.erase v')\s).map emb))=_
 have hsmap (s : Finset (↥C)) (hs : s∈P) :
       s.map emb⊆J ∧ (s.map emb).card=D-1+1 ∧ b∈s.map emb := by
   have h := mem_filter.mp hs
   refine ⟨?_,by rw [card_map,(mem_fixedSize _ _).mp h.1]; omega,mem_map.mpr ⟨b',h.2.2,rfl⟩⟩
   intro x hx
   obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
   rcases mem_insert.mp y.property with he|he
   · have he' : y=v' := Subtype.ext he
     exact False.elim (h.2.1 (he' ▸ hy))
   · exact he
 have hi (A : HighPart J (D-1) b) : A.val⊆C := A.property.1.trans (subset_insert _ _)
 have hj (A : HighPart J (D-1) b) : A.val.subtype (·∈C)∈P := by
   refine mem_filter.mpr ⟨(mem_fixedSize _ _).mpr ?_,?_,?_⟩
   · rw [card_subtype,filter_eq_self.mpr (hi A),A.property.2.1]; omega
   · rw [mem_subtype]
     exact fun h=>hv (A.property.1 h)
   · exact mem_subtype.mpr A.property.2.2
 have hmap (A : HighPart J (D-1) b) :
    (A.val.subtype (·∈C)).map emb=A.val := by
   unfold emb
   rw [subtype_map,filter_eq_self.mpr (hi A)]
 refine sum_bij' (fun s hs=>(⟨s.map emb,hsmap s hs⟩ : HighPart J (D-1) b))
   (fun A _=>A.val.subtype (·∈C)) (fun _ _=>mem_univ _) (fun A _=>hj A) ?_ ?_ ?_
 · intro s hs
   apply map_injective emb
   exact hmap ⟨s.map emb,hsmap s hs⟩
 · intro A hA
   apply Subtype.ext
   exact hmap A
 · intro s hs
   exact congrArg (f (s.map emb)) (map_complement_anchor J v hv s)

omit [Fintype V] [LinearOrder W] [Fintype W] in
theorem restrictMap_boundary_eval (C : Finset V) (a : BorelDiagonal.Chains V→ₗ[F]
    BorelDiagonal.Chains W)
 (v : ↥C) (s : Finset (↥C)) :
 restrictMap C a (@chainBd (↥C) LinearOrder.toDecidableEq (e (insert v s))) =
 a (chainBd (e (insert v.val (s.map (Function.Embedding.subtype _))))) := by
 unfold restrictMap
 rw [LinearMap.comp_apply]
 apply congrArg a
 calc
  _=chainBd (mapLabels (Function.Embedding.subtype _) (e (insert v s))) := (mapLabels_chain
      (Function.Embedding.subtype _) (insert v s)).symm
  _=_ := by rw [mapLabels_e,map_insert]; rfl

omit [Fintype W] in
theorem actualB_C2 (S : Set (Finset V)) (D : ℕ) (hD : 1<D) (hS : ClosedFaces S)
 {T : Set (Finset W)} (a : BorelDiagonal.Chains V→ₗ[F] BorelDiagonal.Chains W)
 (ha : Gram.ChainMapOn (truncated S D) a) (hg : GradedMap (truncated S D) T a)
 (hd : DisjointMapOn (truncated S D) a) (haug : Pair.AugmentedVerticesOn a (truncated S D))
 {u : ℕ→Cochain W} (hu : PartialLift T (2*(D-1)) (2*(D-1)) u)
 (hdiag : DiagonalData T u (2*(D-1)))
 (J : Finset V) (hJ : J.card=2*D) (v b : V) (hv : v∉J) (hvJ : insert v J∈S) (hb : b∈J) :
 (∑ A : HighPart J (D-1) b,
   dotProduct (rawCoords (F:=F) (canonicalBoundaryCoords S D hS) (insert v A.val))
     (actualB S D a (u 0) *ᵥ rawCoords (F:=F) (canonicalBoundaryCoords S D hS) (insert v
         (J\A.val))))=1 := by
 let C := insert v J
 let v' : ↥C := ⟨v,mem_insert_self _ _⟩
 let b' : ↥C := ⟨b,mem_insert_of_mem hb⟩
 have hC : Fintype.card (↥C)=2*(D-1)+3 := by
   rw [Fintype.card_coe,show C.card=(insert v J).card by rfl,card_insert_of_notMem hv,hJ]; omega
 have hB : Clique (truncated S D) C (D-1) := by
   intro s hs hc
   exact ⟨hS _ hvJ _ hs,by omega⟩
 have hbv : b'≠v' := fun h=>hv (by have h' : b=v := congrArg Subtype.val h; rwa [←h'])
 have hh := complete_marked_C2 v' b' (D-1) (by omega) hC hbv
      (restrictMap C a) (restrictMap_chain C _ hB ha) (restrictMap_graded C _ hB hg)
      (restrictMap_disjoint C _ hB hd) (by
        intro x
        have hx : ({x.val}:Finset V)∈truncated S D := by
          apply hB; · exact singleton_subset_iff.mpr x.property
          · simp
        simpa [restrictMap] using haug x.val hx) hu hdiag
 have he : (∑ s∈(fixedSize (D-1+1) : Finset (Finset (↥C))).filter (fun s=>v'∉s ∧ b'∈s),
      linEval (u 0) (restrictMap C a (@chainBd (↥C) LinearOrder.toDecidableEq (e (insert v' s))))
        (restrictMap C a (@chainBd (↥C) LinearOrder.toDecidableEq (e (insert v' ((univ.erase
            v')\s))))))=
       ∑ A : HighPart J (D-1) b,
       linEval (u 0) (a (chainBd (e (insert v A.val)))) (a (chainBd (e (insert v (J\A.val))))) := by
   have hcard : D-1+1=D := by omega
   conv_lhs => rw [hcard]
   let f : Cochain V := fun s t=>linEval (u 0) (a (chainBd (e (insert v s)))) (a (chainBd (e (insert
       v t))))
   rw [←highPart_relabel J v b hv hb D (by omega) f]
   apply sum_congr rfl
   intro s hs
   rw [restrictMap_boundary_eval,restrictMap_boundary_eval]
 have hh' : (∑ A : HighPart J (D-1) b, linEval (u 0) (a (chainBd (e (insert v A.val)))) (a (chainBd
     (e (insert v (J\A.val))))))=1 := he.symm.trans (by
    convert hh using 1
    congr! 1
    · ext s; simp [mem_filter,mem_fixedSize]
    · congr!)
 rw [←hh']
 apply sum_congr rfl
 intro A hA
 have hA : A.val.card=D := by rw [A.property.2.1]; omega
 have hAc : (J\A.val).card=D := by rw [card_sdiff_of_subset A.property.1,hJ,hA]; omega
 have hvA : v∉A.val := fun h=>hv (A.property.1 h)
 have hvAc : v∉J\A.val := fun h=>hv (mem_sdiff.mp h).1
 let A' : Face S (D+1) := ⟨insert v A.val, hS _ hvJ _ (insert_subset_insert _ A.property.1),by
     rw [card_insert_of_notMem hvA,hA]⟩
 let C' : Face S (D+1) := ⟨insert v (J\A.val), hS _ hvJ _ (insert_subset_insert _ (sdiff_subset)),by
     rw [card_insert_of_notMem hvAc,hAc]⟩
 change dotProduct (rawCoords (F:=F) (canonicalBoundaryCoords S D hS) A'.val)
      (actualB S D a (u 0) *ᵥ rawCoords (F:=F) (canonicalBoundaryCoords S D hS) C'.val)=
    linEval (u 0) (a (chainBd (e A'.val))) (a (chainBd (e C'.val)))
 rw [rawCoords_face,rawCoords_face,actualB_boundary_eval S hS]

/-- The actual Borel-diagonal cycle Gram is an instance of the exact
CycleForm required by the robust-conicity rank theorem. -/
theorem actual_cycle_form (S : Set (Finset V)) (D : ℕ) (hD : 1<D) (hS : ClosedFaces S)
 {T : Set (Finset W)} (a : BorelDiagonal.Chains V→ₗ[F] BorelDiagonal.Chains W)
 (ha : Gram.ChainMapOn (truncated S D) a) (hg : GradedMap (truncated S D) T a)
 (hd : DisjointMapOn (truncated S D) a) (haug : Pair.AugmentedVerticesOn a (truncated S D))
 {u : ℕ→Cochain W} (hu : PartialLift T (2*(D-1)) (2*(D-1)) u)
 (hdiag : DiagonalData T u (2*(D-1))) :
 ∃ P : CycleForm (F:=F) S D, P.B.rank≤Module.finrank F (Homology T (D-1)) := by
 let P : CycleForm (F:=F) S D := {
   k := cycleDim (F:=F) S D
   T := canonicalCycleMatrix S D
   B := actualB S D a (u 0)
   R := canonicalBoundaryCoords S D hS
   injective_T := canonicalCycleMatrix_injective S D
   range_T := canonicalCycleMatrix_range S D
   boundary_R := canonicalBoundaryCoords_spec S D hS
   symmetric_B := actualB_symm S D hD hS a ha hg hdiag
   C1 := actualB_C1 S D hD hS a ha hg hd hdiag
   C2 := actualB_C2 S D hD hS a ha hg hd haug hu hdiag }
 exact ⟨P,actualB_rank S D hD hS a ha hg hdiag⟩

/-- Actual finite homology-manifold geometric rank bound, on the
(D−1)-skeleton of an arbitrary finite robust-conic simplicial complex.
All previously assumed Gram input is constructed by the diagonal. -/
theorem finite_manifold_robust_conic_rank (S : Set (Finset V)) (D : ℕ) (hD : 1<D)
 (hS : ClosedFaces S) (hrob : RobustConic S (supportBound (2*D)+D) (2*D+3))
 (T : Set (Finset W)) (hT : ClosedFaces T) (hb : FaceBound T (2*(D-1)))
 (hL : LinkHomologySphere T (2*(D-1)))
 (a : BorelDiagonal.Chains V→ₗ[F] BorelDiagonal.Chains W)
 (ha : Gram.ChainMapOn (truncated S D) a) (hg : GradedMap (truncated S D) T a)
 (hd : DisjointMapOn (truncated S D) a) (haug : Pair.AugmentedVerticesOn a (truncated S D)) :
 coeffA D*(faceCount S D:ℝ)-coeffB D*(faceCount S (D-1):ℝ)≤
   (Module.finrank F (Homology T (D-1)):ℝ) := by
 obtain ⟨u,hu,hdiag,htrace⟩ := diagonal_of_homologySphere_graded T (2*(D-1)) (by omega) hT hb hL
 obtain ⟨P,hP⟩ := actual_cycle_form S D hD hS a ha hg hd haug hu hdiag
 exact (robust_conic_additive_rank S hS D (by omega) hrob F P).trans (by exact_mod_cast hP)

/-- Quantitative actual top-face count bound, rather than the intermediate
rank inequality. -/
theorem finite_manifold_robust_face_count (S : Set (Finset V)) (D : ℕ) (hD : 1<D)
 (hS : ClosedFaces S) (hrob : RobustConic S (supportBound (2*D)+D) (2*D+3))
 (T : Set (Finset W)) (hT : ClosedFaces T) (hb : FaceBound T (2*(D-1)))
 (hL : LinkHomologySphere T (2*(D-1)))
 (a : BorelDiagonal.Chains V→ₗ[F] BorelDiagonal.Chains W)
 (ha : Gram.ChainMapOn (truncated S D) a) (hg : GradedMap (truncated S D) T a)
 (hd : DisjointMapOn (truncated S D) a) (haug : Pair.AugmentedVerticesOn a (truncated S D)) :
 (faceCount S D:ℝ) ≤ ((Module.finrank F (Homology T (D-1)):ℝ)+3*(faceCount S (D-1):ℝ))/coeffA D :=
     by
 obtain ⟨u,hu,hdiag,htrace⟩ := diagonal_of_homologySphere_graded T (2*(D-1)) (by omega) hT hb hL
 obtain ⟨P,hP⟩ := actual_cycle_form S D hD hS a ha hg hd haug hu hdiag
 exact robust_conic_face_count_of_rank_bound S hS D (by omega) hrob F P _ hP

theorem complete_robust (L M : ℕ) (hV : L+M≤Fintype.card V) :
 RobustConic (Set.univ : Set (Finset V)) L M := by
 intro U hU
 refine ⟨univ\U,?_,?_⟩
 · rw [card_sdiff_of_subset (subset_univ _),card_univ]; omega
 · intro a ha
   exact ⟨(mem_sdiff.mp ha).2,fun _ _ _=>Set.mem_univ _⟩

omit [LinearOrder V] in
theorem full_faceCount (D : ℕ) :
 faceCount (Set.univ : Set (Finset V)) D=(Fintype.card V).choose D := by
 let e : Face (Set.univ : Set (Finset V)) D ≃ ↥((univ : Finset V).powersetCard D) := {
   toFun := fun s=>⟨s.val,mem_powersetCard.mpr ⟨subset_univ _,s.property.2⟩⟩
   invFun := fun s=>⟨s.val,Set.mem_univ _,(mem_powersetCard.mp s.property).2⟩
   left_inv := fun s=>rfl
   right_inv := fun s=>rfl }
 rw [faceCount,Fintype.card_congr e,Fintype.card_coe,card_powersetCard,card_univ]

/-- In particular, the complete skeleton cannot be homologically almost
embedded once its explicit binomial rank lower bound exceeds the actual
middle Betti dimension. This is the finite obstruction input for a
half-level Helly theorem. -/
theorem finite_manifold_complete_skeleton_bound (D : ℕ) (hD : 1<D)
 (hn : supportBound (2*D)+D+(2*D+3)≤Fintype.card V)
 (T : Set (Finset W)) (hT : ClosedFaces T) (hb : FaceBound T (2*(D-1)))
 (hL : LinkHomologySphere T (2*(D-1)))
 (a : BorelDiagonal.Chains V→ₗ[F] BorelDiagonal.Chains W)
 (ha : Gram.ChainMapOn (truncated Set.univ D) a) (hg : GradedMap (truncated Set.univ D) T a)
 (hd : DisjointMapOn (truncated Set.univ D) a) (haug : Pair.AugmentedVerticesOn a (truncated
     Set.univ D)) :
 coeffA D*((Fintype.card V).choose D:ℝ)-coeffB D*((Fintype.card V).choose (D-1):ℝ)≤
   (Module.finrank F (Homology T (D-1)):ℝ) := by
 have h := finite_manifold_robust_conic_rank Set.univ D hD (fun _ _ _ _=>Set.mem_univ _)
   (complete_robust _ _ hn) T hT hb hL a ha hg hd haug
 rwa [full_faceCount,full_faceCount] at h

end TopComb.BorelDiagonal.RobustAdapter
